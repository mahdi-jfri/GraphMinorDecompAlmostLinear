module

public import MinorDecomp.Folio.RootedMinorRecValMath
public import MinorDecomp.Folio.RootedMinorCompValAlgo
public import MinorDecomp.Folio.RootedMinorRealizeAlgo
public import MinorDecomp.Folio.GlueAlgo
public import MinorDecomp.Folio.RowsOrCliqueDefs
public import MinorDecomp.Society.CompactAlgo
public import MinorDecomp.Society.LinkedBagAlgo
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Value-Mode Recursion for Lemma 14.1 (`RootedMinorRecValAlgo`)

Implements and verifies the Word-RAM recursion of **Lemma 14.1** in value mode (`d = 0`,
`rootedGraphSpec w (rmValOrderBound f) (rmValRecBudget ...)`):

1. `rmValMaxBoundSqProg`: evaluates `M = rmValMaxBound m a = sup_{s < a} m s` via `boundP`
   and stores `M * M` at `hp`.
2. `rmValPrepProg`: allocates the 12-word control block at `h1`, runs `compactPhase1`,
   `compactBucket`, `buildNamedX`, copies `C_R.edges` into `outE`, and initializes `stPtr[0..3]`.
3. `rmValRunLoopProg`: runs `rmValLoopProg` over all `numC` components off `R`, writes `(J.n, J.m)`
   at `jPtr = stPtr + 4`, and returns `hpEnd`.
4. `rmValSolveProg`: computes `h = max (eMax + 1) (max 2 (3 * a * a))`, calls
   `RowsOrCliqueContract.valEntry` on `(J, X_J, d = 0, h)`, dispatches rows vs clique to
   `realizeFromSrcProg`, and writes the final `(outPtr, H.encode.length)` header at `hp, hp + 1`.
5. `rmValStepProg` and `rmRecValProg`: handle `a = 0` in `O(1)` (`H = ⟨0, []⟩`) and `a ≥ 1` by
   composing Steps 1–4, proved against `rootedGraphSpec` by strong induction on `|X|`
   (`WordRAM.Sep.meets_of_below`).
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Local heap-combinator helpers -/

private lemma free_split_rv (a m n : ℕ) :
    Assn.free a (m + n) = Assn.free a m * Assn.free (a + m) n := by
  simp only [Assn.free, List.replicate_add, Assn.list_append, List.length_replicate]

private lemma free_two_rv (a : ℕ) : Assn.free a 2 = (a ↦ 0) * (a + 1 ↦ 0) := by
  simp [Assn.free, Assn.list, List.replicate_succ]

private lemma block_merge_rv {a b n m : ℕ} (h : a + n = b) :
    Assn.block a n * Assn.block b m = Assn.block a (n + m) := by
  subst h; exact (Assn.block_add a n m).symm

private lemma pt_le_block_rv (a v : ℕ) : (a ↦ v) ≤ Assn.block a 1 := by
  simpa using (Assn.list_le_block (a := a) (l := [v]) rfl)

private lemma free_le_block_rv (a n : ℕ) : Assn.free a n ≤ Assn.block a n :=
  Assn.list_le_block (List.length_replicate)

private lemma adj_le_block_rv {offPtr listPtr n : ℕ} {F : ℕ → List ℕ} :
    Assn.adj offPtr listPtr n F ≤
      Assn.block offPtr (n + 1) * Assn.block listPtr (start F n) := by
  rw [← adj_eq]
  exact Assn.mul_le_mul_of_le (Assn.list_le_block (length_offsets n F))
    (Assn.list_le_block (length_targets n F))

private lemma rmVal_padList_graph_split {jPtr cap : ℕ} {J : Graph} (_hm : J.m ≤ cap) :
    (jPtr ↦ J.n) * (jPtr + 1 ↦ J.m) *
      Assn.list (jPtr + 2) (Wram.padList (cap + cap) (edgeCells J.edges)) ≤
      Assn.list jPtr J.encode * Assn.block (jPtr + J.encode.length) (cap + cap - (J.m + J.m)) := by
  have hlen : (edgeCells J.edges).length = J.m + J.m := by
    rw [length_edgeCells]; unfold Graph.m; wr_omega
  have hpad : Wram.padList (cap + cap) (edgeCells J.edges) =
      edgeCells J.edges ++ List.replicate (cap + cap - (J.m + J.m)) 0 := by
    unfold Wram.padList; rw [hlen]
  rw [hpad, Assn.list_append, hlen]
  have hJ : Assn.list jPtr J.encode =
      (jPtr ↦ J.n) * (jPtr + 1 ↦ J.m) * Assn.list (jPtr + 2) (edgeCells J.edges) := by
    simpa [Nat.add_assoc] using Wram.list_encode_eq jPtr J
  have hJlen : J.encode.length = 2 + (J.m + J.m) := by
    rw [graph_encode_length]; wr_omega
  rw [hJ, hJlen, show jPtr + (2 + (J.m + J.m)) = jPtr + 2 + (J.m + J.m) by wr_omega, ← mul_assoc]
  exact Assn.mul_le_mul_of_le le_rfl (Assn.list_le_block List.length_replicate)

/-! ## Section 1: Runtime computation of `M * M` (`rmValMaxBoundSqProg`) -/

private def rmValRemBoundCost (T_m : ℕ → ℕ) (a s : ℕ) : ℕ :=
  ((List.range a).drop s).map T_m |>.sum

private lemma rmValRemBoundCost_zero (T_m : ℕ → ℕ) (a : ℕ) :
    rmValRemBoundCost T_m a 0 = rmValSumBoundCost T_m a := by
  simp [rmValRemBoundCost, rmValSumBoundCost]

private lemma rmValRemBoundCost_end (T_m : ℕ → ℕ) (a : ℕ) :
    rmValRemBoundCost T_m a a = 0 := by
  unfold rmValRemBoundCost; rw [List.drop_eq_nil_of_le (by simp)]; rfl

private lemma rmValRemBoundCost_succ (T_m : ℕ → ℕ) {a s : ℕ} (hs : s < a) :
    rmValRemBoundCost T_m a s = T_m s + rmValRemBoundCost T_m a (s + 1) := by
  unfold rmValRemBoundCost
  have hdrop : (List.range a).drop s = s :: (List.range a).drop (s + 1) := by
    rw [List.drop_eq_getElem_cons (by simp [hs]), List.getElem_range]
  rw [hdrop, List.map_cons, List.sum_cons]

private lemma rmValMaxBound_succ (m : ℕ → ℕ) (s : ℕ) :
    rmValMaxBound m (s + 1) = max (rmValMaxBound m s) (m s) := by
  simp only [rmValMaxBound, Finset.range_add_one, Finset.sup_insert]
  wr_omega

/-- Computes `(rmValMaxBound m a) ^ 2` at run time by calling `boundP(s, cur)` for `s = 0, …, a - 1`,
storing `M * M` at `hp` and returning the new heap pointer `cur`. -/
wram_def rmValMaxBoundSqProg (boundP : ℕ) (a, hp) {
  best := 0
  cur := hp + 1
  s := 0
  while s < a {
    nxt := boundP(s, cur)
    ms := mem[cur]
    if best < ms {
      best := ms
    }
    cur := nxt
    s := s + 1
  }
  mem[hp] := best * best
  return cur
}

def rmValMaxBoundSqSpec (w : ℕ) (m T_m : ℕ → ℕ) : Spec (ℕ × ℕ) where
  pre := fun (a, r) args => ⨆ hp : ℕ,
    ⌜args = [a, hp] ∧
      rmValMaxBound m a * rmValMaxBound m a < 2 ^ w ∧
      a + 2 < 2 ^ w ∧
      hp + (1 + rmValSumBoundCost T_m a) + r < 2 ^ w⌝ *
    Assn.free hp ((1 + rmValSumBoundCost T_m a) + r) *
    $ ((rmValSumBoundCost T_m a + 35 * a + 40 : ℕ) : ℤ)
  post := fun (a, r) args v => ⨆ hp : ℕ,
    ⌜args = [a, hp] ∧ hp + 1 ≤ v ∧ v ≤ hp + (1 + rmValSumBoundCost T_m a)⌝ *
    (hp ↦ rmValMaxBound m a * rmValMaxBound m a) *
    Assn.block (hp + 1) (v - (hp + 1)) *
    Assn.free v r

theorem rmValMaxBoundSq_meets {w : ℕ} {m T_m : ℕ → ℕ} {p : Program} {f boundP : ℕ}
    (hp_proc : p.procs[f]? = some (rmValMaxBoundSqProg boundP))
    (hbound : Meets w p boundP (rootedBoundSpec w m T_m)) :
    Meets w p f (rmValMaxBoundSqSpec w m T_m) := by
  sep_enter ⟨a, r⟩ with hM2W haW hhpW
  have hM_lt : rmValMaxBound m a < 2 ^ w := by wr_nlinarith
  have hsp1 : (1 + rmValSumBoundCost T_m a) + r = 1 + (rmValSumBoundCost T_m a + r) := by wr_omega
  sep_apply (congrArg (Assn.free hp) hsp1)
  sep_apply free_split_rv hp 1 (rmValSumBoundCost T_m a + r)
  sep_apply (show Assn.free hp 1 = (hp ↦ 0) by simp [Assn.free])
  sep_apply (show Assn.free (hp + 1) (rmValSumBoundCost T_m a + r) =
      Assn.block (hp + 1) ((hp + 1) - (hp + 1)) *
      Assn.free (hp + 1) (rmValRemBoundCost T_m a 0 + r) by simp [rmValRemBoundCost_zero])
  sep_run
  sep_while (fun (st : ℕ × ℕ × ℕ × ℕ) =>
    (⟨[a, hp, rmValMaxBound m st.1, st.2.1, st.1, st.2.2.1, st.2.2.2],
      st.1 ≤ a ∧ hp + 1 ≤ st.2.1 ∧
        st.2.1 + rmValRemBoundCost T_m a st.1 ≤ hp + 1 + rmValSumBoundCost T_m a,
      rmValRemBoundCost T_m a st.1 + 30 * (a - st.1) + 20,
      [hp ↦ 0,
       Assn.block (hp + 1) (st.2.1 - (hp + 1)),
       Assn.free st.2.1 (rmValRemBoundCost T_m a st.1 + r)]⟩ : SInv))
    (fun st => a - st.1) from (0, hp + 1, 0, 0) with ⟨s, cur, nxt_old, ms_old⟩
  · have hs : s < a := by wr_omega
    have hrem := rmValRemBoundCost_succ T_m hs
    have hms_lt : m s < 2 ^ w := lt_of_le_of_lt (le_rmValMaxBound hs) hM_lt
    have hfree_eq : rmValRemBoundCost T_m a s + r =
        T_m s + (rmValRemBoundCost T_m a (s + 1) + r) := by wr_omega
    sep_apply (congrArg (Assn.free cur) hfree_eq)
    sep_step from (s, rmValRemBoundCost T_m a (s + 1) + r) with hlo hhi
    sep_step
    have hblk_step : Assn.block (hp + 1) (cur - (hp + 1)) * (cur ↦ m s) *
        Assn.block (cur + 1) (nxt - (cur + 1)) ≤ Assn.block (hp + 1) (nxt - (hp + 1)) := by
      calc _ ≤ Assn.block (hp + 1) (cur - (hp + 1)) * Assn.block cur 1 *
                Assn.block (cur + 1) (nxt - (cur + 1)) := by gcongr; exact pt_le_block_rv cur (m s)
        _ = Assn.block (hp + 1) (nxt - (hp + 1)) := by
            rw [block_merge_rv (by wr_omega), block_merge_rv (by wr_omega)]
            exact congrArg (Assn.block (hp + 1)) (by wr_omega)
    sep_apply hblk_step
    sep_step
    · sep_run; rw [rmValMaxBound_succ]; wr_omega
    · sep_run; rw [rmValMaxBound_succ]; wr_omega
  · have hs : s = a := by wr_omega
    subst hs
    rw [rmValRemBoundCost_end] at hinv_2 ⊢
    rw [Nat.zero_add]
    sep_run
  · simp only [rmValRemBoundCost_zero]; wr_omega

/-! ## Section 2: Phase 1 + Bucketing + Initialization (`rmValPrepProg`) -/

/-- Exact space used by `rmValPrepProg` starting at `h1` up to `hp0` (given `numC` and `M`). -/
def rmValPrepSpace (M n m a numC : ℕ) : ℕ :=
  12 + phase1Space n m + bucketSpace n m numC + a + n + 4 + 2 + 2 * (m + n * (M * M))

/-- Upper bound on `rmValPrepSpace` independent of `numC` (using `numC ≤ n`). -/
def rmValPrepSpaceMax (M n m a : ℕ) : ℕ :=
  12 + phase1Space n m + bucketSpace n m n + a + n + 4 + 2 + 2 * (m + n * (M * M))

lemma rmValPrepSpace_le_max {M n m a numC : ℕ} (h : numC ≤ n) :
    rmValPrepSpace M n m a numC ≤ rmValPrepSpaceMax M n m a := by
  unfold rmValPrepSpace rmValPrepSpaceMax bucketSpace; wr_omega

/-- Step cost of `rmValPrepProg`. -/
def rmValPrepCost (n m crN crM a numC : ℕ) : ℕ :=
  phase1Cost n m crN + bucketCost n m numC + buildNamedXCost a + 17 * (crM + crM) + 500

/-- Pointer-header list written at `h1 + 0 .. h1 + 11` by `rmValPrepProg`. -/
def rmValHdr (h1 n m numC a : ℕ) : List ℕ :=
  let b1 := h1 + 12
  let h2 := b1 + (n + 1 + (m + m) + (m + m))
  let h3 := h2 + (1 + 1 + (m + m) + n + m + n)
  let h4 := h3 + n
  let h5 := b1 + phase1Space n m
  let h6 := h5 + (n + n)
  let h7 := h6 + (numC + 1 + 1 + n)
  let h8 := h7 + (m + m)
  let h9 := h5 + bucketSpace n m numC
  let lidPtr := h9 + a
  let stPtr := lidPtr + n
  let outE := stPtr + 6
  [numC, h4 + n, h4 + n + n + 1, h6, h6 + numC + 2, h8, h8 + numC + 2,
   lidPtr, h3, outE, stPtr, h9]

/-- Bundled dead blocks produced by `rmValPrepProg` inside `[h1 + 12, h9)` that are collapsed after
the component loop finishes. -/
def rmValPrepDeadMem (h1 : ℕ) (G : Graph) (numC : ℕ) (L : List ℕ) (N : ℕ → List ℕ) : Assn :=
  let b1 := h1 + 12
  let u_inc := G.n + 1 + (G.m + G.m) + (G.m + G.m)
  let u_ind := 1 + 1 + (G.m + G.m) + G.n + G.m + G.n
  let h2 := b1 + u_inc
  let h3 := h2 + u_ind
  let h4 := h3 + G.n
  let h5 := b1 + phase1Space G.n G.m
  let h6 := h5 + (G.n + G.n)
  let h7 := h6 + (numC + 1 + 1 + G.n)
  Assn.block b1 u_inc *
  Assn.block h2 u_ind *
  Assn.list h4 L *
  Assn.block (h4 + G.n + (numC + 1)) (G.n - numC) *
  Assn.block (h4 + G.n + G.n + 1 + start N numC) (G.m + G.m - start N numC) *
  Assn.block (h4 + G.n + G.n + 1 + (G.m + G.m)) (G.n + G.n + 1) *
  Assn.block h5 (G.n + G.n) *
  Assn.block h7 (G.m + G.m)

def rmValPrepDeadRest (h1 : ℕ) (G : Graph) (numC : ℕ) (L : List ℕ) (N : ℕ → List ℕ) : Assn :=
  let b1 := h1 + 12
  let h2 := b1 + (G.n + 1 + (G.m + G.m) + (G.m + G.m))
  let h3 := h2 + (1 + 1 + (G.m + G.m) + G.n + G.m + G.n)
  let h4 := h3 + G.n
  let h5 := b1 + phase1Space G.n G.m
  let h6 := h5 + (G.n + G.n)
  let h7 := h6 + (numC + 1 + 1 + G.n)
  Assn.block b1 (G.n + 1 + (G.m + G.m) + (G.m + G.m)) *
  Assn.list h4 L *
  Assn.block (h4 + G.n + (numC + 1)) (G.n - numC) *
  Assn.block (h4 + G.n + G.n + 1 + start N numC) (G.m + G.m - start N numC) *
  Assn.block (h4 + G.n + G.n + 1 + (G.m + G.m)) (G.n + G.n + 1) *
  Assn.block h5 (G.n + G.n) *
  Assn.block h7 (G.m + G.m)

/-- The 5 dead phase-1 blocks plus `Assn.adj (h4+G.n) ...`, bundled across `compactBucket`. -/
def rmValPrepP1Keep (h1 : ℕ) (G : Graph) (numC : ℕ) (_L : List ℕ) (N : ℕ → List ℕ) : Assn :=
  let b1 := h1 + 12
  let h2 := b1 + (G.n + 1 + (G.m + G.m) + (G.m + G.m))
  let h3 := h2 + (1 + 1 + (G.m + G.m) + G.n + G.m + G.n)
  let h4 := h3 + G.n
  Assn.block b1 (G.n + 1 + (G.m + G.m) + (G.m + G.m)) *
  Assn.block (h4 + G.n + (numC + 1)) (G.n - numC) *
  Assn.block (h4 + G.n + G.n + 1 + start N numC) (G.m + G.m - start N numC) *
  Assn.block (h4 + G.n + G.n + 1 + (G.m + G.m)) (G.n + G.n + 1) *
  Assn.adj (h4 + G.n) (h4 + G.n + G.n + 1) numC N

/-- Dead blocks plus the three adjacency structures preserved across `buildNamedX`/`copy`/`writeHdr`. -/
def rmValPrepAdjs (h1 : ℕ) (G : Graph) (numC : ℕ) (L : List ℕ) (N : ℕ → List ℕ) : Assn :=
  let b1 := h1 + 12
  let h2 := b1 + (G.n + 1 + (G.m + G.m) + (G.m + G.m))
  let h3 := h2 + (1 + 1 + (G.m + G.m) + G.n + G.m + G.n)
  let h4 := h3 + G.n
  let h5 := b1 + phase1Space G.n G.m
  let h6 := h5 + (G.n + G.n)
  let h7 := h6 + (numC + 1 + 1 + G.n)
  let h8 := h7 + (G.m + G.m)
  rmValPrepDeadRest h1 G numC L N *
  Assn.adj (h4 + G.n) (h4 + G.n + G.n + 1) numC N *
  Assn.adj h6 (h6 + numC + 2) (numC + 1) (adjOf (vertPairs L G.n numC)) *
  Assn.adj h8 (h8 + numC + 2) (numC + 1) (adjOf (edgePairs G L numC))

private lemma rmValPrepDead_combine (h1 : ℕ) (G : Graph) (numC : ℕ) (L : List ℕ) (N : ℕ → List ℕ) :
    let b1 := h1 + 12
    let h2 := b1 + (G.n + 1 + (G.m + G.m) + (G.m + G.m))
    Assn.block h2 (1 + 1 + (G.m + G.m) + G.n + G.m + G.n) * rmValPrepDeadRest h1 G numC L N =
      rmValPrepDeadMem h1 G numC L N := by
  dsimp only [rmValPrepDeadRest, rmValPrepDeadMem]
  ac_rfl

private lemma rmValPrepAdjs_combine (h1 : ℕ) (G : Graph) (numC : ℕ) (L : List ℕ) (N : ℕ → List ℕ) :
    let b1 := h1 + 12
    let h2 := b1 + (G.n + 1 + (G.m + G.m) + (G.m + G.m))
    let h3 := h2 + (1 + 1 + (G.m + G.m) + G.n + G.m + G.n)
    let h4 := h3 + G.n
    let h5 := b1 + phase1Space G.n G.m
    let h6 := h5 + (G.n + G.n)
    let h7 := h6 + (numC + 1 + 1 + G.n)
    let h8 := h7 + (G.m + G.m)
    rmValPrepP1Keep h1 G numC L N * Assn.list h4 L *
    Assn.block h5 (G.n + G.n) *
    Assn.adj h6 (h6 + numC + 2) (numC + 1) (adjOf (vertPairs L G.n numC)) *
    Assn.block h7 (G.m + G.m) *
    Assn.adj h8 (h8 + numC + 2) (numC + 1) (adjOf (edgePairs G L numC)) =
    rmValPrepAdjs h1 G numC L N := by
  dsimp only [rmValPrepP1Keep, rmValPrepAdjs, rmValPrepDeadRest]
  generalize Assn.block (h1 + 12) (G.n + 1 + (G.m + G.m) + (G.m + G.m)) = _A0
  generalize Assn.list (h1 + 12 + (G.n + 1 + (G.m + G.m) + (G.m + G.m)) +
      (1 + 1 + (G.m + G.m) + G.n + G.m + G.n) + G.n) L = _A1
  generalize Assn.block (h1 + 12 + (G.n + 1 + (G.m + G.m) + (G.m + G.m)) +
      (1 + 1 + (G.m + G.m) + G.n + G.m + G.n) + G.n + G.n + (numC + 1)) (G.n - numC) = _A2
  generalize Assn.block (h1 + 12 + (G.n + 1 + (G.m + G.m) + (G.m + G.m)) +
      (1 + 1 + (G.m + G.m) + G.n + G.m + G.n) + G.n + G.n + G.n + 1 + start N numC) (G.m + G.m - start N numC) = _A3
  generalize Assn.block (h1 + 12 + (G.n + 1 + (G.m + G.m) + (G.m + G.m)) +
      (1 + 1 + (G.m + G.m) + G.n + G.m + G.n) + G.n + G.n + G.n + 1 + (G.m + G.m)) (G.n + G.n + 1) = _A4
  generalize Assn.adj (h1 + 12 + (G.n + 1 + (G.m + G.m) + (G.m + G.m)) +
      (1 + 1 + (G.m + G.m) + G.n + G.m + G.n) + G.n + G.n)
      (h1 + 12 + (G.n + 1 + (G.m + G.m) + (G.m + G.m)) +
      (1 + 1 + (G.m + G.m) + G.n + G.m + G.n) + G.n + G.n + G.n + 1) numC N = _A5
  generalize Assn.block (h1 + 12 + phase1Space G.n G.m) (G.n + G.n) = _A6
  generalize Assn.adj (h1 + 12 + phase1Space G.n G.m + (G.n + G.n))
      (h1 + 12 + phase1Space G.n G.m + (G.n + G.n) + numC + 2) (numC + 1) (adjOf (vertPairs L G.n numC)) = _A7
  generalize Assn.block (h1 + 12 + phase1Space G.n G.m + (G.n + G.n) + (numC + 1 + 1 + G.n)) (G.m + G.m) = _A8
  generalize Assn.adj (h1 + 12 + phase1Space G.n G.m + (G.n + G.n) + (numC + 1 + 1 + G.n) + (G.m + G.m))
      (h1 + 12 + phase1Space G.n G.m + (G.n + G.n) + (numC + 1 + 1 + G.n) + (G.m + G.m) + numC + 2)
      (numC + 1) (adjOf (edgePairs G L numC)) = _A9
  ac_rfl

private lemma rmValPrepAdjs_with_h2 (h1 : ℕ) (G : Graph) (numC : ℕ) (L : List ℕ) (N : ℕ → List ℕ) :
    let b1 := h1 + 12
    let h2 := b1 + (G.n + 1 + (G.m + G.m) + (G.m + G.m))
    let h3 := h2 + (1 + 1 + (G.m + G.m) + G.n + G.m + G.n)
    let h4 := h3 + G.n
    let h5 := b1 + phase1Space G.n G.m
    let h6 := h5 + (G.n + G.n)
    let h7 := h6 + (numC + 1 + 1 + G.n)
    let h8 := h7 + (G.m + G.m)
    Assn.block h2 (1 + 1 + (G.m + G.m) + G.n + G.m + G.n) * rmValPrepAdjs h1 G numC L N =
      rmValPrepDeadMem h1 G numC L N *
      Assn.adj (h4 + G.n) (h4 + G.n + G.n + 1) numC N *
      Assn.adj h6 (h6 + numC + 2) (numC + 1) (adjOf (vertPairs L G.n numC)) *
      Assn.adj h8 (h8 + numC + 2) (numC + 1) (adjOf (edgePairs G L numC)) := by
  dsimp only [rmValPrepAdjs]
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, rmValPrepDead_combine]

/-- Collapses ALL memory allocated by `rmValPrepProg` in `[h1, hp0)` into `Assn.block h1 (hp0 - h1)`,
given `J.encode` (plus trailing pad block), `X_J`, `stPtr[0..3]`, and the loop's preserved arrays. -/
theorem rmValPrep_collapse_block {h1 M a numC : ℕ} {G : Graph} {L embRList lid' X_J : List ℕ}
    {N : ℕ → List ℕ} {J : Graph} {st0 st1 st2 st3 : ℕ}
    (hL : L.length = G.n) (hnumC : numC ≤ G.n) (hstart : start N numC ≤ G.m + G.m)
    (hemb : embRList.length = G.n) (hlid : lid'.length = G.n) (hXJ : X_J.length = a)
    (hJm : J.m ≤ G.m + G.n * (M * M)) :
    let b1 := h1 + 12
    let h2 := b1 + (G.n + 1 + (G.m + G.m) + (G.m + G.m))
    let h3 := h2 + (1 + 1 + (G.m + G.m) + G.n + G.m + G.n)
    let h4 := h3 + G.n
    let h5 := b1 + phase1Space G.n G.m
    let h6 := h5 + (G.n + G.n)
    let h7 := h6 + (numC + 1 + 1 + G.n)
    let h8 := h7 + (G.m + G.m)
    let h9 := h5 + bucketSpace G.n G.m numC
    let lidPtr := h9 + a
    let stPtr := lidPtr + G.n
    let jPtr := stPtr + 4
    let cap := G.m + G.n * (M * M)
    let hp0 := h1 + rmValPrepSpace M G.n G.m a numC
    Assn.list h1 (rmValHdr h1 G.n G.m numC a) *
    rmValPrepDeadMem h1 G numC L N *
    Assn.list h3 embRList *
    Assn.adj (h4 + G.n) (h4 + G.n + G.n + 1) numC N *
    Assn.adj h6 (h6 + numC + 2) (numC + 1) (adjOf (vertPairs L G.n numC)) *
    Assn.adj h8 (h8 + numC + 2) (numC + 1) (adjOf (edgePairs G L numC)) *
    Assn.list h9 X_J *
    Assn.list lidPtr lid' *
    (stPtr ↦ st0) * (stPtr + 1 ↦ st1) * (stPtr + 2 ↦ st2) * (stPtr + 3 ↦ st3) *
    Assn.list jPtr J.encode *
    Assn.block (jPtr + J.encode.length) (cap + cap - (J.m + J.m)) ≤
    Assn.block h1 (hp0 - h1) := by
  intro b1 h2 h3 h4 h5 h6 h7 h8 h9 lidPtr stPtr jPtr cap hp0
  have hVsum : start (adjOf (vertPairs L G.n numC)) (numC + 1) = G.n := by
    have h2' := start_adjOf_eq (E := vertPairs L G.n numC) (n := numC + 1)
      (fun p hp => by
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp hp
        dsimp only; split_ifs with hlt <;> wr_omega)
    have hlen : (vertPairs L G.n numC).length = G.n := by simp [vertPairs]
    wr_omega
  have hEsum : start (adjOf (edgePairs G L numC)) (numC + 1) = G.m := by
    have h2' := start_adjOf_eq (E := edgePairs G L numC) (n := numC + 1)
      (fun p hp => by
        obtain ⟨e, _, rfl⟩ := List.mem_map.mp hp
        dsimp only [edgeOwner]
        split_ifs <;> wr_omega)
    have hlen : (edgePairs G L numC).length = G.m := by simp [edgePairs, Graph.m]
    wr_omega
  have hJlen : J.encode.length = 2 + (J.m + J.m) := by rw [graph_encode_length]; wr_omega
  unfold rmValPrepDeadMem
  dsimp only
  have hst4 : (stPtr ↦ st0) * (stPtr + 1 ↦ st1) * (stPtr + 2 ↦ st2) * (stPtr + 3 ↦ st3) ≤
      Assn.block stPtr 4 := by
    calc _ ≤ Assn.block stPtr 1 * Assn.block (stPtr + 1) 1 * Assn.block (stPtr + 2) 1 *
              Assn.block (stPtr + 3) 1 := by
          gcongr <;> exact pt_le_block_rv _ _
      _ = Assn.block stPtr 4 := by
          rw [block_merge_rv (by wr_omega), block_merge_rv (by wr_omega), block_merge_rv (by wr_omega)]
  have hJblk : Assn.list jPtr J.encode * Assn.block (jPtr + J.encode.length) (cap + cap - (J.m + J.m)) ≤
      Assn.block jPtr (2 + (cap + cap)) := by
    calc _ ≤ Assn.block jPtr J.encode.length *
              Assn.block (jPtr + J.encode.length) (cap + cap - (J.m + J.m)) := by
          gcongr; exact Assn.list_le_block rfl
      _ = Assn.block jPtr (2 + (cap + cap)) := by
          rw [block_merge_rv (by wr_omega)]; congr 1; wr_omega
  have hhdr : Assn.list h1 (rmValHdr h1 G.n G.m numC a) ≤ Assn.block h1 12 :=
    Assn.list_le_block (by simp [rmValHdr])
  have hstep1 :
      Assn.list h1 (rmValHdr h1 G.n G.m numC a) *
      (Assn.block b1 (G.n + 1 + (G.m + G.m) + (G.m + G.m)) *
       Assn.block h2 (1 + 1 + (G.m + G.m) + G.n + G.m + G.n) *
       Assn.list h4 L *
       Assn.block (h4 + G.n + (numC + 1)) (G.n - numC) *
       Assn.block (h4 + G.n + G.n + 1 + start N numC) (G.m + G.m - start N numC) *
       Assn.block (h4 + G.n + G.n + 1 + (G.m + G.m)) (G.n + G.n + 1) *
       Assn.block h5 (G.n + G.n) *
       Assn.block h7 (G.m + G.m)) *
      Assn.list h3 embRList *
      Assn.adj (h4 + G.n) (h4 + G.n + G.n + 1) numC N *
      Assn.adj h6 (h6 + numC + 2) (numC + 1) (adjOf (vertPairs L G.n numC)) *
      Assn.adj h8 (h8 + numC + 2) (numC + 1) (adjOf (edgePairs G L numC)) *
      Assn.list h9 X_J *
      Assn.list lidPtr lid' *
      (stPtr ↦ st0) * (stPtr + 1 ↦ st1) * (stPtr + 2 ↦ st2) * (stPtr + 3 ↦ st3) *
      Assn.list jPtr J.encode *
      Assn.block (jPtr + J.encode.length) (cap + cap - (J.m + J.m)) ≤
      Assn.block h1 12 *
      Assn.block b1 (G.n + 1 + (G.m + G.m) + (G.m + G.m)) *
      Assn.block h2 (1 + 1 + (G.m + G.m) + G.n + G.m + G.n) *
      Assn.block h3 G.n *
      Assn.block h4 G.n *
      Assn.block (h4 + G.n) (numC + 1) *
      Assn.block (h4 + G.n + (numC + 1)) (G.n - numC) *
      Assn.block (h4 + G.n + G.n + 1) (start N numC) *
      Assn.block (h4 + G.n + G.n + 1 + start N numC) (G.m + G.m - start N numC) *
      Assn.block (h4 + G.n + G.n + 1 + (G.m + G.m)) (G.n + G.n + 1) *
      Assn.block h5 (G.n + G.n) *
      Assn.block h6 (numC + 1 + 1) *
      Assn.block (h6 + numC + 2) G.n *
      Assn.block h7 (G.m + G.m) *
      Assn.block h8 (numC + 1 + 1) *
      Assn.block (h8 + numC + 2) G.m *
      Assn.block h9 a *
      Assn.block lidPtr G.n *
      Assn.block stPtr 4 *
      Assn.block jPtr (2 + (cap + cap)) := by
    have hA1 := adj_le_block_rv (offPtr := h4 + G.n) (listPtr := h4 + G.n + G.n + 1) (n := numC) (F := N)
    have hA2 := adj_le_block_rv (offPtr := h6) (listPtr := h6 + numC + 2) (n := numC + 1)
      (F := adjOf (vertPairs L G.n numC))
    rw [hVsum] at hA2
    have hA3 := adj_le_block_rv (offPtr := h8) (listPtr := h8 + numC + 2) (n := numC + 1)
      (F := adjOf (edgePairs G L numC))
    rw [hEsum] at hA3
    have hL' : Assn.list h4 L ≤ Assn.block h4 G.n := Assn.list_le_block hL
    have hemb' : Assn.list h3 embRList ≤ Assn.block h3 G.n := Assn.list_le_block hemb
    have hXJ' : Assn.list h9 X_J ≤ Assn.block h9 a := Assn.list_le_block hXJ
    have hlid' : Assn.list lidPtr lid' ≤ Assn.block lidPtr G.n := Assn.list_le_block hlid
    calc _ = Assn.list h1 (rmValHdr h1 G.n G.m numC a) *
          Assn.block b1 (G.n + 1 + (G.m + G.m) + (G.m + G.m)) *
          Assn.block h2 (1 + 1 + (G.m + G.m) + G.n + G.m + G.n) *
          Assn.list h3 embRList *
          Assn.list h4 L *
          Assn.adj (h4 + G.n) (h4 + G.n + G.n + 1) numC N *
          Assn.block (h4 + G.n + (numC + 1)) (G.n - numC) *
          Assn.block (h4 + G.n + G.n + 1 + start N numC) (G.m + G.m - start N numC) *
          Assn.block (h4 + G.n + G.n + 1 + (G.m + G.m)) (G.n + G.n + 1) *
          Assn.block h5 (G.n + G.n) *
          Assn.adj h6 (h6 + numC + 2) (numC + 1) (adjOf (vertPairs L G.n numC)) *
          Assn.block h7 (G.m + G.m) *
          Assn.adj h8 (h8 + numC + 2) (numC + 1) (adjOf (edgePairs G L numC)) *
          Assn.list h9 X_J *
          Assn.list lidPtr lid' *
          ((stPtr ↦ st0) * (stPtr + 1 ↦ st1) * (stPtr + 2 ↦ st2) * (stPtr + 3 ↦ st3)) *
          (Assn.list jPtr J.encode * Assn.block (jPtr + J.encode.length) (cap + cap - (J.m + J.m))) := by
            ac_rfl
      _ ≤ Assn.block h1 12 *
          Assn.block b1 (G.n + 1 + (G.m + G.m) + (G.m + G.m)) *
          Assn.block h2 (1 + 1 + (G.m + G.m) + G.n + G.m + G.n) *
          Assn.block h3 G.n *
          Assn.block h4 G.n *
          (Assn.block (h4 + G.n) (numC + 1) * Assn.block (h4 + G.n + G.n + 1) (start N numC)) *
          Assn.block (h4 + G.n + (numC + 1)) (G.n - numC) *
          Assn.block (h4 + G.n + G.n + 1 + start N numC) (G.m + G.m - start N numC) *
          Assn.block (h4 + G.n + G.n + 1 + (G.m + G.m)) (G.n + G.n + 1) *
          Assn.block h5 (G.n + G.n) *
          (Assn.block h6 (numC + 1 + 1) * Assn.block (h6 + numC + 2) G.n) *
          Assn.block h7 (G.m + G.m) *
          (Assn.block h8 (numC + 1 + 1) * Assn.block (h8 + numC + 2) G.m) *
          Assn.block h9 a *
          Assn.block lidPtr G.n *
          Assn.block stPtr 4 *
          Assn.block jPtr (2 + (cap + cap)) := by
            gcongr
      _ = _ := by ac_rfl
  refine le_trans hstep1 (le_of_eq ?_)
  have hm1 : h1 + 12 = b1 := rfl
  have hm2 : b1 + (G.n + 1 + (G.m + G.m) + (G.m + G.m)) = h2 := rfl
  have hm3 : h2 + (1 + 1 + (G.m + G.m) + G.n + G.m + G.n) = h3 := rfl
  have hm4 : h3 + G.n = h4 := rfl
  have hm5 : h4 + G.n + (numC + 1) + (G.n - numC) = h4 + G.n + G.n + 1 := by wr_omega
  have hm6 : h4 + G.n + G.n + 1 + start N numC + (G.m + G.m - start N numC) =
      h4 + G.n + G.n + 1 + (G.m + G.m) := by wr_omega
  have hm7 : h4 + G.n + G.n + 1 + (G.m + G.m) + (G.n + G.n + 1) = h5 := by
    dsimp only [h5, h4, h3, h2, phase1Space]; wr_omega
  have hm8 : h5 + (G.n + G.n) = h6 := rfl
  have hm9 : h6 + (numC + 1 + 1) + G.n = h7 := by dsimp only [h7]; wr_omega
  have hm10 : h7 + (G.m + G.m) = h8 := rfl
  have hm11 : h8 + (numC + 1 + 1) + G.m = h9 := by
    dsimp only [h9, h8, h7, h6, bucketSpace]; wr_omega
  have hm12 : h9 + a = lidPtr := rfl
  have hm13 : lidPtr + G.n = stPtr := rfl
  have hm14 : stPtr + 4 = jPtr := rfl
  repeat (rw [block_merge_rv (by wr_omega)])
  congr 1
  dsimp only [hp0, rmValPrepSpace, phase1Space, bucketSpace, cap]
  wr_omega

/-- Writes the 12-word control header at `h1 + 0 .. h1 + 11` and 4-word loop state at `stPtr + 0 .. stPtr + 3`. -/
wram_def rmValWriteHdrProg (h1, numC, noff, nlist, voff, vlist, eoff, elist, lidPtr, embR, outE, stPtr, xJPtr, crN, crM, hp0) {
  mem[stPtr] := crN
  mem[stPtr + 1] := crM
  mem[stPtr + 2] := hp0
  mem[stPtr + 3] := 0
  mem[h1] := numC
  mem[h1 + 1] := noff
  mem[h1 + 2] := nlist
  mem[h1 + 3] := voff
  mem[h1 + 4] := vlist
  mem[h1 + 5] := eoff
  mem[h1 + 6] := elist
  mem[h1 + 7] := lidPtr
  mem[h1 + 8] := embR
  mem[h1 + 9] := outE
  mem[h1 + 10] := stPtr
  mem[h1 + 11] := xJPtr
  return 0
}

structure RmValHdrArgs where
  h1 : ℕ
  numC : ℕ
  noff : ℕ
  nlist : ℕ
  voff : ℕ
  vlist : ℕ
  eoff : ℕ
  elist : ℕ
  lidPtr : ℕ
  embR : ℕ
  outE : ℕ
  stPtr : ℕ
  xJPtr : ℕ
  crN : ℕ
  crM : ℕ
  hp0 : ℕ

def rmValWriteHdrSpec (w : ℕ) : Spec RmValHdrArgs where
  pre := fun x args =>
    ⌜args = [x.h1, x.numC, x.noff, x.nlist, x.voff, x.vlist, x.eoff, x.elist, x.lidPtr,
        x.embR, x.outE, x.stPtr, x.xJPtr, x.crN, x.crM, x.hp0] ∧
      x.h1 + 12 < 2 ^ w ∧ x.stPtr + 4 < 2 ^ w ∧ 12 < 2 ^ w⌝ *
    Assn.free x.h1 12 * Assn.free x.stPtr 4
  post := fun x args res =>
    ⌜args = [x.h1, x.numC, x.noff, x.nlist, x.voff, x.vlist, x.eoff, x.elist, x.lidPtr,
        x.embR, x.outE, x.stPtr, x.xJPtr, x.crN, x.crM, x.hp0] ∧ res = 0⌝ *
    Assn.list x.h1 [x.numC, x.noff, x.nlist, x.voff, x.vlist, x.eoff, x.elist,
        x.lidPtr, x.embR, x.outE, x.stPtr, x.xJPtr] *
    (x.stPtr ↦ x.crN) * (x.stPtr + 1 ↦ x.crM) * (x.stPtr + 2 ↦ x.hp0) * (x.stPtr + 3 ↦ 0)

theorem rmValWriteHdr_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hproc : prog.procs[f]? = some rmValWriteHdrProg) :
    Meets w prog f ((rmValWriteHdrSpec w).withCost fun _ _ => 120) := by
  sep_enter x with hh1W hstW hw12
  sep_apply (show Assn.free x.stPtr 4 =
      (x.stPtr ↦ 0) * (x.stPtr + 1 ↦ 0) * (x.stPtr + 2 ↦ 0) * (x.stPtr + 3 ↦ 0) by
    simp [Assn.free, Assn.list, List.replicate_succ, mul_assoc])
  sep_apply (show Assn.free x.h1 12 =
      (x.h1 ↦ 0) * (x.h1 + 1 ↦ 0) * (x.h1 + 2 ↦ 0) * (x.h1 + 3 ↦ 0) *
      (x.h1 + 4 ↦ 0) * (x.h1 + 5 ↦ 0) * (x.h1 + 6 ↦ 0) * (x.h1 + 7 ↦ 0) *
      (x.h1 + 8 ↦ 0) * (x.h1 + 9 ↦ 0) * (x.h1 + 10 ↦ 0) * (x.h1 + 11 ↦ 0) by
    simp [Assn.free, Assn.list, List.replicate_succ, mul_assoc])
  sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step
  sep_apply (show (x.h1 ↦ x.numC) * (x.h1 + 1 ↦ x.noff) * (x.h1 + 2 ↦ x.nlist) * (x.h1 + 3 ↦ x.voff) *
      (x.h1 + 4 ↦ x.vlist) * (x.h1 + 5 ↦ x.eoff) * (x.h1 + 6 ↦ x.elist) * (x.h1 + 7 ↦ x.lidPtr) *
      (x.h1 + 8 ↦ x.embR) * (x.h1 + 9 ↦ x.outE) * (x.h1 + 10 ↦ x.stPtr) * (x.h1 + 11 ↦ x.xJPtr) =
      Assn.list x.h1 [x.numC, x.noff, x.nlist, x.voff, x.vlist, x.eoff, x.elist,
        x.lidPtr, x.embR, x.outE, x.stPtr, x.xJPtr] by
    simp [Assn.list, mul_assoc])
  sep_step

/-- Part 1 of `rmValPrepProg`: runs `compactPhase1` and `compactBucket`, returning `numC`. -/
wram_def rmValPrep1Prog (phase1P bucketP : ℕ) (g, mPtr, h1) {
  n := mem[g]
  m := mem[g + 1]
  b1 := h1 + 12
  numC := phase1P(g, n, m, mPtr, b1)
  h2 := b1 + n + 4 * m + 1
  h3 := h2 + 2 * n + 3 * m + 2
  h4 := h3 + n
  h5 := h4 + 4 * n + 2 * m + 2
  h9 := bucketP(g + 2, n, m, h4, numC, h5)
  return numC
}

def rmValPrep1Spec (w : ℕ) : Spec (Graph × List ℕ × ℕ × ℕ) where
  pre := fun (G, M_1, h1, r) args => ⨆ (g : ℕ) (mPtr : ℕ),
    ⌜args = [g, mPtr, h1] ∧
      G.IsValid ∧ M_1.length = G.n ∧
      g + G.encode.length < 2 ^ w ∧
      h1 + 12 + phase1Space G.n G.m + bucketSpace G.n G.m G.n + r < 2 ^ w ∧
      2 < 2 ^ w⌝ *
    Assn.list g G.encode * Assn.list mPtr M_1 *
    Assn.free (h1 + 12) (phase1Space G.n G.m + bucketSpace G.n G.m G.n + r) *
    $ ((phase1Cost G.n G.m G.n + bucketCost G.n G.m G.n + 80 : ℕ) : ℤ)
  post := fun (G, M_1, h1, r) args numC =>
    ⨆ (g : ℕ) (mPtr : ℕ) (L : List ℕ) (N : ℕ → List ℕ),
    let C_R := Wram.inducedGraph G M_1
    let embRList := embRListStep (Wram.inducedOrigV G M_1) G.n C_R.n
    let b1 := h1 + 12
    let h2 := b1 + (G.n + 1 + (G.m + G.m) + (G.m + G.m))
    let u_ind := 1 + 1 + (G.m + G.m) + G.n + G.m + G.n
    let h3 := h2 + u_ind
    let h5 := b1 + phase1Space G.n G.m
    let h9 := h5 + bucketSpace G.n G.m numC
    ⌜args = [g, mPtr, h1] ∧
      Wram.IsCompOff G (Wram.markSet M_1) numC L N ∧
      start N numC ≤ G.m + G.m⌝ *
    Assn.list g G.encode * Assn.list mPtr M_1 *
    rmValPrepAdjs h1 G numC L N *
    (h2 ↦ C_R.n) * (h2 + 1 ↦ C_R.m) *
    Assn.list (h2 + 2) (edgeCells C_R.edges) *
    Assn.block (h2 + 2 + (C_R.m + C_R.m)) (u_ind - (2 + (C_R.m + C_R.m))) *
    Assn.list h3 embRList *
    Assn.free h9 (bucketSpace G.n G.m G.n - bucketSpace G.n G.m numC + r)

theorem rmValPrep1_meets {w : ℕ} {prog : Program} {f phase1P bucketP : ℕ}
    (hproc : prog.procs[f]? = some (rmValPrep1Prog phase1P bucketP))
    (hph1 : Meets w prog phase1P (compactPhase1Spec w))
    (hbuck : Meets w prog bucketP (compactBucketSpec w)) :
    Meets w prog f (rmValPrep1Spec w) := by
  sep_enter ⟨G, M_1, h1, r⟩ with hG hM1len hgW hh1W hw2
  have hh_lin : h1 + 12 + 10 * G.n + 10 * G.m + 8 < 2 ^ w := by
    unfold phase1Space bucketSpace at hh1W; wr_omega
  have hg2 : g + 2 < 2 ^ w := by have := graph_encode_length G; wr_omega
  sep_apply Wram.list_encode_eq g G
  sep_step -- n := mem[g]
  sep_step -- m := mem[g + 1]
  sep_apply (Wram.list_encode_eq g G).symm
  sep_step -- b1 := h1 + 12
  sep_apply free_split_rv (h1 + 12) (phase1Space G.n G.m) (bucketSpace G.n G.m G.n + r)
  sep_step from (G, M_1, h1 + 12) with hComp hstart -- numC := phase1P(...)
  dsimp only [rmValPrep1Spec]
  generalize hCR_def : Wram.inducedGraph G M_1 = C_R
  generalize hemb_def : embRListStep (Wram.inducedOrigV G M_1) G.n C_R.n = embRList
  have hCR_n : C_R.n ≤ G.n := by
    rw [← hCR_def]
    simp only [Wram.inducedGraph, Wram.subGraph, Wram.subOrigV]
    exact le_trans (List.length_filter_le _ _) (by rw [List.length_range])
  have hph1_ct : phase1Cost G.n G.m C_R.n ≤ phase1Cost G.n G.m G.n := by
    unfold phase1Cost; wr_omega
  have hL_len : L.length = G.n := hComp.1
  have hnumC_le : numC ≤ G.n := hComp.2.1
  have hbuck_sp_le : bucketSpace G.n G.m numC ≤ bucketSpace G.n G.m G.n := by
    unfold bucketSpace; wr_omega
  wr_set u_inc := G.n + 1 + (G.m + G.m) + (G.m + G.m)
  wr_set u_ind := 1 + 1 + (G.m + G.m) + G.n + G.m + G.n
  wr_set h2_0 := h1 + 12 + u_inc
  wr_set h3_0 := h2_0 + u_ind
  wr_set h4_0 := h3_0 + G.n
  wr_set h5_0 := h1 + 12 + phase1Space G.n G.m
  have hp1_keep : Assn.block (h1 + 12) u_inc *
      Assn.block (h4_0 + G.n + (numC + 1)) (G.n - numC) *
      Assn.block (h4_0 + G.n + G.n + 1 + start N numC) (G.m + G.m - start N numC) *
      Assn.block (h4_0 + G.n + G.n + 1 + (G.m + G.m)) (G.n + G.n + 1) *
      Assn.adj (h4_0 + G.n) (h4_0 + G.n + G.n + 1) numC N =
      rmValPrepP1Keep h1 G numC L N := rfl
  sep_apply hp1_keep
  sep_step -- h2
  sep_step -- h3
  sep_step -- h4
  sep_step -- h5
  have hh2_eq : h2 = h2_0 := by dsimp only [h2_0, u_inc] at *; wr_omega
  have hh3_eq : h3 = h3_0 := by dsimp only [h3_0, h2_0, u_inc, u_ind] at *; wr_omega
  have hh4_eq : h4 = h4_0 := by dsimp only [h4_0, h3_0, h2_0, u_inc, u_ind] at *; wr_omega
  have hh5_eq : h5 = h5_0 := by dsimp only [h5_0, h4_0, h3_0, h2_0, phase1Space, u_inc, u_ind] at *; wr_omega
  subst hh2_eq; subst hh3_eq; subst hh4_eq; subst hh5_eq
  have hrem_eq : bucketSpace G.n G.m G.n + r =
      bucketSpace G.n G.m numC + (bucketSpace G.n G.m G.n - bucketSpace G.n G.m numC + r) := by wr_omega
  sep_apply (congrArg (Assn.free h5_0) hrem_eq)
  sep_apply free_split_rv h5_0 (bucketSpace G.n G.m numC) _
  have hGenc : G.encode = [G.n, G.m] ++ edgeCells G.edges := by
    simp [Graph.encode, Graph.m, encPairs, edgeCells]
  sep_apply (show Assn.list g G.encode = Assn.list g [G.n, G.m] * Assn.list (g + 2) (edgeCells G.edges) by
    rw [hGenc, Assn.list_append]; rfl)
  sep_step from (G, L, numC, h5_0) -- h9 := bucketP(...)
  subst hh9
  sep_apply (show Assn.list g [G.n, G.m] * Assn.list (g + 2) (edgeCells G.edges) = Assn.list g G.encode by
    rw [hGenc, Assn.list_append]; rfl)
  sep_apply (rmValPrepAdjs_combine h1 G numC L N)
  have hbuck_le : bucketCost G.n G.m numC ≤ bucketCost G.n G.m G.n := by
    unfold bucketCost adjBuildCost; wr_omega
  sep_step -- return numC

/-- Part 2 of `rmValPrepProg`: copies `C_R.edges` into `outE`, computes `cap` and `hp0`,
and writes the 12-word header and `stPtr[0..3]`, returning `hp0`. -/
wram_def rmValPrep2Prog (copyP writeHdrP : ℕ)
    (h1, numC, n, m, m2, h2, h3, h4, h6, h8, h9, lidPtr, stPtr, outE) {
  crN := mem[h2]
  crM := mem[h2 + 1]
  d2 := copyP(h2 + 2, outE, crM + crM)
  cap := m + n * m2
  hp0 := outE + cap + cap
  d3 := writeHdrP(h1, numC, h4 + n, h4 + n + n + 1, h6, h6 + numC + 2, h8, h8 + numC + 2,
    lidPtr, h3, outE, stPtr, h9, crN, crM, hp0)
  return hp0
}

structure RmValPrep2Args where
  G : Graph
  C_R : Graph
  M : ℕ
  a : ℕ
  numC : ℕ
  h1 : ℕ
  L : List ℕ
  N : ℕ → List ℕ
  r : ℕ

def rmValPrep2Spec (w : ℕ) : Spec RmValPrep2Args where
  pre := fun x args =>
    let G := x.G; let C_R := x.C_R; let M := x.M; let a := x.a
    let numC := x.numC; let h1 := x.h1; let L := x.L; let N := x.N
    let b1 := h1 + 12
    let h2 := b1 + (G.n + 1 + (G.m + G.m) + (G.m + G.m))
    let u_ind := 1 + 1 + (G.m + G.m) + G.n + G.m + G.n
    let h3 := h2 + u_ind
    let h4 := h3 + G.n
    let h5 := b1 + phase1Space G.n G.m
    let h6 := h5 + (G.n + G.n)
    let h7 := h6 + (numC + 1 + 1 + G.n)
    let h8 := h7 + (G.m + G.m)
    let h9 := h5 + bucketSpace G.n G.m numC
    let lidPtr := h9 + a
    let stPtr := lidPtr + G.n
    let outE := stPtr + 6
    let cap := G.m + G.n * (M * M)
    ⌜args = [h1, numC, G.n, G.m, M * M, h2, h3, h4, h6, h8, h9, lidPtr, stPtr, outE] ∧
      C_R.m ≤ G.m ∧ numC ≤ G.n ∧
      h1 + rmValPrepSpace M G.n G.m a numC + x.r < 2 ^ w ∧
      M * M < 2 ^ w ∧ 12 < 2 ^ w⌝ *
    Assn.free h1 12 *
    rmValPrepAdjs h1 G numC L N *
    (h2 ↦ C_R.n) * (h2 + 1 ↦ C_R.m) *
    Assn.list (h2 + 2) (edgeCells C_R.edges) *
    Assn.block (h2 + 2 + (C_R.m + C_R.m)) (u_ind - (2 + (C_R.m + C_R.m))) *
    Assn.free stPtr 4 * Assn.free (stPtr + 4) 2 *
    Assn.free outE (cap + cap) *
    Assn.free (outE + (cap + cap)) x.r *
    $ ((17 * (G.m + G.m) + 200 : ℕ) : ℤ)
  post := fun x args hp0 =>
    let G := x.G; let C_R := x.C_R; let M := x.M; let a := x.a
    let numC := x.numC; let h1 := x.h1; let L := x.L; let N := x.N
    let b1 := h1 + 12
    let h2 := b1 + (G.n + 1 + (G.m + G.m) + (G.m + G.m))
    let h3 := h2 + (1 + 1 + (G.m + G.m) + G.n + G.m + G.n)
    let h4 := h3 + G.n
    let h5 := b1 + phase1Space G.n G.m
    let h6 := h5 + (G.n + G.n)
    let h7 := h6 + (numC + 1 + 1 + G.n)
    let h8 := h7 + (G.m + G.m)
    let h9 := h5 + bucketSpace G.n G.m numC
    let lidPtr := h9 + a
    let stPtr := lidPtr + G.n
    let outE := stPtr + 6
    let cap := G.m + G.n * (M * M)
    ⌜args = [h1, numC, G.n, G.m, M * M, h2, h3, h4, h6, h8, h9, lidPtr, stPtr, outE] ∧
      hp0 = h1 + rmValPrepSpace M G.n G.m a numC⌝ *
    Assn.list h1 (rmValHdr h1 G.n G.m numC a) *
    rmValPrepDeadMem h1 G numC L N *
    Assn.adj (h4 + G.n) (h4 + G.n + G.n + 1) numC N *
    Assn.adj h6 (h6 + numC + 2) (numC + 1) (adjOf (vertPairs L G.n numC)) *
    Assn.adj h8 (h8 + numC + 2) (numC + 1) (adjOf (edgePairs G L numC)) *
    (stPtr ↦ C_R.n) * (stPtr + 1 ↦ C_R.m) * (stPtr + 2 ↦ hp0) * (stPtr + 3 ↦ 0) *
    (stPtr + 4 ↦ 0) * (stPtr + 5 ↦ 0) *
    Assn.list outE (Wram.padList (cap + cap) (edgeCells C_R.edges)) *
    Assn.free hp0 x.r

theorem rmValPrep2_meets {w : ℕ} {prog : Program} {f copyP writeHdrP : ℕ}
    (hproc : prog.procs[f]? = some (rmValPrep2Prog copyP writeHdrP))
    (hcopy : Meets w prog copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10))
    (hwhdr : Meets w prog writeHdrP ((rmValWriteHdrSpec w).withCost fun _ _ => 120)) :
    Meets w prog f (rmValPrep2Spec w) := by
  sep_enter x with hCRm hnumC hhpW hM2W hw12
  rcases x with ⟨G, C_R, M, a, numC, h1, L, N, r⟩
  dsimp only at hCRm hnumC hhpW hM2W hw12 ⊢
  wr_set b1 := h1 + 12
  wr_set u_inc := G.n + 1 + (G.m + G.m) + (G.m + G.m)
  wr_set u_ind := 1 + 1 + (G.m + G.m) + G.n + G.m + G.n
  wr_set h2 := b1 + u_inc
  wr_set h3 := h2 + u_ind
  wr_set h4 := h3 + G.n
  wr_set h5 := b1 + phase1Space G.n G.m
  wr_set h6 := h5 + (G.n + G.n)
  wr_set h7 := h6 + (numC + 1 + 1 + G.n)
  wr_set h8 := h7 + (G.m + G.m)
  wr_set h9 := h5 + bucketSpace G.n G.m numC
  wr_set lidPtr := h9 + a
  wr_set stPtr := lidPtr + G.n
  wr_set outE := stPtr + 6
  wr_set cap := G.m + G.n * (M * M)
  have houtE_cap : outE + (cap + cap) = h1 + rmValPrepSpace M G.n G.m a numC := by
    dsimp only [outE, stPtr, lidPtr, h9, h5, b1, rmValPrepSpace, cap]; wr_omega
  have hcrE_len : (edgeCells C_R.edges).length = C_R.m + C_R.m := by
    rw [length_edgeCells]; unfold Graph.m; wr_omega
  have hcap_ge : C_R.m + C_R.m ≤ cap + cap := by dsimp only [cap]; wr_omega
  have hh2_lt : h2 + 2 + (C_R.m + C_R.m) < 2 ^ w := by
    have : h2 + 2 + (C_R.m + C_R.m) ≤ h1 + rmValPrepSpace M G.n G.m a numC := by
      dsimp only [h2, b1, u_inc, rmValPrepSpace, phase1Space, bucketSpace]; wr_omega
    wr_linarith only [this, hhpW]
  have houtE_lt : outE + (C_R.m + C_R.m) < 2 ^ w := by wr_linarith only [houtE_cap, hcap_ge, hhpW]
  sep_step -- crN := mem[h2]
  sep_step -- crM := mem[h2 + 1]
  have hfree_outE : Assn.free outE (cap + cap) =
      Assn.list outE (List.replicate (C_R.m + C_R.m) 0) *
      Assn.list (outE + (C_R.m + C_R.m)) (List.replicate (cap + cap - (C_R.m + C_R.m)) 0) := by
    rw [show cap + cap = (C_R.m + C_R.m) + (cap + cap - (C_R.m + C_R.m)) by wr_omega, free_split_rv]
    simp only [Assn.free, Nat.add_sub_cancel_left]
  sep_apply hfree_outE
  sep_step from (edgeCells C_R.edges, List.replicate (C_R.m + C_R.m) 0) -- d2 := copyP(...)
  sep_apply (show Assn.list outE (edgeCells C_R.edges) *
      Assn.list (outE + (C_R.m + C_R.m)) (List.replicate (cap + cap - (C_R.m + C_R.m)) 0) =
      Assn.list outE (Wram.padList (cap + cap) (edgeCells C_R.edges)) by
    unfold Wram.padList; rw [Assn.list_append, hcrE_len])
  have hh2_blk : (h2 ↦ C_R.n) * (h2 + 1 ↦ C_R.m) *
      Assn.list (h2 + 2) (edgeCells C_R.edges) *
      Assn.block (h2 + 2 + (C_R.m + C_R.m)) (u_ind - (2 + (C_R.m + C_R.m))) ≤
      Assn.block h2 u_ind := by
    calc _ ≤ Assn.block h2 1 * Assn.block (h2 + 1) 1 * Assn.block (h2 + 2) (C_R.m + C_R.m) *
              Assn.block (h2 + 2 + (C_R.m + C_R.m)) (u_ind - (2 + (C_R.m + C_R.m))) := by
          gcongr
          · exact pt_le_block_rv _ _
          · exact pt_le_block_rv _ _
          · exact Assn.list_le_block hcrE_len
      _ = Assn.block h2 u_ind := by
          rw [block_merge_rv (by wr_omega), block_merge_rv (by wr_omega), block_merge_rv (by wr_omega)]
          congr 1; dsimp only [u_ind]; wr_omega
  sep_apply hh2_blk
  sep_apply (rmValPrepAdjs_with_h2 h1 G numC L N)
  sep_step -- cap := m + n * m2
  sep_step -- hp0 := outE + cap + cap
  have hhp0_eq : hp0 = h1 + rmValPrepSpace M G.n G.m a numC := by
    dsimp only [cap] at houtE_cap; wr_linarith only [hhp0, hcap_1, houtE_cap]
  sep_apply free_two_rv (stPtr + 4)
  have hh4_lt : h4 + G.n + G.n + 1 < 2 ^ w := by
    have : h4 + G.n + G.n + 1 ≤ h1 + rmValPrepSpace M G.n G.m a numC := by
      dsimp only [h4, h3, h2, b1, u_inc, u_ind, rmValPrepSpace, phase1Space, bucketSpace]; wr_omega
    wr_linarith only [this, hhpW]
  have hh6_lt : h6 + numC + 2 < 2 ^ w := by
    have : h6 + numC + 2 ≤ h1 + rmValPrepSpace M G.n G.m a numC := by
      dsimp only [h6, h5, b1, rmValPrepSpace, phase1Space, bucketSpace]; wr_omega
    wr_linarith only [this, hhpW]
  have hh8_lt : h8 + numC + 2 < 2 ^ w := by
    have : h8 + numC + 2 ≤ h1 + rmValPrepSpace M G.n G.m a numC := by
      dsimp only [h8, h7, h6, h5, b1, rmValPrepSpace, phase1Space, bucketSpace]; wr_omega
    wr_linarith only [this, hhpW]
  sep_step from (⟨h1, numC, h4 + G.n, h4 + G.n + G.n + 1, h6, h6 + numC + 2, h8, h8 + numC + 2,
      lidPtr, h3, outE, stPtr, h9, C_R.n, C_R.m, hp0⟩ : RmValHdrArgs) -- d3 := writeHdrP(...)
  have hhdr_eq : Assn.list h1 [numC, h4 + G.n, h4 + G.n + G.n + 1, h6, h6 + numC + 2,
      h8, h8 + numC + 2, lidPtr, h3, outE, stPtr, h9] =
      Assn.list h1 (rmValHdr h1 G.n G.m numC a) := rfl
  sep_apply hhdr_eq
  have hfree_end : Assn.free (outE + (cap + cap)) r = Assn.free hp0 r := by
    congr 1; dsimp only [cap]; wr_linarith only [hhp0, hcap_1]
  sep_apply hfree_end
  sep_step -- return hp0

/-- Runs `rmValPrep1Prog`, `buildNamedX`, and `rmValPrep2Prog`, returning `hp0`. -/
wram_def rmValPrepProg (prep1P buildXP prep2P : ℕ) (g, xPtr, a, mPtr, h1, m2) {
  n := mem[g]
  m := mem[g + 1]
  b1 := h1 + 12
  numC := prep1P(g, mPtr, h1)
  h2 := b1 + n + 4 * m + 1
  h3 := h2 + 2 * n + 3 * m + 2
  h4 := h3 + n
  h5 := h4 + 4 * n + 2 * m + 2
  h6 := h5 + 2 * n
  h7 := h6 + numC + n + 2
  h8 := h7 + 2 * m
  h9 := h8 + numC + m + 2
  d1 := buildXP(xPtr, a, h3, h9)
  lidPtr := h9 + a
  stPtr := lidPtr + n
  outE := stPtr + 6
  hp0 := prep2P(h1, numC, n, m, m2, h2, h3, h4, h6, h8, h9, lidPtr, stPtr, outE)
  return hp0
}

def rmValPrepSpec (w M : ℕ) : Spec (Graph × List ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (G, X, M_1, h1, r) args => ⨆ (g : ℕ) (xPtr : ℕ) (mPtr : ℕ),
    ⌜args = [g, xPtr, X.length, mPtr, h1, M * M] ∧
      G.IsValid ∧ M_1.length = G.n ∧ (∀ v ∈ X, v < G.n) ∧
      g + G.encode.length < 2 ^ w ∧ xPtr + X.length < 2 ^ w ∧
      h1 + rmValPrepSpaceMax M G.n G.m X.length + r < 2 ^ w ∧
      M * M < 2 ^ w ∧ X.length + 2 < 2 ^ w ∧ 2 < 2 ^ w⌝ *
    Assn.list g G.encode * Assn.list xPtr X * Assn.list mPtr M_1 *
    Assn.free h1 (rmValPrepSpaceMax M G.n G.m X.length + r) *
    $ ((rmValPrepCost G.n G.m G.n G.m X.length G.n : ℕ) : ℤ)
  post := fun (G, X, M_1, h1, r) args hp0 =>
    ⨆ (g : ℕ) (xPtr : ℕ) (mPtr : ℕ) (numC : ℕ) (L : List ℕ) (N : ℕ → List ℕ),
    let C_R := Wram.inducedGraph G M_1
    let embRList := embRListStep (Wram.inducedOrigV G M_1) G.n C_R.n
    let b1 := h1 + 12
    let h2 := b1 + (G.n + 1 + (G.m + G.m) + (G.m + G.m))
    let h3 := h2 + (1 + 1 + (G.m + G.m) + G.n + G.m + G.n)
    let h4 := h3 + G.n
    let h5 := b1 + phase1Space G.n G.m
    let h6 := h5 + (G.n + G.n)
    let h7 := h6 + (numC + 1 + 1 + G.n)
    let h8 := h7 + (G.m + G.m)
    let h9 := h5 + bucketSpace G.n G.m numC
    let lidPtr := h9 + X.length
    let stPtr := lidPtr + G.n
    let outE := stPtr + 6
    let cap := G.m + G.n * (M * M)
    ⌜args = [g, xPtr, X.length, mPtr, h1, M * M] ∧
      hp0 = h1 + rmValPrepSpace M G.n G.m X.length numC ∧
      Wram.IsCompOff G (Wram.markSet M_1) numC L N ∧
      start N numC ≤ G.m + G.m⌝ *
    Assn.list g G.encode * Assn.list xPtr X * Assn.list mPtr M_1 *
    Assn.list h1 (rmValHdr h1 G.n G.m numC X.length) *
    rmValPrepDeadMem h1 G numC L N *
    Assn.list h3 embRList *
    Assn.adj (h4 + G.n) (h4 + G.n + G.n + 1) numC N *
    Assn.adj h6 (h6 + numC + 2) (numC + 1) (adjOf (vertPairs L G.n numC)) *
    Assn.adj h8 (h8 + numC + 2) (numC + 1) (adjOf (edgePairs G L numC)) *
    Assn.list h9 (X.map fun v => embRList.getD v 0) *
    Assn.list lidPtr (List.replicate G.n 0) *
    (stPtr ↦ C_R.n) * (stPtr + 1 ↦ C_R.m) * (stPtr + 2 ↦ hp0) * (stPtr + 3 ↦ 0) *
    (stPtr + 4 ↦ 0) * (stPtr + 5 ↦ 0) *
    Assn.list outE (Wram.padList (cap + cap) (edgeCells C_R.edges)) *
    Assn.free hp0 (rmValPrepSpaceMax M G.n G.m X.length - rmValPrepSpace M G.n G.m X.length numC + r)

theorem rmValPrep_meets {w M : ℕ} {prog : Program} {f prep1P buildXP prep2P : ℕ}
    (hproc : prog.procs[f]? = some (rmValPrepProg prep1P buildXP prep2P))
    (hprep1 : Meets w prog prep1P (rmValPrep1Spec w))
    (hbX : Meets w prog buildXP ((buildNamedXSpec w).withCost fun x _ => buildNamedXCost x.1.length))
    (hprep2 : Meets w prog prep2P (rmValPrep2Spec w)) :
    Meets w prog f (rmValPrepSpec w M) := by
  sep_enter ⟨G, X, M_1, h1, r⟩ with hG hM1len hXlt hgW hxW hh1W hM2W haW hw2
  have hh_lin : h1 + 12 + 14 * G.n + 14 * G.m + X.length + 15 < 2 ^ w := by
    unfold rmValPrepSpaceMax phase1Space bucketSpace at hh1W; wr_omega
  wr_set cap := G.m + G.n * (M * M)
  sep_apply Wram.list_encode_eq g G
  sep_step -- n := mem[g]
  sep_step -- m := mem[g + 1]
  sep_apply (Wram.list_encode_eq g G).symm
  sep_step -- b1 := h1 + 12
  wr_set tailSp := X.length + G.n + 4 + 2 + (cap + cap)
  have hsp_split1 : rmValPrepSpaceMax M G.n G.m X.length + r =
      12 + (phase1Space G.n G.m + bucketSpace G.n G.m G.n + (tailSp + r)) := by
    unfold rmValPrepSpaceMax; dsimp only [tailSp, cap]; wr_omega
  sep_apply (congrArg (Assn.free h1) hsp_split1)
  sep_apply free_split_rv h1 12 _
  sep_step from (G, M_1, h1, tailSp + r) with hComp hstart -- numC := prep1P(...)
  dsimp only [rmValPrepSpec]
  generalize hCR_def : Wram.inducedGraph G M_1 = C_R
  generalize hemb_def : embRListStep (Wram.inducedOrigV G M_1) G.n C_R.n = embRList
  have hCR_m : C_R.m ≤ G.m := by
    rw [← hCR_def]
    simp only [Wram.inducedGraph, Wram.subGraph, Graph.m, Wram.subEdges, List.length_map, Wram.subOrigE]
    exact le_trans (List.length_filter_le _ _) (by rw [List.length_range])
  have hemb_len : embRList.length = G.n := by rw [← hemb_def]; exact length_embRListStep _ _ _
  have hnumC_le : numC ≤ G.n := hComp.2.1
  have hprep_le := rmValPrepSpace_le_max (M := M) (n := G.n) (m := G.m) (a := X.length) hnumC_le
  wr_set u_inc := G.n + 1 + (G.m + G.m) + (G.m + G.m)
  wr_set u_ind := 1 + 1 + (G.m + G.m) + G.n + G.m + G.n
  wr_set h2_0 := h1 + 12 + u_inc
  wr_set h3_0 := h2_0 + u_ind
  wr_set h4_0 := h3_0 + G.n
  wr_set h5_0 := h1 + 12 + phase1Space G.n G.m
  wr_set h9_0 := h5_0 + bucketSpace G.n G.m numC
  sep_step -- h2
  sep_step -- h3
  sep_step -- h4
  sep_step -- h5
  sep_step -- h6
  sep_step -- h7
  sep_step -- h8
  sep_step -- h9
  have hh2_eq : h2 = h2_0 := by dsimp only [h2_0, u_inc]; wr_linarith only [hh2]
  have hh3_eq : h3 = h3_0 := by dsimp only [h3_0, u_ind]; wr_linarith only [hh3, hh2_eq]
  have hh4_eq : h4 = h4_0 := by dsimp only [h4_0]; wr_linarith only [hh4, hh3_eq]
  have hh5_eq : h5 = h5_0 := by
    dsimp only [h5_0, h4_0, h3_0, h2_0, phase1Space, u_inc, u_ind] at hh4_eq ⊢
    wr_linarith only [hh5, hh4_eq]
  have hh6' : h6 = h5_0 + (G.n + G.n) := by wr_linarith only [hh6, hh5_eq]
  have hh8' : h8 = h5_0 + (G.n + G.n) + (numC + 1 + 1 + G.n) + (G.m + G.m) := by
    wr_linarith only [hh8, hh7, hh6']
  have hh9_eq : h9 = h9_0 := by dsimp only [h9_0, bucketSpace]; wr_linarith only [hh9, hh8']
  subst hh2_eq; subst hh3_eq; subst hh4_eq; subst hh5_eq; subst hh9_eq
  have hbuck_le_sp : bucketSpace G.n G.m numC ≤ bucketSpace G.n G.m G.n := by
    unfold bucketSpace; wr_linarith only [hnumC_le]
  have hrem_split : bucketSpace G.n G.m G.n - bucketSpace G.n G.m numC + (tailSp + r) =
      X.length + (G.n + (4 + (2 + ((cap + cap) +
        (rmValPrepSpaceMax M G.n G.m X.length - rmValPrepSpace M G.n G.m X.length numC + r))))) := by
    have h3 : rmValPrepSpaceMax M G.n G.m X.length - rmValPrepSpace M G.n G.m X.length numC =
        bucketSpace G.n G.m G.n - bucketSpace G.n G.m numC := by
      unfold rmValPrepSpaceMax rmValPrepSpace; wr_omega
    rw [h3]; dsimp only [tailSp]; wr_omega
  sep_apply (congrArg (Assn.free h9_0) hrem_split)
  have hfree_h9 : Assn.free h9_0
      (X.length + (G.n + (4 + (2 + ((cap + cap) +
        (rmValPrepSpaceMax M G.n G.m X.length - rmValPrepSpace M G.n G.m X.length numC + r)))))) =
      Assn.free h9_0 X.length *
      Assn.free (h9_0 + X.length) G.n *
      Assn.free (h9_0 + X.length + G.n) 4 *
      Assn.free (h9_0 + X.length + G.n + 4) 2 *
      Assn.free (h9_0 + X.length + G.n + 6) (cap + cap) *
      Assn.free (h9_0 + X.length + G.n + 6 + (cap + cap))
        (rmValPrepSpaceMax M G.n G.m X.length - rmValPrepSpace M G.n G.m X.length numC + r) := by
    repeat rw [free_split_rv]
    simp only [mul_assoc, Nat.add_assoc]
  sep_apply hfree_h9
  sep_apply free_le_block_rv h9_0 X.length
  have hhp0_ltW : h1 + rmValPrepSpace M G.n G.m X.length numC +
      (rmValPrepSpaceMax M G.n G.m X.length - rmValPrepSpace M G.n G.m X.length numC + r) < 2 ^ w := by
    have := Nat.add_sub_of_le hprep_le; wr_linarith only [this, hh1W]
  have hbuildX_fit : h9_0 + X.length < 2 ^ w := by
    have : h9_0 + X.length ≤ h1 + rmValPrepSpace M G.n G.m X.length numC := by
      dsimp only [h9_0, h5_0, rmValPrepSpace]; wr_omega
    wr_linarith only [this, hhp0_ltW]
  have hemb_fit : h3_0 + embRList.length < 2 ^ w := by
    rw [hemb_len]
    have : h3_0 + G.n ≤ h5_0 := by dsimp only [h5_0, h3_0, h2_0, phase1Space, u_inc, u_ind]; wr_omega
    wr_linarith only [this, hbuildX_fit, show h5_0 ≤ h9_0 from Nat.le_add_right _ _]
  have hXlt_emb : ∀ v ∈ X, v < embRList.length := fun v hv => by rw [hemb_len]; exact hXlt v hv
  sep_step from (X, embRList) -- d1 := buildXP(...)
  sep_step -- lidPtr
  sep_step -- stPtr
  sep_step -- outE
  have hlid' : lidPtr = h9_0 + X.length := hlidPtr
  have hstPtr_eq : stPtr = h9_0 + X.length + G.n := by wr_linarith only [hstPtr, hlid']
  subst hlid'; subst hstPtr_eq; subst hh6'; subst hh8'
  have hw12 : 12 < 2 ^ w := by wr_linarith only [hh_lin]
  clear hsp_split1 hrem_split hfree_h9 hbuck_le_sp
  sep_step from (⟨G, C_R, M, X.length, numC, h1, L, N,
      rmValPrepSpaceMax M G.n G.m X.length - rmValPrepSpace M G.n G.m X.length numC + r⟩ : RmValPrep2Args)
    with hhp0_eq -- hp0 := prep2P(...)
  have hcr_ok : (phase1Cost G.n G.m G.n : ℤ) + (bucketCost G.n G.m G.n : ℤ) + 80 +
      (buildNamedXCost X.length : ℤ) + (17 * ((G.m : ℤ) + (G.m : ℤ)) + 200) + 150 ≤
      (rmValPrepCost G.n G.m G.n G.m X.length G.n : ℤ) := by
    unfold rmValPrepCost; push_cast; wr_omega
  sep_apply (show Assn.free (h9_0 + X.length) G.n =
      Assn.list (h9_0 + X.length) (List.replicate G.n 0) from rfl)
  sep_step -- return hp0

/-! ## Section 3: Running the value-mode component loop (`rmValRunLoopProg`) -/

/-- Reads the 11 control pointers from `h1 + 0 .. h1 + 10`, invokes `rmValLoopProg`,
writes `J.n, J.m` at `jPtr = stPtr + 4`, and returns `hpEnd = mem[stPtr + 2]`. -/
wram_def rmValRunLoopProg (loopP : ℕ) (e, h1) {
  numC := mem[h1]
  noff := mem[h1 + 1]
  nlist := mem[h1 + 2]
  voff := mem[h1 + 3]
  vlist := mem[h1 + 4]
  eoff := mem[h1 + 5]
  elist := mem[h1 + 6]
  lidPtr := mem[h1 + 7]
  embR := mem[h1 + 8]
  outE := mem[h1 + 9]
  stPtr := mem[h1 + 10]
  d1 := loopP(e, noff, nlist, voff, vlist, eoff, elist, lidPtr, embR, outE, stPtr, numC)
  jn := mem[stPtr]
  jm := mem[stPtr + 1]
  hpEnd := mem[stPtr + 2]
  mem[stPtr + 4] := jn
  mem[stPtr + 5] := jm
  return hpEnd
}

def rmValRunLoopSpec (w a : ℕ) (m : ℕ → ℕ) (T_val : ℕ × ℕ → ℕ → ℕ) :
    Spec (Graph × Graph × Finset ℕ × ℕ × List ℕ × (ℕ → List ℕ) × List ℕ × List ℕ × ℕ × ℕ × ℕ) where
  pre := fun (G, C_R, R, numC, L, N, lid, embRList, h1, hp0, r) args =>
    ⨆ (e : ℕ),
    let M := rmValMaxBound m a
    let T_sub := rmValSubBudget T_val a
    let cap := G.m + G.n * (M * M)
    let sp0 := rmValLoopRemSpace T_sub a G L N numC 0
    let ct0 := rmValLoopRemCost T_sub M a G L N numC 0
    let b1 := h1 + 12
    let h2 := b1 + (G.n + 1 + (G.m + G.m) + (G.m + G.m))
    let h3 := h2 + (1 + 1 + (G.m + G.m) + G.n + G.m + G.n)
    let h4 := h3 + G.n
    let h5 := b1 + phase1Space G.n G.m
    let h6 := h5 + (G.n + G.n)
    let h7 := h6 + (numC + 1 + 1 + G.n)
    let h8 := h7 + (G.m + G.m)
    let h9 := h5 + bucketSpace G.n G.m numC
    let lidPtr := h9 + a
    let stPtr := lidPtr + G.n
    let outE := stPtr + 6
    ⌜args = [e, h1] ∧
      h1 + 12 < 2 ^ w ∧ stPtr + 6 < 2 ^ w ∧
      RmValLoopPre w a m T_val G C_R R numC L N lid embRList cap hp0 r⌝ *
    Assn.list e (edgeCells G.edges) *
    Assn.list h1 (rmValHdr h1 G.n G.m numC a) *
    Assn.list h3 embRList *
    Assn.adj (h4 + G.n) (h4 + G.n + G.n + 1) numC N *
    Assn.adj h6 (h6 + numC + 2) (numC + 1) (adjOf (vertPairs L G.n numC)) *
    Assn.adj h8 (h8 + numC + 2) (numC + 1) (adjOf (edgePairs G L numC)) *
    Assn.list lidPtr lid *
    (stPtr ↦ C_R.n) * (stPtr + 1 ↦ C_R.m) * (stPtr + 2 ↦ hp0) * (stPtr + 3 ↦ 0) *
    (stPtr + 4 ↦ 0) * (stPtr + 5 ↦ 0) *
    Assn.list outE (Wram.padList (cap + cap) (edgeCells C_R.edges)) *
    Assn.free hp0 (sp0 + r) * $ ((ct0 + 35 * numC + 180 : ℕ) : ℤ)
  post := fun (G, C_R, _R, numC, L, N, _lid, embRList, h1, hp0, r) args hpEnd =>
    ⨆ (e : ℕ) (H_rep : ℕ → Graph) (lid' : List ℕ) (eMax : ℕ),
    let M := rmValMaxBound m a
    let T_sub := rmValSubBudget T_val a
    let cap := G.m + G.n * (M * M)
    let sp0 := rmValLoopRemSpace T_sub a G L N numC 0
    let embRfn := fun x => embRList.getD x 0
    let J := compactGraph C_R numC N embRfn H_rep
    let b1 := h1 + 12
    let h2 := b1 + (G.n + 1 + (G.m + G.m) + (G.m + G.m))
    let h3 := h2 + (1 + 1 + (G.m + G.m) + G.n + G.m + G.n)
    let h4 := h3 + G.n
    let h5 := b1 + phase1Space G.n G.m
    let h6 := h5 + (G.n + G.n)
    let h7 := h6 + (numC + 1 + 1 + G.n)
    let h8 := h7 + (G.m + G.m)
    let h9 := h5 + bucketSpace G.n G.m numC
    let lidPtr := h9 + a
    let stPtr := lidPtr + G.n
    let jPtr := stPtr + 4
    ⌜args = [e, h1] ∧
      lid'.length = G.n ∧ J.m ≤ cap ∧
      (∀ c < numC, ∃ hnd : (List.range (N c).length).Nodup,
        IsBoundedReplacement m (bucketPieceGraph G L N numC c) (List.range (N c).length) hnd (H_rep c)) ∧
      (∀ c < numC, (H_rep c).n ≤ eMax) ∧ eMax ≤ M ∧
      hp0 ≤ hpEnd ∧ hpEnd ≤ hp0 + sp0⌝ *
    Assn.list e (edgeCells G.edges) *
    Assn.list h1 (rmValHdr h1 G.n G.m numC a) *
    Assn.list h3 embRList *
    Assn.adj (h4 + G.n) (h4 + G.n + G.n + 1) numC N *
    Assn.adj h6 (h6 + numC + 2) (numC + 1) (adjOf (vertPairs L G.n numC)) *
    Assn.adj h8 (h8 + numC + 2) (numC + 1) (adjOf (edgePairs G L numC)) *
    Assn.list lidPtr lid' *
    (stPtr ↦ J.n) * (stPtr + 1 ↦ J.m) * (stPtr + 2 ↦ hpEnd) * (stPtr + 3 ↦ eMax) *
    Assn.list jPtr J.encode *
    Assn.block (jPtr + J.encode.length) (cap + cap - (J.m + J.m)) *
    Assn.block hp0 (hpEnd - hp0) * Assn.free hpEnd r

theorem rmValRunLoop_meets {w a : ℕ} {m : ℕ → ℕ} {T_val : ℕ × ℕ → ℕ → ℕ}
    {prog : Program} {f loopP : ℕ}
    (hproc : prog.procs[f]? = some (rmValRunLoopProg loopP))
    (hloop : Meets w prog loopP (rmValLoopSpec w a m T_val)) :
    Meets w prog f (rmValRunLoopSpec w a m T_val) := by
  sep_enter ⟨G, C_R, R, numC, L, N, lid, embRList, h1, hp0, r⟩ with hh1W hstW hloopPre
  have hw2 : 2 < 2 ^ w := hloopPre.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  wr_set b1 := h1 + 12
  wr_set h2 := b1 + (G.n + 1 + (G.m + G.m) + (G.m + G.m))
  wr_set h3 := h2 + (1 + 1 + (G.m + G.m) + G.n + G.m + G.n)
  wr_set h4 := h3 + G.n
  wr_set h5 := b1 + phase1Space G.n G.m
  wr_set h6 := h5 + (G.n + G.n)
  wr_set h7 := h6 + (numC + 1 + 1 + G.n)
  wr_set h8 := h7 + (G.m + G.m)
  wr_set h9 := h5 + bucketSpace G.n G.m numC
  wr_set lidP0 := h9 + a
  wr_set stP0 := lidP0 + G.n
  wr_set outE0 := stP0 + 6
  have hhdr_unfold : Assn.list h1 (rmValHdr h1 G.n G.m numC a) =
      (h1 ↦ numC) * (h1 + 1 ↦ h4 + G.n) * (h1 + 2 ↦ h4 + G.n + G.n + 1) *
      (h1 + 3 ↦ h6) * (h1 + 4 ↦ h6 + numC + 2) * (h1 + 5 ↦ h8) *
      (h1 + 6 ↦ h8 + numC + 2) * (h1 + 7 ↦ lidP0) * (h1 + 8 ↦ h3) *
      (h1 + 9 ↦ outE0) * (h1 + 10 ↦ stP0) * (h1 + 11 ↦ h9) := by
    unfold rmValHdr; simp only [Assn.list, mul_one, mul_assoc]; rfl
  sep_apply hhdr_unfold
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_apply hhdr_unfold.symm
  sep_step from (G, C_R, R, numC, L, N, lid, embRList, G.m + G.n * (rmValMaxBound m a * rmValMaxBound m a),
      hp0, r) with hlid' hRep heMax heMaxM hhp0_le hhpEnd_le
  have hJm_le : (compactGraph C_R numC N (fun x => embRList.getD x 0) H_rep).m ≤
      G.m + G.n * (rmValMaxBound m a * rmValMaxBound m a) := by
    have h1 := compactEdgesPrefix_length_le (C_R := C_R) (N := N) (embR := fun x => embRList.getD x 0)
      (H_rep := H_rep) (M := rmValMaxBound m a) (c := numC) fun c hc => by
      obtain ⟨_, hr⟩ := hRep c hc
      exact ⟨hr.1, le_trans (by simpa only [List.length_range] using hr.2.2.1)
        (le_rmValMaxBound (hloopPre.2.2.2.2.1 c hc))⟩
    have hCRm : C_R.m ≤ G.m := hloopPre.2.2.1
    have hnumC_le : numC ≤ G.n := hloopPre.2.2.2.1.2.1
    have hmul : numC * (rmValMaxBound m a * rmValMaxBound m a) ≤
        G.n * (rmValMaxBound m a * rmValMaxBound m a) := Nat.mul_le_mul_right _ hnumC_le
    change (compactEdgesPrefix C_R N (fun x => embRList.getD x 0) H_rep numC).length ≤ _
    wr_omega
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_apply (rmVal_padList_graph_split hJm_le)
  sep_step

/-! ## Section 4: Solving `(J, X_J)` via the rows-or-clique step of Lemma 14.1 + Operation 1
(`rmValSolveProg`) -/

/-- Pure register maximum `max x y`. -/
wram_def rmMax2Prog (x, y) {
  if x < y {
    return y
  } else {
    return x
  }
}

def rmMax2Spec (w : ℕ) : Spec (ℕ × ℕ) where
  pre := fun (x, y) args => ⌜args = [x, y] ∧ x < 2 ^ w ∧ y < 2 ^ w ∧ 1 < 2 ^ w⌝
  post := fun (x, y) args res => ⌜args = [x, y] ∧ res = max x y⌝

theorem rmMax2_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hproc : prog.procs[f]? = some rmMax2Prog) :
    Meets w prog f ((rmMax2Spec w).withCost fun _ _ => 20) := by
  sep_enter ⟨x, y⟩ with hxW hyW hw1
  sep_step
  · sep_step
  · sep_step

/-- Computes `h = max (eMax + 1) (max 2 (3 * a * a))`, invokes the value mode of the
rows-or-clique step of Lemma 14.1 on
`(J, X_J, d = 0, h)`, dispatches rows vs clique to `realizeFromSrcProg`, copies `(outPtr, outLen)`
to `hp, hp + 1`, and returns `v2`. -/
wram_def rmValSolveProg (max2P rocValP realizeP : ℕ) (a, g, xPtr, jPtr, xJPtr, eMax, hpEnd, hp) {
  h1 := max2P(eMax + 1, 2)
  h := max2P(h1, 3 * a * a)
  v1 := rocValP(h, 0, jPtr, xJPtr, a, hpEnd)
  rocOut := mem[hpEnd]
  tag := mem[rocOut]
  if tag == 0 {
    v2 := realizeP(a, 0, 1, g, xPtr, 0, rocOut + 1, v1)
  } else {
    v2 := realizeP(a, 0, 1, g, xPtr, 2, 0, v1)
  }
  outPtr := mem[v1]
  outLen := mem[v1 + 1]
  mem[hp] := outPtr
  mem[hp + 1] := outLen
  return v2
}

/-- Bundled pure preconditions for `rmValSolveProg`. -/
def RmValSolvePre (w : ℕ) (f : ℕ × ℕ → ℕ) (T_roc : ℕ × ℕ × ℕ → ℕ → ℕ)
    (G J : Graph) (X : List ℕ) (embR : ℕ → ℕ) (eMax g xPtr jPtr xJPtr hpEnd hp r : ℕ) : Prop :=
  let a := X.length
  let h := max (eMax + 1) (max 2 (3 * a * a))
  let B := rmValOrderBound f a
  G.IsValid ∧ J.IsValid ∧ X.Nodup ∧ (∀ v ∈ X, v < G.n) ∧
  Set.InjOn embR X.toFinset ∧ (X.map embR).Nodup ∧ (∀ v ∈ X.map embR, v < J.n) ∧
  (∀ i < a, ∀ j < a, J.adj.Adj ((X.map embR).getD i 0) ((X.map embR).getD j 0) ↔
    G.adj.Adj (X.getD i 0) (X.getD j 0)) ∧
  (∃ hemb_inj : Set.InjOn embR X.toFinset,
    terminalFolioVia J X.toFinset embR hemb_inj = terminalFolio G X.toFinset) ∧
  ((completeGraph h).HasMinor J → IsGenericFolio J (X.map embR).toFinset 0) ∧
  g + G.encode.length < 2 ^ w ∧ xPtr + a < 2 ^ w ∧
  jPtr + J.encode.length < 2 ^ w ∧ xJPtr + a < 2 ^ w ∧
  hp + 2 < 2 ^ w ∧
  hpEnd + (T_roc (h, a, 0) J.size + (realizeSpaceBound a 0 B + G.n)) + r < 2 ^ w ∧
  2 * G.m + 4 < 2 ^ w ∧ G.n + 2 < 2 ^ w ∧
  B * B + 4 < 2 ^ w ∧ 3 * a * a + 10 < 2 ^ w ∧ eMax + 4 < 2 ^ w ∧
  gfNumRowsBound a 0 + 2 ^ (a * a) + 2 < 2 ^ w ∧
  gfRowTblBound a 0 + 2 < 2 ^ w ∧ maxRowBufLen a 0 + 4 < 2 ^ w

def rmValSolveSpec (w : ℕ) (f : ℕ × ℕ → ℕ) (T_roc : ℕ × ℕ × ℕ → ℕ → ℕ) :
    Spec (Graph × Graph × List ℕ × (ℕ → ℕ) × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (G, J, X, embR, eMax, hpEnd, hp, r) args =>
    ⨆ (g : ℕ) (xPtr : ℕ) (jPtr : ℕ) (xJPtr : ℕ),
    let a := X.length
    let h := max (eMax + 1) (max 2 (3 * a * a))
    let B := rmValOrderBound f a
    let sp := T_roc (h, a, 0) J.size + (realizeSpaceBound a 0 B + G.n)
    let ct := T_roc (h, a, 0) J.size + realizeCostBound a 0 B + 90 * (G.n + G.m) + 250
    ⌜args = [a, g, xPtr, jPtr, xJPtr, eMax, hpEnd, hp] ∧
      RmValSolvePre w f T_roc G J X embR eMax g xPtr jPtr xJPtr hpEnd hp r⌝ *
    Assn.list g G.encode * Assn.list xPtr X *
    Assn.list jPtr J.encode * Assn.list xJPtr (X.map embR) *
    (hp ↦ 0) * (hp + 1 ↦ 0) *
    Assn.free hpEnd (sp + r) * $ (ct : ℤ)
  post := fun (G, J, X, embR, eMax, hpEnd, hp, r) args v2 =>
    ⨆ (g : ℕ) (xPtr : ℕ) (jPtr : ℕ) (xJPtr : ℕ) (outPtr : ℕ) (H : Graph),
    let a := X.length
    let h := max (eMax + 1) (max 2 (3 * a * a))
    let B := rmValOrderBound f a
    let sp := T_roc (h, a, 0) J.size + (realizeSpaceBound a 0 B + G.n)
    ⌜args = [a, g, xPtr, jPtr, xJPtr, eMax, hpEnd, hp] ∧
      hpEnd ≤ outPtr ∧ outPtr + H.encode.length ≤ v2 ∧ v2 ≤ hpEnd + sp ∧
      ∃ hnd : X.Nodup, IsBoundedReplacement (rmValOrderBound f) G X hnd H⌝ *
    Assn.list g G.encode * Assn.list xPtr X *
    Assn.list jPtr J.encode * Assn.list xJPtr (X.map embR) *
    (hp ↦ outPtr) * (hp + 1 ↦ H.encode.length) *
    Assn.block hpEnd (outPtr - hpEnd) *
    Assn.list outPtr H.encode *
    Assn.block (outPtr + H.encode.length) (v2 - (outPtr + H.encode.length)) *
    Assn.free v2 r

private lemma rmValSolve_collapse_roc {hpEnd rocOut v1 outPtr len : ℕ} {out : List ℕ}
    (h1 : hpEnd + 2 ≤ rocOut) (h2 : rocOut + out.length ≤ v1) (h3 : v1 + 2 ≤ outPtr) :
    (hpEnd ↦ rocOut) * (hpEnd + 1 ↦ out.length) *
    Assn.block (hpEnd + 2) (rocOut - (hpEnd + 2)) *
    Assn.list rocOut out *
    Assn.block (rocOut + out.length) (v1 - (rocOut + out.length)) *
    (v1 ↦ outPtr) * (v1 + 1 ↦ len) *
    Assn.block (v1 + 2) (outPtr - (v1 + 2)) ≤
    Assn.block hpEnd (outPtr - hpEnd) := by
  calc _ ≤ Assn.block hpEnd 1 * Assn.block (hpEnd + 1) 1 *
            Assn.block (hpEnd + 2) (rocOut - (hpEnd + 2)) *
            Assn.block rocOut out.length *
            Assn.block (rocOut + out.length) (v1 - (rocOut + out.length)) *
            Assn.block v1 1 * Assn.block (v1 + 1) 1 *
            Assn.block (v1 + 2) (outPtr - (v1 + 2)) := by
        gcongr
        · exact pt_le_block_rv _ _
        · exact pt_le_block_rv _ _
        · exact Assn.list_le_block rfl
        · exact pt_le_block_rv _ _
        · exact pt_le_block_rv _ _
    _ = Assn.block hpEnd (outPtr - hpEnd) := by
        repeat (rw [block_merge_rv (by wr_omega)])
        congr 1; wr_omega

private lemma two_sq_add_four_lt_pow {a w : ℕ}
    (h3 : 3 * a * a + 10 < 2 ^ w) (hrt : gfRowTblBound a 0 + 2 < 2 ^ w) :
    a * a * 2 + 4 * a + 10 < 2 ^ w := by
  by_cases ha4 : 4 ≤ a
  · have h4a : 4 * a ≤ a * a := Nat.mul_le_mul_right a ha4
    have h3eq : 3 * a * a = a * a * 2 + a * a := by ring
    wr_omega
  · interval_cases a
    · wr_omega
    · simp only [gfRowTblBound, gfNumRowsBound] at hrt; wr_omega
    · simp only [gfRowTblBound, gfNumRowsBound] at hrt; wr_omega
    · simp only [gfRowTblBound, gfNumRowsBound] at hrt; wr_omega

private lemma toRow_congr_len {k₁ k₂ : ℕ} (hk : k₁ = k₂) {X : List ℕ} {hnd : X.Nodup}
    {idx : ℕ} (h1 : idx < (allCanonicalRowSpecs k₁ 0).length)
    (h2 : idx < (allCanonicalRowSpecs k₂ 0).length)
    (hv1 : ((allCanonicalRowSpecs k₁ 0)[idx]'h1).toConcreteRow.IsValid X.length)
    (hv2 : ((allCanonicalRowSpecs k₂ 0)[idx]'h2).toConcreteRow.IsValid X.length) :
    ((allCanonicalRowSpecs k₁ 0)[idx]'h1).toConcreteRow.toRow X hnd hv1 =
    ((allCanonicalRowSpecs k₂ 0)[idx]'h2).toConcreteRow.toRow X hnd hv2 := by
  subst hk; rfl

theorem rmValSolve_meets {w : ℕ} {f : ℕ × ℕ → ℕ} {T_roc : ℕ × ℕ × ℕ → ℕ → ℕ}
    (hf : ∀ (G : Graph) (X : List ℕ) (hnd : X.Nodup) (d : ℕ),
      G.IsValid → (∀ v ∈ X, v < G.n) →
      ∃ H : Graph, H.IsValid ∧ X.length ≤ H.n ∧ H.n ≤ f (X.length, d) ∧
        folioVia H X.toFinset (fun v => X.idxOf v) (injOn_idxOf_toFinset hnd) d =
          folio G X.toFinset d)
    {prog : Program} {fn max2P rocValP realizeP : ℕ}
    (hproc : prog.procs[fn]? = some (rmValSolveProg max2P rocValP realizeP))
    (hmax2 : Meets w prog max2P ((rmMax2Spec w).withCost fun _ _ => 20))
    (hroc : Meets w prog rocValP (rowsOrCliqueValSpec w T_roc))
    (hreal : Meets w prog realizeP ((realizeFromSrcSpec w).withCost fun x _ =>
      realizeFromSrcCost x.2.1.length x.2.2.1 x.2.2.2.1 x.1.n x.1.m x.2.2.2.2.2.1)) :
    Meets w prog fn (rmValSolveSpec w f T_roc) := by
  sep_enter ⟨G, J, X, embR, eMax, hpEnd, hp, r⟩ with hpre
  wr_set h0 := max (eMax + 1) (max 2 (3 * X.length * X.length))
  wr_set B := rmValOrderBound f X.length
  wr_set rSp := realizeSpaceBound X.length 0 B + G.n
  have ha_le_B : X.length ≤ B :=
    le_trans (Nat.le_mul_self X.length) (Nat.le_add_left _ _)
  have hrSp_ge : realizeFromSrcSpace X.length 0 B G.n ≤ rSp :=
    realizeFromSrcSpace_le_bound X.length 0 B G.n
  have hh0_ge2 : 2 ≤ h0 := le_trans (le_max_left 2 _) (le_max_right _ _)
  rcases hpre with ⟨hG, hJ, hX_nd, hX_lt, hemb_inj, hXJ_nd, hXJ_lt, hadj_eq,
    ⟨hemb_inj2, htf_eq⟩, hclq_gen, hgW, hxW, hjW, hxjW, hhpW, hhpEndW,
    h2mW, hGnW, hBW, h3a2W, heMaxW, hnrW, hrtW, hmbW⟩
  have hXJ_len : (X.map embR).length = X.length := List.length_map _
  have hnr_le : (allCanonicalRowSpecs X.length 0).length ≤ gfNumRowsBound X.length 0 :=
    allCanonicalRowSpecs_length_le_bound X.length 0
  have hrt_le : (rowTable X.length 0).length ≤ gfRowTblBound X.length 0 :=
    rowTable_length_le_bound X.length 0
  have ha2_le : X.length * X.length ≤ 3 * X.length * X.length :=
    Nat.mul_le_mul_right X.length (by wr_omega)
  have hw2 : 2 < 2 ^ w := by wr_omega
  have h3aW : 3 * X.length < 2 ^ w := by
    rcases Nat.eq_zero_or_pos X.length with h | h
    · rw [h]; wr_omega
    · have := Nat.le_mul_of_pos_right (3 * X.length) h; wr_omega
  sep_step from (eMax + 1, 2) -- h1 := updMaxP(eMax + 1, 2)
  subst hh1
  sep_step from (max (eMax + 1) 2, 3 * X.length * X.length) -- h := updMaxP(h1, 3 * a * a)
  have hh_eq : h = h0 := by rw [hh]; dsimp only [h0]; wr_omega
  subst hh_eq
  have hfree_split : T_roc (h0, X.length, 0) J.size + rSp + r =
      T_roc (h0, (X.map embR).length, 0) J.size + (rSp + r) := by rw [hXJ_len]; wr_omega
  have hroc_fit : hpEnd + T_roc (h0, (X.map embR).length, 0) J.size + (rSp + r) < 2 ^ w := by
    rw [hXJ_len]; dsimp only [h0, rSp, B] at hhpEndW ⊢; wr_omega
  sep_apply (congrArg (Assn.free hpEnd) hfree_split)
  sep_step from (J, X.map embR, 0, h0, rSp + r)
    with _ hroc_lo hroc_hi hv1_le hrocAns -- v1 := rocValP(...)
  have hv1_le' : v1 ≤ hpEnd + T_roc (max (eMax + 1) (max 2 (3 * X.length * X.length)), X.length, 0) J.size := by
    rwa [hXJ_len] at hv1_le
  sep_step -- rocOut := mem[hpEnd]
  have hfree_v1 : Assn.free v1 (rSp + r) =
      Assn.free v1 (realizeFromSrcSpace X.length 0 B G.n + ((rSp - realizeFromSrcSpace X.length 0 B G.n) + r)) := by
    congr 1; wr_omega
  sep_apply hfree_v1
  rcases hrocAns with ⟨rows, hXJ_nd', hout_eq, hfr⟩ | ⟨hout_eq, hclq⟩
  · -- Branch 1: rows mode (`out = 0 :: encodeConcreteRows rows`).
    subst hout_eq
    -- `outPtr + 1` fits in a word
    have hout1W : outPtr + 1 < 2 ^ w := by simp only [List.length_cons] at hroc_hi; wr_omega
    sep_apply (show Assn.list outPtr (0 :: encodeConcreteRows rows) =
        (outPtr ↦ 0) * Assn.list (outPtr + 1) (encodeConcreteRows rows) by
      simp [Assn.list])
    sep_step -- tag := mem[rocOut]
    sep_step -- if tag == 0 (true branch)
    have hfr' : IsFolioRows J (X.map embR) hXJ_nd 0 rows := hfr
    have hvec_iff : ∀ idx (hidx : idx < (allCanonicalRowSpecs X.length 0).length),
        (folioPresenceBools X.length 0 rows).getD idx false = true ↔
          (((allCanonicalRowSpecs X.length 0)[idx]'hidx).toConcreteRow.toRow (X.map embR) hXJ_nd
            (by rw [List.length_map]; exact ((allCanonicalRowSpecs X.length 0)[idx]'hidx).toConcreteRow_isValid)).HasModel J := by
      intro idx hidx
      have hidx' : idx < (allCanonicalRowSpecs (X.map embR).length 0).length := by rw [hXJ_len]; exact hidx
      have h1 := folioPresenceBools_iff_of_isFolioRows hfr' (idx := idx) hidx'
      have hpb_eq : folioPresenceBools (X.map embR).length 0 rows = folioPresenceBools X.length 0 rows := by
        rw [hXJ_len]
      rw [hpb_eq] at h1
      rw [h1, toRow_congr_len hXJ_len hidx' hidx]
    obtain ⟨hexH0, hrep_of⟩ := val_realize_bridge hf hX_nd hJ hemb_inj2 hXJ_nd hXJ_lt hadj_eq htf_eq hvec_iff
    have hrows_len_le : rows.length ≤ gfNumRowsBound X.length 0 := by
      have h := isFolioRows_length_le hfr; rw [hXJ_len] at h; exact le_trans h hnr_le
    have hrows_v : ∀ R ∈ rows, R.IsValid X.length ∧ R.graph.n + 2 < 2 ^ w ∧ R.graph.m + 2 < 2 ^ w := by
      intro R hR
      obtain ⟨hRv, hRd, _⟩ := hfr.1 R hR
      rw [hXJ_len] at hRv
      have hn := concreteRow_n_le hRv hRd
      have hm := concreteRow_m_le hRv hRd
      have ha_le_3a2 : X.length ≤ 3 * X.length * X.length := le_trans (Nat.le_mul_self X.length) ha2_le
      exact ⟨hRv, by wr_omega, by simp only [Nat.add_zero] at hm; wr_omega⟩
    have hcost_real := realizeFromSrcCost_le_bound_rows (B := B) (gn := G.n) (gm := G.m) hfr
    rw [hXJ_len] at hcost_real
    have hrealPre : RealizeFromSrcPre w G X 0 B 1 (.inl (.inl rows))
        ((rSp - realizeFromSrcSpace X.length 0 B G.n) + r) g xPtr (outPtr + 1) v1 := by
      have hpow_ge : 1 ≤ 2 ^ (X.length * X.length) := Nat.one_le_two_pow
      have h2a2 : X.length * X.length * 2 + 4 * X.length + 10 < 2 ^ w :=
        two_sq_add_four_lt_pow h3a2W hrtW
      have hv1W : v1 + realizeFromSrcSpace X.length 0 B G.n + ((rSp - realizeFromSrcSpace X.length 0 B G.n) + r) < 2 ^ w := by
        dsimp only [rSp, B] at hhpEndW hv1_le' hrSp_ge ⊢; wr_omega
      refine ⟨hG, hX_nd, hX_lt, ha_le_B, Or.inr rfl, ⟨hrows_v, trivial, ?_, ?_⟩,
        hexH0, hgW, hxW, hv1W, h2mW, hGnW, hBW, ?_, ?_, ?_, hmbW⟩
      · have : (0 :: encodeConcreteRows rows).length = 1 + (encodeConcreteRows rows).length := by simp; wr_omega
        dsimp only [rowSrcWords]; wr_omega
      · dsimp only [rowSrcRows]; wr_omega
      · simp only [Nat.add_zero]; exact h2a2
      · simp only [Nat.add_zero]; wr_omega
      · wr_omega
    sep_step from (G, X, 0, B, 1, .inl (.inl rows), (rSp - realizeFromSrcSpace X.length 0 B G.n) + r)
      with _ ho1_lo ho1_hi hv2_le hHs hHge hHle hHmatch -- v2 := realizeP(...)
    clear hrealPre
    have hrepH : IsBoundedReplacement (rmValOrderBound f) G X hX_nd H :=
      hrep_of H hHs hHge hHle (by simpa only [↓reduceIte, realizeSrcVec, rowSrcRows] using hHmatch)
    sep_step -- outPtr := mem[v1]
    sep_step -- outLen := mem[v1 + 1]
    sep_step -- mem[hp] := outPtr
    sep_step -- mem[hp + 1] := outLen
    sep_apply (show (outPtr ↦ 0) * Assn.list (outPtr + 1) (encodeConcreteRows rows) =
        Assn.list outPtr (0 :: encodeConcreteRows rows) by simp [Assn.list])
    sep_apply (rmValSolve_collapse_roc hroc_lo hroc_hi ho1_lo)
    sep_apply (show Assn.free v2 ((rSp - realizeFromSrcSpace X.length 0 B G.n) + r) =
        Assn.free v2 r * Assn.free (v2 + r) (rSp - realizeFromSrcSpace X.length 0 B G.n) by
      rw [Nat.add_comm (rSp - realizeFromSrcSpace X.length 0 B G.n) r, free_split_rv])
    sep_apply (show Assn.free (v2 + r) (rSp - realizeFromSrcSpace X.length 0 B G.n) ≤ Assn.gc from
      (Assn.noDebt_list _ _).le_gc)
    have hv2_bound : v2 ≤ hpEnd + (T_roc (max (eMax + 1) (max 2 (3 * X.length * X.length)), X.length, 0) J.size +
        (realizeSpaceBound X.length 0 (rmValOrderBound f X.length) + G.n)) := by
      dsimp only [rSp, B] at hrSp_ge hv2_le ⊢; wr_omega
    have hcost_ok : (T_roc (max (eMax + 1) (max 2 (3 * X.length * X.length)), X.length, 0) J.size : ℤ) +
        (realizeFromSrcCost X.length 0 B G.n G.m (.inl (.inl rows)) : ℤ) + 120 ≤
        (T_roc (max (eMax + 1) (max 2 (3 * X.length * X.length)), X.length, 0) J.size +
          realizeCostBound X.length 0 (rmValOrderBound f X.length) + 90 * (G.n + G.m) + 250 : ℤ) := by
      dsimp only [B] at hcost_real ⊢; wr_omega
    sep_step -- return v2
    exact ⟨hX_nd, hrepH⟩
  · -- Branch 2: clique mode (`out = [1]`, `(completeGraph h0).HasMinor J`).
    subst hout_eq
    sep_apply (show Assn.list outPtr [1] = (outPtr ↦ 1) by simp [Assn.list])
    sep_step -- tag := mem[rocOut]
    sep_step -- if tag == 0 (else branch)
    have hgen : IsGenericFolio J (X.map embR).toFinset 0 := hclq_gen hclq
    have hvec_iff : ∀ idx (hidx : idx < (allCanonicalRowSpecs X.length 0).length),
        (List.replicate (allCanonicalRowSpecs X.length 0).length true).getD idx false = true ↔
          (((allCanonicalRowSpecs X.length 0)[idx]'hidx).toConcreteRow.toRow (X.map embR) hXJ_nd
            (by rw [List.length_map]; exact ((allCanonicalRowSpecs X.length 0)[idx]'hidx).toConcreteRow_isValid)).HasModel J := by
      intro idx hidx
      have hidx' : idx < (allCanonicalRowSpecs (X.map embR).length 0).length := by rw [hXJ_len]; exact hidx
      have h1 := generic_allTrue_iff hgen (hnd := hXJ_nd) (idx := idx) hidx'
      have hrepl : List.replicate (allCanonicalRowSpecs (X.map embR).length 0).length true =
          List.replicate (allCanonicalRowSpecs X.length 0).length true := by
        rw [hXJ_len]
      rw [hrepl] at h1
      rw [h1, toRow_congr_len hXJ_len hidx' hidx]
    obtain ⟨hexH0, hrep_of⟩ := val_realize_bridge hf hX_nd hJ hemb_inj2 hXJ_nd hXJ_lt hadj_eq htf_eq hvec_iff
    have hcost_real := realizeFromSrcCost_le_bound_generic X.length 0 B G.n G.m
    have hpow_ge : 1 ≤ 2 ^ (X.length * X.length) := Nat.one_le_two_pow
    have h2a2 : X.length * X.length * 2 + 4 * X.length + 10 < 2 ^ w :=
      two_sq_add_four_lt_pow h3a2W hrtW
    have hv1W : v1 + realizeFromSrcSpace X.length 0 B G.n + ((rSp - realizeFromSrcSpace X.length 0 B G.n) + r) < 2 ^ w := by
      dsimp only [rSp, B] at hhpEndW hv1_le' hrSp_ge ⊢; wr_omega
    have hrealPre : RealizeFromSrcPre w G X 0 B 1 (.inr ())
        ((rSp - realizeFromSrcSpace X.length 0 B G.n) + r) g xPtr 0 v1 := by
      refine ⟨hG, hX_nd, hX_lt, ha_le_B, Or.inr rfl, trivial,
        hexH0, hgW, hxW, hv1W, h2mW, hGnW, hBW,
        by simp only [Nat.add_zero]; exact h2a2,
        by simp only [Nat.add_zero]; wr_omega, by wr_omega, hmbW⟩
    sep_apply (show Assn.list g G.encode = Assn.list g G.encode * Assn.list 0 (realizeSrcWords (.inr ())) by
      simp only [realizeSrcWords, Assn.list, mul_one])
    sep_step from (G, X, 0, B, 1, .inr (), (rSp - realizeFromSrcSpace X.length 0 B G.n) + r)
      with _ ho1_lo ho1_hi hv2_le hHs hHge hHle hHmatch -- v2 := realizeP(...)
    clear hrealPre
    have hrepH : IsBoundedReplacement (rmValOrderBound f) G X hX_nd H :=
      hrep_of H hHs hHge hHle (by simpa only [↓reduceIte, realizeSrcVec] using hHmatch)
    sep_step -- outPtr := mem[v1]
    sep_step -- outLen := mem[v1 + 1]
    sep_step -- mem[hp] := outPtr
    sep_step -- mem[hp + 1] := outLen
    sep_apply (show (outPtr ↦ 1) = Assn.list outPtr [1] by simp [Assn.list])
    sep_apply (rmValSolve_collapse_roc hroc_lo hroc_hi ho1_lo)
    sep_apply (show Assn.free v2 ((rSp - realizeFromSrcSpace X.length 0 B G.n) + r) =
        Assn.free v2 r * Assn.free (v2 + r) (rSp - realizeFromSrcSpace X.length 0 B G.n) by
      rw [Nat.add_comm (rSp - realizeFromSrcSpace X.length 0 B G.n) r, free_split_rv])
    sep_apply (show Assn.free (v2 + r) (rSp - realizeFromSrcSpace X.length 0 B G.n) ≤ Assn.gc from
      (Assn.noDebt_list _ _).le_gc)
    have hv2_bound : v2 ≤ hpEnd + (T_roc (max (eMax + 1) (max 2 (3 * X.length * X.length)), X.length, 0) J.size +
        (realizeSpaceBound X.length 0 (rmValOrderBound f X.length) + G.n)) := by
      dsimp only [rSp, B] at hrSp_ge hv2_le ⊢; wr_omega
    sep_step -- return v2
    exact ⟨hX_nd, hrepH⟩

/-! ## Section 5: Recursive step (`rmValStepProg`) and full recursion (`rmRecValProg`) -/

/-- Tail of the value-mode recursive step: runs `rmValRunLoopProg` and `rmValSolveProg`,
collapsing all prep + loop + solve scratch into `Assn.block h1 (outPtr - h1)`. -/
wram_def rmValStepTailProg (runLoopP solveP : ℕ) (a, g, xPtr, h1, hp) {
  hpEnd := runLoopP(g + 2, h1)
  stPtr := mem[h1 + 10]
  xJPtr := mem[h1 + 11]
  eMax := mem[stPtr + 3]
  v := solveP(a, g, xPtr, stPtr + 4, xJPtr, eMax, hpEnd, hp)
  return v
}

/-- Recursive step for `a = X.length ≥ 1` in value mode:
1. computes `M^2` via `rmValMaxBoundSqProg`;
2. computes the linked bag `R ⊇ X` via Lemma 8.2(a) (`lbP`);
3. prepares `C_R`, `embR`, `L`, `N`, buckets, `X_J`, and `outE` via `rmValPrepProg`;
4. runs the component loop and solves `(J, X_J)` via `rmValStepTailProg`. -/
wram_def rmValStepProg (maxBoundSqP lbP prepP stepTailP : ℕ) (g, xPtr, a, hp) {
  hLb := maxBoundSqP(a, hp + 2)
  m2 := mem[hp + 2]
  h1 := lbP(a, g, xPtr, a, hLb)
  mPtr := mem[hLb]
  hp0 := prepP(g, xPtr, a, mPtr, h1, m2)
  v := stepTailP(a, g, xPtr, h1, hp)
  return v
}

/-- Full value-mode recursion for Lemma 14.1 (`rootedGraphSpec w (rmValOrderBound f) T_val`):
handles `a = 0` in `O(1)` by emitting `⟨0, []⟩`, and delegates `a ≥ 1` to `rmValStepProg`. -/
wram_def rmRecValProg (stepP : ℕ) (g, xPtr, a, hp) {
  if a == 0 {
    mem[hp + 2] := 0
    mem[hp + 3] := 0
    mem[hp] := hp + 2
    mem[hp + 1] := 2
    return hp + 4
  } else {
    v := stepP(g, xPtr, a, hp)
    return v
  }
}

/-- Helper lemma: total local space and time at level `a ≥ 1` are bounded by
`rmValLocalLinConst m T_m tLb a * (G.size + 1) + T_roc (h, a, 0) J.size + ∑ T_sub(P_c.size)`. -/
private lemma rmValStep_cost_lin_arith (sb lb rc m2 a sz : ℕ) :
    (sb + 35 * a + 40) + lb * (sz + 1) +
    (45 * a + 2000) * (sz + 1) + (110 * m2 + 140 * a + 480) * (sz + 1) +
    35 * sz + 180 + (rc + 90 * sz + 250) + 200 ≤
    (sb + lb + rc + 110 * m2 + 220 * a + 4000) * (sz + 1) := by
  have h2 : sb ≤ sb * (sz + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have h3 : rc ≤ rc * (sz + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have h4 : 35 * a ≤ 35 * a * (sz + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hr1 : (sb + lb + rc + 110 * m2 + 220 * a + 4000) * (sz + 1) =
      sb * (sz + 1) + lb * (sz + 1) + rc * (sz + 1) + 110 * m2 * (sz + 1) +
      220 * a * (sz + 1) + 4000 * (sz + 1) := by ring
  have hr2 : (45 * a + 2000) * (sz + 1) = 45 * a * (sz + 1) + 2000 * (sz + 1) := by ring
  have hr3 : (110 * m2 + 140 * a + 480) * (sz + 1) =
      110 * m2 * (sz + 1) + 140 * a * (sz + 1) + 480 * (sz + 1) := by ring
  have hr4 : 220 * a * (sz + 1) = 35 * a * (sz + 1) + 45 * a * (sz + 1) + 140 * a * (sz + 1) := by ring
  rw [hr1, hr2, hr3, hr4]; wr_omega

private lemma rmValStep_budget_arith {m T_m tLb : ℕ → ℕ} {T_roc : ℕ × ℕ × ℕ → ℕ → ℕ}
    {C_roc : ℕ × ℕ × ℕ → ℕ → ℕ}
    (hroc : ∀ p N k, (T_roc p N : ℝ) ≤ (C_roc p k : ℝ) * ((N : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)))
    {G : Graph} {R : Set ℕ} {numC a h eMax : ℕ} {L : List ℕ} {N : ℕ → List ℕ} {J : Graph}
    (ha : 1 ≤ a) (hComp : Wram.IsCompOff G R numC L N) (hNlt : ∀ c < numC, (N c).length < a)
    (heMax : eMax ≤ rmValMaxBound m a)
    (hh_eq : h = max (eMax + 1) (max 2 (3 * a * a)))
    (hJn : J.n ≤ G.n + numC * rmValMaxBound m a)
    (hJm : J.m ≤ G.m + numC * (rmValMaxBound m a * rmValMaxBound m a)) :
    let T_val := rmValRecBudget m T_m tLb C_roc
    let M := rmValMaxBound m a
    let T_sub := rmValSubBudget T_val a
    let sp0 := rmValLoopRemSpace T_sub a G L N numC 0
    let ct0 := rmValLoopRemCost T_sub M a G L N numC 0
    let totSp := 2 + (1 + rmValSumBoundCost T_m a) + tLb a * (G.size + 1) +
      rmValPrepSpaceMax M G.n G.m a + sp0 +
      (T_roc (h, a, 0) J.size + (realizeSpaceBound a 0 (m a) + G.n))
    let totCt := (rmValSumBoundCost T_m a + 35 * a + 40) + tLb a * (G.size + 1) +
      rmValPrepCost G.n G.m G.n G.m a G.n + (ct0 + 35 * numC + 180) +
      (T_roc (h, a, 0) J.size + realizeCostBound a 0 (m a) + 90 * (G.n + G.m) + 250) + 200
    totSp ≤ T_val (a, 0) G.size ∧ totCt ≤ T_val (a, 0) G.size ∧
    rmValLocalLinConst m T_m tLb a ≤ T_val (a, 0) G.size := by
  intro T_val M T_sub sp0 ct0 totSp totCt
  have hnumC_le : numC ≤ G.n := hComp.2.1
  have hsz : G.size = G.n + G.m := rfl
  have hh_le : h ≤ rmValHMax m a := by unfold rmValHMax; wr_omega
  have hJ_le : J.size ≤ rmValJScale m a * (G.size + 1) := by
    unfold rmValJScale Graph.size
    have h1 : numC * M ≤ G.n * M := Nat.mul_le_mul_right M hnumC_le
    have h2 : numC * (M * M) ≤ G.n * (M * M) := Nat.mul_le_mul_right (M * M) hnumC_le
    dsimp only [M] at h1 h2 ⊢
    wr_nlinarith
  have hsp0_le := rmValLoopRemSpace_zero_le (T_sub := T_sub) ha hComp hNlt
  have hct0_le := rmValLoopRemCost_zero_le (T_sub := T_sub) (M := M) ha hComp hNlt
  let ss : List ℕ := (List.range numC).map fun i => (bucketPieceGraph G L N numC i).size
  have hss_len : ss.length ≤ G.size + 1 := by simp [ss, hsz]; wr_omega
  have hss_sum : (ss.map (· + 1)).sum ≤ (a + 2) * (G.size + 1) := by
    have hsum_sz := sum_piece_sizes_le hComp ha hNlt
    have hadd1 : ∀ l : List ℕ, (l.map (· + 1)).sum = l.sum + l.length := by
      intro l; induction l with
      | nil => simp
      | cons x xs ih => simp [ih]; wr_omega
    rw [hadd1]
    simp only [ss, List.length_map, List.length_range]
    have : numC ≤ G.size := by wr_omega
    wr_nlinarith
  have hstep := rmValRecBudget_step_ge (T_m := T_m) (tLb := tLb) hroc ha hh_le hJ_le ss hss_len hss_sum
  dsimp only at hstep
  have hss_map : ss.map (rmValSubBudget T_val a) =
      (List.range numC).map fun i => T_sub (bucketPieceGraph G L N numC i).size := by
    simp [ss, T_sub, List.map_map, Function.comp_def]
  rw [show rmValRecBudget m T_m tLb C_roc = T_val from rfl] at hstep
  rw [hss_map] at hstep
  have hprepSp : rmValPrepSpaceMax M G.n G.m a ≤ (2 * (M * M) + a + 30) * (G.size + 1) := by
    unfold rmValPrepSpaceMax phase1Space bucketSpace
    have h1 : 2 * (G.n * (M * M)) ≤ 2 * (M * M) * (G.size + 1) := by
      rw [show 2 * (G.n * (M * M)) = 2 * (M * M) * G.n by ring]
      exact Nat.mul_le_mul_left _ (by rw [hsz]; wr_omega)
    have h2 : a ≤ a * (G.size + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have h3 : 12 + (G.n + 1 + (G.m + G.m) + (G.m + G.m)) +
        (1 + 1 + (G.m + G.m) + G.n + G.m + G.n) + G.n +
        (G.n + (G.n + 1) + (G.m + G.m) + G.n + G.n + 1) +
        ((G.n + G.n) + (G.n + 1 + 1 + G.n) + (G.m + G.m) + (G.n + 1 + 1 + G.m)) +
        G.n + 4 + 2 + 2 * G.m ≤ 30 * (G.size + 1) := by rw [hsz]; wr_omega
    have h4 : (2 * (M * M) + a + 30) * (G.size + 1) =
        2 * (M * M) * (G.size + 1) + a * (G.size + 1) + 30 * (G.size + 1) := by ring
    wr_omega
  have hprepCt : rmValPrepCost G.n G.m G.n G.m a G.n ≤ (45 * a + 2000) * (G.size + 1) := by
    unfold rmValPrepCost phase1Cost bucketCost buildNamedXCost
      Wram.incBuildCost Wram.inducedSubgraphCost Wram.compOffCost adjBuildCost
    have h1 : 45 * a ≤ 45 * a * (G.size + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have h2 : (45 * a + 2000) * (G.size + 1) = 45 * a * (G.size + 1) + 2000 * (G.size + 1) := by ring
    rw [hsz] at *; wr_omega
  have hloc_sp : 2 + (1 + rmValSumBoundCost T_m a) + tLb a * (G.size + 1) +
      rmValPrepSpaceMax M G.n G.m a + (3 * a + 2) * G.size + (realizeSpaceBound a 0 (m a) + G.n) ≤
      rmValLocalLinConst m T_m tLb a * (G.size + 1) := by
    have h1 : 2 + (1 + rmValSumBoundCost T_m a) + tLb a * (G.size + 1) +
        (2 * (M * M) + a + 30) * (G.size + 1) + (3 * a + 2) * (G.size + 1) +
        (realizeSpaceBound a 0 (m a) + 1) * (G.size + 1) ≤
        rmValLocalLinConst m T_m tLb a * (G.size + 1) := by
      have hc : rmValSumBoundCost T_m a + tLb a + realizeSpaceBound a 0 (m a) +
          2 * (M * M) + 4 * a + 40 ≤ rmValLocalLinConst m T_m tLb a := by
        have hpow_ge : 1 ≤ 2 ^ (a * a) := Nat.one_le_two_pow
        simp only [rmValLocalLinConst]; dsimp only [M]; wr_omega
      have hmul := Nat.mul_le_mul_right (G.size + 1) hc
      have hr1 : rmValSumBoundCost T_m a ≤ rmValSumBoundCost T_m a * (G.size + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      have hr2 : (rmValSumBoundCost T_m a + tLb a + realizeSpaceBound a 0 (m a) +
          2 * (M * M) + 4 * a + 40) * (G.size + 1) =
          rmValSumBoundCost T_m a * (G.size + 1) + tLb a * (G.size + 1) +
          realizeSpaceBound a 0 (m a) * (G.size + 1) + 2 * (M * M) * (G.size + 1) +
          4 * a * (G.size + 1) + 40 * (G.size + 1) := by ring
      have hr3 : (2 * (M * M) + a + 30) * (G.size + 1) =
          2 * (M * M) * (G.size + 1) + a * (G.size + 1) + 30 * (G.size + 1) := by ring
      have hr4 : (3 * a + 2) * (G.size + 1) = 3 * a * (G.size + 1) + 2 * (G.size + 1) := by ring
      have hr5 : (realizeSpaceBound a 0 (m a) + 1) * (G.size + 1) =
          realizeSpaceBound a 0 (m a) * (G.size + 1) + (G.size + 1) := by ring
      have hr6 : 4 * a * (G.size + 1) = a * (G.size + 1) + 3 * a * (G.size + 1) := by ring
      wr_omega
    have h2 : (3 * a + 2) * G.size ≤ (3 * a + 2) * (G.size + 1) := Nat.mul_le_mul_left _ (by wr_omega)
    have h3 : realizeSpaceBound a 0 (m a) + G.n ≤ (realizeSpaceBound a 0 (m a) + 1) * (G.size + 1) := by
      have h3a : realizeSpaceBound a 0 (m a) ≤ realizeSpaceBound a 0 (m a) * (G.size + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      have h3b : G.n ≤ G.size + 1 := by rw [hsz]; wr_omega
      rw [Nat.add_mul, one_mul]; wr_omega
    wr_omega
  have hloc_ct : (rmValSumBoundCost T_m a + 35 * a + 40) + tLb a * (G.size + 1) +
      rmValPrepCost G.n G.m G.n G.m a G.n + (110 * (M * M) + 140 * a + 480) * G.size +
      35 * numC + 180 + (realizeCostBound a 0 (m a) + 90 * (G.n + G.m) + 250) + 200 ≤
      rmValLocalLinConst m T_m tLb a * (G.size + 1) := by
    have hc : rmValSumBoundCost T_m a + tLb a + realizeCostBound a 0 (m a) +
        110 * (M * M) + 220 * a + 4000 ≤ rmValLocalLinConst m T_m tLb a := by
      have hpow_ge : 1 ≤ 2 ^ (a * a) := Nat.one_le_two_pow
      simp only [rmValLocalLinConst]; dsimp only [M]; wr_omega
    have hmul := Nat.mul_le_mul_right (G.size + 1) hc
    have h1 : (110 * (M * M) + 140 * a + 480) * G.size ≤ (110 * (M * M) + 140 * a + 480) * (G.size + 1) :=
      Nat.mul_le_mul_left _ (by wr_omega)
    have h5 : G.n + G.m = G.size := rfl
    have h6 : numC ≤ G.size := by wr_omega
    have hsum_ok := rmValStep_cost_lin_arith (rmValSumBoundCost T_m a) (tLb a) (realizeCostBound a 0 (m a))
      (M * M) a G.size
    have hstep_le : (rmValSumBoundCost T_m a + 35 * a + 40) + tLb a * (G.size + 1) +
        rmValPrepCost G.n G.m G.n G.m a G.n + (110 * (M * M) + 140 * a + 480) * G.size +
        35 * numC + 180 + (realizeCostBound a 0 (m a) + 90 * (G.n + G.m) + 250) + 200 ≤
        (rmValSumBoundCost T_m a + 35 * a + 40) + tLb a * (G.size + 1) +
        (45 * a + 2000) * (G.size + 1) + (110 * (M * M) + 140 * a + 480) * (G.size + 1) +
        35 * G.size + 180 + (realizeCostBound a 0 (m a) + 90 * G.size + 250) + 200 := by
      rw [h5]
      gcongr
    exact le_trans hstep_le (le_trans hsum_ok hmul)
  have hloc_base : rmValLocalLinConst m T_m tLb a ≤ rmValLocalLinConst m T_m tLb a * (G.size + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  wr_set sumT := ((List.range numC).map fun i => T_sub (bucketPieceGraph G L N numC i).size).sum
  refine ⟨?_, ?_, ?_⟩
  · have h1 : 2 + (1 + rmValSumBoundCost T_m a) + tLb a * (G.size + 1) +
        rmValPrepSpaceMax M G.n G.m a + sp0 +
        (T_roc (h, a, 0) J.size + (realizeSpaceBound a 0 (m a) + G.n)) ≤
        rmValLocalLinConst m T_m tLb a * (G.size + 1) + T_roc (h, a, 0) J.size + sumT := by
      have hsp' : sp0 ≤ sumT + (3 * a + 2) * G.size := hsp0_le
      clear hct0_le hloc_ct hstep hprepSp hprepCt hss_len hss_sum hJ_le
      wr_omega
    exact le_trans h1 hstep
  · have h2 : (rmValSumBoundCost T_m a + 35 * a + 40) + tLb a * (G.size + 1) +
        rmValPrepCost G.n G.m G.n G.m a G.n + (ct0 + 35 * numC + 180) +
        (T_roc (h, a, 0) J.size + realizeCostBound a 0 (m a) + 90 * (G.n + G.m) + 250) + 200 ≤
        rmValLocalLinConst m T_m tLb a * (G.size + 1) + T_roc (h, a, 0) J.size + sumT := by
      have hct' : ct0 ≤ sumT + (110 * (M * M) + 140 * a + 480) * G.size := hct0_le
      calc (rmValSumBoundCost T_m a + 35 * a + 40) + tLb a * (G.size + 1) +
            rmValPrepCost G.n G.m G.n G.m a G.n + (ct0 + 35 * numC + 180) +
            (T_roc (h, a, 0) J.size + realizeCostBound a 0 (m a) + 90 * (G.n + G.m) + 250) + 200
          ≤ ((rmValSumBoundCost T_m a + 35 * a + 40) + tLb a * (G.size + 1) +
              rmValPrepCost G.n G.m G.n G.m a G.n + (110 * (M * M) + 140 * a + 480) * G.size +
              35 * numC + 180 + (realizeCostBound a 0 (m a) + 90 * (G.n + G.m) + 250) + 200) +
              T_roc (h, a, 0) J.size + sumT := by
            have := hct'; clear hsp0_le hct0_le hloc_sp hloc_ct hstep hprepSp hprepCt hss_len hss_sum hJ_le hloc_base
            wr_omega
        _ ≤ rmValLocalLinConst m T_m tLb a * (G.size + 1) + T_roc (h, a, 0) J.size + sumT := by
            gcongr
    exact le_trans h2 hstep
  · exact le_trans hloc_base (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) hstep))

private lemma compOff_N_len_lt_rv {G : Graph} {Ω R : Finset ℕ} {k numC : ℕ}
    {L : List ℕ} {N : ℕ → List ℕ}
    (hLinked : IsLinkedBag G Ω R k) (hComp : Wram.IsCompOff G (R : Set ℕ) numC L N) :
    ∀ c < numC, (N c).length < k := by
  intro c hc
  obtain ⟨w, hw_lt, hwR, hLw⟩ := hComp.2.2.2.2.2.1 c hc
  have hsub : (N c).toFinset ⊆ omittedCompNbrs G R w := by
    intro p hp
    obtain ⟨_, hpR, u, hu_lt, huR, hLu, hadj⟩ :=
      ((hComp.2.2.2.2.2.2.2 c hc).2 p).mp (List.mem_toFinset.mp hp)
    rw [mem_omittedCompNbrs_iff ⟨hw_lt, hwR⟩]
    exact ⟨hpR, u, ⟨hu_lt, huR⟩,
      (hComp.2.2.2.2.1 w hw_lt hwR u hu_lt huR).mp (hLw.trans hLu.symm), hadj⟩
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup (hComp.2.2.2.2.2.2.2 c hc).1] at hcard
  exact lt_of_le_of_lt hcard (hLinked.2.2.1 w hw_lt hwR)

private structure RmValStepTailArgs where
  G : Graph
  X : List ℕ
  M_1 : List ℕ
  R : Finset ℕ
  numC : ℕ
  L : List ℕ
  N : ℕ → List ℕ
  h1 : ℕ
  hp : ℕ
  remSp : ℕ
  remCt : ℕ
  r : ℕ

private def rmValStepTailSpec (w a0 : ℕ) (f : ℕ × ℕ → ℕ) (T_val : ℕ × ℕ → ℕ → ℕ)
    (T_roc : ℕ × ℕ × ℕ → ℕ → ℕ) : Spec RmValStepTailArgs where
  pre := fun x args => ⨆ (g : ℕ) (xPtr : ℕ),
    let G := x.G; let X := x.X; let M_1 := x.M_1; let R := x.R
    let numC := x.numC; let L := x.L; let N := x.N; let h1 := x.h1; let hp := x.hp
    let m := rmValOrderBound f
    let M := rmValMaxBound m X.length
    let T_sub := rmValSubBudget T_val X.length
    let C_R := Wram.inducedGraph G M_1
    let embRList := embRListStep (Wram.inducedOrigV G M_1) G.n C_R.n
    let b1 := h1 + 12
    let h2 := b1 + (G.n + 1 + (G.m + G.m) + (G.m + G.m))
    let h3 := h2 + (1 + 1 + (G.m + G.m) + G.n + G.m + G.n)
    let h4 := h3 + G.n
    let h5 := b1 + phase1Space G.n G.m
    let h6 := h5 + (G.n + G.n)
    let h7 := h6 + (numC + 1 + 1 + G.n)
    let h8 := h7 + (G.m + G.m)
    let h9 := h5 + bucketSpace G.n G.m numC
    let lidPtr := h9 + X.length
    let stPtr := lidPtr + G.n
    let outE := stPtr + 6
    let cap := G.m + G.n * (M * M)
    let hp0 := h1 + rmValPrepSpace M G.n G.m X.length numC
    let sp0 := rmValLoopRemSpace T_sub X.length G L N numC 0
    let ct0 := rmValLoopRemCost T_sub M X.length G L N numC 0
    ⌜args = [X.length, g, xPtr, h1, hp] ∧ X.length = a0 ∧
      1 ≤ X.length ∧ G.IsValid ∧ X.Nodup ∧ (∀ v ∈ X, v < G.n) ∧
      M_1.length = G.n ∧ Wram.markSet M_1 = (R : Set ℕ) ∧ IsLinkedBag G X.toFinset R X.length ∧
      Wram.IsCompOff G (R : Set ℕ) numC L N ∧ start N numC ≤ G.m + G.m ∧
      g + G.encode.length < 2 ^ w ∧ xPtr + X.length < 2 ^ w ∧ hp + 2 < 2 ^ w ∧
      hp0 + x.remSp + x.r < 2 ^ w ∧
      2 * G.m + 4 < 2 ^ w ∧ G.n + 2 < 2 ^ w ∧
      m X.length * m X.length + 4 < 2 ^ w ∧ 3 * X.length * X.length + 10 < 2 ^ w ∧
      M + 4 < 2 ^ w ∧ X.length + 2 < 2 ^ w ∧ 2 < 2 ^ w ∧
      gfNumRowsBound X.length 0 + 2 ^ (X.length * X.length) + 2 < 2 ^ w ∧
      gfRowTblBound X.length 0 + 2 < 2 ^ w ∧ maxRowBufLen X.length 0 + 4 < 2 ^ w ∧
      G.n + numC * M + M < 2 ^ w ∧ cap + 2 < 2 ^ w ∧
      (∀ (J : Graph) (eMax : ℕ), eMax ≤ M → J.n ≤ G.n + numC * M → J.m ≤ G.m + numC * (M * M) →
        let h0 := max (eMax + 1) (max 2 (3 * X.length * X.length))
        sp0 + (T_roc (h0, X.length, 0) J.size + (realizeSpaceBound X.length 0 (m X.length) + G.n)) ≤ x.remSp ∧
        (ct0 + 35 * numC + 180) +
          (T_roc (h0, X.length, 0) J.size + realizeCostBound X.length 0 (m X.length) + 90 * (G.n + G.m) + 250) +
          80 ≤ x.remCt)⌝ *
    Assn.list g G.encode * Assn.list xPtr X *
    (hp ↦ 0) * (hp + 1 ↦ 0) *
    Assn.list h1 (rmValHdr h1 G.n G.m numC X.length) *
    rmValPrepDeadMem h1 G numC L N *
    Assn.list h3 embRList *
    Assn.adj (h4 + G.n) (h4 + G.n + G.n + 1) numC N *
    Assn.adj h6 (h6 + numC + 2) (numC + 1) (adjOf (vertPairs L G.n numC)) *
    Assn.adj h8 (h8 + numC + 2) (numC + 1) (adjOf (edgePairs G L numC)) *
    Assn.list h9 (X.map fun v => embRList.getD v 0) *
    Assn.list lidPtr (List.replicate G.n 0) *
    (stPtr ↦ C_R.n) * (stPtr + 1 ↦ C_R.m) * (stPtr + 2 ↦ hp0) * (stPtr + 3 ↦ 0) *
    (stPtr + 4 ↦ 0) * (stPtr + 5 ↦ 0) *
    Assn.list outE (Wram.padList (cap + cap) (edgeCells C_R.edges)) *
    Assn.free hp0 (x.remSp + x.r) * $ (x.remCt : ℤ)
  post := fun x args v => ⨆ (g : ℕ) (xPtr : ℕ) (outPtr : ℕ) (H : Graph),
    let G := x.G; let X := x.X; let h1 := x.h1; let hp := x.hp
    let m := rmValOrderBound f
    let M := rmValMaxBound m X.length
    let hp0 := h1 + rmValPrepSpace M G.n G.m X.length x.numC
    ⌜args = [X.length, g, xPtr, h1, hp] ∧
      hp0 ≤ outPtr ∧ outPtr + H.encode.length ≤ v ∧ v ≤ hp0 + x.remSp ∧
      ∃ hnd : X.Nodup, IsBoundedReplacement m G X hnd H⌝ *
    Assn.list g G.encode * Assn.list xPtr X *
    (hp ↦ outPtr) * (hp + 1 ↦ H.encode.length) *
    Assn.block h1 (outPtr - h1) *
    Assn.list outPtr H.encode *
    Assn.block (outPtr + H.encode.length) (v - (outPtr + H.encode.length)) *
    Assn.free v x.r

private theorem rmValStepTail_meets {w a0 : ℕ} {f : ℕ × ℕ → ℕ} {T_val : ℕ × ℕ → ℕ → ℕ}
    {T_roc : ℕ × ℕ × ℕ → ℕ → ℕ}
    {prog : Program} {fTail runLoopP solveP : ℕ}
    (hproc : prog.procs[fTail]? = some (rmValStepTailProg runLoopP solveP))
    (hrunLoop : Meets w prog runLoopP (rmValRunLoopSpec w a0 (rmValOrderBound f) T_val))
    (hsolve : Meets w prog solveP (rmValSolveSpec w f T_roc)) :
    Meets w prog fTail (rmValStepTailSpec w a0 f T_val T_roc) := by
  sep_enter x with ha0 ha1 hG hX_nd hX_lt hM1_len hM1_set hR_lb hCompR hstart hgW hxW hhpW hhp0W h2mW hGnW hm2W h3a2W hM4W ha2W hw2 hnrW hrtW hmbW hGnM_W hcapW hBds
  rcases x with ⟨G, X, M_1, R, numC, L, N, h1, hp, remSp, remCt, r⟩
  dsimp only at ha0 ha1 hG hX_nd hX_lt hM1_len hM1_set hR_lb hCompR hstart hgW hxW hhpW hhp0W h2mW hGnW hm2W h3a2W hM4W ha2W hw2 hnrW hrtW hmbW hGnM_W hcapW hBds ⊢
  subst ha0
  let m := rmValOrderBound f
  wr_set M := rmValMaxBound m X.length
  wr_set T_sub := rmValSubBudget T_val X.length
  wr_set C_R := Wram.inducedGraph G M_1
  wr_set embRList := embRListStep (Wram.inducedOrigV G M_1) G.n C_R.n
  wr_set embRfn := fun v => embRList.getD v 0
  wr_set hp0 := h1 + rmValPrepSpace M G.n G.m X.length numC
  wr_set sp0 := rmValLoopRemSpace T_sub X.length G L N numC 0
  have hnumC_le : numC ≤ G.n := hCompR.2.1
  have hCR_n : C_R.n ≤ G.n := by
    simp only [C_R, Wram.inducedGraph, Wram.subGraph, Wram.subOrigV]
    exact le_trans (List.length_filter_le _ _) (by rw [List.length_range])
  have hCR_m : C_R.m ≤ G.m := by
    simp only [C_R, Wram.inducedGraph, Wram.subGraph, Graph.m, Wram.subEdges, List.length_map, Wram.subOrigE]
    exact le_trans (List.length_filter_le _ _) (by rw [List.length_range])
  have hNlt_a : ∀ c < numC, (N c).length < X.length := compOff_N_len_lt_rv hR_lb hCompR
  have hemb_len : embRList.length = G.n := length_embRListStep _ _ _
  have hsp0_le_rem : sp0 ≤ remSp := by
    have h0 := (hBds ⟨0, []⟩ 0 (Nat.zero_le M) (Nat.zero_le _) (Nat.zero_le _)).1
    dsimp only [sp0, T_sub, M, m] at h0 ⊢; wr_omega
  wr_set remAfterLoop := remSp - sp0
  have hremLoop_eq : remSp + r = sp0 + (remAfterLoop + r) := by dsimp only [remAfterLoop]; wr_omega
  sep_apply (congrArg (Assn.free hp0) hremLoop_eq)
  have hGenc : G.encode = [G.n, G.m] ++ edgeCells G.edges := by
    simp [Graph.encode, Graph.m, encPairs, edgeCells]
  sep_apply (show Assn.list g G.encode = Assn.list g [G.n, G.m] * Assn.list (g + 2) (edgeCells G.edges) by
    rw [hGenc, Assn.list_append]; rfl)
  have hhp0_loopW : hp0 + sp0 + (remAfterLoop + r) < 2 ^ w := by
    dsimp only [remAfterLoop]; wr_omega
  have hloopPre : RmValLoopPre w X.length m T_val G C_R R numC L N
      (List.replicate G.n 0) embRList (G.m + G.n * (M * M)) hp0 (remAfterLoop + r) :=
    ⟨hG, hCR_n, hCR_m, hCompR, hNlt_a, List.length_replicate, fun c hc x hx => by
        rw [hemb_len]; exact ((hCompR.2.2.2.2.2.2.2 c hc).2 x).mp hx |>.1,
      by have h1 := Nat.mul_le_mul_right (M * M) hnumC_le; dsimp only [M] at h1 ⊢; wr_omega,
      hcapW, hGnM_W, hGnW, ha2W, by wr_omega, hhp0_loopW, hw2⟩
  have hstW : h1 + 12 + phase1Space G.n G.m + bucketSpace G.n G.m numC + X.length + G.n + 6 < 2 ^ w := by
    have : h1 + 12 + phase1Space G.n G.m + bucketSpace G.n G.m numC + X.length + G.n + 6 ≤ hp0 := by
      dsimp only [hp0, rmValPrepSpace]; wr_omega
    wr_linarith only [this, hhp0W]
  have hh1W : h1 + 12 < 2 ^ w := by wr_linarith only [hstW]
  have hg2W : g + 2 < 2 ^ w := by have := graph_encode_length G; wr_omega
  sep_step from (G, C_R, R, numC, L, N, List.replicate G.n 0, embRList, h1, hp0,
      remAfterLoop + r)
    with hlid' hJm_cap hRep heMax heMaxM hhp0_le hhpEnd_le -- hpEnd := runLoopP(...)
  clear hloopPre
  sep_apply (show Assn.list g [G.n, G.m] * Assn.list (g + 2) (edgeCells G.edges) = Assn.list g G.encode by
    rw [hGenc, Assn.list_append]; rfl)
  have hhdr_len : (rmValHdr h1 G.n G.m numC X.length).length = 12 := by simp [rmValHdr]
  sep_step -- stPtr := mem[h1 + 10]
  have hstPtr_eq : stPtr = h1 + 12 + phase1Space G.n G.m + bucketSpace G.n G.m numC + X.length + G.n := by
    rw [‹stPtr = _›]; rfl
  subst hstPtr_eq
  sep_step -- xJPtr := mem[h1 + 11]
  have hxJPtr_eq : xJPtr = h1 + 12 + phase1Space G.n G.m + bucketSpace G.n G.m numC := by
    rw [‹xJPtr = _›]; rfl
  subst hxJPtr_eq
  sep_step -- eMax := mem[stPtr + 3]
  wr_set J := compactGraph C_R numC N embRfn H_rep
  wr_set h0 := max (eMax + 1) (max 2 (3 * X.length * X.length))
  wr_set solveSp := T_roc (h0, X.length, 0) J.size + (realizeSpaceBound X.length 0 (m X.length) + G.n)
  have hH_le_M : ∀ c < numC, (H_rep c).IsSimple ∧ (H_rep c).n ≤ M := fun c hc => by
    obtain ⟨_, hr⟩ := hRep c hc
    exact ⟨hr.1, le_trans (by simpa only [List.length_range] using hr.2.2.1) (le_rmValMaxBound (hNlt_a c hc))⟩
  have hJn_le : J.n ≤ G.n + numC * M := by
    have h1 := privOff_le_add_mul (H_rep := H_rep) (N := N) (base := C_R.n) (M := M) (c := numC)
      (fun c hc => (hH_le_M c hc).2)
    change privOff H_rep N C_R.n numC ≤ G.n + numC * M; wr_omega
  have hJm_le : J.m ≤ G.m + numC * (M * M) := by
    have h1 := compactEdgesPrefix_length_le (C_R := C_R) (N := N) (embR := embRfn) (H_rep := H_rep)
      (M := M) (c := numC) hH_le_M
    change (compactEdgesPrefix C_R N embRfn H_rep numC).length ≤ G.m + numC * (M * M); wr_omega
  obtain ⟨hSpBd, hCtBd⟩ := hBds J eMax heMaxM hJn_le hJm_le
  obtain ⟨hJ_v, hXJ_nd, hXJ_lt, hadj_eq, htf_eq⟩ :=
    terminalFolio_and_adj_compactGraph_val hG hX_nd hM1_len hM1_set hR_lb.1 hCompR hRep
  have hemb_inj : Set.InjOn embRfn X.toFinset := fun x hx y hy hxy => by
    dsimp only [embRfn, embRList] at hxy
    have hx' := List.mem_toFinset.mp hx
    have hy' := List.mem_toFinset.mp hy
    obtain ⟨ix, hix, rfl⟩ := List.getElem_of_mem hx'
    obtain ⟨iy, hiy, rfl⟩ := List.getElem_of_mem hy'
    have hEq : (X.map (fun v => (embRListStep (Wram.inducedOrigV G M_1) G.n (Wram.inducedGraph G M_1).n).getD v 0))[ix]'(by simp [hix]) =
        (X.map (fun v => (embRListStep (Wram.inducedOrigV G M_1) G.n (Wram.inducedGraph G M_1).n).getD v 0))[iy]'(by simp [hiy]) := by
      simpa only [List.getElem_map] using hxy
    have hi_eq := (List.Nodup.getElem_inj_iff hXJ_nd).mp hEq
    subst hi_eq; rfl
  have hclq_gen : (completeGraph h0).HasMinor J → IsGenericFolio J (X.map embRfn).toFinset 0 :=
    fun hclq => genericFolio0_of_clique_compact_val hG hX_nd hM1_len hM1_set hR_lb.1
      hCompR hRep heMax ha1 hR_lb (Nat.lt_of_succ_le (le_max_left _ _))
      (le_trans (le_max_right 2 _) (le_max_right _ _)) hclq
  have hrem_ge_solve : solveSp ≤ remAfterLoop := by
    dsimp only [remAfterLoop, solveSp, sp0, T_sub, M, m, h0] at hSpBd ⊢; wr_omega
  wr_set remEnd := remAfterLoop - solveSp
  have hfree_solve : remAfterLoop + r = solveSp + (remEnd + r) := by dsimp only [remEnd]; wr_omega
  sep_apply (congrArg (Assn.free hpEnd) hfree_solve)
  have hsolvePre : RmValSolvePre w f T_roc G J X embRfn eMax g xPtr
      (h1 + 12 + phase1Space G.n G.m + bucketSpace G.n G.m numC + X.length + G.n + 4)
      (h1 + 12 + phase1Space G.n G.m + bucketSpace G.n G.m numC) hpEnd hp (remEnd + r) := by
    have hjW : h1 + 12 + phase1Space G.n G.m + bucketSpace G.n G.m numC + X.length + G.n + 4 +
        J.encode.length < 2 ^ w := by
      have hJe : J.encode.length = 2 + 2 * J.m := graph_encode_length J
      have h1 : h1 + 12 + phase1Space G.n G.m + bucketSpace G.n G.m numC + X.length + G.n + 4 +
          (2 + 2 * J.m) ≤ hp0 := by
        dsimp only [hp0, rmValPrepSpace, M, m] at hJm_cap ⊢; wr_omega
      wr_linarith only [hJe, h1, hhp0W]
    have hxjW : h1 + 12 + phase1Space G.n G.m + bucketSpace G.n G.m numC + X.length < 2 ^ w := by
      wr_linarith only [hstW]
    have hhpEnd_fit : hpEnd + (T_roc (max (eMax + 1) (max 2 (3 * X.length * X.length)), X.length, 0) J.size +
        (realizeSpaceBound X.length 0 (rmValOrderBound f X.length) + G.n)) + (remEnd + r) < 2 ^ w := by
      have hremEnd_eq : solveSp + remEnd = remAfterLoop := Nat.add_sub_of_le hrem_ge_solve
      have hhpEnd_le' : hpEnd ≤ hp0 + sp0 := hhpEnd_le
      have hsolve_eq : solveSp = T_roc (max (eMax + 1) (max 2 (3 * X.length * X.length)), X.length, 0) J.size +
          (realizeSpaceBound X.length 0 (rmValOrderBound f X.length) + G.n) := rfl
      wr_linarith only [hremEnd_eq, hhpEnd_le', hhp0_loopW, hsolve_eq]
    exact ⟨hG, hJ_v, hX_nd, hX_lt, hemb_inj, hXJ_nd, hXJ_lt, hadj_eq, ⟨_, htf_eq⟩,
      hclq_gen, hgW, hxW, hjW, hxjW, hhpW, hhpEnd_fit, h2mW, hGnW, hm2W, h3a2W,
      by dsimp only [M, m] at heMaxM hM4W; wr_omega, hnrW, hrtW, hmbW⟩
  sep_step from (G, J, X, embRfn, eMax, hpEnd, hp, remEnd + r)
    with hout_lo hout_hi hv_le hrepH -- v := solveP(...)
  clear hsolvePre
  sep_apply (rmValPrep_collapse_block (h1 := h1) (M := M) (a := X.length) (numC := numC)
    (G := G) (L := L) (embRList := embRList) (lid' := lid') (X_J := X.map embRfn)
    (N := N) (J := J) (st0 := J.n) (st1 := J.m) (st2 := hpEnd) (st3 := eMax)
    hCompR.1 hnumC_le hstart hemb_len hlid' (List.length_map _) hJm_cap)
  have hbig_blk : Assn.block h1 (hp0 - h1) *
      Assn.block hp0 (hpEnd - hp0) *
      Assn.block hpEnd (outPtr - hpEnd) =
      Assn.block h1 (outPtr - h1) := by
    have hh1_le_hp0 : h1 ≤ hp0 := Nat.le_add_right _ _
    rw [block_merge_rv (by wr_omega), block_merge_rv (by wr_omega)]
    congr 1; wr_omega
  sep_apply hbig_blk
  sep_apply (show Assn.free v (remEnd + r) = Assn.free v r * Assn.free (v + r) remEnd by
    rw [Nat.add_comm remEnd r, free_split_rv])
  sep_apply (show Assn.free (v + r) remEnd ≤ Assn.gc from (Assn.noDebt_list _ _).le_gc)
  have hv_bound : v ≤ hp0 + remSp := by
    dsimp only [solveSp, sp0, T_sub, M, m, h0] at hSpBd hhpEnd_le hv_le ⊢; wr_omega
  have hct_ok : (rmValLoopRemCost T_sub M X.length G L N numC 0 + 35 * numC + 180 : ℤ) +
      (T_roc (max (eMax + 1) (max 2 (3 * X.length * X.length)), X.length, 0) J.size +
        realizeCostBound X.length 0 (rmValOrderBound f X.length) + 90 * (G.n + G.m) + 250 : ℤ) + 80 ≤
      (remCt : ℤ) := by
    dsimp only [T_sub, M, m, h0] at hCtBd ⊢; exact_mod_cast hCtBd
  sep_step -- return v
  · push_cast at hct_ok ⊢; wr_linarith only [hct_ok]
  · change hp0 ≤ outPtr; wr_linarith only [hhp0_le, hout_lo]

private lemma rmValStep_merge_blocks {hp hLb mPtr h1 outPtr n : ℕ} {M_1 : List ℕ}
    (hM1 : M_1.length = n) (hLb_lo : hp + 2 + 1 ≤ hLb) (hm_lo : hLb + 2 ≤ mPtr)
    (hm_hi : mPtr + n ≤ h1) (hout_lo : h1 ≤ outPtr) :
    Assn.block (hp + 2) (hLb - (hp + 2)) *
      (hLb ↦ mPtr) * (hLb + 1 ↦ n) *
      Assn.block (hLb + 2) (mPtr - (hLb + 2)) *
      Assn.list mPtr M_1 *
      Assn.block (mPtr + n) (h1 - (mPtr + n)) *
      Assn.block h1 (outPtr - h1) ≤
      Assn.block (hp + 2) (outPtr - (hp + 2)) := by
  have hlb : (hLb ↦ mPtr) * (hLb + 1 ↦ n) *
      Assn.block (hLb + 2) (mPtr - (hLb + 2)) *
      Assn.list mPtr M_1 *
      Assn.block (mPtr + n) (h1 - (mPtr + n)) ≤
      Assn.block hLb (h1 - hLb) := by
    calc _ ≤ Assn.block hLb 1 * Assn.block (hLb + 1) 1 *
              Assn.block (hLb + 2) (mPtr - (hLb + 2)) *
              Assn.block mPtr n *
              Assn.block (mPtr + n) (h1 - (mPtr + n)) := by
          gcongr
          · exact pt_le_block_rv _ _
          · exact pt_le_block_rv _ _
          · exact Assn.list_le_block hM1
      _ = Assn.block hLb (h1 - hLb) := by
          rw [block_merge_rv (by wr_omega), block_merge_rv (by wr_omega),
              block_merge_rv (by wr_omega), block_merge_rv (by wr_omega)]
          congr 1; wr_omega
  calc Assn.block (hp + 2) (hLb - (hp + 2)) *
        (hLb ↦ mPtr) * (hLb + 1 ↦ n) *
        Assn.block (hLb + 2) (mPtr - (hLb + 2)) *
        Assn.list mPtr M_1 *
        Assn.block (mPtr + n) (h1 - (mPtr + n)) *
        Assn.block h1 (outPtr - h1)
      = Assn.block (hp + 2) (hLb - (hp + 2)) *
        ((hLb ↦ mPtr) * (hLb + 1 ↦ n) *
         Assn.block (hLb + 2) (mPtr - (hLb + 2)) *
         Assn.list mPtr M_1 *
         Assn.block (mPtr + n) (h1 - (mPtr + n))) *
        Assn.block h1 (outPtr - h1) := by ac_rfl
    _ ≤ Assn.block (hp + 2) (hLb - (hp + 2)) * Assn.block hLb (h1 - hLb) *
          Assn.block h1 (outPtr - h1) := by gcongr
    _ = Assn.block (hp + 2) (outPtr - (hp + 2)) := by
          rw [block_merge_rv (by wr_omega), block_merge_rv (by wr_omega)]
          congr 1; wr_omega

private def rmValStepSpec (w : ℕ) (m : ℕ → ℕ) (T_val : ℕ × ℕ → ℕ → ℕ) (lim : ℕ) :
    Spec (Graph × List ℕ × ℕ) where
  pre := fun (G, X, r) args => ⨆ (g : ℕ) (xPtr : ℕ) (hp : ℕ),
    ⌜args = [g, xPtr, X.length, hp] ∧ 1 ≤ X.length ∧ X.length < lim ∧
      G.IsValid ∧ X.Nodup ∧ (∀ v ∈ X, v < G.n) ∧
      g + G.encode.length < 2 ^ w ∧
      xPtr + X.length < 2 ^ w ∧ hp + T_val (X.length, 0) G.size + r < 2 ^ w⌝ *
    Assn.list g G.encode * Assn.list xPtr X *
    Assn.free hp (T_val (X.length, 0) G.size + r) * $ ((T_val (X.length, 0) G.size - 20 : ℕ) : ℤ)
  post := (rootedGraphSpec w m T_val).post

private theorem rmValStep_meets {w a : ℕ} {f : ℕ × ℕ → ℕ} {T_m tLb : ℕ → ℕ}
    {T_roc C_roc : ℕ × ℕ × ℕ → ℕ → ℕ}
    (hroc_al : ∀ p N k, (T_roc p N : ℝ) ≤ (C_roc p k : ℝ) * ((N : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)))
    {prog : Program} {fRec fStep maxBoundSqP lbP prepP stepTailP : ℕ}
    (hprocRec : prog.procs[fRec]? = some (rmRecValProg fStep))
    (hprocStep : prog.procs[fStep]? = some (rmValStepProg maxBoundSqP lbP prepP stepTailP))
    (hmaxB : Meets w prog maxBoundSqP (rmValMaxBoundSqSpec w (rmValOrderBound f) T_m))
    (hlb : Meets w prog lbP (linkedBagSpec w tLb))
    (hprep : ∀ M, Meets w prog prepP (rmValPrepSpec w M))
    (htail : ∀ a',
      Meets w prog fRec ((rootedGraphSpec w (rmValOrderBound f)
          (rmValRecBudget (rmValOrderBound f) T_m tLb C_roc)).below
          (fun x _ => x.2.1.length) a') →
      Meets w prog stepTailP (rmValStepTailSpec w a' f
          (rmValRecBudget (rmValOrderBound f) T_m tLb C_roc) T_roc))
    (ih : Meets w prog fRec ((rootedGraphSpec w (rmValOrderBound f)
      (rmValRecBudget (rmValOrderBound f) T_m tLb C_roc)).below (fun x _ => x.2.1.length) a)) :
    Meets w prog fStep (rmValStepSpec w (rmValOrderBound f)
      (rmValRecBudget (rmValOrderBound f) T_m tLb C_roc) (a + 1)) := by
  let m := rmValOrderBound f
  let T_val := rmValRecBudget m T_m tLb C_roc
  sep_enter ⟨G, X, r⟩ with ha1 hXa hG hX_nd hX_lt hgW hxW hhpW
  change hp + T_val (X.length, 0) G.size + r < 2 ^ w at hhpW
  have ih_X : Meets w prog fRec ((rootedGraphSpec w m T_val).below (fun x _ => x.2.1.length) X.length) := by
    refine ⟨rmRecValProg fStep, hprocRec, fun x args => ?_⟩
    refine (ih.tri hprocRec x args).mono_pre fun ρ => ?_
    exact Assn.mul_le_mul_of_le le_rfl (Assn.pure_mul_le.mpr fun hlt => Assn.le_pure_mul (by wr_omega) le_rfl)
  wr_set M := rmValMaxBound m X.length
  wr_set T_sub := rmValSubBudget T_val X.length
  have hloc_le_T : rmValLocalLinConst m T_m tLb X.length * (G.size + 1) ≤ T_val (X.length, 0) G.size := by
    have h2_le : 2 ≤ rmValHMax m X.length := le_trans (le_max_left _ _) (le_max_right _ _)
    have hst := rmValRecBudget_step_ge (T_m := T_m) (tLb := tLb) (N := G.size) (h := 2) (J_sz := 0)
      hroc_al ha1 h2_le (Nat.zero_le _) [] (by simp) (by simp)
    dsimp only [T_val] at hst ⊢; wr_omega
  have hloc_le_T0 : rmValLocalLinConst m T_m tLb X.length ≤ T_val (X.length, 0) G.size :=
    le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) hloc_le_T
  have hlocW : rmValLocalLinConst m T_m tLb X.length < 2 ^ w := by wr_omega
  have hw_bounds : M * M < 2 ^ w ∧ M + 4 < 2 ^ w ∧ X.length + 2 < 2 ^ w ∧ 2 < 2 ^ w ∧
      3 * X.length * X.length + 10 < 2 ^ w ∧ m X.length * m X.length + 4 < 2 ^ w ∧
      gfNumRowsBound X.length 0 + 2 ^ (X.length * X.length) + 2 < 2 ^ w ∧
      gfRowTblBound X.length 0 + 2 < 2 ^ w ∧ maxRowBufLen X.length 0 + 4 < 2 ^ w ∧
      G.n + 2 < 2 ^ w ∧ 2 * G.m + 4 < 2 ^ w := by
    have hpow_ge : 1 ≤ 2 ^ (X.length * X.length) := Nat.one_le_two_pow
    simp only [rmValLocalLinConst] at hlocW
    dsimp only [M] at hlocW ⊢
    have h3a : 3 * X.length * X.length = 3 * (X.length * X.length) := by ring
    have hGn_le : 8 * (G.size + 1) ≤ T_val (X.length, 0) G.size := by
      have hsc := one_le_rmScale X.length
      have hmul : 8 * (G.size + 1) ≤ 8 * rmScale X.length * (G.size + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 hsc)
      have h8 : 8 * rmScale X.length * (G.size + 1) ≤ T_val (X.length, 0) G.size := by
        simp only [T_val, rmValRecBudget, rmRecBudget]; wr_omega
      exact le_trans hmul h8
    have hszG : G.size = G.n + G.m := rfl
    wr_omega
  rcases hw_bounds with ⟨hM2W, hM4W, ha2W, hw2, h3a2W, hm2W, hnrW, hrtW, hmbW, hGnW, h2mW⟩
  have hT_ge_pre : 2 + (1 + rmValSumBoundCost T_m X.length) + tLb X.length * (G.size + 1) +
      rmValPrepSpaceMax M G.n G.m X.length ≤ T_val (X.length, 0) G.size := by
    have hszG : G.size = G.n + G.m := rfl
    have hprepSp : rmValPrepSpaceMax M G.n G.m X.length ≤ (2 * (M * M) + X.length + 30) * (G.size + 1) := by
      unfold rmValPrepSpaceMax phase1Space bucketSpace
      have h1 : 2 * (G.n * (M * M)) ≤ 2 * (M * M) * (G.size + 1) := by
        rw [show 2 * (G.n * (M * M)) = 2 * (M * M) * G.n by ring]
        exact Nat.mul_le_mul_left _ (by rw [hszG]; wr_omega)
      have h2 : X.length ≤ X.length * (G.size + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      have h3 : 12 + (G.n + 1 + (G.m + G.m) + (G.m + G.m)) +
          (1 + 1 + (G.m + G.m) + G.n + G.m + G.n) + G.n +
          (G.n + (G.n + 1) + (G.m + G.m) + G.n + G.n + 1) +
          ((G.n + G.n) + (G.n + 1 + 1 + G.n) + (G.m + G.m) + (G.n + 1 + 1 + G.m)) +
          G.n + 4 + 2 + 2 * G.m ≤ 30 * (G.size + 1) := by rw [hszG]; wr_omega
      have h4 : (2 * (M * M) + X.length + 30) * (G.size + 1) =
          2 * (M * M) * (G.size + 1) + X.length * (G.size + 1) + 30 * (G.size + 1) := by ring
      wr_omega
    have hc : rmValSumBoundCost T_m X.length + tLb X.length + 2 * (M * M) + X.length + 40 ≤
        rmValLocalLinConst m T_m tLb X.length := by
      have hpow_ge : 1 ≤ 2 ^ (X.length * X.length) := Nat.one_le_two_pow
      simp only [rmValLocalLinConst]; dsimp only [M]; wr_omega
    have hmul := Nat.mul_le_mul_right (G.size + 1) hc
    have hr0 : rmValSumBoundCost T_m X.length ≤ rmValSumBoundCost T_m X.length * (G.size + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have hr1 : (rmValSumBoundCost T_m X.length + tLb X.length + 2 * (M * M) + X.length + 40) * (G.size + 1) =
        rmValSumBoundCost T_m X.length * (G.size + 1) + tLb X.length * (G.size + 1) +
        (2 * (M * M) + X.length + 30) * (G.size + 1) + 10 * (G.size + 1) := by ring
    wr_omega
  wr_set remAfterMax := T_val (X.length, 0) G.size - (2 + (1 + rmValSumBoundCost T_m X.length))
  have hsp_split0 : T_val (X.length, 0) G.size + r =
      2 + ((1 + rmValSumBoundCost T_m X.length) + (remAfterMax + r)) := by
    dsimp only [remAfterMax]; wr_omega
  sep_apply (congrArg (Assn.free hp) hsp_split0)
  sep_apply free_split_rv hp 2 _
  sep_apply free_two_rv hp
  sep_step from (X.length, remAfterMax + r) with hhLb_lo hhLb_hi -- hLb := maxBoundSqP(a, hp + 2)
  sep_step -- m2 := mem[hp + 2]
  have hblk_max : (hp + 2 ↦ M * M) * Assn.block (hp + 2 + 1) (hLb - (hp + 2 + 1)) ≤
      Assn.block (hp + 2) (hLb - (hp + 2)) := by
    calc _ ≤ Assn.block (hp + 2) 1 * Assn.block (hp + 2 + 1) (hLb - (hp + 2 + 1)) := by
          gcongr; exact pt_le_block_rv _ _
      _ = Assn.block (hp + 2) (hLb - (hp + 2)) := by
          rw [block_merge_rv (by wr_omega)]; congr 1; wr_omega
  sep_apply hblk_max
  wr_set remAfterLb := remAfterMax - tLb X.length * (G.size + 1)
  have hremLb_eq : remAfterMax + r = tLb X.length * (G.size + 1) + (remAfterLb + r) := by
    dsimp only [remAfterLb, remAfterMax]; wr_omega
  sep_apply (congrArg (Assn.free hLb) hremLb_eq)
  sep_step from (X.length, G, X, remAfterLb + r)
    with hmPtr_lo hmPtr_hi hh1_le hM1_len hM1_set hR_lb -- h1 := lbP(...)
  sep_step -- mPtr := mem[hLb]
  wr_set remAfterPrep := remAfterLb - rmValPrepSpaceMax M G.n G.m X.length
  have hremPrep_eq : remAfterLb + r = rmValPrepSpaceMax M G.n G.m X.length + (remAfterPrep + r) := by
    dsimp only [remAfterPrep, remAfterLb, remAfterMax]; wr_omega
  sep_apply (congrArg (Assn.free h1) hremPrep_eq)
  have hprep_inst := hprep M
  sep_step from (G, X, M_1, h1, remAfterPrep + r) with _ hComp hstart -- hp0 := prepP(...)
  have hnumC_le : numC ≤ G.n := hComp.2.1
  have hCompR : Wram.IsCompOff G (R : Set ℕ) numC L N := by rwa [← hM1_set]
  have hNlt_a : ∀ c < numC, (N c).length < X.length := compOff_N_len_lt_rv hR_lb hCompR
  have hprep_le := rmValPrepSpace_le_max (M := M) (n := G.n) (m := G.m) (a := X.length) hnumC_le
  wr_set remTailSp := (rmValPrepSpaceMax M G.n G.m X.length - rmValPrepSpace M G.n G.m X.length numC) + remAfterPrep
  wr_set remTailCt := T_val (X.length, 0) G.size - 20 -
    ((rmValSumBoundCost T_m X.length + 35 * X.length + 40) + tLb X.length * (G.size + 1) +
      rmValPrepCost G.n G.m G.n G.m X.length G.n + 60)
  have hcapW : G.m + G.n * (M * M) + 2 < 2 ^ w := by
    unfold rmValPrepSpaceMax phase1Space bucketSpace at hT_ge_pre; wr_omega
  have hGnM_W : G.n + numC * M + M < 2 ^ w := by
    have h1 := Nat.mul_le_mul_right M hnumC_le
    have h2 : M ≤ M * M := Nat.le_mul_self M
    have h3 : G.n * M ≤ G.n * (M * M) := Nat.mul_le_mul_left G.n h2
    by_cases hGn0 : G.n = 0
    · have hnumC0 : numC = 0 := by wr_omega
      rw [hGn0, hnumC0]; simp; wr_omega
    · have hM_le_GnM2 : M ≤ G.n * (M * M) := le_trans h2 (Nat.le_mul_of_pos_left (M * M) (by wr_omega))
      unfold rmValPrepSpaceMax phase1Space bucketSpace at hT_ge_pre; wr_omega
  have hhp0_tailW : h1 + rmValPrepSpace M G.n G.m X.length numC + remTailSp + r < 2 ^ w := by
    have hsub : rmValPrepSpace M G.n G.m X.length numC +
        (rmValPrepSpaceMax M G.n G.m X.length - rmValPrepSpace M G.n G.m X.length numC) =
        rmValPrepSpaceMax M G.n G.m X.length := Nat.add_sub_of_le hprep_le
    have hrem : 2 + (1 + rmValSumBoundCost T_m X.length) + tLb X.length * (G.size + 1) +
        rmValPrepSpaceMax M G.n G.m X.length + remAfterPrep = T_val (X.length, 0) G.size := by
      dsimp only [remAfterPrep, remAfterLb, remAfterMax]
      wr_omega
    dsimp only [remTailSp]
    wr_linarith only [hsub, hrem, hhLb_hi, hh1_le, hhpW]
  have htail_bds : ∀ (J : Graph) (eMax : ℕ), eMax ≤ M → J.n ≤ G.n + numC * M → J.m ≤ G.m + numC * (M * M) →
      let h0 := max (eMax + 1) (max 2 (3 * X.length * X.length))
      rmValLoopRemSpace T_sub X.length G L N numC 0 +
        (T_roc (h0, X.length, 0) J.size + (realizeSpaceBound X.length 0 (m X.length) + G.n)) ≤ remTailSp ∧
      (rmValLoopRemCost T_sub M X.length G L N numC 0 + 35 * numC + 180) +
        (T_roc (h0, X.length, 0) J.size + realizeCostBound X.length 0 (m X.length) + 90 * (G.n + G.m) + 250) +
        80 ≤ remTailCt := by
    intro J eMax heMaxM hJn hJm
    have hbud := rmValStep_budget_arith (m := m) (T_m := T_m) (tLb := tLb) (T_roc := T_roc) hroc_al
      ha1 hCompR hNlt_a heMaxM rfl hJn hJm
    have hremSp_eq : 2 + (1 + rmValSumBoundCost T_m X.length) + tLb X.length * (G.size + 1) +
        rmValPrepSpace M G.n G.m X.length numC + remTailSp = T_val (X.length, 0) G.size := by
      have hsub := Nat.add_sub_of_le hprep_le
      dsimp only [remTailSp, remAfterPrep, remAfterLb, remAfterMax]; wr_omega
    refine ⟨?_, ?_⟩
    · have h1 := hbud.1
      dsimp only [T_sub, T_val, M] at h1 hremSp_eq hprep_le ⊢
      wr_linarith only [h1, hremSp_eq, hprep_le]
    · have h2 := hbud.2
      dsimp only [remTailCt, T_sub, T_val, M] at h2 ⊢
      wr_omega
  have htail_inst := htail X.length ih_X
  have hfree_tail : rmValPrepSpaceMax M G.n G.m X.length - rmValPrepSpace M G.n G.m X.length numC + (remAfterPrep + r) =
      remTailSp + r := by dsimp only [remTailSp]; wr_omega
  sep_apply (congrArg (Assn.free hp0) hfree_tail)
  sep_apply (congrArg (fun p => Assn.free p (remTailSp + r)) hhp0)
  sep_apply (congrArg (fun p => (h1 + 12 + phase1Space G.n G.m + bucketSpace G.n G.m numC + X.length + G.n + 2 ↦ p)) hhp0)
  clear hfree_tail hsp_split0 hremLb_eq hremPrep_eq hblk_max
  sep_step from (⟨G, X, M_1, R, numC, L, N, h1, hp, remTailSp, remTailCt, r⟩ : RmValStepTailArgs)
    with hout_lo hout_hi hv_le hrepH -- v := stepTailP(...)
  have hh1_le_out : h1 ≤ outPtr :=
    le_trans (Nat.le_add_right h1 (rmValPrepSpace (rmValMaxBound (rmValOrderBound f) X.length) G.n G.m X.length numC)) hout_lo
  sep_apply (rmValStep_merge_blocks hM1_len hhLb_lo hmPtr_lo hmPtr_hi hh1_le_out)
  have hv_le_T : v ≤ hp + T_val (X.length, 0) G.size := by
    have hv_le' : v ≤ h1 + rmValPrepSpace M G.n G.m X.length numC + remTailSp := hv_le
    have hsub := Nat.add_sub_of_le hprep_le
    have hrem : 2 + (1 + rmValSumBoundCost T_m X.length) + tLb X.length * (G.size + 1) +
        rmValPrepSpaceMax M G.n G.m X.length + remAfterPrep = T_val (X.length, 0) G.size := by
      dsimp only [remAfterPrep, remAfterLb, remAfterMax]; wr_omega
    dsimp only [remTailSp] at hv_le'
    wr_linarith only [hv_le', hsub, hrem, hhLb_hi, hh1_le]
  have hct_eq : ((rmValSumBoundCost T_m X.length + 35 * X.length + 40 : ℕ) : ℤ) +
      ((tLb X.length * (G.size + 1) : ℕ) : ℤ) +
      ((rmValPrepCost G.n G.m G.n G.m X.length G.n : ℕ) : ℤ) +
      (remTailCt : ℤ) + 60 = ((T_val (X.length, 0) G.size - 20 : ℕ) : ℤ) := by
    have hbud := rmValStep_budget_arith (m := m) (T_m := T_m) (tLb := tLb) (T_roc := T_roc) hroc_al
      ha1 hCompR hNlt_a (eMax := 0) (Nat.zero_le M) rfl (J := ⟨0, []⟩) (Nat.zero_le _) (Nat.zero_le _)
    have h2 := hbud.2
    have hsum : (rmValSumBoundCost T_m X.length + 35 * X.length + 40) + tLb X.length * (G.size + 1) +
        rmValPrepCost G.n G.m G.n G.m X.length G.n + 60 + remTailCt = T_val (X.length, 0) G.size - 20 := by
      dsimp only [remTailCt, T_val, M] at h2 ⊢; wr_omega
    exact_mod_cast (show (rmValSumBoundCost T_m X.length + 35 * X.length + 40) +
        tLb X.length * (G.size + 1) + rmValPrepCost G.n G.m G.n G.m X.length G.n + remTailCt + 60 =
        T_val (X.length, 0) G.size - 20 by wr_omega)
  clear htail_bds htail_inst hhp0_tailW hprep_inst
  sep_step -- return v
  push_cast at hct_eq ⊢; wr_linarith only [hct_eq]

theorem rmRecVal_meets {w : ℕ} {f : ℕ × ℕ → ℕ} {T_m tLb : ℕ → ℕ}
    {T_roc C_roc : ℕ × ℕ × ℕ → ℕ → ℕ}
    (hroc_al : ∀ p N k, (T_roc p N : ℝ) ≤ (C_roc p k : ℝ) * ((N : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)))
    {prog : Program} {fRec fStep maxBoundSqP lbP prepP stepTailP runLoopP solveP : ℕ}
    (hprocRec : prog.procs[fRec]? = some (rmRecValProg fStep))
    (hprocStep : prog.procs[fStep]? = some (rmValStepProg maxBoundSqP lbP prepP stepTailP))
    (hprocTail : prog.procs[stepTailP]? = some (rmValStepTailProg runLoopP solveP))
    (hmaxB : Meets w prog maxBoundSqP (rmValMaxBoundSqSpec w (rmValOrderBound f) T_m))
    (hlb : Meets w prog lbP (linkedBagSpec w tLb))
    (hprep : ∀ M, Meets w prog prepP (rmValPrepSpec w M))
    (hrunLoop : ∀ a,
      Meets w prog fRec ((rootedGraphSpec w (rmValOrderBound f)
          (rmValRecBudget (rmValOrderBound f) T_m tLb C_roc)).below
          (fun x _ => x.2.1.length) a) →
      Meets w prog runLoopP (rmValRunLoopSpec w a (rmValOrderBound f)
          (rmValRecBudget (rmValOrderBound f) T_m tLb C_roc)))
    (hsolve : Meets w prog solveP (rmValSolveSpec w f T_roc)) :
    Meets w prog fRec (rootedGraphSpec w (rmValOrderBound f)
      (rmValRecBudget (rmValOrderBound f) T_m tLb C_roc)) := by
  let m := rmValOrderBound f
  let T_val := rmValRecBudget m T_m tLb C_roc
  refine WordRAM.meets_of_below (fun x _ => x.2.1.length) hprocRec ?_
  intro a ih
  have htail : ∀ a',
      Meets w prog fRec ((rootedGraphSpec w (rmValOrderBound f)
          (rmValRecBudget (rmValOrderBound f) T_m tLb C_roc)).below
          (fun x _ => x.2.1.length) a') →
      Meets w prog stepTailP (rmValStepTailSpec w a' f
          (rmValRecBudget (rmValOrderBound f) T_m tLb C_roc) T_roc) :=
    fun a' ih' => rmValStepTail_meets hprocTail (hrunLoop a' ih') hsolve
  have hstep_at := rmValStep_meets hroc_al hprocRec hprocStep hmaxB hlb hprep htail ih
  sep_enter ⟨G, X, r⟩ with hXa hG hX_nd hX_lt hgW hxW hhpW
  by_cases ha0 : X.length = 0
  · have hX_nil : X = [] := List.eq_nil_of_length_eq_zero ha0
    subst hX_nil
    simp only [List.length_nil] at *
    have hT32 : 32 ≤ rmValRecBudget (rmValOrderBound f) T_m tLb C_roc (0, 0) G.size := by
      have h40 : 40 ≤ 4 * alEnvNat (maxWitnessBelow (rmValBaseWitness (rmValOrderBound f) T_m tLb C_roc))
          (0, 0) (rmScale 0 * (G.size + 1)) := by
        apply le_four_mul_alEnvNat (T := fun _ _ => 40)
        intro p N k
        have hbw : 40 ≤ rmValBaseWitness (rmValOrderBound f) T_m tLb C_roc p k := by
          have hpow : 1 ≤ 2 ^ (p.1 * p.1) := Nat.one_le_two_pow
          simp only [rmValBaseWitness, rmValLocalLinConst]; wr_omega
        have hmw : (40 : ℝ) ≤ (maxWitnessBelow (rmValBaseWitness (rmValOrderBound f) T_m tLb C_roc) p k : ℝ) := by
          exact_mod_cast le_trans hbw (le_maxWitnessBelow (rmValBaseWitness (rmValOrderBound f) T_m tLb C_roc) (le_refl p.1))
        have hpow1 : (1 : ℝ) ≤ ((N : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)) :=
          Real.one_le_rpow (by wr_linarith [Nat.cast_nonneg (α := ℝ) N]) (by positivity)
        wr_nlinarith
      unfold rmValRecBudget rmRecBudget
      exact le_trans (by wr_omega : 32 ≤ 40) (le_trans h40 (Nat.le_add_right _ _))
    have hT8 : 8 ≤ T_val (0, 0) G.size := by dsimp only [T_val, m]; wr_omega
    have hsp : T_val (0, 0) G.size + r = 4 + ((T_val (0, 0) G.size - 4) + r) := by wr_omega
    sep_apply (congrArg (Assn.free hp) hsp)
    sep_apply free_split_rv hp 4 _
    sep_apply (show Assn.free hp 4 =
        (hp ↦ 0) * (hp + 1 ↦ 0) * (hp + 2 ↦ 0) * (hp + 3 ↦ 0) by
      simp [Assn.free, Assn.list, List.replicate_succ, mul_assoc])
    sep_step -- if a == 0 (true branch)
    sep_step -- mem[hp+2]:=0
    sep_step -- mem[hp+3]:=0
    sep_step -- mem[hp]:=hp+2
    sep_step -- mem[hp+1]:=2
    sep_apply (show Assn.free (hp + 4) ((T_val (0, 0) G.size - 4) + r) =
        Assn.free (hp + 4) r * Assn.free (hp + 4 + r) (T_val (0, 0) G.size - 4) by
      rw [Nat.add_comm (T_val (0, 0) G.size - 4) r, free_split_rv])
    sep_apply (show Assn.free (hp + 4 + r) (T_val (0, 0) G.size - 4) ≤ Assn.gc from
      (Assn.noDebt_list _ _).le_gc)
    have hhp4W : hp + 4 < 2 ^ w := by dsimp only [T_val, m] at hT8; wr_omega
    have hrep0 : IsBoundedReplacement m G [] hX_nd ⟨0, []⟩ := isBoundedReplacement_empty_nil m G
    sep_apply (show (hp + 2 ↦ 0) * (hp + 3 ↦ 0) = Assn.list (hp + 2) (⟨0, []⟩ : Graph).encode by
      simp [Graph.encode, encPairs, Assn.list, show hp + 2 + 1 = hp + 3 by wr_omega])
    sep_apply (show (hp + 1 ↦ 2) = (hp + 1 ↦ (⟨0, []⟩ : Graph).encode.length) *
        Assn.block (hp + 2) ((hp + 2) - (hp + 2)) *
        Assn.block (hp + 2 + (⟨0, []⟩ : Graph).encode.length) (hp + 4 - (hp + 2 + (⟨0, []⟩ : Graph).encode.length)) by
      simp [Graph.encode, encPairs])
    sep_step -- return hp + 4
    exact ⟨hX_nd, hrep0⟩
  · have ha1 : 1 ≤ X.length := by wr_omega
    have hT20 : 20 ≤ rmValRecBudget (rmValOrderBound f) T_m tLb C_roc (X.length, 0) G.size := by
      have h2_le : 2 ≤ rmValHMax m X.length := le_trans (le_max_left _ _) (le_max_right _ _)
      have hst := rmValRecBudget_step_ge (T_m := T_m) (tLb := tLb) (N := G.size) (h := 2) (J_sz := 0)
        hroc_al ha1 h2_le (Nat.zero_le _) [] (by simp) (by simp)
      have hloc_ge : 20000 ≤ rmValLocalLinConst m T_m tLb X.length := by
        have hpow_ge : 1 ≤ 2 ^ (X.length * X.length) := Nat.one_le_two_pow
        simp only [rmValLocalLinConst]; wr_omega
      have hmul : rmValLocalLinConst m T_m tLb X.length ≤ rmValLocalLinConst m T_m tLb X.length * (G.size + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      dsimp only [T_val, m] at hst hloc_ge hmul ⊢; wr_omega
    sep_step -- if a == 0 (else branch)
    sep_step from (G, X, r) -- v := stepP(g, xPtr, a, hp)
    sep_step -- return v

/-! ## Section 6: Linkable module for value-mode recursion -/

/-- Deterministic linkable module for the value-mode recursion (`rmRecValProg`),
referencing external names `boundName`, `lbName`, `rocValName` plus standard helpers. -/
def rmRecValMod (boundName lbName rocValName : String) : Module String := ⟨[
  ("rm_max2", fun _ => rmMax2Prog),
  ("rm_valWriteHdr", fun _ => rmValWriteHdrProg),
  ("rm_valMaxBoundSq", fun idx => rmValMaxBoundSqProg (idx boundName)),
  ("rm_valPrep1", fun idx => rmValPrep1Prog (idx "compactPhase1") (idx "compactBucket")),
  ("rm_valPrep2", fun idx => rmValPrep2Prog (idx "copy") (idx "rm_valWriteHdr")),
  ("rm_valPrep", fun idx => rmValPrepProg
    (idx "rm_valPrep1") (idx "rm_buildNamedX") (idx "rm_valPrep2")),
  ("rm_valRunLoop", fun idx => rmValRunLoopProg (idx "rm_valLoop")),
  ("rm_valSolve", fun idx => rmValSolveProg
    (idx "rm_max2") (idx rocValName) (idx "rm_realizeFromSrc")),
  ("rm_valStepTail", fun idx => rmValStepTailProg (idx "rm_valRunLoop") (idx "rm_valSolve")),
  ("rm_valStep", fun idx => rmValStepProg
    (idx "rm_valMaxBoundSq") (idx lbName) (idx "rm_valPrep") (idx "rm_valStepTail")),
  ("rm_recVal", fun idx => rmRecValProg (idx "rm_valStep"))
]⟩

theorem rmRecValMod_noRand (boundName lbName rocValName : String) :
    (rmRecValMod boundName lbName rocValName).NoRand := by
  unfold rmRecValMod; wram_no_rand

end MinorDecomp
