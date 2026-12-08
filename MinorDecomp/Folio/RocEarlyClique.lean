module

public import MinorDecomp.Folio.RocEarlyScan
public import MinorDecomp.Folio.RowsOrCliqueApex
public import MinorDecomp.Wram.PartrecMachine
import MinorDecomp.Wram.FastArithHook

/-!
# Early clique recovery for the rows-or-clique step of Lemma 14.1 (`RocEarlyClique`)

This file implements the binary-search early-clique recovery procedure used in our formalization of
the rooted-minor subroutine of Section 14 (Lemma 14.1, which the paper obtains from
`[KPS, Theorem 3.8]`).

When the postorder pass stops early because some bag witnesses a `K_h`-minor (certifying
`(completeGraph h).HasMinor G`), it recovers an explicit `K_h`-minor model in `G` by:
1. Binary search over vertex prefixes `G_k = inducedSubgraph G (Finset.range k)` (`0 ≤ k ≤ G.n`)
   using value-mode passes with `X = []`, detail `h`, and cutoff `h` (`rocDecideKhPrefix`),
   finding the minimal `k*` such that `(completeGraph h).HasMinor G_{k*}`.
2. By `first_clique_prefix_excludes_succ`, `G_{k*}` excludes `K_{h+1}` as a minor, so one
   model-mode pass on `G_{k*}` with `X = []`, detail `h`, and cutoff `h + 1` must take the
   folio branch (`IsFolioTable G_{k*} [] _ h entries`).
3. Scanning the resulting folio table with `rocExtractKhModel` extracts a valid `K_h`-minor
   model in `G` (`rocRecoverFinal` + `rocRecoverEarlyClique`).

## Main definitions and results
* `IsRowsOrCliquePassAnswer`, `rocPassModelSpec`: specification of the model-mode postorder pass
  that either outputs the root folio table `0 :: encodeFolioTable entries` or stops early with
  `[1]` certifying `(completeGraph h).HasMinor G`.
* `rocDecideKhPrefix`, `rocDecideKhPrefix_meets`: decide `(completeGraph h).HasMinor G_k` in
  time/space `rocDecideBud T_p h G.size`.
* `rocRecoverFinal`, `rocRecoverFinal_meets`: run the model-mode pass with cutoff `h + 1` at the
  minimal positive prefix `k*` and extract `1 :: M.encode`.
* `rocRecoverEarlyClique`, `rocRecoverEarlyClique_meets`: full binary-search + extraction
  procedure with budget `rocRecoverBud T_p h G.size`, returning `1 :: M.encode`.
* `almostLinear_rocRecoverBud`: `AlmostLinear` closure via `AlmostLinear.mul_log`.
* `rocEarlyCliqueMod`: deterministic `Module String` bundling these procedures.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep

/-! ## Section 1: Postorder pass specification and budget helpers -/

/-- Output of a single model-mode postorder pass of the rows-or-clique step of Lemma 14.1, before
early-clique recovery:
either the full encoded root folio table `0 :: encodeFolioTable entries`, or `[1]` certifying
`(completeGraph h).HasMinor G`. -/
def IsRowsOrCliquePassAnswer (G : Graph) (X : List ℕ) (d h : ℕ) (out : List ℕ) : Prop :=
  (∃ (entries : List (ConcreteRow × RowWitness)) (hnd : X.Nodup),
    out = 0 :: encodeFolioTable entries ∧ IsFolioTable G X hnd d entries) ∨
  (out = [1] ∧ (completeGraph h).HasMinor G)

/-- Word-RAM specification of the model-mode postorder pass (same calling convention and layout
as `rowsOrCliqueSpec`, with `IsRowsOrCliquePassAnswer`). -/
def rocPassModelSpec (w : ℕ) (T : ℕ × ℕ × ℕ → ℕ → ℕ) :
    Spec (Graph × List ℕ × ℕ × ℕ × ℕ) where
  pre := fun (G, X, d, h, r) args => ⨆ (g : ℕ) (xPtr : ℕ) (hp : ℕ),
    ⌜args = [h, d, g, xPtr, X.length, hp] ∧
      2 ≤ h ∧ G.IsValid ∧ X.Nodup ∧ (∀ v ∈ X, v < G.n) ∧
      g + G.encode.length < 2 ^ w ∧
      xPtr + X.length < 2 ^ w ∧
      hp + T (h, X.length, d) G.size + r < 2 ^ w⌝ *
    Assn.list g G.encode * Assn.list xPtr X *
    Assn.free hp (T (h, X.length, d) G.size + r) * $ (T (h, X.length, d) G.size : ℤ)
  post := fun (G, X, d, h, r) args v => ⨆ (g : ℕ) (xPtr : ℕ) (hp : ℕ) (outPtr : ℕ) (out : List ℕ),
    ⌜args = [h, d, g, xPtr, X.length, hp] ∧
      hp + 2 ≤ outPtr ∧ outPtr + out.length ≤ v ∧
      v ≤ hp + T (h, X.length, d) G.size ∧
      IsRowsOrCliquePassAnswer G X d h out⌝ *
    Assn.list g G.encode * Assn.list xPtr X *
    (hp ↦ outPtr) * (hp + 1 ↦ out.length) *
    Assn.block (hp + 2) (outPtr - (hp + 2)) *
    Assn.list outPtr out *
    Assn.block (outPtr + out.length) (v - (outPtr + out.length)) *
    Assn.free v r

/-- Budget (time and heap words) for one binary-search probe `rocDecideKhPrefix`. -/
def rocDecideBud (T_p : ℕ × ℕ × ℕ → ℕ → ℕ) (h N : ℕ) : ℕ :=
  125 * N + 60 * T_p (h, 0, h) N + 2 * h * h + 450

/-- Budget (time and heap words) for the final model extraction `rocRecoverFinal`. -/
def rocFinalBud (T_p : ℕ × ℕ × ℕ → ℕ → ℕ) (h N : ℕ) : ℕ :=
  125 * N + 150 * T_p (h + 1, 0, h) N + 300 * h * h + 950

/-- Total budget (time and heap words) for `rocRecoverEarlyClique`. -/
def rocRecoverBud (T_p : ℕ × ℕ × ℕ → ℕ → ℕ) (h N : ℕ) : ℕ :=
  (Nat.log 2 (N + 2) + 1) * (rocDecideBud T_p h N + 60) + rocFinalBud T_p h N + 120

private lemma inducedSubgraph_range_size_le (G : Graph) {k : ℕ} (hk : k ≤ G.n) :
    (inducedSubgraph G (Finset.range k)).size ≤ G.size := by
  have hn : (inducedSubgraph G (Finset.range k)).n = k := inducedSubgraph_range_n hk
  have hm : (inducedSubgraph G (Finset.range k)).m ≤ G.m := by
    unfold inducedSubgraph Wram.subGraph Wram.subEdges Wram.subOrigE Graph.m
    simp only [List.length_map]
    exact le_trans (List.length_filter_le _ _) (by simp)
  unfold Graph.size; wr_omega

private lemma rows_len_le_encodeConcreteRows (rows : List ConcreteRow) :
    rows.length ≤ (encodeConcreteRows rows).length := by
  have h1 : ∀ ls : List ConcreteRow, ls.length ≤ (ls.flatMap ConcreteRow.encode).length := by
    intro ls; induction ls with
    | nil => simp
    | cons r rs ih =>
      have hr : 1 ≤ r.encode.length := by simp [ConcreteRow.encode, Graph.encode]
      simp only [List.length_cons, List.flatMap_cons, List.length_append]
      wr_omega
  unfold encodeConcreteRows
  simp only [List.length_cons]
  have := h1 rows; wr_omega

private lemma ptsto_le_block (a v : ℕ) : (a ↦ v) ≤ Assn.block a 1 := by
  simpa using (Assn.list_le_block (a := a) (l := [v]) (n := 1) rfl)

private lemma rocBlockMerge2 {a n₁ n₂ b : ℕ} (hb : b = a + n₁) :
    Assn.block a n₁ * Assn.block b n₂ = Assn.block a (n₁ + n₂) := by
  subst hb; exact (Assn.block_add a n₁ n₂).symm

private lemma subGraphAssn_split_enc (base n m : ℕ) (G' : Graph) (origV origE : List ℕ)
    (hGm : G'.m ≤ m) (hV : origV.length ≤ n) (hE : origE.length ≤ m) :
    Wram.subGraphAssn base n m G' origV origE ≤
      Assn.list base G'.encode *
      Assn.block (base + G'.encode.length) (2 + 2 * n + 3 * m - G'.encode.length) := by
  have hge_len : G'.encode.length = 2 + 2 * G'.m := by
    simpa [Graph.m, Nat.add_assoc] using graph_encode_length G'
  unfold Wram.subGraphAssn
  have h2 : Assn.list (base + 1 + 1 + (m + m)) origV ≤
      Assn.block (base + 1 + 1 + (m + m)) origV.length := Assn.list_le_block rfl
  have h3 : Assn.list (base + 1 + 1 + (m + m) + n) origE ≤
      Assn.block (base + 1 + 1 + (m + m) + n) origE.length := Assn.list_le_block rfl
  calc _ ≤ Assn.list base G'.encode *
        (Assn.block (base + 1 + 1 + (G'.m + G'.m)) (m + m - (G'.m + G'.m)) *
         (Assn.block (base + 1 + 1 + (m + m)) origV.length *
          Assn.block (base + 1 + 1 + (m + m) + origV.length) (n - origV.length)) *
         (Assn.block (base + 1 + 1 + (m + m) + n) origE.length *
          Assn.block (base + 1 + 1 + (m + m) + n + origE.length) (m - origE.length)) *
         Assn.block (base + 1 + 1 + (m + m) + n + m) n) := by
          simp only [mul_assoc]; gcongr
    _ = Assn.list base G'.encode *
        Assn.block (base + G'.encode.length) (2 + 2 * n + 3 * m - G'.encode.length) := by
          congr 1
          have ha1 : Assn.block (base + 1 + 1 + (m + m)) origV.length *
              Assn.block (base + 1 + 1 + (m + m) + origV.length) (n - origV.length) =
              Assn.block (base + (2 + 2 * m)) n := by
            rw [← Assn.block_add, show base + 1 + 1 + (m + m) = base + (2 + 2 * m) by wr_omega]
            congr 1; wr_omega
          have ha2 : Assn.block (base + 1 + 1 + (m + m) + n) origE.length *
              Assn.block (base + 1 + 1 + (m + m) + n + origE.length) (m - origE.length) =
              Assn.block (base + (2 + 2 * m) + n) m := by
            rw [← Assn.block_add, show base + 1 + 1 + (m + m) + n = base + (2 + 2 * m) + n by wr_omega]
            congr 1; wr_omega
          have hb1 : Assn.block (base + 1 + 1 + (G'.m + G'.m)) (m + m - (G'.m + G'.m)) *
              Assn.block (base + (2 + 2 * m)) n =
              Assn.block (base + 1 + 1 + (G'.m + G'.m)) (m + m - (G'.m + G'.m) + n) := by
            have h := (Assn.block_add (base + 1 + 1 + (G'.m + G'.m)) (m + m - (G'.m + G'.m)) n).symm
            rwa [show base + 1 + 1 + (G'.m + G'.m) + (m + m - (G'.m + G'.m)) =
              base + (2 + 2 * m) by wr_omega] at h
          have hb2 : Assn.block (base + 1 + 1 + (G'.m + G'.m)) (m + m - (G'.m + G'.m) + n) *
              Assn.block (base + (2 + 2 * m) + n) m =
              Assn.block (base + 1 + 1 + (G'.m + G'.m)) (m + m - (G'.m + G'.m) + n + m) := by
            have h := (Assn.block_add (base + 1 + 1 + (G'.m + G'.m)) (m + m - (G'.m + G'.m) + n) m).symm
            rwa [show base + 1 + 1 + (G'.m + G'.m) + (m + m - (G'.m + G'.m) + n) =
              base + (2 + 2 * m) + n by wr_omega] at h
          have hb3 : Assn.block (base + 1 + 1 + (G'.m + G'.m)) (m + m - (G'.m + G'.m) + n + m) *
              Assn.block (base + 1 + 1 + (m + m) + n + m) n =
              Assn.block (base + G'.encode.length) (2 + 2 * n + 3 * m - G'.encode.length) := by
            have h := (Assn.block_add (base + 1 + 1 + (G'.m + G'.m)) (m + m - (G'.m + G'.m) + n + m) n).symm
            rw [show base + 1 + 1 + (G'.m + G'.m) + (m + m - (G'.m + G'.m) + n + m) =
              base + 1 + 1 + (m + m) + n + m by wr_omega] at h
            rw [h]; congr 1 <;> wr_omega
          rw [ha1, ha2, hb1, hb2, hb3]

/-- Expose both `Assn.list base G'.encode` and `Assn.list (base + 2 + m + m + n) origE` from
`Wram.subGraphAssn` while collapsing the remaining cells into two blocks. -/
private lemma subGraphAssn_split_enc_oe (base n m : ℕ) (G' : Graph) (origV origE : List ℕ)
    (hGm : G'.m ≤ m) (hV : origV.length ≤ n) (hE : origE.length ≤ m) :
    Wram.subGraphAssn base n m G' origV origE ≤
      Assn.list base G'.encode *
      Assn.list (base + 2 + m + m + n) origE *
      Assn.block (base + G'.encode.length) (2 + m + m + n - G'.encode.length) *
      Assn.block (base + 2 + m + m + n + origE.length) (m - origE.length + n) := by
  have hge_len : G'.encode.length = 2 + 2 * G'.m := by
    simpa [Graph.m, Nat.add_assoc] using graph_encode_length G'
  unfold Wram.subGraphAssn
  have h2 : Assn.list (base + 1 + 1 + (m + m)) origV ≤
      Assn.block (base + 1 + 1 + (m + m)) origV.length := Assn.list_le_block rfl
  have hmid : Assn.block (base + 1 + 1 + (G'.m + G'.m)) (m + m - (G'.m + G'.m)) *
      Assn.block (base + 1 + 1 + (m + m)) origV.length *
      Assn.block (base + 1 + 1 + (m + m) + origV.length) (n - origV.length) =
      Assn.block (base + G'.encode.length) (2 + m + m + n - G'.encode.length) := by
    have ha1 : Assn.block (base + 1 + 1 + (m + m)) origV.length *
        Assn.block (base + 1 + 1 + (m + m) + origV.length) (n - origV.length) =
        Assn.block (base + 1 + 1 + (m + m)) n := by
      rw [← Assn.block_add]; congr 1; wr_omega
    rw [mul_assoc, ha1,
      show base + 1 + 1 + (m + m) = base + 1 + 1 + (G'.m + G'.m) + (m + m - (G'.m + G'.m)) by wr_omega,
      ← Assn.block_add]
    congr 1 <;> wr_omega
  have htail : Assn.block (base + 1 + 1 + (m + m) + n + origE.length) (m - origE.length) *
      Assn.block (base + 1 + 1 + (m + m) + n + m) n =
      Assn.block (base + 2 + m + m + n + origE.length) (m - origE.length + n) := by
    rw [show base + 1 + 1 + (m + m) + n + m =
        base + 1 + 1 + (m + m) + n + origE.length + (m - origE.length) by wr_omega,
      ← Assn.block_add]
    congr 1; wr_omega
  calc _ ≤ Assn.list base G'.encode *
        (Assn.block (base + 1 + 1 + (G'.m + G'.m)) (m + m - (G'.m + G'.m)) *
         Assn.block (base + 1 + 1 + (m + m)) origV.length *
         Assn.block (base + 1 + 1 + (m + m) + origV.length) (n - origV.length)) *
        Assn.list (base + 1 + 1 + (m + m) + n) origE *
        (Assn.block (base + 1 + 1 + (m + m) + n + origE.length) (m - origE.length) *
         Assn.block (base + 1 + 1 + (m + m) + n + m) n) := by
          simp only [mul_assoc]
          gcongr
    _ = _ := by
          rw [hmid, htail, show base + 1 + 1 + (m + m) + n = base + 2 + m + m + n by wr_omega]
          ac_rfl

/-- Number of binary-search steps to shrink an interval of length `d` to length `1`. -/
def rocBinSteps (d : ℕ) : ℕ :=
  if d ≤ 1 then 0 else Nat.log 2 (d - 1) + 1

theorem rocBinSteps_step {d d' : ℕ} (hd : 2 ≤ d) (hd' : d' ≤ (d + 1) / 2) :
    rocBinSteps d' + 1 ≤ rocBinSteps d := by
  unfold rocBinSteps
  have hnot : ¬ (d ≤ 1) := by wr_omega
  simp only [hnot, ↓reduceIte]
  split_ifs with h1
  · wr_omega
  · have hdiv : d' - 1 ≤ (d - 1) / 2 := by wr_omega
    have hlog1 : Nat.log 2 (d' - 1) ≤ Nat.log 2 ((d - 1) / 2) := Nat.log_mono_right hdiv
    have hge2 : 2 ≤ d - 1 := by wr_omega
    have hlog2 : Nat.log 2 (d - 1) = Nat.log 2 ((d - 1) / 2) + 1 :=
      Nat.log_of_one_lt_of_le (by norm_num) hge2
    wr_omega

theorem rocBinSteps_le_log (n : ℕ) : rocBinSteps n ≤ Nat.log 2 (n + 2) + 1 := by
  unfold rocBinSteps
  split_ifs with h
  · wr_omega
  · have := Nat.log_mono_right (b := 2) (show n - 1 ≤ n + 2 by wr_omega)
    wr_omega

/-! ## Section 2: Binary-search probe (`rocDecideKhPrefix`) -/

/-- Decide whether `G_k = inducedSubgraph G (Finset.range k)` contains a `K_h`-minor, writing the
boolean result (`0` or `1`) at `mem[resPtr]` and returning the new heap pointer `endCur`. -/
wram_def rocDecideKhPrefix (prefixP valPassP hasKhP : ℕ)
    (h, gPtr, k, resPtr, cur) {
  n := mem[gPtr]
  passHp := prefixP(gPtr, k, cur)
  gk := cur + n
  endCur := valPassP(h, h, gk, resPtr, 0, passHp)
  outPtr := mem[passHp]
  tag := mem[outPtr]
  yes := 0
  if tag == 1 {
    yes := 1
  } else {
    yes := hasKhP(h, outPtr + 1)
  }
  mem[resPtr] := yes
  return endCur
}

/-- Named input for `rocDecideKhPrefixSpec`. -/
structure RocDecidePrefixInput where
  G : Graph
  k : ℕ
  h : ℕ
  gPtr : ℕ
  resPtr : ℕ
  res0 : ℕ
  cur : ℕ
  r : ℕ

/-- Specification of `rocDecideKhPrefix`. -/
def rocDecideKhPrefixSpec (w : ℕ) (T_p : ℕ × ℕ × ℕ → ℕ → ℕ) : Spec RocDecidePrefixInput where
  pre := fun inp args =>
    let bud := rocDecideBud T_p inp.h inp.G.size
    ⌜args = [inp.h, inp.gPtr, inp.k, inp.resPtr, inp.cur] ∧
      2 ≤ inp.h ∧ inp.G.IsValid ∧ inp.k ≤ inp.G.n ∧
      inp.gPtr + inp.G.encode.length < 2 ^ w ∧
      inp.resPtr < 2 ^ w ∧
      inp.cur + bud + inp.r < 2 ^ w⌝ *
    Assn.list inp.gPtr inp.G.encode *
    (inp.resPtr ↦ inp.res0) *
    Assn.free inp.cur (bud + inp.r) *
    $ (bud : ℤ)
  post := fun inp args v => ⨆ (yes : ℕ),
    let bud := rocDecideBud T_p inp.h inp.G.size
    ⌜args = [inp.h, inp.gPtr, inp.k, inp.resPtr, inp.cur] ∧
      inp.cur ≤ v ∧ v ≤ inp.cur + bud ∧
      (yes = 0 ∨ yes = 1) ∧
      (yes = 1 ↔ (completeGraph inp.h).HasMinor (inducedSubgraph inp.G (Finset.range inp.k)))⌝ *
    Assn.list inp.gPtr inp.G.encode *
    (inp.resPtr ↦ yes) *
    Assn.block inp.cur (v - inp.cur) *
    Assn.free v inp.r

theorem rocDecideKhPrefix_meets {w : ℕ} {p : Program}
    {f prefixP valPassP hasKhP : ℕ}
    {T_p : ℕ × ℕ × ℕ → ℕ → ℕ}
    (hT_mono : ∀ q N₁ N₂, N₁ ≤ N₂ → T_p q N₁ ≤ T_p q N₂)
    (hproc : p.procs[f]? = some (rocDecideKhPrefix prefixP valPassP hasKhP))
    (hpref : Meets w p prefixP (rocBuildPrefixGraphSpec w))
    (hval : Meets w p valPassP (rowsOrCliqueValSpec w T_p))
    (hhas : Meets w p hasKhP (rocHasKhRowSpec w)) :
    Meets w p f (rocDecideKhPrefixSpec w T_p) := by
  sep_enter ⟨G, k, h, gPtr, resPtr, res0, cur, r⟩ with hh2 hG hk hgW hresW hcurW
  obtain ⟨bud, hbud_def⟩ : ∃ x, x = rocDecideBud T_p h G.size := ⟨_, rfl⟩
  rw [← hbud_def] at hcurW ⊢
  wr_set Gk := inducedSubgraph G (Finset.range k)
  have hGk_val : Gk.IsValid := inducedSubgraph_isValid hG (Finset.range k)
  have hGk_sz : Gk.size ≤ G.size := inducedSubgraph_range_size_le G hk
  have hTp_le : T_p (h, 0, h) Gk.size ≤ T_p (h, 0, h) G.size := hT_mono _ _ _ hGk_sz
  have hsp_eq : rocOffGraphSp G = 3 * G.size + 2 := by
    unfold rocOffGraphSp Graph.size; wr_omega
  have hbud_eq : bud = 125 * G.size + 60 * T_p (h, 0, h) G.size + 2 * (h * h) + 450 := by
    rw [hbud_def]; unfold rocDecideBud; ring
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hhhW : h * h < 2 ^ w := by wr_omega
  have hG_split := Wram.list_encode_eq gPtr G
  sep_apply hG_split
  sep_step -- n := mem[gPtr]
  sep_apply hG_split.symm
  have hfree_split : Assn.free cur (bud + r) =
      Assn.free cur (rocOffGraphSp G) *
      Assn.free (cur + rocOffGraphSp G) (T_p (h, ([] : List ℕ).length, h) Gk.size + r) *
      Assn.free (cur + rocOffGraphSp G + (T_p (h, 0, h) Gk.size + r))
        (bud - rocOffGraphSp G - T_p (h, 0, h) Gk.size) := by
    have hsum : bud + r = rocOffGraphSp G + ((T_p (h, 0, h) Gk.size + r) +
        (bud - rocOffGraphSp G - T_p (h, 0, h) Gk.size)) := by wr_omega
    rw [hsum, Assn.free_add', Assn.free_add', mul_assoc]; rfl
  sep_apply hfree_split
  have hpref_cost : Wram.inducedSubgraphCost G.n G.m + 20 * G.n + (2 + 2 * G.n + 3 * G.m) + 100 ≤
      125 * G.size + 250 := by
    unfold Wram.inducedSubgraphCost Graph.size; wr_omega
  sep_step from ⟨G, k, gPtr, cur⟩ with hpass -- passHp := prefixP(gPtr, k, cur)
  subst hpass
  sep_step -- gk := cur + n
  have hGk_m_le : Gk.m ≤ G.m := by
    dsimp only [Gk]; unfold inducedSubgraph Wram.subGraph Wram.subEdges Wram.subOrigE Graph.m
    simp only [List.length_map]; exact le_trans (List.length_filter_le _ _) (by simp)
  have hOV_le : (inducedOrigV G (Finset.range k)).length ≤ G.n := by
    rw [inducedOrigV_range hk]; simp; exact hk
  have hOE_le : (rocIndOrigE G (Finset.range k)).length ≤ G.m := by
    unfold rocIndOrigE Wram.subOrigE
    exact le_trans (List.length_filter_le _ _) (by simp)
  sep_apply (subGraphAssn_split_enc (cur + G.n) G.n G.m Gk
    (inducedOrigV G (Finset.range k)) (rocIndOrigE G (Finset.range k)) hGk_m_le hOV_le hOE_le)
  have hgk_enc_len : Gk.encode.length = 2 + 2 * Gk.m := by
    simpa [Graph.m, Nat.add_assoc] using graph_encode_length Gk
  have hGk_encW : cur + G.n + Gk.encode.length < 2 ^ w := by
    unfold Graph.size at hsp_eq; wr_omega
  sep_apply (show Assn.list gPtr G.encode = Assn.list gPtr G.encode * Assn.list resPtr ([] : List ℕ) by
    rw [Assn.list_nil, mul_one])
  sep_step from (Gk, ([] : List ℕ), h, h, r)
    with _ hout_lo hout_hi hv_le hans -- endCur := valPassP(...)
  on_goal 2 => simp
  simp only [List.length_nil] at hv_le
  have hpref_blk : Assn.block cur G.n * Assn.list (cur + G.n) Gk.encode *
      Assn.block (cur + G.n + Gk.encode.length) (2 + 2 * G.n + 3 * G.m - Gk.encode.length) ≤
      Assn.block cur (rocOffGraphSp G) := by
    calc _ ≤ Assn.block cur G.n * Assn.block (cur + G.n) Gk.encode.length *
          Assn.block (cur + G.n + Gk.encode.length) (2 + 2 * G.n + 3 * G.m - Gk.encode.length) := by
            gcongr; exact Assn.list_le_block rfl
      _ = Assn.block cur (rocOffGraphSp G) := by
            rw [rocBlockMerge2 rfl, rocBlockMerge2 (by wr_omega)]
            unfold rocOffGraphSp; congr 1; wr_omega
  sep_apply hpref_blk
  sep_apply (show Assn.list resPtr ([] : List ℕ) = 1 from Assn.list_nil resPtr)
  sep_step -- outPtr := mem[passHp]
  rcases hans with ⟨rows, _, hout_eq, hrows⟩ | ⟨hout_eq, hKh⟩
  · -- Folio branch: `out = 0 :: encodeConcreteRows rows`
    have hout_cons : Assn.list outPtr out =
        (outPtr ↦ 0) * Assn.list (outPtr + 1) (encodeConcreteRows rows) := by
      rw [hout_eq]; exact Assn.list_cons outPtr 0 _
    sep_apply hout_cons
    sep_step -- tag := mem[outPtr]
    sep_step -- yes := 0
    sep_step -- if tag == 1 (false)
    have hrows_val : ∀ R ∈ rows, R.IsValid 0 := fun R hR => (hrows.1 R hR).1
    have hout_len : out.length = 1 + (encodeConcreteRows rows).length := by
      rw [hout_eq]; simp; wr_omega
    have hrows_len : rows.length ≤ T_p (h, 0, h) Gk.size := by
      have := rows_len_le_encodeConcreteRows rows; wr_omega
    have htblW : outPtr + 1 + (encodeConcreteRows rows).length < 2 ^ w := by wr_omega
    sep_step from (h, rows) with hyes_iff hyes_01 -- yes := hasKhP(h, outPtr + 1)
    sep_step -- mem[resPtr] := yes
    have h1 : (cur + rocOffGraphSp G ↦ outPtr) * (cur + rocOffGraphSp G + 1 ↦ out.length) ≤
        Assn.block (cur + rocOffGraphSp G) 2 := by
      calc _ ≤ Assn.block (cur + rocOffGraphSp G) 1 * Assn.block (cur + rocOffGraphSp G + 1) 1 := by
            gcongr <;> exact ptsto_le_block _ _
        _ = Assn.block (cur + rocOffGraphSp G) 2 := rocBlockMerge2 rfl
    have h2 : (outPtr ↦ 0) * Assn.list (outPtr + 1) (encodeConcreteRows rows) ≤
        Assn.block outPtr out.length := by
      rw [← hout_cons]; exact Assn.list_le_block rfl
    have h3 : Assn.block cur (rocOffGraphSp G) * Assn.block (cur + rocOffGraphSp G) 2 *
        Assn.block (cur + rocOffGraphSp G + 2) (outPtr - (cur + rocOffGraphSp G + 2)) =
        Assn.block cur (outPtr - cur) := by
      rw [rocBlockMerge2 rfl, rocBlockMerge2 (by wr_omega)]; congr 1; wr_omega
    have h4 : Assn.block cur (outPtr - cur) * Assn.block outPtr out.length *
        Assn.block (outPtr + out.length) (endCur - (outPtr + out.length)) =
        Assn.block cur (endCur - cur) := by
      rw [rocBlockMerge2 (by wr_omega), rocBlockMerge2 (by wr_omega)]; congr 1; wr_omega
    sep_apply h1
    sep_apply h2
    sep_apply h3
    sep_apply h4
    rw [hbud_def]
    sep_step -- return endCur
    exact hyes_iff.trans (hasKhRow_iff_hasMinor hrows)
  · -- Clique branch: `out = [1]`
    have hout_one : Assn.list outPtr out = (outPtr ↦ 1) := by
      rw [hout_eq, Assn.list_cons, Assn.list_nil, mul_one]
    sep_apply hout_one
    sep_step -- tag := mem[outPtr]
    sep_step -- yes := 0
    sep_step -- if tag == 1 (true)
    sep_step -- yes := 1
    sep_step -- mem[resPtr] := yes
    have h1 : (cur + rocOffGraphSp G ↦ outPtr) * (cur + rocOffGraphSp G + 1 ↦ out.length) ≤
        Assn.block (cur + rocOffGraphSp G) 2 := by
      calc _ ≤ Assn.block (cur + rocOffGraphSp G) 1 * Assn.block (cur + rocOffGraphSp G + 1) 1 := by
            gcongr <;> exact ptsto_le_block _ _
        _ = Assn.block (cur + rocOffGraphSp G) 2 := rocBlockMerge2 rfl
    have h2 : (outPtr ↦ 1) ≤ Assn.block outPtr out.length := by
      rw [← hout_one]; exact Assn.list_le_block rfl
    have h3 : Assn.block cur (rocOffGraphSp G) * Assn.block (cur + rocOffGraphSp G) 2 *
        Assn.block (cur + rocOffGraphSp G + 2) (outPtr - (cur + rocOffGraphSp G + 2)) =
        Assn.block cur (outPtr - cur) := by
      rw [rocBlockMerge2 rfl, rocBlockMerge2 (by wr_omega)]; congr 1; wr_omega
    have h4 : Assn.block cur (outPtr - cur) * Assn.block outPtr out.length *
        Assn.block (outPtr + out.length) (endCur - (outPtr + out.length)) =
        Assn.block cur (endCur - cur) := by
      rw [rocBlockMerge2 (by wr_omega), rocBlockMerge2 (by wr_omega)]; congr 1; wr_omega
    sep_apply h1
    sep_apply h2
    sep_apply h3
    sep_apply h4
    rw [hbud_def]
    sep_step -- return endCur
    exact ⟨fun _ => hKh, fun _ => rfl⟩

/-! ## Section 3: Final model extraction at minimal prefix `k*` (`rocRecoverFinal`) -/

/-- Step 1 of final extraction: build `G_k`, run `modPassP` with cutoff `h + 1` and detail `h`,
and copy `(outPtr, outLen)` to `hp, hp + 1`, returning `endPass`. -/
wram_def rocRunFinalPass (prefixP modPassP : ℕ) (h, gPtr, k, hp, cur) {
  n := mem[gPtr]
  passHp := prefixP(gPtr, k, cur)
  gk := cur + n
  endPass := modPassP(h + 1, h, gk, hp, 0, passHp)
  outPtr := mem[passHp]
  outLen := mem[passHp + 1]
  mem[hp] := outPtr
  mem[hp + 1] := outLen
  return endPass
}

/-- Budget for `rocRunFinalPass`. -/
def rocRunPassBud (T_p : ℕ × ℕ × ℕ → ℕ → ℕ) (h N : ℕ) : ℕ :=
  125 * N + T_p (h + 1, 0, h) N + 2 * h + 350

/-- Named input for `rocRunFinalPassSpec` and `rocRecoverFinalSpec`. -/
structure RocRecoverFinalInput where
  G : Graph
  k : ℕ
  h : ℕ
  gPtr : ℕ
  hp : ℕ
  cur : ℕ
  r : ℕ

/-- Specification of `rocRunFinalPass`. -/
def rocRunFinalPassSpec (w : ℕ) (T_p : ℕ × ℕ × ℕ → ℕ → ℕ) : Spec RocRecoverFinalInput where
  pre := fun inp args =>
    let bud := rocRunPassBud T_p inp.h inp.G.size
    ⌜args = [inp.h, inp.gPtr, inp.k, inp.hp, inp.cur] ∧
      2 ≤ inp.h ∧ inp.G.IsValid ∧ inp.k ≤ inp.G.n ∧
      (completeGraph inp.h).HasMinor (inducedSubgraph inp.G (Finset.range inp.k)) ∧
      ¬ (completeGraph (inp.h + 1)).HasMinor (inducedSubgraph inp.G (Finset.range inp.k)) ∧
      inp.hp + 2 ≤ inp.cur ∧
      inp.gPtr + inp.G.encode.length < 2 ^ w ∧
      inp.cur + bud + inp.r < 2 ^ w⌝ *
    Assn.list inp.gPtr inp.G.encode *
    (inp.hp ↦ 0) * (inp.hp + 1 ↦ 0) *
    Assn.free inp.cur (bud + inp.r) *
    $ (bud : ℤ)
  post := fun inp args v => ⨆ (outPtr : ℕ) (entries : List (ConcreteRow × RowWitness)),
    let oe := rocIndOrigE inp.G (Finset.range inp.k)
    let oePtr := inp.cur + inp.G.n + 2 + inp.G.m + inp.G.m + inp.G.n
    let outLen := 1 + (encodeFolioTable entries).length
    ⌜args = [inp.h, inp.gPtr, inp.k, inp.hp, inp.cur] ∧
      inp.cur + rocOffGraphSp inp.G + 2 ≤ outPtr ∧
      outPtr + outLen ≤ v ∧
      v ≤ inp.cur + rocOffGraphSp inp.G + T_p (inp.h + 1, 0, inp.h) inp.G.size ∧
      IsFolioTable (inducedSubgraph inp.G (Finset.range inp.k)) [] List.nodup_nil inp.h entries⌝ *
    Assn.list inp.gPtr inp.G.encode *
    (inp.hp ↦ outPtr) * (inp.hp + 1 ↦ outLen) *
    Assn.block inp.cur (inp.G.n + 2 + inp.G.m + inp.G.m + inp.G.n) *
    Assn.list oePtr oe *
    Assn.block (oePtr + oe.length) (outPtr - (oePtr + oe.length)) *
    (outPtr ↦ 0) * Assn.list (outPtr + 1) (encodeFolioTable entries) *
    Assn.block (outPtr + outLen) (v - (outPtr + outLen)) *
    Assn.free v inp.r

theorem rocRunFinalPass_meets {w : ℕ} {p : Program}
    {f prefixP modPassP : ℕ}
    {T_p : ℕ × ℕ × ℕ → ℕ → ℕ}
    (hT_mono : ∀ q N₁ N₂, N₁ ≤ N₂ → T_p q N₁ ≤ T_p q N₂)
    (hproc : p.procs[f]? = some (rocRunFinalPass prefixP modPassP))
    (hpref : Meets w p prefixP (rocBuildPrefixGraphSpec w))
    (hmod : Meets w p modPassP (rocPassModelSpec w T_p)) :
    Meets w p f (rocRunFinalPassSpec w T_p) := by
  sep_enter ⟨G, k, h, gPtr, hp, cur, r⟩ with hh2 hG hk hKh hnoKh1 hhp_cur hgW hcurW
  obtain ⟨bud, hbud_def⟩ : ∃ x, x = rocRunPassBud T_p h G.size := ⟨_, rfl⟩
  rw [← hbud_def] at hcurW ⊢
  obtain ⟨sp, hsp_def⟩ : ∃ x, x = rocOffGraphSp G := ⟨_, rfl⟩
  obtain ⟨Gk, hGk_def⟩ : ∃ x, x = inducedSubgraph G (Finset.range k) := ⟨_, rfl⟩
  obtain ⟨oe, hoe_def⟩ : ∃ x, x = rocIndOrigE G (Finset.range k) := ⟨_, rfl⟩
  obtain ⟨tpVal, htp_def⟩ : ∃ x, x = T_p (h + 1, 0, h) Gk.size := ⟨_, rfl⟩
  have hnoKh1' : ¬ (completeGraph (h + 1)).HasMinor Gk := hGk_def.symm ▸ hnoKh1
  have hGk_val : Gk.IsValid := hGk_def.symm ▸ inducedSubgraph_isValid hG (Finset.range k)
  have hGk_sz : Gk.size ≤ G.size := hGk_def.symm ▸ inducedSubgraph_range_size_le G hk
  have hTp_le : tpVal ≤ T_p (h + 1, 0, h) G.size := htp_def.symm ▸ hT_mono _ _ _ hGk_sz
  have hsp_eq : sp = 3 * G.size + 2 := by
    rw [hsp_def]; unfold rocOffGraphSp Graph.size; wr_omega
  have hbud_eq : bud = 125 * G.size + T_p (h + 1, 0, h) G.size + 2 * h + 350 := hbud_def
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hG_split := Wram.list_encode_eq gPtr G
  sep_apply hG_split
  sep_step -- n := mem[gPtr]
  sep_apply hG_split.symm
  have hfree_split : Assn.free cur (bud + r) =
      Assn.free cur sp *
      Assn.free (cur + sp) (tpVal + r) *
      Assn.free (cur + sp + (tpVal + r)) (bud - sp - tpVal) := by
    have hsum : bud + r = sp + ((tpVal + r) + (bud - sp - tpVal)) := by wr_omega
    rw [hsum, Assn.free_add', Assn.free_add', mul_assoc]
  sep_apply hfree_split
  have hpref_cost : Wram.inducedSubgraphCost G.n G.m + 20 * G.n + (2 + 2 * G.n + 3 * G.m) + 100 ≤
      125 * G.size + 250 := by
    unfold Wram.inducedSubgraphCost Graph.size; wr_omega
  rw [hsp_def]
  sep_step from ⟨G, k, gPtr, cur⟩ with hpass -- passHp := prefixP(gPtr, k, cur)
  rw [← hsp_def] at hpass ⊢
  subst hpass
  sep_step -- gk := cur + n
  have hGk_m_le : Gk.m ≤ G.m := by
    rw [hGk_def]; unfold inducedSubgraph Wram.subGraph Wram.subEdges Wram.subOrigE Graph.m
    simp only [List.length_map]; exact le_trans (List.length_filter_le _ _) (by simp)
  have hOV_le : (inducedOrigV G (Finset.range k)).length ≤ G.n := by
    rw [inducedOrigV_range hk]; simp; exact hk
  have hOE_le : oe.length ≤ G.m := by
    rw [hoe_def]; unfold rocIndOrigE Wram.subOrigE
    exact le_trans (List.length_filter_le _ _) (by simp)
  have hsg_split : Wram.subGraphAssn (cur + G.n) G.n G.m
        (inducedSubgraph G (Finset.range k)) (inducedOrigV G (Finset.range k))
        (rocIndOrigE G (Finset.range k)) ≤
      Assn.list (cur + G.n) Gk.encode *
      Assn.list (cur + G.n + 2 + G.m + G.m + G.n) oe *
      Assn.block (cur + G.n + Gk.encode.length) (2 + G.m + G.m + G.n - Gk.encode.length) *
      Assn.block (cur + G.n + 2 + G.m + G.m + G.n + oe.length) (G.m - oe.length + G.n) := by
    rw [← hGk_def, ← hoe_def]
    exact subGraphAssn_split_enc_oe (cur + G.n) G.n G.m Gk
      (inducedOrigV G (Finset.range k)) oe hGk_m_le hOV_le hOE_le
  sep_apply hsg_split
  have hgk_enc_len : Gk.encode.length = 2 + 2 * Gk.m := by
    simpa [Graph.m, Nat.add_assoc] using graph_encode_length Gk
  have hGk_encW : cur + G.n + Gk.encode.length < 2 ^ w := by
    unfold Graph.size at hsp_eq; wr_omega
  sep_apply (show Assn.list gPtr G.encode = Assn.list gPtr G.encode * Assn.list hp ([] : List ℕ) by
    rw [Assn.list_nil, mul_one])
  have hfree_tp : Assn.free (cur + sp) (tpVal + r) =
      Assn.free (cur + sp) (T_p (h + 1, ([] : List ℕ).length, h) Gk.size + r) := by
    rw [htp_def]; rfl
  sep_apply hfree_tp
  sep_step from (Gk, ([] : List ℕ), h, h + 1, r)
    with _ hout_lo hout_hi hv_le hans -- endPass := modPassP(...)
  on_goal 2 => simp
  simp only [List.length_nil, ← htp_def] at hv_le ⊢
  sep_apply (show Assn.list hp ([] : List ℕ) = 1 from Assn.list_nil hp)
  rcases hans with ⟨entries, _, hout_eq, hent⟩ | ⟨_, hKh1⟩
  swap
  · exact absurd hKh1 hnoKh1'
  sep_step -- outPtr := mem[passHp]
  sep_step -- outLen := mem[passHp + 1]
  sep_step -- mem[hp] := outPtr
  sep_step -- mem[hp + 1] := outLen
  have hsg1 : Assn.block cur G.n * Assn.list (cur + G.n) Gk.encode *
      Assn.block (cur + G.n + Gk.encode.length) (2 + G.m + G.m + G.n - Gk.encode.length) ≤
      Assn.block cur (G.n + 2 + G.m + G.m + G.n) := by
    calc _ ≤ Assn.block cur G.n * Assn.block (cur + G.n) Gk.encode.length *
          Assn.block (cur + G.n + Gk.encode.length) (2 + G.m + G.m + G.n - Gk.encode.length) := by
            gcongr; exact Assn.list_le_block rfl
      _ = Assn.block cur (G.n + 2 + G.m + G.m + G.n) := by
            rw [rocBlockMerge2 rfl, rocBlockMerge2 (by wr_omega)]; congr 1; wr_omega
  have h1 : (cur + sp ↦ outPtr) * (cur + sp + 1 ↦ out.length) ≤
      Assn.block (cur + sp) 2 := by
    calc _ ≤ Assn.block (cur + sp) 1 * Assn.block (cur + sp + 1) 1 := by
          gcongr <;> exact ptsto_le_block _ _
      _ = Assn.block (cur + sp) 2 := rocBlockMerge2 rfl
  have hmid : Assn.block (cur + G.n + 2 + G.m + G.m + G.n + oe.length) (G.m - oe.length + G.n) *
      Assn.block (cur + sp) 2 *
      Assn.block (cur + sp + 2) (outPtr - (cur + sp + 2)) =
      Assn.block (cur + G.n + 2 + G.m + G.m + G.n + oe.length)
        (outPtr - (cur + G.n + 2 + G.m + G.m + G.n + oe.length)) := by
    have hsp_raw : sp = G.n + (2 + 2 * G.n + 3 * G.m) := hsp_def
    rw [rocBlockMerge2 (by wr_omega), rocBlockMerge2 (by wr_omega)]; congr 1; wr_omega
  have hout_cons : Assn.list outPtr out =
      (outPtr ↦ 0) * Assn.list (outPtr + 1) (encodeFolioTable entries) := by
    rw [hout_eq]; exact Assn.list_cons outPtr 0 _
  have hout_len : out.length = 1 + (encodeFolioTable entries).length := by
    rw [hout_eq]; simp; wr_omega
  sep_apply hsg1
  sep_apply h1
  sep_apply hmid
  sep_apply hout_cons
  have hsp_raw : sp = G.n + (2 + 2 * G.n + 3 * G.m) := hsp_def
  rw [hout_len, hoe_def]
  sep_step -- return endPass

/-- Run `runPassP` on `G_k` (which contains `K_h` and excludes `K_{h+1}`), extract `1 :: M.encode`
at `endPass`, store `(endPass, mLen)` at `hp`, and return `slotBuf + h * h`. -/
wram_def rocRecoverFinal (runPassP extractP : ℕ)
    (h, gPtr, k, hp, cur) {
  n := mem[gPtr]
  m := mem[gPtr + 1]
  oePtr := cur + n + 2 + m + m + n
  endPass := runPassP(h, gPtr, k, hp, cur)
  outPtr := mem[hp]
  outLen := mem[hp + 1]
  outCap := outLen + h * h + 4
  slotBuf := endPass + outCap
  mLen := extractP(h, outPtr + 1, oePtr, endPass, slotBuf)
  mem[hp] := endPass
  mem[hp + 1] := mLen
  return slotBuf + h * h
}

/-- Specification of `rocRecoverFinal`. -/
def rocRecoverFinalSpec (w : ℕ) (T_p : ℕ × ℕ × ℕ → ℕ → ℕ) : Spec RocRecoverFinalInput where
  pre := fun inp args =>
    let bud := rocFinalBud T_p inp.h inp.G.size
    ⌜args = [inp.h, inp.gPtr, inp.k, inp.hp, inp.cur] ∧
      2 ≤ inp.h ∧ inp.G.IsValid ∧ inp.k ≤ inp.G.n ∧
      (completeGraph inp.h).HasMinor (inducedSubgraph inp.G (Finset.range inp.k)) ∧
      ¬ (completeGraph (inp.h + 1)).HasMinor (inducedSubgraph inp.G (Finset.range inp.k)) ∧
      inp.hp + 2 ≤ inp.cur ∧
      inp.gPtr + inp.G.encode.length < 2 ^ w ∧
      inp.cur + bud + inp.r < 2 ^ w⌝ *
    Assn.list inp.gPtr inp.G.encode *
    (inp.hp ↦ 0) * (inp.hp + 1 ↦ 0) *
    Assn.free inp.cur (bud + inp.r) *
    $ (bud : ℤ)
  post := fun inp args v => ⨆ (outPtr : ℕ) (M : MinorModel),
    let bud := rocFinalBud T_p inp.h inp.G.size
    let out := 1 :: M.encode
    ⌜args = [inp.h, inp.gPtr, inp.k, inp.hp, inp.cur] ∧
      inp.cur ≤ outPtr ∧ outPtr + out.length ≤ v ∧
      v ≤ inp.cur + bud ∧
      M.IsModel (completeGraph inp.h) inp.G⌝ *
    Assn.list inp.gPtr inp.G.encode *
    (inp.hp ↦ outPtr) * (inp.hp + 1 ↦ out.length) *
    Assn.block inp.cur (outPtr - inp.cur) *
    Assn.list outPtr out *
    Assn.block (outPtr + out.length) (v - (outPtr + out.length)) *
    Assn.free v inp.r

theorem rocRecoverFinal_meets {w : ℕ} {p : Program}
    {f runPassP extractP : ℕ}
    {T_p : ℕ × ℕ × ℕ → ℕ → ℕ}
    (hproc : p.procs[f]? = some (rocRecoverFinal runPassP extractP))
    (hrun : Meets w p runPassP (rocRunFinalPassSpec w T_p))
    (hext : Meets w p extractP (rocExtractKhModelSpec w)) :
    Meets w p f (rocRecoverFinalSpec w T_p) := by
  sep_enter ⟨G, k, h, gPtr, hp, cur, r⟩ with hh2 hG hk hKh hnoKh1 hhp_cur hgW hcurW
  obtain ⟨bud, hbud_def⟩ : ∃ x, x = rocFinalBud T_p h G.size := ⟨_, rfl⟩
  rw [← hbud_def] at hcurW ⊢
  obtain ⟨rpBud, hrp_def⟩ : ∃ x, x = rocRunPassBud T_p h G.size := ⟨_, rfl⟩
  obtain ⟨tpVal, htp_def⟩ : ∃ x, x = T_p (h + 1, 0, h) G.size := ⟨_, rfl⟩
  obtain ⟨tailSp, htail_def⟩ : ∃ x, x = tpVal + 2 * (h * h) + 8 := ⟨_, rfl⟩
  have hGsz : G.size = G.n + G.m := rfl
  have hsp_eq : rocOffGraphSp G = 3 * G.size + 2 := by
    unfold rocOffGraphSp Graph.size; wr_omega
  have hbud_eq : bud = 125 * G.size + 150 * tpVal + 300 * (h * h) + 950 := by
    rw [hbud_def, htp_def]; unfold rocFinalBud; ring
  have hrp_eq : rpBud = 125 * G.size + tpVal + 2 * h + 350 := by
    rw [hrp_def, htp_def]; rfl
  have hhhW : h * h < 2 ^ w := by wr_omega
  have hh_le_hh : h ≤ h * h := Nat.le_mul_self h
  have hG_split := Wram.list_encode_eq gPtr G
  sep_apply hG_split
  sep_step -- n := mem[gPtr]
  sep_step -- m := mem[gPtr + 1]
  sep_apply hG_split.symm
  sep_step -- oePtr := cur + n + 2 + m + m + n
  have hfree_split : Assn.free cur (bud + r) =
      Assn.free cur (rpBud + (tailSp + r)) *
      Assn.free (cur + (rpBud + (tailSp + r))) (bud - rpBud - tailSp) := by
    have hsum : bud + r = (rpBud + (tailSp + r)) + (bud - rpBud - tailSp) := by wr_omega
    rw [hsum, Assn.free_add']
  sep_apply hfree_split
  rw [hrp_def]
  sep_step from ⟨G, k, h, gPtr, hp, cur, tailSp + r⟩
    with hoe_out hout_end hend_le hent -- endPass := runPassP(...)
  rw [← hrp_def]
  rw [← htp_def] at hend_le
  sep_step -- outPtr := mem[hp]
  sep_step -- outLen := mem[hp + 1]
  sep_step -- outCap := outLen + h * h + 4
  sep_step -- slotBuf := endPass + outCap
  obtain ⟨encLen, hencLen_def⟩ : ∃ x, x = (encodeFolioTable entries).length := ⟨_, rfl⟩
  have hOE_le : (rocIndOrigE G (Finset.range k)).length ≤ G.m := by
    unfold rocIndOrigE Wram.subOrigE
    exact le_trans (List.length_filter_le _ _) (by simp)
  have hoe_out_le : cur + G.n + 2 + G.m + G.m + G.n + (rocIndOrigE G (Finset.range k)).length ≤ outPtr := by
    unfold rocOffGraphSp at hoe_out; wr_omega
  have henc_le : encLen ≤ tpVal := by wr_omega
  have hmK_le : h * (h - 1) / 2 ≤ h * h := by
    have : h * (h - 1) ≤ h * h := Nat.mul_le_mul_left h (Nat.sub_le h 1)
    wr_omega
  have htail_split : Assn.free endPass (tailSp + r) =
      Assn.free endPass outCap *
      Assn.free (endPass + outCap) (h * h) *
      Assn.free (endPass + outCap + h * h) r *
      Assn.free (endPass + outCap + h * h + r) (tailSp - outCap - h * h) := by
    have hsum : tailSp + r = outCap + (h * h + (r + (tailSp - outCap - h * h))) := by wr_omega
    rw [hsum, Assn.free_add', Assn.free_add', Assn.free_add', mul_assoc, mul_assoc]
  rw [← hencLen_def]
  sep_apply htail_split
  sep_step from ⟨G, k, h, entries, outPtr + 1, oePtr, endPass, outCap, endPass + outCap⟩
    with hmLen_eq hmLen_le hM_ok -- mLen := extractP(...)
  sep_step -- mem[hp] := endPass
  sep_step -- mem[hp + 1] := mLen
  have hpre1 : Assn.block cur (G.n + 2 + G.m + G.m + G.n) *
      Assn.list (cur + G.n + 2 + G.m + G.m + G.n) (rocIndOrigE G (Finset.range k)) *
      Assn.block (cur + G.n + 2 + G.m + G.m + G.n + (rocIndOrigE G (Finset.range k)).length)
        (outPtr - (cur + G.n + 2 + G.m + G.m + G.n + (rocIndOrigE G (Finset.range k)).length)) ≤
      Assn.block cur (outPtr - cur) := by
    calc _ ≤ Assn.block cur (G.n + 2 + G.m + G.m + G.n) *
          Assn.block (cur + G.n + 2 + G.m + G.m + G.n) (rocIndOrigE G (Finset.range k)).length *
          Assn.block (cur + G.n + 2 + G.m + G.m + G.n + (rocIndOrigE G (Finset.range k)).length)
            (outPtr - (cur + G.n + 2 + G.m + G.m + G.n + (rocIndOrigE G (Finset.range k)).length)) := by
            gcongr; exact Assn.list_le_block rfl
      _ = Assn.block cur (outPtr - cur) := by
            rw [rocBlockMerge2 (by wr_omega), rocBlockMerge2 (by wr_omega)]; congr 1; wr_omega
  have hpre2 : (outPtr ↦ 0) * Assn.list (outPtr + 1) (encodeFolioTable entries) ≤
      Assn.block outPtr (1 + encLen) := by
    calc _ ≤ Assn.block outPtr 1 * Assn.block (outPtr + 1) encLen := by
          gcongr; exact ptsto_le_block _ _; exact Assn.list_le_block hencLen_def.symm
      _ = Assn.block outPtr (1 + encLen) := rocBlockMerge2 rfl
  have hpre3 : Assn.block cur (outPtr - cur) * Assn.block outPtr (1 + encLen) *
      Assn.block (outPtr + (1 + encLen)) (endPass - (outPtr + (1 + encLen))) =
      Assn.block cur (endPass - cur) := by
    rw [rocBlockMerge2 (by wr_omega), rocBlockMerge2 (by wr_omega)]; congr 1; wr_omega
  have hpost1 : Assn.free (endPass + mLen) (outCap - mLen) *
      Assn.block (endPass + outCap) (h * h) ≤
      Assn.block (endPass + (1 :: M.encode).length)
        (endPass + outCap + h * h - (endPass + (1 :: M.encode).length)) := by
    calc _ ≤ Assn.block (endPass + mLen) (outCap - mLen) *
          Assn.block (endPass + outCap) (h * h) := by
            gcongr; exact Assn.list_le_block List.length_replicate
      _ = Assn.block (endPass + (1 :: M.encode).length)
            (endPass + outCap + h * h - (endPass + (1 :: M.encode).length)) := by
            rw [rocBlockMerge2 (by wr_omega)]; simp only [List.length_cons]; congr 1 <;> wr_omega
  sep_apply hpre1
  sep_apply hpre2
  sep_apply hpre3
  sep_apply hpost1
  rw [hbud_def]
  sep_step -- return slotBuf + h * h

/-! ## Section 4: Binary search + extraction (`rocRecoverEarlyClique`) -/

/-- Recover an explicit `K_h`-minor model in `G` given `(completeGraph h).HasMinor G` by binary
searching vertex prefixes `G_k` via `decideP` and running `finalP` at the minimal positive prefix
(the rows-or-clique step of Lemma 14.1). -/
wram_def rocRecoverEarlyClique (decideP finalP : ℕ) (h, gPtr, hp) {
  lo := 0
  hi := mem[gPtr]
  cur := hp + 3
  while lo + 1 < hi {
    mid := lo + (hi - lo) / 2
    cur := decideP(h, gPtr, mid, hp + 2, cur)
    yes := mem[hp + 2]
    if yes == 1 {
      hi := mid
    } else {
      lo := mid
    }
  }
  endCur := finalP(h, gPtr, hi, hp, cur)
  return endCur
}

/-- Specification of `rocRecoverEarlyClique`. -/
def rocRecoverEarlyCliqueSpec (w : ℕ) (T_p : ℕ × ℕ × ℕ → ℕ → ℕ) :
    Spec (Graph × ℕ × ℕ) where
  pre := fun (G, h, r) args => ⨆ (g : ℕ) (hp : ℕ),
    let bud := rocRecoverBud T_p h G.size
    ⌜args = [h, g, hp] ∧
      2 ≤ h ∧ G.IsValid ∧ (completeGraph h).HasMinor G ∧
      g + G.encode.length < 2 ^ w ∧
      hp + bud + r < 2 ^ w⌝ *
    Assn.list g G.encode *
    Assn.free hp (bud + r) *
    $ (bud : ℤ)
  post := fun (G, h, r) args v => ⨆ (g : ℕ) (hp : ℕ) (outPtr : ℕ) (M : MinorModel),
    let bud := rocRecoverBud T_p h G.size
    let out := 1 :: M.encode
    ⌜args = [h, g, hp] ∧
      hp + 2 ≤ outPtr ∧ outPtr + out.length ≤ v ∧
      v ≤ hp + bud ∧
      M.IsModel (completeGraph h) G⌝ *
    Assn.list g G.encode *
    (hp ↦ outPtr) * (hp + 1 ↦ out.length) *
    Assn.block (hp + 2) (outPtr - (hp + 2)) *
    Assn.list outPtr out *
    Assn.block (outPtr + out.length) (v - (outPtr + out.length)) *
    Assn.free v r

theorem rocRecoverEarlyClique_meets {w : ℕ} {p : Program}
    {f decideP finalP : ℕ}
    {T_p : ℕ × ℕ × ℕ → ℕ → ℕ}
    (hproc : p.procs[f]? = some (rocRecoverEarlyClique decideP finalP))
    (hdec : Meets w p decideP (rocDecideKhPrefixSpec w T_p))
    (hfin : Meets w p finalP (rocRecoverFinalSpec w T_p)) :
    Meets w p f (rocRecoverEarlyCliqueSpec w T_p) := by
  sep_enter ⟨G, h, r⟩ with hh2 hG hKh hgW hhpW
  obtain ⟨decB, hdecB_eq⟩ : ∃ x, x = rocDecideBud T_p h G.size := ⟨_, rfl⟩
  obtain ⟨finB, hfinB_eq⟩ : ∃ x, x = rocFinalBud T_p h G.size := ⟨_, rfl⟩
  obtain ⟨maxSteps, hmax_eq⟩ : ∃ x, x = Nat.log 2 (G.size + 2) + 1 := ⟨_, rfl⟩
  have hbud_eq : rocRecoverBud T_p h G.size = maxSteps * (decB + 60) + finB + 120 := by
    rw [hdecB_eq, hfinB_eq, hmax_eq]; rfl
  rw [hbud_eq] at hhpW ⊢
  have hGn_pos : 1 ≤ G.n := by
    by_contra h0
    have hGn0 : G.n = 0 := by wr_omega
    have hG0 : inducedSubgraph G (Finset.range 0) = G := by
      rw [← hGn0]; exact inducedSubgraph_range_self hG
    exact not_hasMinor_completeGraph_range_zero hh2 (hG0.symm ▸ hKh)
  have hG_split := Wram.list_encode_eq g G
  have hmul : maxSteps * (decB + 60) = maxSteps * decB + maxSteps * 60 := Nat.mul_add _ _ _
  have hfree3 : Assn.free hp (maxSteps * (decB + 60) + finB + 120 + r) =
      (hp ↦ 0) * ((hp + 1) ↦ 0) * ((hp + 2) ↦ 0) *
      Assn.free (hp + 3) (maxSteps * decB + finB + r) *
      Assn.free (hp + 3 + (maxSteps * decB + finB + r)) (maxSteps * 60 + 117) := by
    have hsum : maxSteps * (decB + 60) + finB + 120 + r =
        1 + (1 + (1 + ((maxSteps * decB + finB + r) + (maxSteps * 60 + 117)))) := by wr_omega
    have hf1 : ∀ a : ℕ, Assn.free a 1 = (a ↦ 0) := fun a => by
      rw [show (1 : ℕ) = 0 + 1 from rfl, Assn.free_succ, Assn.free_zero, mul_one]
    conv_lhs => rw [hsum, Assn.free_add', Assn.free_add', Assn.free_add', Assn.free_add']
    rw [hf1 hp, hf1 (hp + 1), hf1 (hp + 1 + 1),
      show hp + 1 + 1 = hp + 2 by wr_omega, show hp + 2 + 1 = hp + 3 by wr_omega]
    ac_rfl
  sep_apply hfree3
  sep_step -- lo := 0
  sep_apply hG_split
  sep_step -- hi := mem[gPtr]
  sep_apply hG_split.symm
  sep_step -- cur := hp + 3
  sep_while (fun (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    let lo := st.1
    let hi := st.2.1
    let cur := st.2.2.1
    let mid := st.2.2.2.1
    let yes := st.2.2.2.2.1
    let resVal := st.2.2.2.2.2
    let rem := rocBinSteps (hi - lo)
    (⟨[h, g, hp, lo, hi, cur, mid, yes, 0],
      lo < hi ∧ hi ≤ G.n ∧ hp + 3 ≤ cur ∧
        cur + rem * decB ≤ hp + 3 + maxSteps * decB ∧
        ¬ (completeGraph h).HasMinor (inducedSubgraph G (Finset.range lo)) ∧
        (completeGraph h).HasMinor (inducedSubgraph G (Finset.range hi)),
      (rem * (decB + 50) + finB + 50 : ℤ),
      [Assn.list g G.encode,
       hp ↦ 0, hp + 1 ↦ 0, hp + 2 ↦ resVal,
       Assn.block (hp + 3) (cur - (hp + 3)),
       Assn.free cur (rem * decB + finB + r)]⟩ : SInv))
    (fun st => st.2.1 - st.1) from (0, G.n, hp + 3, 0, 0, 0)
    with ⟨lo, hi, cur, mid0, yes0, resVal⟩
  · -- Loop body (`lo + 1 < hi`)
    wr_set rem := rocBinSteps (hi - lo)
    have hrem_pos : 1 ≤ rem := by
      dsimp only [rem, rocBinSteps]
      have hnot : ¬ (hi - lo ≤ 1) := by wr_omega
      simp only [hnot, ↓reduceIte]; wr_omega
    sep_step -- mid := lo + (hi - lo) / 2
    have hmid_lo : lo < mid := by wr_omega
    have hmid_hi : mid < hi := by wr_omega
    have hmid_le : mid ≤ G.n := by wr_omega
    have hrem_mul : rem * decB = decB + (rem - 1) * decB := by
      have h1 : rem = (rem - 1) + 1 := by wr_omega
      conv_lhs => rw [h1, Nat.add_mul, Nat.one_mul, Nat.add_comm]
    have hfree_step : Assn.free cur (rem * decB + finB + r) =
        Assn.free cur (rocDecideBud T_p h G.size + ((rem - 1) * decB + finB + r)) := by
      rw [← hdecB_eq]; congr 1; wr_omega
    sep_apply hfree_step
    sep_step from ⟨G, mid, h, g, hp + 2, resVal, cur, (rem - 1) * decB + finB + r⟩
      with hcur_le hcur_ub hyes_01 hyes_iff -- cur := decideP(...)
    rw [← hdecB_eq] at hcur_ub
    sep_step -- yes := mem[hp + 2]
    have hblk_join : Assn.block (hp + 3) (cur - (hp + 3)) * Assn.block cur (cur_1 - cur) =
        Assn.block (hp + 3) (cur_1 - (hp + 3)) := by
      have h := (Assn.block_add (hp + 3) (cur - (hp + 3)) (cur_1 - cur)).symm
      rw [show hp + 3 + (cur - (hp + 3)) = cur by wr_omega,
        show cur - (hp + 3) + (cur_1 - cur) = cur_1 - (hp + 3) by wr_omega] at h
      exact h
    sep_apply hblk_join
    sep_step -- if yes == 1
    · -- `yes = 1`: set `hi := mid`
      have hKh_mid : (completeGraph h).HasMinor (inducedSubgraph G (Finset.range mid)) :=
        hyes_iff.mp hcond_1
      have hsteps_le : rocBinSteps (mid - lo) + 1 ≤ rem :=
        rocBinSteps_step (by wr_omega) (by wr_omega)
      have hfree_shrink : Assn.free cur_1 ((rem - 1) * decB + finB + r) =
          Assn.free cur_1 (rocBinSteps (mid - lo) * decB + finB + r) *
          Assn.free (cur_1 + (rocBinSteps (mid - lo) * decB + finB + r))
            (((rem - 1) - rocBinSteps (mid - lo)) * decB) := by
        have hsub_mul : (rem - 1) * decB =
            rocBinSteps (mid - lo) * decB + ((rem - 1) - rocBinSteps (mid - lo)) * decB := by
          rw [← Nat.add_mul, Nat.add_sub_cancel' (by wr_omega)]
        rw [show (rem - 1) * decB + finB + r =
            (rocBinSteps (mid - lo) * decB + finB + r) +
              (((rem - 1) - rocBinSteps (mid - lo)) * decB) by wr_omega,
          Assn.free_add']
      sep_apply hfree_shrink
      sep_step -- hi := mid
      · have hmul_le : (rocBinSteps (mid - lo) + 1) * (decB + 50) ≤ rem * (decB + 50) :=
          Nat.mul_le_mul_right (decB + 50) hsteps_le
        have hmul_z : ((rocBinSteps (mid - lo) : ℤ) + 1) * ((decB : ℤ) + 50) ≤
            (rem : ℤ) * ((decB : ℤ) + 50) := by exact_mod_cast hmul_le
        rw [← hdecB_eq]; wr_linarith only [hmul_z]
      · have hmul_le : rocBinSteps (mid - lo) * decB + decB ≤ rem * decB := by
          have h1 : (rocBinSteps (mid - lo) + 1) * decB ≤ rem * decB :=
            Nat.mul_le_mul_right decB hsteps_le
          have h2 : (rocBinSteps (mid - lo) + 1) * decB =
              rocBinSteps (mid - lo) * decB + decB := by
            rw [Nat.add_mul, Nat.one_mul]
          wr_omega
        wr_omega
    · -- `yes = 0`: set `lo := mid`
      have hnoKh_mid : ¬ (completeGraph h).HasMinor (inducedSubgraph G (Finset.range mid)) := by
        intro hm; exact hcond_1 (hyes_iff.mpr hm)
      have hsteps_le : rocBinSteps (hi - mid) + 1 ≤ rem :=
        rocBinSteps_step (by wr_omega) (by wr_omega)
      have hfree_shrink : Assn.free cur_1 ((rem - 1) * decB + finB + r) =
          Assn.free cur_1 (rocBinSteps (hi - mid) * decB + finB + r) *
          Assn.free (cur_1 + (rocBinSteps (hi - mid) * decB + finB + r))
            (((rem - 1) - rocBinSteps (hi - mid)) * decB) := by
        have hsub_mul : (rem - 1) * decB =
            rocBinSteps (hi - mid) * decB + ((rem - 1) - rocBinSteps (hi - mid)) * decB := by
          rw [← Nat.add_mul, Nat.add_sub_cancel' (by wr_omega)]
        rw [show (rem - 1) * decB + finB + r =
            (rocBinSteps (hi - mid) * decB + finB + r) +
              (((rem - 1) - rocBinSteps (hi - mid)) * decB) by wr_omega,
          Assn.free_add']
      sep_apply hfree_shrink
      sep_step -- lo := mid
      · have hmul_le : (rocBinSteps (hi - mid) + 1) * (decB + 50) ≤ rem * (decB + 50) :=
          Nat.mul_le_mul_right (decB + 50) hsteps_le
        have hmul_z : ((rocBinSteps (hi - mid) : ℤ) + 1) * ((decB : ℤ) + 50) ≤
            (rem : ℤ) * ((decB : ℤ) + 50) := by exact_mod_cast hmul_le
        rw [← hdecB_eq]; wr_linarith only [hmul_z]
      · have hmul_le : rocBinSteps (hi - mid) * decB + decB ≤ rem * decB := by
          have h1 : (rocBinSteps (hi - mid) + 1) * decB ≤ rem * decB :=
            Nat.mul_le_mul_right decB hsteps_le
          have h2 : (rocBinSteps (hi - mid) + 1) * decB =
              rocBinSteps (hi - mid) * decB + decB := by
            rw [Nat.add_mul, Nat.one_mul]
          wr_omega
        wr_omega
  · -- Post-while (`lo + 1 = hi`): `hi` is minimal positive prefix, so `G_{hi}` excludes `K_{h+1}`!
    have hhi_eq : hi = lo + 1 := by wr_omega
    have hrem0 : rocBinSteps (hi - lo) = 0 := by simp [rocBinSteps, hhi_eq]
    have hleast : ∀ k' < hi, ¬ (completeGraph h).HasMinor (inducedSubgraph G (Finset.range k')) := by
      intro k' hk' hm
      exact hinv_4 (inducedSubgraph_range_hasMinor_mono hG (by wr_omega) (by wr_omega) hm)
    have hnoKh1 : ¬ (completeGraph (h + 1)).HasMinor (inducedSubgraph G (Finset.range hi)) :=
      first_clique_prefix_excludes_succ hG hinv_1 hinv_5 hleast
    have hfree_fin : Assn.free cur (0 + finB + r) =
        Assn.free cur (rocFinalBud T_p h G.size + r) := by
      rw [← hfinB_eq, Nat.zero_add]
    rw [hrem0, Nat.zero_mul] at *
    sep_apply hfree_fin
    sep_step from ⟨G, hi, h, g, hp, cur, r⟩
      with hout_lo hout_hi hend_le hM_ok -- endCur := finalP(...)
    rw [← hfinB_eq] at hend_le
    have hblk_all : (hp + 2 ↦ resVal) * Assn.block (hp + 3) (cur - (hp + 3)) *
        Assn.block cur (outPtr - cur) ≤ Assn.block (hp + 2) (outPtr - (hp + 2)) := by
      have hb1 : Assn.block (hp + 2) 1 * Assn.block (hp + 3) (cur - (hp + 3)) =
          Assn.block (hp + 2) (cur - (hp + 2)) := by
        have h := (Assn.block_add (hp + 2) 1 (cur - (hp + 3))).symm
        rw [show hp + 2 + 1 = hp + 3 by wr_omega,
          show 1 + (cur - (hp + 3)) = cur - (hp + 2) by wr_omega] at h
        exact h
      have hb2 : Assn.block (hp + 2) (cur - (hp + 2)) * Assn.block cur (outPtr - cur) =
          Assn.block (hp + 2) (outPtr - (hp + 2)) := by
        have h := (Assn.block_add (hp + 2) (cur - (hp + 2)) (outPtr - cur)).symm
        rw [show hp + 2 + (cur - (hp + 2)) = cur by wr_omega,
          show cur - (hp + 2) + (outPtr - cur) = outPtr - (hp + 2) by wr_omega] at h
        exact h
      calc _ ≤ Assn.block (hp + 2) 1 * Assn.block (hp + 3) (cur - (hp + 3)) *
            Assn.block cur (outPtr - cur) := by gcongr; exact ptsto_le_block _ _
        _ = Assn.block (hp + 2) (outPtr - (hp + 2)) := by rw [hb1, hb2]
    sep_apply hblk_all
    sep_step -- return endCur
  · -- Loop entry heap entailment
    have hsteps0 : rocBinSteps (G.n - 0) ≤ maxSteps := by
      simp only [Nat.sub_zero, hmax_eq]
      have h1 := rocBinSteps_le_log G.n
      have h2 : Nat.log 2 (G.n + 2) ≤ Nat.log 2 (G.size + 2) :=
        Nat.log_mono_right (by unfold Graph.size; wr_omega)
      wr_omega
    have hmul_c : rocBinSteps (G.n - 0) * (decB + 50) ≤ maxSteps * (decB + 60) := by
      calc rocBinSteps (G.n - 0) * (decB + 50) ≤ maxSteps * (decB + 50) :=
            Nat.mul_le_mul_right _ hsteps0
        _ ≤ maxSteps * (decB + 60) := Nat.mul_le_mul_left _ (by wr_omega)
    have hfree_ent : Assn.free (hp + 3) (maxSteps * decB + finB + r) =
        Assn.free (hp + 3) (rocBinSteps (G.n - 0) * decB + finB + r) *
        Assn.free (hp + 3 + (rocBinSteps (G.n - 0) * decB + finB + r))
          ((maxSteps - rocBinSteps (G.n - 0)) * decB) := by
      have hsub : maxSteps * decB =
          rocBinSteps (G.n - 0) * decB + (maxSteps - rocBinSteps (G.n - 0)) * decB := by
        rw [← Nat.add_mul, Nat.add_sub_cancel' hsteps0]
      rw [show maxSteps * decB + finB + r =
          (rocBinSteps (G.n - 0) * decB + finB + r) +
            ((maxSteps - rocBinSteps (G.n - 0)) * decB) by wr_omega,
        Assn.free_add']
    have hblk0 : Assn.block (hp + 3) (hp + 3 - (hp + 3)) = 1 := by
      rw [Nat.sub_self, Assn.block_zero]
    have hcr : (0 : ℤ) ≤
        ↑(maxSteps * (decB + 60) + finB + 120) - 12 - 1 -
          (↑(rocBinSteps (G.n - 0)) * (↑decB + 50) + ↑finB + 50) := by
      have hmul_z : (rocBinSteps (G.n - 0) : ℤ) * ((decB : ℤ) + 50) ≤
          (maxSteps : ℤ) * ((decB : ℤ) + 60) := by exact_mod_cast hmul_c
      have hcast : (↑(maxSteps * (decB + 60) + finB + 120) : ℤ) =
          (maxSteps : ℤ) * ((decB : ℤ) + 60) + (finB : ℤ) + 120 := by push_cast; ring
      wr_linarith only [hmul_z, hcast]
    have hent : ($ (↑(maxSteps * (decB + 60) + finB + 120) - 12 - 1 -
          (↑(rocBinSteps (G.n - 0)) * (↑decB + 50) + ↑finB + 50)) *
        (Assn.free (hp + 3) (maxSteps * decB + finB + r) *
          Assn.free (hp + 3 + (maxSteps * decB + finB + r)) (maxSteps * 60 + 117))) ≤
        Assn.block (hp + 3) (hp + 3 - (hp + 3)) *
          Assn.free (hp + 3) (rocBinSteps (G.n - 0) * decB + finB + r) * Assn.gc := by
      rw [hfree_ent, hblk0, one_mul]
      calc _ = Assn.free (hp + 3) (rocBinSteps (G.n - 0) * decB + finB + r) *
            ($ (↑(maxSteps * (decB + 60) + finB + 120) - 12 - 1 -
                (↑(rocBinSteps (G.n - 0)) * (↑decB + 50) + ↑finB + 50)) *
              Assn.free (hp + 3 + (rocBinSteps (G.n - 0) * decB + finB + r))
                ((maxSteps - rocBinSteps (G.n - 0)) * decB) *
              Assn.free (hp + 3 + (maxSteps * decB + finB + r)) (maxSteps * 60 + 117)) := by
            ac_rfl
        _ ≤ Assn.free (hp + 3) (rocBinSteps (G.n - 0) * decB + finB + r) * Assn.gc := by
            gcongr
            have h1 := Assn.credits_le_gc hcr
            have h2 : Assn.free (hp + 3 + (rocBinSteps (G.n - 0) * decB + finB + r))
                ((maxSteps - rocBinSteps (G.n - 0)) * decB) ≤ Assn.gc := by sep_entail
            have h3 : Assn.free (hp + 3 + (maxSteps * decB + finB + r)) (maxSteps * 60 + 117) ≤
                Assn.gc := by sep_entail
            calc _ ≤ Assn.gc * Assn.gc * Assn.gc := by gcongr
              _ = Assn.gc := by simp [Assn.gc_mul_gc]
    exact fun i => hent i
  · -- `hp + 3 + rocBinSteps (G.n - 0) * decB ≤ hp + 3 + maxSteps * decB`
    have hsteps0 : rocBinSteps (G.n - 0) ≤ maxSteps := by
      simp only [Nat.sub_zero, hmax_eq]
      have h1 := rocBinSteps_le_log G.n
      have h2 : Nat.log 2 (G.n + 2) ≤ Nat.log 2 (G.size + 2) :=
        Nat.log_mono_right (by unfold Graph.size; wr_omega)
      wr_omega
    have := Nat.mul_le_mul_right decB hsteps0
    wr_omega
  · -- `¬ (completeGraph h).HasMinor (inducedSubgraph G (Finset.range 0))`
    exact not_hasMinor_completeGraph_range_zero hh2
  · -- `(completeGraph h).HasMinor (inducedSubgraph G (Finset.range G.n))`
    rwa [inducedSubgraph_range_self hG]

/-! ## Section 5: `AlmostLinear` closure and module `rocEarlyCliqueMod` -/

theorem almostLinear_rocRecoverBud {T_p : ℕ × ℕ × ℕ → ℕ → ℕ}
    (hT : AlmostLinear T_p) :
    AlmostLinear (fun (q : ℕ × ℕ × ℕ) N => rocRecoverBud T_p q.1 N) := by
  have hcomp0 : Computable (fun q : ℕ × ℕ × ℕ => (q.1, 0, q.1)) :=
    Computable.pair Computable.fst (Computable.pair (Computable.const 0) Computable.fst)
  have hcomp1 : Computable (fun q : ℕ × ℕ × ℕ => (q.1 + 1, 0, q.1)) :=
    Computable.pair (Primrec.nat_add.to_comp.comp Computable.fst (Computable.const 1))
      (Computable.pair (Computable.const 0) Computable.fst)
  have hTp0 : AlmostLinear (fun (q : ℕ × ℕ × ℕ) N => T_p (q.1, 0, q.1) N) :=
    AlmostLinear.comp_param hcomp0 hT
  have hTp1 : AlmostLinear (fun (q : ℕ × ℕ × ℕ) N => T_p (q.1 + 1, 0, q.1) N) :=
    AlmostLinear.comp_param hcomp1 hT
  have hhh : Computable (fun q : ℕ × ℕ × ℕ => q.1 * q.1) :=
    Primrec.nat_mul.to_comp.comp Computable.fst Computable.fst
  have hdec_al : AlmostLinear (fun (q : ℕ × ℕ × ℕ) N => rocDecideBud T_p q.1 N + 60) := by
    have h1 : AlmostLinear (fun (_ : ℕ × ℕ × ℕ) N => 125 * N + 0) :=
      AlmostLinear.linear_nat 125 0
    have h2 : AlmostLinear (fun (q : ℕ × ℕ × ℕ) N => 60 * T_p (q.1, 0, q.1) N) :=
      AlmostLinear.const_mul 60 hTp0
    have h3 : AlmostLinear (fun (q : ℕ × ℕ × ℕ) (_ : ℕ) => 2 * (q.1 * q.1) + 510) :=
      AlmostLinear.of_computable_const
        (Primrec.nat_add.to_comp.comp
          (Primrec.nat_mul.to_comp.comp (Computable.const 2) hhh)
          (Computable.const 510))
    refine AlmostLinear.of_le (fun q N => ?_) (AlmostLinear.add (AlmostLinear.add h1 h2) h3)
    unfold rocDecideBud
    have : 2 * q.1 * q.1 = 2 * (q.1 * q.1) := by ring
    wr_omega
  have hfin_al : AlmostLinear (fun (q : ℕ × ℕ × ℕ) N => rocFinalBud T_p q.1 N + 120) := by
    have h1 : AlmostLinear (fun (_ : ℕ × ℕ × ℕ) N => 125 * N + 0) :=
      AlmostLinear.linear_nat 125 0
    have h2 : AlmostLinear (fun (q : ℕ × ℕ × ℕ) N => 150 * T_p (q.1 + 1, 0, q.1) N) :=
      AlmostLinear.const_mul 150 hTp1
    have h3 : AlmostLinear (fun (q : ℕ × ℕ × ℕ) (_ : ℕ) => 300 * (q.1 * q.1) + 1070) :=
      AlmostLinear.of_computable_const
        (Primrec.nat_add.to_comp.comp
          (Primrec.nat_mul.to_comp.comp (Computable.const 300) hhh)
          (Computable.const 1070))
    refine AlmostLinear.of_le (fun q N => ?_) (AlmostLinear.add (AlmostLinear.add h1 h2) h3)
    unfold rocFinalBud
    have : 300 * q.1 * q.1 = 300 * (q.1 * q.1) := by ring
    wr_omega
  have hlog : AlmostLinear (fun (q : ℕ × ℕ × ℕ) N =>
      (Nat.log 2 (N + 2) + 1) * (rocDecideBud T_p q.1 N + 60)) :=
    AlmostLinear.mul_log hdec_al
  refine AlmostLinear.of_le (fun q N => ?_) (AlmostLinear.add hlog hfin_al)
  unfold rocRecoverBud; wr_omega

/-- Deterministic Word-RAM module bundling early-clique recovery (`rocDecideKhPrefix`,
`rocRunFinalPass`, `rocRecoverFinal`, `rocRecoverEarlyClique`). -/
def rocEarlyCliqueMod (valPassName modPassName : String) : Module String :=
  ⟨[("rocDecideKhPrefix", fun idx => rocDecideKhPrefix (idx "rocBuildPrefixGraph")
      (idx valPassName) (idx "rocHasKhRow")),
    ("rocRunFinalPass", fun idx => rocRunFinalPass (idx "rocBuildPrefixGraph")
      (idx modPassName)),
    ("rocRecoverFinal", fun idx => rocRecoverFinal (idx "rocRunFinalPass")
      (idx "rocExtractKhModel")),
    ("rocRecoverEarlyClique", fun idx => rocRecoverEarlyClique (idx "rocDecideKhPrefix")
      (idx "rocRecoverFinal"))]⟩

theorem rocEarlyCliqueMod_noRand (v m : String) : (rocEarlyCliqueMod v m).NoRand := by
  unfold rocEarlyCliqueMod; wram_no_rand

end MinorDecomp
