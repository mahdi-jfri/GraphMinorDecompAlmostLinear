module

public import MinorDecomp.Society.CompactAlgoLoop
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 8.4 — Almost-linear-time word-RAM algorithm replacing components by bounded graphs

This file assembles and verifies the deterministic almost-linear-time word-RAM algorithm for
**Lemma 8.4 (Replacing components by bounded graphs)** (Section 8), assuming `LeanContract`
(`MinorDecomp/Lean/Contract.lean`) and `RootedMinorContract` (`MinorDecomp/Folio/Contract.lean`):

1. Run `lemma_8_2_a_algo` at parameter `k ≥ 4` on `(G, Ω)` to obtain a `k`-linked bag `R ⊇ Ω`
   (mark array `M` of length `G.n`) in `O_k(G.size + 1)` time.
2. Build incidence arrays of `G` (`Wram.incBuild`), extract `C_R = G[R]` (`Wram.inducedSubgraph`),
   build the inverse map `embR` (`buildEmbR`), and compute the components of `G - R` and their
   deduplicated terminal lists `N c` (`|N c| < k`) via `Wram.compOff`.
3. Bucket non-`R` vertices `V c` and non-`R`-incident edge IDs `E c` across all `c < numC` in one
   linear pass via `emitVertPairs`, `emitEdgePairs`, and `WordRAM.Std.adjBuild`.
4. Pre-allocate the output buffer `[outPtr, outPtr + 2 + 2 * cap)` with `cap = G.m + G.n * M²`
   (where `M = compactOrderBound m k`), copy `C_R.edges` into `outPtr + 2`, and run `compactLoop`
   over `c = 0, …, numC - 1`.
5. Write `J.n` and `J.m` at `outPtr, outPtr + 1` and the 2-word header `(outPtr, J.encode.length)`
   at `hp, hp + 1`, returning the final heap pointer `hpEnd ≤ hp + T k G.size`.

Total time and space of the `RootedMinor` requests sum over at most `G.n` components whose piece
sizes satisfy `∑_{c < numC} P_c.size ≤ k * G.size` (each component repeats at most `k - 1`
terminals, while private vertices and private-incident edges are pairwise disjoint), giving an
`AlmostLinear` bound `O_k((G.size + 2)^{1 + o(1)})` via `sumBudget_almostLinear`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## Runtime computation of `(compactOrderBound m k) ^ 2` -/

/-- Remaining space/time budget of calling `boundP` on `a, …, 2 * k - 1`. -/
def remBoundCost (T_m : ℕ → ℕ) (k a : ℕ) : ℕ :=
  (((List.range (2 * k)).drop a).map T_m).sum

theorem remBoundCost_zero (T_m : ℕ → ℕ) (k : ℕ) :
    remBoundCost T_m k 0 = sumBoundCost T_m k := by
  simp [remBoundCost, sumBoundCost]

theorem remBoundCost_succ (T_m : ℕ → ℕ) {k a : ℕ} (ha : a < 2 * k) :
    remBoundCost T_m k a = T_m a + remBoundCost T_m k (a + 1) := by
  unfold remBoundCost
  have hdrop : (List.range (2 * k)).drop a = a :: (List.range (2 * k)).drop (a + 1) := by
    rw [List.drop_eq_getElem_cons (by simp [ha]), List.getElem_range]
  rw [hdrop, List.map_cons, List.sum_cons]

theorem remBoundCost_end (T_m : ℕ → ℕ) (k : ℕ) :
    remBoundCost T_m k (2 * k) = 0 := by
  unfold remBoundCost; rw [List.drop_eq_nil_of_le (by simp)]; rfl

/-- Running maximum `max 3 (sup_{i < a} m i)`. -/
def boundPrefix (m : ℕ → ℕ) (a : ℕ) : ℕ :=
  max 3 ((Finset.range a).sup m)

theorem boundPrefix_succ (m : ℕ → ℕ) (a : ℕ) :
    boundPrefix m (a + 1) = max (boundPrefix m a) (m a) := by
  simp only [boundPrefix, Finset.range_add_one, Finset.sup_insert]
  wr_omega

theorem boundPrefix_full (m : ℕ → ℕ) (k : ℕ) :
    boundPrefix m (2 * k) = compactOrderBound m k := rfl

/-- Compute `(compactOrderBound m k) ^ 2` at run time by calling `RootedMinor`'s order-bound
evaluator `boundP(a, cur)` for `a = 0, …, 2 * k - 1`, storing `M ^ 2` at `mem[hp]` and returning
the new heap pointer `cur`. -/
wram_def computeOrderBoundSq (boundP : ℕ) (k, hp) {
  best := 3
  cur := hp + 1
  lim := k + k
  a := 0
  while a < lim {
    nxt := boundP(a, cur)
    ma := mem[cur]
    if best < ma {
      best := ma
    }
    cur := nxt
    a := a + 1
  }
  mem[hp] := best * best
  return cur
}

/-! ## Bucketing (`compactBucket`), Phase 2 (`compactPhase2`), and top-level (`compactMain`) -/

/-- Bucket non-`R` vertices and non-`R`-incident edge IDs across components `0, …, numC - 1`
in one linear pass using `emitVertPairs`, `emitEdgePairs`, and `adjBuild`. -/
wram_def compactBucket (vpP epP adjP : ℕ) (e, n, m, h4, numC, h5) {
  d1 := vpP(h4, n, numC, h5)
  h6 := h5 + n + n
  h7 := adjP(h5, numC + 1, n, h6)
  d2 := epP(e, m, h4, numC, h7)
  h8 := h7 + m + m
  h9 := adjP(h7, numC + 1, m, h8)
  return h9
}

/-- Space used by `compactBucket` starting at `h5`. -/
def bucketSpace (n m numC : ℕ) : ℕ :=
  (n + n) + (numC + 1 + 1 + n) + (m + m) + (numC + 1 + 1 + m)

/-- Step credit budget of `compactBucket`. -/
def bucketCost (n m numC : ℕ) : ℕ :=
  (numC + 1 + 1 + n) + (numC + 1 + 1 + m) +
  (60 * n + 20) + adjBuildCost (numC + 1) n +
  (95 * m + 15) + adjBuildCost (numC + 1) m + 80

def compactBucketSpec (w : ℕ) : Spec (Graph × List ℕ × ℕ × ℕ) where
  pre := fun (G, L, numC, h5) args => ⨆ (e : ℕ) (h4 : ℕ),
    ⌜args = [e, G.n, G.m, h4, numC, h5] ∧
      G.IsValid ∧ L.length = G.n ∧ numC ≤ G.n ∧
      h5 + bucketSpace G.n G.m numC < 2 ^ w ∧ 2 < 2 ^ w⌝ *
    Assn.list e (edgeCells G.edges) *
    Assn.list h4 L *
    Assn.free h5 (bucketSpace G.n G.m numC) *
    $ (bucketCost G.n G.m numC : ℤ)
  post := fun (G, L, numC, h5) args v => ⨆ (e : ℕ) (h4 : ℕ),
    let h6 := h5 + (G.n + G.n)
    let h7 := h6 + (numC + 1 + 1 + G.n)
    let h8 := h7 + (G.m + G.m)
    let h9 := h8 + (numC + 1 + 1 + G.m)
    ⌜args = [e, G.n, G.m, h4, numC, h5] ∧ v = h9⌝ *
    Assn.list e (edgeCells G.edges) *
    Assn.list h4 L *
    Assn.block h5 (G.n + G.n) *
    Assn.adj h6 (h6 + numC + 2) (numC + 1) (adjOf (vertPairs L G.n numC)) *
    Assn.block h7 (G.m + G.m) *
    Assn.adj h8 (h8 + numC + 2) (numC + 1) (adjOf (edgePairs G L numC))

/-- Initialize the output buffer `[stPtr + 3, hp0)` with `C_R.edges` and the 3-word state record
at `stPtr`, reading `m2 = M ^ 2` at run time and returning `hp0`. -/
wram_def compactInitOut (copyP : ℕ) (n, m, crN, crM, crE, stPtr, m2) {
  outPtr := stPtr + 3
  outE := outPtr + 2
  d2 := copyP(crE, outE, crM + crM)
  cap := m + n * m2
  hp0 := outE + cap + cap
  mem[stPtr] := crN
  mem[stPtr + 1] := crM
  mem[stPtr + 2] := hp0
  return hp0
}

def compactInitOutSpec (w M : ℕ) : Spec (Graph × Graph × ℕ) where
  pre := fun (G, C_R, stPtr) args => ⨆ (crE : ℕ),
    let cap := G.m + G.n * (M * M)
    ⌜args = [G.n, G.m, C_R.n, C_R.m, crE, stPtr, M * M] ∧
      C_R.m ≤ G.m ∧ M * M < 2 ^ w ∧ stPtr + 3 + (2 + (cap + cap)) < 2 ^ w ∧ 2 < 2 ^ w⌝ *
    Assn.list crE (edgeCells C_R.edges) *
    Assn.free stPtr 3 *
    Assn.free (stPtr + 3) (2 + (cap + cap)) *
    $ ((17 * (C_R.m + C_R.m) + 80 : ℕ) : ℤ)
  post := fun (G, C_R, stPtr) args v => ⨆ (crE : ℕ),
    let cap := G.m + G.n * (M * M)
    let outPtr := stPtr + 3
    let outE := outPtr + 2
    ⌜args = [G.n, G.m, C_R.n, C_R.m, crE, stPtr, M * M] ∧ v = outE + cap + cap⌝ *
    Assn.list crE (edgeCells C_R.edges) *
    (stPtr ↦ C_R.n) * (stPtr + 1 ↦ C_R.m) * (stPtr + 2 ↦ v) *
    (outPtr ↦ 0) * (outPtr + 1 ↦ 0) *
    Assn.list outE (Wram.padList (cap + cap) (edgeCells C_R.edges))

/-- Read final `(J.n, J.m, hpEnd)` from `stPtr`, write `J.n, J.m` at `outPtr = stPtr + 3` and the
2-word output header `(outPtr, J.encode.length)` at `hp`, and return `hpEnd`. -/
wram_def compactFinishOut (stPtr, hp) {
  outN := mem[stPtr]
  outM := mem[stPtr + 1]
  hpEnd := mem[stPtr + 2]
  mem[stPtr + 3] := outN
  mem[stPtr + 4] := outM
  mem[hp] := stPtr + 3
  mem[hp + 1] := 2 + outM + outM
  return hpEnd
}

/-- Phase 2 of Lemma 8.4 (Steps 6–12): invoke `compactBucket`, `compactInitOut`, `compactLoop`,
and `compactFinishOut`, returning `hpEnd`. -/
wram_def compactPhase2 (bucketP initOutP loopP finishOutP : ℕ)
    (e, n, m, crN, crM, crE, embR, h4, noff, nlist, numC, hp, h5, m2) {
  h9 := bucketP(e, n, m, h4, numC, h5)
  h6 := h5 + n + n
  h8 := h6 + numC + 2 + n + m + m
  stPtr := h9 + n
  hp0 := initOutP(n, m, crN, crM, crE, stPtr, m2)
  d3 := loopP(e, noff, nlist, h6, h6 + numC + 2, h8, h8 + numC + 2, h9, embR, stPtr + 5, stPtr, numC)
  hpEnd := finishOutP(stPtr, hp)
  return hpEnd
}

/-- Phase 1 of Lemma 8.4 (Steps 2–5): build incidence arrays, extract `C_R = G[R]`, build `embR`,
and compute the components of `G - R` (`compOff`), returning `numC`. -/
wram_def compactPhase1 (incP indP embP compOffP : ℕ) (g, n, m, mPtr, h1) {
  h2 := incP(g, h1)
  h3 := indP(g, mPtr, h2)
  crN := mem[h2]
  ov := h2 + 2 + m + m
  d1 := embP(ov, crN, h3)
  h4 := h3 + n
  numC := compOffP(h1, h1 + n + 1, n, mPtr, h4)
  return numC
}

/-- Space used by `compactPhase1` starting at `h1`. -/
def phase1Space (n m : ℕ) : ℕ :=
  (n + 1 + (m + m) + (m + m)) + (1 + 1 + (m + m) + n + m + n) + n +
    (n + (n + 1) + (m + m) + n + n + 1)

/-- Step credit budget of `compactPhase1`. -/
def phase1Cost (n m crN : ℕ) : ℕ :=
  (n + 1 + (m + m) + (m + m)) + (1 + 1 + (m + m) + n + m + n) +
    (n + (n + 1) + (m + m) + n + n + 1) +
    Wram.incBuildCost n m + Wram.inducedSubgraphCost n m + (40 * crN + 20) +
    Wram.compOffCost n m + 80

def compactPhase1Spec (w : ℕ) : Spec (Graph × List ℕ × ℕ) where
  pre := fun (G, M_1, h1) args => ⨆ (g : ℕ) (mPtr : ℕ),
    let C_R := Wram.inducedGraph G M_1
    ⌜args = [g, G.n, G.m, mPtr, h1] ∧
      G.IsValid ∧ M_1.length = G.n ∧
      g + G.encode.length < 2 ^ w ∧
      h1 + phase1Space G.n G.m < 2 ^ w ∧ 2 < 2 ^ w⌝ *
    Assn.list g G.encode *
    Assn.list mPtr M_1 *
    Assn.free h1 (phase1Space G.n G.m) *
    $ (phase1Cost G.n G.m C_R.n : ℤ)
  post := fun (G, M_1, h1) args v => ⨆ (g : ℕ) (mPtr : ℕ) (L : List ℕ) (N : ℕ → List ℕ),
    let C_R := Wram.inducedGraph G M_1
    let embRList := embRListStep (Wram.inducedOrigV G M_1) G.n C_R.n
    let u_inc := G.n + 1 + (G.m + G.m) + (G.m + G.m)
    let u_ind := 1 + 1 + (G.m + G.m) + G.n + G.m + G.n
    let h2 := h1 + u_inc
    let h3 := h2 + u_ind
    let h4 := h3 + G.n
    ⌜args = [g, G.n, G.m, mPtr, h1] ∧
      Wram.IsCompOff G (Wram.markSet M_1) v L N ∧
      start N v ≤ G.m + G.m⌝ *
    Assn.list g G.encode *
    Assn.list mPtr M_1 *
    Assn.block h1 u_inc *
    (h2 ↦ C_R.n) * (h2 + 1 ↦ C_R.m) * Assn.list (h2 + 2) (edgeCells C_R.edges) *
    Assn.block (h2 + 2 + (C_R.m + C_R.m)) (u_ind - (2 + (C_R.m + C_R.m))) *
    Assn.list h3 embRList *
    Assn.list h4 L *
    Assn.adj (h4 + G.n) (h4 + G.n + G.n + 1) v N *
    Assn.block (h4 + G.n + (v + 1)) (G.n - v) *
    Assn.block (h4 + G.n + G.n + 1 + start N v) (G.m + G.m - start N v) *
    Assn.block (h4 + G.n + G.n + 1 + (G.m + G.m)) (G.n + G.n + 1)

/-- Run Phases 1 and 2 on `(G, M_1)` from `h1`, returning `hpEnd`. -/
wram_def compactRunPhases (phase1P phase2P : ℕ) (g, n, m, mPtr, hp, h1, m2) {
  numC := phase1P(g, n, m, mPtr, h1)
  h2 := h1 + n + 1 + m + m + m + m
  h3 := h2 + 2 + m + m + n + m + n
  h4 := h3 + n
  h5 := h4 + n + (n + 1) + (m + m) + n + n + 1
  crN := mem[h2]
  crM := mem[h2 + 1]
  hpEnd := phase2P(g + 2, n, m, crN, crM, h2 + 2, h3, h4, h4 + n, h4 + n + n + 1, numC, hp, h5, m2)
  return hpEnd
}

/-- Top-level word-RAM procedure for **Lemma 8.4 (Replacing components by bounded graphs)**, reading
`k ≥ 4` at run time and computing `M ^ 2` via `boundSqP`. -/
wram_def compactMain (lbP boundSqP runPhasesP : ℕ) (k, g, om, omLen, hp) {
  n := mem[g]
  m := mem[g + 1]
  h0 := boundSqP(k, hp + 2)
  m2 := mem[hp + 2]
  h1 := lbP(k, g, om, omLen, h0)
  mPtr := mem[h0]
  hpEnd := runPhasesP(g, n, m, mPtr, hp, h1, m2)
  return hpEnd
}

private lemma free_split4 (a n1 n2 n3 n4 : ℕ) :
    Assn.free a (n1 + n2 + n3 + n4) =
      Assn.free a n1 * Assn.free (a + n1) n2 * Assn.free (a + n1 + n2) n3 *
        Assn.free (a + n1 + n2 + n3) n4 := by
  have h1 : n1 + n2 + n3 + n4 = n1 + (n2 + (n3 + n4)) := by wr_omega
  rw [h1, free_split, free_split, free_split]
  simp only [mul_assoc, Nat.add_assoc]

theorem compactBucket_meets {w : ℕ} {p : Program} {f vpP epP adjP : ℕ}
    (hp_proc : p.procs[f]? = some (compactBucket vpP epP adjP))
    (hvp : Meets w p vpP ((emitVertPairsSpec w).withCost fun x _ => 60 * x.1.length + 20))
    (hep : Meets w p epP ((emitEdgePairsSpec w).withCost fun x _ => 95 * x.1.m + 15))
    (hadj : Meets w p adjP ((adjBuildSpec w).withCost fun x _ => adjBuildCost x.1 x.2.1.length)) :
    Meets w p f (compactBucketSpec w) := by
  sep_enter ⟨G, L, numC, h5⟩ with hG hL_len hnumC_le hh5Fit hw2
  let u_vp := G.n + G.n
  let u_av := (numC + 1) + 1 + G.n
  let u_ep := G.m + G.m
  let u_ae := (numC + 1) + 1 + G.m
  have hsp : bucketSpace G.n G.m numC = u_vp + u_av + u_ep + u_ae := rfl
  sep_apply (congrArg (Assn.free h5) hsp)
  sep_apply free_split4 h5 u_vp u_av u_ep u_ae
  sep_apply (show Assn.free h5 u_vp = Assn.list h5 (List.replicate (L.length + L.length) 0) by
    rw [hL_len]; rfl)
  sep_step from (L, numC) -- vpCount := vpP(...)
  have hvp_len : (vertPairs L G.n numC).length = G.n := by simp [vertPairs]
  have hvp_keys : ∀ x ∈ vertPairs L G.n numC, x.1 < numC + 1 := fun x hx => by
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hx; dsimp only; split_ifs <;> wr_omega
  sep_step -- h6 := h5 + n + n
  have hh6_eq : h6 = h5 + u_vp := by simp only [u_vp]; wr_omega
  sep_apply (congrArg (fun a => Assn.free a u_av) hh6_eq.symm)
  apply SE.pull_free_to_tank (a := h6) (n := u_av)
  sep_apply (show Assn.tank h6 u_av = Assn.tank h6 ((numC + 1) + 1 + (vertPairs L G.n numC).length + 0) by
    congr 1; simp only [u_av, hvp_len]; wr_omega)
  sep_step from (numC + 1, vertPairs L G.n numC, 0) -- h7 := adjP(...)
  have hh7_eq : h7 = h5 + u_vp + u_av := by simp only [u_av]; wr_omega
  sep_apply (show Assn.free (h5 + u_vp + u_av) u_ep = Assn.list h7 (List.replicate (G.m + G.m) 0) by
    rw [← hh7_eq]; rfl)
  sep_step from (G, L, numC) -- epCount := epP(...)
  have hep_len : (edgePairs G L numC).length = G.m := by simp [edgePairs]
  have hep_keys : ∀ x ∈ edgePairs G L numC, x.1 < numC + 1 := fun x hx => by
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx; dsimp only [edgeOwner]; split_ifs <;> wr_omega
  sep_step -- h8 := h7 + m + m
  have hh8_eq : h8 = h5 + u_vp + u_av + u_ep := by simp only [u_ep]; wr_omega
  sep_apply (congrArg (fun a => Assn.free a u_ae) hh8_eq.symm)
  apply SE.pull_free_to_tank (a := h8) (n := u_ae)
  sep_apply (show Assn.tank h8 u_ae = Assn.tank h8 ((numC + 1) + 1 + (edgePairs G L numC).length + 0) by
    congr 1; simp only [u_ae, hep_len]; wr_omega)
  sep_step from (numC + 1, edgePairs G L numC, 0) -- h9 := adjP(...)
  sep_apply (Assn.list_le_block (a := h5) (l := edgeCells (vertPairs L G.n numC)) (n := G.n + G.n)
    (by rw [length_edgeCells, hvp_len]))
  sep_apply (Assn.list_le_block (a := h7) (l := edgeCells (edgePairs G L numC)) (n := G.m + G.m)
    (by rw [length_edgeCells, hep_len]))
  sep_apply (congrArg (fun a => Assn.adj a (a + numC + 2) (numC + 1) (adjOf (vertPairs L G.n numC))) hh6_eq)
  sep_apply (congrArg (fun a => Assn.block a (G.m + G.m)) hh7_eq)
  sep_apply (congrArg (fun a => Assn.adj a (a + numC + 2) (numC + 1) (adjOf (edgePairs G L numC))) hh8_eq)
  have hcr : (numC + 1 + 1 + G.n) + (numC + 1 + 1 + G.m) +
      (60 * L.length + 20) + adjBuildCost (numC + 1) (vertPairs L G.n numC).length +
      (95 * G.m + 15) + adjBuildCost (numC + 1) (edgePairs G L numC).length + 70 ≤
      bucketCost G.n G.m numC := by
    rw [hL_len, hvp_len, hep_len]; unfold bucketCost; wr_omega
  sep_step -- return h9
  all_goals rw [hL_len]

theorem compactInitOut_meets {w M : ℕ} {p : Program} {f copyP : ℕ}
    (hp_proc : p.procs[f]? = some (compactInitOut copyP))
    (hcopy : Meets w p copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10)) :
    Meets w p f (compactInitOutSpec w M) := by
  sep_enter ⟨G, C_R, stPtr⟩ with hCR_m_le hM2_lt hstFit hw2
  let cap := G.m + G.n * (M * M)
  have hlen_ec : (edgeCells C_R.edges).length = C_R.m + C_R.m := length_edgeCells C_R.edges
  sep_step -- outPtr := stPtr + 3
  wr_set outPtr := stPtr + 3
  sep_step -- outE := outPtr + 2
  wr_set outE := outPtr + 2
  have hcm : C_R.m + C_R.m ≤ cap + cap := by
    have : C_R.m ≤ cap := le_trans hCR_m_le (Nat.le_add_right G.m _)
    wr_omega
  sep_apply (show Assn.free (stPtr + 3) (2 + (cap + cap)) =
      (outPtr ↦ 0) * (outPtr + 1 ↦ 0) *
      Assn.list outE (List.replicate (C_R.m + C_R.m) 0) *
      Assn.list (outE + (C_R.m + C_R.m)) (List.replicate ((cap + cap) - (C_R.m + C_R.m)) 0) by
    have huo : 2 + (cap + cap) = 2 + ((C_R.m + C_R.m) + ((cap + cap) - (C_R.m + C_R.m))) := by
      rw [Nat.add_sub_of_le hcm]
    rw [huo, free_split, free_split]
    have h2 : Assn.free outPtr 2 = (outPtr ↦ 0) * (outPtr + 1 ↦ 0) := by
      simp [Assn.free, List.replicate_succ]
    rw [h2]; simp only [Assn.free, outPtr, outE]; ac_rfl)
  sep_step from (edgeCells C_R.edges, List.replicate (C_R.m + C_R.m) 0) -- d2 := copyP(...)
  sep_apply (show Assn.list outE (edgeCells C_R.edges) *
      Assn.list (outE + (C_R.m + C_R.m)) (List.replicate ((cap + cap) - (C_R.m + C_R.m)) 0) =
      Assn.list outE (Wram.padList (cap + cap) (edgeCells C_R.edges)) by
    unfold Wram.padList; rw [Assn.list_append, hlen_ec])
  sep_step -- cap := m + n * m2
  subst hcap_1
  sep_step -- hp0 := outE + cap + cap
  sep_apply (show Assn.free stPtr 3 = (stPtr ↦ 0) * (stPtr + 1 ↦ 0) * (stPtr + 2 ↦ 0) by
    simp [Assn.free, List.replicate_succ]; ac_rfl)
  sep_step -- mem[stPtr] := crN
  sep_step -- mem[stPtr + 1] := crM
  sep_step -- mem[stPtr + 2] := hp0
  sep_step -- return hp0

private lemma subGraph_tail_le_block {h2 : ℕ} {G C_R : Graph} {origV origE : List ℕ}
    (hCR_m : C_R.m ≤ G.m) (hov : origV.length ≤ G.n) (hoe : origE.length ≤ G.m) :
    Assn.block (h2 + 1 + 1 + (C_R.m + C_R.m)) (G.m + G.m - (C_R.m + C_R.m)) *
      Assn.list (h2 + 1 + 1 + (G.m + G.m)) origV *
      Assn.block (h2 + 1 + 1 + (G.m + G.m) + origV.length) (G.n - origV.length) *
      Assn.list (h2 + 1 + 1 + (G.m + G.m) + G.n) origE *
      Assn.block (h2 + 1 + 1 + (G.m + G.m) + G.n + origE.length) (G.m - origE.length) *
      Assn.block (h2 + 1 + 1 + (G.m + G.m) + G.n + G.m) G.n ≤
      Assn.block (h2 + 2 + (C_R.m + C_R.m))
        ((1 + 1 + (G.m + G.m) + G.n + G.m + G.n) - (2 + (C_R.m + C_R.m))) := by
  calc
    _ ≤ Assn.block (h2 + 1 + 1 + (C_R.m + C_R.m)) (G.m + G.m - (C_R.m + C_R.m)) *
          Assn.block (h2 + 1 + 1 + (G.m + G.m)) origV.length *
          Assn.block (h2 + 1 + 1 + (G.m + G.m) + origV.length) (G.n - origV.length) *
          Assn.block (h2 + 1 + 1 + (G.m + G.m) + G.n) origE.length *
          Assn.block (h2 + 1 + 1 + (G.m + G.m) + G.n + origE.length) (G.m - origE.length) *
          Assn.block (h2 + 1 + 1 + (G.m + G.m) + G.n + G.m) G.n := by
      gcongr
      · exact Assn.list_le_block rfl
      · exact Assn.list_le_block rfl
    _ = Assn.block (h2 + 2 + (C_R.m + C_R.m))
          ((1 + 1 + (G.m + G.m) + G.n + G.m + G.n) - (2 + (C_R.m + C_R.m))) := by
      rw [block_merge_eq (by wr_omega), block_merge_eq (by wr_omega), block_merge_eq (by wr_omega),
          block_merge_eq (by wr_omega), block_merge_eq (by wr_omega)]
      exact congrArg (Assn.block _) (by wr_omega)

theorem compactPhase1_meets {w : ℕ} {p : Program} {f incP indP embP compOffP : ℕ}
    (hp_proc : p.procs[f]? = some (compactPhase1 incP indP embP compOffP))
    (hinc : Meets w p incP ((Wram.incBuildSpec w).withCost fun x _ => Wram.incBuildCost x.1.n x.1.m))
    (hind : Meets w p indP ((Wram.inducedSubgraphSpec w).withCost fun x _ => Wram.inducedSubgraphCost x.1.n x.1.m))
    (hemb : Meets w p embP ((buildEmbRSpec w).withCost fun x _ => 40 * x.1.length + 20))
    (hcompOff : Meets w p compOffP ((Wram.compOffSpec w).withCost fun x _ => Wram.compOffCost x.1.n x.1.m)) :
    Meets w p f (compactPhase1Spec w) := by
  sep_enter ⟨G, M_1, h1⟩ with hG hM_len hgFit hh1Fit hw2
  have hg2 : g + 1 + 1 < 2 ^ w := by
    have := graph_encode_length G; wr_linarith only [this, hgFit]
  let u_inc := G.n + 1 + (G.m + G.m) + (G.m + G.m)
  let u_ind := 1 + 1 + (G.m + G.m) + G.n + G.m + G.n
  let u_emb := G.n
  let u_off := G.n + (G.n + 1) + (G.m + G.m) + G.n + G.n + 1
  have hsp : phase1Space G.n G.m = u_inc + u_ind + u_emb + u_off := rfl
  sep_apply (congrArg (Assn.free h1) hsp)
  sep_apply free_split4 h1 u_inc u_ind u_emb u_off
  -- Step 2: `h2 := incP(g, h1)`
  apply SE.pull_free_to_tank (a := h1) (n := u_inc)
  sep_apply (show Assn.tank h1 u_inc = Assn.tank h1 (u_inc + 0) by simp)
  sep_step from (G, 0) -- h2 := incP(g, h1)
  have hh2_eq : h2 = h1 + u_inc := by simp only [u_inc]; wr_linarith only [hh2]
  -- Step 3: `h3 := indP(g, mPtr, h2)`
  sep_apply (congrArg (fun a => Assn.free a u_ind) hh2_eq.symm)
  apply SE.pull_free_to_tank (a := h2) (n := u_ind)
  sep_apply (show Assn.tank h2 u_ind = Assn.tank h2 (u_ind + 0) by simp)
  sep_step from (G, M_1, 0) -- h3 := indP(g, mPtr, h2)
  have hh3_eq : h3 = h2 + u_ind := by simp only [u_ind]; wr_linarith only [hh3]
  generalize hCR_def : Wram.inducedGraph G M_1 = C_R
  generalize hov_def : Wram.inducedOrigV G M_1 = origV
  generalize hoe_def : Wram.inducedOrigE G M_1 = origE
  have hCR_n_le : C_R.n ≤ G.n := hCR_def ▸ Wram.subOrigV_length_le G.n _
  have hCR_m_le : C_R.m ≤ G.m := by
    rw [← hCR_def, Wram.inducedGraph, Wram.subGraph_m]; exact Wram.subOrigE_length_le G _
  have hov_len : origV.length = C_R.n := by rw [← hov_def, ← hCR_def]; rfl
  have hoe_len_le : origE.length ≤ G.m := hoe_def ▸ Wram.subOrigE_length_le G _
  have hov_lt : ∀ v ∈ origV, v < G.n := fun v hv =>
    (Wram.mem_subOrigV_iff.mp (hov_def ▸ hv)).1
  have hov_lt_idx : ∀ i < origV.length, origV.getD i 0 < G.n := fun i hi => by
    rw [List.getD_eq_getElem _ _ hi]; exact hov_lt _ (List.getElem_mem hi)
  unfold Wram.subGraphAssn
  sep_apply Wram.list_encode_eq h2 C_R
  sep_step -- crN := mem[h2]
  sep_step -- ov := h2 + 2 + m + m
  have hov_addr : ov = h2 + 1 + 1 + (G.m + G.m) := by wr_linarith only [hov]
  -- Step 4: `d1 := embP(ov, crN, h3)`
  sep_apply (show Assn.free (h1 + u_inc + u_ind) u_emb = Assn.list h3 (List.replicate G.n 0) by
    rw [show h1 + u_inc + u_ind = h3 by wr_linarith only [hh2_eq, hh3_eq]]; rfl)
  sep_apply (congrArg (fun a => Assn.list a origV) hov_addr.symm)
  sep_step from (origV, G.n) -- d1 := embP(ov, crN, h3)
  sep_step -- h4 := h3 + n
  have hh4_eq : h4 = h1 + u_inc + u_ind + u_emb := by
    simp only [u_emb]; wr_linarith only [hh4, hh2_eq, hh3_eq]
  -- Step 5: `numC := compOffP(...)`
  sep_apply Wram.incAssn_eq h1 (h1 + G.n + 1) (h1 + G.n + 1 + (G.m + G.m)) G
  sep_apply (congrArg (fun a => Assn.free a u_off) hh4_eq.symm)
  apply SE.pull_free_to_tank (a := h4) (n := u_off)
  unfold Wram.compOffSpec Wram.compOffAssn at hcompOff
  sep_step from (G, M_1, 0) with hComp hstartN -- numC := compOffP(...)
  -- Collapse `incAssn` and `subGraph` tail into `Assn.block`s.
  sep_apply (Wram.incAssn_eq h1 (h1 + G.n + 1) (h1 + G.n + 1 + (G.m + G.m)) G).symm
  sep_apply incAssn_le_block hG
  sep_apply (congrArg (fun a => Assn.list a origV) hov_addr)
  sep_apply subGraph_tail_le_block hCR_m_le (by wr_linarith only [hov_len, hCR_n_le]) hoe_len_le
  sep_apply (congrArg (fun a => (a ↦ C_R.n)) hh2_eq)
  sep_apply (congrArg (fun a => (a + 1 ↦ C_R.m)) hh2_eq)
  sep_apply (congrArg (fun a => Assn.list (a + 2) (edgeCells C_R.edges)) hh2_eq)
  sep_apply (congrArg (fun a => Assn.block (a + 2 + (C_R.m + C_R.m))
    (u_ind - (2 + (C_R.m + C_R.m)))) hh2_eq)
  have hh3_full : h3 = h1 + u_inc + u_ind := by wr_linarith only [hh2_eq, hh3_eq]
  sep_apply (congrArg (fun a => Assn.list a (embRListStep origV G.n origV.length)) hh3_full)
  sep_apply (congrArg (fun a => Assn.list a L) hh4_eq)
  sep_apply (congrArg (fun a => Assn.adj (a + G.n) (a + G.n + G.n + 1) numC N) hh4_eq)
  sep_apply (congrArg (fun a => Assn.block (a + G.n + (numC + 1)) (G.n - numC)) hh4_eq)
  sep_apply (congrArg (fun a => Assn.block (a + G.n + G.n + 1 + start N numC) (G.m + G.m - start N numC)) hh4_eq)
  sep_apply (congrArg (fun a => Assn.block (a + G.n + G.n + 1 + (G.m + G.m)) (G.n + G.n + 1)) hh4_eq)
  have hcr : u_inc + u_ind + u_off + Wram.incBuildCost G.n G.m + Wram.inducedSubgraphCost G.n G.m +
      (40 * origV.length + 20) + Wram.compOffCost G.n G.m + 75 ≤ phase1Cost G.n G.m C_R.n := by
    rw [hov_len]; unfold phase1Cost; dsimp only [u_inc, u_ind, u_off]; wr_linarith
  sep_step -- return numC
  all_goals (try rw [hCR_def]; try rw [hov_def]; try rw [hov_len])
  dsimp only [u_inc, u_ind] at hcr ⊢
  simp only [Assn.tank, Assn.free, List.replicate_zero, Assn.list_nil, Nat.cast_zero,
    Assn.credits_zero, one_mul, mul_one]
  sep_entail

/-! ## Packaging Lemma 8.4 as a deterministic linkable module -/

theorem adjMod_noRand : adjMod.NoRand := by
  unfold adjMod; wram_no_rand

/-- All Lemma 8.4 procedures (`cmp_*` prefix), linking `lbName` (`lemma_8_2_a_algo`),
`rmName` (`RootedMinor` request (iii)), `boundName` (`RootedMinor` order-bound evaluator),
`wramGraphMod` and `adjMod`, independent of `k` and `M2`. -/
def compactHelperMod (lbName rmName boundName : String) : Module String := ⟨[
  ("cmp_buildEmbR", fun _ => buildEmbR),
  ("cmp_emitVertPairs", fun _ => emitVertPairs),
  ("cmp_emitEdgePairs", fun _ => emitEdgePairs),
  ("cmp_writeLocalIds", fun _ => writeLocalIds),
  ("cmp_emitPieceGraph", fun _ => emitPieceGraph),
  ("cmp_isDupProt", fun _ => isDupProt),
  ("cmp_buildProtectedX", fun idx => buildProtectedX (idx "cmp_isDupProt")),
  ("cmp_markPortReach", fun _ => markPortReach),
  ("cmp_emitSmallCliqueRow", fun _ => emitSmallCliqueRow),
  ("cmp_emitSmallClique", fun idx => emitSmallClique (idx "cmp_emitSmallCliqueRow")),
  ("cmp_emitReplacement", fun _ => emitReplacement),
  ("cmp_trimAndEmit", fun idx =>
    trimAndEmit (idx "incBuild") (idx "components") (idx "cmp_markPortReach")
      (idx "inducedSubgraph") (idx "cmp_emitReplacement")),
  ("cmp_buildPcX", fun idx =>
    buildPieceAndX (idx "cmp_writeLocalIds") (idx "cmp_emitPieceGraph")
      (idx "cmp_buildProtectedX")),
  ("cmp_largeComp", fun idx =>
    compactLargeComp (idx "cmp_buildPcX") (idx rmName) (idx "cmp_trimAndEmit")),
  ("cmp_oneComp", fun idx =>
    compactOneComp (idx "cmp_largeComp") (idx "cmp_emitSmallClique")),
  ("cmp_loop", fun idx => compactLoop (idx "cmp_oneComp")),
  ("cmp_bucket", fun idx =>
    compactBucket (idx "cmp_emitVertPairs") (idx "cmp_emitEdgePairs") (idx "adjBuild")),
  ("cmp_initOut", fun idx => compactInitOut (idx "copy")),
  ("cmp_finishOut", fun _ => compactFinishOut),
  ("cmp_phase1", fun idx =>
    compactPhase1 (idx "incBuild") (idx "inducedSubgraph") (idx "cmp_buildEmbR") (idx "compOff")),
  ("cmp_phase2", fun idx =>
    compactPhase2 (idx "cmp_bucket") (idx "cmp_initOut") (idx "cmp_loop") (idx "cmp_finishOut")),
  ("cmp_runPhases", fun idx =>
    compactRunPhases (idx "cmp_phase1") (idx "cmp_phase2")),
  ("cmp_boundSq", fun idx => computeOrderBoundSq (idx boundName)),
  ("cmp_main", fun idx =>
    compactMain (idx lbName) (idx "cmp_boundSq") (idx "cmp_runPhases"))
]⟩

theorem compactHelperMod_noRand (lbName rmName boundName : String) :
    (compactHelperMod lbName rmName boundName).NoRand := by
  unfold compactHelperMod; wram_no_rand

end MinorDecomp
