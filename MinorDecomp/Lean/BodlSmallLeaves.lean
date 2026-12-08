module

public import MinorDecomp.Lean.BodlLiftPrep
import MinorDecomp.Wram.FastArithHook

/-!
# The new leaves of Lemma 5.4

The decomposition of Lemma 5.4 (`smallLiftTD`) has a new leaf bag `w :: N(w)` for each `w ∈ I`,
attached to the node `T[i]` of the decomposition of `G * I` that the query gave. `smLeaves` writes
these bags as lists, reading `N(w)` from the incidence lists of `G`, and `smEdges` writes the new
tree edges `(T[i], K + i)`. Both take time linear in what they write.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## The leaf bags -/

/-- The leaf bags `u :: F u` for the vertices `u` of `Il`, written as lists. -/
def smCells (F : ℕ → List ℕ) (Il : List ℕ) : List ℕ := (Il.map fun u => u :: F u).flatMap encList

lemma smCells_take_succ (F : ℕ → List ℕ) {Il : List ℕ} {i : ℕ} (hi : i < Il.length) :
    smCells F (Il.take (i + 1)) =
      smCells F (Il.take i) ++ ((F Il[i]).length + 1) :: Il[i] :: F Il[i] := by
  unfold smCells
  rw [List.take_succ_eq_append_getElem hi, List.map_append, List.flatMap_append]
  simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    encList, List.length_cons]

lemma length_smCells_take_le (F : ℕ → List ℕ) (Il : List ℕ) (i : ℕ) :
    (smCells F (Il.take i)).length ≤ (smCells F Il).length := by
  unfold smCells
  exact (((List.take_sublist i Il).map _).flatMap _).length_le

/-- The two words before a leaf bag, and the free cells for its neighbours. -/
lemma sm_out_split (ob : ℕ) (P : List ℕ) (a b l R : ℕ) (hR : l + 2 ≤ R) :
    Assn.list ob (((P ++ List.replicate R 0).set P.length a).set (P.length + 1) b) =
      Assn.list ob (P ++ [a, b]) * Assn.list (ob + P.length + 2) (List.replicate l 0) *
        Assn.list (ob + P.length + 2 + l) (List.replicate (R - 2 - l) 0) := by
  have e1 := lf_set_append_zeros' P a R P.length rfl (by wr_omega)
  have e2 := lf_set_append_zeros' (P ++ [a]) b (R - 1) (P.length + 1) (by simp) (by wr_omega)
  have e : ((P ++ List.replicate R 0).set P.length a).set (P.length + 1) b =
      (P ++ [a, b]) ++ List.replicate l 0 ++ List.replicate (R - 2 - l) 0 := by
    rw [e1, e2, List.append_assoc (P ++ [a, b]), ← List.replicate_add,
      show l + (R - 2 - l) = R - 1 - 1 by wr_omega]
    simp
  have h1 : ob + (P ++ [a, b]).length = ob + P.length + 2 := by simp; wr_omega
  have h3 : ob + ((P ++ [a, b]) ++ List.replicate l 0).length = ob + P.length + 2 + l := by
    simp; wr_omega
  rw [e, Assn.list_append, h3, Assn.list_append, h1]

lemma sm_out_join (ob : ℕ) (P : List ℕ) (a b : ℕ) (N : List ℕ) (r : ℕ) :
    Assn.list ob (P ++ [a, b]) * Assn.list (ob + P.length + 2) N *
        Assn.list (ob + P.length + 2 + N.length) (List.replicate r 0) =
      Assn.list ob ((P ++ a :: b :: N) ++ List.replicate r 0) := by
  rw [Assn.list_append ob (P ++ a :: b :: N), show P ++ a :: b :: N = (P ++ [a, b]) ++ N by simp,
    Assn.list_append ob (P ++ [a, b])]
  simp only [List.length_append, List.length_cons, List.length_nil]
  rw [show ob + (P.length + (0 + 1 + 1)) = ob + P.length + 2 by wr_omega,
    show ob + (P.length + (0 + 1 + 1) + N.length) = ob + P.length + 2 + N.length by wr_omega]

/-- Write the leaf bags `u :: F u` for the `KI` vertices `u` at `pI`, where `F` is given by the
adjacency arrays at `off` and `nb`. -/
wram_def smLeaves (cp : ℕ) (off, nb, pI, KI, ob) {
  q := 0
  for i in 0 .. KI {
    u := mem[pI + i]
    lo := mem[off + u]
    hi := mem[off + u + 1]
    mem[ob + q] := hi - lo + 1
    mem[ob + q + 1] := u
    z := cp(nb + lo, ob + q + 2, hi - lo)
    q := q + (hi - lo) + 2
    u := 0
    lo := 0
    hi := 0
  }
  return q
}

/-- The argument of `smLeaves`: the lists `F` on `n` vertices, the vertices `Il`, and the size
`L` of the output area. -/
structure SmLeavesArg where
  n : ℕ
  F : ℕ → List ℕ
  Il : List ℕ
  L : ℕ

/-- The spec of `smLeaves`. -/
def smLeavesSpec (w : ℕ) : Spec SmLeavesArg where
  pre := fun x args => ⨆ (off : ℕ) (nb : ℕ) (pI : ℕ) (ob : ℕ),
    ⌜args = [off, nb, pI, x.Il.length, ob] ∧ (∀ u ∈ x.Il, u < x.n) ∧
      (smCells x.F x.Il).length ≤ x.L ∧ ob + x.L < 2 ^ w ∧ nb + start x.F x.n < 2 ^ w ∧
      1 < 2 ^ w⌝ *
    Assn.adj off nb x.n x.F * Assn.list pI x.Il * Assn.list ob (List.replicate x.L 0)
  post := fun x args r => ⨆ (off : ℕ) (nb : ℕ) (pI : ℕ) (ob : ℕ),
    ⌜args = [off, nb, pI, x.Il.length, ob] ∧ r = (smCells x.F x.Il).length⌝ *
    Assn.adj off nb x.n x.F * Assn.list pI x.Il *
      Assn.list ob (smCells x.F x.Il ++ List.replicate (x.L - (smCells x.F x.Il).length) 0)

set_option maxHeartbeats 2000000 in
theorem smLeaves_meets {w : ℕ} {p : Program} {f cp : ℕ} (hp : p.procs[f]? = some (smLeaves cp))
    (hcp : Meets w p cp ((copySpec w).withCost fun x _ => 17 * x.1.length + 10)) :
    Meets w p f ((smLeavesSpec w).withCost fun x _ =>
      30 * (smCells x.F x.Il).length + 80 * x.Il.length + 30) := by
  sep_enter x with hIl hL hob hnb hw1
  sep_apply (adj_eq off nb x.n x.F).symm
  have hlo := length_offsets x.n x.F
  have hS := length_smCells_take_le x.F x.Il
  sep_apply (show Assn.list ob (List.replicate x.L 0) = Assn.list ob
      (smCells x.F (x.Il.take 0) ++ List.replicate (x.L - (smCells x.F (x.Il.take 0)).length) 0) by
    simp [smCells])
  sep_step
  sep_for fun i => ⟨[off, nb, pI, x.Il.length, ob, (smCells x.F (x.Il.take i)).length, i, 0, 0,
      0, 0],
    i ≤ x.Il.length,
    30 * ((smCells x.F x.Il).length - (smCells x.F (x.Il.take i)).length) +
      70 * (x.Il.length - i) + 10,
    [Assn.list off (offsets x.n x.F), Assn.list nb (targets x.n x.F), Assn.list pI x.Il,
      Assn.list ob (smCells x.F (x.Il.take i) ++
        List.replicate (x.L - (smCells x.F (x.Il.take i)).length) 0)]⟩
  · have hi : i < x.Il.length := by wr_omega
    have hu : x.Il[i] < x.n := hIl _ (List.getElem_mem hi)
    have hO0 : (offsets x.n x.F)[x.Il[i]]'(by wr_omega) = start x.F x.Il[i] := by
      rw [← List.getD_eq_getElem _ 0, offsets_getD x.F (by wr_omega)]
    have hO1 : (offsets x.n x.F)[x.Il[i] + 1]'(by wr_omega) =
        start x.F x.Il[i] + (x.F x.Il[i]).length := by
      rw [← List.getD_eq_getElem _ 0, offsets_getD x.F (by wr_omega), start_succ]
    have hsw := start_mono x.F (show x.Il[i] + 1 ≤ x.n by wr_omega)
    rw [start_succ] at hsw
    have hsc := smCells_take_succ x.F hi
    have hsc1 := hS (i + 1)
    rw [hsc] at hsc1
    simp only [List.length_append, List.length_cons] at hsc1
    sep_step
    subst hu_1
    sep_step
    sep_step
    rw [hO0] at hlo_2
    rw [hO1] at hhi_1
    subst hlo_2 hhi_1
    sep_step
    sep_step
    simp only [Nat.add_sub_cancel_left]
    sep_apply sm_out_split ob (smCells x.F (x.Il.take i)) ((x.F x.Il[i]).length + 1) x.Il[i]
      (x.F x.Il[i]).length (x.L - (smCells x.F (x.Il.take i)).length) (by wr_omega)
    sep_apply lf_split_targets nb x.F hu
    sep_step from ((x.F x.Il[i], List.replicate (x.F x.Il[i]).length 0) : List ℕ × List ℕ)
    sep_apply (lf_split_targets nb x.F hu).symm
    sep_apply sm_out_join ob (smCells x.F (x.Il.take i)) ((x.F x.Il[i]).length + 1) x.Il[i]
      (x.F x.Il[i]) (x.L - (smCells x.F (x.Il.take i)).length - 2 - (x.F x.Il[i]).length)
    rw [← hsc, show x.L - (smCells x.F (x.Il.take i)).length - 2 - (x.F x.Il[i]).length =
      x.L - (smCells x.F (x.Il.take (i + 1))).length by rw [hsc]; simp; wr_omega]
    sep_step
    sep_step
    sep_step
    sep_step
    all_goals try (rw [hsc]; simp only [List.length_append, List.length_cons]; wr_omega)
  · rw [List.take_length]
    sep_apply adj_eq off nb x.n x.F
    sep_run

/-! ## The new tree edges -/

/-- The new tree edges `(T[i], K + i)` for `i < KI`, written as pairs. -/
def smEdgeCells (T : List ℕ) (K KI : ℕ) : List ℕ :=
  (List.range KI).flatMap fun i => [T.getD i 0, K + i]

lemma length_smEdgeCells (T : List ℕ) (K KI : ℕ) : (smEdgeCells T K KI).length = KI + KI := by
  induction KI with
  | zero => simp [smEdgeCells]
  | succ j ih =>
    simp only [smEdgeCells, List.range_succ, List.flatMap_append, List.length_append] at ih ⊢
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_cons,
      List.length_nil]
    wr_omega

lemma smEdgeCells_succ (T : List ℕ) (K j : ℕ) :
    smEdgeCells T K (j + 1) = smEdgeCells T K j ++ [T.getD j 0, K + j] := by
  simp [smEdgeCells, List.range_succ]

/-- Write the pairs `(T[i], K + i)` for `i < KI`, with `T` at `tw`. -/
wram_def smEdges (tw, KI, K, ob) {
  for i in 0 .. KI {
    mem[ob + i + i] := mem[tw + i]
    mem[ob + i + i + 1] := K + i
  }
  return 0
}

/-- The spec of `smEdges`. -/
def smEdgesSpec (w : ℕ) : Spec (List ℕ × ℕ) where
  pre := fun (T, K) args => ⨆ (tw : ℕ) (ob : ℕ),
    ⌜args = [tw, T.length, K, ob] ∧ ob + (T.length + T.length) < 2 ^ w ∧
      K + T.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list tw T * Assn.list ob (List.replicate (T.length + T.length) 0)
  post := fun (T, K) args r => ⨆ (tw : ℕ) (ob : ℕ),
    ⌜args = [tw, T.length, K, ob] ∧ r = 0⌝ *
    Assn.list tw T * Assn.list ob (smEdgeCells T K T.length)

set_option maxHeartbeats 1000000 in
theorem smEdges_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some smEdges) :
    Meets w p f ((smEdgesSpec w).withCost fun x _ => 40 * x.1.length + 20) := by
  sep_enter ⟨T, K⟩ with hob hK hw1
  sep_apply (show Assn.list ob (List.replicate (T.length + T.length) 0) = Assn.list ob
      (smEdgeCells T K 0 ++ List.replicate (T.length + T.length - (0 + 0)) 0) by
    simp [smEdgeCells])
  sep_for fun i => ⟨[tw, T.length, K, ob, i], i ≤ T.length, 25 * (T.length - i) + 5,
    [Assn.list tw T,
      Assn.list ob (smEdgeCells T K i ++ List.replicate (T.length + T.length - (i + i)) 0)]⟩
  · have hi : i < T.length := by wr_omega
    have hl := length_smEdgeCells T K i
    have hT : T[i] = T.getD i 0 := (List.getD_eq_getElem _ _ hi).symm
    sep_step
    rw [lf_set_append_zeros' _ _ _ _ hl (by wr_omega)]
    sep_step
    rw [lf_set_append_zeros' _ _ _ _ (by simp [hl]) (by wr_omega), hT,
      show smEdgeCells T K i ++ [T.getD i 0] ++ [K + i] = smEdgeCells T K (i + 1) by
        rw [smEdgeCells_succ]; simp,
      show T.length + T.length - (i + i) - 1 - 1 = T.length + T.length - ((i + 1) + (i + 1)) by
        wr_omega]
  · rw [show T.length + T.length - (T.length + T.length) = 0 by wr_omega, List.replicate_zero,
      List.append_nil]
    sep_run

end MinorDecomp
