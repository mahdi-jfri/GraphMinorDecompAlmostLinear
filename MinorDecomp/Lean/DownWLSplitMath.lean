module

public import MinorDecomp.Lean.DownWLPartState
public import MinorDecomp.Lean.SBDSplitFamily
import MinorDecomp.Wram.FastArithHook

/-!
# From the parts of Lemma 9.6 to a split family (Lemma 9.9, Case 3)

In Case 3 of Lemma 9.9, the parts `D` of Lemma 9.6 lie one after the other in one array, and
the output of Lemma 9.6 lists the ends of their segments (`pwEnds 0 D`). With a `0` in front,
these ends are the offsets of a family in the form that Lemma 8.3 (`sbdSplitFamily`) reads. This
file proves the facts that Lemma 8.3 asks of this family:

* the offsets are valid (`validCSROff_pwEnds`), and the slice `i` is the part `D[i]`
  (`csrSlice_pwEnds`);
* when there are at least two parts, the node keeps at least three neighbours
  (`pw_split_deg`);

and bounds the sums of Lemma 7.2 by the rank (`lsSumInc_le_mul`, `lsSumSq_le_mul`).
-/

public section

namespace MinorDecomp

namespace DownWL

/-- The sum of the ranks of `A` is at most `r |A|` when each rank is at most `r`. -/
lemma lsSumInc_le_mul (G : HGraph ℕ ℕ) {A : List ℕ} {r : ℕ}
    (hr : ∀ e ∈ A, (G.inc e).card ≤ r) : lsSumInc G A ≤ r * A.length := by
  induction A with
  | nil => simp [lsSumInc]
  | cons e A ih =>
    have h1 := hr e (List.mem_cons_self ..)
    have h2 := ih fun e' he' => hr e' (List.mem_cons_of_mem _ he')
    simp only [lsSumInc, List.map_cons, List.sum_cons, List.length_cons] at h2 ⊢
    rw [Nat.mul_succ]; wr_omega

/-- The sum of the squared ranks of `A` is at most `r² |A|` when each rank is at most `r`. -/
lemma lsSumSq_le_mul (G : HGraph ℕ ℕ) {A : List ℕ} {r : ℕ}
    (hr : ∀ e ∈ A, (G.inc e).card ≤ r) : lsSumSq G A ≤ r * r * A.length := by
  induction A with
  | nil => simp [lsSumSq]
  | cons e A ih =>
    have h1 : lsSq (G.inc e).card ≤ r * r := by
      unfold lsSq; exact Nat.mul_le_mul (hr e (List.mem_cons_self ..)) (hr e (List.mem_cons_self ..))
    have h2 := ih fun e' he' => hr e' (List.mem_cons_of_mem _ he')
    simp only [lsSumSq, List.map_cons, List.sum_cons, List.length_cons] at h2 ⊢
    rw [Nat.mul_succ]; wr_omega

private lemma getD_pwEnds_last (d : ℕ) (D : List (List ℕ)) :
    (d :: pwEnds d D).getD D.length 0 = d + D.flatten.length := by
  induction D generalizing d with
  | nil => simp
  | cons C D ih =>
    rw [pwEnds_cons, List.length_cons, List.getD_cons_succ, ih]
    simp [Nat.add_assoc]

private lemma pwEnds_mono (d : ℕ) (D : List (List ℕ)) :
    ∀ i < D.length, (d :: pwEnds d D).getD i 0 ≤ (d :: pwEnds d D).getD (i + 1) 0 := by
  induction D generalizing d with
  | nil => intro i hi; simp at hi
  | cons C D ih =>
    intro i hi
    rw [pwEnds_cons]
    cases i with
    | zero => simp
    | succ i =>
      rw [List.getD_cons_succ, List.getD_cons_succ]
      exact ih (d + C.length) i (by simp at hi; wr_omega)

/-- The offsets `0, ends of D` are valid for the family `D` laid out in `D.flatten`. -/
lemma validCSROff_pwEnds (D : List (List ℕ)) :
    ValidCSROff (0 :: pwEnds 0 D) D.flatten D.length := by
  refine ⟨by simp, rfl, ?_, pwEnds_mono 0 D⟩
  rw [getD_pwEnds_last]; simp

private lemma csrSlice_pwEnds_gen (D : List (List ℕ)) :
    ∀ (X : List ℕ) (i : ℕ), i < D.length →
      csrSlice (X.length :: pwEnds X.length D) (X ++ D.flatten) i = D.getD i [] := by
  induction D with
  | nil => intro X i hi; simp at hi
  | cons C D ih =>
    intro X i hi
    cases i with
    | zero =>
      unfold csrSlice
      simp [List.drop_append]
    | succ i =>
      have h := ih (X ++ C) i (by simp at hi; wr_omega)
      rw [List.length_append, List.append_assoc] at h
      unfold csrSlice at h ⊢
      rw [pwEnds_cons, List.getD_cons_succ, List.getD_cons_succ, List.flatten_cons,
        List.getD_cons_succ]
      rw [List.getD_cons_succ] at h
      exact h

/-- The slice `i` of the family is the part `D[i]`. -/
lemma csrSlice_pwEnds (D : List (List ℕ)) {i : ℕ} (hi : i < D.length) :
    csrSlice (0 :: pwEnds 0 D) D.flatten i = D.getD i [] := by
  simpa using csrSlice_pwEnds_gen D [] i hi

/-- With non-empty parts, the parts of size at least two add up, with one for each other part,
to the offset. -/
private lemma csr_sum_parts {off edges : List ℕ} {np : ℕ} (hCSR : ValidCSROff off edges np)
    (hne : ∀ i < np, 1 ≤ (csrSlice off edges i).length) :
    ∀ i ≤ np, csrSumLenGe2 off edges i + (i - csrCntGe2 off edges i) = off.getD i 0 ∧
      csrCntGe2 off edges i ≤ i := by
  intro i hi
  induction i with
  | zero =>
    have h0 := hCSR.2.1
    simp only [csrSumLenGe2_zero, csrCntGe2_zero]
    wr_omega
  | succ i ih =>
    obtain ⟨ih1, ih2⟩ := ih (by wr_omega)
    have hlen := csrSlice_length hCSR (i := i) (by wr_omega)
    have hle := hCSR.2.2.2 i (by wr_omega)
    have h1 := hne i (by wr_omega)
    rw [csrSumLenGe2_succ, csrCntGe2_succ]
    split_ifs with h2 <;> wr_omega

/-- **The degree after the split.** When the `h ≥ 2` non-empty parts `D` cover all hyperedges
of `torso(t)` but one, `t` keeps at least three neighbours after Lemma 8.3: the omitted
hyperedge, one for each part of size at least two, and the hyperedge of each other part. -/
lemma pw_split_deg (D : List (List ℕ)) (hne : ∀ C ∈ D, C ≠ []) (h2 : 2 ≤ D.length) {deg : ℕ}
    (hdeg : deg = D.flatten.length + 1) :
    3 + (csrSumLenGe2 (0 :: pwEnds 0 D) D.flatten D.length -
        csrCntGe2 (0 :: pwEnds 0 D) D.flatten D.length) ≤ deg := by
  have hCSR := validCSROff_pwEnds D
  have hne' : ∀ i < D.length, 1 ≤ (csrSlice (0 :: pwEnds 0 D) D.flatten i).length := by
    intro i hi
    rw [csrSlice_pwEnds D hi, List.getD_eq_getElem _ _ hi]
    exact List.length_pos_of_ne_nil (hne _ (List.getElem_mem hi))
  obtain ⟨h1, h3⟩ := csr_sum_parts hCSR hne' D.length le_rfl
  have hlast := hCSR.2.2.1
  have hc := csrCntGe2_le_sumLen (0 :: pwEnds 0 D) D.flatten D.length
  wr_omega

end DownWL

end MinorDecomp
