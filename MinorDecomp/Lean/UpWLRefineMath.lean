module

public import MinorDecomp.Lean.UpWLPartMath
public import MinorDecomp.Lean.DownWLPart
import MinorDecomp.Wram.FastArithHook

/-!
# Facts for Case 2 of Korhonen's Lemma 10.1

Small facts that the program of Case 2 (`kpRefine`) uses to find the classes in the arrays:

* `pwEnds_getD`: the `i`-th end of `pwEnds d Cs` is `d + |C₁| + … + |C_{i+1}|`;
* `pwEnds_le`: every end of `pwEnds d Cs` is at most `d + |C₁| + … + |C_h|`;
* `pwPartCost_mono`: the cost of Lemma 9.6 grows with the order and the size.
-/

@[expose] public section

namespace MinorDecomp

open DownWL

lemma pwEnds_getD (d : ℕ) (Cs : List (List ℕ)) {i : ℕ} (hi : i < Cs.length) :
    (pwEnds d Cs).getD i 0 = d + (Cs.take (i + 1)).flatten.length := by
  induction Cs generalizing d i with
  | nil => simp at hi
  | cons C Cs ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [pwEnds_cons, List.getD_cons_succ, List.take_succ_cons, List.flatten_cons,
        List.length_append]
      rw [ih (d + C.length) (by simpa using hi)]
      wr_omega

lemma pwEnds_le (d : ℕ) (Cs : List (List ℕ)) : ∀ x ∈ pwEnds d Cs, x ≤ d + Cs.flatten.length := by
  induction Cs generalizing d with
  | nil => simp
  | cons C Cs ih =>
    intro x hx
    simp only [pwEnds_cons, List.mem_cons] at hx
    simp only [List.flatten_cons, List.length_append]
    rcases hx with rfl | hx
    · wr_omega
    · have := ih (d + C.length) x hx; wr_omega

lemma pwPartCost_mono {β β' r n n' : ℕ} (hb : β ≤ β') (hn : n ≤ n') :
    pwPartCost β r n ≤ pwPartCost β' r n' := by
  unfold pwPartCost pwTestCost pwWlBound
  have h6 : 6 ^ β ≤ 6 ^ β' := Nat.pow_le_pow_right (by norm_num) hb
  have h2 : 2 ^ β ≤ 2 ^ β' := Nat.pow_le_pow_right (by norm_num) hb
  gcongr

end MinorDecomp
