module

public import MinorDecomp.Drivers.Grow
public import WordRAM.Sep.CostSpec
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import WordRAM.Std.ListFacts
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Fin

/-!
# Writing the weights for a Grow call

The private-bit list is in the numbering of the call graph. Each private
vertex gets weight four times the split bound. Each incoming boundary
vertex gets weight equal to the number of private vertices.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep
open scoped BigOperators

/-- Word weights for the split call in Lemma 5.2. A nonzero mark denotes a
private vertex. -/
def growWeightWords (marks : List ℕ) (R m : ℕ) : List ℕ :=
  marks.map fun p => if p = 0 then m else 4 * R

/-- Write the weights given by the paper's Grow driver (Section 2). -/
wram_def writeGrowWeights (a, out, len, splitBound, numPrivate) {
  privateWeight := 4 * splitBound
  for i in 0 .. len {
    if mem[a + i] {
      mem[out + i] := privateWeight
    } else {
      mem[out + i] := numPrivate
    }
  }
  return 0
}

def writeGrowWeightsSpec (w : ℕ) : Spec (List ℕ × ℕ × ℕ) where
  pre := fun (marks, R, m) args => ⨆ (a : ℕ) (out : ℕ),
    ⌜args = [a, out, marks.length, R, m] ∧ 4 < 2 ^ w ∧
      4 * R < 2 ^ w ∧ m < 2 ^ w ∧ a + marks.length < 2 ^ w ∧
      out + marks.length < 2 ^ w⌝ *
    Assn.list a marks * Assn.list out (List.replicate marks.length 0)
  post := fun (marks, R, m) args v => ⨆ (a : ℕ) (out : ℕ),
    ⌜args = [a, out, marks.length, R, m] ∧ v = 0⌝ *
    Assn.list a marks * Assn.list out (growWeightWords marks R m)

/-- The Grow driver writes one weight per vertex in linear time. -/
theorem writeGrowWeights_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some writeGrowWeights) :
    Meets w p f ((writeGrowWeightsSpec w).withCost fun x _ => 55 * x.1.length + 30) := by
  sep_enter ⟨marks, R, m⟩ with hw hR hm ha ho
  let weights := growWeightWords marks R m
  let zeros := List.replicate marks.length 0
  have hlen : weights.length = marks.length := by simp [weights, growWeightWords]
  have hzero : zeros.length = marks.length := List.length_replicate
  sep_step
  sep_for fun i => ⟨[a, out, marks.length, R, m, 4 * R, i], i ≤ marks.length,
    40 * (marks.length - i) + 10,
    [Assn.list a marks, Assn.list out (weights.take i ++ zeros.drop i)]⟩
  · have htake : (weights.take i).length = i := by simp [List.length_take, hlen, hinv]
    have hdrop : 0 < (zeros.drop i).length := by simp [List.length_drop, hzero, Nat.sub_pos_of_lt hhi]
    have hlen' : (weights.take i ++ zeros.drop i).length = marks.length := by
      simp only [List.length_append, htake, List.length_drop, hzero]
      wr_omega
    have hiW : i < weights.length := by wr_omega
    sep_step
    · have hweight : (if marks[i] = 0 then m else 4 * R) = 4 * R := ite_eq_right hcond
      sep_run
      apply WordRAM.Std.set_take_append_drop hiW (by wr_omega)
      simpa [weights, growWeightWords] using hweight
    · have hweight : (if marks[i] = 0 then m else 4 * R) = m := ite_eq_left hcond
      sep_run
      apply WordRAM.Std.set_take_append_drop hiW (by wr_omega)
      simpa [weights, growWeightWords] using hweight
  · have hTake : weights.take marks.length = weights := List.take_of_length_le (by wr_omega)
    have hDrop : zeros.drop marks.length = [] := List.drop_of_length_le (by wr_omega)
    rw [hTake, hDrop, List.append_nil]
    sep_run

private theorem sum_vertex_words (xs : List ℕ) :
    (∑ v ∈ Finset.range xs.length, xs.getD v 0) = xs.sum := by
  rw [← Fin.sum_univ_eq_sum_range]
  have heq : (fun v : Fin xs.length => xs.getD v 0) = fun v => xs[v.val] := by
    funext v
    exact List.getD_eq_getElem _ _ v.isLt
  rw [heq, ← List.sum_ofFn, List.ofFn_getElem]

/-- The weight words sent to Split give the weight function of Lemma 5.2.
This turns the returned balance guarantee into the bound for a real child. -/
theorem grow_child_of_split {H J : Graph} {U : Finset ℕ} {K X marks : List ℕ}
    {edges : List (ℕ × ℕ)} {E : Option AlmostEmbedding} {R β : ℕ}
    (hmarks : marks.length = J.n)
    (hprivate : ∀ v < J.n, marks.getD v 0 ≠ 0 ↔ v ∈ U)
    (hcover : U ∪ X.toFinset = Finset.range J.n) (hdisj : Disjoint U X.toFinset)
    (hb : X.toFinset.card ≤ 6 * R)
    (hsplit : SplitResult H J X (growWeightWords marks R U.card) R β K edges E)
    {v : ℕ} (hv : v < J.n ∧ v ∉ K.toFinset ∪ X.toFinset) :
    let C := J.compOff (K.toFinset ∪ X.toFinset) v hv
    let Y := J.openNbr C
    Y.card ≤ 6 * R ∧ 4 * (C.card * (3 * R + Y.card)) ≤
      3 * (U.card * (3 * R + X.toFinset.card)) := by
  let weights := growWeightWords marks R U.card
  have hwlen : weights.length = J.n := by simp [weights, growWeightWords, hmarks]
  have hget (a : ℕ) (ha : a < J.n) :
      weights.getD a 0 = (if marks.getD a 0 = 0 then U.card else 4 * R) := by
    have haW : a < weights.length := hwlen.symm ▸ ha
    have haM : a < marks.length := hmarks.symm ▸ ha
    rw [List.getD_eq_getElem _ _ haW, List.getD_eq_getElem _ _ haM]
    simp [weights, growWeightWords]
  refine lemma_5_2 hv hcover hdisj (weight := fun a => weights.getD a 0) ?_ ?_ hb ?_
  · intro a ha
    have hlt := Finset.mem_range.mp (hcover ▸ Finset.mem_union_left X.toFinset ha)
    rw [hget a hlt, ite_eq_right ((hprivate a hlt).mpr ha)]
  · intro a ha
    have hlt := Finset.mem_range.mp (hcover ▸ Finset.mem_union_right U ha)
    have hz : marks.getD a 0 = 0 := by
      by_contra h
      exact Finset.disjoint_left.mp hdisj ((hprivate a hlt).mp h) ha
    rw [hget a hlt, ite_eq_left hz]
  · intro a ha
    rw [← hwlen, sum_vertex_words weights]
    exact hsplit.2.2.1 a ha

end MinorDecomp
