module

public import MinorDecomp.TreeDecomp.BagOwnershipSub1
public import MinorDecomp.TreeDecomp.CountSort
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 11.2 algorithm — Part 2: adhesion vertices of a bag

For **Lemma 11.2 (Bag ownership)** (Section 11), `adhVertsOfBag t high vs` lists
the vertices of `vs` in the parent adhesion of bag `t`, that is
`A_t = {v ∈ bags[t] | highest[v] ≠ t}`. This file gives its basic list lemmas. -/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## Adhesion vertices of a bag -/

/-- Vertices of `vs` belonging to the parent adhesion of bag `t` (those with `high[v] ≠ t`). -/
def adhVertsOfBag (t : ℕ) (high vs : List ℕ) : List ℕ :=
  vs.filter fun v => decide (high.getD v 0 ≠ t)

lemma adhVertsOfBag_append (t : ℕ) (high xs ys : List ℕ) :
    adhVertsOfBag t high (xs ++ ys) = adhVertsOfBag t high xs ++ adhVertsOfBag t high ys := by
  simp [adhVertsOfBag, List.filter_append]

lemma adhVertsOfBag_singleton (t : ℕ) (high : List ℕ) (v : ℕ) :
    adhVertsOfBag t high [v] = if high.getD v 0 = t then [] else [v] := by
  unfold adhVertsOfBag
  rw [List.filter_cons, List.filter_nil]
  by_cases h : high.getD v 0 = t
  · rw [ite_pos' h, decide_eq_false (by wr_omega)]; rfl
  · rw [ite_neg' h, decide_eq_true h]; rfl

lemma length_adhVertsOfBag_le (t : ℕ) (high vs : List ℕ) :
    (adhVertsOfBag t high vs).length ≤ vs.length :=
  List.length_filter_le _ _

end MinorDecomp
