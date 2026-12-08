module

public import MinorDecomp.Wall.FlatTransAlgoWalkEscape
import MinorDecomp.Wram.FastArithHook

/-!
# The first forest entry on a simple path

The stopping argument for GSW Lemma 7.1 considers a path with
both endpoints outside the current forest. If it meets the forest, the
segment up to its first entry, reversed, is a possible graft. This file
constructs that segment as a simple positive-length walk. Its only vertex
in the specified set is its start, and it avoids the original far endpoint.
-/

namespace MinorDecomp.Wall

public section

/-- A simple path whose endpoints avoid a set, but which meets the set, has
a reversed first-entry segment with no other vertex in the set. -/
theorem flatWalk_first_hit {V : Type*} {H : SimpleGraph V} {a b : V}
    (p : H.Walk a b) (hp : p.IsPath) (X : Set V) (ha : a ∉ X) (hb : b ∉ X)
    (hhit : ∃ x ∈ p.support, x ∈ X) :
    ∃ c ∈ X, ∃ q : H.Walk c a,
      q.IsPath ∧ 0 < q.length ∧ (∀ x ∈ q.support, x ∈ p.support ∧ x ≠ b) ∧
      (∀ x ∈ q.support, x ∈ X → x = c) := by
  classical
  have hindex : ∃ i, i ≤ p.length ∧ p.getVert i ∈ X := by
    obtain ⟨x, hx, hxX⟩ := hhit
    obtain ⟨i, hi, hlen⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hx
    exact ⟨i, hlen, hi ▸ hxX⟩
  let m := Nat.find hindex
  have hm : m ≤ p.length ∧ p.getVert m ∈ X := Nat.find_spec hindex
  have hm0 : 0 < m := by
    by_contra hn
    have heq : m = 0 := by wr_omega
    have hX := hm.2
    rw [heq, p.getVert_zero] at hX
    exact ha hX
  have hmLast : m < p.length := by
    by_contra hn
    have heq : m = p.length := by wr_omega
    have hX := hm.2
    rw [heq, p.getVert_length] at hX
    exact hb hX
  let q := (p.take m).reverse
  have htake : (p.take m).length = m := by rw [p.take_length, Nat.min_eq_left hm.1]
  have hpoint : ∀ x ∈ q.support, ∃ i ≤ m, p.getVert i = x := by
    intro x hx
    change x ∈ (p.take m).reverse.support at hx
    rw [SimpleGraph.Walk.support_reverse] at hx
    have hx' := List.mem_reverse.mp hx
    obtain ⟨i, hi, hlen⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hx'
    rw [htake] at hlen
    rw [p.take_getVert, Nat.min_eq_right hlen] at hi
    exact ⟨i, hlen, hi⟩
  refine ⟨p.getVert m, hm.2, q, (hp.take m).reverse, ?_, ?_, ?_⟩
  · rw [SimpleGraph.Walk.length_reverse, htake]
    exact hm0
  · intro x hx
    obtain ⟨i, hi, hval⟩ := hpoint x hx
    refine ⟨hval ▸ p.getVert_mem_support i, ?_⟩
    intro heq
    have hiLast := (hp.getVert_eq_end_iff (by wr_omega : i ≤ p.length)).mp (hval.trans heq)
    wr_omega
  · intro x hx hxX
    obtain ⟨i, hi, hval⟩ := hpoint x hx
    by_cases heq : i = m
    · exact hval.symm.trans (congrArg p.getVert heq)
    · have hmin := Nat.find_min hindex (show i < Nat.find hindex by change i < m; wr_omega)
      exact (hmin ⟨by wr_omega, hval ▸ hxX⟩).elim

end

end MinorDecomp.Wall
