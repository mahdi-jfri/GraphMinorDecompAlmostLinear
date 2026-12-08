module

public import MinorDecomp.Wall.FlatTransAlgoEscapeWalk
import MinorDecomp.Wram.FastArithHook

/-!
# Constructing escape-path witnesses from simple walks

The stopping proof for GSW Lemma 7.1 constructs a path that a
failed escape search would have found. This file turns a simple graph walk
with the required endpoint and internal-vertex properties into that
search's existing `IsEscapePath` witness. Its support is used unchanged.
-/

namespace MinorDecomp.Wall

public section

/-- The first vertex of a walk's support is its starting vertex. -/
theorem flatWalk_support_headD {H : SimpleGraph ℕ} {a b : ℕ} (p : H.Walk a b) :
    p.support.headD 0 = a := by
  rw [List.headD_eq_getD, List.getD_eq_getElem _ _ (by rw [p.length_support]; wr_omega),
    p.support_getElem_eq_getVert, p.getVert_zero]

/-- The last vertex of a walk's support is its ending vertex. -/
theorem flatWalk_support_getLastD {H : SimpleGraph ℕ} {a b : ℕ} (p : H.Walk a b) :
    p.support.getLastD 0 = b := by
  simp only [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast p.support_ne_nil,
    SimpleGraph.Walk.getLast_support, Option.getD_some]

/-- A simple positive-length walk with the endpoint and internal-vertex
properties required by the search is an escape path on its exact support. -/
theorem flatWalk_escape {G : Graph} {S T B : Set ℕ} {a b : ℕ}
    (p : G.adj.Walk a b) (hp : p.IsPath) (hpos : 0 < p.length)
    (hbound : ∀ v ∈ p.support, v < G.n) (ha : a ∈ T) (hb : b ∈ S)
    (hinner : ∀ v ∈ p.support, v ≠ a → v ≠ b → v ∉ B ∧ v ∉ T ∧ v ∉ S) :
    IsEscapePath G S T B p.support := by
  have hlen := p.length_support
  refine ⟨by wr_omega, hp.support_nodup, hbound, ?_, ?_, ?_, ?_⟩
  · rwa [flatWalk_support_headD]
  · rwa [flatWalk_support_getLastD]
  · intro i hi0 hi1
    have hi : i < p.length := by wr_omega
    have hiA : p.getVert i ≠ a := by
      intro heq
      have := (hp.getVert_eq_start_iff (Nat.le_of_lt hi)).mp heq
      wr_omega
    have hiB : p.getVert i ≠ b := by
      intro heq
      have := (hp.getVert_eq_end_iff (Nat.le_of_lt hi)).mp heq
      wr_omega
    rw [List.getD_eq_getElem _ _ (by wr_omega), p.support_getElem_eq_getVert]
    exact hinner _ (p.getVert_mem_support i) hiA hiB
  · intro i hi
    have hadj := p.adj_getVert_succ (i := i) (by wr_omega)
    rw [← p.support_getElem_eq_getVert (by wr_omega : i < p.support.length),
      ← p.support_getElem_eq_getVert hi] at hadj
    exact (mem_incNbrList_hasEdge_iff G _ _).mp (Wram.adj_iff_mem_incNbrList.mp hadj).2

end

end MinorDecomp.Wall
