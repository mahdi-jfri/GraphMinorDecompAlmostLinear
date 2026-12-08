module

public import MinorDecomp.Wall.FlatTransAlgoEscapeWalk
import MinorDecomp.Wram.FastArithHook

/-!
# Forest-extension data from an escape search

GSW Lemma 7.1 blocks forest vertices and terminal columns while
searching internally. This file turns that property of a returned escape
path into the path hypotheses used by the graft and new-tree proofs. The
vertices and endpoints remain exactly the search result.
-/

namespace MinorDecomp.Wall

public section

/-- Every nonendpoint vertex avoids any set covered by the barrier mask on
valid graph vertices. -/
theorem flatEscapePath_inner_avoids {G : Graph} {S T B X : Set ℕ} {vs : List ℕ}
    (h : IsEscapePath G S T B vs)
    (hcover : ∀ v < G.n, v ∈ X → v ∈ B) :
    ∀ v ∈ vs, v ≠ vs.headD 0 → v ≠ vs.getLastD 0 → v ∉ X := by
  obtain ⟨w, _, hsupp⟩ := flatEscapePath_walk h
  intro v hv hvFirst hvLast hvX
  obtain ⟨i, hi, hiv⟩ := List.mem_iff_getElem.mp (hsupp.symm ▸ hv)
  have hval : w.getVert i = v := (w.support_getElem_eq_getVert hi).symm.trans hiv
  have hlen := w.length_support
  have hi0 : 0 < i := by
    by_contra hn
    have hiEq : i = 0 := by wr_omega
    rw [hiEq, w.getVert_zero] at hval
    exact hvFirst hval.symm
  have hiLast : i + 1 < w.support.length := by
    by_contra hn
    have hiEq : i = w.length := by wr_omega
    rw [hiEq, w.getVert_length] at hval
    exact hvLast hval.symm
  have hget : vs.getD i 0 = v := by
    rw [← hsupp, List.getD_eq_getElem w.support 0 hi]
    exact hiv
  have havoids := (h.2.2.2.2.2.1 i hi0 (by rw [← hsupp]; exact hiLast)).1
  rw [hget] at havoids
  exact havoids (hcover v (h.2.2.1 v hv) hvX)

/-- With forest attachment society vertices as targets and new terminals as sources,
the search result meets the old forest only at its starting vertex. -/
theorem flatEscapePath_graft_meets {G : Graph} (F : FinSubgraph G.adj)
    {S T B : Set ℕ} {vs : List ℕ} (h : IsEscapePath G S T B vs)
    (htarget : ∀ v ∈ T, v ∈ F.verts ∧ F.deg v = 2)
    (hsource : ∀ v ∈ S, v ∉ F.verts)
    (hcover : ∀ v < G.n, v ∈ F.verts → v ∈ B) :
    vs.headD 0 ∈ F.verts ∧ F.deg (vs.headD 0) = 2 ∧
      (∀ v ∈ vs, v ∈ F.verts → v = vs.headD 0) := by
  have hstart := htarget _ h.2.2.2.1
  refine ⟨hstart.1, hstart.2, ?_⟩
  intro v hv hvF
  by_cases hvFirst : v = vs.headD 0
  · exact hvFirst
  · by_cases hvLast : v = vs.getLastD 0
    · subst v
      exact (hsource _ h.2.2.2.2.1 hvF).elim
    · exact (flatEscapePath_inner_avoids h hcover v hv hvFirst hvLast hvF).elim

/-- If both endpoint sets lie outside the old forest, the entire returned
path is disjoint from that forest. -/
theorem flatEscapePath_disjoint {G : Graph} (F : FinSubgraph G.adj)
    {S T B : Set ℕ} {vs : List ℕ} (h : IsEscapePath G S T B vs)
    (hsource : ∀ v ∈ S, v ∉ F.verts) (htarget : ∀ v ∈ T, v ∉ F.verts)
    (hcover : ∀ v < G.n, v ∈ F.verts → v ∈ B) : ∀ v ∈ vs, v ∉ F.verts := by
  intro v hv
  by_cases hvFirst : v = vs.headD 0
  · subst v
    exact htarget _ h.2.2.2.1
  · by_cases hvLast : v = vs.getLastD 0
    · subst v
      exact hsource _ h.2.2.2.2.1
    · exact flatEscapePath_inner_avoids h hcover v hv hvFirst hvLast

end

end MinorDecomp.Wall
