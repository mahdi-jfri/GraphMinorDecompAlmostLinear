module

public import MinorDecomp.Wall.FlatTransAlgoComponentPath
public import MinorDecomp.Wall.Claim13AEscapeAlgo
public import MinorDecomp.Wall.FlatTransAlgoAllAttachmentTrace
import MinorDecomp.Wram.FastArithHook

/-!
# Escape paths between component attachments

A pair of distinct terminals in one component boundary supplies a path for
the existing escape-path search. The proof takes a simple path in the graph
with only those endpoints restored. Simplicity prevents either endpoint
from occurring internally, so all internal vertices avoid the removed set.
This is the component-extension step in GSW Lemma 7.1.
-/

namespace MinorDecomp.Wall

public section

private theorem walk_getLastD {α : Type*} {H : SimpleGraph α} {a b : α}
    (p : H.Walk a b) (d : α) : p.support.getLastD d = b := by
  simp only [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast p.support_ne_nil,
    SimpleGraph.Walk.getLast_support, Option.getD_some]

/-- Distinct boundary terminals have an escape path through their component. -/
theorem flatComponentBoundary_escape {G : Graph} {X : Set ℕ}
    {count : ℕ} {labels : List ℕ} {neighbors : ℕ → List ℕ}
    (hout : Wram.IsCompOff G X count labels neighbors)
    {c a b : ℕ} (hc : c < count) (ha : a ∈ neighbors c) (hb : b ∈ neighbors c)
    (hne : a ≠ b) : ∃ vs, IsEscapePath G {b} {a} X vs := by
  obtain ⟨ha', hb', hr⟩ := flatComponentBoundary_reachable hout hc ha hb
  obtain ⟨p, hp⟩ := hr.exists_isPath
  let T : Set ℕ := {v | v < G.n ∧ (v ∉ X ∨ v = a ∨ v = b)}
  let f : G.adj.induce T →g G.adj := ⟨Subtype.val, fun h => h⟩
  let q := p.map f
  have hq : q.IsPath := hp.map Subtype.val_injective
  have hlen : q.support.length = q.length + 1 := q.length_support
  have hpos : 0 < q.length := by
    by_contra h
    have hz : q.length = 0 := by wr_omega
    have he : q.getVert 0 = q.getVert q.length := congrArg q.getVert hz.symm
    rw [q.getVert_zero, q.getVert_length] at he
    exact hne he
  have hfirst : q.support.getD 0 0 = a := by
    rw [List.getD_eq_getElem _ _ (by wr_omega), q.support_getElem_eq_getVert, q.getVert_zero]
    rfl
  have hlast : q.support.getD q.length 0 = b := by
    rw [List.getD_eq_getElem _ _ (by wr_omega), q.support_getElem_eq_getVert, q.getVert_length]
    rfl
  have hmem : ∀ v ∈ q.support, v ∈ T := by
    intro v hv
    rw [SimpleGraph.Walk.support_map] at hv
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hv
    exact u.2
  have hget (i : ℕ) (hi : i < q.support.length) :
      q.support.getD i 0 = q.getVert i := by
    rw [List.getD_eq_getElem _ _ hi, q.support_getElem_eq_getVert]
  refine ⟨q.support, by wr_omega, hq.support_nodup, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    exact (hmem v hv).1
  · simpa only [List.headD_eq_getD, Set.mem_singleton_iff] using hfirst
  · exact walk_getLastD q 0
  · intro i hi hil
    have hib : i < q.support.length := by wr_omega
    have hiA : q.support.getD i 0 ≠ a := by
      intro he
      have he' : q.support[i] = q.support[0] := by
        rw [← List.getD_eq_getElem _ 0 hib, ← List.getD_eq_getElem _ 0 (by wr_omega), hfirst]
        exact he
      have := hq.support_nodup.getElem_inj_iff.mp he'
      wr_omega
    have hiB : q.support.getD i 0 ≠ b := by
      intro he
      have he' : q.support[i] = q.support[q.length] := by
        rw [← List.getD_eq_getElem _ 0 hib, ← List.getD_eq_getElem _ 0 (by wr_omega), hlast]
        exact he
      have := hq.support_nodup.getElem_inj_iff.mp he'
      wr_omega
    have ht := hmem _ (List.getElem_mem hib)
    rw [← List.getD_eq_getElem _ 0 hib] at ht
    refine ⟨?_, hiA, hiB⟩
    rcases ht.2 with hx | he | he
    · exact hx
    · exact (hiA he).elim
    · exact (hiB he).elim
  · intro i hi
    have ha := q.adj_getVert_succ (i := i) (by wr_omega)
    rw [← q.support_getElem_eq_getVert (by wr_omega : i < q.support.length),
      ← q.support_getElem_eq_getVert hi] at ha
    exact (mem_incNbrList_hasEdge_iff G _ _).mp (Wram.adj_iff_mem_incNbrList.mp ha).2

/-- A wide component returned by the attachment search supplies a nonempty
instance for the existing escape-path procedure, with the stored endpoints. -/
theorem flatAttachmentSearch_escape {G : Graph} {X : Set ℕ}
    {count cols : ℕ} {componentLabels labels blocked low high lowSite highSite : List ℕ}
    {neighbors : ℕ → List ℕ}
    (hout : Wram.IsCompOff G X count componentLabels neighbors)
    (hrep : FlatExtremaRep count cols (flatAllAttachmentTrace labels blocked neighbors count)
      low high lowSite highSite)
    {c : ℕ} (hc : c < count) (hwide : low.getD c 0 + 1 < high.getD c 0) :
    ∃ vs, IsEscapePath G {highSite.getD c 0} {lowSite.getD c 0} X vs := by
  obtain ⟨lo, hi, hind, hlo, hhi⟩ := flatExtremaRep_wide hrep hc hwide
  have hl := flatAllAttachmentTrace_mem hlo
  have hh := flatAllAttachmentTrace_mem hhi
  have hne : lowSite.getD c 0 ≠ highSite.getD c 0 := by
    intro he
    have heq : lo.1 = hi.1 := by rw [he] at hl; wr_omega
    rcases hind with hind | hind <;> wr_omega
  exact flatComponentBoundary_escape hout hc hl.2.1 hh.2.1 hne

end

end MinorDecomp.Wall
