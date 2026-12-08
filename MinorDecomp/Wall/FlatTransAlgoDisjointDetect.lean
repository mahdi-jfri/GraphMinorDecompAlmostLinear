module

public import MinorDecomp.Wall.FlatTransAlgoComponentComplete
public import MinorDecomp.Wall.FlatTransAlgoAllAttachmentTrace
public import MinorDecomp.Wall.FlatTransAlgoPairTest
public import MinorDecomp.Wall.Claim13AEscapeAlgo
import MinorDecomp.Wram.FastArithHook

/-!
# Detecting disjoint extension paths

For GSW Lemma 7.1, a disjoint path between available independent
terminal columns is either a direct edge or passes through one component
outside the barrier. The direct-edge scan detects the first case. In the
second case the represented boundary attachments force a wide extrema
entry. These are the two tests used by the extension pass.
-/

namespace MinorDecomp.Wall

public section

/-- A one-edge walk with available independent endpoints appears as a usable
edge in the native edge encoding, regardless of its stored orientation. -/
theorem flatTerminalEdge_of_walk {G : Graph} {a b : ℕ} (p : G.adj.Walk a b)
    (hlen : p.length = 1) {labels columns : List ℕ}
    (hpair : FlatAvailablePair labels columns a b) :
    ∃ j < G.m, FlatAvailablePair labels columns
      (G.edges.getD j (0, 0)).1 (G.edges.getD j (0, 0)).2 := by
  have hadj := p.adj_getVert_succ (i := 0) (by wr_omega)
  have hlast : p.getVert 1 = b := by simpa only [hlen] using p.getVert_length
  rw [p.getVert_zero, hlast] at hadj
  have hEdge := (mem_incNbrList_hasEdge_iff G _ _).mp (Wram.adj_iff_mem_incNbrList.mp hadj).2
  obtain ⟨e, he, hjoin⟩ := hEdge
  have hpairEdge : FlatAvailablePair labels columns e.1 e.2 := by
    rcases hjoin with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
      exact hpair
    · rw [h1, h2]
      exact hpair.symm
  obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp he
  refine ⟨j, hj, ?_⟩
  rw [List.getD_eq_getElem G.edges (0, 0) hj, hje]
  exact hpairEdge

/-- A path through a barrier component between available independent columns
forces a wide entry in the completed attachment tables. -/
theorem flatAttachmentSearch_detects_path {G : Graph} {X : Set ℕ} {count : ℕ}
    {componentLabels labels columns low high lowSite highSite : List ℕ}
    {neighbors : ℕ → List ℕ}
    (hout : Wram.IsCompOff G X count componentLabels neighbors)
    (hrep : FlatExtremaRep count columns.length (flatAllAttachmentTrace labels columns neighbors count)
      low high lowSite highSite)
    {a b : ℕ} (p : G.adj.Walk a b) (hlen : 2 ≤ p.length)
    (hbound : ∀ v ∈ p.support, v < G.n) (ha : a ∈ X) (hb : b ∈ X)
    (hinner : ∀ i, 0 < i → i < p.length → p.getVert i ∉ X)
    {i j : Fin columns.length}
    (hlabelA : labels.getD a 0 = i.1 + 1) (hlabelB : labels.getD b 0 = j.1 + 1)
    (hzeroA : columns.getD i.1 0 = 0) (hzeroB : columns.getD j.1 0 = 0)
    (hind : SeqIndep i j) :
    ∃ c < count, low.getD c 0 + 1 < high.getD c 0 := by
  obtain ⟨c, hc, haN, hbN⟩ := flatCompOff_path_boundary hout p hlen hbound ha hb hinner
  have haTrace : (c, i.1, a) ∈ flatAllAttachmentTrace labels columns neighbors count :=
    flatAllAttachmentTrace_mem_iff.mpr ⟨hc, haN, hlabelA, hzeroA⟩
  have hbTrace : (c, j.1, b) ∈ flatAllAttachmentTrace labels columns neighbors count :=
    flatAllAttachmentTrace_mem_iff.mpr ⟨hc, hbN, hlabelB, hzeroB⟩
  exact ⟨c, hc, flatExtremaRep_wide_of_independent hrep hc haTrace hbTrace hind⟩

end

end MinorDecomp.Wall
