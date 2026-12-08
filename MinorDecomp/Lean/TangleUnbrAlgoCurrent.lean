module

public import MinorDecomp.Lean.SBDStore
import MinorDecomp.Wram.FastArithHook

/-!
# Recognizing current torso-edge queue entries in Lemma 11.4

Claim 2 discards a queued pair if its node or edge is no longer current. The
stored inverse map from arena edges to tree half-edges makes this a constant
number of array lookups. This file proves the membership test used by those
lookups, including the ownership of the edge after a split.
-/

public section

namespace MinorDecomp

/-- For an active internal node, an active arena edge belongs to its torso
exactly when its inverse half-edge has that node as owner. This is the
constant-time ownership test in Claim 2 of Korhonen's Lemma 11.4. -/
theorem SBDState.Valid.mem_torsoEdgeSet_iff {G : HGraph ℕ ℕ} {S : SBDState}
    (hV : S.Valid G) {t e : ℕ} (ht : t < S.capN) (ha : S.nActive.getD t 0 = 1)
    (hi : S.nIsLeaf.getD t 0 = 0) (he : e ∈ S.hg.toHGraph.edges) :
    e ∈ S.torsoEdgeSet t ↔ S.hNode.getD (S.eToH.getD e 0) 0 = t := by
  let x : S.ActiveNode := ⟨t, ht, ha⟩
  have hdeg : 2 ≤ S.activeTree.degree x := by
    by_contra h
    have hleaf := (hV.leaf_flag x).1.mpr (by wr_omega)
    change S.nIsLeaf.getD t 0 = 1 at hleaf
    wr_omega
  constructor
  · intro h
    obtain ⟨a, hmem, hEq⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    have hinv := (hV.arena_edge_of_half x hdeg a hmem).2.1
    change S.eToH.getD (S.hTorsoE.getD a 0) 0 = a at hinv
    rw [hEq] at hinv
    rw [hinv]
    exact ((hV.node_dll t ht ha).2.2.1 a).mp hmem |>.2
  · intro h
    obtain ⟨y, hy, hm, hEq⟩ := hV.arena_edges_cover e he
    have howner := ((hV.node_dll y.1 y.2.1 y.2.2).2.2.1 _).mp hm |>.2
    have hyt : y.1 = t := howner.symm.trans h
    have hm' : S.eToH.getD e 0 ∈ S.nodeHalfEdges t := by simpa only [hyt] using hm
    apply List.mem_toFinset.mpr
    exact List.mem_map.mpr ⟨_, hm', hEq⟩

/-- Every active arena edge has an inverse half-edge within the stored array. -/
theorem SBDState.Valid.eToH_lt {G : HGraph ℕ ℕ} {S : SBDState}
    (hV : S.Valid G) {e : ℕ} (he : e ∈ S.hg.toHGraph.edges) :
    S.eToH.getD e 0 < 2 * S.capTE := by
  obtain ⟨x, hx, hm, _⟩ := hV.arena_edges_cover e he
  have hh := ((hV.node_dll x.1 x.2.1 x.2.2).2.2.1 _).mp hm |>.1
  have hte := hh.1.2.1
  have hcap := hV.teNext_le
  rcases hh.2 with h | h <;> wr_omega

/-- The ownership test also rejects deleted arena edges. Thus it agrees with
torso membership without assuming beforehand that the edge is still active. -/
theorem SBDState.Valid.mem_torsoEdgeSet_iff_active_owner {G : HGraph ℕ ℕ} {S : SBDState}
    (hV : S.Valid G) {t e : ℕ} (ht : t < S.capN) (ha : S.nActive.getD t 0 = 1)
    (hi : S.nIsLeaf.getD t 0 = 0) :
    e ∈ S.torsoEdgeSet t ↔ e ∈ S.hg.toHGraph.edges ∧
      S.hNode.getD (S.eToH.getD e 0) 0 = t := by
  constructor
  · intro h
    let x : S.ActiveNode := ⟨t, ht, ha⟩
    have hdeg : 2 ≤ S.activeTree.degree x := by
      by_contra hdeg
      have hleaf := (hV.leaf_flag x).1.mpr (by wr_omega)
      change S.nIsLeaf.getD t 0 = 1 at hleaf
      wr_omega
    obtain ⟨a, hm, hEq⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    have he := (hV.arena_edge_of_half x hdeg a hm).1
    rw [hEq] at he
    exact ⟨he, (hV.mem_torsoEdgeSet_iff ht ha hi he).mp h⟩
  · rintro ⟨he, howner⟩
    exact (hV.mem_torsoEdgeSet_iff ht ha hi he).mpr howner

end MinorDecomp
