module

public import MinorDecomp.Lean.TubrAlgoSBDMath
import MinorDecomp.Wram.FastArithHook

/-!
# Trivial compact SBD construction and vertex lifting (Korhonen, Section 13)

This file provides the pure mathematical bridge for running Lemmas 13.10, 13.7, and 13.11 on a
compact local copy of a single torso `S.torsoHGraph t` (with vertex IDs compacted to
`0 .. nV - 1` while preserving the original arena edge IDs of `S.torsoHGraph t` in `nLeafEdge`)
and lifting the resulting refinement `St` back into `S`'s arena vertex space for Lemma 8.5
(`sbdReplaceNode`):

* `compactHGraph`: vertex-relabelled hypergraph `G_compact` with the same edge set as `H` and
  incidences mapped via `arenaToLocal`.
* `compactHGraph_iso`: canonical `HGraphIso G_compact H (fun lv => localToArena.getD lv 0) id`.
* `TrivSBDInv`: structural characterization of the star `SBDState` built by `tubrPopulateTriv`,
  and `trivSBDInv_validAdh` proving `St.ValidAdh G_compact` and all initial torso/separation
  properties.
* `liftedSBDState` and `liftedSBDState_validAdh`: mapping `vGlob[0..St.vNext)` and
  `aVert[1..St.adhNext)` back through `localToArena` (and installing a zeroed `gMark` of length
  `S.hg.capV`) yields `ValidAdh (S.torsoHGraph t)` while preserving `nodeNext`, `teNext`, `vNext`,
  `adhSize`, internal separations, and internal torsos up to `HGraphIso`.
-/

@[expose] public section

namespace MinorDecomp

open Finset HGraph

/-! ## Compactified hypergraph `compactHGraph` -/

/-- Relabel the vertices of a hypergraph `H` via `vMap` while keeping the exact same edge IDs. -/
def compactHGraph (H : HGraph ℕ ℕ) (vMap : ℕ → ℕ) : HGraph ℕ ℕ where
  edges := H.edges
  inc := fun e => (H.inc e).image vMap

/-- Bijection data between `0 .. nV - 1` and `H.verts` given by `localToArena` and `vMark`
(where `vMark[av] = lv + 1` for `av ∈ H.verts` and `0` otherwise). -/
structure VertCompaction (H : HGraph ℕ ℕ) (nV : ℕ) (localToArena vMark : List ℕ) : Prop where
  len_l2a : nV ≤ localToArena.length
  l2a_mem : ∀ lv < nV, localToArena.getD lv 0 ∈ H.verts
  l2a_inj : ∀ lv₁ < nV, ∀ lv₂ < nV, localToArena.getD lv₁ 0 = localToArena.getD lv₂ 0 → lv₁ = lv₂
  vMark_mem : ∀ av ∈ H.verts,
    1 ≤ vMark.getD av 0 ∧ vMark.getD av 0 ≤ nV ∧
      localToArena.getD (vMark.getD av 0 - 1) 0 = av
  vMark_out : ∀ av, av ∉ H.verts → vMark.getD av 0 = 0

lemma VertCompaction.a2l_lt {H : HGraph ℕ ℕ} {nV : ℕ} {l2a vm : List ℕ}
    (hc : VertCompaction H nV l2a vm) {av : ℕ} (hav : av ∈ H.verts) :
    vm.getD av 0 - 1 < nV := by
  have := hc.vMark_mem av hav; wr_omega

lemma VertCompaction.a2l_l2a {H : HGraph ℕ ℕ} {nV : ℕ} {l2a vm : List ℕ}
    (hc : VertCompaction H nV l2a vm) {lv : ℕ} (hlv : lv < nV) :
    vm.getD (l2a.getD lv 0) 0 - 1 = lv := by
  have hmem := hc.l2a_mem lv hlv
  have hm := hc.vMark_mem _ hmem
  exact hc.l2a_inj _ (by wr_omega) lv hlv hm.2.2

lemma VertCompaction.card_verts {H : HGraph ℕ ℕ} {nV : ℕ} {l2a vm : List ℕ}
    (hc : VertCompaction H nV l2a vm) : H.verts.card = nV := by
  have heq : H.verts = (Finset.range nV).image (fun lv => l2a.getD lv 0) := by
    ext av
    simp only [mem_image, mem_range]
    constructor
    · intro hav
      have hm := hc.vMark_mem av hav
      exact ⟨vm.getD av 0 - 1, by wr_omega, hm.2.2⟩
    · rintro ⟨lv, hlv, rfl⟩; exact hc.l2a_mem lv hlv
  rw [heq, card_image_of_injOn (fun a ha b hb hab => hc.l2a_inj a (mem_range.mp ha) b (mem_range.mp hb) hab),
    card_range]

lemma VertCompaction.compact_verts {H : HGraph ℕ ℕ} {nV : ℕ} {l2a vm : List ℕ}
    (hc : VertCompaction H nV l2a vm) :
    (compactHGraph H (fun av => vm.getD av 0 - 1)).verts = Finset.range nV := by
  ext lv
  simp only [HGraph.mem_verts, compactHGraph, mem_image, mem_range]
  constructor
  · rintro ⟨e, he, av, hav, rfl⟩
    exact hc.a2l_lt (HGraph.mem_verts.mpr ⟨e, he, hav⟩)
  · intro hlv
    obtain ⟨e, he, hav⟩ := HGraph.mem_verts.mp (hc.l2a_mem lv hlv)
    exact ⟨e, he, l2a.getD lv 0, hav, hc.a2l_l2a hlv⟩

/-- Canonical `HGraphIso` from `compactHGraph H arenaToLocal` to `H`, with `id` on edges. -/
theorem VertCompaction.compactHGraph_iso {H : HGraph ℕ ℕ} {nV : ℕ} {l2a vm : List ℕ}
    (hc : VertCompaction H nV l2a vm) :
    HGraphIso (compactHGraph H (fun av => vm.getD av 0 - 1)) H
      (fun lv => l2a.getD lv 0) id := by
  refine ⟨?_, fun _ _ _ _ h => h, by simp [compactHGraph], ?_⟩
  · intro lv₁ h1 lv₂ h2 hab
    rw [hc.compact_verts] at h1 h2
    exact hc.l2a_inj lv₁ (mem_range.mp h1) lv₂ (mem_range.mp h2) hab
  · intro e he
    simp only [compactHGraph, id_eq]
    ext av
    simp only [mem_image]
    constructor
    · intro hav
      have hm := hc.vMark_mem av (HGraph.mem_verts.mpr ⟨e, he, hav⟩)
      exact ⟨vm.getD av 0 - 1, ⟨av, hav, rfl⟩, hm.2.2⟩
    · rintro ⟨lv, ⟨av', hav', rfl⟩, rfl⟩
      have hm := hc.vMark_mem av' (HGraph.mem_verts.mpr ⟨e, he, hav'⟩)
      rwa [hm.2.2]

/-! ## Trivial star `SBDState` validity -/

/-- Structural description of the compact trivial star `SBDState` built by `tubrPopulateTriv`:
root `0` adjacent to leaves `1 .. d` (`d = edgeIds.length ≥ 3`), tree edges `1 .. d`,
hypergraph arena edges `0 .. d - 1` matching `G_compact` on `edgeIds[0 .. d - 1]`. -/
structure TrivSBDInv (G : HGraph ℕ ℕ) (nV : ℕ) (edgeIds : List ℕ) (St : SBDState) : Prop where
  structV : St.StructValid
  d_ge3 : 3 ≤ edgeIds.length
  edgeIds_nodup : edgeIds.Nodup
  edgeIds_eq : edgeIds.toFinset = G.edges
  G_normal : G.IsNormal
  G_verts_lt : ∀ v ∈ G.verts, v < nV
  nV_le_capVG : nV ≤ St.capVG
  nV_le_capV : nV ≤ St.hg.capV
  nodeNext_eq : St.nodeNext = edgeIds.length + 1
  teNext_eq : St.teNext = edgeIds.length + 1
  vNext_eq : St.vNext = nV
  root_eq : St.root = 0
  nActive_eq : ∀ x < St.capN, St.nActive.getD x 0 = if x ≤ edgeIds.length then 1 else 0
  nIsLeaf_eq : ∀ x ≤ edgeIds.length, St.nIsLeaf.getD x 0 = if x = 0 then 0 else 1
  nLeafEdge_eq : ∀ j < edgeIds.length, St.nLeafEdge.getD (j + 1) 0 = edgeIds.getD j 0
  nDeg_root : St.nDeg.getD 0 0 = edgeIds.length
  nDeg_leaf : ∀ j < edgeIds.length, St.nDeg.getD (j + 1) 0 = 1
  nParEdge_root : St.nParEdge.getD 0 0 = 0
  nParEdge_leaf : ∀ j < edgeIds.length, St.nParEdge.getD (j + 1) 0 = j + 1
  nSize_root : St.nSize.getD 0 0 =
    edgeIds.length + ((List.range edgeIds.length).map fun j => (G.inc (edgeIds.getD j 0)).card).sum
  teActive_eq : ∀ te < St.teNext, St.teActive.getD te 0 = if 1 ≤ te then 1 else 0
  half_root : ∀ j < edgeIds.length,
    let te := j + 1
    St.hNode.getD (2 * te) 0 = 0 ∧ St.hOpp.getD (2 * te) 0 = 2 * te + 1 ∧
    St.hEdge.getD (2 * te) 0 = te ∧ St.hTorsoE.getD (2 * te) 0 = j
  half_leaf : ∀ j < edgeIds.length,
    let te := j + 1
    St.hNode.getD (2 * te + 1) 0 = te ∧ St.hOpp.getD (2 * te + 1) 0 = 2 * te ∧
    St.hEdge.getD (2 * te + 1) 0 = te ∧ St.nEdgeHead.getD te 0 = 2 * te + 1 ∧
    St.hPrev.getD (2 * te + 1) 0 = 0 ∧ St.hNext.getD (2 * te + 1) 0 = 0
  root_dll : ∃ slots : List ℕ,
    ValidDLL (St.nEdgeHead.getD 0 0) St.hPrev St.hNext (2 * St.teNext) slots ∧
    slots.Perm ((List.range edgeIds.length).map fun j => 2 * (j + 1))
  adh_eq : ∀ j < edgeIds.length,
    let te := j + 1
    ∃ slots : List ℕ,
      ValidSLL (St.teAdhHead.getD te 0) St.aNext St.adhNext slots ∧
      slots.length = St.teAdhLen.getD te 0 ∧
      (slots.map fun a => St.aVert.getD a 0).Nodup ∧
      (slots.map fun a => St.aVert.getD a 0).toFinset = G.inc (edgeIds.getD j 0)
  hg_edges : St.hg.toHGraph.edges = Finset.range edgeIds.length
  hg_inc : ∀ j < edgeIds.length, St.hg.toHGraph.inc j = G.inc (edgeIds.getD j 0)
  eToH_eq : ∀ j < edgeIds.length, St.eToH.getD j 0 = 2 * (j + 1)
  vGlob_id : ∀ lv < nV, St.vGlob.getD lv 0 = lv

set_option maxHeartbeats 600000 in
/-- Any state satisfying `TrivSBDInv G nV edgeIds St` is a valid superbranch decomposition of `G`
(`St.ValidAdh G`), with unique internal node `0` whose torso is `G` itself (`HGraphIso`). -/
theorem trivSBDInv_validAdh {G : HGraph ℕ ℕ} {nV : ℕ} {edgeIds : List ℕ} {St : SBDState}
    (hI : TrivSBDInv G nV edgeIds St) :
    St.ValidAdh G ∧
    (∀ x : St.ActiveNode, 2 ≤ St.activeTree.degree x ↔ x.1 = 0) ∧
    (∀ (_hVA : St.ValidAdh G),
      ∀ x y : St.ActiveNode, St.activeTree.Adj x y →
        ¬ (2 ≤ St.activeTree.degree x ∧ 2 ≤ St.activeTree.degree y)) ∧
    HGraphIso (St.torsoHGraph 0) G id (fun j => edgeIds.getD j 0) := by
  classical
  wr_set d := edgeIds.length
  have hcapN : d + 1 ≤ St.capN := hI.nodeNext_eq ▸ hI.structV.nodeNext_le
  have hcapTE : d + 1 ≤ St.capTE := hI.teNext_eq ▸ hI.structV.teNext_le
  have hact_iff : ∀ x : ℕ, (x < St.capN ∧ St.nActive.getD x 0 = 1) ↔ x ≤ d := by
    intro x
    constructor
    · rintro ⟨hx, ha⟩
      rw [hI.nActive_eq x hx] at ha
      by_cases hle : x ≤ d
      · exact hle
      · rw [ite_eq_right hle] at ha; wr_omega
    · intro hle
      have hx : x < St.capN := by wr_omega
      exact ⟨hx, by rw [hI.nActive_eq x hx, ite_eq_left hle]⟩
  have hte_iff : ∀ te : ℕ, St.isActiveTE te ↔ 1 ≤ te ∧ te ≤ d := by
    intro te
    unfold SBDState.isActiveTE
    rw [hI.teNext_eq]
    constructor
    · rintro ⟨h1, h2, _⟩; exact ⟨h1, by wr_omega⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by wr_omega, by rw [hI.teActive_eq te (by rw [hI.teNext_eq]; wr_omega), ite_eq_left h1]⟩
  -- Adjacency in `St.activeTree`: star centered at `0` with leaves `1 .. d`!
  have hadj_iff : ∀ x y : St.ActiveNode,
      St.activeTree.Adj x y ↔ (x.1 = 0 ∧ 1 ≤ y.1) ∨ (1 ≤ x.1 ∧ y.1 = 0) := by
    intro x y
    change St.activeAdj x y ↔ _
    unfold SBDState.activeAdj
    have hx_le : x.1 ≤ d := (hact_iff x.1).mp x.2
    have hy_le : y.1 ≤ d := (hact_iff y.1).mp y.2
    constructor
    · rintro ⟨hne, te, hte, hor⟩
      obtain ⟨h1, h2⟩ := (hte_iff te).mp hte
      have hj : te - 1 < d := by wr_omega
      have hte_eq : te - 1 + 1 = te := by wr_omega
      have hr := hI.half_root (te - 1) hj
      have hl := hI.half_leaf (te - 1) hj
      rw [hte_eq] at hr hl
      rcases hor with ⟨h0, h1'⟩ | ⟨h0, h1'⟩
      · left; exact ⟨h0.symm.trans hr.1, by rw [← h1', hl.1]; wr_omega⟩
      · right; exact ⟨by rw [← h1', hl.1]; wr_omega, h0.symm.trans hr.1⟩
    · rintro (⟨hx0, hy1⟩ | ⟨hx1, hy0⟩)
      · refine ⟨fun h => by have := congrArg Subtype.val h; wr_omega, y.1, (hte_iff y.1).mpr ⟨hy1, hy_le⟩,
          Or.inl ?_⟩
        have hj : y.1 - 1 < d := by wr_omega
        have hyeq : y.1 - 1 + 1 = y.1 := by wr_omega
        have hr := hI.half_root (y.1 - 1) hj
        have hl := hI.half_leaf (y.1 - 1) hj
        rw [hyeq] at hr hl
        exact ⟨hr.1.trans hx0.symm, hl.1⟩
      · refine ⟨fun h => by have := congrArg Subtype.val h; wr_omega, x.1, (hte_iff x.1).mpr ⟨hx1, hx_le⟩,
          Or.inr ?_⟩
        have hj : x.1 - 1 < d := by wr_omega
        have hxeq : x.1 - 1 + 1 = x.1 := by wr_omega
        have hr := hI.half_root (x.1 - 1) hj
        have hl := hI.half_leaf (x.1 - 1) hj
        rw [hxeq] at hr hl
        exact ⟨hr.1.trans hy0.symm, hl.1⟩
  let rootN : St.ActiveNode := ⟨0, by wr_omega, (hact_iff 0).mpr (Nat.zero_le d) |>.2⟩
  -- Degree of `rootN` is `d`, and degree of every leaf `x ≠ rootN` is `1`.
  have hdeg_root : St.activeTree.degree rootN = d := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hbij : St.activeTree.neighborFinset rootN =
        (Finset.range d).image (fun j =>
          if hj : j < d then (⟨j + 1, by wr_omega, ((hact_iff (j + 1)).mpr (by wr_omega)).2⟩ : St.ActiveNode)
          else rootN) := by
      ext y
      simp only [SimpleGraph.mem_neighborFinset, hadj_iff, mem_image, mem_range]
      constructor
      · rintro (⟨_, hy1⟩ | ⟨h0, _⟩)
        · have hyle : y.1 ≤ d := (hact_iff y.1).mp y.2
          refine ⟨y.1 - 1, by wr_omega, ?_⟩
          rw [dite_eq_left (by wr_omega : y.1 - 1 < d)]
          apply Subtype.ext; dsimp; wr_omega
        · change 1 ≤ 0 at h0; wr_omega
      · rintro ⟨j, hj, rfl⟩
        rw [dite_eq_left hj]; left; exact ⟨rfl, Nat.succ_pos j⟩
    rw [hbij, card_image_of_injOn, card_range]
    intro a ha b hb hab
    dsimp only at hab
    rw [Finset.mem_coe, mem_range] at ha hb
    rw [dite_eq_left ha, dite_eq_left hb] at hab
    have := congrArg Subtype.val hab; dsimp at this; wr_omega
  have hdeg_leaf : ∀ x : St.ActiveNode, x.1 ≠ 0 → St.activeTree.degree x = 1 := by
    intro x hx0
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hsing : St.activeTree.neighborFinset x = {rootN} := by
      ext y
      simp only [SimpleGraph.mem_neighborFinset, hadj_iff, mem_singleton]
      constructor
      · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
        · exact (hx0 h1).elim
        · exact Subtype.ext h2
      · rintro rfl; right; exact ⟨by wr_omega, rfl⟩
    rw [hsing, card_singleton]
  have hdeg2_iff : ∀ x : St.ActiveNode, 2 ≤ St.activeTree.degree x ↔ x.1 = 0 := by
    intro x
    by_cases hx0 : x.1 = 0
    · have : x = rootN := Subtype.ext hx0
      rw [this, hdeg_root]; exact ⟨fun _ => rfl, fun _ => by have := hI.d_ge3; wr_omega⟩
    · rw [hdeg_leaf x hx0]; exact ⟨fun h => by wr_omega, fun h => (hx0 h).elim⟩
  -- Star graph is a tree!
  have hisTree : St.activeTree.IsTree := by
    refine ⟨?_, ?_⟩
    · -- Connected: every node connects to `rootN`.
      have : Nonempty St.ActiveNode := ⟨rootN⟩
      refine ⟨fun x y => ?_⟩
      have hxr : St.activeTree.Reachable x rootN := by
        by_cases hx0 : x.1 = 0
        · rw [show x = rootN from Subtype.ext hx0]
        · exact SimpleGraph.Adj.reachable ((hadj_iff x rootN).mpr (Or.inr ⟨by wr_omega, rfl⟩))
      have hyr : St.activeTree.Reachable y rootN := by
        by_cases hy0 : y.1 = 0
        · rw [show y = rootN from Subtype.ext hy0]
        · exact SimpleGraph.Adj.reachable ((hadj_iff y rootN).mpr (Or.inr ⟨by wr_omega, rfl⟩))
      exact hxr.trans hyr.symm
    · -- Acyclic: no cycle in a star (every leaf has degree 1, every walk of length ≥ 3 repeats `rootN`).
      intro v p hp
      cases p with
      | nil => exact hp.ne_nil rfl
      | cons h1 p1 =>
        rename_i u
        cases p1 with
        | nil => exact h1.ne rfl
        | cons h2 p2 =>
          rename_i w
          -- In a star, if `v ~ u ~ w` with `v ≠ w`, then `u = rootN` and `v ≠ rootN`, `w ≠ rootN`.
          have hvw : v ≠ w := by
            have hnodup := hp.support_nodup
            simp only [SimpleGraph.Walk.support_cons, List.tail_cons, List.nodup_cons] at hnodup
            -- `p` is a cycle `v → u → w → ... → v`, so `u :: w :: ...` has `v` only at the end;
            -- actually `hp.isTrail` says the first edge `{v, u}` ≠ second edge `{u, w}`, so `v ≠ w`!
            have hne_e : s(v, u) ≠ s(u, w) := by
              have hnd_e := hp.edges_nodup
              simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons, List.mem_cons] at hnd_e
              exact fun heq => hnd_e.1 (Or.inl heq)
            intro heq; subst heq; exact hne_e (Sym2.eq_swap)
          -- From `v ~ u` and `u ~ w` and `v ≠ w`: `u = rootN` (since leaves only touch `rootN`).
          have hu_root : u = rootN := by
            rcases (hadj_iff v u).mp h1 with ⟨hv0, _⟩ | ⟨_, hu0⟩
            · rcases (hadj_iff u w).mp h2 with ⟨hu0, _⟩ | ⟨_, hw0⟩
              · exact Subtype.ext hu0
              · exact (hvw (Subtype.ext (hv0.trans hw0.symm))).elim
            · exact Subtype.ext hu0
          -- Now `p2 : w → ... → v` has `w ≠ rootN` and `v ≠ rootN` and `w ≠ v`, so `p2` must pass through `rootN = u`!
          have hv_ne : v ≠ rootN := fun h => h1.ne (h.trans hu_root.symm)
          have hw_ne : w ≠ rootN := fun h => h2.ne (hu_root.trans h.symm)
          -- Every step from `w` (a leaf) MUST go to `rootN = u`!
          cases p2 with
          | nil => exact hvw rfl
          | cons h3 p3 =>
            rename_i z
            have hz_root : z = rootN := by
              rcases (hadj_iff w z).mp h3 with ⟨hw0, _⟩ | ⟨_, hz0⟩
              · exact (hw_ne (Subtype.ext hw0)).elim
              · exact Subtype.ext hz0
            -- So `u = rootN = z` appears twice in `p.support.tail = u :: w :: z :: ...`, contradicting `hp.support_nodup`!
            have hnd := hp.support_nodup
            simp only [SimpleGraph.Walk.support_cons, List.tail_cons, List.nodup_cons,
              List.mem_cons] at hnd
            exact hnd.1 (Or.inr (hu_root.trans hz_root.symm ▸ SimpleGraph.Walk.start_mem_support p3))
  -- Compute `St.nodeHalfEdges x` for root `0` and leaves `1 .. d`.
  obtain ⟨rootSlots, hrootDLL, hrootPerm⟩ := hI.root_dll
  have hroot_he : St.nodeHalfEdges 0 = rootSlots :=
    (slotWalk_eq_of_validSLL (hrootDLL.toValidSLL.mono_cap (Nat.mul_le_mul_left 2 hI.structV.teNext_le))
      (le_refl _)).symm
  have hleaf_he : ∀ j < d, St.nodeHalfEdges (j + 1) = [2 * (j + 1) + 1] := fun j hj => by
    have hl := hI.half_leaf j hj
    have hdll : ValidDLL (St.nEdgeHead.getD (j + 1) 0) St.hPrev St.hNext (2 * St.capTE) [2 * (j + 1) + 1] := by
      refine ⟨⟨List.nodup_singleton _, fun x hx => ?_, hl.2.2.2.1, fun i hi => by simp at hi,
        fun _ => hl.2.2.2.2.2⟩, fun _ => hl.2.2.2.2.1, fun i hi => by simp at hi⟩
      rw [List.mem_singleton.mp hx]; wr_omega
    exact (slotWalk_eq_of_validSLL hdll.toValidSLL (le_refl _)).symm
  have hroot_len : rootSlots.length = d := by
    rw [hrootPerm.length_eq, List.length_map, List.length_range]
  -- Compute `St.teAdhSlots te` for every active `te = j + 1`.
  have hadh_slots : ∀ j < d,
      ValidSLL (St.teAdhHead.getD (j + 1) 0) St.aNext St.adhNext (St.teAdhSlots (j + 1)) ∧
      (St.teAdhSlots (j + 1)).length = St.teAdhLen.getD (j + 1) 0 ∧
      ((St.teAdhSlots (j + 1)).map fun a => St.aVert.getD a 0).Nodup ∧
      ((St.teAdhSlots (j + 1)).map fun a => St.aVert.getD a 0).toFinset = G.inc (edgeIds.getD j 0) := by
    intro j hj
    obtain ⟨sl, hsll, hslen, hsnd, hsset⟩ := hI.adh_eq j hj
    have heq : St.teAdhSlots (j + 1) = sl :=
      (slotWalk_eq_of_validSLL (hsll.mono_cap hI.structV.adhNext_le) (le_refl _)).symm
    rw [heq]; exact ⟨hsll, hslen, hsnd, hsset⟩
  -- Build `hV : St.Valid G`!
  have hV : St.Valid G := by
    refine ⟨hI.structV,
      by rw [hI.root_eq, hI.nodeNext_eq]; wr_omega,
      by rw [hI.root_eq]; exact ((hact_iff 0).mpr (Nat.zero_le d)).2,
      fun x hx ha => by rw [hI.nodeNext_eq]; have := (hact_iff x).mp ⟨hx, ha⟩; wr_omega,
      fun x hx => by rw [hI.nActive_eq x hx]; split_ifs <;> simp,
      ?_, ?_, hisTree, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- `te_valid`
      intro te hte
      obtain ⟨h1, h2⟩ := (hte_iff te).mp hte
      have hj : te - 1 < d := by wr_omega
      have hteq : te - 1 + 1 = te := by wr_omega
      have hr := hI.half_root (te - 1) hj
      have hl := hI.half_leaf (te - 1) hj
      rw [hteq] at hr hl
      refine ⟨by rw [hr.1, hI.nodeNext_eq]; wr_omega,
        by rw [hr.1]; exact ((hact_iff 0).mpr (Nat.zero_le d)).2,
        by rw [hl.1, hI.nodeNext_eq]; wr_omega,
        by rw [hl.1]; exact ((hact_iff te).mpr h2).2,
        by rw [hr.1, hl.1]; wr_omega,
        hr.2.1, hl.2.1, hr.2.2.1, hl.2.2.1⟩
    · -- `node_dll`
      intro x hx ha
      have hxle : x ≤ d := (hact_iff x).mp ⟨hx, ha⟩
      by_cases hx0 : x = 0
      · subst hx0
        rw [hroot_he, hroot_len, hI.nDeg_root]
        refine ⟨hrootDLL, rfl, fun h => ?_, fun h₁ h1 h₂ h2 heq => ?_⟩
        · rw [hrootPerm.mem_iff, List.mem_map]
          constructor
          · rintro ⟨j, hj, rfl⟩
            have hj' := List.mem_range.mp hj
            have hr := hI.half_root j hj'
            refine ⟨⟨?_, Or.inl (by rw [hr.2.2.1])⟩, hr.1⟩
            rw [hr.2.2.1]; exact (hte_iff (j + 1)).mpr ⟨by wr_omega, by wr_omega⟩
          · rintro ⟨⟨hte, hor⟩, hnode⟩
            wr_set te := St.hEdge.getD h 0
            obtain ⟨h1, h2⟩ := (hte_iff te).mp hte
            have hj : te - 1 < d := by wr_omega
            have hteq : te - 1 + 1 = te := by wr_omega
            have hl := hI.half_leaf (te - 1) hj
            rw [hteq] at hl
            rcases hor with heq | heq
            · exact ⟨te - 1, List.mem_range.mpr hj, by rw [hteq, heq]⟩
            · rw [heq, hl.1] at hnode; wr_omega
        · rw [hrootPerm.mem_iff, List.mem_map] at h1 h2
          obtain ⟨j₁, hj1, rfl⟩ := h1; obtain ⟨j₂, hj2, rfl⟩ := h2
          have h1' := hI.half_root j₁ (List.mem_range.mp hj1)
          have h2' := hI.half_root j₂ (List.mem_range.mp hj2)
          have hl1 := hI.half_leaf j₁ (List.mem_range.mp hj1)
          have hl2 := hI.half_leaf j₂ (List.mem_range.mp hj2)
          rw [h1'.2.1, h2'.2.1, hl1.1, hl2.1] at heq
          rw [heq]
      · have hj : x - 1 < d := by wr_omega
        have hxeq : x - 1 + 1 = x := by wr_omega
        have hl := hI.half_leaf (x - 1) hj
        have hhe := hleaf_he (x - 1) hj
        have hd1 := hI.nDeg_leaf (x - 1) hj
        rw [hxeq] at hl hhe hd1
        rw [hhe, hd1]
        refine ⟨⟨⟨List.nodup_singleton _, fun z hz => ?_, hl.2.2.2.1,
            fun _ hi => by simp at hi, fun _ => hl.2.2.2.2.2⟩,
            fun _ => hl.2.2.2.2.1, fun _ hi => by simp at hi⟩,
          rfl, fun h => ?_, fun h₁ h1 h₂ h2 _ => by
            rw [List.mem_singleton.mp h1, List.mem_singleton.mp h2]⟩
        · rw [List.mem_singleton.mp hz, hI.teNext_eq]; wr_omega
        · rw [List.mem_singleton]
          constructor
          · rintro rfl
            refine ⟨⟨?_, Or.inr (by rw [hl.2.2.1])⟩, hl.1⟩
            rw [hl.2.2.1]; exact (hte_iff x).mpr ⟨by wr_omega, hxle⟩
          · rintro ⟨⟨hte, hor⟩, hnode⟩
            wr_set te := St.hEdge.getD h 0
            obtain ⟨h1, h2⟩ := (hte_iff te).mp hte
            have hj' : te - 1 < d := by wr_omega
            have hteq : te - 1 + 1 = te := by wr_omega
            have hr' := hI.half_root (te - 1) hj'
            have hl' := hI.half_leaf (te - 1) hj'
            rw [hteq] at hr' hl'
            rcases hor with heq | heq
            · rw [heq, hr'.1] at hnode; wr_omega
            · rw [heq, hl'.1] at hnode; rw [heq, hnode]
    · -- `leaf_flag`
      intro x
      have hxle := (hact_iff x.1).mp x.2
      rw [hI.nIsLeaf_eq x.1 hxle]
      by_cases hx0 : x.1 = 0
      · rw [ite_eq_left hx0]
        have hd : St.activeTree.degree x = d := by rw [show x = rootN from Subtype.ext hx0, hdeg_root]
        have := hI.d_ge3
        exact ⟨by wr_omega, Or.inl rfl⟩
      · rw [ite_eq_right hx0, hdeg_leaf x hx0]
        exact ⟨by simp, Or.inr rfl⟩
    · -- `supercubic`
      intro x
      by_cases hx0 : x.1 = 0
      · right; rw [show x = rootN from Subtype.ext hx0, hdeg_root]; exact hI.d_ge3
      · left; rw [hdeg_leaf x hx0]
    · -- `leaf_mem`
      intro x hx
      have hx0 : x.1 ≠ 0 := fun h => by
        have : St.activeTree.degree x = d := by rw [show x = rootN from Subtype.ext h, hdeg_root]
        have := hI.d_ge3; wr_omega
      have hxle := (hact_iff x.1).mp x.2
      have hj : x.1 - 1 < d := by wr_omega
      have hxeq : x.1 - 1 + 1 = x.1 := by wr_omega
      have hle := hI.nLeafEdge_eq (x.1 - 1) hj
      rw [hxeq] at hle; rw [hle, ← hI.edgeIds_eq, List.mem_toFinset, List.getD_eq_getElem _ _ hj]
      exact List.getElem_mem hj
    · -- `leaf_inj`
      intro x y hx hy heq
      have hx0 : x.1 ≠ 0 := fun h => by
        have : St.activeTree.degree x = d := by rw [show x = rootN from Subtype.ext h, hdeg_root]
        have := hI.d_ge3; wr_omega
      have hy0 : y.1 ≠ 0 := fun h => by
        have : St.activeTree.degree y = d := by rw [show y = rootN from Subtype.ext h, hdeg_root]
        have := hI.d_ge3; wr_omega
      have hxle := (hact_iff x.1).mp x.2
      have hyle := (hact_iff y.1).mp y.2
      have hxj : x.1 - 1 < d := by wr_omega
      have hyj : y.1 - 1 < d := by wr_omega
      have hxe := hI.nLeafEdge_eq (x.1 - 1) hxj; rw [show x.1 - 1 + 1 = x.1 by wr_omega] at hxe
      have hye := hI.nLeafEdge_eq (y.1 - 1) hyj; rw [show y.1 - 1 + 1 = y.1 by wr_omega] at hye
      rw [hxe, hye, List.getD_eq_getElem _ _ hxj, List.getD_eq_getElem _ _ hyj] at heq
      have hidx := (List.Nodup.getElem_inj_iff hI.edgeIds_nodup).mp heq
      exact Subtype.ext (by wr_omega)
    · -- `leaf_surj`
      intro e he
      rw [← hI.edgeIds_eq, List.mem_toFinset] at he
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
      let x : St.ActiveNode := ⟨j + 1, by wr_omega, ((hact_iff (j + 1)).mpr (by wr_omega)).2⟩
      refine ⟨x, by rw [hdeg_leaf x (by simp [x])], ?_⟩
      change St.nLeafEdge.getD (j + 1) 0 = edgeIds[j]'hj
      rw [hI.nLeafEdge_eq j hj, List.getD_eq_getElem _ _ hj]
    · -- `par_root`
      rw [hI.root_eq]; exact hI.nParEdge_root
    · -- `par_nonroot`
      intro x hx
      rw [hI.root_eq] at hx
      have hxle := (hact_iff x.1).mp x.2
      have hj : x.1 - 1 < d := by wr_omega
      have hxeq : x.1 - 1 + 1 = x.1 := by wr_omega
      have hp := hI.nParEdge_leaf (x.1 - 1) hj; rw [hxeq] at hp
      have hr := hI.half_root (x.1 - 1) hj; rw [hxeq] at hr
      have hl := hI.half_leaf (x.1 - 1) hj; rw [hxeq] at hl
      rw [hp]
      refine ⟨(hte_iff x.1).mpr ⟨by wr_omega, hxle⟩, rootN,
        (hadj_iff x rootN).mpr (Or.inr ⟨by wr_omega, rfl⟩), Or.inr ⟨hr.1, hl.1⟩, ?_⟩
      convert adj_mem_treeBranch hisTree ((hadj_iff x rootN).mpr (Or.inr ⟨by wr_omega, rfl⟩)) using 1
      exact Subtype.ext hI.root_eq
    · -- `adh_sll`
      intro te hte
      obtain ⟨h1, h2⟩ := (hte_iff te).mp hte
      have hj : te - 1 < d := by wr_omega
      have hteq : te - 1 + 1 = te := by wr_omega
      obtain ⟨hsll, hslen, hsnd, hsset⟩ := hadh_slots (te - 1) hj
      rw [hteq] at hsll hslen hsnd hsset
      refine ⟨hsll, hslen, hsnd, fun a ha => ?_⟩
      have hav : St.aVert.getD a 0 ∈ G.inc (edgeIds.getD (te - 1) 0) := by
        rw [← hsset, List.mem_toFinset]; exact List.mem_map_of_mem ha
      have heG : edgeIds.getD (te - 1) 0 ∈ G.edges := by
        rw [← hI.edgeIds_eq, List.mem_toFinset, List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
      exact lt_of_lt_of_le (hI.G_verts_lt _ (HGraph.mem_verts.mpr ⟨_, heG, hav⟩)) hI.nV_le_capVG
    · -- `arena_edge_of_half`
      intro x hx h hh
      have hx0 : x.1 = 0 := (hdeg2_iff x).mp hx
      rw [hx0, hroot_he, hrootPerm.mem_iff, List.mem_map] at hh
      obtain ⟨j, hj, rfl⟩ := hh
      have hj' := List.mem_range.mp hj
      have hr := hI.half_root j hj'
      obtain ⟨_, _, _, hsset⟩ := hadh_slots j hj'
      rw [hr.2.2.2, hr.2.2.1]
      refine ⟨by rw [hI.hg_edges]; exact mem_range.mpr hj', hI.eToH_eq j hj', ?_⟩
      rw [hI.hg_inc j hj', hsset]
      ext v
      simp only [mem_image]
      constructor
      · rintro ⟨lv, hlv, rfl⟩
        have heG : edgeIds.getD j 0 ∈ G.edges := by
          rw [← hI.edgeIds_eq, List.mem_toFinset, List.getD_eq_getElem _ _ hj']; exact List.getElem_mem hj'
        rwa [hI.vGlob_id lv (hI.G_verts_lt lv (HGraph.mem_verts.mpr ⟨_, heG, hlv⟩))]
      · intro hv
        have heG : edgeIds.getD j 0 ∈ G.edges := by
          rw [← hI.edgeIds_eq, List.mem_toFinset, List.getD_eq_getElem _ _ hj']; exact List.getElem_mem hj'
        exact ⟨v, hv, hI.vGlob_id v (hI.G_verts_lt v (HGraph.mem_verts.mpr ⟨_, heG, hv⟩))⟩
    · -- `arena_edges_cover`
      intro he hhe
      rw [hI.hg_edges, mem_range] at hhe
      have hr := hI.half_root he hhe
      refine ⟨rootN, (hdeg2_iff rootN).mpr rfl, ?_, ?_⟩
      · rw [hI.eToH_eq he hhe]; change 2 * (he + 1) ∈ St.nodeHalfEdges 0
        rw [hroot_he, hrootPerm.mem_iff]; exact List.mem_map_of_mem (List.mem_range.mpr hhe)
      · rw [hI.eToH_eq he hhe]; exact hr.2.2.2
    · -- `arena_verts_lt`
      intro he hhe lv hlv
      rw [hI.hg_edges, mem_range] at hhe
      rw [hI.hg_inc he hhe] at hlv
      have heG : edgeIds.getD he 0 ∈ G.edges := by
        rw [← hI.edgeIds_eq, List.mem_toFinset, List.getD_eq_getElem _ _ hhe]; exact List.getElem_mem hhe
      have hlv_lt : lv < nV := hI.G_verts_lt lv (HGraph.mem_verts.mpr ⟨_, heG, hlv⟩)
      exact ⟨by rw [hI.vNext_eq]; exact hlv_lt,
        by rw [hI.vGlob_id lv hlv_lt]; exact lt_of_lt_of_le hlv_lt hI.nV_le_capVG⟩
    · -- `arena_verts_disj`
      intro x y hne hx hy
      exact (hne (Subtype.ext (((hdeg2_iff x).mp hx).trans ((hdeg2_iff y).mp hy).symm))).elim
    · -- `arena_vGlob_inj`
      intro x hx lv₁ h1 lv₂ h2 heq
      have hlt1 : lv₁ < nV := by
        obtain ⟨he, hhe, hlv⟩ := HGraph.mem_edgeVerts.mp h1
        have hhe' : he < d := by
          rw [SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map] at hhe
          obtain ⟨h, hh, rfl⟩ := hhe
          rw [(hdeg2_iff x).mp hx, hroot_he, hrootPerm.mem_iff, List.mem_map] at hh
          obtain ⟨j, hj, rfl⟩ := hh
          rw [(hI.half_root j (List.mem_range.mp hj)).2.2.2]; exact List.mem_range.mp hj
        rw [hI.hg_inc he hhe'] at hlv
        have heG : edgeIds.getD he 0 ∈ G.edges := by
          rw [← hI.edgeIds_eq, List.mem_toFinset, List.getD_eq_getElem _ _ hhe']; exact List.getElem_mem hhe'
        exact hI.G_verts_lt lv₁ (HGraph.mem_verts.mpr ⟨_, heG, hlv⟩)
      have hlt2 : lv₂ < nV := by
        obtain ⟨he, hhe, hlv⟩ := HGraph.mem_edgeVerts.mp h2
        have hhe' : he < d := by
          rw [SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map] at hhe
          obtain ⟨h, hh, rfl⟩ := hhe
          rw [(hdeg2_iff x).mp hx, hroot_he, hrootPerm.mem_iff, List.mem_map] at hh
          obtain ⟨j, hj, rfl⟩ := hh
          rw [(hI.half_root j (List.mem_range.mp hj)).2.2.2]; exact List.mem_range.mp hj
        rw [hI.hg_inc he hhe'] at hlv
        have heG : edgeIds.getD he 0 ∈ G.edges := by
          rw [← hI.edgeIds_eq, List.mem_toFinset, List.getD_eq_getElem _ _ hhe']; exact List.getElem_mem hhe'
        exact hI.G_verts_lt lv₂ (HGraph.mem_verts.mpr ⟨_, heG, hlv⟩)
      rwa [hI.vGlob_id lv₁ hlt1, hI.vGlob_id lv₂ hlt2] at heq
    · -- `node_size_eq`
      intro x hx
      rw [(hdeg2_iff x).mp hx, hI.nSize_root, hI.nDeg_root, hroot_he]
      congr 1
      have hsum_perm := (hrootPerm.map (fun h => St.teAdhLen.getD (St.hEdge.getD h 0) 0)).sum_eq
      rw [hsum_perm, List.map_map]
      congr 1
      apply List.map_congr_left
      intro j hj
      have hj' := List.mem_range.mp hj
      dsimp only [Function.comp_def]
      rw [(hI.half_root j hj').2.2.1]
      obtain ⟨_, hslen, hsnd, hsset⟩ := hadh_slots j hj'
      rw [← hsset, List.toFinset_card_of_nodup hsnd, List.length_map, hslen]
  -- Prove `ValidAdh G St` (using `G.IsNormal` so `bd {e} = G.inc e`)!
  have hVA : St.ValidAdh G := by
    refine ⟨hV, fun te hte => ?_⟩
    obtain ⟨h1, h2⟩ := (hte_iff te).mp hte
    have hj : te - 1 < d := by wr_omega
    have hteq : te - 1 + 1 = te := by wr_omega
    have hr := hI.half_root (te - 1) hj; rw [hteq] at hr
    have hl := hI.half_leaf (te - 1) hj; rw [hteq] at hl
    obtain ⟨_, _, _, hsset⟩ := hadh_slots (te - 1) hj; rw [hteq] at hsset
    rw [hsset]
    let uN : St.ActiveNode :=
      ⟨St.hNode.getD (2 * te) 0, lt_of_lt_of_le (hV.te_valid te hte).1 hV.nodeNext_le, (hV.te_valid te hte).2.1⟩
    let vN : St.ActiveNode :=
      ⟨St.hNode.getD (2 * te + 1) 0, lt_of_lt_of_le (hV.te_valid te hte).2.2.1 hV.nodeNext_le,
        (hV.te_valid te hte).2.2.2.1⟩
    have hu_eq : uN = rootN := Subtype.ext hr.1
    have hv_val : vN.1 = te := hl.1
    have hv_lf : hV.toSBD.tree.degree vN ≤ 1 := by
      change St.activeTree.degree vN ≤ 1; rw [hdeg_leaf vN (by wr_omega)]
    have huv : hV.toSBD.tree.Adj uN vN := (hadj_iff uN vN).mpr (Or.inl ⟨hr.1, by wr_omega⟩)
    have hlv_eq : hV.toSBD.leafVal vN hv_lf = edgeIds.getD (te - 1) 0 := by
      change St.nLeafEdge.getD vN.1 0 = edgeIds.getD (te - 1) 0
      rw [hv_val]; have := hI.nLeafEdge_eq (te - 1) hj; rwa [hteq] at this
    have heG : edgeIds.getD (te - 1) 0 ∈ G.edges := by
      rw [← hI.edgeIds_eq, List.mem_toFinset, List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
    have hadh_v : hV.toSBD.adh uN vN = G.inc (edgeIds.getD (te - 1) 0) := by
      rw [hV.toSBD.adh_symm huv.symm]
      unfold SuperbranchDecomp.adh
      rw [hV.toSBD.edgeSide_leaf hv_lf huv.symm, hlv_eq]
      exact hI.G_normal.bd_singleton heG
    exact hadh_v.symm
  -- Finally, `HGraphIso (St.torsoHGraph 0) G id (fun j => edgeIds.getD j 0)`!
  have htorso0_edges : (St.torsoHGraph 0).edges = Finset.range d := by
    ext j
    simp only [SBDState.torsoHGraph, SBDState.torsoEdgeSet, hroot_he, List.mem_toFinset,
      List.mem_map, mem_range]
    constructor
    · rintro ⟨h, hh, rfl⟩
      rw [hrootPerm.mem_iff, List.mem_map] at hh
      obtain ⟨j', hj', rfl⟩ := hh
      rw [(hI.half_root j' (List.mem_range.mp hj')).2.2.2]
      exact List.mem_range.mp hj'
    · intro hj
      refine ⟨2 * (j + 1), hrootPerm.mem_iff.mpr (List.mem_map_of_mem (List.mem_range.mpr hj)),
        (hI.half_root j hj).2.2.2⟩
  refine ⟨hVA, hdeg2_iff, fun _ x y hxy ⟨hx, hy⟩ => ?_, ?_⟩
  · have hx0 := (hdeg2_iff x).mp hx
    have hy0 := (hdeg2_iff y).mp hy
    exact hxy.ne (Subtype.ext (hx0.trans hy0.symm))
  · refine ⟨fun _ _ _ _ h => h, ?_, ?_, ?_⟩
    · intro j₁ h1 j₂ h2 heq
      rw [Finset.mem_coe, htorso0_edges, mem_range] at h1 h2
      dsimp only at heq
      rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at heq
      exact (List.Nodup.getElem_inj_iff hI.edgeIds_nodup).mp heq
    · rw [htorso0_edges, ← hI.edgeIds_eq]
      ext e
      simp only [List.mem_toFinset, mem_image, mem_range]
      constructor
      · intro he
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
        exact ⟨j, hj, List.getD_eq_getElem _ _ hj⟩
      · rintro ⟨j, hj, rfl⟩
        rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
    · intro j hj
      rw [htorso0_edges, mem_range] at hj
      simp only [Finset.image_id]
      rw [St.torsoHGraph_inc_of_mem (by change j ∈ (St.torsoHGraph 0).edges; rw [htorso0_edges, mem_range]; exact hj)]
      exact (hI.hg_inc j hj).symm

/-! ## Vertex lifting (`liftedSBDState`) for Lemma 8.5 (`sbdReplaceNode`) -/

/-- Pure state obtained from `St` by mapping `vGlob[0..St.vNext)` and `aVert[1..St.adhNext)`
through `localToArena` and installing an all-zero `gMark` of length `capVG'`. -/
def liftedSBDState (St : SBDState) (l2a : List ℕ) (capVG' : ℕ) : SBDState :=
  { St with
    capVG := capVG'
    vGlob := (List.range St.hg.capV).map fun i =>
      if i < St.vNext then l2a.getD (St.vGlob.getD i 0) 0 else St.vGlob.getD i 0
    aVert := (List.range St.capA).map fun i =>
      if 1 ≤ i ∧ i < St.adhNext then l2a.getD (St.aVert.getD i 0) 0 else St.aVert.getD i 0
    gMark := List.replicate capVG' 0 }

lemma liftedSBDState_vGlob {St : SBDState} {l2a : List ℕ} {capVG' i : ℕ}
    (hi : i < St.vNext) (hcap : St.vNext ≤ St.hg.capV) :
    (liftedSBDState St l2a capVG').vGlob.getD i 0 = l2a.getD (St.vGlob.getD i 0) 0 := by
  unfold liftedSBDState
  rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_map, List.getElem_range]
  simp [hi]

lemma liftedSBDState_aVert {St : SBDState} {l2a : List ℕ} {capVG' s : ℕ}
    (h1 : 1 ≤ s) (hs : s < St.adhNext) (hcap : St.adhNext ≤ St.capA) :
    (liftedSBDState St l2a capVG').aVert.getD s 0 = l2a.getD (St.aVert.getD s 0) 0 := by
  unfold liftedSBDState
  rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_map, List.getElem_range]
  simp [h1, hs]

set_option maxHeartbeats 600000 in
/-- Lifting a valid compact refinement `St` of `compactHGraph H arenaToLocal` back through
`localToArena` yields a valid refinement `St' = liftedSBDState St l2a capVG'` of `H`, preserving
all tree structure, `edgeSide`s, `adhSize`, internal separation well-linkedness, and internal
torsos up to `HGraphIso`. -/
theorem liftedSBDState_validAdh {H : HGraph ℕ ℕ} {nV capVG' : ℕ} {l2a vm : List ℕ} {St : SBDState}
    (hc : VertCompaction H nV l2a vm)
    (hVA : St.ValidAdh (compactHGraph H (fun av => vm.getD av 0 - 1)))
    (hH_lt : ∀ av ∈ H.verts, av < capVG')
    (hvG_lt : ∀ lv < St.vNext, St.vGlob.getD lv 0 < nV) :
    let St' := liftedSBDState St l2a capVG'
    St'.ValidAdh H ∧
    (∀ lv < St'.vNext, St'.vGlob.getD lv 0 < capVG') ∧
    (∀ hVA' : St'.ValidAdh H,
      hVA'.valid.toSBD.adhSize = hVA.valid.toSBD.adhSize ∧
      (∀ x y : St'.ActiveNode, St'.activeTree.Adj x y →
        hVA'.valid.toSBD.edgeSide x y = hVA.valid.toSBD.edgeSide x y ∧
        (hVA'.valid.toSBD.adh x y).card = (hVA.valid.toSBD.adh x y).card ∧
        (H.IsDoublyWellLinked (hVA'.valid.toSBD.edgeSide x y) ↔
          (compactHGraph H (fun av => vm.getD av 0 - 1)).IsDoublyWellLinked
            (hVA.valid.toSBD.edgeSide x y))) ∧
      (∀ z : St'.ActiveNode, 2 ≤ St'.activeTree.degree z →
        HGraphIso (hVA.valid.toSBD.torso z) (hVA'.valid.toSBD.torso z)
          (fun lv => l2a.getD lv 0) id)) := by
  classical
  wr_set Gc := compactHGraph H (fun av => vm.getD av 0 - 1)
  wr_set St' := liftedSBDState St l2a capVG'
  let hV := hVA.valid
  have hiso : HGraphIso Gc H (fun lv => l2a.getD lv 0) id := hc.compactHGraph_iso
  -- Structural invariants of `St'` are identical to `St`, except `vGlob`, `aVert`, `capVG`, `gMark`.
  have hSV' : St'.StructValid := by
    refine ⟨hV.len_nActive, hV.len_nIsLeaf, hV.len_nLeafEdge,
      hV.len_nDeg, hV.len_nSize, hV.len_nParEdge, hV.len_nEdgeHead,
      hV.len_teActive, hV.len_teAdhHead, hV.len_teAdhLen,
      hV.len_hNode, hV.len_hOpp, hV.len_hEdge, hV.len_hPrev,
      hV.len_hNext, hV.len_hTorsoE,
      by simp [St', liftedSBDState], hV.len_aNext,
      by simp [St', liftedSBDState], hV.len_eToH, by simp [St', liftedSBDState],
      hV.nodeNext_le, hV.teNext_pos, hV.teNext_le,
      hV.adhNext_pos, hV.adhNext_le, hV.vNext_le,
      hV.hg_valid, rfl⟩
  -- Every adhesion slot `a ∈ St.teAdhSlots te` holds a value `< nV` (in `Gc.verts = range nV`).
  have haVert_lt : ∀ te (hte : St.isActiveTE te), ∀ a ∈ St.teAdhSlots te,
      St.aVert.getD a 0 < nV := by
    intro te hte a ha
    have hadh := hVA.adh_eq te hte
    have hmem : St.aVert.getD a 0 ∈ hV.toSBD.adh
        ⟨St.hNode.getD (2 * te) 0, lt_of_lt_of_le (hV.te_valid te hte).1 hV.nodeNext_le, (hV.te_valid te hte).2.1⟩
        ⟨St.hNode.getD (2 * te + 1) 0, lt_of_lt_of_le (hV.te_valid te hte).2.2.1 hV.nodeNext_le,
          (hV.te_valid te hte).2.2.2.1⟩ := by
      rw [← hadh, List.mem_toFinset]; exact List.mem_map_of_mem ha
    have hvGc : St.aVert.getD a 0 ∈ Gc.verts := by
      obtain ⟨⟨e, _, heG, hve⟩, _⟩ := HGraph.mem_bd.mp hmem
      exact HGraph.mem_verts.mpr ⟨e, heG, hve⟩
    rw [hc.compact_verts, mem_range] at hvGc; exact hvGc
  -- `St'.ActiveNode` and `St'.activeTree` are DEFINITIONALLY identical to `St.ActiveNode` and `St.activeTree`!
  have hV' : St'.Valid H := by
    refine ⟨hSV', hV.root_lt, hV.root_active, hV.active_lt, hV.active_bin,
      hV.te_valid, hV.node_dll, hV.isTree, hV.leaf_flag, hV.supercubic,
      hV.leaf_mem, hV.leaf_inj, hV.leaf_surj, hV.par_root, hV.par_nonroot,
      ?_, ?_, hV.arena_edges_cover, ?_, hV.arena_verts_disj, ?_, hV.node_size_eq⟩
    · -- `adh_sll`
      intro te hte
      obtain ⟨hsll, hslen, hsnd, _⟩ := hV.adh_sll te hte
      have hmap_eq : (St'.teAdhSlots te).map (fun a => St'.aVert.getD a 0) =
          ((St.teAdhSlots te).map (fun a => St.aVert.getD a 0)).map (fun lv => l2a.getD lv 0) := by
        rw [List.map_map]
        apply List.map_congr_left
        intro a ha
        have hb := hsll.bounds a ha
        exact liftedSBDState_aVert hb.1 hb.2 hV.adhNext_le
      refine ⟨hsll, hslen, ?_, fun a ha => ?_⟩
      · rw [hmap_eq]
        exact hsnd.map_on fun lv₁ h1 lv₂ h2 hab => by
          obtain ⟨a₁, ha1, rfl⟩ := List.mem_map.mp h1
          obtain ⟨a₂, ha2, rfl⟩ := List.mem_map.mp h2
          exact hc.l2a_inj _ (haVert_lt te hte a₁ ha1) _ (haVert_lt te hte a₂ ha2) hab
      · have hb := hsll.bounds a ha
        rw [liftedSBDState_aVert hb.1 hb.2 hV.adhNext_le]
        exact hH_lt _ (hc.l2a_mem _ (haVert_lt te hte a ha))
    · -- `arena_edge_of_half`
      intro x hx h hh
      obtain ⟨he_mem, he2h, himg⟩ := hV.arena_edge_of_half x hx h hh
      refine ⟨he_mem, he2h, ?_⟩
      have hte : St.isActiveTE (St.hEdge.getD h 0) :=
        (((hV.node_dll x.1 x.2.1 x.2.2).2.2.1 h).mp hh).1.1
      obtain ⟨hsll, _, _, _⟩ := hV.adh_sll _ hte
      have hlhs : (St'.hg.toHGraph.inc (St'.hTorsoE.getD h 0)).image (fun lv => St'.vGlob.getD lv 0) =
          ((St.hg.toHGraph.inc (St.hTorsoE.getD h 0)).image (fun lv => St.vGlob.getD lv 0)).image
            (fun lv => l2a.getD lv 0) := by
        rw [Finset.image_image]
        refine Finset.image_congr fun lv hlv => ?_
        have hlt := (hV.arena_verts_lt _ he_mem lv hlv).1
        exact liftedSBDState_vGlob hlt hV.vNext_le
      have hrhs : ((St'.teAdhSlots (St'.hEdge.getD h 0)).map (fun a => St'.aVert.getD a 0)).toFinset =
          (((St.teAdhSlots (St.hEdge.getD h 0)).map (fun a => St.aVert.getD a 0)).toFinset).image
            (fun lv => l2a.getD lv 0) := by
        ext v; simp only [List.mem_toFinset, List.mem_map, mem_image]
        constructor
        · rintro ⟨a, ha, rfl⟩
          have hb := hsll.bounds a ha
          exact ⟨St.aVert.getD a 0, ⟨a, ha, rfl⟩, (liftedSBDState_aVert hb.1 hb.2 hV.adhNext_le).symm⟩
        · rintro ⟨lv, ⟨a, ha, rfl⟩, rfl⟩
          have hb := hsll.bounds a ha
          exact ⟨a, ha, liftedSBDState_aVert hb.1 hb.2 hV.adhNext_le⟩
      rw [hlhs, hrhs, himg]
    · -- `arena_verts_lt`
      intro he hhe lv hlv
      have hlt := (hV.arena_verts_lt he hhe lv hlv).1
      refine ⟨hlt, ?_⟩
      rw [liftedSBDState_vGlob hlt hV.vNext_le]
      exact hH_lt _ (hc.l2a_mem _ (hvG_lt lv hlt))
    · -- `arena_vGlob_inj`
      intro x hx lv₁ h1 lv₂ h2 heq
      have hlt1 : lv₁ < St.vNext := by
        obtain ⟨he, hhe, hlv⟩ := HGraph.mem_edgeVerts.mp h1
        obtain ⟨h, hh, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hhe)
        exact (hV.arena_verts_lt _ (hV.arena_edge_of_half x hx h hh).1 lv₁ hlv).1
      have hlt2 : lv₂ < St.vNext := by
        obtain ⟨he, hhe, hlv⟩ := HGraph.mem_edgeVerts.mp h2
        obtain ⟨h, hh, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hhe)
        exact (hV.arena_verts_lt _ (hV.arena_edge_of_half x hx h hh).1 lv₂ hlv).1
      rw [liftedSBDState_vGlob hlt1 hV.vNext_le, liftedSBDState_vGlob hlt2 hV.vNext_le] at heq
      have hvg_eq := hc.l2a_inj _ (hvG_lt lv₁ hlt1) _ (hvG_lt lv₂ hlt2) heq
      exact hV.arena_vGlob_inj x hx lv₁ h1 lv₂ h2 hvg_eq
  -- `edgeSide` is literally EQUAL in `hV'.toSBD` and `hV.toSBD`, and `adh` is mapped by `l2a`!
  have hside_eq : ∀ x y : St'.ActiveNode,
      hV'.toSBD.edgeSide x y = hV.toSBD.edgeSide x y := fun x y => by
    ext e
    refine (hV'.toSBD.mem_edgeSide (s := x) (t := y)).trans ?_
    refine Iff.trans ?_ (hV.toSBD.mem_edgeSide (s := x) (t := y)).symm
    rfl
  have hadh_img : ∀ x y : St'.ActiveNode,
      hV'.toSBD.adh x y = (hV.toSBD.adh x y).image (fun lv => l2a.getD lv 0) := fun x y => by
    unfold SuperbranchDecomp.adh
    rw [hside_eq x y]
    have hbd := hiso.bd_eq (hV.toSBD.edgeSide_subset x y)
    simpa only [Finset.image_id] using hbd
  have hVA' : St'.ValidAdh H := by
    refine ⟨hV', fun te hte => ?_⟩
    obtain ⟨hsll, _, _, _⟩ := hV.adh_sll te hte
    have hmap : ((St'.teAdhSlots te).map (fun a => St'.aVert.getD a 0)).toFinset =
        (((St.teAdhSlots te).map (fun a => St.aVert.getD a 0)).toFinset).image
          (fun lv => l2a.getD lv 0) := by
      ext v; simp only [List.mem_toFinset, List.mem_map, mem_image]
      constructor
      · rintro ⟨a, ha, rfl⟩
        have hb := hsll.bounds a ha
        exact ⟨St.aVert.getD a 0, ⟨a, ha, rfl⟩, (liftedSBDState_aVert hb.1 hb.2 hV.adhNext_le).symm⟩
      · rintro ⟨lv, ⟨a, ha, rfl⟩, rfl⟩
        have hb := hsll.bounds a ha
        exact ⟨a, ha, liftedSBDState_aVert hb.1 hb.2 hV.adhNext_le⟩
    exact (hmap.trans (congrArg (Finset.image (fun lv => l2a.getD lv 0)) (hVA.adh_eq te hte))).trans
      (hadh_img _ _).symm
  refine ⟨hVA', fun lv hlv => ?_, fun hVA'' => ?_⟩
  · have hlv' : lv < St.vNext := hlv
    rw [liftedSBDState_vGlob (St := St) (l2a := l2a) (capVG' := capVG') hlv' hV.vNext_le]
    exact hH_lt _ (hc.l2a_mem _ (hvG_lt lv hlv'))
  · have hEq : hVA''.valid = hV' := Subsingleton.elim _ _
    rw [hEq]
    have hcard_adh : ∀ x y : St'.ActiveNode,
        (hV'.toSBD.adh x y).card = (hV.toSBD.adh x y).card := fun x y => by
      rw [hadh_img x y, card_image_of_injOn]
      intro a ha b hb hab
      have ha' : a ∈ Gc.verts := by
        obtain ⟨⟨e, _, heG, hve⟩, _⟩ := HGraph.mem_bd.mp ha
        exact HGraph.mem_verts.mpr ⟨e, heG, hve⟩
      have hb' : b ∈ Gc.verts := by
        obtain ⟨⟨e, _, heG, hve⟩, _⟩ := HGraph.mem_bd.mp hb
        exact HGraph.mem_verts.mpr ⟨e, heG, hve⟩
      rw [hc.compact_verts, mem_range] at ha' hb'
      exact hc.l2a_inj a ha' b hb' hab
    refine ⟨?_, fun x y _ => ?_, fun z _ => ?_⟩
    · unfold SuperbranchDecomp.adhSize
      congr 1; ext p
      have hc := hcard_adh p.1 p.2
      change (if St.activeTree.Adj p.1 p.2 then (hV'.toSBD.adh p.1 p.2).card else 0) =
        if St.activeTree.Adj p.1 p.2 then (hV.toSBD.adh p.1 p.2).card else 0
      rw [hc]
    · refine ⟨hside_eq x y, hcard_adh x y, ?_⟩
      rw [hside_eq x y]
      have hsub := hV.toSBD.edgeSide_subset x y
      have hwl1 := hiso.isWellLinked_iff hsub
      have hwl2 := hiso.isWellLinked_iff (Gc.compl_subset (hV.toSBD.edgeSide x y))
      have hcc := hiso.compl_eq hsub
      simp only [Finset.image_id] at hwl1 hwl2 hcc
      exact ⟨fun ⟨h1, h2⟩ => ⟨hwl1.mp h1, hwl2.mp (hcc ▸ h2)⟩,
        fun ⟨h1, h2⟩ => ⟨hwl1.mpr h1, hcc.symm ▸ hwl2.mpr h2⟩⟩
    · refine ⟨?_, fun _ _ _ _ h => h, ?_, fun y _ => hadh_img y z⟩
      · intro a ha b hb hab
        have ha' : a ∈ Gc.verts := by
          obtain ⟨y, _, hy⟩ := HGraph.mem_verts.mp ha
          obtain ⟨⟨e, _, heG, hve⟩, _⟩ := HGraph.mem_bd.mp hy
          exact HGraph.mem_verts.mpr ⟨e, heG, hve⟩
        have hb' : b ∈ Gc.verts := by
          obtain ⟨y, _, hy⟩ := HGraph.mem_verts.mp hb
          obtain ⟨⟨e, _, heG, hve⟩, _⟩ := HGraph.mem_bd.mp hy
          exact HGraph.mem_verts.mpr ⟨e, heG, hve⟩
        rw [hc.compact_verts, mem_range] at ha' hb'
        exact hc.l2a_inj a ha' b hb' hab
      · change St.activeTree.neighborFinset z = (St.activeTree.neighborFinset z).image id
        rw [Finset.image_id]

end MinorDecomp
