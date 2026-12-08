module

public import MinorDecomp.Lean.TubrAlgoTrivMath
public import MinorDecomp.Lean.SBDStore
public import MinorDecomp.Lean.HGraphStore
import MinorDecomp.Wram.FastArithHook

/-!
# Compact trivial SBD construction and vertex lifting (Word-RAM procedures)

This file implements and verifies the three deterministic Word-RAM helpers that build a compact
trivial superbranch decomposition `St` of a single torso `S.torsoHGraph t` (with vertex IDs
compacted to `0 .. nV - 1` and original arena edge IDs stored in `nLeafEdge`), and defines how a
refinement `St'` is lifted back into `S`'s arena vertex space for Lemma 8.5 (`sbdReplaceNode`):

* `tubrScanTorso`: scans `S.nodeHalfEdges t`, writing the torso's arena edge IDs to `edgeIds` and
  its distinct vertices to `localToArena`, marking `S.hg.vMark[av] := lv + 1`, and returning `nV`,
  in time `O(‖S.torsoHGraph t‖ + 1)`.
* `tubrCopyInc`: copies the compacted vertex incidences of one edge of `S.hg` into `St.hg` and
  `lvBuf`, returning the edge size, in time `O(|inc(e)| + 1)`.
* `tubrPopulateTriv`: populates an empty `SBDState` (from `sbdInit`) into the compact trivial
  star `SBDState` satisfying `TrivSBDInv`, restoring `S.hg.vMark` to all zeros, in time
  `O(‖S.torsoHGraph t‖ + 1)`.
* `liftVertsInPlace`: maps `St.vGlob[0 .. St.vNext)` and `St.aVert[1 .. St.adhNext)` back through
  `localToArena`.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace MinorDecomp

/-! ## Public descriptor / header unfolding lemmas -/

lemma tubr_sbd_list_5 (h a0 a1 a2 a3 a4 : ℕ) :
    Assn.list h [a0, a1, a2, a3, a4] =
      (h ↦ a0) * (h + 1 ↦ a1) * (h + 2 ↦ a2) * (h + 3 ↦ a3) * (h + 4 ↦ a4) := by
  simp only [Assn.list_cons, Assn.list_nil, mul_one, mul_assoc]

lemma tubr_sbd_list_23 (h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
    a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 : ℕ) :
    Assn.list h [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12,
      a13, a14, a15, a16, a17, a18, a19, a20, a21, a22] =
      (h ↦ a0) * (h + 1 ↦ a1) * (h + 2 ↦ a2) * (h + 3 ↦ a3) *
      (h + 4 ↦ a4) * (h + 5 ↦ a5) * (h + 6 ↦ a6) * (h + 7 ↦ a7) *
      (h + 8 ↦ a8) * (h + 9 ↦ a9) * (h + 10 ↦ a10) * (h + 11 ↦ a11) *
      (h + 12 ↦ a12) * (h + 13 ↦ a13) * (h + 14 ↦ a14) * (h + 15 ↦ a15) *
      (h + 16 ↦ a16) * (h + 17 ↦ a17) * (h + 18 ↦ a18) * (h + 19 ↦ a19) *
      (h + 20 ↦ a20) * (h + 21 ↦ a21) * (h + 22 ↦ a22) := by
  simp only [Assn.list_cons, Assn.list_nil, mul_one, mul_assoc]

lemma tubr_hg_list_13 (h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : ℕ) :
    Assn.list h [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12] =
      (h ↦ a0) * (h + 1 ↦ a1) * (h + 2 ↦ a2) * (h + 3 ↦ a3) *
      (h + 4 ↦ a4) * (h + 5 ↦ a5) * (h + 6 ↦ a6) * (h + 7 ↦ a7) *
      (h + 8 ↦ a8) * (h + 9 ↦ a9) * (h + 10 ↦ a10) * (h + 11 ↦ a11) *
      (h + 12 ↦ a12) := by
  simp only [Assn.list_cons, Assn.list_nil, mul_one, mul_assoc]

lemma tubr_sbd_desc_eq (L : SBDLayout) :
    Assn.list L.descP L.descList =
      (L.descP ↦ L.hdrP) * (L.descP + 1 ↦ L.hgL.descP) *
      (L.descP + 2 ↦ L.nActiveP) * (L.descP + 3 ↦ L.nIsLeafP) *
      (L.descP + 4 ↦ L.nLeafEdgeP) * (L.descP + 5 ↦ L.nDegP) *
      (L.descP + 6 ↦ L.nSizeP) * (L.descP + 7 ↦ L.nParEdgeP) *
      (L.descP + 8 ↦ L.nEdgeHeadP) * (L.descP + 9 ↦ L.teActiveP) *
      (L.descP + 10 ↦ L.teAdhHeadP) * (L.descP + 11 ↦ L.teAdhLenP) *
      (L.descP + 12 ↦ L.hNodeP) * (L.descP + 13 ↦ L.hOppP) *
      (L.descP + 14 ↦ L.hEdgeP) * (L.descP + 15 ↦ L.hPrevP) *
      (L.descP + 16 ↦ L.hNextP) * (L.descP + 17 ↦ L.hTorsoEP) *
      (L.descP + 18 ↦ L.aVertP) * (L.descP + 19 ↦ L.aNextP) *
      (L.descP + 20 ↦ L.vGlobP) * (L.descP + 21 ↦ L.eToHP) *
      (L.descP + 22 ↦ L.gMarkP) := by
  unfold SBDLayout.descList
  exact tubr_sbd_list_23 ..

lemma tubr_hg_desc_eq (L : HGLayout) :
    Assn.list L.descP L.descList =
      (L.descP ↦ L.hdrP) * (L.descP + 1 ↦ L.vDegP) *
      (L.descP + 2 ↦ L.vIncHeadP) * (L.descP + 3 ↦ L.vMarkP) *
      (L.descP + 4 ↦ L.eActiveP) * (L.descP + 5 ↦ L.eSizeP) *
      (L.descP + 6 ↦ L.eIncHeadP) * (L.descP + 7 ↦ L.eMarkP) *
      (L.descP + 8 ↦ L.incVP) * (L.descP + 9 ↦ L.incEP) *
      (L.descP + 10 ↦ L.viPrevP) * (L.descP + 11 ↦ L.viNextP) *
      (L.descP + 12 ↦ L.eiNextP) := by
  unfold HGLayout.descList
  exact tubr_hg_list_13 ..

lemma tubr_hgAssn_unfold (L : HGLayout) (S : HGState) :
    hgAssn L S =
      Assn.list L.descP L.descList *
      Assn.list L.hdrP [S.edgeNext, S.incNext, S.numEdges, S.totalInc] *
      Assn.list L.vDegP S.vDeg * Assn.list L.vIncHeadP S.vIncHead * Assn.list L.vMarkP S.vMark *
      Assn.list L.eActiveP S.eActive * Assn.list L.eSizeP S.eSize *
      Assn.list L.eIncHeadP S.eIncHead * Assn.list L.eMarkP S.eMark *
      Assn.list L.incVP S.incV * Assn.list L.incEP S.incE *
      Assn.list L.viPrevP S.viPrev * Assn.list L.viNextP S.viNext *
      Assn.list L.eiNextP S.eiNext := rfl

/-! ## Helper: `tubrScanTorso` -/

/-- Scan torso `t` of `S`, writing its arena edge IDs into `edgeIds[0 .. d - 1]` and its distinct
vertices into `localToArena[0 .. nV - 1]`, setting `S.hg.vMark[av] := lv + 1`, and returning `nV`. -/
wram_def tubrScanTorso (sbdDescP, t, localToArenaP, edgeIdsP) {
  nEdgeHeadP := mem[sbdDescP + 8]
  hNextP     := mem[sbdDescP + 16]
  hTorsoEP   := mem[sbdDescP + 17]
  hgDescP    := mem[sbdDescP + 1]
  vMarkP     := mem[hgDescP + 3]
  eIncHeadP  := mem[hgDescP + 6]
  incVP      := mem[hgDescP + 8]
  eiNextP    := mem[hgDescP + 12]
  idx := 0
  nV  := 0
  h   := mem[nEdgeHeadP + t]
  while 0 < h {
    e := mem[hTorsoEP + h]
    mem[edgeIdsP + idx] := e
    idx := idx + 1
    s := mem[eIncHeadP + e]
    while 0 < s {
      av := mem[incVP + s]
      mk := mem[vMarkP + av]
      if mk == 0 {
        mem[localToArenaP + nV] := av
        nV := nV + 1
        mem[vMarkP + av] := nV
      }
      s := mem[eiNextP + s]
    }
    h := mem[hNextP + h]
  }
  return nV
}

/-- Sum of incidence cardinalities across the half-edges of torso `t` from position `k` onward. -/
def torsoRemInc (S : SBDState) (t k : ℕ) : ℕ :=
  (((S.nodeHalfEdges t).drop k).map fun h => (S.hg.eSlots (S.hTorsoE.getD h 0)).length).sum

lemma torsoRemInc_step (S : SBDState) (t k : ℕ) (hk : k < (S.nodeHalfEdges t).length) :
    torsoRemInc S t k =
      (S.hg.eSlots (S.hTorsoE.getD ((S.nodeHalfEdges t).getD k 0) 0)).length +
        torsoRemInc S t (k + 1) := by
  unfold torsoRemInc
  have hdrop : (S.nodeHalfEdges t).drop k =
      (S.nodeHalfEdges t)[k]'hk :: (S.nodeHalfEdges t).drop (k + 1) := List.drop_eq_getElem_cons hk
  rw [hdrop, List.map_cons, List.sum_cons, List.getD_eq_getElem _ _ hk]

/-- Vertices seen in the first `k` half-edges of torso `t`. -/
def torsoPrefixVerts (S : SBDState) (t k : ℕ) : Finset ℕ :=
  (((S.nodeHalfEdges t).take k).map fun h => S.hTorsoE.getD h 0).toFinset.biUnion
    (fun e => S.hg.toHGraph.inc e)

/-- Vertices seen in the first `k` half-edges of torso `t`, plus the first `r` incidence slots of
edge `e`. -/
def torsoPrefixVertsMid (S : SBDState) (t k e r : ℕ) : Finset ℕ :=
  torsoPrefixVerts S t k ∪ (((S.hg.eSlots e).take r).map fun s => S.hg.incV.getD s 0).toFinset

/-- Partial bijection invariant on a finite vertex subset `V`. -/
structure PartialVertMap (V : Finset ℕ) (nV : ℕ) (l2a vm : List ℕ) : Prop where
  len_le : nV ≤ l2a.length
  l2a_mem : ∀ lv < nV, l2a.getD lv 0 ∈ V
  l2a_inj : ∀ lv₁ < nV, ∀ lv₂ < nV, l2a.getD lv₁ 0 = l2a.getD lv₂ 0 → lv₁ = lv₂
  vm_mem : ∀ av ∈ V, 1 ≤ vm.getD av 0 ∧ vm.getD av 0 ≤ nV ∧ l2a.getD (vm.getD av 0 - 1) 0 = av
  vm_out : ∀ av, av ∉ V → vm.getD av 0 = 0

lemma PartialVertMap.card_eq {V : Finset ℕ} {nV : ℕ} {l2a vm : List ℕ}
    (hm : PartialVertMap V nV l2a vm) : V.card = nV := by
  have heq : V = (Finset.range nV).image (fun lv => l2a.getD lv 0) := by
    ext av; simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · intro hav; have h := hm.vm_mem av hav; exact ⟨vm.getD av 0 - 1, by wr_omega, h.2.2⟩
    · rintro ⟨lv, hlv, rfl⟩; exact hm.l2a_mem lv hlv
  rw [heq, Finset.card_image_of_injOn (fun a ha b hb hab =>
    hm.l2a_inj a (Finset.mem_range.mp ha) b (Finset.mem_range.mp hb) hab), Finset.card_range]

lemma PartialVertMap.insert_fresh {V : Finset ℕ} {nV av : ℕ} {l2a vm : List ℕ}
    (hm : PartialVertMap V nV l2a vm) (hnot : av ∉ V) (hnV_lt : nV < l2a.length)
    (hav_lt : av < vm.length) :
    PartialVertMap (insert av V) (nV + 1) (l2a.set nV av) (vm.set av (nV + 1)) := by
  refine ⟨by rw [List.length_set]; wr_omega, ?_, ?_, ?_, ?_⟩
  · intro lv hlv
    by_cases heq : lv = nV
    · subst heq; rw [hg_getD_set_self hnV_lt]; exact Finset.mem_insert_self ..
    · rw [hg_getD_set_ne (Ne.symm heq)]
      exact Finset.mem_insert_of_mem (hm.l2a_mem lv (by wr_omega))
  · intro lv₁ h1 lv₂ h2 heq
    by_cases h1n : lv₁ = nV <;> by_cases h2n : lv₂ = nV
    · wr_omega
    · subst h1n; rw [hg_getD_set_self hnV_lt, hg_getD_set_ne (Ne.symm h2n)] at heq
      exact (hnot (heq ▸ hm.l2a_mem lv₂ (by wr_omega))).elim
    · subst h2n; rw [hg_getD_set_ne (Ne.symm h1n), hg_getD_set_self hnV_lt] at heq
      exact (hnot (heq.symm ▸ hm.l2a_mem lv₁ (by wr_omega))).elim
    · rw [hg_getD_set_ne (Ne.symm h1n), hg_getD_set_ne (Ne.symm h2n)] at heq
      exact hm.l2a_inj lv₁ (by wr_omega) lv₂ (by wr_omega) heq
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxV
    · rw [hg_getD_set_self hav_lt]
      refine ⟨by wr_omega, le_rfl, ?_⟩
      simp only [Nat.add_sub_cancel]; exact hg_getD_set_self hnV_lt
    · have hne : av ≠ x := fun h => hnot (h ▸ hxV)
      rw [hg_getD_set_ne hne]
      have h := hm.vm_mem x hxV
      refine ⟨h.1, by wr_omega, ?_⟩
      rw [hg_getD_set_ne (by wr_omega)]; exact h.2.2
  · intro x hx
    have hne : av ≠ x := fun h => hx (h ▸ Finset.mem_insert_self ..)
    have hxV : x ∉ V := fun h => hx (Finset.mem_insert_of_mem h)
    rw [hg_getD_set_ne hne]; exact hm.vm_out x hxV

/-- State `S` with `S.hg.vMark` replaced by `vm`. -/
def SBDState.withVMark (S : SBDState) (vm : List ℕ) : SBDState :=
  { S with hg := { S.hg with vMark := vm } }

/-- Input bundle for `tubrScanTorsoSpec`. -/
structure TubrScanIn where
  G : HGraph ℕ ℕ
  L : SBDLayout
  S : SBDState
  t : ℕ
  l2a : List ℕ
  edgeIds : List ℕ

/-- Specification of `tubrScanTorso`. -/
def tubrScanTorsoSpec (w : ℕ) : Spec TubrScanIn where
  pre := fun I args =>
    ⨆ (l2aP : ℕ) (edgeIdsP : ℕ),
      ⌜args = [I.L.descP, I.t, l2aP, edgeIdsP] ∧
        I.S.ValidAdh I.G ∧
        I.t < I.S.capN ∧ I.S.nActive.getD I.t 0 = 1 ∧ I.S.nIsLeaf.getD I.t 0 = 0 ∧
        I.S.hg.vMark = List.replicate I.S.hg.capV 0 ∧
        (I.S.nodeHalfEdges I.t).length ≤ I.edgeIds.length ∧
        (I.S.torsoHGraph I.t).verts.card ≤ I.l2a.length ∧
        I.L.AddrsOk I.S w ∧
        l2aP + I.l2a.length < 2 ^ w ∧
        edgeIdsP + I.edgeIds.length < 2 ^ w ∧
        (I.S.torsoHGraph I.t).verts.card + 1 < 2 ^ w ∧
        (I.S.nodeHalfEdges I.t).length + 1 < 2 ^ w⌝ *
      sbdAssn I.L I.S * Assn.list l2aP I.l2a * Assn.list edgeIdsP I.edgeIds
  post := fun I args r =>
    ⨆ (l2aP : ℕ) (edgeIdsP : ℕ) (l2a' : List ℕ) (vm' : List ℕ) (edgeIds' : List ℕ),
      let d := (I.S.nodeHalfEdges I.t).length
      ⌜args = [I.L.descP, I.t, l2aP, edgeIdsP] ∧
        r = (I.S.torsoHGraph I.t).verts.card ∧
        l2a'.length = I.l2a.length ∧
        vm'.length = I.S.hg.capV ∧
        edgeIds'.length = I.edgeIds.length ∧
        edgeIds'.take d = (I.S.nodeHalfEdges I.t).map (fun h => I.S.hTorsoE.getD h 0) ∧
        (edgeIds'.take d).Nodup ∧
        (edgeIds'.take d).toFinset = (I.S.torsoHGraph I.t).edges ∧
        VertCompaction (I.S.torsoHGraph I.t) r l2a' vm'⌝ *
      sbdAssn I.L (I.S.withVMark vm') * Assn.list l2aP l2a' * Assn.list edgeIdsP edgeIds'

private structure ScanOuterInv (I : TubrScanIn) (k nV : ℕ) (l2a' vm' edgeIds' : List ℕ) : Prop where
  hk : k ≤ (I.S.nodeHalfEdges I.t).length
  len_l2a : l2a'.length = I.l2a.length
  len_vm : vm'.length = I.S.hg.capV
  len_ei : edgeIds'.length = I.edgeIds.length
  ei_take : edgeIds'.take k = ((I.S.nodeHalfEdges I.t).take k).map (fun h => I.S.hTorsoE.getD h 0)
  pmap : PartialVertMap (torsoPrefixVerts I.S I.t k) nV l2a' vm'

private structure ScanInnerInv (I : TubrScanIn) (k e r nV : ℕ) (l2a' vm' : List ℕ) : Prop where
  hr : r ≤ (I.S.hg.eSlots e).length
  len_l2a : l2a'.length = I.l2a.length
  len_vm : vm'.length = I.S.hg.capV
  pmap : PartialVertMap (torsoPrefixVertsMid I.S I.t k e r) nV l2a' vm'

lemma torsoPrefixVerts_sub_verts (S : SBDState) (t k : ℕ) :
    torsoPrefixVerts S t k ⊆ (S.torsoHGraph t).verts := by
  intro av hav
  simp only [torsoPrefixVerts, Finset.mem_biUnion, List.mem_toFinset, List.mem_map] at hav
  obtain ⟨e, ⟨h, hh, rfl⟩, hinc⟩ := hav
  have hh' : h ∈ S.nodeHalfEdges t := List.mem_of_mem_take hh
  have heT : S.hTorsoE.getD h 0 ∈ (S.torsoHGraph t).edges :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨h, hh', rfl⟩)
  exact HGraph.mem_verts.mpr ⟨S.hTorsoE.getD h 0, heT,
    by rw [S.torsoHGraph_inc_of_mem heT]; exact hinc⟩

lemma torsoPrefixVerts_end (S : SBDState) (t : ℕ) :
    torsoPrefixVerts S t (S.nodeHalfEdges t).length = (S.torsoHGraph t).verts := by
  ext av
  simp only [torsoPrefixVerts, List.take_length, Finset.mem_biUnion, List.mem_toFinset,
    List.mem_map, HGraph.mem_verts]
  constructor
  · rintro ⟨e, ⟨h, hh, rfl⟩, hinc⟩
    have heT : S.hTorsoE.getD h 0 ∈ (S.torsoHGraph t).edges :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨h, hh, rfl⟩)
    exact ⟨_, heT, by rw [S.torsoHGraph_inc_of_mem heT]; exact hinc⟩
  · rintro ⟨e, heT, hinc⟩
    have heT' : e ∈ S.torsoEdgeSet t := heT
    rw [S.torsoHGraph_inc_of_mem heT'] at hinc
    obtain ⟨h, hh, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp heT')
    exact ⟨_, ⟨h, hh, rfl⟩, hinc⟩

lemma torsoPrefixVertsMid_sub_verts {S : SBDState} {t k h : ℕ}
    (hh : h ∈ S.nodeHalfEdges t) (hV : S.hg.Valid) (he_mem : S.hTorsoE.getD h 0 ∈ S.hg.toHGraph.edges)
    (r : ℕ) :
    torsoPrefixVertsMid S t k (S.hTorsoE.getD h 0) r ⊆ (S.torsoHGraph t).verts := by
  intro av hav
  rcases Finset.mem_union.mp hav with h1 | h2
  · exact torsoPrefixVerts_sub_verts S t k h1
  · simp only [List.mem_toFinset, List.mem_map] at h2
    obtain ⟨s, hs, rfl⟩ := h2
    have hs' := List.mem_of_mem_take hs
    have he_lt := (hV.mem_edges_iff.mp he_mem).1
    have he_cap := lt_of_lt_of_le he_lt hV.edgeNext_le
    have he_act := (hV.mem_edges_iff.mp he_mem).2
    have hinc : S.hg.incV.getD s 0 ∈ S.hg.toHGraph.inc (S.hTorsoE.getD h 0) := by
      simp only [HGState.toHGraph, List.mem_toFinset]
      exact List.mem_map_of_mem hs'
    have heT : S.hTorsoE.getD h 0 ∈ (S.torsoHGraph t).edges :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨h, hh, rfl⟩)
    exact HGraph.mem_verts.mpr ⟨_, heT, by rw [S.torsoHGraph_inc_of_mem heT]; exact hinc⟩

lemma torsoPrefixVertsMid_end {S : SBDState} {t k : ℕ} (hk : k < (S.nodeHalfEdges t).length) :
    torsoPrefixVertsMid S t k (S.hTorsoE.getD ((S.nodeHalfEdges t).getD k 0) 0)
      (S.hg.eSlots (S.hTorsoE.getD ((S.nodeHalfEdges t).getD k 0) 0)).length =
      torsoPrefixVerts S t (k + 1) := by
  wr_set h := (S.nodeHalfEdges t).getD k 0
  wr_set e := S.hTorsoE.getD h 0
  have hh_eq : (S.nodeHalfEdges t)[k]'hk = h := (List.getD_eq_getElem _ _ hk).symm
  have htake : (S.nodeHalfEdges t).take (k + 1) = (S.nodeHalfEdges t).take k ++ [h] := by
    rw [List.take_succ_eq_append_getElem hk, hh_eq]
  ext av
  simp only [torsoPrefixVertsMid, torsoPrefixVerts, List.take_length, Finset.mem_union,
    htake, List.map_append, List.map_singleton, List.toFinset_append, List.toFinset_cons,
    List.toFinset_nil, Finset.mem_biUnion, Finset.mem_insert, Finset.notMem_empty, or_false,
    HGState.toHGraph]
  constructor
  · rintro (h1 | h2)
    · obtain ⟨e', he', hav⟩ := h1; exact ⟨e', Or.inl he', hav⟩
    · exact ⟨e, Or.inr rfl, h2⟩
  · rintro ⟨e', h1 | rfl, hav⟩
    · exact Or.inl ⟨e', h1, hav⟩
    · exact Or.inr hav

private def scanFrame (L : SBDLayout) (S : SBDState) : Assn :=
  Assn.list L.descP L.descList *
  Assn.list L.hdrP [S.nodeNext, S.teNext, S.adhNext, S.vNext, S.root] *
  sbdNodeAssn L S *
  Assn.list L.teActiveP S.teActive * Assn.list L.teAdhHeadP S.teAdhHead *
  Assn.list L.teAdhLenP S.teAdhLen * Assn.list L.hNodeP S.hNode *
  Assn.list L.hOppP S.hOpp * Assn.list L.hEdgeP S.hEdge * Assn.list L.hPrevP S.hPrev *
  sbdAdhAssn L S *
  Assn.list L.hgL.descP L.hgL.descList *
  Assn.list L.hgL.hdrP [S.hg.edgeNext, S.hg.incNext, S.hg.numEdges, S.hg.totalInc] *
  Assn.list L.hgL.vDegP S.hg.vDeg * Assn.list L.hgL.vIncHeadP S.hg.vIncHead *
  Assn.list L.hgL.eActiveP S.hg.eActive * Assn.list L.hgL.eSizeP S.hg.eSize *
  Assn.list L.hgL.eMarkP S.hg.eMark * Assn.list L.hgL.incEP S.hg.incE *
  Assn.list L.hgL.viPrevP S.hg.viPrev * Assn.list L.hgL.viNextP S.hg.viNext *
  Assn.list L.vGlobP S.vGlob * Assn.list L.eToHP S.eToH * Assn.list L.gMarkP S.gMark

private lemma scanFrame_split (L : SBDLayout) (S : SBDState) :
    sbdAssn L S =
      scanFrame L S *
      Assn.list L.hNextP S.hNext * Assn.list L.hTorsoEP S.hTorsoE *
      Assn.list L.hgL.vMarkP S.hg.vMark * Assn.list L.hgL.eIncHeadP S.hg.eIncHead *
      Assn.list L.hgL.incVP S.hg.incV * Assn.list L.hgL.eiNextP S.hg.eiNext := by
  unfold sbdAssn sbdEdgeAssn sbdArenaAssn hgAssn scanFrame
  ac_rfl

private def scanInnerFrame (L : SBDLayout) (S : SBDState) (edgeIdsP : ℕ) (eiC : List ℕ) : Assn :=
  scanFrame L S * Assn.list L.hNextP S.hNext * Assn.list L.hTorsoEP S.hTorsoE *
  Assn.list L.hgL.eIncHeadP S.hg.eIncHead * Assn.list edgeIdsP eiC

private lemma scanInnerFrame_eq (L : SBDLayout) (S : SBDState) (edgeIdsP : ℕ) (eiC : List ℕ) :
    scanInnerFrame L S edgeIdsP eiC =
      scanFrame L S * Assn.list L.hNextP S.hNext * Assn.list L.hTorsoEP S.hTorsoE *
      Assn.list L.hgL.eIncHeadP S.hg.eIncHead * Assn.list edgeIdsP eiC := rfl

set_option maxHeartbeats 800000 in
theorem tubrScanTorso_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some tubrScanTorso) :
    Meets w p f ((tubrScanTorsoSpec w).withCost fun I _ =>
      70 * (I.S.nodeHalfEdges I.t).length + 90 * torsoRemInc I.S I.t 0 + 160) := by
  sep_enter I with hVA ht_lt ht_act ht_int hvm0 hlen_ei hlen_l2a hAd hl2aP heiP hnV_w hd_w
  have hV := hVA.valid
  have hdll_t := hV.node_dll I.t ht_lt ht_act
  have hSLL_t : ValidSLL (I.S.nEdgeHead.getD I.t 0) I.S.hNext (2 * I.S.teNext) (I.S.nodeHalfEdges I.t) :=
    hdll_t.1.toValidSLL
  have ht_deg : 2 ≤ I.S.activeTree.degree ⟨I.t, ht_lt, ht_act⟩ := by
    by_contra hlt
    have h1 := (hV.leaf_flag ⟨I.t, ht_lt, ht_act⟩).1.mpr (by wr_omega)
    dsimp only at h1; wr_omega
  have hlen_neh := hV.len_nEdgeHead
  have hlen_hnx := hV.len_hNext
  have hlen_hte := hV.len_hTorsoE
  have hlen_eih := hV.hg_valid.len_eIncHead
  have hlen_iv := hV.hg_valid.len_incV
  have hlen_ein := hV.hg_valid.len_eiNext
  have hlen_vm := hV.hg_valid.len_vMark
  have hcapH_le : 2 * I.S.teNext ≤ 2 * I.S.capTE := Nat.mul_le_mul_left 2 hV.teNext_le
  -- Unfold descriptors ONE AT A TIME and fold right back to keep the heap small
  sep_apply (sbdAssn_unfold I.L I.S)
  sep_apply (tubr_sbd_desc_eq I.L)
  sep_step; try subst nEdgeHeadP
  sep_step; try subst hNextP
  sep_step; try subst hTorsoEP
  sep_step; try subst hgDescP
  sep_apply (tubr_sbd_desc_eq I.L).symm
  sep_apply (sbdArenaAssn_unfold I.L I.S)
  sep_apply (tubr_hgAssn_unfold I.L.hgL I.S.hg)
  sep_apply (tubr_hg_desc_eq I.L.hgL)
  sep_step; try subst vMarkP
  sep_step; try subst eIncHeadP
  sep_step; try subst incVP
  sep_step; try subst eiNextP
  sep_apply (tubr_hg_desc_eq I.L.hgL).symm
  sep_apply (tubr_hgAssn_unfold I.L.hgL I.S.hg).symm
  sep_apply (sbdArenaAssn_unfold I.L I.S).symm
  sep_apply (sbdNodeAssn_unfold I.L I.S)
  sep_step; sep_step
  have ht_neh : I.t < I.S.nEdgeHead.length := by wr_omega
  sep_step
  try subst h
  have hhead0 : I.S.nEdgeHead[I.t]'ht_neh = (I.S.nodeHalfEdges I.t).getD 0 0 := by
    rw [← List.getD_eq_getElem _ _ ht_neh, hSLL_t.head_eq]; cases I.S.nodeHalfEdges I.t <;> rfl
  rw [hhead0]
  sep_apply (sbdNodeAssn_unfold I.L I.S).symm
  sep_apply (sbdAssn_unfold I.L I.S).symm
  sep_apply (scanFrame_split I.L I.S)
  -- Outer `while 0 < h` loop
  sep_while (fun (q : ℕ × ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ) =>
    (⟨[I.L.descP, I.t, l2aP, edgeIdsP, I.L.nEdgeHeadP, I.L.hNextP, I.L.hTorsoEP, I.L.hgL.descP,
       I.L.hgL.vMarkP, I.L.hgL.eIncHeadP, I.L.hgL.incVP, I.L.hgL.eiNextP,
       q.1, q.2.1, (I.S.nodeHalfEdges I.t).getD q.1 0, q.2.2.2.2.2.1, q.2.2.2.2.2.2.1,
       q.2.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2.2],
      ScanOuterInv I q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1,
      70 * ((I.S.nodeHalfEdges I.t).length - q.1) + 90 * torsoRemInc I.S I.t q.1 + 40,
      [scanFrame I.L I.S,
       Assn.list I.L.hNextP I.S.hNext, Assn.list I.L.hTorsoEP I.S.hTorsoE,
       Assn.list I.L.hgL.eIncHeadP I.S.hg.eIncHead, Assn.list I.L.hgL.incVP I.S.hg.incV,
       Assn.list I.L.hgL.eiNextP I.S.hg.eiNext,
       Assn.list I.L.hgL.vMarkP q.2.2.2.1, Assn.list l2aP q.2.2.1,
       Assn.list edgeIdsP q.2.2.2.2.1]⟩ : SInv))
    (fun q => (I.S.nodeHalfEdges I.t).length - q.1)
    from (0, 0, I.l2a, I.S.hg.vMark, I.edgeIds, 0, 0, 0, 0)
    with ⟨k, nV, l2aC, vmC, eiC, eOld, sOld, avOld, mkOld⟩
  · -- Outer loop body
    have hk_lt : k < (I.S.nodeHalfEdges I.t).length := by
      by_contra hge
      have h0 : (I.S.nodeHalfEdges I.t).getD k 0 = 0 := by
        rw [List.getD, List.getElem?_eq_none (Nat.le_of_not_lt hge)]; rfl
      wr_omega
    wr_set h := (I.S.nodeHalfEdges I.t).getD k 0
    have hh_eq : h = (I.S.nodeHalfEdges I.t)[k]'hk_lt := List.getD_eq_getElem _ _ hk_lt
    have hh_mem : h ∈ I.S.nodeHalfEdges I.t := by rw [hh_eq]; exact List.getElem_mem hk_lt
    have hh_lt : h < 2 * I.S.teNext := (hSLL_t.bounds h hh_mem).2
    have hh_hte : h < I.S.hTorsoE.length := by wr_omega
    have hh_hnx : h < I.S.hNext.length := by wr_omega
    have hk_ei : k < eiC.length := by rw [hinv.len_ei]; wr_omega
    have hrem := torsoRemInc_step I.S I.t k hk_lt
    sep_step
    try subst e
    have he_eq : I.S.hTorsoE[(I.S.nodeHalfEdges I.t).getD k 0]'hh_hte =
        I.S.hTorsoE.getD ((I.S.nodeHalfEdges I.t).getD k 0) 0 := (List.getD_eq_getElem _ _ hh_hte).symm
    rw [he_eq]
    wr_set e := I.S.hTorsoE.getD h 0
    have he_mem : e ∈ I.S.hg.toHGraph.edges := (hV.arena_edge_of_half ⟨I.t, ht_lt, ht_act⟩ ht_deg h hh_mem).1
    have he_lt : e < I.S.hg.edgeNext := (hV.hg_valid.mem_edges_iff.mp he_mem).1
    have he_act : I.S.hg.eActive.getD e 0 = 1 := (hV.hg_valid.mem_edges_iff.mp he_mem).2
    have he_cap : e < I.S.hg.capE := lt_of_lt_of_le he_lt hV.hg_valid.edgeNext_le
    have he_eih : e < I.S.hg.eIncHead.length := by wr_omega
    have hSLL_e_all := (hV.hg_valid.eSLL e he_cap).1 he_act
    have hSLL_e : ValidSLL (I.S.hg.eIncHead.getD e 0) I.S.hg.eiNext I.S.hg.incNext (I.S.hg.eSlots e) :=
      hSLL_e_all.1
    sep_step; sep_step; sep_step
    try subst s
    have hs0 : I.S.hg.eIncHead[e]'he_eih = (I.S.hg.eSlots e).getD 0 0 := by
      rw [← List.getD_eq_getElem _ _ he_eih, hSLL_e.head_eq]; cases I.S.hg.eSlots e <;> rfl
    rw [hs0]
    sep_apply (scanInnerFrame_eq I.L I.S edgeIdsP (eiC.set k e)).symm
    -- Inner `while 0 < s` loop
    sep_while (fun (q : ℕ × ℕ × List ℕ × List ℕ × ℕ × ℕ) =>
      (⟨[I.L.descP, I.t, l2aP, edgeIdsP, I.L.nEdgeHeadP, I.L.hNextP, I.L.hTorsoEP, I.L.hgL.descP,
         I.L.hgL.vMarkP, I.L.hgL.eIncHeadP, I.L.hgL.incVP, I.L.hgL.eiNextP,
         k + 1, q.2.1, h, e, (I.S.hg.eSlots e).getD q.1 0, q.2.2.2.2.1, q.2.2.2.2.2],
        ScanInnerInv I k e q.1 q.2.1 q.2.2.1 q.2.2.2.1,
        90 * ((I.S.hg.eSlots e).length - q.1) +
          70 * ((I.S.nodeHalfEdges I.t).length - (k + 1)) +
          90 * torsoRemInc I.S I.t (k + 1) + 60,
        [scanInnerFrame I.L I.S edgeIdsP (eiC.set k e),
         Assn.list I.L.hgL.incVP I.S.hg.incV, Assn.list I.L.hgL.eiNextP I.S.hg.eiNext,
         Assn.list I.L.hgL.vMarkP q.2.2.2.1, Assn.list l2aP q.2.2.1]⟩ : SInv))
      (fun q => (I.S.hg.eSlots e).length - q.1)
      from (0, nV, l2aC, vmC, avOld, mkOld)
      with ⟨r, nVC, l2aI, vmI, avO, mkO⟩
    · -- Inner loop body
      have hr_lt : r < (I.S.hg.eSlots e).length := by
        by_contra hge
        have h0 : (I.S.hg.eSlots e).getD r 0 = 0 := by
          rw [List.getD, List.getElem?_eq_none (Nat.le_of_not_lt hge)]; rfl
        wr_omega
      wr_set s := (I.S.hg.eSlots e).getD r 0
      have hs_eq : s = (I.S.hg.eSlots e)[r]'hr_lt := List.getD_eq_getElem _ _ hr_lt
      have hs_mem : s ∈ I.S.hg.eSlots e := by rw [hs_eq]; exact List.getElem_mem hr_lt
      have hs_lt : s < I.S.hg.incNext := (hSLL_e.bounds s hs_mem).2
      have hs_cap : s < I.S.hg.capI := lt_of_lt_of_le hs_lt hV.hg_valid.incNext_le
      have hs_iv : s < I.S.hg.incV.length := by wr_omega
      have hs_ein : s < I.S.hg.eiNext.length := by wr_omega
      sep_step
      try subst av
      have hav_eq : I.S.hg.incV[(I.S.hg.eSlots e).getD r 0]'hs_iv =
          I.S.hg.incV.getD ((I.S.hg.eSlots e).getD r 0) 0 := (List.getD_eq_getElem _ _ hs_iv).symm
      rw [hav_eq]
      wr_set av := I.S.hg.incV.getD s 0
      have hav_inc : av ∈ I.S.hg.toHGraph.inc e := by
        simp only [HGState.toHGraph, List.mem_toFinset]; exact List.mem_map_of_mem hs_mem
      have hav_capV : av < I.S.hg.capV := (hSLL_e_all.2.2.2 s hs_mem).2
      have hav_vm : av < vmI.length := by rw [hinv_1.len_vm]; exact hav_capV
      sep_step
      have hmk_eq : vmI[av]'hav_vm = vmI.getD av 0 := (List.getD_eq_getElem _ _ hav_vm).symm
      rw [hmk_eq]
      have hmid_succ : torsoPrefixVertsMid I.S I.t k e (r + 1) =
          insert av (torsoPrefixVertsMid I.S I.t k e r) := by
        have htake : (I.S.hg.eSlots e).take (r + 1) = (I.S.hg.eSlots e).take r ++ [s] := by
          rw [List.take_succ_eq_append_getElem hr_lt, ← hs_eq]
        ext x
        simp only [torsoPrefixVertsMid, htake, List.map_append, List.map_singleton,
          List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
          Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false]
        tauto
      have hnext_s : I.S.hg.eiNext[s]'hs_ein = (I.S.hg.eSlots e).getD (r + 1) 0 := by
        rw [← List.getD_eq_getElem _ _ hs_ein]
        by_cases hlast : r + 1 < (I.S.hg.eSlots e).length
        · have hn := hSLL_e.step r hlast
          rw [hs_eq, List.getD_eq_getElem _ _ hlast]; exact hn
        · have hne : I.S.hg.eSlots e ≠ [] := fun h0 => by simp [h0] at hr_lt
          have hlast_eq : s = (I.S.hg.eSlots e).getLast hne := by
            rw [List.getLast_eq_getElem, hs_eq]; congr 1; wr_omega
          have hdef : (I.S.hg.eSlots e).getD (r + 1) 0 = 0 := by
            rw [List.getD, List.getElem?_eq_none (Nat.le_of_not_lt hlast)]; rfl
          rw [hdef, hlast_eq]; exact hSLL_e.last_zero hne
      sep_step
      · -- `vmI.getD av 0 = 0`: fresh vertex!
        have hav_not : av ∉ torsoPrefixVertsMid I.S I.t k e r := fun hmem => by
          have := (hinv_1.pmap.vm_mem av hmem).1; wr_omega
        have hav_in_t : av ∈ (I.S.torsoHGraph I.t).verts := by
          have heT : e ∈ (I.S.torsoHGraph I.t).edges :=
            List.mem_toFinset.mpr (List.mem_map.mpr ⟨h, hh_mem, rfl⟩)
          exact HGraph.mem_verts.mpr ⟨e, heT, by rw [I.S.torsoHGraph_inc_of_mem heT]; exact hav_inc⟩
        have hnVC_lt_card : nVC < (I.S.torsoHGraph I.t).verts.card := by
          rw [← hinv_1.pmap.card_eq]
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨torsoPrefixVertsMid_sub_verts hh_mem hV.hg_valid he_mem r,
             fun heq => hav_not (heq ▸ hav_in_t)⟩)
        have hnVC_lt : nVC < l2aI.length := by rw [hinv_1.len_l2a]; wr_omega
        sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
        rw [hnext_s]
        sep_exists (r + 1, nVC + 1, l2aI.set nVC av, vmI.set av (nVC + 1), av, vmI.getD av 0)
        refine ⟨by wr_omega, by rw [List.length_set, hinv_1.len_l2a], by rw [List.length_set, hinv_1.len_vm], ?_⟩
        rw [hmid_succ]
        exact hinv_1.pmap.insert_fresh hav_not hnVC_lt hav_vm
      · -- `vmI.getD av 0 ≠ 0`: already seen!
        have hav_in : av ∈ torsoPrefixVertsMid I.S I.t k e r := by
          by_contra hnot; have := hinv_1.pmap.vm_out av hnot; wr_omega
        sep_step; sep_step
        rw [hnext_s]
        sep_exists (r + 1, nVC, l2aI, vmI, av, vmI.getD av 0)
        refine ⟨by wr_omega, hinv_1.len_l2a, hinv_1.len_vm, ?_⟩
        rw [hmid_succ, Finset.insert_eq_of_mem hav_in]; exact hinv_1.pmap
    · -- Inner loop exits (`s = 0` → `r = (I.S.hg.eSlots e).length`)
      sep_apply (scanInnerFrame_eq I.L I.S edgeIdsP (eiC.set k e))
      have hrF_eq : r = (I.S.hg.eSlots e).length := by
        by_contra hne
        have hlt : r < (I.S.hg.eSlots e).length := by have := hinv_1.hr; wr_omega
        have hspos := (hSLL_e.bounds _ (List.getElem_mem hlt)).1
        rw [List.getD_eq_getElem _ _ hlt] at hcond_1; wr_omega
      have hnext_h : I.S.hNext[h]'hh_hnx = (I.S.nodeHalfEdges I.t).getD (k + 1) 0 := by
        rw [← List.getD_eq_getElem _ _ hh_hnx]
        by_cases hlast : k + 1 < (I.S.nodeHalfEdges I.t).length
        · have hn := hSLL_t.step k hlast
          rw [hh_eq, List.getD_eq_getElem _ _ hlast]; exact hn
        · have hne : I.S.nodeHalfEdges I.t ≠ [] := fun h0 => by simp [h0] at hk_lt
          have hlast_eq : h = (I.S.nodeHalfEdges I.t).getLast hne := by
            rw [List.getLast_eq_getElem, hh_eq]; congr 1; wr_omega
          have hdef : (I.S.nodeHalfEdges I.t).getD (k + 1) 0 = 0 := by
            rw [List.getD, List.getElem?_eq_none (Nat.le_of_not_lt hlast)]; rfl
          rw [hdef, hlast_eq]; exact hSLL_t.last_zero hne
      sep_step
      refine ⟨by wr_omega, hinv_1.len_l2a, hinv_1.len_vm, by rw [List.length_set, hinv.len_ei], ?_, ?_⟩
      · rw [List.take_succ_eq_append_getElem (by rw [List.length_set]; exact hk_ei),
          List.take_set_of_le (le_refl k), hinv.ei_take,
          List.getElem_set_self (by rw [List.length_set]; exact hk_ei),
          List.take_succ_eq_append_getElem hk_lt, List.map_append, List.map_singleton, ← hh_eq]
      · rw [← torsoPrefixVertsMid_end hk_lt, ← hrF_eq]; exact hinv_1.pmap
    · -- Inner loop init invariant
      refine ⟨Nat.zero_le _, hinv.len_l2a, hinv.len_vm, ?_⟩
      simpa [torsoPrefixVertsMid] using hinv.pmap
  · -- Outer loop exits (`h = 0` → `k = (I.S.nodeHalfEdges I.t).length`)
    have hkF_eq : k = (I.S.nodeHalfEdges I.t).length := by
      by_contra hne
      have hlt : k < (I.S.nodeHalfEdges I.t).length := by have := hinv.hk; wr_omega
      have hhpos := (hSLL_t.bounds _ (List.getElem_mem hlt)).1
      rw [List.getD_eq_getElem _ _ hlt] at hcond; wr_omega
    subst hkF_eq
    have hpmapF := hinv.pmap
    rw [torsoPrefixVerts_end] at hpmapF
    have hnVF_eq : nV = (I.S.torsoHGraph I.t).verts.card := hpmapF.card_eq.symm
    have hei_takeF : eiC.take (I.S.nodeHalfEdges I.t).length =
        (I.S.nodeHalfEdges I.t).map (fun h => I.S.hTorsoE.getD h 0) := by
      simpa only [List.take_length] using hinv.ei_take
    have hei_nodup : (eiC.take (I.S.nodeHalfEdges I.t).length).Nodup := by
      rw [hei_takeF]
      exact hdll_t.1.nodup.map_on fun h₁ h1 h₂ h2 heq => by
        have ha1 := (hV.arena_edge_of_half ⟨I.t, ht_lt, ht_act⟩ ht_deg h₁ h1).2.1
        have ha2 := (hV.arena_edge_of_half ⟨I.t, ht_lt, ht_act⟩ ht_deg h₂ h2).2.1
        rw [← ha1, heq, ha2]
    have hei_finset : (eiC.take (I.S.nodeHalfEdges I.t).length).toFinset = (I.S.torsoHGraph I.t).edges := by
      rw [hei_takeF]; rfl
    have hsf_eq : scanFrame I.L I.S = scanFrame I.L (I.S.withVMark vmC) := rfl
    sep_apply hsf_eq
    sep_apply (scanFrame_split I.L (I.S.withVMark vmC)).symm
    have hvc : VertCompaction (I.S.torsoHGraph I.t) nV l2aC vmC :=
      ⟨hpmapF.len_le, hpmapF.l2a_mem, hpmapF.l2a_inj, hpmapF.vm_mem, hpmapF.vm_out⟩
    have hl1 := hinv.len_l2a; have hl2 := hinv.len_vm; have hl3 := hinv.len_ei
    sep_run
  · -- Outer loop init invariant
    refine ⟨Nat.zero_le _, rfl, hlen_vm, rfl, rfl, ⟨Nat.zero_le _, fun lv h => by wr_omega,
      fun lv₁ h => by wr_omega, fun av hav => by simp [torsoPrefixVerts] at hav,
      fun av _ => by rw [hvm0]; simp⟩⟩

/-! ## Helper: `tubrCopyInc` -/

/-- Copy compacted incidences of edge `origE` (from `eIncHead/incV/eiNext/vMark`) into edge `newE`
of `stHgDescP` and into `lvBuf[0 .. len - 1]`, returning `len = |inc(origE)|`. -/
wram_def tubrCopyInc (hgAddIncP : ℕ) (eIncHeadP, incVP, eiNextP, vMarkP, stHgDescP, lvBufP, origE, newE) {
  len := 0
  s := mem[eIncHeadP + origE]
  while 0 < s {
    av := mem[incVP + s]
    lv := mem[vMarkP + av]
    lv := lv - 1
    mem[lvBufP + len] := lv
    u := hgAddIncP(stHgDescP, newE, lv)
    len := len + 1
    s := mem[eiNextP + s]
  }
  return len
}

/-- Input bundle for `tubrCopyIncSpec`. -/
structure TubrCopyIncIn where
  H : HGraph ℕ ℕ
  src : HGState
  vm : List ℕ
  nV : ℕ
  l2a : List ℕ
  dstL : HGLayout
  dst : HGState
  lvBuf : List ℕ
  origE : ℕ
  newE : ℕ

/-- Specification of `tubrCopyInc`. -/
def tubrCopyIncSpec (w : ℕ) : Spec TubrCopyIncIn where
  pre := fun I args =>
    ⨆ (eihP : ℕ) (ivP : ℕ) (einP : ℕ) (vmP : ℕ) (lvBufP : ℕ),
      let deg := (I.src.eSlots I.origE).length
      ⌜args = [eihP, ivP, einP, vmP, I.dstL.descP, lvBufP, I.origE, I.newE] ∧
        I.src.Valid ∧ I.dst.Valid ∧
        I.origE ∈ I.src.toHGraph.edges ∧
        I.origE ∈ I.H.edges ∧
        I.src.toHGraph.inc I.origE = I.H.inc I.origE ∧
        VertCompaction I.H I.nV I.l2a I.vm ∧
        I.vm.length = I.src.capV ∧
        I.nV ≤ I.dst.capV ∧
        I.newE ∈ I.dst.toHGraph.edges ∧
        I.dst.toHGraph.inc I.newE = ∅ ∧
        I.dst.incNext + deg ≤ I.dst.capI ∧
        deg ≤ I.lvBuf.length ∧
        eihP + I.src.capE < 2 ^ w ∧ ivP + I.src.capI < 2 ^ w ∧
        einP + I.src.capI < 2 ^ w ∧ vmP + I.src.capV < 2 ^ w ∧
        lvBufP + I.lvBuf.length < 2 ^ w ∧
        I.dstL.descP + 13 < 2 ^ w ∧ I.dstL.hdrP + 4 < 2 ^ w ∧
        I.dstL.vDegP + I.dst.capV < 2 ^ w ∧ I.dstL.vIncHeadP + I.dst.capV < 2 ^ w ∧
        I.dstL.eSizeP + I.dst.capE < 2 ^ w ∧ I.dstL.eIncHeadP + I.dst.capE < 2 ^ w ∧
        I.dstL.incVP + I.dst.capI < 2 ^ w ∧ I.dstL.incEP + I.dst.capI < 2 ^ w ∧
        I.dstL.viPrevP + I.dst.capI < 2 ^ w ∧ I.dstL.viNextP + I.dst.capI < 2 ^ w ∧
        I.dstL.eiNextP + I.dst.capI < 2 ^ w ∧
        I.dst.totalInc + deg < 2 ^ w ∧
        (∀ lv < I.dst.capV, I.dst.vDeg.getD lv 0 + deg < 2 ^ w) ∧
        deg + 1 < 2 ^ w⌝ *
      Assn.list eihP I.src.eIncHead * Assn.list ivP I.src.incV *
      Assn.list einP I.src.eiNext * Assn.list vmP I.vm *
      hgAssn I.dstL I.dst * Assn.list lvBufP I.lvBuf
  post := fun I args r =>
    ⨆ (eihP : ℕ) (ivP : ℕ) (einP : ℕ) (vmP : ℕ) (lvBufP : ℕ)
      (dst' : HGState) (lvBuf' : List ℕ),
      let a2l := fun av => I.vm.getD av 0 - 1
      ⌜args = [eihP, ivP, einP, vmP, I.dstL.descP, lvBufP, I.origE, I.newE] ∧
        r = (I.H.inc I.origE).card ∧
        dst'.Valid ∧
        dst'.capV = I.dst.capV ∧ dst'.capE = I.dst.capE ∧ dst'.capI = I.dst.capI ∧
        dst'.edgeNext = I.dst.edgeNext ∧
        dst'.numEdges = I.dst.numEdges ∧
        dst'.incNext = I.dst.incNext + r ∧
        dst'.totalInc = I.dst.totalInc + r ∧
        (∀ lv < I.dst.capV, dst'.vDeg.getD lv 0 ≤ I.dst.vDeg.getD lv 0 + 1) ∧
        dst'.toHGraph.edges = I.dst.toHGraph.edges ∧
        dst'.toHGraph.inc I.newE = (I.H.inc I.origE).image a2l ∧
        (∀ e' ≠ I.newE, dst'.toHGraph.inc e' = I.dst.toHGraph.inc e') ∧
        lvBuf'.length = I.lvBuf.length ∧
        (lvBuf'.take r).Nodup ∧
        (lvBuf'.take r).toFinset = (I.H.inc I.origE).image a2l⌝ *
      Assn.list eihP I.src.eIncHead * Assn.list ivP I.src.incV *
      Assn.list einP I.src.eiNext * Assn.list vmP I.vm *
      hgAssn I.dstL dst' * Assn.list lvBufP lvBuf'

private structure CopyIncInv (I : TubrCopyIncIn) (r : ℕ) (dstC : HGState) (lvBufC : List ℕ) : Prop where
  hr : r ≤ (I.src.eSlots I.origE).length
  valid : dstC.Valid
  caps : dstC.capV = I.dst.capV ∧ dstC.capE = I.dst.capE ∧ dstC.capI = I.dst.capI
  eNext : dstC.edgeNext = I.dst.edgeNext
  numE : dstC.numEdges = I.dst.numEdges
  iNext : dstC.incNext = I.dst.incNext + r
  totInc : dstC.totalInc = I.dst.totalInc + r
  vDeg : ∀ lv < I.dst.capV, dstC.vDeg.getD lv 0 ≤ I.dst.vDeg.getD lv 0 + (if lv ∈ dstC.toHGraph.inc I.newE then 1 else 0)
  edges : dstC.toHGraph.edges = I.dst.toHGraph.edges
  inc_new : dstC.toHGraph.inc I.newE = (lvBufC.take r).toFinset
  inc_other : ∀ e' ≠ I.newE, dstC.toHGraph.inc e' = I.dst.toHGraph.inc e'
  len_buf : lvBufC.length = I.lvBuf.length
  buf_eq : lvBufC.take r = ((I.src.eSlots I.origE).take r).map (fun s => I.vm.getD (I.src.incV.getD s 0) 0 - 1)

set_option maxHeartbeats 600000 in
theorem tubrCopyInc_meets {w : ℕ} {p : Program} {f hgAddIncP : ℕ}
    (hp : p.procs[f]? = some (tubrCopyInc hgAddIncP))
    (hAI : Meets w p hgAddIncP ((hgAddIncSpec w).withCost fun _ _ => 200)) :
    Meets w p f ((tubrCopyIncSpec w).withCost fun I _ =>
      260 * (I.src.eSlots I.origE).length + 60) := by
  sep_enter I with hVsrc hVdst he_src he_H hinc_eq hcomp hvm_len hnV_le hnewE hnewEmpty
    hcapI hbuf_len heih hiv hein hvm hlvP hdd hdh hdvD hdvH hdeS hdeH hdiV hdiE hdviP hdviN hdeiN
    htot hvDeg hdeg_w
  have he_lt := (hVsrc.mem_edges_iff.mp he_src).1
  have he_cap := lt_of_lt_of_le he_lt hVsrc.edgeNext_le
  have he_act := (hVsrc.mem_edges_iff.mp he_src).2
  have hSLL_e := (hVsrc.eSLL I.origE he_cap).1 he_act
  have hlen_eih := hVsrc.len_eIncHead
  have hlen_iv := hVsrc.len_incV
  have hlen_ein := hVsrc.len_eiNext
  have he_eih : I.origE < I.src.eIncHead.length := by wr_omega
  sep_step; sep_step
  try subst s
  have hs0 : I.src.eIncHead[I.origE]'he_eih = (I.src.eSlots I.origE).getD 0 0 := by
    rw [← List.getD_eq_getElem _ _ he_eih, hSLL_e.1.head_eq]; cases I.src.eSlots I.origE <;> rfl
  rw [hs0]
  -- Registers: [eihP, ivP, einP, vmP, stHgDescP, lvBufP, origE, newE, len, s, av, lv, u]
  sep_while (fun (q : ℕ × HGState × List ℕ × ℕ × ℕ × ℕ) =>
    (⟨[eihP, ivP, einP, vmP, I.dstL.descP, lvBufP, I.origE, I.newE,
       q.1, (I.src.eSlots I.origE).getD q.1 0, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2],
      CopyIncInv I q.1 q.2.1 q.2.2.1,
      260 * ((I.src.eSlots I.origE).length - q.1) + 25,
      [Assn.list eihP I.src.eIncHead,
       Assn.list ivP I.src.incV, Assn.list einP I.src.eiNext, Assn.list vmP I.vm,
       hgAssn I.dstL q.2.1, Assn.list lvBufP q.2.2.1]⟩ : SInv))
    (fun q => (I.src.eSlots I.origE).length - q.1)
    from (0, I.dst, I.lvBuf, 0, 0, 0)
    with ⟨r, dstC, bufC, avO, lvO, uO⟩
  · have hr_lt : r < (I.src.eSlots I.origE).length := by
      by_contra hge
      have h0 : (I.src.eSlots I.origE).getD r 0 = 0 := by
        rw [List.getD, List.getElem?_eq_none (Nat.le_of_not_lt hge)]; rfl
      wr_omega
    wr_set s := (I.src.eSlots I.origE).getD r 0
    have hs_eq : s = (I.src.eSlots I.origE)[r]'hr_lt := List.getD_eq_getElem _ _ hr_lt
    have hs_mem : s ∈ I.src.eSlots I.origE := by rw [hs_eq]; exact List.getElem_mem hr_lt
    have hs_lt : s < I.src.incNext := (hSLL_e.1.bounds s hs_mem).2
    have hs_cap : s < I.src.capI := lt_of_lt_of_le hs_lt hVsrc.incNext_le
    have hs_iv : s < I.src.incV.length := by wr_omega
    have hs_ein : s < I.src.eiNext.length := by wr_omega
    sep_step
    try subst av
    have hav_eq : I.src.incV[(I.src.eSlots I.origE).getD r 0]'hs_iv =
        I.src.incV.getD ((I.src.eSlots I.origE).getD r 0) 0 := (List.getD_eq_getElem _ _ hs_iv).symm
    rw [hav_eq]
    wr_set av := I.src.incV.getD s 0
    have hav_capV : av < I.src.capV := (hSLL_e.2.2.2 s hs_mem).2
    have hav_vm : av < I.vm.length := by rw [hvm_len]; exact hav_capV
    sep_step
    try subst lv
    have hmk_eq : I.vm[av]'hav_vm = I.vm.getD av 0 := (List.getD_eq_getElem _ _ hav_vm).symm
    rw [hmk_eq]
    have hav_inc : av ∈ I.H.inc I.origE := by
      rw [← hinc_eq]; simp only [HGState.toHGraph, List.mem_toFinset]; exact List.mem_map_of_mem hs_mem
    have hav_verts : av ∈ I.H.verts := HGraph.mem_verts.mpr ⟨I.origE, he_H, hav_inc⟩
    have hvm_mem := hcomp.vMark_mem av hav_verts
    sep_step
    wr_set lv := I.vm.getD av 0 - 1
    have hlv_lt_nV : lv < I.nV := by wr_omega
    have hlv_capV : lv < dstC.capV := by rw [hinv.caps.1]; wr_omega
    have hr_buf : r < bufC.length := by rw [hinv.len_buf]; wr_omega
    have hlv_not : lv ∉ dstC.toHGraph.inc I.newE := by
      rw [hinv.inc_new, hinv.buf_eq, List.mem_toFinset, List.mem_map]
      rintro ⟨s', hs', heq'⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hs'
      have hj_lt : j < r := by rw [List.length_take] at hj; wr_omega
      have hs'_mem : (I.src.eSlots I.origE)[j]'(by wr_omega) ∈ I.src.eSlots I.origE := List.getElem_mem (by wr_omega)
      have hav'_inc : I.src.incV.getD ((I.src.eSlots I.origE)[j]'(by wr_omega)) 0 ∈ I.H.inc I.origE := by
        rw [← hinc_eq]; simp only [HGState.toHGraph, List.mem_toFinset]; exact List.mem_map_of_mem hs'_mem
      have hav'_v : I.src.incV.getD ((I.src.eSlots I.origE)[j]'(by wr_omega)) 0 ∈ I.H.verts :=
        HGraph.mem_verts.mpr ⟨I.origE, he_H, hav'_inc⟩
      have hm' := hcomp.vMark_mem _ hav'_v
      have hav_eq' : I.src.incV.getD ((I.src.eSlots I.origE)[j]'(by wr_omega)) 0 = av := by
        rw [List.getElem_take] at heq'
        rw [← hm'.2.2, heq', hvm_mem.2.2]
      have hnd := hSLL_e.2.2.1
      have hinj := List.nodup_iff_injective_getElem.mp hnd
      have hfin : (⟨j, by simp; wr_omega⟩ : Fin ((I.src.eSlots I.origE).map (fun s => I.src.incV.getD s 0)).length) =
          ⟨r, by simp; wr_omega⟩ := by
        apply hinj
        simp only [List.getElem_map]
        exact hav_eq'.trans (by dsimp only [av]; rw [hs_eq])
      have := congrArg Fin.val hfin; dsimp at this; wr_omega
    have hnewE_C : I.newE ∈ dstC.toHGraph.edges := by rw [hinv.edges]; exact hnewE
    have heSize_eq : dstC.eSize.getD I.newE 0 = r := by
      have he_ltC := (hinv.valid.mem_edges_iff.mp hnewE_C).1
      have he_capC := lt_of_lt_of_le he_ltC hinv.valid.edgeNext_le
      have he_actC := (hinv.valid.mem_edges_iff.mp hnewE_C).2
      have hcard : (dstC.toHGraph.inc I.newE).card = dstC.eSize.getD I.newE 0 := by
        have hsllC := (hinv.valid.eSLL I.newE he_capC).1 he_actC
        simp only [HGState.toHGraph]
        rw [List.toFinset_card_of_nodup hsllC.2.2.1, List.length_map, hsllC.2.1]
      rw [← hcard, hinv.inc_new, hinv.buf_eq, List.toFinset_card_of_nodup, List.length_map,
        List.length_take, Nat.min_eq_left (by wr_omega)]
      have hmap : ((I.src.eSlots I.origE).take r).map (fun s => I.vm.getD (I.src.incV.getD s 0) 0 - 1) =
          (((I.src.eSlots I.origE).map (fun s => I.src.incV.getD s 0)).take r).map (fun av => I.vm.getD av 0 - 1) := by
        rw [← List.map_take, List.map_map]; rfl
      rw [hmap]
      have hnd_tk : ((I.src.eSlots I.origE).map (fun s => I.src.incV.getD s 0)).take r |>.Nodup :=
        hSLL_e.2.2.1.take
      exact hnd_tk.map_on fun a ha b hb hab => by
        rw [← List.map_take] at ha hb
        obtain ⟨s1, hs1, rfl⟩ := List.mem_map.mp ha
        obtain ⟨s2, hs2, rfl⟩ := List.mem_map.mp hb
        have h1 : I.src.incV.getD s1 0 ∈ I.H.verts := HGraph.mem_verts.mpr ⟨I.origE, he_H, by
          rw [← hinc_eq]; simp only [HGState.toHGraph, List.mem_toFinset]
          exact List.mem_map_of_mem (List.mem_of_mem_take hs1)⟩
        have h2 : I.src.incV.getD s2 0 ∈ I.H.verts := HGraph.mem_verts.mpr ⟨I.origE, he_H, by
          rw [← hinc_eq]; simp only [HGState.toHGraph, List.mem_toFinset]
          exact List.mem_map_of_mem (List.mem_of_mem_take hs2)⟩
        rw [← (hcomp.vMark_mem _ h1).2.2, hab, (hcomp.vMark_mem _ h2).2.2]
    have hvD_step : dstC.vDeg.getD lv 0 + 1 < 2 ^ w := by
      have hvD := hinv.vDeg lv (by rw [← hinv.caps.1]; exact hlv_capV)
      have hvD_b := hvDeg lv (by rw [← hinv.caps.1]; exact hlv_capV)
      rw [ite_eq_right hlv_not] at hvD; wr_omega
    have hcaps1 := hinv.caps.1; have hcaps2 := hinv.caps.2.1; have hcaps3 := hinv.caps.2.2
    have hiNext := hinv.iNext; have htotInc := hinv.totInc
    have hdstV := hinv.valid
    sep_step
    sep_step from (I.dstL, dstC, I.newE, lv)
    have hnext_s : I.src.eiNext[s]'hs_ein = (I.src.eSlots I.origE).getD (r + 1) 0 := by
      rw [← List.getD_eq_getElem _ _ hs_ein]
      by_cases hlast : r + 1 < (I.src.eSlots I.origE).length
      · have hn := hSLL_e.1.step r hlast
        rw [hs_eq, List.getD_eq_getElem _ _ hlast]; exact hn
      · have hne : I.src.eSlots I.origE ≠ [] := fun h0 => by simp [h0] at hr_lt
        have hlast_eq : s = (I.src.eSlots I.origE).getLast hne := by
          rw [List.getLast_eq_getElem, hs_eq]; congr 1; wr_omega
        have hdef : (I.src.eSlots I.origE).getD (r + 1) 0 = 0 := by
          rw [List.getD, List.getElem?_eq_none (Nat.le_of_not_lt hlast)]; rfl
        rw [hdef, hlast_eq]; exact hSLL_e.1.last_zero hne
    sep_step; sep_step
    subst h_2
    have hbuf_take' : (bufC.set r lv).take (r + 1) =
        ((I.src.eSlots I.origE).take (r + 1)).map (fun s => I.vm.getD (I.src.incV.getD s 0) 0 - 1) := by
      rw [List.take_succ_eq_append_getElem (by rw [List.length_set]; exact hr_buf),
        List.take_set_of_le (le_refl r), hinv.buf_eq,
        List.getElem_set_self (by rw [List.length_set]; exact hr_buf),
        List.take_succ_eq_append_getElem hr_lt, List.map_append, List.map_singleton, ← hs_eq]
    refine ⟨by wr_omega, h_1, hinv.caps, hinv.eNext, hinv.numE,
      by simp [HGState.addInc, hinv.iNext]; wr_omega,
      by simp [HGState.addInc, hinv.totInc]; wr_omega, ?_,
      by rw [h_3, hinv.edges], ?_,
      fun e' hne => by rw [h_5 e' hne, hinv.inc_other e' hne],
      by rw [List.length_set, hinv.len_buf], hbuf_take'⟩
    · intro x hx
      have hxC : x < dstC.vDeg.length := by rw [hinv.valid.len_vDeg, hinv.caps.1]; exact hx
      have h0 := hinv.vDeg x hx
      rw [h_4]
      dsimp only [HGState.addInc]
      by_cases hxl : x = lv
      · subst hxl
        rw [ite_eq_right hlv_not] at h0
        rw [hg_getD_set_self hxC, ite_eq_left (Finset.mem_insert_self ..)]
        wr_omega
      · rw [hg_getD_set_ne (Ne.symm hxl)]
        by_cases hxm : x ∈ dstC.toHGraph.inc I.newE
        · rw [ite_eq_left hxm] at h0; rw [ite_eq_left (Finset.mem_insert_of_mem hxm)]; exact h0
        · rw [ite_eq_right hxm] at h0
          rw [ite_eq_right (by simp [hxl, hxm])]; exact h0
    · rw [h_4, hinv.inc_new, hbuf_take',
        List.take_succ_eq_append_getElem hr_lt, List.map_append, List.map_singleton,
        List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
        Finset.union_comm, ← hinv.buf_eq, ← hs_eq]
      ext x; simp [lv, av, or_comm]
  · -- Loop exits (`s = 0` → `r = (I.src.eSlots I.origE).length`)
    have hrF_eq : r = (I.src.eSlots I.origE).length := by
      by_contra hne
      have hlt : r < (I.src.eSlots I.origE).length := by have := hinv.hr; wr_omega
      have hspos := (hSLL_e.1.bounds _ (List.getElem_mem hlt)).1
      rw [List.getD_eq_getElem _ _ hlt] at hcond; wr_omega
    subst hrF_eq
    have hrF_card : (I.src.eSlots I.origE).length = (I.H.inc I.origE).card := by
      rw [← hinc_eq]; simp only [HGState.toHGraph]
      rw [List.toFinset_card_of_nodup hSLL_e.2.2.1, List.length_map]
    have hbuf_eqF : bufC.take (I.src.eSlots I.origE).length =
        (I.src.eSlots I.origE).map (fun s => I.vm.getD (I.src.incV.getD s 0) 0 - 1) := by
      simpa only [List.take_length] using hinv.buf_eq
    have hbuf_finset : (bufC.take (I.src.eSlots I.origE).length).toFinset =
        (I.H.inc I.origE).image (fun av => I.vm.getD av 0 - 1) := by
      rw [hbuf_eqF, ← hinc_eq]; simp only [HGState.toHGraph]
      ext lv; simp only [List.mem_toFinset, List.mem_map, Finset.mem_image]
      constructor
      · rintro ⟨s, hs, rfl⟩; exact ⟨I.src.incV.getD s 0, ⟨s, hs, rfl⟩, rfl⟩
      · rintro ⟨av, ⟨s, hs, rfl⟩, rfl⟩; exact ⟨s, hs, rfl⟩
    have hbuf_nodup : (bufC.take (I.src.eSlots I.origE).length).Nodup := by
      rw [hbuf_eqF]
      have hmap : (I.src.eSlots I.origE).map (fun s => I.vm.getD (I.src.incV.getD s 0) 0 - 1) =
          ((I.src.eSlots I.origE).map (fun s => I.src.incV.getD s 0)).map (fun av => I.vm.getD av 0 - 1) := by
        rw [List.map_map]; rfl
      rw [hmap]
      exact hSLL_e.2.2.1.map_on fun a ha b hb hab => by
        have haV : a ∈ I.H.verts := HGraph.mem_verts.mpr ⟨I.origE, he_H, by
          rw [← hinc_eq]; simp only [HGState.toHGraph, List.mem_toFinset]; exact ha⟩
        have hbV : b ∈ I.H.verts := HGraph.mem_verts.mpr ⟨I.origE, he_H, by
          rw [← hinc_eq]; simp only [HGState.toHGraph, List.mem_toFinset]; exact hb⟩
        rw [← (hcomp.vMark_mem a haV).2.2, hab, (hcomp.vMark_mem b hbV).2.2]
    have hvDeg_fin : ∀ lv < I.dst.capV, dstC.vDeg.getD lv 0 ≤ I.dst.vDeg.getD lv 0 + 1 := fun lv hlv => by
      have := hinv.vDeg lv hlv; split_ifs at this <;> wr_omega
    have hinc_fin : dstC.toHGraph.inc I.newE = (I.H.inc I.origE).image (fun av => I.vm.getD av 0 - 1) := by
      rw [hinv.inc_new, hbuf_finset]
    have hvalid_fin := hinv.valid
    have hc1 := hinv.caps.1; have hc2 := hinv.caps.2.1; have hc3 := hinv.caps.2.2
    have heN := hinv.eNext; have hnE := hinv.numE; have hiN := hinv.iNext; have htI := hinv.totInc
    have hed := hinv.edges; have hio := hinv.inc_other; have hlb := hinv.len_buf
    sep_run
  · refine ⟨Nat.zero_le _, hVdst, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl,
      fun lv _ => by simp [hnewEmpty], rfl, by simp [hnewEmpty], fun _ _ => rfl, rfl, rfl⟩

/-! ## Lifting the vertices of a refinement back to the arena -/

/-- Input bundle for lifting the vertices of a refinement back to the arena. -/
structure TubrLiftIn where
  L : SBDLayout
  St : SBDState
  l2a : List ℕ
  nV : ℕ

/-- Pure state obtained by lifting `vGlob` and `aVert` in place (before swapping `gMark`). -/
def liftVertsInPlace (St : SBDState) (l2a : List ℕ) : SBDState :=
  { St with
    vGlob := (List.range St.hg.capV).map fun i =>
      if i < St.vNext then l2a.getD (St.vGlob.getD i 0) 0 else St.vGlob.getD i 0
    aVert := (List.range St.capA).map fun i =>
      if 1 ≤ i ∧ i < St.adhNext then l2a.getD (St.aVert.getD i 0) 0 else St.aVert.getD i 0 }

end MinorDecomp
