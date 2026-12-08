/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunOutOpen
public import MinorDecomp.Nest.BandAlgoLetterCrossRunOutMasks
public import MinorDecomp.Nest.BandAlgoLetterCrossRunOutTop
public import MinorDecomp.Nest.BandAlgoLetterCrossRunOutCJS
public import MinorDecomp.Nest.BandAlgoLetterCrossRunOutEmit
public import MinorDecomp.Nest.BandAlgoLetterCrossRunMainAux
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Framing, Bridge, and Layout Lemmas for Crosscap Stage (f) (`BandAlgoLetterCrossRunOutAux`)

Provides the pure helper lemmas used by `lcRunOut_meets`:
- table-focusing splits (`lcRunOutCropTabs_focus`, `lcRunOutRectTabs_focus`,
  `lcRunOutSphTabs_focus`, `lcRunOutSphTabs_focus_emit`) so `lcRunOut_meets` works over a small
  number of separation atoms;
- exact equality bridges from the helper outputs (`lcRunOutOpeningList`, `bandVoutMaskDet`,
  `bandEoutMaskDet`, `lcRunOutCutsList`, `lcRunOutJoinsList`, `bandSelDet`, `lcRunOutEmitOut`)
  to `letterCrossOutDet` and `(letterCrossDet idx st).answerWords`;
- bump-allocator layout splits, final work-block collapse, and total
  space/time budget bounds (`lcRunOut_space_budget`, `lcRunOut_cost_budget`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

attribute [local irreducible] letterCrossCropDet letterCrossRectDet letterCrossRefineDet
  letterCrossSphereDet letterCrossHostDet

/-! ## 1. Table-Focusing Splits (Opaque Rest Frames) -/

public noncomputable def lcRunOutCropRest (idx : Lemma107Idx) (pt : LcRunCropPtrs) : Assn :=
  let cr := letterCrossCropDet idx
  let r0 := idx.c + 1
  let r0Verts := (if h : r0 < idx.s then (idx.C ⟨r0, h⟩).verts else []).map fun v => cr.vInv.getD v 0
  let ops := cr.outerCells.map Cell.ports
  let ovs := cr.outerCells.map Cell.verts
  let oes := cr.outerCells.map Cell.edges
  Assn.list pt.pOmG cr.Ω_g *
  Assn.list pt.pOutT0 (mapT0Table cr.M_out.toMap) *
  Assn.list pt.pOutT1 (mapT1Table cr.M_out.toMap) *
  Assn.list pt.pOutT2 (mapT2Table cr.M_out.toMap) *
  Assn.list pt.pOutLb (nodeMapLabEnc cr.M_out) *
  Assn.list pt.pOutFace (cr.outerCells.map Cell.face) *
  Assn.list pt.pOutNp (cr.outerCells.map fun c => c.ports.length) *
  Assn.list pt.pOutPF ops.flatten * Assn.list pt.pOutPO (csrListOffs ops) *
  Assn.list pt.pOutVF ovs.flatten * Assn.list pt.pOutVO (csrListOffs ovs) *
  Assn.list pt.pOutEF oes.flatten * Assn.list pt.pOutEO (csrListOffs oes) *
  Assn.list pt.pSgG cr.S_g.graph.encode * Assn.list pt.pSgSites cr.S_g.sites *
  Assn.list pt.pR0Verts r0Verts * Assn.list pt.pKeptV cr.keptV * Assn.list pt.pKeptE cr.keptE *
  Assn.list pt.pBX0 cr.bX0 * Assn.list pt.pBY0 cr.bY0 *
  Assn.list pt.pXsub cr.X_sub * Assn.list pt.pYsub cr.Y_sub *
  Assn.list pt.pPcrop cr.P_crop.encode * Assn.list pt.pMCI0 cr.mCI0

public theorem lcRunOutCropTabs_focus (idx : Lemma107Idx) (pt : LcRunCropPtrs) :
    let cr := letterCrossCropDet idx
    lcRunCropTabs idx pt =
      Assn.list pt.pDesc (lcRunCropDesc idx pt) *
      Assn.list pt.pVMask cr.vMask_g *
      Assn.list pt.pEMask cr.eMask_g *
      lcRunOutCropRest idx pt := by
  unfold lcRunCropTabs lcRunOutCropRest; dsimp only; ac_rfl

public noncomputable def lcRunOutRectRest (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (pt : LcRunRectPtrs) : Assn :=
  let cr := letterCrossCropDet idx
  let rc2 := letterCrossRectDet idx cr st
  let rps := rc2.rectCells.map Cell.ports
  let rvs := rc2.rectCells.map Cell.verts
  let res := rc2.rectCells.map Cell.edges
  Assn.list pt.pRailsS (Transaction.mk rc2.rails_S).encode *
  Assn.list pt.pRectT0 (mapT0Table rc2.M_rect.toMap) *
  Assn.list pt.pRectT1 (mapT1Table rc2.M_rect.toMap) *
  Assn.list pt.pRectT2 (mapT2Table rc2.M_rect.toMap) *
  Assn.list pt.pRectLb (nodeMapLabEnc rc2.M_rect) *
  Assn.list pt.pRectFace (rc2.rectCells.map Cell.face) *
  Assn.list pt.pRectNp (rc2.rectCells.map fun c => c.ports.length) *
  Assn.list pt.pRectPF rps.flatten * Assn.list pt.pRectPO (csrListOffs rps) *
  Assn.list pt.pRectVF rvs.flatten * Assn.list pt.pRectVO (csrListOffs rvs) *
  Assn.list pt.pRectEF res.flatten * Assn.list pt.pRectEO (csrListOffs res) *
  Assn.list pt.pInX rc2.inX * Assn.list pt.pInY rc2.inY

public theorem lcRunOutRectTabs_focus (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (pt : LcRunRectPtrs) :
    let rc2 := letterCrossRectDet idx (letterCrossCropDet idx) st
    lcRunRectTabs idx st pt =
      Assn.list pt.pDesc (lcRunRectDesc idx st pt) *
      Assn.list pt.pZl rc2.Zl *
      Assn.list pt.pZMask (markListMask idx.S.graph.n rc2.Zl) *
      Assn.list pt.pSelAll rc2.selAll *
      Assn.list pt.pRectVMask rc2.rectVMask *
      Assn.list pt.pRectEMask rc2.rectEMask *
      Assn.list pt.pInR rc2.inR *
      Assn.list pt.pInL rc2.inL *
      lcRunOutRectRest idx st pt := by
  unfold lcRunRectTabs lcRunOutRectRest; dsimp only; ac_rfl

public noncomputable def lcRunOutSphRest (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (pt : LcRunSpherePtrs) : Assn :=
  let G := idx.S.graph
  let cr := letterCrossCropDet idx
  let rc2 := letterCrossRectDet idx cr st
  let rf := letterCrossRefineDet cr rc2
  let sp := letterCrossSphereDet idx cr rc2 rf
  let sps := sp.sphCells.map Cell.ports
  let svs := sp.sphCells.map Cell.verts
  let ses := sp.sphCells.map Cell.edges
  let des := sp.D.map Cycle.edges
  Assn.list pt.pXb sp.Xb * Assn.list pt.pYb sp.Yb *
  Assn.list pt.pOmC sp.Ωc * Assn.list pt.pLam sp.Λ *
  Assn.list pt.pW1Phi sp.W1.Φ * Assn.list pt.pW1Nds sp.W1.nds *
  Assn.list pt.pS1Phi sp.S1.Φ * Assn.list pt.pS1Nds sp.S1.nds *
  Assn.list pt.pW2Phi sp.W2.Φ * Assn.list pt.pW2Nds sp.W2.nds *
  Assn.list pt.pS2Phi sp.S2.Φ * Assn.list pt.pS2Nds sp.S2.nds *
  Assn.list pt.pSphT0 (mapT0Table sp.A_sph.toMap) *
  Assn.list pt.pSphT1 (mapT1Table sp.A_sph.toMap) *
  Assn.list pt.pSphT2 (mapT2Table sp.A_sph.toMap) *
  Assn.list pt.pSphNodeMask (lcNodeMaskDet sp.A_sph G.n) *
  Assn.list pt.pSphEdgeCell (lcEdgeCellTabDet sp.sphCells G.m) *
  Assn.list pt.pSphFace (sp.sphCells.map Cell.face) *
  Assn.list pt.pSphNp (sp.sphCells.map fun c => c.ports.length) *
  Assn.list pt.pSphPF sps.flatten * Assn.list pt.pSphPO (csrListOffs sps) *
  Assn.list pt.pSphVF svs.flatten * Assn.list pt.pSphVO (csrListOffs svs) *
  Assn.list pt.pSphEF ses.flatten * Assn.list pt.pSphEO (csrListOffs ses) *
  Assn.list pt.pSphFA sp.sphFaceAs * Assn.list pt.pSphFB sp.sphFaceBs *
  Assn.list pt.pSphChord (lcRunSphChordTab idx st) *
  Assn.list pt.pDEFlat des.flatten * Assn.list pt.pDEOffs (csrListOffs des) *
  Assn.list pt.pInVAll sp.insideV.flatten *
  Assn.list pt.pInEAll sp.insideE.flatten *
  Assn.list pt.pCoreEAll sp.coreE.flatten *
  Assn.list pt.pCoreVTop sp.coreVTop *
  Assn.list pt.pCoreETop sp.coreETop

private lemma ac_focus_sph (d c1 g1 g2 c2 lb c3 dv1 dv2 c4 gm1 gm2 c5 : Assn) :
    d * c1 * g1 * g2 * c2 * lb * c3 * dv1 * dv2 * c4 * gm1 * gm2 * c5 =
      d * g1 * g2 * lb * dv1 * dv2 * gm1 * gm2 * (c1 * c2 * c3 * c4 * c5) := by
  ac_rfl

private lemma ac_focus_emit (d m v e : Assn) :
    d * m * v * e = d * v * e * m := by
  ac_rfl

public theorem lcRunOutSphTabs_focus (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (pt : LcRunSpherePtrs) :
    let cr := letterCrossCropDet idx
    let rc2 := letterCrossRectDet idx cr st
    let rf := letterCrossRefineDet cr rc2
    let sp := letterCrossSphereDet idx cr rc2 rf
    let dvs := sp.D.map Cycle.verts
    lcRunSphereTabs idx st pt =
      Assn.list pt.pDesc (lcRunSphereDesc idx st pt) *
      Assn.list pt.pInG1 sp.inG1 *
      Assn.list pt.pInG2 sp.inG2 *
      Assn.list pt.pSphLb (nodeMapLabEnc sp.A_sph) *
      Assn.list pt.pDVFlat dvs.flatten *
      Assn.list pt.pDVOffs (csrListOffs dvs) *
      Assn.list pt.pGamFlat sp.Γ.flatten *
      Assn.list pt.pGamOffs (csrListOffs sp.Γ) *
      lcRunOutSphRest idx st pt := by
  unfold lcRunSphereTabs lcRunOutSphRest
  dsimp only
  simpa only [mul_assoc] using ac_focus_sph
    (Assn.list pt.pDesc _)
    (Assn.list pt.pXb _ * Assn.list pt.pYb _)
    (Assn.list pt.pInG1 _) (Assn.list pt.pInG2 _)
    (Assn.list pt.pOmC _ * Assn.list pt.pLam _ * Assn.list pt.pW1Phi _ * Assn.list pt.pW1Nds _ *
      Assn.list pt.pS1Phi _ * Assn.list pt.pS1Nds _ * Assn.list pt.pW2Phi _ * Assn.list pt.pW2Nds _ *
      Assn.list pt.pS2Phi _ * Assn.list pt.pS2Nds _ * Assn.list pt.pSphT0 _ * Assn.list pt.pSphT1 _ *
      Assn.list pt.pSphT2 _)
    (Assn.list pt.pSphLb _)
    (Assn.list pt.pSphNodeMask _ * Assn.list pt.pSphEdgeCell _ * Assn.list pt.pSphFace _ *
      Assn.list pt.pSphNp _ * Assn.list pt.pSphPF _ * Assn.list pt.pSphPO _ * Assn.list pt.pSphVF _ *
      Assn.list pt.pSphVO _ * Assn.list pt.pSphEF _ * Assn.list pt.pSphEO _ * Assn.list pt.pSphFA _ *
      Assn.list pt.pSphFB _ * Assn.list pt.pSphChord _)
    (Assn.list pt.pDVFlat _) (Assn.list pt.pDVOffs _)
    (Assn.list pt.pDEFlat _ * Assn.list pt.pDEOffs _)
    (Assn.list pt.pGamFlat _) (Assn.list pt.pGamOffs _)
    (Assn.list pt.pInVAll _ * Assn.list pt.pInEAll _ * Assn.list pt.pCoreEAll _ *
      Assn.list pt.pCoreVTop _ * Assn.list pt.pCoreETop _)

public noncomputable def lcRunOutSphEmitRest (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (pt : LcRunSpherePtrs) : Assn :=
  let G := idx.S.graph
  let cr := letterCrossCropDet idx
  let rc2 := letterCrossRectDet idx cr st
  let rf := letterCrossRefineDet cr rc2
  let sp := letterCrossSphereDet idx cr rc2 rf
  let sps := sp.sphCells.map Cell.ports
  let svs := sp.sphCells.map Cell.verts
  let ses := sp.sphCells.map Cell.edges
  let dvs := sp.D.map Cycle.verts
  let des := sp.D.map Cycle.edges
  Assn.list pt.pXb sp.Xb * Assn.list pt.pYb sp.Yb *
  Assn.list pt.pInG1 sp.inG1 * Assn.list pt.pInG2 sp.inG2 *
  Assn.list pt.pOmC sp.Ωc * Assn.list pt.pLam sp.Λ *
  Assn.list pt.pW1Phi sp.W1.Φ * Assn.list pt.pW1Nds sp.W1.nds *
  Assn.list pt.pS1Phi sp.S1.Φ * Assn.list pt.pS1Nds sp.S1.nds *
  Assn.list pt.pW2Phi sp.W2.Φ * Assn.list pt.pW2Nds sp.W2.nds *
  Assn.list pt.pS2Phi sp.S2.Φ * Assn.list pt.pS2Nds sp.S2.nds *
  Assn.list pt.pSphT0 (mapT0Table sp.A_sph.toMap) *
  Assn.list pt.pSphT1 (mapT1Table sp.A_sph.toMap) *
  Assn.list pt.pSphT2 (mapT2Table sp.A_sph.toMap) *
  Assn.list pt.pSphLb (nodeMapLabEnc sp.A_sph) *
  Assn.list pt.pSphNodeMask (lcNodeMaskDet sp.A_sph G.n) *
  Assn.list pt.pSphEdgeCell (lcEdgeCellTabDet sp.sphCells G.m) *
  Assn.list pt.pSphFace (sp.sphCells.map Cell.face) *
  Assn.list pt.pSphNp (sp.sphCells.map fun c => c.ports.length) *
  Assn.list pt.pSphPF sps.flatten * Assn.list pt.pSphPO (csrListOffs sps) *
  Assn.list pt.pSphVF svs.flatten * Assn.list pt.pSphVO (csrListOffs svs) *
  Assn.list pt.pSphEF ses.flatten * Assn.list pt.pSphEO (csrListOffs ses) *
  Assn.list pt.pSphFA sp.sphFaceAs * Assn.list pt.pSphFB sp.sphFaceBs *
  Assn.list pt.pSphChord (lcRunSphChordTab idx st) *
  Assn.list pt.pDVFlat dvs.flatten * Assn.list pt.pDVOffs (csrListOffs dvs) *
  Assn.list pt.pDEFlat des.flatten * Assn.list pt.pDEOffs (csrListOffs des) *
  Assn.list pt.pGamFlat sp.Γ.flatten * Assn.list pt.pGamOffs (csrListOffs sp.Γ) *
  Assn.list pt.pInVAll sp.insideV.flatten *
  Assn.list pt.pInEAll sp.insideE.flatten *
  Assn.list pt.pCoreEAll sp.coreE.flatten

public theorem lcRunOutSphTabs_focus_emit (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (pt : LcRunSpherePtrs) :
    let cr := letterCrossCropDet idx
    let rc2 := letterCrossRectDet idx cr st
    let rf := letterCrossRefineDet cr rc2
    let sp := letterCrossSphereDet idx cr rc2 rf
    lcRunSphereTabs idx st pt =
      Assn.list pt.pDesc (lcRunSphereDesc idx st pt) *
      Assn.list pt.pCoreVTop sp.coreVTop *
      Assn.list pt.pCoreETop sp.coreETop *
      lcRunOutSphEmitRest idx st pt := by
  unfold lcRunSphereTabs lcRunOutSphEmitRest
  dsimp only
  simpa only [mul_assoc] using ac_focus_emit
    (Assn.list pt.pDesc _)
    (Assn.list pt.pXb _ * Assn.list pt.pYb _ *
      Assn.list pt.pInG1 _ * Assn.list pt.pInG2 _ *
      Assn.list pt.pOmC _ * Assn.list pt.pLam _ *
      Assn.list pt.pW1Phi _ * Assn.list pt.pW1Nds _ *
      Assn.list pt.pS1Phi _ * Assn.list pt.pS1Nds _ *
      Assn.list pt.pW2Phi _ * Assn.list pt.pW2Nds _ *
      Assn.list pt.pS2Phi _ * Assn.list pt.pS2Nds _ *
      Assn.list pt.pSphT0 _ * Assn.list pt.pSphT1 _ * Assn.list pt.pSphT2 _ *
      Assn.list pt.pSphLb _ * Assn.list pt.pSphNodeMask _ * Assn.list pt.pSphEdgeCell _ *
      Assn.list pt.pSphFace _ * Assn.list pt.pSphNp _ *
      Assn.list pt.pSphPF _ * Assn.list pt.pSphPO _ *
      Assn.list pt.pSphVF _ * Assn.list pt.pSphVO _ *
      Assn.list pt.pSphEF _ * Assn.list pt.pSphEO _ *
      Assn.list pt.pSphFA _ * Assn.list pt.pSphFB _ * Assn.list pt.pSphChord _ *
      Assn.list pt.pDVFlat _ * Assn.list pt.pDVOffs _ *
      Assn.list pt.pDEFlat _ * Assn.list pt.pDEOffs _ *
      Assn.list pt.pGamFlat _ * Assn.list pt.pGamOffs _ *
      Assn.list pt.pInVAll _ * Assn.list pt.pInEAll _ * Assn.list pt.pCoreEAll _)
    (Assn.list pt.pCoreVTop _) (Assn.list pt.pCoreETop _)

/-! ## 2. Pure Bridges to `letterCrossOutDet` and `letterCrossDet` -/

public section

lemma lcRunOut_topNodeMask_eq (M : NodeMap) (fs : List ℕ) (nVerts : ℕ)
    (hfs : ∀ f ∈ fs, f < M.F) :
    markListMask nVerts (fs.map fun f => (nodeMapLabEnc M).getD f 0 - 1) =
      markListMask nVerts ((lcFlagsFin M fs).map fun z => M.labN z.1 - 1) := by
  congr 1
  induction fs with
  | nil => rfl
  | cons f tl ih =>
    have hf : f < M.F := hfs f List.mem_cons_self
    have htl : ∀ g ∈ tl, g < M.F := fun g hg => hfs g (List.mem_cons_of_mem _ hg)
    simp only [lcFlagsFin, List.filterMap_cons, hf, ↓reduceDIte, List.map_cons]
    congr 1
    · have hget : (nodeMapLabEnc M).getD f 0 = M.labN f := by
        rw [List.getD_eq_getElem _ _ (by rw [nodeMapLabEnc_length]; exact hf)]
        simpa [NodeMap.labN, hf] using nodeMapLabEnc_getElem M ⟨f, hf⟩
      rw [hget]
    · exact ih htl

lemma lcRunOut_dvs_getD_top (D : List Cycle) {top : ℕ} (htop : top < D.length) :
    (D.map Cycle.verts).getD top [] = (D.getD top ⟨[], []⟩).verts := by
  rw [List.getD_eq_getElem _ _ (by simp; exact htop), List.getElem_map,
    List.getD_eq_getElem _ _ htop]

section DetCylEq
attribute [local irreducible] letterCrossOutDet

private lemma lcRunOut_det_cyl'_eq (idx : Lemma107Idx) (st : LetterCrossStripOut) :
    (letterCrossDet idx st).cyl' =
      (letterCrossOutDet idx (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)
        (letterCrossSphereDet idx (letterCrossCropDet idx)
          (letterCrossRectDet idx (letterCrossCropDet idx) st)
          (letterCrossRefineDet (letterCrossCropDet idx)
            (letterCrossRectDet idx (letterCrossCropDet idx) st)))).cyl' := by
  unfold letterCrossDet; rfl
end DetCylEq

private lemma lcRunOut_out_fields_gen (idx : Lemma107Idx) (cr : LetterCrossCropDet)
    (rc2 : LetterCrossRectDet) (sp : LetterCrossSphereDet)
    (hDL : sp.D.length = 3 * idx.n + 2)
    (hGamLt : ∀ f ∈ sp.Γ.getD (3 * idx.n + 1) [], f < sp.A_sph.F) :
    let G := idx.S.graph
    let out := letterCrossOutDet idx cr rc2 sp
    let portsMask := markListMask G.n out.opening
    let topDMask := markListMask G.n ((sp.D.map Cycle.verts).getD (3 * idx.n + 1) [])
    let topNodeMask := markListMask G.n
      ((sp.Γ.getD (3 * idx.n + 1) []).map fun f => (nodeMapLabEnc sp.A_sph).getD f 0 - 1)
    let rays := List.ofFn fun k : Fin idx.n => idx.P (idx.gap k)
    out.voutMask = bandVoutMaskDet G.n cr.vMask_g (markListMask G.n rc2.Zl) rc2.rectVMask portsMask ∧
    out.eoutMask = bandEoutMaskDet G cr.eMask_g (markListMask G.n rc2.Zl) rc2.rectEMask ∧
    out.cut = (rays.map fun P => bandCutDet P portsMask) ∧
    out.join = (rays.map fun P => bandJoinDet P (bandCutDet P portsMask) topDMask topNodeMask) ∧
    out.sel = bandSelDet rc2.selAll idx.n ∧
    out.holeVMask = orMasks G.n sp.coreVTop out.voutMask ∧
    out.holeEMask = orMasks G.m sp.coreETop out.eoutMask := by
  dsimp only
  have hDTop : (sp.D.map Cycle.verts).getD (3 * idx.n + 1) [] =
      (sp.D.getD (3 * idx.n + 1) ⟨[], []⟩).verts :=
    lcRunOut_dvs_getD_top sp.D (by wr_omega)
  have hTN : markListMask idx.S.graph.n
      ((sp.Γ.getD (3 * idx.n + 1) []).map fun f => (nodeMapLabEnc sp.A_sph).getD f 0 - 1) =
      markListMask idx.S.graph.n
        ((lcFlagsFin sp.A_sph (sp.Γ.getD (3 * idx.n + 1) [])).map fun z => sp.A_sph.labN z.1 - 1) :=
    lcRunOut_topNodeMask_eq sp.A_sph _ idx.S.graph.n hGamLt
  refine ⟨rfl, rfl, ?_, ?_, rfl, rfl, rfl⟩
  · have hcutDef : (letterCrossOutDet idx cr rc2 sp).cut =
        (List.range idx.n).map fun k =>
          if h : k < idx.n then
            bandCutDet (idx.P (idx.gap ⟨k, h⟩))
              (markListMask idx.S.graph.n (letterCrossOutDet idx cr rc2 sp).opening)
          else 0 := rfl
    rw [hcutDef]
    apply List.ext_getElem (by simp)
    intro k hk1 hk2
    have hk : k < idx.n := by simpa using hk2
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, hk, ↓reduceDIte]
  · have hjoinDef : (letterCrossOutDet idx cr rc2 sp).join =
        (List.range idx.n).map fun k =>
          if h : k < idx.n then
            bandJoinDet (idx.P (idx.gap ⟨k, h⟩))
              ((letterCrossOutDet idx cr rc2 sp).cut.getD k 0)
              (markListMask idx.S.graph.n (sp.D.getD (3 * idx.n + 1) ⟨[], []⟩).verts)
              (markListMask idx.S.graph.n
                ((lcFlagsFin sp.A_sph (sp.Γ.getD (3 * idx.n + 1) [])).map fun z =>
                  sp.A_sph.labN z.1 - 1))
          else 0 := rfl
    have hcutGet : ∀ k (hk : k < idx.n),
        (letterCrossOutDet idx cr rc2 sp).cut.getD k 0 =
          bandCutDet (idx.P (idx.gap ⟨k, hk⟩))
            (markListMask idx.S.graph.n (letterCrossOutDet idx cr rc2 sp).opening) := fun k hk => by
      have hcutDef : (letterCrossOutDet idx cr rc2 sp).cut =
          (List.range idx.n).map fun j =>
            if h : j < idx.n then
              bandCutDet (idx.P (idx.gap ⟨j, h⟩))
                (markListMask idx.S.graph.n (letterCrossOutDet idx cr rc2 sp).opening)
            else 0 := rfl
      rw [hcutDef, List.getD_eq_getElem _ 0 (by simp; exact hk)]
      simp [hk]
    rw [hjoinDef]
    apply List.ext_getElem (by simp)
    intro k hk1 hk2
    have hk : k < idx.n := by simpa using hk2
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, hk, ↓reduceDIte]
    congr 1
    · exact hcutGet k hk
    · exact congrArg (markListMask idx.S.graph.n) hDTop.symm
    · exact hTN.symm

lemma lcRunOut_out_fields (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (hDL : (letterCrossSphereDet idx (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st))).D.length = 3 * idx.n + 2)
    (hGamLt : ∀ f ∈ (letterCrossSphereDet idx (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st))).Γ.getD (3 * idx.n + 1) [],
      f < (letterCrossSphereDet idx (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)
        (letterCrossRefineDet (letterCrossCropDet idx)
          (letterCrossRectDet idx (letterCrossCropDet idx) st))).A_sph.F) :
    let G := idx.S.graph
    let cr := letterCrossCropDet idx
    let rc2 := letterCrossRectDet idx cr st
    let rf := letterCrossRefineDet cr rc2
    let sp := letterCrossSphereDet idx cr rc2 rf
    let out := letterCrossOutDet idx cr rc2 sp
    let portsMask := markListMask G.n out.opening
    let topDMask := markListMask G.n ((sp.D.map Cycle.verts).getD (3 * idx.n + 1) [])
    let topNodeMask := markListMask G.n
      ((sp.Γ.getD (3 * idx.n + 1) []).map fun f => (nodeMapLabEnc sp.A_sph).getD f 0 - 1)
    let rays := List.ofFn fun k : Fin idx.n => idx.P (idx.gap k)
    out.voutMask = bandVoutMaskDet G.n cr.vMask_g (markListMask G.n rc2.Zl) rc2.rectVMask portsMask ∧
    out.eoutMask = bandEoutMaskDet G cr.eMask_g (markListMask G.n rc2.Zl) rc2.rectEMask ∧
    out.cut = (rays.map fun P => bandCutDet P portsMask) ∧
    out.join = (rays.map fun P => bandJoinDet P (bandCutDet P portsMask) topDMask topNodeMask) ∧
    out.sel = bandSelDet rc2.selAll idx.n ∧
    out.holeVMask = orMasks G.n sp.coreVTop out.voutMask ∧
    out.holeEMask = orMasks G.m sp.coreETop out.eoutMask ∧
    (letterCrossDet idx st).cyl' = out.cyl' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ :=
    lcRunOut_out_fields_gen idx (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)
      (letterCrossSphereDet idx (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)
        (letterCrossRefineDet (letterCrossCropDet idx)
          (letterCrossRectDet idx (letterCrossCropDet idx) st))) hDL hGamLt
  exact ⟨h1, h2, h3, h4, h5, h6, h7, lcRunOut_det_cyl'_eq idx st⟩

/-! ## 3. Bump-Allocator Layout, Block Collapse, and Space/Cost Budgets -/

/-- Pre-cylinder bump-buffer length `[hp + 2, hpCyl)`. -/
@[expose] def lcRunOutPreCylLen (opLen nV mE n : ℕ) : ℕ :=
  opLen + 4 * nV + 3 * mE + 3 * n + 7

/-- Upper bound on post-cylinder emit buffer length `[vCyl, vEnd)`. -/
@[expose] def lcRunOutPostCylCap (cylSpace hLen cylLen : ℕ) : ℕ :=
  cylSpace + 2 * hLen + 13 * cylLen + 9

lemma lcRunOut_split_free_all (hp opLen nV mE n cylSpace postCap rem totalSpace : ℕ)
    (hle : 2 + lcRunOutPreCylLen opLen nV mE n + cylSpace + postCap ≤ totalSpace) :
    let p0 := hp + 2
    let p1 := p0 + opLen
    let p2 := p1 + nV
    let p3 := p2 + mE
    let p4 := p3 + mE
    let p5 := p4 + nV
    let p6 := p5 + mE
    let p7 := p6 + nV
    let p8 := p7 + nV
    let p9 := p8 + n
    let p10 := p9 + n
    let p11 := p10 + n
    let hpCyl := p11 + 7
    let tail := totalSpace - (2 + lcRunOutPreCylLen opLen nV mE n + cylSpace + postCap)
    Assn.free hp (totalSpace + rem) =
      Assn.free hp 2 *
      Assn.free p0 opLen * Assn.free p1 nV *
      Assn.free p2 mE * Assn.free p3 mE *
      Assn.free p4 nV * Assn.free p5 mE *
      Assn.free p6 nV * Assn.free p7 nV *
      Assn.free p8 n * Assn.free p9 n * Assn.free p10 n *
      Assn.free p11 7 *
      Assn.free hpCyl (cylSpace + (postCap + rem)) *
      Assn.free (hpCyl + (cylSpace + (postCap + rem))) tail := by
  dsimp only [lcRunOutPreCylLen] at hle ⊢
  rw [show totalSpace + rem =
      (((((((((((((2 + opLen) + nV) + mE) + mE) + nV) + mE) + nV) + nV) + n) + n) + n) + 7) +
        (cylSpace + (postCap + rem))) +
        (totalSpace - (2 + (opLen + 4 * nV + 3 * mE + 3 * n + 7) + cylSpace + postCap)) by wr_omega]
  simp only [assn_free_split]
  have h1 : hp + (2 + opLen) = hp + 2 + opLen := by wr_omega
  have h2 : hp + (2 + opLen + nV) = hp + 2 + opLen + nV := by wr_omega
  have h3 : hp + (2 + opLen + nV + mE) = hp + 2 + opLen + nV + mE := by wr_omega
  have h4 : hp + (2 + opLen + nV + mE + mE) = hp + 2 + opLen + nV + mE + mE := by wr_omega
  have h5 : hp + (2 + opLen + nV + mE + mE + nV) = hp + 2 + opLen + nV + mE + mE + nV := by wr_omega
  have h6 : hp + (2 + opLen + nV + mE + mE + nV + mE) =
      hp + 2 + opLen + nV + mE + mE + nV + mE := by wr_omega
  have h7 : hp + (2 + opLen + nV + mE + mE + nV + mE + nV) =
      hp + 2 + opLen + nV + mE + mE + nV + mE + nV := by wr_omega
  have h8 : hp + (2 + opLen + nV + mE + mE + nV + mE + nV + nV) =
      hp + 2 + opLen + nV + mE + mE + nV + mE + nV + nV := by wr_omega
  have h9 : hp + (2 + opLen + nV + mE + mE + nV + mE + nV + nV + n) =
      hp + 2 + opLen + nV + mE + mE + nV + mE + nV + nV + n := by wr_omega
  have h10 : hp + (2 + opLen + nV + mE + mE + nV + mE + nV + nV + n + n) =
      hp + 2 + opLen + nV + mE + mE + nV + mE + nV + nV + n + n := by wr_omega
  have h11 : hp + (2 + opLen + nV + mE + mE + nV + mE + nV + nV + n + n + n) =
      hp + 2 + opLen + nV + mE + mE + nV + mE + nV + nV + n + n + n := by wr_omega
  have h12 : hp + (2 + opLen + nV + mE + mE + nV + mE + nV + nV + n + n + n + 7) =
      hp + 2 + opLen + nV + mE + mE + nV + mE + nV + nV + n + n + n + 7 := by wr_omega
  have h13 : hp + (2 + opLen + nV + mE + mE + nV + mE + nV + nV + n + n + n + 7 +
      (cylSpace + (postCap + rem))) =
      hp + 2 + opLen + nV + mE + mE + nV + mE + nV + nV + n + n + n + 7 +
        (cylSpace + (postCap + rem)) := by wr_omega
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]

lemma lcRunOut_split_free_post (vCyl emitSpace postCap rem : ℕ) (hle : emitSpace ≤ postCap) :
    Assn.free vCyl (postCap + rem) =
      Assn.free vCyl emitSpace *
      Assn.free (vCyl + emitSpace) rem *
      Assn.free (vCyl + emitSpace + rem) (postCap - emitSpace) := by
  rw [show postCap + rem = (emitSpace + rem) + (postCap - emitSpace) by wr_omega,
    assn_free_split, assn_free_split]
  have h1 : vCyl + (emitSpace + rem) = vCyl + emitSpace + rem := by wr_omega
  rw [h1]

lemma lcRunOut_space_budget {opLen nV mE n cylLen sphLen hLen cyl'Len zlLen bLen vLen eLen : ℕ}
    (hopLe : opLen ≤ nV) (hnVLe : nV ≤ cylLen) (hmELe : mE ≤ cylLen)
    (hzlLe : zlLen ≤ nV) (hvLe : vLen ≤ nV) (heLe : eLen ≤ mE)
    (hbLe : bLen ≤ hLen + vLen + eLen)
    (hcyl'Le : cyl'Len ≤ lcRunChildCylSpace n cylLen sphLen n) :
    let cylSpace := lcRunChildCylSpace n cylLen sphLen n
    let pre := lcRunOutPreCylLen opLen nV mE n
    let postCap := lcRunOutPostCylCap cylSpace hLen cylLen
    let emitSp := (3 * nV + 3 * mE + 2 + bLen) + (7 + zlLen + bLen + vLen + eLen + cyl'Len)
    emitSp ≤ postCap ∧
    2 + pre + cylSpace + postCap ≤
      2 * cylSpace + 2 * hLen + 30 * cylLen + 10 * n + 100 := by
  dsimp only [lcRunOutPreCylLen, lcRunOutPostCylCap]
  wr_omega

lemma lcRunOut_cost_budget {opLen nV mE n cylLen sphLen hLen dTopLen gTopLen raysSum cyl'Len : ℕ}
    (hopLe : opLen ≤ nV) (hnVLe : nV ≤ cylLen) (hmELe : mE ≤ cylLen)
    (hdTopLe : dTopLen ≤ sphLen) (hgTopLe : gTopLen ≤ sphLen)
    (hraysLe : raysSum ≤ cylLen)
    (hcyl'Le : cyl'Len ≤ lcRunChildCylSpace n cylLen sphLen n) :
    let cylCost := lcRunChildCylCost n cylLen sphLen n
    lcRunOutOpeningCost nV opLen +
      lcRunOutMasksCost nV mE +
      lcRunOutTopMasksCost nV dTopLen gTopLen +
      lcRunOutCJSCost n raysSum +
      cylCost +
      lcRunOutEmitCost nV mE hLen cyl'Len + 600 ≤
      3 * cylCost + 1000 * hLen + 3000 * cylLen + 1000 * n + 5000 := by
  dsimp only [lcRunOutOpeningCost, lcRunOutMasksCost, lcRunOutTopMasksCost,
    lcRunOutCJSCost, lcRunOutEmitCost, lcRunChildCylCost, lcRunChildCylSpace] at hcyl'Le ⊢
  wr_nlinarith

lemma lcRunOut_free_le_gc (a n : ℕ) : Assn.free a n ≤ Assn.gc :=
  Assn.NoDebt.le_gc (Assn.noDebt_list a (List.replicate n 0))

lemma lcRunOut_encParts5_length (w0 w1 w2 w3 w4 : List ℕ) :
    (encParts [w0, w1, w2, w3, w4]).length =
      7 + w0.length + w1.length + w2.length + w3.length + w4.length := by
  rw [encParts_length]
  simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil]
  wr_omega

end

end MinorDecomp
