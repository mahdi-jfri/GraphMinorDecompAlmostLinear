/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunHostBridgeC
public import MinorDecomp.Nest.BandAlgoLetterHandleRunHostDoEmit
import MinorDecomp.Surface.PasteMain
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (e) Top-Level Bridge, Part D (`BandAlgoLetterHandleRunHostBridgeD`)

Call 5 (`lhRunHostDoEmit`) input constructor (`lhRunHostMkEmitIn`, `LhRunHostCtx.doEmitIn`),
pure paste-size and cell-encoding bounds (`letterPasteRingDet_F_le`, `emit_rest_enc_le`),
output-rendition equality (`doEmit_hostRend : (c.doEmitIn pFinal).hostRend = c.hs.H`), and the
Call 5 `Ok` + `ptHost.Fits` proof (`doEmit_ok`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

attribute [local irreducible]
  letterHandleCropDet letterHandleRectDet letterRefineDet letterHandleSphereDet letterHandleHostDet
  lhRunHostSize lhRunHostSpace lhRunHostCost lcPeelDet lhFarCycleDet letterPasteRingDet
  lhRunHostB lhRunHostPcs lhRunHostFarA lhRunHostFarR lhRunHostNear
  lhRunHostCorners lhRunHostEdgeLists

@[expose] public section

/-! ## 1. Pure Helpers for Pasted Map Size, Emitted Cells, and Host Rendition Encoding -/

private lemma lcPasteNDet_F_le (M₁ M₂ : NodeMap) (x₁ x₂ : ℕ) :
    (lcPasteNDet M₁ M₂ x₁ x₂).1.F ≤ M₁.F + M₂.F := by
  unfold lcPasteNDet
  split_ifs with h
  · have hc1 := surfCount_le (M₁.outFace ⟨x₁, h.choose⟩) M₁.F
    have hc2 := surfCount_le (M₂.outFace ⟨x₂, h.choose_spec.choose⟩) M₂.F
    change surfCount _ M₁.F + surfCount _ M₂.F ≤ M₁.F + M₂.F
    wr_omega
  · simp only; wr_omega

private lemma foldl_pasteStep_F_le (pcs : List (ℕ × NodeMap × ℕ))
    (init : NodeMap × (ℕ → ℕ) × List (ℕ → ℕ)) :
    (pcs.foldl letterPasteStepDet init).1.F ≤
      init.1.F + (pcs.map fun pc => pc.2.1.F).sum := by
  induction pcs generalizing init with
  | nil => simp
  | cons pc rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have h1 := ih (letterPasteStepDet init pc)
    have h2 : (letterPasteStepDet init pc).1.F ≤ init.1.F + pc.2.1.F :=
      lcPasteNDet_F_le init.1 pc.2.1 (init.2.1 pc.1) pc.2.2
    wr_omega

theorem letterPasteRingDet_F_le (B : NodeMap) (pcs : List (ℕ × NodeMap × ℕ)) :
    (letterPasteRingDet B pcs).1.F ≤ lhRunPasteTotF B pcs := by
  unfold letterPasteRingDet lhRunPasteTotF
  exact foldl_pasteStep_F_le pcs (B, id, [])

theorem nodeMap_encode_length_eq (M : NodeMap) : M.encode.length = 1 + 4 * M.F := by
  simp only [NodeMap.encode, Map.encode, List.length_append, List.length_cons, List.length_ofFn]
  wr_omega

private lemma range_map_getD {F z : ℕ} {f : ℕ → ℕ} (hz : z < F) :
    ((List.range F).map f).getD z 0 = f z := by
  have hlt : z < ((List.range F).map f).length := by simp [hz]
  rw [List.getD_eq_getElem _ 0 hlt, List.getElem_map, List.getElem_range]

private lemma lhFarCells_mp_congr (cs : List Cell) (fAs fBs side otn : List ℕ)
    (F : ℕ) (f : ℕ → ℕ)
    (hfAsL : fAs.length = cs.length) (hfBsL : fBs.length = cs.length)
    (hfAsB : ∀ u ∈ fAs, u < otn.length) (hfBsB : ∀ u ∈ fBs, u < otn.length)
    (hotnB : ∀ u ∈ otn, u < F) :
    lhFarCells cs fAs fBs side otn (fun z => ((List.range F).map f).getD z 0) =
    lhFarCells cs fAs fBs side otn f := by
  unfold lhFarCells
  refine List.map_congr_left fun k hk => ?_
  have hklt : k < cs.length := List.mem_range.mp (List.mem_of_mem_filter hk)
  have hA : fAs.getD k 0 < otn.length := by
    rw [List.getD_eq_getElem _ 0 (by wr_omega)]; exact hfAsB _ (List.getElem_mem _)
  have hB : fBs.getD k 0 < otn.length := by
    rw [List.getD_eq_getElem _ 0 (by wr_omega)]; exact hfBsB _ (List.getElem_mem _)
  have hidx : (if side.getD (fAs.getD k 0) 0 = 1 then fAs.getD k 0 else fBs.getD k 0) <
      otn.length := by
    split_ifs <;> assumption
  have hz : otn.getD (if side.getD (fAs.getD k 0) 0 = 1 then fAs.getD k 0 else fBs.getD k 0) 0 <
      F := by
    rw [List.getD_eq_getElem _ 0 hidx]; exact hotnB _ (List.getElem_mem _)
  dsimp only
  rw [range_map_getD hz]

private lemma lhFarCells_length_le (cs : List Cell) (fAs fBs side otn : List ℕ) (mp : ℕ → ℕ) :
    (lhFarCells cs fAs fBs side otn mp).length ≤ cs.length := by
  unfold lhFarCells
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

private lemma lhHostRend_encode_length (M : NodeMap) (outer holeFace : ℕ)
    (top : List ℕ) (rest : List Cell) :
    (lhHostRend M outer ⟨top, top, [], holeFace⟩ rest).H.encode.length =
      4 * M.F + 2 * top.length + (rest.flatMap Cell.encode).length + 8 := by
  simp only [lhHostRend, Rendition.encode, nodeMap_encode_length_eq, List.flatMap_cons,
    Cell.encode, encList, List.length_append, List.length_cons, List.length_nil]
  wr_omega

/-! ## 2. Call 5 (`lhRunHostDoEmit`) Input Constructor and `hostRend = hs.H` -/

/-- Polymorphic builder for `LhRunHostDoEmitIn` (keeps `farA..nearP` and `res` opaque to the
kernel). -/
def lhRunHostMkEmitIn (ptCrop : LhRunCropPtrs) (pr0 pr1 : LhRunRectPtrs)
    (ptRef : LhRunRefinePtrs) (ptSp : LhRunSpherePtrs) (hp S pFinal : ℕ)
    (cropD rcAD rcBD rfAD rfRAD rfRBD spD : List ℕ)
    (outerOut : ℕ) (outerCells rc0Cells rc1Cells sphCells : List Cell)
    (rfAFa rfAFb rfR0Fa rfR0Fb rfR1Fa rfR1Fb sphFa : List ℕ)
    (A_sph : NodeMap) (Γ_raw : List ℕ)
    (farA farRA farRB nearP : NodeMap × List ℕ × List ℕ × ℕ)
    (res : NodeMap × (ℕ → ℕ) × List (ℕ → ℕ)) : LhRunHostDoEmitIn :=
  let pBuf := hp + 16
  let mpA := (List.range farA.1.F).map (res.2.2.getD 0 id)
  let mpRA := (List.range farRA.1.F).map (res.2.2.getD 1 id)
  let mpRB := (List.range farRB.1.F).map (res.2.2.getD 2 id)
  let mpN := (List.range nearP.1.F).map (res.2.2.getD 3 id)
  let pMpA := pBuf + 770 * S + 4
  let pMpRA := pMpA + farA.1.F
  let pMpRB := pMpRA + farRA.1.F
  let pMpN := pMpRB + farRB.1.F
  let near : LcRunHostEmitNearIn :=
    { A_sph := A_sph
      Γ_top := lcFlagsFin A_sph Γ_raw
      sphCells := sphCells
      sphFA := sphFa
      sideN := nearP.2.1
      otnN := nearP.2.2.1
      mpN := mpN
      capCells := 20 * S }
  let nearD : LhRunHostEmitNearDIn :=
    { near := near
      spD := spD
      pSpD := ptSp.pDesc
      pSphLb := ptSp.pSphLb
      pGamTop := ptSp.pGamTop
      pSphPF := ptSp.pSCPF
      pSphPO := ptSp.pSCPO
      pSphVF := ptSp.pSCVF
      pSphVO := ptSp.pSCVO
      pSphEF := ptSp.pSCEF
      pSphEO := ptSp.pSCEO
      pSphFA := ptSp.pSCFA
      pSideN := pBuf + 740 * S
      pOtnN := pBuf + 742 * S
      pMpN := pMpN
      pTop := pBuf + 2881 * S
      pSphFB := pBuf + 2882 * S
      pCur := hp + 8
      pCells := pBuf + 2883 * S }
  let emN := near.emN
  let encN := emN.flatMap Cell.encode
  let bA : LhRunHostEmitOneIn :=
    { cellD := cropD, refD := rfAD, oNc := 9, oPF := 29
      cells := outerCells, fAs := rfAFa, fBs := rfAFb
      side := farA.2.1, otn := farA.2.2.1, mpTab := mpA
      pref := encN, cnt0 := emN.length, mOut := 20 * S - encN.length
      pCellD := ptCrop.pDesc, pRefD := ptRef.ann.pDesc
      pPF := ptCrop.pOCPF, pPO := ptCrop.pOCPO
      pVF := ptCrop.pOCVF, pVO := ptCrop.pOCVO
      pEF := ptCrop.pOCEF, pEO := ptCrop.pOCEO
      pFA := ptRef.ann.pFA, pFB := ptRef.ann.pFB
      pSide := pBuf + 560 * S, pOtn := pBuf + 562 * S, pMp := pMpA
      pCells := pBuf + 2883 * S, pCur := hp + 8 }
  let encA := bA.emitted.flatMap Cell.encode
  let bRA : LhRunHostEmitOneIn :=
    { cellD := rcAD, refD := rfRAD, oNc := 4, oPF := 26
      cells := rc0Cells, fAs := rfR0Fa, fBs := rfR0Fb
      side := farRA.2.1, otn := farRA.2.2.1, mpTab := mpRA
      pref := encN ++ encA, cnt0 := emN.length + bA.emitted.length
      mOut := (20 * S - encN.length) - encA.length
      pCellD := pr0.pDesc, pRefD := ptRef.recA.pDesc
      pPF := pr0.pRCPF, pPO := pr0.pRCPO
      pVF := pr0.pRCVF, pVO := pr0.pRCVO
      pEF := pr0.pRCEF, pEO := pr0.pRCEO
      pFA := ptRef.recA.pFA, pFB := ptRef.recA.pFB
      pSide := pBuf + 620 * S, pOtn := pBuf + 622 * S, pMp := pMpRA
      pCells := pBuf + 2883 * S, pCur := hp + 8 }
  let encRA := bRA.emitted.flatMap Cell.encode
  let bRB : LhRunHostEmitOneIn :=
    { cellD := rcBD, refD := rfRBD, oNc := 4, oPF := 26
      cells := rc1Cells, fAs := rfR1Fa, fBs := rfR1Fb
      side := farRB.2.1, otn := farRB.2.2.1, mpTab := mpRB
      pref := (encN ++ encA) ++ encRA
      cnt0 := emN.length + bA.emitted.length + bRA.emitted.length
      mOut := ((20 * S - encN.length) - encA.length) - encRA.length
      pCellD := pr1.pDesc, pRefD := ptRef.recB.pDesc
      pPF := pr1.pRCPF, pPO := pr1.pRCPO
      pVF := pr1.pRCVF, pVO := pr1.pRCVO
      pEF := pr1.pRCEF, pEO := pr1.pRCEO
      pFA := ptRef.recB.pFA, pFB := ptRef.recB.pFB
      pSide := pBuf + 680 * S, pOtn := pBuf + 682 * S, pMp := pMpRB
      pCells := pBuf + 2883 * S, pCur := hp + 8 }
  { cells := { nearD := nearD, far3 := ⟨bA, bRA, bRB⟩, pBuf := pBuf, S := S }
    H_map := res.1
    pHMap := pFinal
    outerOut := outerOut
    bdryN := nearP.2.2.2
    hp := hp }

/-- Call 5 (`lhRunHostDoEmit`) input record for `c : LhRunHostCtx`. -/
noncomputable def LhRunHostCtx.doEmitIn (c : LhRunHostCtx) (pFinal : ℕ) : LhRunHostDoEmitIn :=
  lhRunHostMkEmitIn c.ptCrop c.pr0 c.pr1 c.ptRef c.ptSp c.hp c.S pFinal
    (c.ptCrop.desc c.idx) (c.pr0.desc (c.rc 0)) (c.pr1.desc (c.rc 1))
    (c.ptRef.ann.desc c.cr.ring.M_out c.cr.ring.outerCells)
    (c.ptRef.recA.desc (c.rc 0).M_rect (c.rc 0).rectCells)
    (c.ptRef.recB.desc (c.rc 1).M_rect (c.rc 1).rectCells)
    (c.ptSp.desc c.idx c.sp)
    c.cr.ring.outer_out c.cr.ring.outerCells (c.rc 0).rectCells (c.rc 1).rectCells c.sp.sphCells
    c.rfA.faceAs c.rfA.faceBs (c.rfR 0).faceAs (c.rfR 0).faceBs
    (c.rfR 1).faceAs (c.rfR 1).faceBs c.sp.sphFaceAs
    c.sp.A_sph (c.sp.lv.Γ.getD (3 * c.idx.n + 1) [])
    (lhRunHostFarA c.idx c.st) (lhRunHostFarR c.idx c.st 0)
    (lhRunHostFarR c.idx c.st 1) (lhRunHostNear c.idx c.st)
    (letterPasteRingDet (lhRunHostB c.idx c.st) (lhRunHostPcs c.idx c.st))

theorem LhRunHostCtx.doEmit_rest (c : LhRunHostCtx) (hf : LhRunHostFacts c.idx c.st)
    (pFinal : ℕ) :
    (c.doEmitIn pFinal).cells.rest = lhRunHostRestCells c.idx c.st := by
  rcases hf.hFarA with ⟨_, hA⟩
  rcases hf.hFarR 0 with ⟨_, hR0⟩
  rcases hf.hFarR 1 with ⟨_, hR1⟩
  have hN := hf.hNear
  have h1 := lhFarCells_mp_congr c.sp.sphCells c.sp.sphFaceAs c.sp.sphFaceAs
    (lhRunHostNear c.idx c.st).2.1 (lhRunHostNear c.idx c.st).2.2.1
    (lhRunHostNear c.idx c.st).1.F
    ((letterPasteRingDet (lhRunHostB c.idx c.st) (lhRunHostPcs c.idx c.st)).2.2.getD 3 id)
    hN.2.2.2.2.2.2.2.2.2.2.2.2.1 hN.2.2.2.2.2.2.2.2.2.2.2.2.1
    (fun u hu => by rw [hN.2.2.2.2.2.2.2.2.2.2.1]; exact hN.2.2.2.2.2.2.2.2.2.2.2.2.2 u hu)
    (fun u hu => by rw [hN.2.2.2.2.2.2.2.2.2.2.1]; exact hN.2.2.2.2.2.2.2.2.2.2.2.2.2 u hu)
    hN.2.2.2.2.2.2.2.2.2.2.2.1
  have h2 := lhFarCells_mp_congr c.cr.ring.outerCells c.rfA.faceAs c.rfA.faceBs
    (lhRunHostFarA c.idx c.st).2.1 (lhRunHostFarA c.idx c.st).2.2.1
    (lhRunHostFarA c.idx c.st).1.F
    ((letterPasteRingDet (lhRunHostB c.idx c.st) (lhRunHostPcs c.idx c.st)).2.2.getD 0 id)
    hA.2.2.2.2.2.2.2.2.2.2.2.1 hA.2.2.2.2.2.2.2.2.2.2.2.2.1
    (fun u hu => by rw [hA.2.2.2.2.2.2.2.2.1]; exact hA.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u hu)
    (fun u hu => by rw [hA.2.2.2.2.2.2.2.2.1]; exact hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2 u hu)
    hA.2.2.2.2.2.2.2.2.2.1
  have h3 := lhFarCells_mp_congr (c.rc 0).rectCells (c.rfR 0).faceAs (c.rfR 0).faceBs
    (lhRunHostFarR c.idx c.st 0).2.1 (lhRunHostFarR c.idx c.st 0).2.2.1
    (lhRunHostFarR c.idx c.st 0).1.F
    ((letterPasteRingDet (lhRunHostB c.idx c.st) (lhRunHostPcs c.idx c.st)).2.2.getD 1 id)
    hR0.2.2.2.2.2.2.2.2.2.2.1 hR0.2.2.2.2.2.2.2.2.2.2.2.1
    (fun u hu => by rw [hR0.2.2.2.2.2.2.2.2.1]; exact hR0.2.2.2.2.2.2.2.2.2.2.2.2.1 u hu)
    (fun u hu => by rw [hR0.2.2.2.2.2.2.2.2.1]; exact hR0.2.2.2.2.2.2.2.2.2.2.2.2.2 u hu)
    hR0.2.2.2.2.2.2.2.2.2.1
  have h4 := lhFarCells_mp_congr (c.rc 1).rectCells (c.rfR 1).faceAs (c.rfR 1).faceBs
    (lhRunHostFarR c.idx c.st 1).2.1 (lhRunHostFarR c.idx c.st 1).2.2.1
    (lhRunHostFarR c.idx c.st 1).1.F
    ((letterPasteRingDet (lhRunHostB c.idx c.st) (lhRunHostPcs c.idx c.st)).2.2.getD 2 id)
    hR1.2.2.2.2.2.2.2.2.2.2.1 hR1.2.2.2.2.2.2.2.2.2.2.2.1
    (fun u hu => by rw [hR1.2.2.2.2.2.2.2.2.1]; exact hR1.2.2.2.2.2.2.2.2.2.2.2.2.1 u hu)
    (fun u hu => by rw [hR1.2.2.2.2.2.2.2.2.1]; exact hR1.2.2.2.2.2.2.2.2.2.2.2.2.2 u hu)
    hR1.2.2.2.2.2.2.2.2.2.1
  unfold doEmitIn lhRunHostMkEmitIn LhRunHostEmitCellsIn.rest LcRunHostEmitNearIn.emN
    LhRunHostEmitFar3In.emitted LhRunHostEmitOneIn.emitted lhRunHostRestCells
  dsimp only
  rw [h1, h2, h3, h4]
  simp only [List.append_assoc]

theorem LhRunHostCtx.doEmit_outerH (c : LhRunHostCtx) (hf : LhRunHostFacts c.idx c.st)
    (pFinal : ℕ) :
    (c.doEmitIn pFinal).rendIn.outerH =
      ((letterPasteRingDet (lhRunHostB c.idx c.st) (lhRunHostPcs c.idx c.st)).2.2.getD 0 id)
        ((lhRunHostFarA c.idx c.st).2.2.1.getD c.cr.ring.outer_out 0) := by
  rcases hf.hFarA with ⟨_, hA⟩
  have hlt : c.cr.ring.outer_out < (lhRunHostFarA c.idx c.st).2.2.1.length := by
    rw [hA.2.2.2.2.2.2.2.2.1]; exact hA.2.2.2.2.2.2.2.2.2.2.1
  have hz : (lhRunHostFarA c.idx c.st).2.2.1.getD c.cr.ring.outer_out 0 <
      (lhRunHostFarA c.idx c.st).1.F := by
    rw [List.getD_eq_getElem _ 0 hlt]; exact hA.2.2.2.2.2.2.2.2.2.1 _ (List.getElem_mem _)
  unfold doEmitIn lhRunHostMkEmitIn LhRunHostDoEmitIn.rendIn LcRunHostEmitRendIn.outerH
  dsimp only
  exact range_map_getD hz

theorem LhRunHostCtx.doEmit_holeH (c : LhRunHostCtx) (hf : LhRunHostFacts c.idx c.st)
    (pFinal : ℕ) :
    (c.doEmitIn pFinal).rendIn.holeH =
      ((letterPasteRingDet (lhRunHostB c.idx c.st) (lhRunHostPcs c.idx c.st)).2.2.getD 3 id)
        (lhRunHostNear c.idx c.st).2.2.2 := by
  have hz : (lhRunHostNear c.idx c.st).2.2.2 < (lhRunHostNear c.idx c.st).1.F :=
    hf.hNear.2.2.2.2.2.2.2.2.1
  unfold doEmitIn lhRunHostMkEmitIn LhRunHostDoEmitIn.rendIn LcRunHostEmitRendIn.holeH
  dsimp only
  exact range_map_getD hz

theorem LhRunHostCtx.doEmit_hostRend (c : LhRunHostCtx) (hf : LhRunHostFacts c.idx c.st)
    (pFinal : ℕ) :
    (c.doEmitIn pFinal).hostRend = c.hs.H := by
  have hrest := c.doEmit_rest hf pFinal
  have hout := c.doEmit_outerH hf pFinal
  have hhol := c.doEmit_holeH hf pFinal
  have htop : (c.doEmitIn pFinal).cells.nearD.near.topNodes = lhRunHostTopNodes c.idx c.st := rfl
  have hH : c.hs.H = (lhHostRend
      (letterPasteRingDet (lhRunHostB c.idx c.st) (lhRunHostPcs c.idx c.st)).1
      (((letterPasteRingDet (lhRunHostB c.idx c.st) (lhRunHostPcs c.idx c.st)).2.2.getD 0 id)
        ((lhRunHostFarA c.idx c.st).2.2.1.getD c.cr.ring.outer_out 0))
      ⟨lhRunHostTopNodes c.idx c.st, lhRunHostTopNodes c.idx c.st, [],
       ((letterPasteRingDet (lhRunHostB c.idx c.st) (lhRunHostPcs c.idx c.st)).2.2.getD 3 id)
         (lhRunHostNear c.idx c.st).2.2.2⟩
      (lhRunHostRestCells c.idx c.st)).H := hf.hPaste.2.1
  rw [hH]
  unfold LhRunHostDoEmitIn.hostRend LcRunHostEmitRendIn.hostRend
  rw [hout, hhol]
  change (lhHostRend _ _
    ⟨(c.doEmitIn pFinal).cells.nearD.near.topNodes, (c.doEmitIn pFinal).cells.nearD.near.topNodes,
     [], _⟩ (c.doEmitIn pFinal).cells.rest).H = _
  rw [htop, hrest]
  rfl

/-! ## 3. Size Bounds, `doEmit_ok`, and `ptHost_fits` -/

private lemma enc4_le_4S {eN eA eRA eRB n1 n2 n3 n4 a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 S : ℕ}
    (h1 : eN ≤ 4 * n1 + n2 + n3 + n4) (h2 : eA ≤ 4 * a1 + a2 + a3 + a4)
    (h3 : eRA ≤ 4 * b1 + b2 + b3 + b4) (h4 : eRB ≤ 4 * c1 + c2 + c3 + c4)
    (hS : (a1 + a2 + a3 + a4) + (b1 + b2 + b3 + b4) + (c1 + c2 + c3 + c4) + (n1 + n2 + n3 + n4) ≤ S) :
    eN + eA + eRA + eRB ≤ 4 * S := by wr_omega

theorem LhRunHostCtx.emit_rest_enc_le (c : LhRunHostCtx) (pFinal : ℕ) :
    ((c.doEmitIn pFinal).cells.nearD.near.emN.flatMap Cell.encode).length +
    ((c.doEmitIn pFinal).cells.far3.bA.emitted.flatMap Cell.encode).length +
    ((c.doEmitIn pFinal).cells.far3.bRA.emitted.flatMap Cell.encode).length +
    ((c.doEmitIn pFinal).cells.far3.bRB.emitted.flatMap Cell.encode).length ≤ 4 * c.S := by
  have hSz := (lhRunHostSize_bounds c.idx c.st).2.2.2.2.2.1
  dsimp only at hSz
  have hN : ((c.doEmitIn pFinal).cells.nearD.near.emN.flatMap Cell.encode).length ≤
      4 * c.sp.sphCells.length + (c.sp.sphCells.map Cell.ports).flatten.length +
      (c.sp.sphCells.map Cell.verts).flatten.length + (c.sp.sphCells.map Cell.edges).flatten.length :=
    lhFarCells_encode_length_le _ _ _ _ _ _
  have hA : ((c.doEmitIn pFinal).cells.far3.bA.emitted.flatMap Cell.encode).length ≤
      4 * c.cr.ring.outerCells.length + (c.cr.ring.outerCells.map Cell.ports).flatten.length +
      (c.cr.ring.outerCells.map Cell.verts).flatten.length +
      (c.cr.ring.outerCells.map Cell.edges).flatten.length :=
    lhFarCells_encode_length_le _ _ _ _ _ _
  have hRA : ((c.doEmitIn pFinal).cells.far3.bRA.emitted.flatMap Cell.encode).length ≤
      4 * (c.rc 0).rectCells.length + ((c.rc 0).rectCells.map Cell.ports).flatten.length +
      ((c.rc 0).rectCells.map Cell.verts).flatten.length +
      ((c.rc 0).rectCells.map Cell.edges).flatten.length :=
    lhFarCells_encode_length_le _ _ _ _ _ _
  have hRB : ((c.doEmitIn pFinal).cells.far3.bRB.emitted.flatMap Cell.encode).length ≤
      4 * (c.rc 1).rectCells.length + ((c.rc 1).rectCells.map Cell.ports).flatten.length +
      ((c.rc 1).rectCells.map Cell.verts).flatten.length +
      ((c.rc 1).rectCells.map Cell.edges).flatten.length :=
    lhFarCells_encode_length_le _ _ _ _ _ _
  exact enc4_le_4S hN hA hRA hRB hSz

private lemma buf_plus_lt {hp S k len w : ℕ} (hk : k ≤ 742) (hl : len ≤ S)
    (hHeap : hp + (16 + 3203 * S) < 2 ^ w) :
    hp + 16 + k * S + len < 2 ^ w := by
  have : k * S ≤ 742 * S := Nat.mul_le_mul_right S hk
  wr_omega

private lemma le_of_add4_1 {a b c d S : ℕ} (h : a + b + c + d ≤ S) : a ≤ S := by wr_omega
private lemma le_of_add4_2 {a b c d S : ℕ} (h : a + b + c + d ≤ S) : b ≤ S := by wr_omega
private lemma le_of_add4_3 {a b c d S : ℕ} (h : a + b + c + d ≤ S) : c ≤ S := by wr_omega
private lemma le_of_add4_4 {a b c d S : ℕ} (h : a + b + c + d ≤ S) : d ≤ S := by wr_omega
private lemma cellFlat_sum4_le {a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 d1 d2 d3 d4 S : ℕ}
    (h : (a1 + a2 + a3 + a4) + (b1 + b2 + b3 + b4) + (c1 + c2 + c3 + c4) + (d1 + d2 + d3 + d4) ≤ S) :
    d1 + a1 + b1 + c1 ≤ S := by wr_omega
private lemma lt_2w_of_le_21S {x S hp w : ℕ} (hx : x < 21 * S)
    (hHeap : hp + (16 + 3203 * S) < 2 ^ w) : x < 2 ^ w := by wr_omega
private lemma lt_2w_of_le_S1 {x S hp w : ℕ} (hS12 : 12 ≤ S) (hx : x ≤ S)
    (hHeap : hp + (16 + 3203 * S) < 2 ^ w) : x + 1 < 2 ^ w := by wr_omega
private lemma hpHM_lt_of_ret {pFinal len ret hp S w : ℕ}
    (hFinal : pFinal + len ≤ ret) (hRet : ret ≤ hp + 16 + 781 * S + 2100 * S)
    (hHeap : hp + (16 + 3203 * S) < 2 ^ w) : pFinal + len < 2 ^ w := by wr_omega
private lemma hpHE_lt_of_le {a b cap W : ℕ} (hb : b ≤ cap) (h : a + cap < W) :
    a + b < W := by wr_omega
private lemma restEnc_le_20S {a b c d S : ℕ} (h : a + b + c + d ≤ 4 * S) :
    a + b + c + d ≤ 20 * S := by wr_omega
private lemma restLen_le_S {mN mA mRA mRB nN nA nRA nRB S : ℕ}
    (h1 : mN ≤ nN) (h2 : mA ≤ nA) (h3 : mRA ≤ nRA) (h4 : mRB ≤ nRB)
    (hS : nN + nA + nRA + nRB ≤ S) : mN + (mA + mRA + mRB) ≤ S := by wr_omega
private lemma desc_ge_of_eq {n k m : ℕ} (h1 : n = m) (h2 : k ≤ m) : k ≤ n := by wr_omega
private lemma desc_lt_of_eq {n k m : ℕ} (h1 : n = m) (h2 : k < m) : k < n := by wr_omega

private lemma emit_arith {w hp S fA fRA fRB fN nN nA nRA nRB mN mA mRA encN encA encRA encRB
    hF gLen : ℕ}
    (hS12 : 12 ≤ S) (hHeap : hp + (16 + 3203 * S) < 2 ^ w)
    (hFsum : fA + fRA + fRB + fN ≤ S)
    (hnSum : nN + nA + nRA + nRB ≤ S)
    (hmN : mN ≤ nN) (hmA : mA ≤ nA) (hmRA : mRA ≤ nRA)
    (hEnc : encN + encA + encRA + encRB ≤ 4 * S)
    (hhF : hF ≤ 21 * S) (hgL : gLen ≤ S) :
    hp + 16 + 770 * S + 4 + fA < 2 ^ w ∧
    hp + 16 + 770 * S + 4 + fA + fRA < 2 ^ w ∧
    hp + 16 + 770 * S + 4 + fA + fRA + fRB < 2 ^ w ∧
    hp + 16 + 770 * S + 4 + fA + fRA + fRB + fN < 2 ^ w ∧
    hp + 16 + 2883 * S + encN + (20 * S - encN) < 2 ^ w ∧
    hp + 16 + 2883 * S + (encN + encA) + (20 * S - encN - encA) < 2 ^ w ∧
    hp + 16 + 2883 * S + (encN + encA + encRA) + (20 * S - encN - encA - encRA) < 2 ^ w ∧
    hp + 16 + 2903 * S + 300 * S < 2 ^ w ∧
    hp + 16 + 2882 * S < 2 ^ w ∧
    hp + 16 + 2881 * S + gLen < 2 ^ w ∧
    hp + 16 + 2882 * S + nN < 2 ^ w ∧
    hp + 16 + 2883 * S + 20 * S < 2 ^ w ∧
    hp + 8 + 2 < 2 ^ w ∧
    mN + nA < 2 ^ w ∧ mN + mA + nRA < 2 ^ w ∧ mN + mA + mRA + nRB < 2 ^ w ∧
    4 * hF + 2 * gLen + (encN + encA + encRA + encRB) + 8 ≤ 300 * S ∧
    encN ≤ 20 * S ∧ encA ≤ 20 * S - encN ∧ encRA ≤ 20 * S - encN - encA ∧
    encRB ≤ 20 * S - encN - encA - encRA ∧
    nN < 2 ^ w ∧ 65 < 2 ^ w ∧ 8 < 2 ^ w ∧ hp + 3 < 2 ^ w ∧ 0 < S ∧ nN ≤ S := by
  wr_omega

theorem LhRunHostCtx.doEmit_ok (c : LhRunHostCtx) {w pFinal ret : ℕ}
    (hP : c.Pre w)
    (hFinal : pFinal +
      (letterPasteRingDet (lhRunHostB c.idx c.st) (lhRunHostPcs c.idx c.st)).1.encode.length ≤ ret)
    (hRet : ret ≤ c.pBuf + 781 * c.S + 2100 * c.S) :
    (c.doEmitIn pFinal).Ok w ∧ c.ptHost.Fits c.hs w := by
  have hf := hP.hFacts
  have hS12 : 12 ≤ c.S := lhRunHostSize_ge_12 hf
  have hHeap : c.hp + (16 + 3203 * c.S) < 2 ^ w := by
    have h := hP.hHeap; unfold lhRunHostSpace at h; exact h
  have hSz := lhRunHostSize_bounds c.idx c.st
  dsimp only at hSz
  have hPF := c.peel_F_sum_le hf
  have hResF : (letterPasteRingDet (lhRunHostB c.idx c.st) (lhRunHostPcs c.idx c.st)).1.F ≤
      21 * c.S :=
    (letterPasteRingDet_F_le _ _).trans (c.totF_le hP)
  have hEnc := c.emit_rest_enc_le pFinal
  rcases hf.hFarA with ⟨_, hA⟩
  rcases hf.hFarR 0 with ⟨_, hR0⟩
  rcases hf.hFarR 1 with ⟨_, hR1⟩
  have hN := hf.hNear
  have hΓL : (lcFlagsFin c.sp.A_sph (c.sp.lv.Γ.getD (3 * c.idx.n + 1) [])).length =
      (c.sp.lv.Γ.getD (3 * c.idx.n + 1) []).length :=
    glue_lcFlagsFin_length c.sp.A_sph _ hN.2.2.2.2.1
  have hmN := lhFarCells_length_le c.sp.sphCells c.sp.sphFaceAs c.sp.sphFaceAs
    (lhRunHostNear c.idx c.st).2.1 (lhRunHostNear c.idx c.st).2.2.1
    (fun z => ((List.range (lhRunHostNear c.idx c.st).1.F).map
      ((letterPasteRingDet (lhRunHostB c.idx c.st) (lhRunHostPcs c.idx c.st)).2.2.getD 3 id)).getD z 0)
  have hmA := lhFarCells_length_le c.cr.ring.outerCells c.rfA.faceAs c.rfA.faceBs
    (lhRunHostFarA c.idx c.st).2.1 (lhRunHostFarA c.idx c.st).2.2.1
    (fun z => ((List.range (lhRunHostFarA c.idx c.st).1.F).map
      ((letterPasteRingDet (lhRunHostB c.idx c.st) (lhRunHostPcs c.idx c.st)).2.2.getD 0 id)).getD z 0)
  have hmRA := lhFarCells_length_le (c.rc 0).rectCells (c.rfR 0).faceAs (c.rfR 0).faceBs
    (lhRunHostFarR c.idx c.st 0).2.1 (lhRunHostFarR c.idx c.st 0).2.2.1
    (fun z => ((List.range (lhRunHostFarR c.idx c.st 0).1.F).map
      ((letterPasteRingDet (lhRunHostB c.idx c.st) (lhRunHostPcs c.idx c.st)).2.2.getD 1 id)).getD z 0)
  have hmRB := lhFarCells_length_le (c.rc 1).rectCells (c.rfR 1).faceAs (c.rfR 1).faceBs
    (lhRunHostFarR c.idx c.st 1).2.1 (lhRunHostFarR c.idx c.st 1).2.2.1
    (fun z => ((List.range (lhRunHostFarR c.idx c.st 1).1.F).map
      ((letterPasteRingDet (lhRunHostB c.idx c.st) (lhRunHostPcs c.idx c.st)).2.2.getD 2 id)).getD z 0)
  have hnSum : c.sp.sphCells.length + c.cr.ring.outerCells.length +
      (c.rc 0).rectCells.length + (c.rc 1).rectCells.length ≤ c.S :=
    cellFlat_sum4_le hSz.2.2.2.2.2.1
  have hAr := emit_arith hS12 hHeap hPF hnSum hmN hmA hmRA hEnc hResF hSz.2.2.2.2.2.2.1
  have hSideA : c.hp + 16 + 560 * c.S + (lhRunHostFarA c.idx c.st).2.1.length < 2 ^ w := by
    rw [hA.2.2.2.2.2.2.2.1]; exact buf_plus_lt (by decide) (le_of_add4_1 hSz.1) hHeap
  have hOtnA : c.hp + 16 + 562 * c.S + (lhRunHostFarA c.idx c.st).2.2.1.length < 2 ^ w := by
    rw [hA.2.2.2.2.2.2.2.2.1]; exact buf_plus_lt (by decide) (le_of_add4_1 hSz.1) hHeap
  have hSideRA : c.hp + 16 + 620 * c.S + (lhRunHostFarR c.idx c.st 0).2.1.length < 2 ^ w := by
    rw [hR0.2.2.2.2.2.2.2.1]; exact buf_plus_lt (by decide) (le_of_add4_2 hSz.1) hHeap
  have hOtnRA : c.hp + 16 + 622 * c.S + (lhRunHostFarR c.idx c.st 0).2.2.1.length < 2 ^ w := by
    rw [hR0.2.2.2.2.2.2.2.2.1]; exact buf_plus_lt (by decide) (le_of_add4_2 hSz.1) hHeap
  have hSideRB : c.hp + 16 + 680 * c.S + (lhRunHostFarR c.idx c.st 1).2.1.length < 2 ^ w := by
    rw [hR1.2.2.2.2.2.2.2.1]; exact buf_plus_lt (by decide) (le_of_add4_3 hSz.1) hHeap
  have hOtnRB : c.hp + 16 + 682 * c.S + (lhRunHostFarR c.idx c.st 1).2.2.1.length < 2 ^ w := by
    rw [hR1.2.2.2.2.2.2.2.2.1]; exact buf_plus_lt (by decide) (le_of_add4_3 hSz.1) hHeap
  have hSideN : c.hp + 16 + 740 * c.S + (lhRunHostNear c.idx c.st).2.1.length < 2 ^ w := by
    rw [hN.2.2.2.2.2.2.2.2.2.1]; exact buf_plus_lt (by decide) (le_of_add4_4 hSz.1) hHeap
  have hOtnN : c.hp + 16 + 742 * c.S + (lhRunHostNear c.idx c.st).2.2.1.length < 2 ^ w := by
    rw [hN.2.2.2.2.2.2.2.2.2.2.1]; exact buf_plus_lt (by decide) (le_of_add4_4 hSz.1) hHeap
  have hCrD := lhRunHost_crDesc_slots c.ptCrop c.idx
  have hRcAD := lhRunHost_rcDesc_slots c.pr0 (c.rc 0)
  have hRcBD := lhRunHost_rcDesc_slots c.pr1 (c.rc 1)
  have hRfAD := lhRunHost_rfDesc_slots c.ptRef.ann c.cr.ring.M_out c.cr.ring.outerCells
  have hRfRAD := lhRunHost_rfDesc_slots c.ptRef.recA (c.rc 0).M_rect (c.rc 0).rectCells
  have hRfRBD := lhRunHost_rfDesc_slots c.ptRef.recB (c.rc 1).M_rect (c.rc 1).rectCells
  have hSpD := lhRunHost_spDesc_slots c.ptSp c.idx c.sp
  have hCrF := hP.hCrop
  have hRc0F := hP.hRc0
  have hRc1F := hP.hRc1
  have hRefAF := hP.hRef.1
  have hRefRAF := hP.hRef.2.1
  have hRefRBF := hP.hRef.2.2
  rcases hP.hSp with ⟨hSpD_f, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, hSpLb_f, -, -, -, -, hSCPF_f, hSCPO_f, hSCVF_f, hSCVO_f, hSCEF_f, hSCEO_f, hSCFA_f,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, hGamTop_f, -⟩
  have hRE : ((c.doEmitIn pFinal).cells.rest.flatMap Cell.encode).length =
      ((c.doEmitIn pFinal).cells.nearD.near.emN.flatMap Cell.encode).length +
      ((c.doEmitIn pFinal).cells.far3.bA.emitted.flatMap Cell.encode).length +
      ((c.doEmitIn pFinal).cells.far3.bRA.emitted.flatMap Cell.encode).length +
      ((c.doEmitIn pFinal).cells.far3.bRB.emitted.flatMap Cell.encode).length := by
    simp [LhRunHostEmitCellsIn.rest, LhRunHostEmitFar3In.emitted, List.flatMap_append,
      List.length_append, Nat.add_assoc]
  have hRestEnc : ((c.doEmitIn pFinal).cells.rest.flatMap Cell.encode).length ≤ 20 * c.S := by
    rw [hRE]; exact restEnc_le_20S hEnc
  have hHostLen : (c.doEmitIn pFinal).hostRend.encode.length ≤ 300 * c.S := by
    have hL : (c.doEmitIn pFinal).hostRend.encode.length =
        4 * (letterPasteRingDet (lhRunHostB c.idx c.st) (lhRunHostPcs c.idx c.st)).1.F +
        2 * (c.doEmitIn pFinal).cells.nearD.near.topNodes.length +
        ((c.doEmitIn pFinal).cells.rest.flatMap Cell.encode).length + 8 :=
      lhHostRend_encode_length _ _ _ _ _
    have hTL : (c.doEmitIn pFinal).cells.nearD.near.topNodes.length =
        (c.sp.lv.Γ.getD (3 * c.idx.n + 1) []).length := by
      unfold LcRunHostEmitNearIn.topNodes; rw [List.length_map]; exact hΓL
    rw [hL, hTL, hRE]
    exact hAr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hFits : c.ptHost.Fits c.hs w := by
    refine ⟨hAr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_⟩
    rw [← c.doEmit_hostRend hf pFinal]
    exact hpHE_lt_of_le hHostLen hAr.2.2.2.2.2.2.2.1
  refine ⟨?_, hFits⟩
  have hNearOk : (c.doEmitIn pFinal).cells.nearD.Ok w := by
    unfold doEmitIn lhRunHostMkEmitIn; dsimp only
    refine
      { hSpDL := desc_ge_of_eq hSpD.1 (by decide)
        hSp15 := hSpD.2.2.2.2.2.2.2.2.2.2.2.1
        hSp19 := by rw [hSpD.2.2.2.2.2.2.2.2.2.2.2.2.1, hΓL]
        hSp38 := hSpD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hSp43 := hSpD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hSp44 := hSpD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hSp45 := hSpD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hSp46 := hSpD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hSp47 := hSpD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hSp48 := hSpD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hSp49 := hSpD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hSp64 := hSpD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        hsfaL := hN.2.2.2.2.2.2.2.2.2.2.2.2.1
        hsfaB := fun u hu => by
          have h := hN.2.2.2.2.2.2.2.2.2.2.2.2.2 u hu
          exact ⟨by rw [hN.2.2.2.2.2.2.2.2.2.1]; exact h, by rw [hN.2.2.2.2.2.2.2.2.2.2.1]; exact h⟩
        hotnB := fun u hu => by
          rw [List.length_map, List.length_range]
          exact hN.2.2.2.2.2.2.2.2.2.2.2.1 u hu
        hemC := hAr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hncW := hAr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hpSpD := by rw [hSpD.1]; exact hSpD_f
        hpSLb := hSpLb_f
        hpGT := by rw [hΓL]; exact hGamTop_f
        hpSPF := hSCPF_f
        hpSPO := hSCPO_f
        hpSVF := hSCVF_f
        hpSVO := hSCVO_f
        hpSEF := hSCEF_f
        hpSEO := hSCEO_f
        hpSFA := by rw [← hN.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hSCFA_f
        hpSN := hSideN
        hpON := hOtnN
        hpMN := by rw [List.length_map, List.length_range]; exact hAr.2.2.2.1
        hpTop := by rw [hΓL]; exact hAr.2.2.2.2.2.2.2.2.2.1
        hpSFB := hAr.2.2.2.2.2.2.2.2.2.2.1
        hpCur := hAr.2.2.2.2.2.2.2.2.2.2.2.2.1
        hpCells := hAr.2.2.2.2.2.2.2.2.2.2.2.1
        hw65 := hAr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 }
  have hBAOk : (c.doEmitIn pFinal).cells.far3.bA.Ok w := by
    unfold doEmitIn lhRunHostMkEmitIn LhRunHostEmitOneIn.Ok; dsimp only
    refine ⟨desc_lt_of_eq hCrD.1 (by decide), desc_ge_of_eq hCrD.1 (by decide),
      desc_ge_of_eq hRfAD.1 (by decide),
      hCrD.2.2.1, hCrD.2.2.2.1, hCrD.2.2.2.2.1, hCrD.2.2.2.2.2.1, hCrD.2.2.2.2.2.2.1,
      hCrD.2.2.2.2.2.2.2.1, hCrD.2.2.2.2.2.2.2.2, hRfAD.2.2.2.2.2.2.1, hRfAD.2.2.2.2.2.2.2,
      hA.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.2.1,
      fun u hu => ⟨by rw [hA.2.2.2.2.2.2.2.1]; exact hA.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u hu,
        by rw [hA.2.2.2.2.2.2.2.2.1]; exact hA.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u hu⟩,
      fun u hu => ⟨by rw [hA.2.2.2.2.2.2.2.1]; exact hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2 u hu,
        by rw [hA.2.2.2.2.2.2.2.2.1]; exact hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2 u hu⟩,
      fun u hu => by rw [List.length_map, List.length_range]; exact hA.2.2.2.2.2.2.2.2.2.1 u hu,
      hAr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hAr.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      by rw [hCrD.1]; exact hCrF.1,
      by rw [hRfAD.1]; exact hRefAF.1,
      hCrF.2.2.2.2.2.2.2.1, hCrF.2.2.2.2.2.2.2.2.1,
      hCrF.2.2.2.2.2.2.2.2.2.1, hCrF.2.2.2.2.2.2.2.2.2.2.1,
      hCrF.2.2.2.2.2.2.2.2.2.2.2.1, hCrF.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hRefAF.2.2.2.2.2.1, hRefAF.2.2.2.2.2.2.1,
      hSideA, hOtnA,
      by rw [List.length_map, List.length_range]; exact hAr.1,
      hAr.2.2.2.2.1, hAr.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hAr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  have hBRAOk : (c.doEmitIn pFinal).cells.far3.bRA.Ok w := by
    unfold doEmitIn lhRunHostMkEmitIn LhRunHostEmitOneIn.Ok; dsimp only
    refine ⟨desc_lt_of_eq hRcAD.1 (by decide), desc_ge_of_eq hRcAD.1 (by decide),
      desc_ge_of_eq hRfRAD.1 (by decide),
      hRcAD.2.2.1, hRcAD.2.2.2.2.2.1, hRcAD.2.2.2.2.2.2.1, hRcAD.2.2.2.2.2.2.2.1,
      hRcAD.2.2.2.2.2.2.2.2.1, hRcAD.2.2.2.2.2.2.2.2.2.1, hRcAD.2.2.2.2.2.2.2.2.2.2.1,
      hRfRAD.2.2.2.2.2.2.1, hRfRAD.2.2.2.2.2.2.2,
      hR0.2.2.2.2.2.2.2.2.2.2.1, hR0.2.2.2.2.2.2.2.2.2.2.2.1,
      fun u hu => ⟨by rw [hR0.2.2.2.2.2.2.2.1]; exact hR0.2.2.2.2.2.2.2.2.2.2.2.2.1 u hu,
        by rw [hR0.2.2.2.2.2.2.2.2.1]; exact hR0.2.2.2.2.2.2.2.2.2.2.2.2.1 u hu⟩,
      fun u hu => ⟨by rw [hR0.2.2.2.2.2.2.2.1]; exact hR0.2.2.2.2.2.2.2.2.2.2.2.2.2 u hu,
        by rw [hR0.2.2.2.2.2.2.2.2.1]; exact hR0.2.2.2.2.2.2.2.2.2.2.2.2.2 u hu⟩,
      fun u hu => by rw [List.length_map, List.length_range]; exact hR0.2.2.2.2.2.2.2.2.2.1 u hu,
      hAr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hAr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      by rw [hRcAD.1]; exact hRc0F.1,
      by rw [hRfRAD.1]; exact hRefRAF.1,
      hRc0F.2.2.2.2.2.2.2.2.2.2.2.1, hRc0F.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hRc0F.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hRc0F.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hRc0F.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hRc0F.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hRefRAF.2.2.2.2.2.1, hRefRAF.2.2.2.2.2.2.1,
      hSideRA, hOtnRA,
      by rw [List.length_map, List.length_range]; exact hAr.2.1,
      by rw [List.length_append]; exact hAr.2.2.2.2.2.1,
      hAr.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hAr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  have hBRBOk : (c.doEmitIn pFinal).cells.far3.bRB.Ok w := by
    unfold doEmitIn lhRunHostMkEmitIn LhRunHostEmitOneIn.Ok; dsimp only
    refine ⟨desc_lt_of_eq hRcBD.1 (by decide), desc_ge_of_eq hRcBD.1 (by decide),
      desc_ge_of_eq hRfRBD.1 (by decide),
      hRcBD.2.2.1, hRcBD.2.2.2.2.2.1, hRcBD.2.2.2.2.2.2.1, hRcBD.2.2.2.2.2.2.2.1,
      hRcBD.2.2.2.2.2.2.2.2.1, hRcBD.2.2.2.2.2.2.2.2.2.1, hRcBD.2.2.2.2.2.2.2.2.2.2.1,
      hRfRBD.2.2.2.2.2.2.1, hRfRBD.2.2.2.2.2.2.2,
      hR1.2.2.2.2.2.2.2.2.2.2.1, hR1.2.2.2.2.2.2.2.2.2.2.2.1,
      fun u hu => ⟨by rw [hR1.2.2.2.2.2.2.2.1]; exact hR1.2.2.2.2.2.2.2.2.2.2.2.2.1 u hu,
        by rw [hR1.2.2.2.2.2.2.2.2.1]; exact hR1.2.2.2.2.2.2.2.2.2.2.2.2.1 u hu⟩,
      fun u hu => ⟨by rw [hR1.2.2.2.2.2.2.2.1]; exact hR1.2.2.2.2.2.2.2.2.2.2.2.2.2 u hu,
        by rw [hR1.2.2.2.2.2.2.2.2.1]; exact hR1.2.2.2.2.2.2.2.2.2.2.2.2.2 u hu⟩,
      fun u hu => by rw [List.length_map, List.length_range]; exact hR1.2.2.2.2.2.2.2.2.2.1 u hu,
      hAr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hAr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      by rw [hRcBD.1]; exact hRc1F.1,
      by rw [hRfRBD.1]; exact hRefRBF.1,
      hRc1F.2.2.2.2.2.2.2.2.2.2.2.1, hRc1F.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hRc1F.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hRc1F.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hRc1F.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hRc1F.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hRefRBF.2.2.2.2.2.1, hRefRBF.2.2.2.2.2.2.1,
      hSideRB, hOtnRB,
      by rw [List.length_map, List.length_range]; exact hAr.2.2.1,
      by rw [List.length_append, List.length_append]; exact hAr.2.2.2.2.2.2.1,
      hAr.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hAr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  refine
    { hS0 := hAr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hCellsOk :=
        { hNearOk := hNearOk
          hFar3Ok := ⟨hBAOk, hBRAOk, hBRBOk,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          hpSideA := rfl, hpOtnA := rfl, hpSideRA := rfl, hpOtnRA := rfl
          hpSideRB := rfl, hpOtnRB := rfl, hpSideN := rfl, hpOtnN := rfl
          hpSFBN := rfl, hpCellsEq := rfl, hpCurEq := rfl
          hCapN := rfl, hPrefA := rfl, hCntA := rfl, hMOutA := rfl
          hS0 := hAr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          hBufW := hAr.2.2.2.2.2.2.2.2.1 }
      hpBuf := rfl
      hCropDL := desc_ge_of_eq hCrD.1 (by decide)
      hCropD7 := hCrD.2.1
      hpMpA := rfl
      hpMpRA := by change _ = _ + ((List.range _).map _).length; rw [List.length_map, List.length_range]; rfl
      hpMpRB := by change _ = _ + ((List.range _).map _).length; rw [List.length_map, List.length_range]; rfl
      hpMpN := by change _ = _ + ((List.range _).map _).length; rw [List.length_map, List.length_range]; rfl
      hpTopN := rfl, hpCellsN := rfl, hpCurN := rfl
      hgamS := by change (lcFlagsFin _ _).length ≤ c.S; rw [hΓL]; exact hSz.2.2.2.2.2.2.1
      hncS := hAr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      hrestC := hRestEnc
      hhostC := hHostLen
      houtB := by
        change c.cr.ring.outer_out < (lhRunHostFarA c.idx c.st).2.2.1.length
        rw [hA.2.2.2.2.2.2.2.2.1]; exact hA.2.2.2.2.2.2.2.2.2.2.1
      hotnAB := fun u hu => by
        change u < ((List.range (lhRunHostFarA c.idx c.st).1.F).map _).length
        rw [List.length_map, List.length_range]; exact hA.2.2.2.2.2.2.2.2.2.1 u hu
      hbdryB := by
        change (lhRunHostNear c.idx c.st).2.2.2 < ((List.range _).map _).length
        rw [List.length_map, List.length_range]; exact hN.2.2.2.2.2.2.2.2.1
      houtW := by
        rw [c.doEmit_outerH hf pFinal]
        exact lt_2w_of_le_21S (Nat.lt_of_lt_of_le hf.hPaste.2.2.2.1 hResF) hHeap
      hholW := by
        rw [c.doEmit_holeH hf pFinal]
        exact lt_2w_of_le_21S (Nat.lt_of_lt_of_le hf.hPaste.2.2.2.2 hResF) hHeap
      hnrW := by
        have hrl : (c.doEmitIn pFinal).cells.rest.length ≤ c.S := by
          unfold LhRunHostEmitCellsIn.rest LhRunHostEmitFar3In.emitted
          simp only [List.length_append]
          exact restLen_le_S hmN hmA hmRA hmRB hnSum
        exact lt_2w_of_le_S1 hS12 hrl hHeap
      hpHM := hpHM_lt_of_ret hFinal hRet hHeap
      hpHE := hAr.2.2.2.2.2.2.2.1 }

end

end MinorDecomp
