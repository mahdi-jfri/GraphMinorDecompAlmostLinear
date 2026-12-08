/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunSphereCells
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d) Sphere Map Pipeline Wrapper (`BandAlgoLetterCrossRunSphereMap`)

Composes Calls 19a–20 of Stage (d) into a single 3-call wrapper `lcRunSphereMap`:
1. `lcRunSphereSkel` — builds the 4-gon prism skeleton `B4.encode` and encodes the four chord
   pieces `W1, S1, W2, S2` inside `pSkelBuf` (`656 * S + 485` words);
2. `lcRunSpherePaste` — pastes `W1, S1, W2, S2` into `B4`, remaps `fOpen, fOut, otn0..otn3`,
   and unpacks `A_sph` into `(pSphT0, pSphT1, pSphT2, pSphLb)` inside `pPasteBuf`
   (`2692 * S + 1566` words);
3. `lcRunSphereCells` — collects all kept sphere cells, faces, CSR tables, and 10-word chord
   rows, and builds `sphNodeMask` and `sphEdgeCell` inside `pCellsBuf` (`82 * S + 7` words).

Total space: `3430 * S + 2058` words; explicit linear cost: `287000 * S + 176500`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. Workspace Layout, Program, and Specification -/

@[expose] public section

/-- Total workspace size of `lcRunSphereMap`: `3430 * S + 2058` words. -/
def lcRunSphereMapSpace (S : ℕ) : ℕ := 3430 * S + 2058

/-- Offset of `pPasteBuf` inside `pMapBuf`. -/
def lcRunMapPasteOff (S : ℕ) : ℕ := 656 * S + 485

/-- Offset of `pCellsBuf` inside `pMapBuf`. -/
def lcRunMapCellsOff (S : ℕ) : ℕ := 3348 * S + 2051

/-- Build the child sphere map `A_sph`, its kept cells, faces, chords, `sphNodeMask`, and
`sphEdgeCell` inside `pMapBuf` (3 calls: `skelP`, `pasteP`, `cellsP`). -/
wram_def lcRunSphereMap (skelP pasteP cellsP : ℕ)
    (pCropDesc, pRectDesc, pRefDesc, pWork, nG, mG, S, pMapBuf) {
  pSkelBuf := pMapBuf
  pPasteBuf := pMapBuf + 656 * S + 485
  pCellsBuf := pPasteBuf + 2692 * S + 1566
  r := skelP(pWork, S, pSkelBuf)
  r := pasteP(pWork, pSkelBuf, pRefDesc, S, pPasteBuf)
  kc := cellsP(pCropDesc, pRectDesc, pRefDesc, pWork, pPasteBuf, nG, mG, S, pCellsBuf)
  return kc
}

/-- Combined input of `lcRunSphereMap`. -/
structure LcRunSphereMapInput where
  corners : List ℕ
  edges : List (List ℕ)
  M0 : NodeMap
  M1 : NodeMap
  M2 : NodeMap
  M3 : NodeMap
  meta0 : List ℕ
  meta1 : List ℕ
  meta2 : List ℕ
  meta3 : List ℕ
  g0 : ℕ
  g1 : ℕ
  g2 : ℕ
  g3 : ℕ
  otn0 : List ℕ
  otn1 : List ℕ
  otn2 : List ℕ
  otn3 : List ℕ
  side0 : List ℕ
  side1 : List ℕ
  side2 : List ℕ
  side3 : List ℕ
  outerCells : List Cell
  rectCells : List Cell
  fAsA : List ℕ
  fBsA : List ℕ
  chA : List ℕ
  fAsR : List ℕ
  fBsR : List ℕ
  chR : List ℕ
  dCrop : List ℕ
  dRect : List ℕ
  dRef : List ℕ
  FA : ℕ
  FR : ℕ
  nG : ℕ
  mG : ℕ
  S : ℕ
  pFaceA : ℕ
  pPFA : ℕ
  pPOA : ℕ
  pVFA : ℕ
  pVOA : ℕ
  pEFA : ℕ
  pEOA : ℕ
  pFAA : ℕ
  pFBA : ℕ
  pChA : ℕ
  pFaceR : ℕ
  pPFR : ℕ
  pPOR : ℕ
  pVFR : ℕ
  pVOR : ℕ
  pEFR : ℕ
  pEOR : ℕ
  pFAR : ℕ
  pFBR : ℕ
  pChR : ℕ

/-- Induced `LcRunSphereSkelInput`. -/
def LcRunSphereMapInput.skelIn (u : LcRunSphereMapInput) : LcRunSphereSkelInput :=
  ⟨u.corners, u.edges, u.M0, u.M1, u.M2, u.M3, u.meta0, u.meta1, u.meta2, u.meta3, u.S⟩

/-- Induced `LcRunSpherePasteInput` when `u.edges.length = 12`. -/
def LcRunSphereMapInput.pasteIn (u : LcRunSphereMapInput) (hEL : u.edges.length = 12) :
    LcRunSpherePasteInput :=
  ⟨lcRunRing4B4 u.corners u.edges hEL, u.M0, u.M1, u.M2, u.M3, u.g0, u.g1, u.g2, u.g3,
    u.otn0, u.otn1, u.otn2, u.otn3, u.dRef, u.FA, u.FR, u.S⟩

/-- Induced `LcRunSphereCellsInput` when `u.edges.length = 12`. -/
noncomputable def LcRunSphereMapInput.cellsIn (u : LcRunSphereMapInput)
    (hEL : u.edges.length = 12) : LcRunSphereCellsInput :=
  let pa := u.pasteIn hEL
  let res := letterPasteRingDet pa.B4 pa.pcs
  ⟨u.outerCells, u.rectCells, u.fAsA, u.fBsA, u.chA, u.fAsR, u.fBsR, u.chR,
    u.side0, u.side1, u.side2, u.side3,
    u.otn0.map (res.2.2.getD 0 id), u.otn1.map (res.2.2.getD 1 id),
    u.otn2.map (res.2.2.getD 2 id), u.otn3.map (res.2.2.getD 3 id),
    res.1, res.2.1 0, res.2.1 16, u.dCrop, u.dRect, u.dRef, u.FA, u.FR, u.nG, u.mG, u.S,
    u.pFaceA, u.pPFA, u.pPOA, u.pVFA, u.pVOA, u.pEFA, u.pEOA, u.pFAA, u.pFBA, u.pChA,
    u.pFaceR, u.pPFR, u.pPOR, u.pVFR, u.pVOR, u.pEFR, u.pEOR, u.pFAR, u.pFBR, u.pChR⟩

/-- Explicit linear cost of `lcRunSphereMap`: `O(S + 1)`. -/
def lcRunSphereMapCost (S : ℕ) : ℕ := 295000 * S + 181000

/-- Read-only tables preserved across `lcRunSphereMap` (all `pWork` chord-piece tables plus
the Stage (a)/(b)/(c) descriptors and cell tables). -/
def lcRunSphereMapRO (u : LcRunSphereMapInput)
    (pCropDesc pRectDesc pRefDesc pWork : ℕ) : Assn :=
  let blk := lcRunChordPieceBlockSpace u.S
  let b0 := lcRunChordPieceBufPtrs (pWork + 33 * u.S + 15) u.S
  let b1 := lcRunChordPieceBufPtrs (pWork + 33 * u.S + 15 + blk) u.S
  let b2 := lcRunChordPieceBufPtrs (pWork + 33 * u.S + 15 + 2 * blk) u.S
  let b3 := lcRunChordPieceBufPtrs (pWork + 33 * u.S + 15 + 3 * blk) u.S
  let psA := u.outerCells.map Cell.ports
  let vsA := u.outerCells.map Cell.verts
  let esA := u.outerCells.map Cell.edges
  let psR := u.rectCells.map Cell.ports
  let vsR := u.rectCells.map Cell.verts
  let esR := u.rectCells.map Cell.edges
  Assn.list pCropDesc u.dCrop * Assn.list pRectDesc u.dRect * Assn.list pRefDesc u.dRef *
  Assn.list u.pFaceA (u.outerCells.map Cell.face) * Assn.list u.pFAA u.fAsA * Assn.list u.pFBA u.fBsA *
  Assn.list u.pChA u.chA *
  Assn.list u.pPFA psA.flatten * Assn.list u.pPOA (csrListOffs psA) *
  Assn.list u.pVFA vsA.flatten * Assn.list u.pVOA (csrListOffs vsA) *
  Assn.list u.pEFA esA.flatten * Assn.list u.pEOA (csrListOffs esA) *
  Assn.list u.pFaceR (u.rectCells.map Cell.face) * Assn.list u.pFAR u.fAsR * Assn.list u.pFBR u.fBsR *
  Assn.list u.pChR u.chR *
  Assn.list u.pPFR psR.flatten * Assn.list u.pPOR (csrListOffs psR) *
  Assn.list u.pVFR vsR.flatten * Assn.list u.pVOR (csrListOffs vsR) *
  Assn.list u.pEFR esR.flatten * Assn.list u.pEOR (csrListOffs esR) *
  Assn.list (pWork + 181 * u.S + 87 + 12) u.corners *
  Assn.list (pWork + 181 * u.S + 87 + 20) (csrListOffs u.edges) *
  Assn.list (pWork + 181 * u.S + 87 + 33) u.edges.flatten *
  Assn.list (pWork + 181 * u.S + 87 + 20 * u.S + 33) [u.g0, u.g1, u.g2, u.g3] *
  Assn.list b0.pTank u.side0 * Assn.list b0.pOTN u.otn0 *
  Assn.list b0.pNT0 (mapT0Table u.M0.toMap) * Assn.list b0.pNT1 (mapT1Table u.M0.toMap) *
  Assn.list b0.pNT2 (mapT2Table u.M0.toMap) * Assn.list b0.pNLab (nodeMapLabEnc u.M0) *
  Assn.list b0.pMeta u.meta0 *
  Assn.list b1.pTank u.side1 * Assn.list b1.pOTN u.otn1 *
  Assn.list b1.pNT0 (mapT0Table u.M1.toMap) * Assn.list b1.pNT1 (mapT1Table u.M1.toMap) *
  Assn.list b1.pNT2 (mapT2Table u.M1.toMap) * Assn.list b1.pNLab (nodeMapLabEnc u.M1) *
  Assn.list b1.pMeta u.meta1 *
  Assn.list b2.pTank u.side2 * Assn.list b2.pOTN u.otn2 *
  Assn.list b2.pNT0 (mapT0Table u.M2.toMap) * Assn.list b2.pNT1 (mapT1Table u.M2.toMap) *
  Assn.list b2.pNT2 (mapT2Table u.M2.toMap) * Assn.list b2.pNLab (nodeMapLabEnc u.M2) *
  Assn.list b2.pMeta u.meta2 *
  Assn.list b3.pTank u.side3 * Assn.list b3.pOTN u.otn3 *
  Assn.list b3.pNT0 (mapT0Table u.M3.toMap) * Assn.list b3.pNT1 (mapT1Table u.M3.toMap) *
  Assn.list b3.pNT2 (mapT2Table u.M3.toMap) * Assn.list b3.pNLab (nodeMapLabEnc u.M3) *
  Assn.list b3.pMeta u.meta3

/-- Output tables delivered inside `pMapBuf` by `lcRunSphereMap`: sphere meta
`[A_sph.F, fOpen, fOut]`, unpacked flag tables `pSphT0..pSphLb`, and all cell/mask/chord tables
of `lcRunSphereCellsOut`. -/
noncomputable def lcRunSphereMapOut (u : LcRunSphereMapInput) (pMapBuf : ℕ)
    (hEL : u.edges.length = 12) : Assn :=
  let pa := u.pasteIn hEL
  let res := letterPasteRingDet pa.B4 pa.pcs
  let pPasteBuf := pMapBuf + lcRunMapPasteOff u.S
  let pCellsBuf := pMapBuf + lcRunMapCellsOff u.S
  Assn.list (pPasteBuf + lcRunPasteMetaOff) [res.1.F, res.2.1 0, res.2.1 16] *
  Assn.list (pPasteBuf + lcRunPasteSphTabOff u.S 0) (mapT0Table res.1.toMap) *
  Assn.list (pPasteBuf + lcRunPasteSphTabOff u.S 1) (mapT1Table res.1.toMap) *
  Assn.list (pPasteBuf + lcRunPasteSphTabOff u.S 2) (mapT2Table res.1.toMap) *
  Assn.list (pPasteBuf + lcRunPasteSphTabOff u.S 3) (nodeMapLabEnc res.1) *
  lcRunSphereCellsOut (u.cellsIn hEL) pCellsBuf

/-- Bundled pure preconditions of `lcRunSphereMap`. -/
def LcRunSphereMapPre (w : ℕ) (u : LcRunSphereMapInput)
    (pCropDesc pRectDesc pRefDesc pWork pMapBuf : ℕ) : Prop :=
  ∃ hEL : u.edges.length = 12,
    let pa := u.pasteIn hEL
    let ce := u.cellsIn hEL
    u.corners.length = 8 ∧ u.edges.flatten.length ≤ 20 * u.S ∧
    (∀ c ∈ u.corners, c + 1 < 2 ^ w) ∧ (∀ v ∈ u.edges.flatten, v + 1 < 2 ^ w) ∧
    u.M0.F ≤ u.S ∧ u.M1.F ≤ u.S ∧ u.M2.F ≤ u.S ∧ u.M3.F ≤ u.S ∧
    u.meta0.length = 6 ∧ u.meta1.length = 6 ∧ u.meta2.length = 6 ∧ u.meta3.length = 6 ∧
    u.meta0[2]! = u.M0.F ∧ u.meta1[2]! = u.M1.F ∧
    u.meta2[2]! = u.M2.F ∧ u.meta3[2]! = u.M3.F ∧
    LhRunPasteRingValid pa.B4 pa.pcs ∧
    16 ≤ pa.B4.F ∧ pa.B4.F ≤ 80 * u.S + 48 ∧
    (letterPasteRingDet pa.B4 pa.pcs).1.F ≤ 84 * u.S + 48 ∧
    u.otn0.length = u.FA ∧ u.otn1.length = u.FR ∧
    u.otn2.length = u.FA ∧ u.otn3.length = u.FR ∧
    (∀ z ∈ u.otn0, z ≤ u.M0.F) ∧ (∀ z ∈ u.otn1, z ≤ u.M1.F) ∧
    (∀ z ∈ u.otn2, z ≤ u.M2.F) ∧ (∀ z ∈ u.otn3, z ≤ u.M3.F) ∧
    pMapBuf + lcRunSphereMapSpace u.S < 2 ^ w ∧
    168 * u.S + 2692 < 2 ^ w ∧
    LcRunSphereCellsPre w ce pCropDesc pRectDesc pRefDesc pWork
      (pMapBuf + lcRunMapPasteOff u.S) (pMapBuf + lcRunMapCellsOff u.S)

/-- Specification of `lcRunSphereMap`. -/
noncomputable def lcRunSphereMapSpec (w : ℕ) : Spec LcRunSphereMapInput where
  pre := fun u args =>
    ⨆ (pCropDesc : ℕ) (pRectDesc : ℕ) (pRefDesc : ℕ) (pWork : ℕ) (pMapBuf : ℕ),
      ⌜args = [pCropDesc, pRectDesc, pRefDesc, pWork, u.nG, u.mG, u.S, pMapBuf] ∧
        LcRunSphereMapPre w u pCropDesc pRectDesc pRefDesc pWork pMapBuf⌝ *
      lcRunSphereMapRO u pCropDesc pRectDesc pRefDesc pWork *
      Assn.free pMapBuf (lcRunSphereMapSpace u.S)
  post := fun u args ret =>
    ⨆ (pCropDesc : ℕ) (pRectDesc : ℕ) (pRefDesc : ℕ) (pWork : ℕ) (pMapBuf : ℕ),
      ⌜args = [pCropDesc, pRectDesc, pRefDesc, pWork, u.nG, u.mG, u.S, pMapBuf] ∧
        ∃ hEL : u.edges.length = 12, ret = (u.cellsIn hEL).outRecs.length⌝ *
      lcRunSphereMapRO u pCropDesc pRectDesc pRefDesc pWork *
      (if hEL : u.edges.length = 12 then lcRunSphereMapOut u pMapBuf hEL else ⊥)

end

/-! ## 2. Proof of `lcRunSphereMap_meets` -/

attribute [local irreducible] lcRunRing4B4 letterPasteRingDet

private lemma free_peel (q a b : ℕ) :
    Assn.free q (a + b) = Assn.free q a * Assn.free (q + a) b := by
  unfold Assn.free; rw [List.replicate_add, Assn.list_append, List.length_replicate]

private lemma peel_map_buf (pMapBuf S : ℕ) :
    Assn.free pMapBuf (lcRunSphereMapSpace S) =
      Assn.free pMapBuf (lcRunSphereSkelSpace S) *
      Assn.free (pMapBuf + lcRunMapPasteOff S) (lcRunSpherePasteSpace S) *
      Assn.free (pMapBuf + lcRunMapCellsOff S) (lcRunSphereCellsSpace S) := by
  have h1 : lcRunSphereMapSpace S =
      lcRunSphereSkelSpace S + (lcRunSpherePasteSpace S + lcRunSphereCellsSpace S) := by
    unfold lcRunSphereMapSpace lcRunSphereSkelSpace lcRunSpherePasteSpace lcRunSphereCellsSpace
    wr_omega
  rw [h1, free_peel pMapBuf (lcRunSphereSkelSpace S),
    show pMapBuf + lcRunSphereSkelSpace S = pMapBuf + lcRunMapPasteOff S by
      unfold lcRunSphereSkelSpace lcRunMapPasteOff; wr_omega,
    free_peel (pMapBuf + lcRunMapPasteOff S) (lcRunSpherePasteSpace S),
    show pMapBuf + lcRunMapPasteOff S + lcRunSpherePasteSpace S = pMapBuf + lcRunMapCellsOff S by
      unfold lcRunMapPasteOff lcRunSpherePasteSpace lcRunMapCellsOff; wr_omega]
  ac_rfl

private lemma map_ro_to_skel (u : LcRunSphereMapInput)
    (pCropDesc pRectDesc pRefDesc pWork : ℕ) :
    lcRunSphereMapRO u pCropDesc pRectDesc pRefDesc pWork =
      lcRunSphereSkelRO u.skelIn pWork *
      lcSepBox (
        let blk := lcRunChordPieceBlockSpace u.S
        let b0 := lcRunChordPieceBufPtrs (pWork + 33 * u.S + 15) u.S
        let b1 := lcRunChordPieceBufPtrs (pWork + 33 * u.S + 15 + blk) u.S
        let b2 := lcRunChordPieceBufPtrs (pWork + 33 * u.S + 15 + 2 * blk) u.S
        let b3 := lcRunChordPieceBufPtrs (pWork + 33 * u.S + 15 + 3 * blk) u.S
        let psA := u.outerCells.map Cell.ports
        let vsA := u.outerCells.map Cell.verts
        let esA := u.outerCells.map Cell.edges
        let psR := u.rectCells.map Cell.ports
        let vsR := u.rectCells.map Cell.verts
        let esR := u.rectCells.map Cell.edges
        Assn.list pCropDesc u.dCrop * Assn.list pRectDesc u.dRect * Assn.list pRefDesc u.dRef *
        Assn.list u.pFaceA (u.outerCells.map Cell.face) * Assn.list u.pFAA u.fAsA * Assn.list u.pFBA u.fBsA *
        Assn.list u.pChA u.chA *
        Assn.list u.pPFA psA.flatten * Assn.list u.pPOA (csrListOffs psA) *
        Assn.list u.pVFA vsA.flatten * Assn.list u.pVOA (csrListOffs vsA) *
        Assn.list u.pEFA esA.flatten * Assn.list u.pEOA (csrListOffs esA) *
        Assn.list u.pFaceR (u.rectCells.map Cell.face) * Assn.list u.pFAR u.fAsR * Assn.list u.pFBR u.fBsR *
        Assn.list u.pChR u.chR *
        Assn.list u.pPFR psR.flatten * Assn.list u.pPOR (csrListOffs psR) *
        Assn.list u.pVFR vsR.flatten * Assn.list u.pVOR (csrListOffs vsR) *
        Assn.list u.pEFR esR.flatten * Assn.list u.pEOR (csrListOffs esR) *
        Assn.list (pWork + 181 * u.S + 87 + 20 * u.S + 33) [u.g0, u.g1, u.g2, u.g3] *
        Assn.list b0.pTank u.side0 * Assn.list b0.pOTN u.otn0 *
        Assn.list b1.pTank u.side1 * Assn.list b1.pOTN u.otn1 *
        Assn.list b2.pTank u.side2 * Assn.list b2.pOTN u.otn2 *
        Assn.list b3.pTank u.side3 * Assn.list b3.pOTN u.otn3) := by
  rw [lcSepBox_eq]
  unfold lcRunSphereMapRO lcRunSphereSkelRO LcRunSphereMapInput.skelIn
  dsimp only
  ac_rfl

private lemma map_ro_to_paste (u : LcRunSphereMapInput) (hEL : u.edges.length = 12)
    (pCropDesc pRectDesc pRefDesc pWork pMapBuf : ℕ) :
    lcRunSphereMapRO u pCropDesc pRectDesc pRefDesc pWork *
      lcRunSphereSkelOut u.skelIn pMapBuf hEL =
      lcRunSpherePasteRO (u.pasteIn hEL) pWork pMapBuf pRefDesc *
      lcSepBox (
        let blk := lcRunChordPieceBlockSpace u.S
        let b0 := lcRunChordPieceBufPtrs (pWork + 33 * u.S + 15) u.S
        let b1 := lcRunChordPieceBufPtrs (pWork + 33 * u.S + 15 + blk) u.S
        let b2 := lcRunChordPieceBufPtrs (pWork + 33 * u.S + 15 + 2 * blk) u.S
        let b3 := lcRunChordPieceBufPtrs (pWork + 33 * u.S + 15 + 3 * blk) u.S
        let psA := u.outerCells.map Cell.ports
        let vsA := u.outerCells.map Cell.verts
        let esA := u.outerCells.map Cell.edges
        let psR := u.rectCells.map Cell.ports
        let vsR := u.rectCells.map Cell.verts
        let esR := u.rectCells.map Cell.edges
        Assn.list pCropDesc u.dCrop * Assn.list pRectDesc u.dRect *
        Assn.list u.pFaceA (u.outerCells.map Cell.face) * Assn.list u.pFAA u.fAsA * Assn.list u.pFBA u.fBsA *
        Assn.list u.pChA u.chA *
        Assn.list u.pPFA psA.flatten * Assn.list u.pPOA (csrListOffs psA) *
        Assn.list u.pVFA vsA.flatten * Assn.list u.pVOA (csrListOffs vsA) *
        Assn.list u.pEFA esA.flatten * Assn.list u.pEOA (csrListOffs esA) *
        Assn.list u.pFaceR (u.rectCells.map Cell.face) * Assn.list u.pFAR u.fAsR * Assn.list u.pFBR u.fBsR *
        Assn.list u.pChR u.chR *
        Assn.list u.pPFR psR.flatten * Assn.list u.pPOR (csrListOffs psR) *
        Assn.list u.pVFR vsR.flatten * Assn.list u.pVOR (csrListOffs vsR) *
        Assn.list u.pEFR esR.flatten * Assn.list u.pEOR (csrListOffs esR) *
        Assn.list (pWork + 181 * u.S + 87 + 12) u.corners *
        Assn.list (pWork + 181 * u.S + 87 + 20) (csrListOffs u.edges) *
        Assn.list (pWork + 181 * u.S + 87 + 33) u.edges.flatten *
        Assn.list b0.pTank u.side0 *
        Assn.list b0.pNT0 (mapT0Table u.M0.toMap) * Assn.list b0.pNT1 (mapT1Table u.M0.toMap) *
        Assn.list b0.pNT2 (mapT2Table u.M0.toMap) * Assn.list b0.pNLab (nodeMapLabEnc u.M0) *
        Assn.list b0.pMeta u.meta0 *
        Assn.list b1.pTank u.side1 *
        Assn.list b1.pNT0 (mapT0Table u.M1.toMap) * Assn.list b1.pNT1 (mapT1Table u.M1.toMap) *
        Assn.list b1.pNT2 (mapT2Table u.M1.toMap) * Assn.list b1.pNLab (nodeMapLabEnc u.M1) *
        Assn.list b1.pMeta u.meta1 *
        Assn.list b2.pTank u.side2 *
        Assn.list b2.pNT0 (mapT0Table u.M2.toMap) * Assn.list b2.pNT1 (mapT1Table u.M2.toMap) *
        Assn.list b2.pNT2 (mapT2Table u.M2.toMap) * Assn.list b2.pNLab (nodeMapLabEnc u.M2) *
        Assn.list b2.pMeta u.meta2 *
        Assn.list b3.pTank u.side3 *
        Assn.list b3.pNT0 (mapT0Table u.M3.toMap) * Assn.list b3.pNT1 (mapT1Table u.M3.toMap) *
        Assn.list b3.pNT2 (mapT2Table u.M3.toMap) * Assn.list b3.pNLab (nodeMapLabEnc u.M3) *
        Assn.list b3.pMeta u.meta3) := by
  rw [lcSepBox_eq]
  unfold lcRunSphereMapRO lcRunSphereSkelOut lcRunSpherePasteRO
    LcRunSphereMapInput.skelIn LcRunSphereMapInput.pasteIn
  dsimp only
  ac_rfl

private lemma map_ro_to_cells (u : LcRunSphereMapInput) (hEL : u.edges.length = 12)
    (pCropDesc pRectDesc pRefDesc pWork pMapBuf : ℕ) :
    lcRunSphereMapRO u pCropDesc pRectDesc pRefDesc pWork *
      lcRunSpherePasteOut (u.pasteIn hEL) (pMapBuf + lcRunMapPasteOff u.S) =
      lcRunSphereCellsRO (u.cellsIn hEL) pCropDesc pRectDesc pRefDesc pWork
        (pMapBuf + lcRunMapPasteOff u.S) *
      lcSepBox (
        let pa := u.pasteIn hEL
        let res := letterPasteRingDet pa.B4 pa.pcs
        let pPasteBuf := pMapBuf + lcRunMapPasteOff u.S
        let blk := lcRunChordPieceBlockSpace u.S
        let b0 := lcRunChordPieceBufPtrs (pWork + 33 * u.S + 15) u.S
        let b1 := lcRunChordPieceBufPtrs (pWork + 33 * u.S + 15 + blk) u.S
        let b2 := lcRunChordPieceBufPtrs (pWork + 33 * u.S + 15 + 2 * blk) u.S
        let b3 := lcRunChordPieceBufPtrs (pWork + 33 * u.S + 15 + 3 * blk) u.S
        Assn.list (pPasteBuf + lcRunPasteSphTabOff u.S 0) (mapT0Table res.1.toMap) *
        Assn.list (pPasteBuf + lcRunPasteSphTabOff u.S 1) (mapT1Table res.1.toMap) *
        Assn.list (pPasteBuf + lcRunPasteSphTabOff u.S 2) (mapT2Table res.1.toMap) *
        Assn.list (pWork + 181 * u.S + 87 + 12) u.corners *
        Assn.list (pWork + 181 * u.S + 87 + 20) (csrListOffs u.edges) *
        Assn.list (pWork + 181 * u.S + 87 + 33) u.edges.flatten *
        Assn.list (pWork + 181 * u.S + 87 + 20 * u.S + 33) [u.g0, u.g1, u.g2, u.g3] *
        Assn.list b0.pOTN u.otn0 *
        Assn.list b0.pNT0 (mapT0Table u.M0.toMap) * Assn.list b0.pNT1 (mapT1Table u.M0.toMap) *
        Assn.list b0.pNT2 (mapT2Table u.M0.toMap) * Assn.list b0.pNLab (nodeMapLabEnc u.M0) *
        Assn.list b0.pMeta u.meta0 *
        Assn.list b1.pOTN u.otn1 *
        Assn.list b1.pNT0 (mapT0Table u.M1.toMap) * Assn.list b1.pNT1 (mapT1Table u.M1.toMap) *
        Assn.list b1.pNT2 (mapT2Table u.M1.toMap) * Assn.list b1.pNLab (nodeMapLabEnc u.M1) *
        Assn.list b1.pMeta u.meta1 *
        Assn.list b2.pOTN u.otn2 *
        Assn.list b2.pNT0 (mapT0Table u.M2.toMap) * Assn.list b2.pNT1 (mapT1Table u.M2.toMap) *
        Assn.list b2.pNT2 (mapT2Table u.M2.toMap) * Assn.list b2.pNLab (nodeMapLabEnc u.M2) *
        Assn.list b2.pMeta u.meta2 *
        Assn.list b3.pOTN u.otn3 *
        Assn.list b3.pNT0 (mapT0Table u.M3.toMap) * Assn.list b3.pNT1 (mapT1Table u.M3.toMap) *
        Assn.list b3.pNT2 (mapT2Table u.M3.toMap) * Assn.list b3.pNLab (nodeMapLabEnc u.M3) *
        Assn.list b3.pMeta u.meta3) := by
  rw [lcSepBox_eq]
  unfold lcRunSphereMapRO lcRunSpherePasteOut lcRunSphereCellsRO LcRunSphereMapInput.cellsIn
  dsimp only
  ac_rfl

private lemma drop_paste_mp (u : LcRunSphereMapInput) (hEL : u.edges.length = 12) (pMapBuf : ℕ) :
    lcRunSpherePasteOut (u.pasteIn hEL) (pMapBuf + lcRunMapPasteOff u.S) *
      lcRunSphereCellsOut (u.cellsIn hEL) (pMapBuf + lcRunMapCellsOff u.S) ≤
      (if h : u.edges.length = 12 then lcRunSphereMapOut u pMapBuf h else ⊥) * Assn.gc := by
  rw [dite_eq_left hEL]
  unfold lcRunSpherePasteOut lcRunSphereMapOut
  dsimp only
  have hmp : (let pa := u.pasteIn hEL; let res := letterPasteRingDet pa.B4 pa.pcs;
      let pPasteBuf := pMapBuf + lcRunMapPasteOff u.S;
      Assn.list (pPasteBuf + lcRunPasteMpOff) (u.otn0.map (res.2.2.getD 0 id)) *
      Assn.list (pPasteBuf + lcRunPasteMpOff + u.FA) (u.otn1.map (res.2.2.getD 1 id)) *
      Assn.list (pPasteBuf + lcRunPasteMpOff + u.FA + u.FR) (u.otn2.map (res.2.2.getD 2 id)) *
      Assn.list (pPasteBuf + lcRunPasteMpOff + 2 * u.FA + u.FR) (u.otn3.map (res.2.2.getD 3 id))) ≤
      Assn.gc := Affine.noDebt
  dsimp only at hmp
  refine (by ac_rfl : _ = _ * _).trans_le (Assn.mul_le_mul_of_le le_rfl hmp)

private lemma drop_skel_out (u : LcRunSphereMapInput) (hEL : u.edges.length = 12) (pMapBuf : ℕ) :
    lcRunSphereSkelOut u.skelIn pMapBuf hEL ≤ Assn.gc := by
  unfold lcRunSphereSkelOut; exact Affine.noDebt

private lemma map_space_arith (pMapBuf S w : ℕ) (h : pMapBuf + lcRunSphereMapSpace S < 2 ^ w) :
    pMapBuf + lcRunSphereSkelSpace S < 2 ^ w ∧
    pMapBuf + lcRunMapPasteOff S + lcRunSpherePasteSpace S < 2 ^ w ∧
    pMapBuf + 656 * S + 485 = pMapBuf + lcRunMapPasteOff S ∧
    pMapBuf + 656 * S + 485 + 2692 * S + 1566 = pMapBuf + lcRunMapCellsOff S := by
  unfold lcRunSphereMapSpace lcRunSphereSkelSpace lcRunSpherePasteSpace
    lcRunMapPasteOff lcRunMapCellsOff at *
  wr_omega

private lemma cells_pre_extract {w : ℕ} {u : LcRunSphereMapInput} {hEL : u.edges.length = 12}
    {pCropDesc pRectDesc pRefDesc pWork pMapBuf : ℕ}
    (h : LcRunSphereCellsPre w (u.cellsIn hEL) pCropDesc pRectDesc pRefDesc pWork
      (pMapBuf + lcRunMapPasteOff u.S) (pMapBuf + lcRunMapCellsOff u.S)) :
    u.FA ≤ u.S ∧ u.FR ≤ u.S ∧ u.dRef.length = 16 ∧ u.dRef[14]! = u.FA ∧ u.dRef[15]! = u.FR ∧
    pRefDesc + 16 < 2 ^ w ∧ pWork + lcRunChordsWorkSpace u.S < 2 ^ w := by
  rcases h with ⟨_, _, _, _, _, _, _, _, hFA, hFR, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, hRfL, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, hRf14, hRf15, _, _, hpRf, hpWk, _⟩
  exact ⟨hFA, hFR, hRfL, hRf14, hRf15, hpRf, hpWk⟩

attribute [local irreducible] lcRunSphereMapRO lcRunSphereMapOut lcRunSphereSkelRO
  lcRunSphereSkelOut lcRunSpherePasteRO lcRunSpherePasteOut lcRunSphereCellsRO
  lcRunSphereCellsOut

set_option maxHeartbeats 600000 in
public theorem lcRunSphereMap_meets {w : ℕ} {p : Program}
    {fn skelP pasteP cellsP : ℕ}
    (hp : p.procs[fn]? = some (lcRunSphereMap skelP pasteP cellsP))
    (hSk : Meets w p skelP ((lcRunSphereSkelSpec w).withCost fun x _ => lcRunSphereSkelCost x.S))
    (hPa : Meets w p pasteP ((lcRunSpherePasteSpec w).withCost fun x _ => lcRunSpherePasteCost x.S))
    (hCe : Meets w p cellsP ((lcRunSphereCellsSpec w).withCost fun x _ => lcRunSphereCellsCost x.S)) :
    Meets w p fn ((lcRunSphereMapSpec w).withCost fun u _ => lcRunSphereMapCost u.S) := by
  sep_enter u with hPre
  dsimp only [lcRunSphereMapCost]
  rcases hPre with ⟨hEL, hCL, hFlLe, hC_lt, hFl_lt, hF0, hF1, hF2, hF3,
    hm0L, hm1L, hm2L, hm3L, hm0, hm1, hm2, hm3,
    hPVal, hB4Lo, hB4Hi, hSphF, hO0L, hO1L, hO2L, hO3L, hO0Le, hO1Le, hO2Le, hO3Le,
    hpMap, hw2692, hCePre⟩
  obtain ⟨hFA, hFR, hRfL, hRf14, hRf15, hpRf, hpWk⟩ := cells_pre_extract hCePre
  obtain ⟨hpSk, hpPa', hSkOff, hCeOff⟩ := map_space_arith pMapBuf u.S w hpMap
  dsimp only [lcRunSphereMapSpace] at hpMap
  have hw_lit : 2692 < 2 ^ w := lt_of_le_of_lt (Nat.le_add_left _ _) hw2692
  have : 485 < 2 ^ w := lt_trans (by decide) hw_lit
  have : 656 < 2 ^ w := lt_trans (by decide) hw_lit
  have : 1566 < 2 ^ w := lt_trans (by decide) hw_lit
  have : 2692 < 2 ^ w := hw_lit
  sep_apply peel_map_buf pMapBuf u.S
  sep_step
  sep_step; subst pPasteBuf
  sep_step; subst pCellsBuf
  -- Call 1: lcRunSphereSkel
  have hSkWk : pWork + lcRunChordsWorkSpace u.skelIn.S < 2 ^ w := hpWk
  have hSkSp : pMapBuf + lcRunSphereSkelSpace u.skelIn.S < 2 ^ w := hpSk
  have hSk80 : 80 * u.skelIn.S + 656 < 2 ^ w :=
    lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_right u.S (by decide)) (by decide)) hw2692
  sep_apply map_ro_to_skel u pCropDesc pRectDesc pRefDesc pWork
  have hFreeSk : Assn.free pMapBuf (lcRunSphereSkelSpace u.S) =
      Assn.free pMapBuf (lcRunSphereSkelSpace u.skelIn.S) := rfl
  sep_apply hFreeSk
  -- expose skeleton input bounds on u.skelIn
  have hSkCL : u.skelIn.corners.length = 8 := hCL
  have hSkEL : u.skelIn.edges.length = 12 := hEL
  have hSkFl : u.skelIn.edges.flatten.length ≤ 20 * u.skelIn.S := hFlLe
  have hSkF0 : u.skelIn.M0.F ≤ u.skelIn.S := hF0
  have hSkF1 : u.skelIn.M1.F ≤ u.skelIn.S := hF1
  have hSkF2 : u.skelIn.M2.F ≤ u.skelIn.S := hF2
  have hSkF3 : u.skelIn.M3.F ≤ u.skelIn.S := hF3
  have hSkm0L : u.skelIn.meta0.length = 6 := hm0L
  have hSkm1L : u.skelIn.meta1.length = 6 := hm1L
  have hSkm2L : u.skelIn.meta2.length = 6 := hm2L
  have hSkm3L : u.skelIn.meta3.length = 6 := hm3L
  have hSkm0 : u.skelIn.meta0[2]! = u.skelIn.M0.F := hm0
  have hSkm1 : u.skelIn.meta1[2]! = u.skelIn.M1.F := hm1
  have hSkm2 : u.skelIn.meta2[2]! = u.skelIn.M2.F := hm2
  have hSkm3 : u.skelIn.meta3[2]! = u.skelIn.M3.F := hm3
  sep_step from u.skelIn
  have hSkOut : (if h : u.skelIn.edges.length = 12 then lcRunSphereSkelOut u.skelIn pMapBuf h else ⊥) =
      lcRunSphereSkelOut u.skelIn pMapBuf hEL := dite_eq_left hEL
  sep_apply hSkOut
  sep_apply (map_ro_to_skel u pCropDesc pRectDesc pRefDesc pWork).symm
  -- Call 2: lcRunSpherePaste
  have hPaWk : pWork + lcRunChordsWorkSpace (u.pasteIn hEL).S < 2 ^ w := hpWk
  have hPaSk : pMapBuf + lcRunSphereSkelSpace (u.pasteIn hEL).S < 2 ^ w := hpSk
  have hPaSp : (pMapBuf + 656 * u.S + 485) + lcRunSpherePasteSpace (u.pasteIn hEL).S < 2 ^ w := by
    rw [hSkOff]; exact hpPa'
  have hPa168 : 168 * (u.pasteIn hEL).S + 2692 < 2 ^ w := hw2692
  sep_apply map_ro_to_paste u hEL pCropDesc pRectDesc pRefDesc pWork pMapBuf
  have hFreePa : Assn.free (pMapBuf + lcRunMapPasteOff u.S) (lcRunSpherePasteSpace u.S) =
      Assn.free (pMapBuf + 656 * u.S + 485) (lcRunSpherePasteSpace (u.pasteIn hEL).S) := by
    rw [← hSkOff]; rfl
  sep_apply hFreePa
  -- expose paste input bounds on u.pasteIn hEL
  have hPaB4 : (u.pasteIn hEL).B4.F ≤ 80 * (u.pasteIn hEL).S + 48 := hB4Hi
  have hPaF0 : (u.pasteIn hEL).M0.F ≤ (u.pasteIn hEL).S := hF0
  have hPaF1 : (u.pasteIn hEL).M1.F ≤ (u.pasteIn hEL).S := hF1
  have hPaF2 : (u.pasteIn hEL).M2.F ≤ (u.pasteIn hEL).S := hF2
  have hPaF3 : (u.pasteIn hEL).M3.F ≤ (u.pasteIn hEL).S := hF3
  have hPaSphF : (letterPasteRingDet (u.pasteIn hEL).B4 (u.pasteIn hEL).pcs).1.F ≤
      84 * (u.pasteIn hEL).S + 48 := hSphF
  have hPaFA : (u.pasteIn hEL).FA ≤ (u.pasteIn hEL).S := hFA
  have hPaFR : (u.pasteIn hEL).FR ≤ (u.pasteIn hEL).S := hFR
  have hPaO0 : (u.pasteIn hEL).otn0.length = (u.pasteIn hEL).FA := hO0L
  have hPaO1 : (u.pasteIn hEL).otn1.length = (u.pasteIn hEL).FR := hO1L
  have hPaO2 : (u.pasteIn hEL).otn2.length = (u.pasteIn hEL).FA := hO2L
  have hPaO3 : (u.pasteIn hEL).otn3.length = (u.pasteIn hEL).FR := hO3L
  have hPaRfL : (u.pasteIn hEL).dRef.length = 16 := hRfL
  have hPaRf14 : (u.pasteIn hEL).dRef[14]! = (u.pasteIn hEL).FA := hRf14
  have hPaRf15 : (u.pasteIn hEL).dRef[15]! = (u.pasteIn hEL).FR := hRf15
  sep_step from (u.pasteIn hEL)
  have hPaOut : lcRunSpherePasteOut (u.pasteIn hEL) (pMapBuf + 656 * u.S + 485) =
      lcRunSpherePasteOut (u.pasteIn hEL) (pMapBuf + lcRunMapPasteOff u.S) := by rw [hSkOff]
  sep_apply hPaOut
  sep_apply (map_ro_to_paste u hEL pCropDesc pRectDesc pRefDesc pWork pMapBuf).symm
  sep_apply drop_skel_out u hEL pMapBuf
  -- Call 3: lcRunSphereCells
  sep_apply map_ro_to_cells u hEL pCropDesc pRectDesc pRefDesc pWork pMapBuf
  have hCeRO : lcRunSphereCellsRO (u.cellsIn hEL) pCropDesc pRectDesc pRefDesc pWork
        (pMapBuf + lcRunMapPasteOff u.S) =
      lcRunSphereCellsRO (u.cellsIn hEL) pCropDesc pRectDesc pRefDesc pWork
        (pMapBuf + 656 * u.S + 485) := by rw [← hSkOff]
  have hFreeCe : Assn.free (pMapBuf + lcRunMapCellsOff u.S) (lcRunSphereCellsSpace u.S) =
      Assn.free (pMapBuf + 656 * u.S + 485 + 2692 * u.S + 1566)
        (lcRunSphereCellsSpace (u.cellsIn hEL).S) := by rw [← hCeOff]; rfl
  have hCePre' : LcRunSphereCellsPre w (u.cellsIn hEL) pCropDesc pRectDesc pRefDesc pWork
      (pMapBuf + 656 * u.S + 485) (pMapBuf + 656 * u.S + 485 + 2692 * u.S + 1566) := by
    rwa [hCeOff, hSkOff]
  sep_apply hCeRO
  sep_apply hFreeCe
  sep_step from (u.cellsIn hEL)
  sep_apply hCeRO.symm
  have hCeOut : lcRunSphereCellsOut (u.cellsIn hEL) (pMapBuf + 656 * u.S + 485 + 2692 * u.S + 1566) =
      lcRunSphereCellsOut (u.cellsIn hEL) (pMapBuf + lcRunMapCellsOff u.S) := by rw [hCeOff]
  sep_apply hCeOut
  sep_apply (map_ro_to_cells u hEL pCropDesc pRectDesc pRefDesc pWork pMapBuf).symm
  sep_apply drop_paste_mp u hEL pMapBuf
  dsimp only [lcRunSphereSkelCost, lcRunSpherePasteCost, lcRunSphereCellsCost]
  sep_step
  exact ⟨hEL, hkc⟩

end MinorDecomp
