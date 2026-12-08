/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunTabs
public import MinorDecomp.Nest.BandAlgoGluePiece2
public import MinorDecomp.Nest.BandAlgoLetterHandleCertStrip
import MinorDecomp.Wram.FastArithHook

/-!
# Shared Table Layouts for Stages (d) and (e) of `bandLetterHandleRun`

Defines the pointer records, descriptor lists, word-size fit predicates, and separation-logic
table assertions for the sphere and host stages of the handle letter Word-RAM program
(`letterHandleDet` in `Nest/BandAlgoLetterHandleDet.lean`), in the style of
`Nest/BandAlgoLetterHandleRunTabs.lean`:

- `LhRunChordPtrs` / `lhRunChordTabs`: flag list `Φ` and node list `nds` of one chord piece.
- `lhRunSphPieceRecs` / `lhRunSphChordTab`: exact 10-word chord table of `sp.sphCells` written
  by eight calls of `lcPieceCells`.
- `LhRunSpherePtrs` / `lhRunSphereTabs`: Stage (d) (`lhRunSphere`) outputs for
  `letterHandleSphereDet idx cr rc rfA rfR` (boundaries, gaps, rotated hole `Ωc`, all eight chords,
  the pasted sphere map `A_sph`, its cells, faces, chord table, node mask, edge-cell table, and
  all `3n + 2` level cycles `D_i`, traces `Γ_i`, and masks).
- `LhRunHostPtrs` / `lhRunHostTabs`: Stage (e) (`lhRunHost`) outputs for
  `letterHandleHostDet cr rc rfA rfR sp` (`H.encode` and `holeIdx`).
- `lhRunStripPost`: the fixed-form strip-entry postcondition on `st : LetterHandleStripOut`
  required by `letterHandleDet_certifies` and `lhRunChildCylSpec`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-! ## 0. Fixed Strip-Entry Postcondition Predicate -/

/-- Fixed-form strip-entry postcondition for `st : LetterHandleStripOut` (matching
`letterHandleDet_certifies` and `lemma107HandleRunPost`). -/
noncomputable def lhRunStripPost (idx : Lemma107Idx) (st : LetterHandleStripOut) : Prop :=
  ∃ (H : LetterHandlePre idx) (cc : LetterHandleCropCert H) (M_CI0 : List ℕ) (rem : ℕ),
    LetterHandleStripHyp (letterHandleStripInput cc M_CI0 rem) st

/-! ## 1. Chord Piece Tables (`lhRunChordTabs`) -/

/-- Pointer record for one chord piece's flag list `Φ` and node list `nds`. -/
structure LhRunChordPtrs where
  pPhi : ℕ
  pNds : ℕ

/-- The 6-word descriptor entry `[pc.i1, pc.i2, pc.Φ.length, pc.nds.length, pt.pPhi, pt.pNds]`
for one chord piece `pc`. -/
def LhRunChordPtrs.desc (pt : LhRunChordPtrs) (pc : LetterCrossChordDet) : List ℕ :=
  [pc.i1, pc.i2, pc.Φ.length, pc.nds.length, pt.pPhi, pt.pNds]

/-- Owned flag and node lists for one chord piece `pc`. -/
def lhRunChordTabs (pc : LetterCrossChordDet) (pt : LhRunChordPtrs) : Assn :=
  Assn.list pt.pPhi pc.Φ * Assn.list pt.pNds pc.nds

/-- Word-size fit condition for one chord piece's pointers. -/
def LhRunChordPtrs.Fits (pt : LhRunChordPtrs) (pc : LetterCrossChordDet) (w : ℕ) : Prop :=
  pt.pPhi + pc.Φ.length < 2 ^ w ∧ pt.pNds + pc.nds.length < 2 ^ w

/-! ## 2. Exact 10-Word Chord Table of `A_sph` -/

/-- Kept piece-cell records accumulated by calling `lcPieceCells` on the eight pieces of
`letterHandleSphereDet` in cycle order `[W1, S1 1, W4, S1 0, W3, S2 1, W2, S2 0]`. -/
noncomputable def lhRunSphPieceRecs (cr : LetterHandleCropDet) (rc : Fin 2 → LetterCrossRectDet)
    (rfA : LetterRefinedDet) (rfR : Fin 2 → LetterRefinedDet)
    (sp : LetterHandleSphereDet) : List (Cell × ℕ × ℕ × List ℕ) :=
  let pieces := letterHandlePieceList sp.W1 sp.W2 sp.W3 sp.W4 sp.S1 sp.S2
  let pst := letterPasteRingDet
    (letterHandleSkelDet rc sp.Xb sp.Yb sp.inG1 sp.inG2 sp.inG3 sp.inG4
      sp.W1 sp.W2 sp.W3 sp.W4 sp.S1 sp.S2)
    (letterHandlePastesDet rc sp.W1 sp.W2 sp.W3 sp.W4 sp.S1 sp.S2)
  let liftP (i : ℕ) : ℕ → ℕ := pst.2.2.getD i id
  let chA := lcRefineChordTabDet cr.ring.M_out.F rfA.M cr.ring.outerCells cr.ring.outerCells.length
  let chR (φ : Fin 2) := lcRefineChordTabDet (rc φ).M_rect.F (rfR φ).M (rc φ).rectCells
    (rc φ).rectCells.length
  let srcA := (cr.ring.outerCells, rfA.faceAs, rfA.faceBs, chA, rfA.M.F)
  let srcR (φ : Fin 2) := ((rc φ).rectCells, (rfR φ).faceAs, (rfR φ).faceBs, chR φ, (rfR φ).M.F)
  let srcs := [srcA, srcR 1, srcA, srcR 0, srcA, srcR 1, srcA, srcR 0]
  (List.range 8).flatMap fun i =>
    let s := srcs.getD i srcA
    let pc := pieces.getD i sp.W1
    let mp := tab s.2.2.2.2 fun z => liftP i (pc.otn.getD z 0)
    (List.range s.1.length).filterMap (lcPieceCellRec s.1 s.2.1 s.2.2.1 pc.side mp s.2.2.2.1)

/-- The exact 10-word chord table of `sp.sphCells` written by `lcPieceCells` in Stage (d). -/
noncomputable def lhRunSphChordTab (cr : LetterHandleCropDet) (rc : Fin 2 → LetterCrossRectDet)
    (rfA : LetterRefinedDet) (rfR : Fin 2 → LetterRefinedDet)
    (sp : LetterHandleSphereDet) : List ℕ :=
  ((lhRunSphPieceRecs cr rc rfA rfR sp).map (·.2.2.2)).flatten

/-! ## 3. Stage (d): Sphere Tables (`lhRunSphereTabs`) -/

/-- Pointer record for the outputs of Stage (d) (`lhRunSphere`) computing
`sp := letterHandleSphereDet idx cr rc rfA rfR`. -/
structure LhRunSpherePtrs where
  pDesc : ℕ
  pChDesc : ℕ
  pXbA : ℕ
  pYbA : ℕ
  pLamA : ℕ
  pXbB : ℕ
  pYbB : ℕ
  pLamB : ℕ
  pOmC : ℕ
  pInG1 : ℕ
  pInG2 : ℕ
  pInG3 : ℕ
  pInG4 : ℕ
  w1 : LhRunChordPtrs
  w2 : LhRunChordPtrs
  w3 : LhRunChordPtrs
  w4 : LhRunChordPtrs
  sA1 : LhRunChordPtrs
  sA2 : LhRunChordPtrs
  sB1 : LhRunChordPtrs
  sB2 : LhRunChordPtrs
  pSphT0 : ℕ
  pSphT1 : ℕ
  pSphT2 : ℕ
  pSphLb : ℕ
  pSphLabTab : ℕ
  pSphIsNode : ℕ
  pSCFace : ℕ
  pSCNp : ℕ
  pSCPF : ℕ
  pSCPO : ℕ
  pSCVF : ℕ
  pSCVO : ℕ
  pSCEF : ℕ
  pSCEO : ℕ
  pSCFA : ℕ
  pSCFB : ℕ
  pSCCh : ℕ
  pSphEdgeCell : ℕ
  pDVFlat : ℕ
  pDVOffs : ℕ
  pDEFlat : ℕ
  pDEOffs : ℕ
  pGamFlat : ℕ
  pGamOffs : ℕ
  pInV : ℕ
  pInE : ℕ
  pCoreE : ℕ
  pCoreVTop : ℕ
  pCoreETop : ℕ
  pGamTop : ℕ
  pDTopV : ℕ

/-- The 48-word chord descriptor written at `pt.pChDesc` (6 words per chord in order
`W1, W2, W3, W4, S1 0, S2 0, S1 1, S2 1`). -/
def LhRunSpherePtrs.chDesc (pt : LhRunSpherePtrs) (sp : LetterHandleSphereDet) : List ℕ :=
  pt.w1.desc sp.W1 ++ pt.w2.desc sp.W2 ++ pt.w3.desc sp.W3 ++ pt.w4.desc sp.W4 ++
  pt.sA1.desc (sp.S1 0) ++ pt.sA2.desc (sp.S2 0) ++
  pt.sB1.desc (sp.S1 1) ++ pt.sB2.desc (sp.S2 1)

/-- The 66-word descriptor written at `pt.pDesc` summarizing Stage (d) scalars (indices `0..22`)
and table pointers (indices `23..65`). -/
def LhRunSpherePtrs.desc (pt : LhRunSpherePtrs) (idx : Lemma107Idx)
    (sp : LetterHandleSphereDet) : List ℕ :=
  let top := 3 * idx.n + 1
  let sps := sp.sphCells.map Cell.ports
  let svs := sp.sphCells.map Cell.verts
  let ses := sp.sphCells.map Cell.edges
  let dvs := sp.D.map Cycle.verts
  [(sp.Xb 0).length, (sp.Yb 0).length, (sp.Λ 0).length,
   (sp.Xb 1).length, (sp.Yb 1).length, (sp.Λ 1).length,
   sp.Ωc.length, sp.inG1.length, sp.inG2.length, sp.inG3.length, sp.inG4.length,
   sp.fa, sp.A_sph.F, sp.fOpen, sp.fOut,
   sp.sphCells.length, sps.flatten.length, svs.flatten.length, ses.flatten.length,
   (sp.lv.Γ.getD top []).length, (sp.D.getD top ⟨[], []⟩).verts.length,
   dvs.flatten.length, sp.lv.Γ.flatten.length,
   pt.pChDesc,
   pt.pXbA, pt.pYbA, pt.pLamA, pt.pXbB, pt.pYbB, pt.pLamB,
   pt.pOmC, pt.pInG1, pt.pInG2, pt.pInG3, pt.pInG4,
   pt.pSphT0, pt.pSphT1, pt.pSphT2, pt.pSphLb, pt.pSphLabTab, pt.pSphIsNode,
   pt.pSCFace, pt.pSCNp, pt.pSCPF, pt.pSCPO, pt.pSCVF, pt.pSCVO, pt.pSCEF, pt.pSCEO,
   pt.pSCFA, pt.pSCFB, pt.pSCCh, pt.pSphEdgeCell,
   pt.pDVFlat, pt.pDVOffs, pt.pDEFlat, pt.pDEOffs, pt.pGamFlat, pt.pGamOffs,
   pt.pInV, pt.pInE, pt.pCoreE, pt.pCoreVTop, pt.pCoreETop, pt.pGamTop, pt.pDTopV]

/-- Owned output tables of Stage (d) (`lhRunSphere`) for
`sp := letterHandleSphereDet idx cr rc rfA rfR`.
The pasted sphere map `sp.A_sph` is stored in both `nodeMapLabEnc` form (for `layerSideMasks`
and `lcPeelNearMap`) and `nodeMapLabTable` form (for `"bandLetterBuild"`), its cells in exact
CSR form, its 10-word chord table as `lhRunSphChordTab`, and all `3n + 2` level cycles, traces,
and masks (plus exact copies of the top trace `Γ_top`, top cycle vertices `D_top.verts`,
`coreVTop`, and `coreETop`). -/
noncomputable def lhRunSphereTabs (idx : Lemma107Idx) (cr : LetterHandleCropDet)
    (rc : Fin 2 → LetterCrossRectDet) (rfA : LetterRefinedDet) (rfR : Fin 2 → LetterRefinedDet)
    (pt : LhRunSpherePtrs) : Assn :=
  let sp := letterHandleSphereDet idx cr rc rfA rfR
  let G := idx.S.graph
  let top := 3 * idx.n + 1
  let sps := sp.sphCells.map Cell.ports
  let svs := sp.sphCells.map Cell.verts
  let ses := sp.sphCells.map Cell.edges
  let dvs := sp.D.map Cycle.verts
  let des := sp.D.map Cycle.edges
  Assn.list pt.pDesc (pt.desc idx sp) *
  Assn.list pt.pChDesc (pt.chDesc sp) *
  Assn.list pt.pXbA (sp.Xb 0) * Assn.list pt.pYbA (sp.Yb 0) * Assn.list pt.pLamA (sp.Λ 0) *
  Assn.list pt.pXbB (sp.Xb 1) * Assn.list pt.pYbB (sp.Yb 1) * Assn.list pt.pLamB (sp.Λ 1) *
  Assn.list pt.pOmC sp.Ωc *
  Assn.list pt.pInG1 sp.inG1 * Assn.list pt.pInG2 sp.inG2 *
  Assn.list pt.pInG3 sp.inG3 * Assn.list pt.pInG4 sp.inG4 *
  lhRunChordTabs sp.W1 pt.w1 * lhRunChordTabs sp.W2 pt.w2 *
  lhRunChordTabs sp.W3 pt.w3 * lhRunChordTabs sp.W4 pt.w4 *
  lhRunChordTabs (sp.S1 0) pt.sA1 * lhRunChordTabs (sp.S2 0) pt.sA2 *
  lhRunChordTabs (sp.S1 1) pt.sB1 * lhRunChordTabs (sp.S2 1) pt.sB2 *
  Assn.list pt.pSphT0 (mapT0Table sp.A_sph.toMap) *
  Assn.list pt.pSphT1 (mapT1Table sp.A_sph.toMap) *
  Assn.list pt.pSphT2 (mapT2Table sp.A_sph.toMap) *
  Assn.list pt.pSphLb (nodeMapLabEnc sp.A_sph) *
  Assn.list pt.pSphLabTab (nodeMapLabTable sp.A_sph) *
  Assn.list pt.pSphIsNode (lcNodeMaskDet sp.A_sph G.n) *
  Assn.list pt.pSCFace (sp.sphCells.map Cell.face) *
  Assn.list pt.pSCNp (sp.sphCells.map fun c => c.ports.length) *
  Assn.list pt.pSCPF sps.flatten * Assn.list pt.pSCPO (csrListOffs sps) *
  Assn.list pt.pSCVF svs.flatten * Assn.list pt.pSCVO (csrListOffs svs) *
  Assn.list pt.pSCEF ses.flatten * Assn.list pt.pSCEO (csrListOffs ses) *
  Assn.list pt.pSCFA sp.sphFaceAs * Assn.list pt.pSCFB sp.sphFaceBs *
  Assn.list pt.pSCCh (lhRunSphChordTab cr rc rfA rfR sp) *
  Assn.list pt.pSphEdgeCell (lcEdgeCellTabDet sp.sphCells G.m) *
  Assn.list pt.pDVFlat dvs.flatten * Assn.list pt.pDVOffs (csrListOffs dvs) *
  Assn.list pt.pDEFlat des.flatten * Assn.list pt.pDEOffs (csrListOffs des) *
  Assn.list pt.pGamFlat sp.lv.Γ.flatten * Assn.list pt.pGamOffs (csrListOffs sp.lv.Γ) *
  Assn.list pt.pInV sp.lv.insideV.flatten *
  Assn.list pt.pInE sp.lv.insideE.flatten *
  Assn.list pt.pCoreE sp.lv.coreE.flatten *
  Assn.list pt.pCoreVTop sp.lv.coreVTop *
  Assn.list pt.pCoreETop sp.lv.coreETop *
  Assn.list pt.pGamTop (sp.lv.Γ.getD top []) *
  Assn.list pt.pDTopV (sp.D.getD top ⟨[], []⟩).verts

/-- Word-size fit condition for every output pointer of Stage (d). -/
def LhRunSpherePtrs.Fits (pt : LhRunSpherePtrs) (idx : Lemma107Idx) (cr : LetterHandleCropDet)
    (rc : Fin 2 → LetterCrossRectDet) (rfA : LetterRefinedDet) (rfR : Fin 2 → LetterRefinedDet)
    (w : ℕ) : Prop :=
  let sp := letterHandleSphereDet idx cr rc rfA rfR
  let G := idx.S.graph
  let top := 3 * idx.n + 1
  let sps := sp.sphCells.map Cell.ports
  let svs := sp.sphCells.map Cell.verts
  let ses := sp.sphCells.map Cell.edges
  let dvs := sp.D.map Cycle.verts
  let des := sp.D.map Cycle.edges
  pt.pDesc + 66 < 2 ^ w ∧ pt.pChDesc + 48 < 2 ^ w ∧
  pt.pXbA + (sp.Xb 0).length < 2 ^ w ∧ pt.pYbA + (sp.Yb 0).length < 2 ^ w ∧
  pt.pLamA + (sp.Λ 0).length < 2 ^ w ∧
  pt.pXbB + (sp.Xb 1).length < 2 ^ w ∧ pt.pYbB + (sp.Yb 1).length < 2 ^ w ∧
  pt.pLamB + (sp.Λ 1).length < 2 ^ w ∧
  pt.pOmC + sp.Ωc.length < 2 ^ w ∧
  pt.pInG1 + sp.inG1.length < 2 ^ w ∧ pt.pInG2 + sp.inG2.length < 2 ^ w ∧
  pt.pInG3 + sp.inG3.length < 2 ^ w ∧ pt.pInG4 + sp.inG4.length < 2 ^ w ∧
  pt.w1.Fits sp.W1 w ∧ pt.w2.Fits sp.W2 w ∧ pt.w3.Fits sp.W3 w ∧ pt.w4.Fits sp.W4 w ∧
  pt.sA1.Fits (sp.S1 0) w ∧ pt.sA2.Fits (sp.S2 0) w ∧
  pt.sB1.Fits (sp.S1 1) w ∧ pt.sB2.Fits (sp.S2 1) w ∧
  pt.pSphT0 + sp.A_sph.F < 2 ^ w ∧ pt.pSphT1 + sp.A_sph.F < 2 ^ w ∧
  pt.pSphT2 + sp.A_sph.F < 2 ^ w ∧ pt.pSphLb + sp.A_sph.F < 2 ^ w ∧
  pt.pSphLabTab + sp.A_sph.F < 2 ^ w ∧ pt.pSphIsNode + G.n < 2 ^ w ∧
  pt.pSCFace + sp.sphCells.length < 2 ^ w ∧ pt.pSCNp + sp.sphCells.length < 2 ^ w ∧
  pt.pSCPF + sps.flatten.length < 2 ^ w ∧ pt.pSCPO + sp.sphCells.length + 1 < 2 ^ w ∧
  pt.pSCVF + svs.flatten.length < 2 ^ w ∧ pt.pSCVO + sp.sphCells.length + 1 < 2 ^ w ∧
  pt.pSCEF + ses.flatten.length < 2 ^ w ∧ pt.pSCEO + sp.sphCells.length + 1 < 2 ^ w ∧
  pt.pSCFA + sp.sphFaceAs.length < 2 ^ w ∧ pt.pSCFB + sp.sphFaceBs.length < 2 ^ w ∧
  pt.pSCCh + 10 * sp.sphCells.length < 2 ^ w ∧ pt.pSphEdgeCell + G.m < 2 ^ w ∧
  pt.pDVFlat + dvs.flatten.length < 2 ^ w ∧ pt.pDVOffs + sp.D.length + 1 < 2 ^ w ∧
  pt.pDEFlat + des.flatten.length < 2 ^ w ∧ pt.pDEOffs + sp.D.length + 1 < 2 ^ w ∧
  pt.pGamFlat + sp.lv.Γ.flatten.length < 2 ^ w ∧ pt.pGamOffs + sp.lv.Γ.length + 1 < 2 ^ w ∧
  pt.pInV + sp.lv.insideV.flatten.length < 2 ^ w ∧
  pt.pInE + sp.lv.insideE.flatten.length < 2 ^ w ∧
  pt.pCoreE + sp.lv.coreE.flatten.length < 2 ^ w ∧
  pt.pCoreVTop + sp.lv.coreVTop.length < 2 ^ w ∧
  pt.pCoreETop + sp.lv.coreETop.length < 2 ^ w ∧
  pt.pGamTop + (sp.lv.Γ.getD top []).length < 2 ^ w ∧
  pt.pDTopV + (sp.D.getD top ⟨[], []⟩).verts.length < 2 ^ w

/-! ## 4. Stage (e): Host Tables (`lhRunHostTabs`) -/

/-- Pointer record for the outputs of Stage (e) (`lhRunHost`) computing
`hs := letterHandleHostDet cr rc rfA rfR sp`. -/
structure LhRunHostPtrs where
  pDesc : ℕ
  pHEnc : ℕ

/-- The 3-word descriptor written at `pt.pDesc` summarizing Stage (e) scalars (`H.encode.length`,
`holeIdx.1`) and host encoding pointer `pHEnc`. -/
def LhRunHostPtrs.desc (pt : LhRunHostPtrs) (hs : LetterHandleHostDet) : List ℕ :=
  [hs.H.encode.length, hs.holeIdx.1, pt.pHEnc]

/-- Owned output tables of Stage (e) (`lhRunHost`) for
`hs := letterHandleHostDet cr rc rfA rfR sp`: the 3-word descriptor and exact `hs.H.encode`
written by `lcBuildHostRend`. -/
def lhRunHostTabs (hs : LetterHandleHostDet) (pt : LhRunHostPtrs) : Assn :=
  Assn.list pt.pDesc (pt.desc hs) *
  Assn.list pt.pHEnc hs.H.encode

/-- Word-size fit condition for every output pointer of Stage (e). -/
def LhRunHostPtrs.Fits (pt : LhRunHostPtrs) (hs : LetterHandleHostDet) (w : ℕ) : Prop :=
  pt.pDesc + 3 < 2 ^ w ∧ pt.pHEnc + hs.H.encode.length < 2 ^ w

end

end MinorDecomp
