/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereChordPiecesNeeds
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d), Item 1: Views of the Tables for the Calls of `lhRunBuildChordPieces`

The program `lhRunBuildChordPieces` (`Nest/BandAlgoLetterHandleRunSphereChordPiecesTop.lean`)
makes five calls. Each call reads a few lists of the tables of stages (a) to (c) and of the
outputs of the earlier calls. This file gives the inputs of the calls in the run, and one
equation per call that writes the tables as the lists the call reads and a rest that it does not
touch. The proof of the program applies each equation before its call and its reverse after.

The last sections split the free words of the run into the parts that the calls use, and join
the summary words at `pMeta` into `LhRunChordBuildPtrs.metaWords`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

attribute [local irreducible] letterHandleCropDet letterHandleRectDet letterRefineDet
  letterHandleSphereDet

@[expose] public section

/-! ## 1. The inputs of the calls -/

/-- The input of `lhRunSphChordBanks` in the run. -/
noncomputable abbrev lhRunChordTopBanksIn (x : LhRunBuildChordPiecesInput)
    (hlt : (letterHandleCropDet x.idx).ring.hole_out < (lhRfA x.idx).M.F) :
    LhRunSphChordBanksInput :=
  ⟨lhRcD x.idx x.st 0, lhRcD x.idx x.st 1, (letterHandleCropDet x.idx).ring.Ω_g,
    (lhRfA x.idx).M, ⟨(letterHandleCropDet x.idx).ring.hole_out, hlt⟩,
    x.pCr.desc x.idx, x.pRc0.desc (lhRcD x.idx x.st 0), x.pRc1.desc (lhRcD x.idx x.st 1),
    x.pRf.ann.desc (letterHandleCropDet x.idx).ring.M_out
      (letterHandleCropDet x.idx).ring.outerCells,
    x.pCr.pOmG, x.pRf.ann.pT0, x.pRf.ann.pT1,
    x.pRc0.pInX, x.pRc0.pInR, x.pRc0.pInY, x.pRc0.pInL,
    x.pRc1.pInX, x.pRc1.pInR, x.pRc1.pInY, x.pRc1.pInL⟩

/-- The input of `lhRunSphChordPathsW` in the run. -/
abbrev lhRunChordTopPathsIn (x : LhRunBuildChordPiecesInput) : LhRunSphChordPathsWInput :=
  ⟨x.idx, x.st, x.pIn, x.pCr, x.pRc0, x.pRc1⟩

/-- The pointers of the vertex and edge lists of the four paths that `lhRunSphChordCopyRails`
copies to `pBuf`. -/
def lhRunChordTopQS (r : LhRunSphChordCopyRailsInput) (pBuf : ℕ) : List ℕ :=
  let (r0, r1, r2, r3) := lhRunSphChordRails4 r
  let p1 := pBuf + (r0.verts.length + r0.edges.length)
  let p2 := p1 + (r1.verts.length + r1.edges.length)
  let p3 := p2 + (r2.verts.length + r2.edges.length)
  [pBuf, pBuf + r0.verts.length, p1, p1 + r1.verts.length,
   p2, p2 + r2.verts.length, p3, p3 + r3.verts.length]

/-- The input of `lhRunSphChordCopyRails` in the run: the paths `3 n + 4` and `5 n - 5` of the
two rectangles, with room for exactly their words (as `lhRunChordRailsD`). -/
noncomputable abbrev lhRunChordTopRailsIn (x : LhRunBuildChordPiecesInput) :
    LhRunSphChordCopyRailsInput :=
  ⟨(lhRcD x.idx x.st 0).rails_S, (lhRcD x.idx x.st 1).rails_S, 3 * x.idx.n + 4, 5 * x.idx.n - 5,
    lhRunSphChordRailsUsed (lhRunChordRails0 x.idx x.st)⟩

/-- The input of `lhRunChordEight` in the run: the paths `W` at `q`, the paths copied to `h2`. -/
noncomputable abbrev lhRunChordTopEightIn (x : LhRunBuildChordPiecesInput) (q : List ℕ) (h2 : ℕ) :
    LhRunChordEightIn :=
  ⟨lhRunChordEightD x.idx x.st, x.pRc0, x.pRc1, x.pRf, q,
    lhRunChordTopQS (lhRunChordTopRailsIn x) h2⟩

/-- The pointers of the chord tables of the run: the descriptors and the glue flags, pieces,
sides and `otn` tables from `hp`, the boundaries and gaps at `m`, the chords from `h3`, and the flat
list of the skeleton at `h4`. -/
abbrev lhRunChordTopPo (d : LhRunChordEightData) (m : List ℕ) (hp h3 h4 : ℕ) :
    LhRunChordBuildPtrs :=
  ⟨hp, m.getD 0 0, m.getD 1 0, m.getD 2 0, m.getD 3 0, m.getD 4 0, m.getD 5 0, m.getD 6 0,
    m.getD 7 0, m.getD 8 0, m.getD 9 0, m.getD 10 0,
    d.ptr h3 0, d.ptr h3 1, d.ptr h3 2, d.ptr h3 3, d.ptr h3 4, d.ptr h3 5, d.ptr h3 6,
    d.ptr h3 7, hp + 48, hp + 80, hp + 96, h4, hp + 56, d.pieces h3, hp + 64, d.sides h3,
    hp + 72, d.otns h3⟩

/-- The input of `lhRunSphChordSkel` in the run. -/
abbrev lhRunChordTopSkelIn (x : LhRunBuildChordPiecesInput) (po : LhRunChordBuildPtrs) :
    LhRunSphChordSkelInput :=
  ⟨x.idx, x.st, x.pRc0, x.pRc1, po⟩

/-! ## 2. The rests -/

/-- The restriction tables without the descriptor and the hole `Ω_g`. -/
noncomputable def lhRunChordTopCropRest (idx : Lemma107Idx) (pt : LhRunCropPtrs) : Assn :=
  let cr := letterHandleCropDet idx
  let rc := cr.ring
  let r0Verts := (lhRing idx (idx.c + 1)).verts.map fun v => rc.vInv.getD v 0
  let ops := rc.outerCells.map Cell.ports
  let ovs := rc.outerCells.map Cell.verts
  let oes := rc.outerCells.map Cell.edges
  Assn.list pt.pOutT0 (mapT0Table rc.M_out.toMap) *
  Assn.list pt.pOutT1 (mapT1Table rc.M_out.toMap) *
  Assn.list pt.pOutT2 (mapT2Table rc.M_out.toMap) *
  Assn.list pt.pOutLb (nodeMapLabEnc rc.M_out) *
  Assn.list pt.pOCFace (rc.outerCells.map Cell.face) *
  Assn.list pt.pOCNp (rc.outerCells.map fun c => c.ports.length) *
  Assn.list pt.pOCPF ops.flatten * Assn.list pt.pOCPO (csrListOffs ops) *
  Assn.list pt.pOCVF ovs.flatten * Assn.list pt.pOCVO (csrListOffs ovs) *
  Assn.list pt.pOCEF oes.flatten * Assn.list pt.pOCEO (csrListOffs oes) *
  Assn.list pt.pSgG rc.S_g.graph.encode * Assn.list pt.pSgSites rc.S_g.sites *
  Assn.list pt.pXSubA (cr.X_sub 0) * Assn.list pt.pYSubA (cr.Y_sub 0) *
  Assn.list pt.pXSubB (cr.X_sub 1) * Assn.list pt.pYSubB (cr.Y_sub 1) *
  Assn.list pt.pPcropA (cr.P_crop 0).encode * Assn.list pt.pPcropB (cr.P_crop 1).encode *
  Assn.list pt.pR0Verts r0Verts * Assn.list pt.pMCI0 rc.mCI0 *
  Assn.list pt.pKeptV rc.keptV * Assn.list pt.pKeptE rc.keptE *
  Assn.list pt.pOmMask rc.omMask * Assn.list pt.pB0 rc.b0 *
  Assn.list pt.pVMask rc.vMask_g * Assn.list pt.pEMask rc.eMask_g

/-- The tables of a rectangle without the descriptor, the paths and the four inner lists. -/
noncomputable def lhRunChordTopRectRest (G : Graph) (rc : LetterCrossRectDet)
    (pt : LhRunRectPtrs) : Assn :=
  let ops := rc.rectCells.map Cell.ports
  let ovs := rc.rectCells.map Cell.verts
  let oes := rc.rectCells.map Cell.edges
  Assn.list pt.pZl rc.Zl * Assn.list pt.pZMask (markListMask G.n rc.Zl) *
  Assn.list pt.pSelAll rc.selAll *
  Assn.list pt.pRectT0 (mapT0Table rc.M_rect.toMap) *
  Assn.list pt.pRectT1 (mapT1Table rc.M_rect.toMap) *
  Assn.list pt.pRectT2 (mapT2Table rc.M_rect.toMap) *
  Assn.list pt.pRectLb (nodeMapLabEnc rc.M_rect) *
  Assn.list pt.pRCFace (rc.rectCells.map Cell.face) *
  Assn.list pt.pRCNp (rc.rectCells.map fun c => c.ports.length) *
  Assn.list pt.pRCPF ops.flatten * Assn.list pt.pRCPO (csrListOffs ops) *
  Assn.list pt.pRCVF ovs.flatten * Assn.list pt.pRCVO (csrListOffs ovs) *
  Assn.list pt.pRCEF oes.flatten * Assn.list pt.pRCEO (csrListOffs oes) *
  Assn.list pt.pRVMask rc.rectVMask * Assn.list pt.pREMask rc.rectEMask

/-- The four inner lists of a rectangle and the rest of its tables. -/
noncomputable def lhRunChordTopRectIn (G : Graph) (rc : LetterCrossRectDet)
    (pt : LhRunRectPtrs) : Assn :=
  Assn.list pt.pInX rc.inX * Assn.list pt.pInR rc.inR * Assn.list pt.pInY rc.inY *
  Assn.list pt.pInL rc.inL * lhRunChordTopRectRest G rc pt

/-- The tables of a refined map without its descriptor and its tables `T0`, `T1`. -/
noncomputable def lhRunChordTopRefRest (G : Graph) (M0 : NodeMap) (cells : List Cell)
    (pt : LhRunRefOnePtrs) : Assn :=
  let rf := letterRefineDet M0 cells
  Assn.list pt.pT2 (mapT2Table rf.M.toMap) *
  Assn.list pt.pLb (nodeMapLabEnc rf.M) *
  Assn.list pt.pFA rf.faceAs *
  Assn.list pt.pFB rf.faceBs *
  Assn.list pt.pCh (lcRefineChordTabDet M0.F rf.M cells cells.length) *
  Assn.list pt.pIsNode (lcNodeMaskDet rf.M G.n) *
  Assn.list pt.pEdgeCell (lcEdgeCellTabDet cells G.m)

/-- The tables of the run that `lhRunSphChordBanks` does not read. -/
noncomputable def lhRunChordTopBanksRest (x : LhRunBuildChordPiecesInput) : Assn :=
  let cr := letterHandleCropDet x.idx
  let rc := lhRcD x.idx x.st
  let G := x.idx.S.graph
  lhRunChordTopCropRest x.idx x.pCr *
  (Assn.list x.pRc0.pRailsS (Transaction.mk (rc 0).rails_S).encode *
    lhRunChordTopRectRest G (rc 0) x.pRc0) *
  (Assn.list x.pRc1.pRailsS (Transaction.mk (rc 1).rails_S).encode *
    lhRunChordTopRectRest G (rc 1) x.pRc1) *
  lhRunChordTopRefRest G cr.ring.M_out cr.ring.outerCells x.pRf.ann *
  lhRunRefOneTabs G (rc 0).M_rect (rc 0).rectCells x.pRf.recA *
  lhRunRefOneTabs G (rc 1).M_rect (rc 1).rectCells x.pRf.recB

/-- The boundaries and gaps of `sp` at `m` without the rotated hole and the two gaps `Λ`. -/
def lhRunChordBanksKeepRest (sp : LetterHandleSphereDet) (m : List ℕ) : Assn :=
  Assn.list (m.getD 0 0) (sp.Xb 0) * Assn.list (m.getD 1 0) (sp.Yb 0) *
  Assn.list (m.getD 3 0) (sp.Xb 1) * Assn.list (m.getD 4 0) (sp.Yb 1) *
  Assn.list (m.getD 7 0) sp.inG1 * Assn.list (m.getD 8 0) sp.inG2 *
  Assn.list (m.getD 9 0) sp.inG3 * Assn.list (m.getD 10 0) sp.inG4

/-- The nine summary words at `p` that the program writes last. -/
def lhRunChordTopMetaEnd (p : ℕ) : Assn :=
  (p + 12 ↦ 0) * (p + 13 ↦ 0) * (p + 25 ↦ 0) * (p + 26 ↦ 0) * (p + 27 ↦ 0) * (p + 28 ↦ 0) *
  (p + 29 ↦ 0) * (p + 30 ↦ 0) * (p + 31 ↦ 0)

/-- The piece maps, sides and `otn` tables of the eight chords built from `h3`. -/
noncomputable def lhRunChordTopPieceTabs (d : LhRunChordEightData) (h3 : ℕ) : Assn :=
  lhRunPieceMapsAssn (d.pieces h3) d.pastes *
  lhRunListArrAssn (d.sides h3) (d.ring.map fun pc => pc.side) *
  lhRunListArrAssn (d.otns h3) (d.ring.map fun pc => pc.otn)

end

/-! ## 3. The views -/

/-- The restriction tables are the descriptor, the hole `Ω_g` and the rest. -/
public theorem lhRunChordTop_crop_view (idx : Lemma107Idx) (pt : LhRunCropPtrs) :
    lhRunCropTabs idx pt =
      Assn.list pt.pDesc (pt.desc idx) * Assn.list pt.pOmG (letterHandleCropDet idx).ring.Ω_g *
      lhRunChordTopCropRest idx pt := by
  unfold lhRunCropTabs lhRunChordTopCropRest
  dsimp only
  ac_rfl

/-- The tables of a rectangle are the descriptor, the paths, the four inner lists and the
rest. -/
public theorem lhRunChordTop_rect_view (G : Graph) (rc : LetterCrossRectDet) (pt : LhRunRectPtrs) :
    lhRunRectTabs G rc pt =
      Assn.list pt.pDesc (pt.desc rc) * Assn.list pt.pRailsS (Transaction.mk rc.rails_S).encode *
      Assn.list pt.pInX rc.inX * Assn.list pt.pInR rc.inR * Assn.list pt.pInY rc.inY *
      Assn.list pt.pInL rc.inL * lhRunChordTopRectRest G rc pt := by
  unfold lhRunRectTabs lhRunChordTopRectRest
  dsimp only
  ac_rfl

/-- The tables of a refined map are the descriptor, the tables `T0`, `T1` and the rest. -/
public theorem lhRunChordTop_ref_view (G : Graph) (M0 : NodeMap) (cells : List Cell)
    (pt : LhRunRefOnePtrs) :
    lhRunRefOneTabs G M0 cells pt =
      Assn.list pt.pDesc (pt.desc M0 cells) *
      Assn.list pt.pT0 (mapT0Table (letterRefineDet M0 cells).M.toMap) *
      Assn.list pt.pT1 (mapT1Table (letterRefineDet M0 cells).M.toMap) *
      lhRunChordTopRefRest G M0 cells pt := by
  unfold lhRunRefOneTabs lhRunChordTopRefRest
  dsimp only
  ac_rfl

/-- The tables of the run are the input of `lhRunSphChordBanks` and the rest. -/
public theorem lhRunChordTop_banks_in (x : LhRunBuildChordPiecesInput)
    (hlt : (letterHandleCropDet x.idx).ring.hole_out < (lhRfA x.idx).M.F) :
    lhRunCropTabs x.idx x.pCr * lhRunRectTabs x.idx.S.graph (lhRcD x.idx x.st 0) x.pRc0 *
      lhRunRectTabs x.idx.S.graph (lhRcD x.idx x.st 1) x.pRc1 *
      lhRunRefineTabs x.idx (letterHandleCropDet x.idx) (lhRcD x.idx x.st) x.pRf =
    lhRunSphChordBanksInAssn (lhRunChordTopBanksIn x hlt) x.pCr.pDesc x.pRc0.pDesc
      x.pRc1.pDesc x.pRf.ann.pDesc * lhRunChordTopBanksRest x := by
  unfold lhRunRefineTabs
  rw [lhRunChordTop_crop_view, lhRunChordTop_rect_view, lhRunChordTop_rect_view,
    lhRunChordTop_ref_view _ (letterHandleCropDet x.idx).ring.M_out]
  unfold lhRunSphChordBanksInAssn lhRunChordTopBanksIn lhRunChordTopBanksRest
  dsimp only
  ac_rfl

/-- The tables of the two rectangles are their descriptors, their paths and the rest. -/
public theorem lhRunChordTop_rails_in (G : Graph) (rc0 rc1 : LetterCrossRectDet)
    (pt0 pt1 : LhRunRectPtrs) :
    lhRunRectTabs G rc0 pt0 * lhRunRectTabs G rc1 pt1 =
      Assn.list pt0.pDesc (pt0.desc rc0) * Assn.list pt1.pDesc (pt1.desc rc1) *
      Assn.list pt0.pRailsS (Transaction.mk rc0.rails_S).encode *
      Assn.list pt1.pRailsS (Transaction.mk rc1.rails_S).encode *
      (lhRunChordTopRectIn G rc0 pt0 * lhRunChordTopRectIn G rc1 pt1) := by
  unfold lhRunRectTabs lhRunChordTopRectIn lhRunChordTopRectRest
  dsimp only
  ac_rfl

/-- The paths copied by `lhRunSphChordCopyRails` are four paths at `lhRunChordTopQS`. -/
public theorem lhRunChordTop_railsAssn (r : LhRunSphChordCopyRailsInput) (pBuf : ℕ) :
    lhRunSphChordRailsAssn r pBuf =
      lhRunPaths4Assn (lhRunSphChordRails4 r).1 (lhRunSphChordRails4 r).2.1
        (lhRunSphChordRails4 r).2.2.1 (lhRunSphChordRails4 r).2.2.2 (lhRunChordTopQS r pBuf) :=
  rfl

/-- The summary words of the copied paths are those of the four paths. -/
public theorem lhRunChordTop_railsMeta (r : LhRunSphChordCopyRailsInput) (pBuf : ℕ) :
    lhRunSphChordRailsMeta12 r pBuf =
      lhRunPaths4Meta (lhRunSphChordRails4 r).1 (lhRunSphChordRails4 r).2.1
        (lhRunSphChordRails4 r).2.2.1 (lhRunSphChordRails4 r).2.2.2 (lhRunChordTopQS r pBuf) :=
  rfl

/-- The boundaries and gaps are the rotated hole, the two gaps `Λ` and the rest. -/
public theorem lhRunChordTop_keep_split (sp : LetterHandleSphereDet) (m : List ℕ) :
    lhRunChordBanksKeep sp m =
      Assn.list (m.getD 6 0) sp.Ωc * Assn.list (m.getD 2 0) (sp.Λ 0) *
      Assn.list (m.getD 5 0) (sp.Λ 1) * lhRunChordBanksKeepRest sp m := by
  unfold lhRunChordBanksKeep lhRunChordBanksKeepRest
  ac_rfl

/-- The tables that `lhRunChordEight` reads, in the form of `lhRunChordEightRO`. -/
public theorem lhRunChordTop_eight_in (x : LhRunBuildChordPiecesInput) (q : List ℕ)
    (h2 pMeta hp pOmC pLam0 pLam1 : ℕ) :
    lhRunRefineTabs x.idx (letterHandleCropDet x.idx) (lhRcD x.idx x.st) x.pRf *
      Assn.list x.pRc0.pDesc (x.pRc0.desc (lhRcD x.idx x.st 0)) *
      Assn.list x.pRc1.pDesc (x.pRc1.desc (lhRcD x.idx x.st 1)) *
      Assn.list pMeta (lhRunChordMeta0 (lhSpD x.idx x.st)) *
      Assn.list pOmC (lhSpD x.idx x.st).Ωc * Assn.list pLam0 ((lhSpD x.idx x.st).Λ 0) *
      Assn.list pLam1 ((lhSpD x.idx x.st).Λ 1) *
      lhRunPaths4Assn (lhRunChordPathWDet x.idx x.st 0) (lhRunChordPathWDet x.idx x.st 1)
        (lhRunChordPathWDet x.idx x.st 2) (lhRunChordPathWDet x.idx x.st 3) q *
      Assn.list (hp + 121) (lhRunPaths4Meta (lhRunChordPathWDet x.idx x.st 0)
        (lhRunChordPathWDet x.idx x.st 1) (lhRunChordPathWDet x.idx x.st 2)
        (lhRunChordPathWDet x.idx x.st 3) q) *
      lhRunSphChordRailsAssn (lhRunChordTopRailsIn x) h2 *
      Assn.list (hp + 133) (lhRunSphChordRailsMeta12 (lhRunChordTopRailsIn x) h2) =
    lhRunChordEightRO (lhRunChordTopEightIn x q h2) pMeta pOmC pLam0 pLam1 (hp + 121)
      (hp + 133) := by
  rw [lhRunChordTop_railsAssn, lhRunChordTop_railsMeta]
  unfold lhRunChordEightRO lhRunRefineTabs
  rfl

/-- The descriptors, the boundaries and the chords are the kept tables of `lhRunChordTopPo` and the
piece tables. -/
public theorem lhRunChordTop_skel_in (d : LhRunChordEightData) (m : List ℕ) (hp h3 h4 : ℕ) :
    Assn.list hp (d.desc h3) * lhRunChordBanksKeep d.sp m * d.out h3 =
      lhRunChordKeepTabs d.sp (lhRunChordTopPo d m hp h3 h4) *
      lhRunChordTopPieceTabs d h3 := by
  unfold lhRunChordBanksKeep LhRunChordEightData.out lhRunChordKeepTabs lhRunChordTopPieceTabs
  dsimp only [lhRunChordTopPo, LhRunChordBuildPtrs.chDesc, LhRunChordEightData.desc]
  ac_rfl

/-- The summary words of the boundaries at `m` are the boundary words of `lhRunChordTopPo`. -/
public theorem lhRunChordTop_meta14 (d : LhRunChordEightData) (rc0 rc1 : LetterCrossRectDet)
    (nOm hpB hp h3 h4 : ℕ) :
    lhRunChordMeta14 (lhRunChordTopPo d (lhRunSphChordBanksMeta14 hpB rc0 rc1 nOm) hp h3 h4) =
      lhRunSphChordBanksMeta14 hpB rc0 rc1 nOm := rfl

/-! ## 4. The free words -/

/-- Two free blocks that meet are one free block. -/
public theorem lhRunChordTop_free_merge (a n b k : ℕ) (hb : b = a + n) :
    Assn.free a n * Assn.free b k = Assn.free a (n + k) := by
  subst hb; exact (Assn.free_add' a n k).symm

/-- A free block is a free block of `n` words and the rest, when `n` is at most its length. -/
public theorem lhRunChordTop_free_take (a n k : ℕ) (hn : n ≤ k) :
    Assn.free a k = Assn.free a n * Assn.free (a + n) (k - n) := by
  rw [← Assn.free_add' a n (k - n), Nat.add_sub_cancel' hn]

/-- A free block of `n` words is a free block of `k` words when `n = k`. -/
public theorem lhRunChordTop_free_eq (a n k : ℕ) (h : n = k) : Assn.free a n = Assn.free a k := by
  rw [h]

/-- The 32 summary words at `pMeta`: the words of the boundaries and the nine words of the end. -/
public theorem lhRunChordTop_meta_split (p : ℕ) :
    Assn.free p 32 =
      Assn.free p 12 * Assn.free (p + 14) 11 * lhRunChordTopMetaEnd p := by
  unfold lhRunChordTopMetaEnd
  rw [show (32 : ℕ) = 12 + 2 + 11 + 7 from rfl, Assn.free_add', Assn.free_add',
    Assn.free_add']
  simp only [Assn.free, List.replicate_succ, List.replicate_zero, Assn.list, mul_one,
    Nat.add_assoc, Nat.reduceAdd]
  ac_rfl

/-- The first 145 words from `hp`: the outputs that stay, and the two summaries of the paths. -/
public theorem lhRunChordTop_out_split (hp k : ℕ) :
    Assn.free hp (145 + k) =
      Assn.free hp 80 * Assn.free (hp + 80) 16 * Assn.free (hp + 96) 25 *
      Assn.free (hp + 121) 12 * Assn.free (hp + 133) 12 * Assn.free (hp + 145) k := by
  rw [show 145 + k = 80 + 16 + 25 + 12 + 12 + k by wr_omega, Assn.free_add', Assn.free_add',
    Assn.free_add', Assn.free_add', Assn.free_add']

/-- The words from `hp` of the run: the first 145 words, the boundaries, and the rest. -/
public theorem lhRunChordTop_heap_split (hp S R B : ℕ) (h : 145 + B ≤ S) :
    Assn.free hp (S + R) =
      Assn.free hp 80 * Assn.free (hp + 80) 16 * Assn.free (hp + 96) 25 *
      Assn.free (hp + 121) 12 * Assn.free (hp + 133) 12 * Assn.free (hp + 145) B *
      Assn.free (hp + 145 + B) (S + R - 145 - B) := by
  obtain ⟨k, hk⟩ : ∃ k, S + R = 145 + (B + k) := ⟨S + R - 145 - B, by wr_omega⟩
  rw [hk, show 145 + (B + k) - 145 - B = k by wr_omega, lhRunChordTop_out_split, Assn.free_add']
  ac_rfl

/-- The nine last summary words, one by one. -/
public theorem lhRunChordTop_metaEnd_open (p : ℕ) :
    lhRunChordTopMetaEnd p =
      (p + 12 ↦ 0) * (p + 13 ↦ 0) * (p + 25 ↦ 0) * (p + 26 ↦ 0) * (p + 27 ↦ 0) * (p + 28 ↦ 0) *
      (p + 29 ↦ 0) * (p + 30 ↦ 0) * (p + 31 ↦ 0) := rfl

/-! ## 5. The summary words -/

/-- The summary words at `pMeta` after the stores are `LhRunChordBuildPtrs.metaWords`. -/
public theorem lhRunChordTop_meta_join (rc : Fin 2 → LetterCrossRectDet)
    (d : LhRunChordEightData) (m : List ℕ) (p hp h3 h4 flat : ℕ)
    (hflat : flat = (lhRunSphSkelEdges rc d.sp).flatten.length)
    (hm : lhRunChordMeta14 (lhRunChordTopPo d m hp h3 h4) = m) (hlen : m.length = 11) :
    Assn.list p (lhRunChordMeta0 d.sp) * (p + 12 ↦ flat) * (p + 13 ↦ hp) *
      Assn.list (p + 14) m * (p + 25 ↦ hp + 48) * (p + 26 ↦ hp + 80) * (p + 27 ↦ hp + 96) *
      (p + 28 ↦ h4) * (p + 29 ↦ hp + 56) * (p + 30 ↦ hp + 64) * (p + 31 ↦ hp + 72) =
    Assn.list p ((lhRunChordTopPo d m hp h3 h4).metaWords rc d.sp) := by
  subst hflat
  have h0 : (lhRunChordMeta0 d.sp).length = 12 := rfl
  rw [show (lhRunChordTopPo d m hp h3 h4).metaWords rc d.sp =
      lhRunChordMeta0 d.sp ++ [(lhRunSphSkelEdges rc d.sp).flatten.length, hp] ++
        lhRunChordMeta14 (lhRunChordTopPo d m hp h3 h4) ++
        [hp + 48, hp + 80, hp + 96, h4, hp + 56, hp + 64, hp + 72] from rfl,
    Assn.list_append, Assn.list_append, Assn.list_append, hm]
  simp only [List.length_append, h0, hlen, List.length_cons, List.length_nil, Assn.list,
    mul_one, Nat.add_assoc, Nat.reduceAdd]
  ac_rfl

end MinorDecomp
