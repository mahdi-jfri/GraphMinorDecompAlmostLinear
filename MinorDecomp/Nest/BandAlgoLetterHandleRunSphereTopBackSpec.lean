/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereTopViews
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d): The Spec of `lhRunSphereBack` and of Its Calls

`lhRunSphereBack` is the second half of stage (d) (`BandAlgoLetterHandleRunSphereTopSpec.lean`).
It calls the cell collector, the packing of the input of the level loop, the level loop, and the
writer of the descriptor. This file gives its spec and the specs of its four calls in the terms
that its proof uses.

All of them name the same value, `LhRunSphBackIn`: the ghost values of the stage, the pointers of
stages (a) to (c), the pointer record `po` of the chords, the start `hp` of the free words of
the stage, the start `hp2` of the words of the skeleton, the start `hp3` of the tables of the
unpacked sphere map, and the free words `rem` after the stage. Its facts are in
`LhRunSphBackOk`.

The spec of each call (Section 5) keeps the tables of stages (a) to (c) folded. The proofs that
the calls meet them (`BandAlgoLetterHandleRunSphereTopWrap*.lean`) split and fold the tables
around the published specs, by Lemma `lhRunSphTop_meets_wrap`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-! ## 1. The named value and its facts -/

/-- The value named by the spec of `lhRunSphereBack` and of its calls. -/
structure LhRunSphBackIn where
  idx : Lemma107Idx
  st : LetterHandleStripOut
  pIn : LhRunInputPtrs
  pCr : LhRunCropPtrs
  pRc0 : LhRunRectPtrs
  pRc1 : LhRunRectPtrs
  pRf : LhRunRefinePtrs
  po : LhRunChordBuildPtrs
  pSphEnc : ℕ
  hp : ℕ
  hp2 : ℕ
  hp3 : ℕ
  rem : ℕ
  hfo : (lhSpD idx st).fOpen < (lhSpD idx st).A_sph.F

/-- The facts that `lhRunSphereBack` gets from the entry. -/
structure LhRunSphBackOk (w : ℕ) (y : LhRunSphBackIn) : Prop where
  hℓ : y.idx.ℓ = .handle
  hpre : Lemma107Pre wallBandStepD y.idx
  hst : lhRunStripPost y.idx y.st
  hIn : y.pIn.Fits y.idx w
  hCr : y.pCr.Fits y.idx w
  hRc0 : y.pRc0.Fits y.idx.S.graph (lhRcD y.idx y.st 0) w
  hRc1 : y.pRc1.Fits y.idx.S.graph (lhRcD y.idx y.st 1) w
  hRf : y.pRf.Fits y.idx (letterHandleCropDet y.idx) (lhRcD y.idx y.st) w
  needs : LhRunSphereNeeds w y.idx y.st y.pIn y.pCr y.pRc0 y.pRc1 y.pRf
  hpo : y.po.Fits (lhRcD y.idx y.st) (lhSpD y.idx y.st) w
  hLift : y.hp2 + 1 +
    lhRunSphSkelASpace (lhRunSphSkelEdges (lhRcD y.idx y.st) (lhSpD y.idx y.st)).flatten.length +
    16 < 2 ^ w
  hLifted : ∀ j < 8, (lhRunSphMain_liftedPtrs y.idx y.st y.hp2).getD j 0 +
    ((lhRunSphPasteSlots (lhSpD y.idx y.st)).getD j []).length < 2 ^ w
  hEnc : y.pSphEnc + (lhSpD y.idx y.st).A_sph.encode.length < 2 ^ w
  hhp : y.hp + 199 < 2 ^ w
  hfit : y.hp3 + lhRunSphUnpackSpace (lhSpD y.idx y.st).A_sph.F y.idx.S.graph.n +
    lhRunSphTopCellsSpace y.idx y.st + lhRunSphTopLvlSpace y.idx y.st + y.rem < 2 ^ w
  hw : 128 < 2 ^ w

/-! ## 2. The spec of `lhRunSphereBack` -/

/-- The input of the level loop. -/
noncomputable def lhRunSphTopLvlIn (y : LhRunSphBackIn) : LhRunSphLevelsInput :=
  lhRunSphMain_levelsIn y.idx y.st ⟨_, y.hfo⟩ y.pIn y.pCr y.pRc0 y.pRc1 y.hp3
    (y.hp3 + lhRunSphUnpackSpace (lhSpD y.idx y.st).A_sph.F y.idx.S.graph.n) y.rem

/-- The input of the cell collector. -/
noncomputable def lhRunSphTopCellsIn (y : LhRunSphBackIn) : LhRunSphCellsInput :=
  lhRunSphMain_cellsIn y.idx y.st y.pCr y.pRc0 y.pRc1 y.pRf y.po y.hp2
    (lhRunSphTopLvlSpace y.idx y.st + y.rem)

/-- The pointer to the pointers of the lifted flag tables. -/
noncomputable def lhRunSphTopPLift (idx : Lemma107Idx) (st : LetterHandleStripOut) (hp2 : ℕ) :
    ℕ :=
  hp2 + 1 + lhRunSphSkelASpace (lhRunSphSkelEdges (lhRcD idx st) (lhSpD idx st)).flatten.length + 8

/-- The output pointers of stage (d). -/
noncomputable def lhRunSphTopPtSp (y : LhRunSphBackIn) : LhRunSpherePtrs :=
  let hp5 := y.hp3 + lhRunSphUnpackSpace (lhSpD y.idx y.st).A_sph.F y.idx.S.graph.n +
    lhRunSphTopCellsSpace y.idx y.st
  (lhRunSphMain_writeDescIn y.idx y.st y.po y.pSphEnc 
      (lhRunSphTopPLift y.idx y.st y.hp2) y.hp3
      (y.hp3 + lhRunSphUnpackSpace (lhSpD y.idx y.st).A_sph.F y.idx.S.graph.n) y.hp
      (lhRunSphLevelsOutWords (lhRunSphTopLvlIn y) hp5)).toSpherePtrs
    (lhRunSphLevelsOutPtrs (lhRunSphTopLvlIn y) hp5)

/-- The steps of `lhRunSphereBack`: its four calls and at most 1000 steps of its own. -/
noncomputable def lhRunSphBackCost (y : LhRunSphBackIn) : ℕ :=
  lhRunSphCellsCost (lhRunSphTopCellsIn y) + lhRunSphPackLvlInCost +
    lhRunSphLevelsCost (lhRunSphTopLvlIn y) + lhRunSphWriteDescCost + 1000

/-- The spec of `lhRunSphereBack`. Its arguments are `n`, the pointers to the cylinder and to
the descriptors of the restricted graph and the rectangles, `hp`, and the end of the unpacked sphere
map. Its pre holds the tables of stages (a) to (c), the chords, the side tables of the pieces, the
summary of the chords (at `hp + 66`), the output of the skeleton (at `hp + 98`) and the pasted
sphere, the lifted flag tables, the unpacked sphere map and its pointers (at `hp + 102`), the source
cell descriptors and the capacities (at `hp + 108`), the free buffers, and the free words from the
end of the unpacked map on. It returns the end of the words of the stage, and leaves the tables of
stage (d) at the pointers `lhRunSphTopPtSp y`. -/
noncomputable def lhRunSphereBackSpec (w : ℕ) : Spec LhRunSphBackIn where
  pre := fun y args =>
    let idx := y.idx
    let st := y.st
    let cr := letterHandleCropDet idx
    let rc := lhRcD idx st
    let sp := lhSpD idx st
    let G := idx.S.graph
    let F := sp.A_sph.F
    let hp := y.hp
    let hp3 := y.hp3
    let pLift := lhRunSphTopPLift idx st y.hp2
    let pieces := letterHandlePieceList sp.W1 sp.W2 sp.W3 sp.W4 sp.S1 sp.S2
    ⌜args = [y.idx.n, y.pIn.cylPtr, y.pCr.pDesc, y.pRc0.pDesc, y.pRc1.pDesc, y.hp,
        y.hp3 + lhRunSphUnpackSpace (lhSpD y.idx y.st).A_sph.F y.idx.S.graph.n] ∧
      LhRunSphBackOk w y⌝ *
    lhRunInputTabs idx y.pIn * lhRunCropTabs idx y.pCr *
    lhRunRectTabs G (rc 0) y.pRc0 * lhRunRectTabs G (rc 1) y.pRc1 *
    lhRunRefineTabs idx cr rc y.pRf *
    lhRunChordKeepTabs sp y.po *
    Assn.list y.po.pSides y.po.sidePtrs *
    lhRunListArrAssn y.po.sidePtrs (pieces.map fun pc => pc.side) *
    Assn.list (hp + 66) (y.po.metaWords rc sp) *
    Assn.list (hp + 98) [y.pSphEnc, sp.fOpen, sp.fOut, pLift] *
    Assn.list y.pSphEnc sp.A_sph.encode *
    Assn.list pLift (lhRunSphMain_liftedPtrs idx st y.hp2) *
    lhRunListArrAssn (lhRunSphMain_liftedPtrs idx st y.hp2) (lhRunSphMain_liftedMps idx st) *
    Assn.list hp3 (mapT0Table sp.A_sph.toMap) *
    Assn.list (hp3 + F) (mapT1Table sp.A_sph.toMap) *
    Assn.list (hp3 + 2 * F) (mapT2Table sp.A_sph.toMap) *
    Assn.list (hp3 + 3 * F) (nodeMapLabEnc sp.A_sph) *
    Assn.list (hp3 + 4 * F) (nodeMapLabTable sp.A_sph) *
    Assn.list (hp3 + 5 * F) (lcNodeMaskDet sp.A_sph G.n) *
    Assn.list (hp + 102) [hp3, hp3 + F, hp3 + 2 * F, hp3 + 3 * F, hp3 + 4 * F, hp3 + 5 * F] *
    Assn.list (hp + 108) ((lhRunSphSrcPtrsA y.pCr y.pRf.ann).words cr.ring.outerCells.length) *
    Assn.list (hp + 108 + 11)
      ((lhRunSphSrcPtrsR y.pRc0 y.pRf.recA).words (rc 0).rectCells.length) *
    Assn.list (hp + 108 + 22)
      ((lhRunSphSrcPtrsR y.pRc1 y.pRf.recB).words (rc 1).rectCells.length) *
    Assn.list (hp + 108 + 33) [lhRunSphMain_capN idx st, lhRunSphMain_capP idx st,
      lhRunSphMain_capV idx st, lhRunSphMain_capE idx st] *
    Assn.free hp 66 * Assn.free (hp + 145) 4 * Assn.free (hp + 149) 33 *
    Assn.free (hp + 182) 17 *
    Assn.free (hp3 + lhRunSphUnpackSpace F G.n)
      (lhRunSphTopCellsSpace idx st + lhRunSphTopLvlSpace idx st + y.rem)
  post := fun y args ret =>
    let idx := y.idx
    let cr := letterHandleCropDet idx
    let rc := lhRcD idx y.st
    let rfA := letterRefineDet cr.ring.M_out cr.ring.outerCells
    let rfR (φ : Fin 2) := letterRefineDet (rc φ).M_rect (rc φ).rectCells
    let ret' := y.hp3 + lhRunSphUnpackSpace (lhSpD idx y.st).A_sph.F idx.S.graph.n +
      lhRunSphTopCellsSpace idx y.st + lhRunSphTopLvlSpace idx y.st
    ⌜args = [y.idx.n, y.pIn.cylPtr, y.pCr.pDesc, y.pRc0.pDesc, y.pRc1.pDesc, y.hp,
        y.hp3 + lhRunSphUnpackSpace (lhSpD y.idx y.st).A_sph.F y.idx.S.graph.n] ∧
      ret = ret' ∧ (lhRunSphTopPtSp y).pDesc = y.hp ∧
      (lhRunSphTopPtSp y).Fits idx cr rc rfA rfR w⌝ *
    lhRunInputTabs idx y.pIn * lhRunCropTabs idx y.pCr *
    lhRunRectTabs idx.S.graph (rc 0) y.pRc0 * lhRunRectTabs idx.S.graph (rc 1) y.pRc1 *
    lhRunRefineTabs idx cr rc y.pRf *
    lhRunSphereTabs idx cr rc rfA rfR (lhRunSphTopPtSp y) *
    Assn.free ret' y.rem * Assn.gc

/-! ## 3. The specs of the calls -/

/-- `lhRunSphereCells` in stage (d): it reads the three source records at `hp + 108`, the cell
tables of stages (a) to (c), the side tables and the lifted flag tables, and writes the cell
tables of the sphere after the unpacked map, and the four counts at `hp + 145`. -/
noncomputable def lhRunSphTopCellsSpec (w : ℕ) : Spec LhRunSphBackIn where
  pre := fun y args =>
    let idx := y.idx
    let st := y.st
    let cr := letterHandleCropDet idx
    let rc := lhRcD idx st
    let sp := lhSpD idx st
    let G := idx.S.graph
    let hp := y.hp
    let pieces := letterHandlePieceList sp.W1 sp.W2 sp.W3 sp.W4 sp.S1 sp.S2
    let hp4 := y.hp3 + lhRunSphUnpackSpace sp.A_sph.F G.n
    ⌜args = [hp + 108, hp + 108 + 11, hp + 108 + 22, y.po.pSides, lhRunSphTopPLift idx st y.hp2,
        lhRunSphMain_capN idx st, lhRunSphMain_capP idx st, lhRunSphMain_capV idx st,
        lhRunSphMain_capE idx st, G.m, hp4, hp + 145] ∧ LhRunSphBackOk w y⌝ *
    (Assn.list (hp + 108) ((lhRunSphSrcPtrsA y.pCr y.pRf.ann).words cr.ring.outerCells.length) *
      Assn.list (hp + 108 + 11)
        ((lhRunSphSrcPtrsR y.pRc0 y.pRf.recA).words (rc 0).rectCells.length) *
      Assn.list (hp + 108 + 22)
        ((lhRunSphSrcPtrsR y.pRc1 y.pRf.recB).words (rc 1).rectCells.length) *
      (lhRunSphTopCropTail idx y.pCr *
        lhRunRectTabs G (rc 0) y.pRc0 * lhRunRectTabs G (rc 1) y.pRc1 *
        lhRunRefineTabs idx cr rc y.pRf) *
      Assn.list y.po.pSides y.po.sidePtrs *
      lhRunListArrAssn y.po.sidePtrs (pieces.map fun pc => pc.side) *
      Assn.list (lhRunSphTopPLift idx st y.hp2) (lhRunSphMain_liftedPtrs idx st y.hp2) *
      lhRunListArrAssn (lhRunSphMain_liftedPtrs idx st y.hp2) (lhRunSphMain_liftedMps idx st) *
      Assn.free hp4 (lhRunSphTopCellsSpace idx st + lhRunSphTopLvlSpace idx st + y.rem) *
      Assn.free (hp + 145) 4)
  post := fun y args ret =>
    let idx := y.idx
    let st := y.st
    let cr := letterHandleCropDet idx
    let rc := lhRcD idx st
    let sp := lhSpD idx st
    let G := idx.S.graph
    let hp := y.hp
    let pieces := letterHandlePieceList sp.W1 sp.W2 sp.W3 sp.W4 sp.S1 sp.S2
    let hp4 := y.hp3 + lhRunSphUnpackSpace sp.A_sph.F G.n
    ⌜args = [hp + 108, hp + 108 + 11, hp + 108 + 22, y.po.pSides, lhRunSphTopPLift idx st y.hp2,
        lhRunSphMain_capN idx st, lhRunSphMain_capP idx st, lhRunSphMain_capV idx st,
        lhRunSphMain_capE idx st, G.m, hp4, hp + 145] ∧
      ret = hp4 + lhRunSphTopCellsSpace idx st⌝ *
    Assn.list (hp + 108) ((lhRunSphSrcPtrsA y.pCr y.pRf.ann).words cr.ring.outerCells.length) *
    Assn.list (hp + 108 + 11)
      ((lhRunSphSrcPtrsR y.pRc0 y.pRf.recA).words (rc 0).rectCells.length) *
    Assn.list (hp + 108 + 22)
      ((lhRunSphSrcPtrsR y.pRc1 y.pRf.recB).words (rc 1).rectCells.length) *
    (lhRunSphTopCropTail idx y.pCr *
      lhRunRectTabs G (rc 0) y.pRc0 * lhRunRectTabs G (rc 1) y.pRc1 *
      lhRunRefineTabs idx cr rc y.pRf) *
    Assn.list y.po.pSides y.po.sidePtrs *
    lhRunListArrAssn y.po.sidePtrs (pieces.map fun pc => pc.side) *
    Assn.list (lhRunSphTopPLift idx st y.hp2) (lhRunSphMain_liftedPtrs idx st y.hp2) *
    lhRunListArrAssn (lhRunSphMain_liftedPtrs idx st y.hp2) (lhRunSphMain_liftedMps idx st) *
    lhRunSphCellsKeepAssn (lhRunSphCellsRecs (lhRunSphTopCellsIn y)) G.m hp4
      (lhRunSphMain_capN idx st) (lhRunSphMain_capP idx st) (lhRunSphMain_capV idx st)
      (lhRunSphMain_capE idx st) *
    Assn.free (hp4 + lhRunSphTopCellsSpace idx st) (lhRunSphTopLvlSpace idx st + y.rem) *
    Assn.list (hp + 145) [sp.sphCells.length, (sp.sphCells.map Cell.ports).flatten.length,
      (sp.sphCells.map Cell.verts).flatten.length, (sp.sphCells.map Cell.edges).flatten.length]

/-- `lhRunSphPackLvlIn` in stage (d): it writes the input of the level loop at `hp + 149`. -/
noncomputable def lhRunSphTopPackSpec (w : ℕ) : Spec LhRunSphBackIn where
  pre := fun y args =>
    let idx := y.idx
    let st := y.st
    let rc := lhRcD idx st
    let sp := lhSpD idx st
    let G := idx.S.graph
    let F := sp.A_sph.F
    let hp := y.hp
    let hp3 := y.hp3
    ⌜args = [idx.n, y.pIn.cylPtr, y.pCr.pDesc, y.pRc0.pDesc, y.pRc1.pDesc, hp + 98, hp + 102,
        hp + 145, hp + 108, hp3 + lhRunSphUnpackSpace F G.n, hp + 149] ∧ LhRunSphBackOk w y⌝ *
    (lhRunInputTabs idx y.pIn *
      Assn.list y.pCr.pDesc (y.pCr.desc idx) * lhRunSphTopCropTail idx y.pCr *
      lhRunRectTabs G (rc 0) y.pRc0 * lhRunRectTabs G (rc 1) y.pRc1 *
      Assn.list y.pSphEnc sp.A_sph.encode *
      Assn.list (hp + 98) [y.pSphEnc, sp.fOpen, sp.fOut, lhRunSphTopPLift idx st y.hp2] *
      Assn.list (hp + 102) [hp3, hp3 + F, hp3 + 2 * F, hp3 + 3 * F, hp3 + 4 * F, hp3 + 5 * F] *
      Assn.list (hp + 145) [sp.sphCells.length, (sp.sphCells.map Cell.ports).flatten.length,
        (sp.sphCells.map Cell.verts).flatten.length, (sp.sphCells.map Cell.edges).flatten.length] *
      Assn.list (hp + 108 + 33) [lhRunSphMain_capN idx st, lhRunSphMain_capP idx st,
        lhRunSphMain_capV idx st, lhRunSphMain_capE idx st] *
      Assn.free (hp + 149) 33)
  post := fun y args ret =>
    let idx := y.idx
    let st := y.st
    let rc := lhRcD idx st
    let sp := lhSpD idx st
    let G := idx.S.graph
    let F := sp.A_sph.F
    let hp := y.hp
    let hp3 := y.hp3
    ⌜args = [idx.n, y.pIn.cylPtr, y.pCr.pDesc, y.pRc0.pDesc, y.pRc1.pDesc, hp + 98, hp + 102,
        hp + 145, hp + 108, hp3 + lhRunSphUnpackSpace F G.n, hp + 149] ∧ ret = 0⌝ *
    lhRunInputTabs idx y.pIn *
    Assn.list y.pCr.pDesc (y.pCr.desc idx) * lhRunSphTopCropTail idx y.pCr *
    lhRunRectTabs G (rc 0) y.pRc0 * lhRunRectTabs G (rc 1) y.pRc1 *
    Assn.list y.pSphEnc sp.A_sph.encode *
    Assn.list (hp + 98) [y.pSphEnc, sp.fOpen, sp.fOut, lhRunSphTopPLift idx st y.hp2] *
    Assn.list (hp + 102) [hp3, hp3 + F, hp3 + 2 * F, hp3 + 3 * F, hp3 + 4 * F, hp3 + 5 * F] *
    Assn.list (hp + 145) [sp.sphCells.length, (sp.sphCells.map Cell.ports).flatten.length,
      (sp.sphCells.map Cell.verts).flatten.length, (sp.sphCells.map Cell.edges).flatten.length] *
    Assn.list (hp + 108 + 33) [lhRunSphMain_capN idx st, lhRunSphMain_capP idx st,
      lhRunSphMain_capV idx st, lhRunSphMain_capE idx st] *
    Assn.list (hp + 149) (lhRunSphTopLvlIn y).words

/-- `lhRunSphereLevels` in stage (d): it reads the input at `hp + 149` and the tables it names,
writes the tables of the level cycles after the cell tables of the sphere, and the summary at
`hp + 182`. -/
noncomputable def lhRunSphTopLevelsSpec (w : ℕ) : Spec LhRunSphBackIn where
  pre := fun y args =>
    let idx := y.idx
    let st := y.st
    let rc := lhRcD idx st
    let sp := lhSpD idx st
    let G := idx.S.graph
    let F := sp.A_sph.F
    let hp := y.hp
    let hp3 := y.hp3
    let hp5 := hp3 + lhRunSphUnpackSpace F G.n + lhRunSphTopCellsSpace idx st
    ⌜args = [hp + 149, hp5, hp + 182] ∧ LhRunSphBackOk w y⌝ *
    (Assn.list (hp + 149) (lhRunSphTopLvlIn y).words *
      (lhRunInputTabs idx y.pIn * lhRunSphTopCropTail idx y.pCr *
        lhRunRectTabs G (rc 0) y.pRc0 * lhRunRectTabs G (rc 1) y.pRc1 *
        Assn.list hp3 (mapT0Table sp.A_sph.toMap) *
        Assn.list (hp3 + F) (mapT1Table sp.A_sph.toMap) *
        Assn.list (hp3 + 2 * F) (mapT2Table sp.A_sph.toMap) *
        Assn.list (hp3 + 3 * F) (nodeMapLabEnc sp.A_sph) *
        Assn.list (hp3 + 5 * F) (lcNodeMaskDet sp.A_sph G.n) *
        lhRunSphCellsKeepAssn (lhRunSphCellsRecs (lhRunSphTopCellsIn y)) G.m
          (hp3 + lhRunSphUnpackSpace F G.n)
          (lhRunSphMain_capN idx st) (lhRunSphMain_capP idx st) (lhRunSphMain_capV idx st)
          (lhRunSphMain_capE idx st)) *
      Assn.free hp5 (lhRunSphTopLvlSpace idx st + y.rem) *
      Assn.free (hp + 182) 17)
  post := fun y args ret =>
    let idx := y.idx
    let st := y.st
    let rc := lhRcD idx st
    let sp := lhSpD idx st
    let G := idx.S.graph
    let F := sp.A_sph.F
    let hp := y.hp
    let hp3 := y.hp3
    let hp5 := hp3 + lhRunSphUnpackSpace F G.n + lhRunSphTopCellsSpace idx st
    ⌜args = [hp + 149, hp5, hp + 182] ∧
      ret = hp5 + lhRunSphTopLvlSpace idx st⌝ *
    Assn.list (hp + 149) (lhRunSphTopLvlIn y).words *
    (lhRunInputTabs idx y.pIn * lhRunSphTopCropTail idx y.pCr *
      lhRunRectTabs G (rc 0) y.pRc0 * lhRunRectTabs G (rc 1) y.pRc1 *
      Assn.list hp3 (mapT0Table sp.A_sph.toMap) *
      Assn.list (hp3 + F) (mapT1Table sp.A_sph.toMap) *
      Assn.list (hp3 + 2 * F) (mapT2Table sp.A_sph.toMap) *
      Assn.list (hp3 + 3 * F) (nodeMapLabEnc sp.A_sph) *
      Assn.list (hp3 + 5 * F) (lcNodeMaskDet sp.A_sph G.n) *
      lhRunSphCellsKeepAssn (lhRunSphCellsRecs (lhRunSphTopCellsIn y)) G.m
        (hp3 + lhRunSphUnpackSpace F G.n)
        (lhRunSphMain_capN idx st) (lhRunSphMain_capP idx st) (lhRunSphMain_capV idx st)
        (lhRunSphMain_capE idx st)) *
    lhRunSphLevelsKeepAssn (lhRunSphTopLvlIn y) hp5 *
    Assn.free (hp5 + lhRunSphTopLvlSpace idx st) y.rem *
    Assn.list (hp + 182) (lhRunSphLevelsOutWords (lhRunSphTopLvlIn y) hp5)

/-- `lhRunSphereWriteDesc` in stage (d): it writes the 66-word descriptor at `hp`. With the
tables of the chords, of the unpacked map, of the cells and of the level cycles, the result is
the tables of stage (d), `lhRunSphereTabs`, at the pointers `lhRunSphTopPtSp y`. -/
noncomputable def lhRunSphTopDescSpec (w : ℕ) : Spec LhRunSphBackIn where
  pre := fun y args =>
    let idx := y.idx
    let st := y.st
    let rc := lhRcD idx st
    let sp := lhSpD idx st
    let G := idx.S.graph
    let F := sp.A_sph.F
    let hp := y.hp
    let hp3 := y.hp3
    let hp5 := hp3 + lhRunSphUnpackSpace F G.n + lhRunSphTopCellsSpace idx st
    ⌜args = [hp + 66, hp + 98, hp + 102, hp + 145, hp + 108,
        hp3 + lhRunSphUnpackSpace F G.n, hp + 182, hp] ∧ LhRunSphBackOk w y⌝ *
    (Assn.list (hp + 66) (y.po.metaWords rc sp) *
      Assn.list y.pSphEnc sp.A_sph.encode *
      Assn.list (hp + 98) [y.pSphEnc, sp.fOpen, sp.fOut, lhRunSphTopPLift idx st y.hp2] *
      Assn.list (hp + 102) [hp3, hp3 + F, hp3 + 2 * F, hp3 + 3 * F, hp3 + 4 * F, hp3 + 5 * F] *
      Assn.list (hp + 145) [sp.sphCells.length, (sp.sphCells.map Cell.ports).flatten.length,
        (sp.sphCells.map Cell.verts).flatten.length, (sp.sphCells.map Cell.edges).flatten.length] *
      Assn.list (hp + 108 + 33) [lhRunSphMain_capN idx st, lhRunSphMain_capP idx st,
        lhRunSphMain_capV idx st, lhRunSphMain_capE idx st] *
      Assn.list (hp + 182) (lhRunSphLevelsOutWords (lhRunSphTopLvlIn y) hp5) *
      Assn.free hp 66 *
      lhRunChordKeepTabs sp y.po *
      Assn.list hp3 (mapT0Table sp.A_sph.toMap) *
      Assn.list (hp3 + F) (mapT1Table sp.A_sph.toMap) *
      Assn.list (hp3 + 2 * F) (mapT2Table sp.A_sph.toMap) *
      Assn.list (hp3 + 3 * F) (nodeMapLabEnc sp.A_sph) *
      Assn.list (hp3 + 4 * F) (nodeMapLabTable sp.A_sph) *
      Assn.list (hp3 + 5 * F) (lcNodeMaskDet sp.A_sph G.n) *
      lhRunSphCellsKeepAssn (lhRunSphCellsRecs (lhRunSphTopCellsIn y)) G.m
        (hp3 + lhRunSphUnpackSpace F G.n)
        (lhRunSphMain_capN idx st) (lhRunSphMain_capP idx st) (lhRunSphMain_capV idx st)
        (lhRunSphMain_capE idx st) *
      lhRunSphLevelsKeepAssn (lhRunSphTopLvlIn y) hp5)
  post := fun y args ret =>
    let idx := y.idx
    let cr := letterHandleCropDet idx
    let rc := lhRcD idx y.st
    let sp := lhSpD idx y.st
    let G := idx.S.graph
    let rfA := letterRefineDet cr.ring.M_out cr.ring.outerCells
    let rfR (φ : Fin 2) := letterRefineDet (rc φ).M_rect (rc φ).rectCells
    ⌜args = [y.hp + 66, y.hp + 98, y.hp + 102, y.hp + 145, y.hp + 108,
        y.hp3 + lhRunSphUnpackSpace sp.A_sph.F G.n, y.hp + 182, y.hp] ∧ ret = 0⌝ *
    lhRunSphereTabs idx cr rc rfA rfR (lhRunSphTopPtSp y)

end

end MinorDecomp
