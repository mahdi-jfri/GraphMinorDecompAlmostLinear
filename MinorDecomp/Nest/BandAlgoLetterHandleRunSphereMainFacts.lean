/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereSpecs
public import MinorDecomp.Nest.BandAlgoLetterHandleRunMainAux
import all MinorDecomp.Nest.BandAlgoLetterHandleCertFront
import all MinorDecomp.Nest.BandAlgoLetterHandleCertLevels
import all MinorDecomp.Nest.BandAlgoLetterHandleCertSphere
import all MinorDecomp.Nest.BandAlgoLetterHandleCertCells
import all MinorDecomp.Nest.BandAlgoLetterHandleRunSphereBase1
import all MinorDecomp.Nest.BandAlgoLetterHandleRunSphereFacts
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d) (`lhRunSphere`): Pure Main Facts, Input Builders, and Budget Bounds

Pure mathematical lemmas (with plain hypotheses) bridging `lhRunMainSphereSpec w`
(`Nest/BandAlgoLetterHandleRunMainAux.lean`) and the eight sub-procedures of Stage (d)
(`Nest/BandAlgoLetterHandleRunSphereSpecs.lean`, `…LevelSpecs.lean`):

1. **Canonical sub-procedure inputs** (`lhRunSphMain_skelIn`, `lhRunSphMain_cellsIn`,
   `lhRunSphMain_packLvlIn`, `lhRunSphMain_levelsIn`, `lhRunSphMain_writeDescIn`).
2. **Exact mathematical agreement** between the sub-procedure outputs and `letterHandleSphereDet`
   (`lhRunSphMain_skelMap_eq`, `lhRunSphMain_pasteRing_eq`, `lhRunSphMain_cellsRecs_eq`,
   `lhRunSphMain_packLvlWords_eq`, `lhRunSphMain_levels_eq`, `lhRunSphMain_tabs_eq`).
3. **Exact linear size, space, and cost bounds** (`lhRunSphMain_edges_len_le`,
   `lhRunSphMain_pasteTotF_le`, `lhRunSphMain_Asph_F_le`, `lhRunSphMain_space_le`,
   `lhRunSphMain_cost_le`) proving total bump space `≤ lhRunSphereSpace idx st` and total
   runtime `≤ lhRunSphereCost idx st`.
4. **Precondition validity & output fit builders** (`lhRunSphMain_skelValid_of`,
   `lhRunSphMain_unpackValid_of`, `lhRunSphMain_cellsValid_of`, `lhRunSphMain_levelsValid_of`,
   `lhRunSphMain_ptSp_fits_of`, `lhRunSphMain_chordOk_of`) and `NoDebt` junk-dropping lemmas.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

attribute [local irreducible] letterHandleCropDet letterHandleRectDet letterRefineDet
  letterHandleSphereDet letterPasteRingDet letterRing8SkelDet
  lhRunSphPieceRecs lhRunSphChordTab

/-! ## 1. Canonical Sub-Procedure Input Builders -/

@[expose] public section

/-- Cylinder part list of `idx` (`encParts (lhRunSphMain_cylPs idx) = idx.cylEnc`). -/
noncomputable abbrev lhRunSphMain_cylPs (idx : Lemma107Idx) : List (List ℕ) :=
  cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P

/-- Canonical `LhRunSphSkelInput` for Step 2 (`lhRunSphereSkelPaste`). -/
noncomputable def lhRunSphMain_skelIn (idx : Lemma107Idx) (st : LetterHandleStripOut)
    (po : LhRunChordBuildPtrs) (rem : ℕ) : LhRunSphSkelInput :=
  let rc := lhRcD idx st
  let rfA := lhRfA idx
  let rfR := lhRfR idx st
  let sp := lhSpD idx st
  { corners := lhRunSphSkelCorners rc sp
    edges := lhRunSphSkelEdges rc sp
    pcs := letterHandlePastesDet rc sp.W1 sp.W2 sp.W3 sp.W4 sp.S1 sp.S2
    slots := lhRunSphPasteSlots sp
    srcFA := rfA.M.F
    srcFR0 := (rfR 0).M.F
    srcFR1 := (rfR 1).M.F
    piecePtrs := po.piecePtrs
    otnPtrs := po.otnPtrs
    rem := rem }

/-- Source cell table for the outer annulus `A`. -/
noncomputable def lhRunSphMain_srcCellsA (idx : Lemma107Idx) : LhRunSphSrcCells :=
  let cr := letterHandleCropDet idx
  let rfA := lhRfA idx
  { cells := cr.ring.outerCells
    fAs := rfA.faceAs
    fBs := rfA.faceBs
    srcCh := lcRefineChordTabDet cr.ring.M_out.F rfA.M cr.ring.outerCells
      cr.ring.outerCells.length }

/-- Source cell table for rectangle `φ ∈ Fin 2`. -/
noncomputable def lhRunSphMain_srcCellsR (idx : Lemma107Idx) (st : LetterHandleStripOut)
    (φ : Fin 2) : LhRunSphSrcCells :=
  let rc := lhRcD idx st
  let rfR := lhRfR idx st
  { cells := (rc φ).rectCells
    fAs := (rfR φ).faceAs
    fBs := (rfR φ).faceBs
    srcCh := lcRefineChordTabDet (rc φ).M_rect.F (rfR φ).M (rc φ).rectCells
      (rc φ).rectCells.length }

/-- Deterministic lifted-flag pointer list produced by Step 2 (`lhRunSphereSkelPaste`) from `hp2`. -/
noncomputable def lhRunSphMain_liftedPtrs (idx : Lemma107Idx) (st : LetterHandleStripOut)
    (hp2 : ℕ) : List ℕ :=
  let rc := lhRcD idx st
  let sp := lhSpD idx st
  let hp2' := hp2 + 1 + lhRunSphSkelASpace (lhRunSphSkelEdges rc sp).flatten.length
  let slots := lhRunSphPasteSlots sp
  (List.range 8).map fun j => hp2' + 26 + (slots.take j).flatten.length

/-- Deterministic lifted-flag tables produced by Step 2 (`lhRunSphereSkelPaste`). -/
noncomputable def lhRunSphMain_liftedMps (idx : Lemma107Idx) (st : LetterHandleStripOut) :
    List (List ℕ) :=
  let rc := lhRcD idx st
  let sp := lhSpD idx st
  let res := letterPasteRingDet (lhSkelD idx st)
    (letterHandlePastesDet rc sp.W1 sp.W2 sp.W3 sp.W4 sp.S1 sp.S2)
  let slots := lhRunSphPasteSlots sp
  (List.range 8).map fun j => (slots.getD j []).map (res.2.2.getD j id)

/-- Canonical `LhRunSphCellsInput` for Step 5 (`lhRunSphereCells`). -/
noncomputable def lhRunSphMain_cellsIn (idx : Lemma107Idx) (st : LetterHandleStripOut)
    (pCr : LhRunCropPtrs) (pRc0 pRc1 : LhRunRectPtrs) (pRf : LhRunRefinePtrs)
    (po : LhRunChordBuildPtrs) (hp2 rem : ℕ) : LhRunSphCellsInput :=
  let sp := lhSpD idx st
  let pieces := letterHandlePieceList sp.W1 sp.W2 sp.W3 sp.W4 sp.S1 sp.S2
  { srcA := lhRunSphMain_srcCellsA idx
    srcR0 := lhRunSphMain_srcCellsR idx st 0
    srcR1 := lhRunSphMain_srcCellsR idx st 1
    ptA := lhRunSphSrcPtrsA pCr pRf.ann
    ptR0 := lhRunSphSrcPtrsR pRc0 pRf.recA
    ptR1 := lhRunSphSrcPtrsR pRc1 pRf.recB
    sidePtrs := po.sidePtrs
    mpPtrs := lhRunSphMain_liftedPtrs idx st hp2
    sides := pieces.map fun pc => pc.side
    mps := lhRunSphMain_liftedMps idx st
    mG := idx.S.graph.m
    rem := rem }

/-- Canonical capacities `(capN, capP, capV, capE)` for Step 5 (`lhRunSphereCells`). -/
noncomputable def lhRunSphMain_capN (idx : Lemma107Idx) (st : LetterHandleStripOut) : ℕ :=
  let cr := letterHandleCropDet idx; let rc := lhRcD idx st
  4 * cr.ring.outerCells.length + 2 * (rc 0).rectCells.length + 2 * (rc 1).rectCells.length

noncomputable def lhRunSphMain_capP (idx : Lemma107Idx) (st : LetterHandleStripOut) : ℕ :=
  let cr := letterHandleCropDet idx; let rc := lhRcD idx st
  4 * (cr.ring.outerCells.map Cell.ports).flatten.length +
  2 * ((rc 0).rectCells.map Cell.ports).flatten.length +
  2 * ((rc 1).rectCells.map Cell.ports).flatten.length

noncomputable def lhRunSphMain_capV (idx : Lemma107Idx) (st : LetterHandleStripOut) : ℕ :=
  let cr := letterHandleCropDet idx; let rc := lhRcD idx st
  4 * (cr.ring.outerCells.map Cell.verts).flatten.length +
  2 * ((rc 0).rectCells.map Cell.verts).flatten.length +
  2 * ((rc 1).rectCells.map Cell.verts).flatten.length

noncomputable def lhRunSphMain_capE (idx : Lemma107Idx) (st : LetterHandleStripOut) : ℕ :=
  let cr := letterHandleCropDet idx; let rc := lhRcD idx st
  4 * (cr.ring.outerCells.map Cell.edges).flatten.length +
  2 * ((rc 0).rectCells.map Cell.edges).flatten.length +
  2 * ((rc 1).rectCells.map Cell.edges).flatten.length

/-- Canonical `LhRunSphPackLvlInInput` for Step 6 (`lhRunSphPackLvlIn`). -/
noncomputable def lhRunSphMain_packLvlIn (idx : Lemma107Idx) (st : LetterHandleStripOut)
    (pIn : LhRunInputPtrs) (pCr : LhRunCropPtrs) (pRc0 pRc1 : LhRunRectPtrs)
    (pSphEnc pLifted pUnpackOut hp3 hp4 : ℕ) : LhRunSphPackLvlInInput :=
  let F := (lhSpD idx st).A_sph.F
  { idx := idx, st := st, pIn := pIn, pCr := pCr, pRc0 := pRc0, pRc1 := pRc1
    pSphEnc := pSphEnc, pLifted := pLifted, pUnpackOut := pUnpackOut
    pSphT0 := hp3, pSphT1 := hp3 + F, pSphT2 := hp3 + 2 * F
    pSphLb := hp3 + 3 * F, pSphLabTab := hp3 + 4 * F, pSphIsNode := hp3 + 5 * F
    hpCells := hp4
    capN := lhRunSphMain_capN idx st
    capP := lhRunSphMain_capP idx st
    capV := lhRunSphMain_capV idx st
    capE := lhRunSphMain_capE idx st }

/-- Canonical `LhRunSphLevelsInput` for Step 7 (`lhRunSphereLevels`). -/
noncomputable def lhRunSphMain_levelsIn (idx : Lemma107Idx) (st : LetterHandleStripOut)
    (fOpen : Fin (lhSpD idx st).A_sph.F)
    (pIn : LhRunInputPtrs) (pCr : LhRunCropPtrs) (pRc0 pRc1 : LhRunRectPtrs)
    (hp3 hp4 rem : ℕ) : LhRunSphLevelsInput :=
  let cr := letterHandleCropDet idx
  let rc := lhRcD idx st
  let rfA := lhRfA idx
  let rfR := lhRfR idx st
  let F := (lhSpD idx st).A_sph.F
  let cylLen := idx.cylEnc.length
  let rTot := (Transaction.mk (rc 0).rails_S).encode.length +
    (Transaction.mk (rc 1).rails_S).encode.length
  let q := lhRunSphCellsQPtrs hp4 (lhRunSphMain_capN idx st) (lhRunSphMain_capP idx st)
    (lhRunSphMain_capV idx st) (lhRunSphMain_capE idx st)
  { n := idx.n, g := cr.ring.g, s := idx.s, K := idx.K, r := idx.r
    N := idx.S.graph.n, M := idx.S.graph.m
    cylPs := lhRunSphMain_cylPs idx
    sel0 := (rc 0).selAll, sel1 := (rc 1).selAll, b0 := cr.ring.b0
    rails0 := (rc 0).rails_S, rails1 := (rc 1).rails_S
    A_sph := (lhSpD idx st).A_sph, fOpen := fOpen
    cells := (lhSpD idx st).sphCells, faceAs := (lhSpD idx st).sphFaceAs
    chordTab := lhRunSphChordTab cr rc rfA rfR (lhSpD idx st)
    capRayBuf := 18 * cylLen, capRailBuf := 4 * rTot
    capMid := 8 * (2 * cylLen + rTot + 1), capD := 12 * cylLen + 4 * rTot + 4
    capCi := cylLen
    pt := { pCyl := pIn.cylPtr, pSel0 := pRc0.pSelAll, pSel1 := pRc1.pSelAll
            pB0 := pCr.pB0, pRails0 := pRc0.pRailsS, pRails1 := pRc1.pRailsS
            pSphT0 := hp3, pSphT1 := hp3 + F, pSphT2 := hp3 + 2 * F
            pSphLb := hp3 + 3 * F, pSphIsNode := hp3 + 5 * F
            pSphEdgeCell := q.qEO + lhRunSphMain_capN idx st + 1
            pSCVF := q.qVF, pSCVO := q.qVO, pSCEF := q.qEF, pSCEO := q.qEO
            pSCFA := q.qFA, pSCCh := q.qCh }
    rem := rem }

/-- Canonical `LhRunSphWriteDescInput` for Step 8 (`lhRunSphereWriteDesc`). -/
noncomputable def lhRunSphMain_writeDescIn (idx : Lemma107Idx) (st : LetterHandleStripOut)
    (po : LhRunChordBuildPtrs) (pSphEnc pLifted hp3 hp4 hp : ℕ)
    (lvlOut : List ℕ) : LhRunSphWriteDescInput :=
  let F := (lhSpD idx st).A_sph.F
  { idx := idx, st := st, po := po, pSphEnc := pSphEnc, pLifted := pLifted
    pSphT0 := hp3, pSphT1 := hp3 + F, pSphT2 := hp3 + 2 * F
    pSphLb := hp3 + 3 * F, pSphLabTab := hp3 + 4 * F, pSphIsNode := hp3 + 5 * F
    hpCells := hp4
    capN := lhRunSphMain_capN idx st
    capP := lhRunSphMain_capP idx st
    capV := lhRunSphMain_capV idx st
    capE := lhRunSphMain_capE idx st
    lvlOut := lvlOut, pDesc := hp }

end

/-! ## 2. Exact Mathematical Agreement Lemmas -/

public section

theorem lhRunSphMain_skelMap_eq (idx : Lemma107Idx) (st : LetterHandleStripOut) :
    lhRunSphSkelMap (lhRunSphSkelCorners (lhRcD idx st) (lhSpD idx st))
      (lhRunSphSkelEdges (lhRcD idx st) (lhSpD idx st)) = lhSkelD idx st :=
  (lhRunSphSkel_eq_mkBandSkel (lhRcD idx st) (lhSpD idx st)).symm

theorem lhRunSphMain_pasteRing_eq (idx : Lemma107Idx) (st : LetterHandleStripOut) :
    let rc := lhRcD idx st
    let sp := lhSpD idx st
    let res := letterPasteRingDet (lhSkelD idx st)
      (letterHandlePastesDet rc sp.W1 sp.W2 sp.W3 sp.W4 sp.S1 sp.S2)
    res.1 = sp.A_sph ∧ res.2.1 0 = sp.fOpen ∧ res.2.1 32 = sp.fOut := by
  dsimp only [lhSpD, lhSkelD]
  unfold letterHandleSphereDet
  exact ⟨rfl, rfl, rfl⟩

private lemma lcPieceRecPref_eq_append (acc : List (Cell × ℕ × ℕ × List ℕ))
    (cells : List Cell) (fAs fBs side mp srcCh : List ℕ) (k : ℕ) :
    lcPieceRecPref acc cells fAs fBs side mp srcCh k =
      acc ++ (List.range k).filterMap (lcPieceCellRec cells fAs fBs side mp srcCh) := rfl

theorem lhRunSphMain_cellsRecs_eq (idx : Lemma107Idx) (st : LetterHandleStripOut)
    (pCr : LhRunCropPtrs) (pRc0 pRc1 : LhRunRectPtrs) (pRf : LhRunRefinePtrs)
    (po : LhRunChordBuildPtrs) (hp2 rem : ℕ)
    (pf : LhRunSphPasteFacts idx st) :
    lhRunSphCellsRecs (lhRunSphMain_cellsIn idx st pCr pRc0 pRc1 pRf po hp2 rem) =
      lhRunSphPieceRecs (letterHandleCropDet idx) (lhRcD idx st) (lhRfA idx) (lhRfR idx st)
        (lhSpD idx st) := by
  wr_set cr := letterHandleCropDet idx
  wr_set rc := lhRcD idx st
  wr_set rfA := lhRfA idx
  wr_set rfR := lhRfR idx st
  wr_set sp := lhSpD idx st
  wr_set x := lhRunSphMain_cellsIn idx st pCr pRc0 pRc1 pRf po hp2 rem
  wr_set pieces := letterHandlePieceList sp.W1 sp.W2 sp.W3 sp.W4 sp.S1 sp.S2
  wr_set pst := letterPasteRingDet (lhSkelD idx st)
    (letterHandlePastesDet rc sp.W1 sp.W2 sp.W3 sp.W4 sp.S1 sp.S2)
  have hp8 : pieces.length = 8 := rfl
  have hmp : ∀ i < 8,
      let srcF := [rfA.M.F, (rfR 1).M.F, rfA.M.F, (rfR 0).M.F,
        rfA.M.F, (rfR 1).M.F, rfA.M.F, (rfR 0).M.F]
      x.mps.getD i [] =
        tab (srcF.getD i 0) fun z => (pst.2.2.getD i id) ((pieces.getD i sp.W1).otn.getD z 0) := by
    intro i hi
    have hlen : (pieces.getD i sp.W1).otn.length =
        [rfA.M.F, (rfR 1).M.F, rfA.M.F, (rfR 0).M.F,
         rfA.M.F, (rfR 1).M.F, rfA.M.F, (rfR 0).M.F].getD i 0 :=
      (pf.hPieces_otn_len i hi).1
    dsimp only [x, lhRunSphMain_cellsIn, lhRunSphMain_liftedMps, lhRunSphPasteSlots]
    rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_map, List.getElem_range]
    have hslot : (pieces.map fun pc => pc.otn).getD i [] = (pieces.getD i sp.W1).otn := by
      rw [List.getD_eq_getElem _ _ (by simp [hp8]; wr_omega), List.getElem_map,
        List.getD_eq_getElem _ _ (by wr_omega)]
    change ((pieces.map fun pc => pc.otn).getD i []).map (pst.2.2.getD i id) = _
    rw [hslot]
    unfold tab
    apply List.ext_getElem
    · simp only [List.length_map, List.length_range]; exact hlen
    · intro z hz1 hz2
      simp only [List.getElem_map, List.getElem_range]
      exact congrArg (pst.2.2.getD i id)
        (List.getD_eq_getElem (pieces.getD i sp.W1).otn 0
          (by simpa only [List.length_map] using hz1)).symm
  have hside : ∀ i < 8, x.sides.getD i [] = (pieces.getD i sp.W1).side := by
    intro i hi
    dsimp only [x, lhRunSphMain_cellsIn]
    change (pieces.map fun pc => pc.side).getD i [] = _
    rw [List.getD_eq_getElem _ _ (by simp [hp8]; wr_omega), List.getElem_map,
      List.getD_eq_getElem _ _ (by wr_omega)]
  unfold lhRunSphCellsRecs lhRunSphPieceRecs
  dsimp only [lhRunSphCellsRecsPref]
  simp only [lcPieceRecPref_eq_append, List.nil_append, List.append_assoc]
  have h0 := hmp 0 (by wr_omega); have h1 := hmp 1 (by wr_omega)
  have h2 := hmp 2 (by wr_omega); have h3 := hmp 3 (by wr_omega)
  have h4 := hmp 4 (by wr_omega); have h5 := hmp 5 (by wr_omega)
  have h6 := hmp 6 (by wr_omega); have h7 := hmp 7 (by wr_omega)
  have hs0 := hside 0 (by wr_omega); have hs1 := hside 1 (by wr_omega)
  have hs2 := hside 2 (by wr_omega); have hs3 := hside 3 (by wr_omega)
  have hs4 := hside 4 (by wr_omega); have hs5 := hside 5 (by wr_omega)
  have hs6 := hside 6 (by wr_omega); have hs7 := hside 7 (by wr_omega)
  simp only [lhRunSphSrcAt, h0, h1, h2, h3, h4, h5, h6, h7, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7]
  change _ = ((List.range 8).flatMap _)
  simp only [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] by decide,
    List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rfl

theorem lhRunSphMain_packLvlWords_eq (idx : Lemma107Idx) (st : LetterHandleStripOut)
    (hfOpen : (lhSpD idx st).fOpen < (lhSpD idx st).A_sph.F)
    (pIn : LhRunInputPtrs) (pCr : LhRunCropPtrs) (pRc0 pRc1 : LhRunRectPtrs)
    (pSphEnc pLifted pUnpackOut hp3 hp4 rem : ℕ) :
    lhRunSphPackLvlInWords
      (lhRunSphMain_packLvlIn idx st pIn pCr pRc0 pRc1 pSphEnc pLifted pUnpackOut hp3 hp4) =
      (lhRunSphMain_levelsIn idx st ⟨(lhSpD idx st).fOpen, hfOpen⟩ pIn pCr pRc0 pRc1 hp3 hp4 rem).words :=
  rfl

private lemma lhRunSphMain_prepRing_eq (idx : Lemma107Idx) (st : LetterHandleStripOut)
    (f : LhRunSphereFacts idx st) (hfOpen : (lhSpD idx st).fOpen < (lhSpD idx st).A_sph.F)
    (pIn : LhRunInputPtrs) (pCr : LhRunCropPtrs) (pRc0 pRc1 : LhRunRectPtrs)
    (hp3 hp4 rem i : ℕ) (hi : i < 3 * idx.n + 2) :
    let x := lhRunSphMain_levelsIn idx st ⟨(lhSpD idx st).fOpen, hfOpen⟩ pIn pCr pRc0 pRc1 hp3 hp4 rem
    lhRunSphPrepRing ⟨x.cylPs, x.s, x.K, x.r, x.n, x.g, i, x.sel0, x.sel1, x.b0, x.capRayBuf⟩ =
      lhRingAtDet idx (letterHandleCropDet idx) i := by
  have hg := f.hg_room
  have hlt : (letterHandleCropDet idx).ring.g + 1 + i < idx.s := by wr_omega
  dsimp only [lhRunSphPrepRing, lhRunSphMain_levelsIn, lhRingAtDet, lhRing]
  rw [dite_eq_left hlt]
  have hv : (lhRunSphMain_cylPs idx).getD (9 + (letterHandleCropDet idx).ring.g + 1 + i) [] =
      (idx.C ⟨(letterHandleCropDet idx).ring.g + 1 + i, hlt⟩).verts := by
    have h1 := cylParts_getD_ringVerts idx.T idx.hR idx.arcChoice idx.hN idx.P
      ⟨(letterHandleCropDet idx).ring.g + 1 + i, hlt⟩
    simpa only [Nat.add_assoc] using h1
  have he : (lhRunSphMain_cylPs idx).getD (9 + idx.s + (letterHandleCropDet idx).ring.g + 1 + i) [] =
      (idx.C ⟨(letterHandleCropDet idx).ring.g + 1 + i, hlt⟩).edges := by
    have h1 := cylParts_getD_ringEdges idx.T idx.hR idx.arcChoice idx.hN idx.P
      ⟨(letterHandleCropDet idx).ring.g + 1 + i, hlt⟩
    simpa only [Nat.add_assoc] using h1
  rw [hv, he]

private lemma lhRunSphMain_cylRay_eq (idx : Lemma107Idx) (q : ℕ) (hq : q < idx.K) :
    Path.mk ((lhRunSphMain_cylPs idx).getD (9 + 2 * idx.s + q) [])
      ((lhRunSphMain_cylPs idx).getD (9 + 2 * idx.s + idx.K + q) []) = lhRay idx q := by
  unfold lhRay
  rw [dite_eq_left hq]
  have hv := cylParts_getD_rayVerts idx.T idx.hR idx.arcChoice idx.hN idx.P ⟨q, hq⟩
  have he := cylParts_getD_rayEdges idx.T idx.hR idx.arcChoice idx.hN idx.P ⟨q, hq⟩
  rw [hv, he]

theorem lhRunSphMain_levelsDAt_eq (idx : Lemma107Idx) (st : LetterHandleStripOut)
    (f : LhRunSphereFacts idx st) (hfOpen : (lhSpD idx st).fOpen < (lhSpD idx st).A_sph.F)
    (pIn : LhRunInputPtrs) (pCr : LhRunCropPtrs) (pRc0 pRc1 : LhRunRectPtrs)
    (hp3 hp4 rem i : ℕ) (hi : i < 3 * idx.n + 2) :
    lhRunSphLevelsDAt
      (lhRunSphMain_levelsIn idx st ⟨(lhSpD idx st).fOpen, hfOpen⟩ pIn pCr pRc0 pRc1 hp3 hp4 rem) i =
      (lhSpD idx st).D.getD i ⟨[], []⟩ := by
  wr_set cr := letterHandleCropDet idx
  wr_set rc := lhRcD idx st
  wr_set x := lhRunSphMain_levelsIn idx st ⟨(lhSpD idx st).fOpen, hfOpen⟩ pIn pCr pRc0 pRc1 hp3 hp4 rem
  have hn10 := f.hn10
  have h4rK := f.h4r_le_K
  have ha_lt : 2 + i < 8 * idx.n := by wr_omega
  have hb_lt : 8 * idx.n - 3 - i < 8 * idx.n := by wr_omega
  have hs0a : lhSelDet rc 0 (2 + i) < idx.r := f.hSel_lt 0 (2 + i) ha_lt
  have hs0b : lhSelDet rc 0 (8 * idx.n - 3 - i) < idx.r := f.hSel_lt 0 _ hb_lt
  have hs1a : lhSelDet rc 1 (2 + i) < idx.r := f.hSel_lt 1 (2 + i) ha_lt
  have hs1b : lhSelDet rc 1 (8 * idx.n - 3 - i) < idx.r := f.hSel_lt 1 _ hb_lt
  have hring := lhRunSphMain_prepRing_eq idx st f hfOpen pIn pCr pRc0 pRc1 hp3 hp4 rem i hi
  have hrads : lhRunSphPrepRads
      ⟨x.cylPs, x.s, x.K, x.r, x.n, x.g, i, x.sel0, x.sel1, x.b0, x.capRayBuf⟩ =
      [lhRadXDet idx rc 0 (2 + i), lhRadXDet idx rc 0 (8 * idx.n - 3 - i),
       lhRadXDet idx rc 1 (2 + i), lhRadXDet idx rc 1 (8 * idx.n - 3 - i),
       lhRadYDet idx rc 0 (2 + i), lhRadYDet idx rc 0 (8 * idx.n - 3 - i),
       lhRadYDet idx rc 1 (2 + i), lhRadYDet idx rc 1 (8 * idx.n - 3 - i)] := by
    simp only [lhRunSphPrepRads, lhRunSphPrepRayIdxs, List.map_cons, List.map_nil, x,
      lhRunSphMain_levelsIn]
    have hq0 : (rc 0).selAll.getD (2 + i) 0 < idx.K := by
      change lhSelDet rc 0 (2 + i) < idx.K; wr_omega
    have hq1 : (rc 0).selAll.getD (8 * idx.n - 3 - i) 0 < idx.K := by
      change lhSelDet rc 0 (8 * idx.n - 3 - i) < idx.K; wr_omega
    have hq2 : idx.r + (rc 1).selAll.getD (2 + i) 0 < idx.K := by
      change idx.r + lhSelDet rc 1 (2 + i) < idx.K; wr_omega
    have hq3 : idx.r + (rc 1).selAll.getD (8 * idx.n - 3 - i) 0 < idx.K := by
      change idx.r + lhSelDet rc 1 (8 * idx.n - 3 - i) < idx.K; wr_omega
    have hq4 : 3 * idx.r - 1 - (rc 0).selAll.getD (2 + i) 0 < idx.K := by wr_omega
    have hq5 : 3 * idx.r - 1 - (rc 0).selAll.getD (8 * idx.n - 3 - i) 0 < idx.K := by wr_omega
    have hq6 : 4 * idx.r - 1 - (rc 1).selAll.getD (2 + i) 0 < idx.K := by wr_omega
    have hq7 : 4 * idx.r - 1 - (rc 1).selAll.getD (8 * idx.n - 3 - i) 0 < idx.K := by wr_omega
    rw [lhRunSphMain_cylRay_eq idx _ hq0, lhRunSphMain_cylRay_eq idx _ hq1,
        lhRunSphMain_cylRay_eq idx _ hq2, lhRunSphMain_cylRay_eq idx _ hq3,
        lhRunSphMain_cylRay_eq idx _ hq4, lhRunSphMain_cylRay_eq idx _ hq5,
        lhRunSphMain_cylRay_eq idx _ hq6, lhRunSphMain_cylRay_eq idx _ hq7]
    simp only [lhRadXDet, lhRadYDet, lhRayX, lhRayY, lhSelDet, Fin.val_zero, Fin.val_one,
      zero_mul, zero_add, one_mul]
  have hbvals : lhRunSphPrepBVals
      ⟨x.cylPs, x.s, x.K, x.r, x.n, x.g, i, x.sel0, x.sel1, x.b0, x.capRayBuf⟩ =
      [lhBxDet cr rc 0 (2 + i), lhBxDet cr rc 0 (8 * idx.n - 3 - i),
       lhBxDet cr rc 1 (2 + i), lhBxDet cr rc 1 (8 * idx.n - 3 - i),
       lhByDet cr rc 0 (2 + i), lhByDet cr rc 0 (8 * idx.n - 3 - i),
       lhByDet cr rc 1 (2 + i), lhByDet cr rc 1 (8 * idx.n - 3 - i)] := by
    have hbX : ∀ φ j, cr.bX0 φ j = cr.ring.b0.getD (lhRayX idx.r φ j) 0 := fun φ j => by
      dsimp only [cr]; unfold letterHandleCropDet; rfl
    have hbY : ∀ φ j, cr.bY0 φ j = cr.ring.b0.getD (lhRayY idx.r φ j) 0 := fun φ j => by
      dsimp only [cr]; unfold letterHandleCropDet; rfl
    simp only [lhRunSphPrepBVals, lhRunSphPrepRayIdxs, List.map_cons, List.map_nil, x,
      lhRunSphMain_levelsIn, lhBxDet, lhByDet, hbX, hbY, lhRayX, lhRayY, lhSelDet,
      Fin.val_zero, Fin.val_one, zero_mul, zero_add, one_mul]
    rfl
  have hDget : (lhSpD idx st).D.getD i ⟨[], []⟩ =
      lhLevelCycleDet idx.S.graph.n idx.n (lhRadXDet idx rc) (lhRadYDet idx rc)
        (lhBxDet cr rc) (lhByDet cr rc) (lhRailDet rc) (lhRingAtDet idx cr i) i := by
    have hDdef : (lhSpD idx st).D = (List.range (3 * idx.n + 2)).map fun j =>
        lhLevelCycleDet idx.S.graph.n idx.n (lhRadXDet idx rc) (lhRadYDet idx rc)
          (lhBxDet cr rc) (lhByDet cr rc) (lhRailDet rc) (lhRingAtDet idx cr j) j := by
      unfold lhSpD letterHandleSphereDet; rfl
    rw [hDdef, List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_range]
  rw [hDget]
  unfold lhRunSphLevelsDAt
  dsimp only
  rw [hring, hrads, hbvals]
  exact lhRunSphOneCycleOut_eq_lhLevelCycleDet idx.S.graph.n idx.n
    (lhRadXDet idx rc) (lhRadYDet idx rc) (lhBxDet cr rc) (lhByDet cr rc)
    (lhRailDet rc) (lhRingAtDet idx cr i) i [] [] [] [] x.capD x.capMid

private lemma lhRunSphMain_nodeMask_fn (M : NodeMap) (N : ℕ) :
    (fun v => decide ((lcNodeMaskDet M N).getD v 0 ≠ 0)) = lcIsNodeFn M N := by
  funext v
  unfold lcNodeMaskDet lcIsNodeFn
  have h01 : ∀ (xs : List ℕ) (acc : List ℕ),
      (∀ z ∈ acc, z = 0 ∨ z = 1) →
      ∀ z ∈ xs.foldl (fun a w =>
        let c := M.labN w
        if c = 0 then a else if c - 1 < a.length then a.set (c - 1) 1 else a) acc,
      z = 0 ∨ z = 1 := by
    intro xs
    induction xs with
    | nil => intro acc h; exact h
    | cons w ws ih =>
      intro acc h
      simp only [List.foldl_cons]
      apply ih
      split_ifs
      · exact h
      · intro z hz
        rw [List.mem_iff_getElem] at hz
        obtain ⟨j, hj, rfl⟩ := hz
        by_cases heq : j = M.labN w - 1
        · subst heq; rw [List.getElem_set_self]; exact Or.inr rfl
        · rw [List.getElem_set_ne (Ne.symm heq)]; exact h _ (List.getElem_mem (by simpa using hj))
      · exact h
  have hmem : ∀ z ∈ (List.range M.F).foldl (fun acc w =>
      let c := M.labN w
      if c = 0 then acc else if c - 1 < acc.length then acc.set (c - 1) 1 else acc)
      (List.replicate N 0), z = 0 ∨ z = 1 :=
    h01 _ _ (fun z hz => Or.inl (List.eq_of_mem_replicate hz))
  wr_set L := (List.range M.F).foldl (fun acc w =>
    let c := M.labN w
    if c = 0 then acc else if c - 1 < acc.length then acc.set (c - 1) 1 else acc)
    (List.replicate N 0)
  by_cases hv : v < L.length
  · rw [List.getD_eq_getElem _ _ hv]
    rcases hmem _ (List.getElem_mem hv) with h0 | h1
    · simp [h0]
    · simp [h1]
  · rw [List.getD_eq_default _ _ (by wr_omega)]; rfl

theorem lhRunSphMain_levels_eq (idx : Lemma107Idx) (st : LetterHandleStripOut)
    (f : LhRunSphereFacts idx st) (hfOpen : (lhSpD idx st).fOpen < (lhSpD idx st).A_sph.F)
    (pIn : LhRunInputPtrs) (pCr : LhRunCropPtrs) (pRc0 pRc1 : LhRunRectPtrs)
    (hp3 hp4 rem : ℕ) :
    let x := lhRunSphMain_levelsIn idx st ⟨(lhSpD idx st).fOpen, hfOpen⟩ pIn pCr pRc0 pRc1 hp3 hp4 rem
    let sp := lhSpD idx st
    lhRunSphLevelsDs x = sp.D ∧
    lhRunSphLevelsGams x = sp.lv.Γ ∧
    lhRunSphLevelsInV x = sp.lv.insideV ∧
    lhRunSphLevelsInE x = sp.lv.insideE ∧
    lhRunSphLevelsCoreE x = sp.lv.coreE ∧
    lhRunSphLevelsCoreVTop x = sp.lv.coreVTop ∧
    lhRunSphLevelsCoreETop x = sp.lv.coreETop := by
  wr_set x := lhRunSphMain_levelsIn idx st ⟨(lhSpD idx st).fOpen, hfOpen⟩ pIn pCr pRc0 pRc1 hp3 hp4 rem
  wr_set sp := lhSpD idx st
  have hDs : lhRunSphLevelsDs x = sp.D := by
    apply List.ext_getElem
    · simp only [lhRunSphLevelsDs, List.length_map, List.length_range]
      exact f.hD_len.symm
    · intro i h1 h2
      have hi : i < 3 * idx.n + 2 := by simpa [lhRunSphLevelsDs, x, lhRunSphMain_levelsIn] using h1
      simp only [lhRunSphLevelsDs, List.getElem_map, List.getElem_range]
      rw [lhRunSphMain_levelsDAt_eq idx st f hfOpen pIn pCr pRc0 pRc1 hp3 hp4 rem i hi,
        List.getD_eq_getElem _ _ h2]
  have hGamAt : ∀ i < 3 * idx.n + 2,
      lhRunSphTraceRaw (lhRunSphLevelsTrIn x i) = sp.lv.Γ.getD i [] := by
    intro i hi
    have hD_i := lhRunSphMain_levelsDAt_eq idx st f hfOpen pIn pCr pRc0 pRc1 hp3 hp4 rem i hi
    change traceCycleDet (lhRunSphLevelsDAt x i)
      (fun v => decide ((lcNodeMaskDet sp.A_sph idx.S.graph.n).getD v 0 ≠ 0))
      (fun e => (lcEdgeCellTabDet sp.sphCells idx.S.graph.m).getD e 0)
      (chordLookup10 (lhRunSphChordTab (letterHandleCropDet idx) (lhRcD idx st)
        (lhRfA idx) (lhRfR idx st) sp)) = sp.lv.Γ.getD i []
    rw [hD_i, lhRunSphMain_nodeMask_fn]
    exact f.hΓ_trace i hi
  have hGams : lhRunSphLevelsGams x = sp.lv.Γ := by
    apply List.ext_getElem
    · simp only [lhRunSphLevelsGams, List.length_map, List.length_range]
      exact f.hΓ_len.symm
    · intro i h1 h2
      have hi : i < 3 * idx.n + 2 := by
        simpa [lhRunSphLevelsGams, x, lhRunSphMain_levelsIn] using h1
      simp only [lhRunSphLevelsGams, List.getElem_map, List.getElem_range]
      rw [hGamAt i hi, List.getD_eq_getElem _ _ h2]
  have hSideEq : ∀ i < 3 * idx.n + 2,
      ((sp.lv.Γ.map fun Γ_raw =>
        if h : sp.fOpen < sp.A_sph.F then
          lcSideMaskDet sp.A_sph.toMap (lcFlagsFin sp.A_sph Γ_raw) ⟨sp.fOpen, h⟩
        else []).getD i []) =
      lcSideMaskDet sp.A_sph.toMap (lcFlagsFin sp.A_sph (lhRunSphTraceRaw (lhRunSphLevelsTrIn x i)))
        ⟨sp.fOpen, hfOpen⟩ := by
    intro i hi
    have hΓlen : sp.lv.Γ.length = 3 * idx.n + 2 := f.hΓ_len
    rw [List.getD_eq_getElem _ _ (by simp [hΓlen]; exact hi), List.getElem_map,
      dite_eq_left hfOpen, hGamAt i hi, List.getD_eq_getElem _ _ (by rw [hΓlen]; exact hi)]
  have hlv_eq : sp.lv = letterLevelsDet idx.S.graph idx.n sp.A_sph sp.fOpen
      sp.sphCells sp.sphFaceAs sp.sphChord sp.D := by
    dsimp only [sp, lhSpD]; unfold letterHandleSphereDet; rfl
  have hInV : lhRunSphLevelsInV x = sp.lv.insideV := by
    apply List.ext_getElem
    · rw [hlv_eq]; simp [lhRunSphLevelsInV, x, lhRunSphMain_levelsIn, letterLevelsDet]
    · intro i h1 h2
      have hi : i < 3 * idx.n + 2 := by
        simpa [lhRunSphLevelsInV, x, lhRunSphMain_levelsIn] using h1
      simp only [lhRunSphLevelsInV, lhRunSphLevelsMasksAt, List.getElem_map, List.getElem_range]
      change bandInsideVertMaskDet idx.S.graph.n sp.A_sph
        (lcSideMaskDet sp.A_sph.toMap (lcFlagsFin sp.A_sph (lhRunSphTraceRaw (lhRunSphLevelsTrIn x i))) ⟨sp.fOpen, hfOpen⟩)
        sp.sphCells sp.sphFaceAs (lhRunSphLevelsDAt x i) = _
      rw [lhRunSphMain_levelsDAt_eq idx st f hfOpen pIn pCr pRc0 pRc1 hp3 hp4 rem i hi,
        ← hSideEq i hi]
      have hget : sp.lv.insideV[i]'h2 = ((List.range (3 * idx.n + 2)).map fun j =>
          bandInsideVertMaskDet idx.S.graph.n sp.A_sph
            ((sp.lv.Γ.map fun Γ_raw =>
              if h : sp.fOpen < sp.A_sph.F then
                lcSideMaskDet sp.A_sph.toMap (lcFlagsFin sp.A_sph Γ_raw) ⟨sp.fOpen, h⟩
              else []).getD j [])
            sp.sphCells sp.sphFaceAs (sp.D.getD j ⟨[], []⟩))[i]'(by simp [hi]) := by
        simp only [hlv_eq, letterLevelsDet]
      rw [hget, List.getElem_map, List.getElem_range]
  have hInE : lhRunSphLevelsInE x = sp.lv.insideE := by
    apply List.ext_getElem
    · rw [hlv_eq]; simp [lhRunSphLevelsInE, x, lhRunSphMain_levelsIn, letterLevelsDet]
    · intro i h1 h2
      have hi : i < 3 * idx.n + 2 := by
        simpa [lhRunSphLevelsInE, x, lhRunSphMain_levelsIn] using h1
      simp only [lhRunSphLevelsInE, lhRunSphLevelsMasksAt, List.getElem_map, List.getElem_range]
      change bandInsideEdgeMaskDet idx.S.graph.m
        (lcSideMaskDet sp.A_sph.toMap (lcFlagsFin sp.A_sph (lhRunSphTraceRaw (lhRunSphLevelsTrIn x i))) ⟨sp.fOpen, hfOpen⟩)
        sp.sphCells sp.sphFaceAs (lhRunSphLevelsDAt x i) = _
      rw [lhRunSphMain_levelsDAt_eq idx st f hfOpen pIn pCr pRc0 pRc1 hp3 hp4 rem i hi,
        ← hSideEq i hi]
      have hget : sp.lv.insideE[i]'h2 = ((List.range (3 * idx.n + 2)).map fun j =>
          bandInsideEdgeMaskDet idx.S.graph.m
            ((sp.lv.Γ.map fun Γ_raw =>
              if h : sp.fOpen < sp.A_sph.F then
                lcSideMaskDet sp.A_sph.toMap (lcFlagsFin sp.A_sph Γ_raw) ⟨sp.fOpen, h⟩
              else []).getD j [])
            sp.sphCells sp.sphFaceAs (sp.D.getD j ⟨[], []⟩))[i]'(by simp [hi]) := by
        simp only [hlv_eq, letterLevelsDet]
      rw [hget, List.getElem_map, List.getElem_range]
  have hCoreE : lhRunSphLevelsCoreE x = sp.lv.coreE := by
    apply List.ext_getElem
    · rw [hlv_eq]; simp [lhRunSphLevelsCoreE, x, lhRunSphMain_levelsIn, letterLevelsDet]
    · intro i h1 h2
      have hi : i < 3 * idx.n + 2 := by
        simpa [lhRunSphLevelsCoreE, x, lhRunSphMain_levelsIn] using h1
      simp only [lhRunSphLevelsCoreE, lhRunSphLevelsMasksAt, List.getElem_map, List.getElem_range]
      change bandCoreEdgeMaskDet idx.S.graph.m
        (lcSideMaskDet sp.A_sph.toMap (lcFlagsFin sp.A_sph (lhRunSphTraceRaw (lhRunSphLevelsTrIn x i))) ⟨sp.fOpen, hfOpen⟩)
        sp.sphCells sp.sphFaceAs = _
      rw [← hSideEq i hi]
      have hget : sp.lv.coreE[i]'h2 = ((List.range (3 * idx.n + 2)).map fun j =>
          bandCoreEdgeMaskDet idx.S.graph.m
            ((sp.lv.Γ.map fun Γ_raw =>
              if h : sp.fOpen < sp.A_sph.F then
                lcSideMaskDet sp.A_sph.toMap (lcFlagsFin sp.A_sph Γ_raw) ⟨sp.fOpen, h⟩
              else []).getD j [])
            sp.sphCells sp.sphFaceAs)[i]'(by simp [hi]) := by
        simp only [hlv_eq, letterLevelsDet]
      rw [hget, List.getElem_map, List.getElem_range]
  have htop : 3 * idx.n + 1 < 3 * idx.n + 2 := by wr_omega
  have hCoreVTop : lhRunSphLevelsCoreVTop x = sp.lv.coreVTop := by
    simp only [lhRunSphLevelsCoreVTop, lhRunSphLevelsMasksAt]
    change bandCoreVertMaskDet idx.S.graph.n sp.A_sph
      (lcSideMaskDet sp.A_sph.toMap (lcFlagsFin sp.A_sph (lhRunSphTraceRaw (lhRunSphLevelsTrIn x (3 * idx.n + 1)))) ⟨sp.fOpen, hfOpen⟩)
      (lcOnCycleMaskDet sp.A_sph.toMap (lcFlagsFin sp.A_sph (lhRunSphTraceRaw (lhRunSphLevelsTrIn x (3 * idx.n + 1)))))
      sp.sphCells sp.sphFaceAs = _
    rw [← hSideEq (3 * idx.n + 1) htop, hGamAt (3 * idx.n + 1) htop, hlv_eq]
    rfl
  have hCoreETop : lhRunSphLevelsCoreETop x = sp.lv.coreETop := by
    have h1 : lhRunSphLevelsCoreETop x = (lhRunSphLevelsCoreE x).getD (3 * idx.n + 1) [] := by
      unfold lhRunSphLevelsCoreETop lhRunSphLevelsCoreE
      rw [List.getD_eq_getElem _ _ (by simp [x, lhRunSphMain_levelsIn, htop]),
        List.getElem_map, List.getElem_range]
      rfl
    have h2 : sp.lv.coreETop = sp.lv.coreE.getD (3 * idx.n + 1) [] := by
      rw [hlv_eq]; rfl
    rw [h1, hCoreE, h2]
  exact ⟨hDs, hGams, hInV, hInE, hCoreE, hCoreVTop, hCoreETop⟩

theorem lhRunSphMain_tabs_eq (idx : Lemma107Idx) (st : LetterHandleStripOut)
    (f : LhRunSphereFacts idx st) (pf : LhRunSphPasteFacts idx st)
    (hfOpen : (lhSpD idx st).fOpen < (lhSpD idx st).A_sph.F)
    (pIn : LhRunInputPtrs) (pCr : LhRunCropPtrs) (pRc0 pRc1 : LhRunRectPtrs)
    (pRf : LhRunRefinePtrs) (po : LhRunChordBuildPtrs)
    (pSphEnc pLifted hp2 hp3 hp4 hp5 hp remC remL : ℕ) :
    let cr := letterHandleCropDet idx
    let rc := lhRcD idx st
    let rfA := lhRfA idx
    let rfR := lhRfR idx st
    let sp := lhSpD idx st
    let F := sp.A_sph.F
    let xC := lhRunSphMain_cellsIn idx st pCr pRc0 pRc1 pRf po hp2 remC
    let xL := lhRunSphMain_levelsIn idx st ⟨(lhSpD idx st).fOpen, hfOpen⟩ pIn pCr pRc0 pRc1 hp3 hp4 remL
    let lvlPtrs := lhRunSphLevelsOutPtrs xL hp5
    let xWD := lhRunSphMain_writeDescIn idx st po pSphEnc pLifted hp3 hp4 hp
      (lhRunSphLevelsOutWords xL hp5)
    let ptSp := xWD.toSpherePtrs lvlPtrs
    Assn.list hp (ptSp.desc idx sp) *
    lhRunChordKeepTabs sp po *
    (Assn.list hp3 (mapT0Table sp.A_sph.toMap) *
     Assn.list (hp3 + F) (mapT1Table sp.A_sph.toMap) *
     Assn.list (hp3 + 2 * F) (mapT2Table sp.A_sph.toMap) *
     Assn.list (hp3 + 3 * F) (nodeMapLabEnc sp.A_sph) *
     Assn.list (hp3 + 4 * F) (nodeMapLabTable sp.A_sph) *
     Assn.list (hp3 + 5 * F) (lcNodeMaskDet sp.A_sph idx.S.graph.n)) *
    lhRunSphCellsKeepAssn (lhRunSphCellsRecs xC) idx.S.graph.m hp4
      (lhRunSphMain_capN idx st) (lhRunSphMain_capP idx st)
      (lhRunSphMain_capV idx st) (lhRunSphMain_capE idx st) *
    lhRunSphLevelsKeepAssn xL hp5 =
      lhRunSphereTabs idx cr rc rfA rfR ptSp := by
  intro cr rc rfA rfR sp F xC xL lvlPtrs xWD ptSp
  have hO := lhRunSphMain_cellsRecs_eq idx st pCr pRc0 pRc1 pRf po hp2 remC pf
  obtain ⟨hDs, hGams, hInV, hInE, hCoreE, hCoreVTop, hCoreETop⟩ :=
    lhRunSphMain_levels_eq idx st f hfOpen pIn pCr pRc0 pRc1 hp3 hp4 remL
  have hEdgePtr : lhRunSphCellsEdgePtr hp4 (lhRunSphMain_capN idx st) (lhRunSphMain_capP idx st)
      (lhRunSphMain_capV idx st) (lhRunSphMain_capE idx st) =
      (lhRunSphCellsQPtrs hp4 (lhRunSphMain_capN idx st) (lhRunSphMain_capP idx st)
        (lhRunSphMain_capV idx st) (lhRunSphMain_capE idx st)).qEO +
      lhRunSphMain_capN idx st + 1 := by
    dsimp only [lhRunSphCellsEdgePtr, lhRunSphCellsQPtrs]; wr_omega
  unfold lhRunSphereTabs lhRunChordKeepTabs lhRunSphCellsKeepAssn lhRunSphLevelsKeepAssn
  dsimp only [ptSp, LhRunSphWriteDescInput.toSpherePtrs, xWD, lhRunSphMain_writeDescIn]
  rw [hO, f.hRecs_cells, f.hRecs_faceAs, f.hRecs_faceBs, hEdgePtr,
      hDs, hGams, hInV, hInE, hCoreE, hCoreVTop, hCoreETop]
  change _ = _
  have hChEq : (lhRunSphPieceRecs cr rc rfA rfR sp |>.map (·.2.2.2)).flatten =
      lhRunSphChordTab cr rc rfA rfR sp := by
    unfold lhRunSphChordTab; rfl
  rw [hChEq]
  have hChDescEq : po.chDesc sp = ptSp.chDesc sp := rfl
  dsimp only [ptSp, LhRunSphWriteDescInput.toSpherePtrs, xWD, lhRunSphMain_writeDescIn] at hChDescEq
  rw [hChDescEq]
  ac_rfl

/-! ## 3. Shared Length Helpers and `LhRunSphChordOk` -/

theorem lhRunSphMain_encParts_part_le (ps : List (List ℕ)) (k : ℕ) :
    (ps.getD k []).length ≤ (encParts ps).length := by
  by_cases hk : k < ps.length
  · rw [List.getD_eq_getElem _ _ hk]
    have hflat : ∀ (l : List (List ℕ)) (p : List ℕ), p ∈ l → p.length ≤ l.flatten.length := by
      intro l p hmem
      induction l with
      | nil => cases hmem
      | cons q rest ih =>
        simp only [List.mem_cons] at hmem
        simp only [List.flatten_cons, List.length_append]
        rcases hmem with rfl | hmem
        · wr_omega
        · have := ih hmem; wr_omega
    have h1 := hflat ps (ps[k]'hk) (List.getElem_mem hk)
    have henc : ps.flatten.length ≤ (encParts ps).length := by
      simp only [encParts, List.length_cons, List.length_append]
      wr_omega
    wr_omega
  · rw [List.getD_eq_default _ _ (by wr_omega)]; simp

theorem lhRunSphMain_tx_path_le (tx : Transaction) (k : ℕ) :
    (tx.paths.getD k ⟨[], []⟩).verts.length + (tx.paths.getD k ⟨[], []⟩).edges.length ≤
      tx.encode.length := by
  by_cases hk : k < tx.paths.length
  · rw [List.getD_eq_getElem _ _ hk]
    have hsum : ∀ (l : List Path) (P : Path), P ∈ l →
        P.verts.length + P.edges.length ≤ (l.flatMap Path.encode).length := by
      intro l P hmem
      induction l with
      | nil => cases hmem
      | cons Q rest ih =>
        simp only [List.mem_cons] at hmem
        simp only [List.flatMap_cons, List.length_append]
        rcases hmem with rfl | hmem
        · have hpe : P.verts.length + P.edges.length ≤ P.encode.length := by
            simp [Path.encode, encList]; wr_omega
          wr_omega
        · have := ih hmem; wr_omega
    have h1 := hsum tx.paths (tx.paths[k]'hk) (List.getElem_mem hk)
    have htx : tx.encode.length = 1 + (tx.paths.flatMap Path.encode).length := by
      simp [Transaction.encode]; wr_omega
    wr_omega
  · rw [List.getD_eq_default _ _ (by wr_omega)]; simp

theorem lhRunSphMain_arcVerts_le (C : Cycle) (u v : ℕ) (av : List ℕ) :
    (lcCycleArcAvoiding C u v av).verts.length ≤ C.verts.length + 1 := by
  unfold lcCycleArcAvoiding
  dsimp only
  have hiu : C.verts.idxOf u ≤ C.verts.length := List.idxOf_le_length
  have hiv : C.verts.idxOf v ≤ C.verts.length := List.idxOf_le_length
  split_ifs <;> simp only [List.length_reverse, List.length_map, List.length_range] <;> wr_omega

theorem lhRunSphMain_arcEdges_le (C : Cycle) (u v : ℕ) (av : List ℕ) :
    (lcCycleArcAvoiding C u v av).edges.length ≤ C.verts.length := by
  unfold lcCycleArcAvoiding
  dsimp only
  have hiu : C.verts.idxOf u ≤ C.verts.length := List.idxOf_le_length
  have hiv : C.verts.idxOf v ≤ C.verts.length := List.idxOf_le_length
  split_ifs <;> simp only [List.length_reverse, List.length_map, List.length_range] <;> wr_omega

/-- Unconditional Stage (d) chord-table agreement (`LhRunSphChordOk idx st`) from the precondition
of `lhRunMainSphereSpec`. -/
theorem lhRunSphMain_chordOk_of (idx : Lemma107Idx) (hℓ : idx.ℓ = .handle)
    (hpre : Lemma107Pre wallBandStepD idx) {st : LetterHandleStripOut}
    (hst : lhRunStripPost idx st) :
    LhRunSphChordOk idx st :=
  lhRunSphChordOk_of idx hℓ hpre hst

end

end MinorDecomp
