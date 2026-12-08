/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunRefBandCells
public import MinorDecomp.Nest.BandAlgoPlanarRunRefBandSkel
public import MinorDecomp.Nest.BandAlgoPlanarRunRefBandPaste
public import MinorDecomp.Nest.BandAlgoRefineMapRun
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Planar Stage (c) Descriptor-Dispatch Steps (`BandAlgoPlanarRunRefBandStep`)

Six short descriptor-reading dispatch procedures used by `lpRunRefBand` to keep every procedure
small and fast to verify:
1. `lpRunRefBandRefAnn` — reads `pCropDesc` and calls `bandRefineMap` on `(M_out, outerCells)`;
2. `lpRunRefBandRefRect` — reads `pRectDesc` and calls `bandRefineMap` on `(M_rect, rectCells)`;
3. `lpRunRefBandCallSkel` — reads descriptors and calls `lpRunRefBandSkel`;
4. `lpRunRefBandCallPaste` — reads descriptors and calls `lpRunRefBandPaste`;
5. `lpRunRefBandFinishCsr` — calls `lpRunRefBandConcatCsr` on terminals, verts, and edges;
6. `lpRunRefBandFinishMeta` — reads descriptors and calls `lpRunRefBandSurfMeta`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall

@[expose] public section

/-! ## 1. `lpRunRefBandRefAnn`: dispatch `bandRefineMap` on Stage (a) annulus -/

wram_def lpRunRefBandRefAnn (refineMapP : ℕ) (gn, gm, pCropDesc, hpA) {
  pT0 := mem[pCropDesc + 3]
  pT1 := mem[pCropDesc + 4]
  pT2 := mem[pCropDesc + 5]
  pLb := mem[pCropDesc + 6]
  pFace := mem[pCropDesc + 7]
  pNp := mem[pCropDesc + 8]
  pPF := mem[pCropDesc + 9]
  pPO := mem[pCropDesc + 10]
  pEF := mem[pCropDesc + 13]
  pEO := mem[pCropDesc + 14]
  MF := mem[pCropDesc + 36]
  nc := mem[pCropDesc + 37]
  u := refineMapP(pT0, pT1, pT2, pLb, MF, nc, pFace, pNp, pPF, pPO, pEF, pEO, gn, gm, hpA)
  return hpA + 4 * MF + 66 * nc + gn + gm + 11
}

def lpRunRefBandRefAnnSpec (w : ℕ) : Spec (BandRefineMapInput × List ℕ) where
  pre := fun (x, cropD) args =>
    let nc := x.cells.length
    let ps := x.cells.map Cell.ports
    let es := x.cells.map Cell.edges
    let pT0 := cropD.getD 3 0; let pT1 := cropD.getD 4 0
    let pT2 := cropD.getD 5 0; let pLb := cropD.getD 6 0
    let pFace := cropD.getD 7 0; let pNp := cropD.getD 8 0
    let pPF := cropD.getD 9 0; let pPO := cropD.getD 10 0
    let pEF := cropD.getD 13 0; let pEO := cropD.getD 14 0
    ⨆ (pCropDesc : ℕ) (hpA : ℕ),
      ⌜args = [x.G.n, x.G.m, pCropDesc, hpA] ∧
        BandRefineMapFacts x ∧
        cropD.length = 49 ∧
        cropD.getD 36 0 = x.M.F ∧ cropD.getD 37 0 = nc ∧
        pCropDesc + 49 < 2 ^ w ∧
        pT0 + x.M.F < 2 ^ w ∧ pT1 + x.M.F < 2 ^ w ∧ pT2 + x.M.F < 2 ^ w ∧
        pLb + x.M.F < 2 ^ w ∧ pFace + nc < 2 ^ w ∧ pNp + nc < 2 ^ w ∧
        pPF + ps.flatten.length < 2 ^ w ∧ pPO + nc + 1 < 2 ^ w ∧
        pEF + es.flatten.length < 2 ^ w ∧ pEO + nc + 1 < 2 ^ w ∧
        hpA + bandRefineMapSpace x < 2 ^ w ∧ 66 < 2 ^ w⌝ *
      Assn.list pCropDesc cropD *
      Assn.list pT0 (mapT0Table x.M.toMap) * Assn.list pT1 (mapT1Table x.M.toMap) *
      Assn.list pT2 (mapT2Table x.M.toMap) * Assn.list pLb (nodeMapLabEnc x.M) *
      Assn.list pFace (x.cells.map Cell.face) *
      Assn.list pNp (x.cells.map fun c => c.ports.length) *
      Assn.list pPF ps.flatten * Assn.list pPO (csrListOffs ps) *
      Assn.list pEF es.flatten * Assn.list pEO (csrListOffs es) *
      Assn.free hpA (bandRefineMapSpace x)
  post := fun (x, cropD) args ret =>
    let ps := x.cells.map Cell.ports
    let es := x.cells.map Cell.edges
    let pT0 := cropD.getD 3 0; let pT1 := cropD.getD 4 0
    let pT2 := cropD.getD 5 0; let pLb := cropD.getD 6 0
    let pFace := cropD.getD 7 0; let pNp := cropD.getD 8 0
    let pPF := cropD.getD 9 0; let pPO := cropD.getD 10 0
    let pEF := cropD.getD 13 0; let pEO := cropD.getD 14 0
    ⨆ (pCropDesc : ℕ) (hpA : ℕ) (po : LhRunRefOnePtrs),
      ⌜args = [x.G.n, x.G.m, pCropDesc, hpA] ∧
        ret = hpA + bandRefineMapSpace x ∧
        po.pDesc = hpA ∧ po.Fits x.G x.M x.cells w⌝ *
      Assn.list pCropDesc cropD *
      Assn.list pT0 (mapT0Table x.M.toMap) * Assn.list pT1 (mapT1Table x.M.toMap) *
      Assn.list pT2 (mapT2Table x.M.toMap) * Assn.list pLb (nodeMapLabEnc x.M) *
      Assn.list pFace (x.cells.map Cell.face) *
      Assn.list pNp (x.cells.map fun c => c.ports.length) *
      Assn.list pPF ps.flatten * Assn.list pPO (csrListOffs ps) *
      Assn.list pEF es.flatten * Assn.list pEO (csrListOffs es) *
      lhRunRefOneTabs x.G x.M x.cells po

def lpRunRefBandRefAnnCost (x : BandRefineMapInput) : ℕ := bandRefineMapCost x + 200

/-! ## 2. `lpRunRefBandRefRect`: dispatch `bandRefineMap` on Stage (b) rectangle -/

wram_def lpRunRefBandRefRect (refineMapP : ℕ) (gn, gm, pRectDesc, hpR) {
  pT0 := mem[pRectDesc + 4]
  pT1 := mem[pRectDesc + 5]
  pT2 := mem[pRectDesc + 6]
  pLb := mem[pRectDesc + 7]
  pFace := mem[pRectDesc + 8]
  pNp := mem[pRectDesc + 9]
  pPF := mem[pRectDesc + 10]
  pPO := mem[pRectDesc + 11]
  pEF := mem[pRectDesc + 14]
  pEO := mem[pRectDesc + 15]
  MF := mem[pRectDesc + 24]
  nc := mem[pRectDesc + 26]
  u := refineMapP(pT0, pT1, pT2, pLb, MF, nc, pFace, pNp, pPF, pPO, pEF, pEO, gn, gm, hpR)
  return hpR + 4 * MF + 66 * nc + gn + gm + 11
}

def lpRunRefBandRefRectSpec (w : ℕ) : Spec (BandRefineMapInput × List ℕ) where
  pre := fun (x, rectD) args =>
    let nc := x.cells.length
    let ps := x.cells.map Cell.ports
    let es := x.cells.map Cell.edges
    let pT0 := rectD.getD 4 0; let pT1 := rectD.getD 5 0
    let pT2 := rectD.getD 6 0; let pLb := rectD.getD 7 0
    let pFace := rectD.getD 8 0; let pNp := rectD.getD 9 0
    let pPF := rectD.getD 10 0; let pPO := rectD.getD 11 0
    let pEF := rectD.getD 14 0; let pEO := rectD.getD 15 0
    ⨆ (pRectDesc : ℕ) (hpR : ℕ),
      ⌜args = [x.G.n, x.G.m, pRectDesc, hpR] ∧
        BandRefineMapFacts x ∧
        rectD.length = 38 ∧
        rectD.getD 24 0 = x.M.F ∧ rectD.getD 26 0 = nc ∧
        pRectDesc + 38 < 2 ^ w ∧
        pT0 + x.M.F < 2 ^ w ∧ pT1 + x.M.F < 2 ^ w ∧ pT2 + x.M.F < 2 ^ w ∧
        pLb + x.M.F < 2 ^ w ∧ pFace + nc < 2 ^ w ∧ pNp + nc < 2 ^ w ∧
        pPF + ps.flatten.length < 2 ^ w ∧ pPO + nc + 1 < 2 ^ w ∧
        pEF + es.flatten.length < 2 ^ w ∧ pEO + nc + 1 < 2 ^ w ∧
        hpR + bandRefineMapSpace x < 2 ^ w ∧ 66 < 2 ^ w⌝ *
      Assn.list pRectDesc rectD *
      Assn.list pT0 (mapT0Table x.M.toMap) * Assn.list pT1 (mapT1Table x.M.toMap) *
      Assn.list pT2 (mapT2Table x.M.toMap) * Assn.list pLb (nodeMapLabEnc x.M) *
      Assn.list pFace (x.cells.map Cell.face) *
      Assn.list pNp (x.cells.map fun c => c.ports.length) *
      Assn.list pPF ps.flatten * Assn.list pPO (csrListOffs ps) *
      Assn.list pEF es.flatten * Assn.list pEO (csrListOffs es) *
      Assn.free hpR (bandRefineMapSpace x)
  post := fun (x, rectD) args ret =>
    let ps := x.cells.map Cell.ports
    let es := x.cells.map Cell.edges
    let pT0 := rectD.getD 4 0; let pT1 := rectD.getD 5 0
    let pT2 := rectD.getD 6 0; let pLb := rectD.getD 7 0
    let pFace := rectD.getD 8 0; let pNp := rectD.getD 9 0
    let pPF := rectD.getD 10 0; let pPO := rectD.getD 11 0
    let pEF := rectD.getD 14 0; let pEO := rectD.getD 15 0
    ⨆ (pRectDesc : ℕ) (hpR : ℕ) (po : LhRunRefOnePtrs),
      ⌜args = [x.G.n, x.G.m, pRectDesc, hpR] ∧
        ret = hpR + bandRefineMapSpace x ∧
        po.pDesc = hpR ∧ po.Fits x.G x.M x.cells w⌝ *
      Assn.list pRectDesc rectD *
      Assn.list pT0 (mapT0Table x.M.toMap) * Assn.list pT1 (mapT1Table x.M.toMap) *
      Assn.list pT2 (mapT2Table x.M.toMap) * Assn.list pLb (nodeMapLabEnc x.M) *
      Assn.list pFace (x.cells.map Cell.face) *
      Assn.list pNp (x.cells.map fun c => c.ports.length) *
      Assn.list pPF ps.flatten * Assn.list pPO (csrListOffs ps) *
      Assn.list pEF es.flatten * Assn.list pEO (csrListOffs es) *
      lhRunRefOneTabs x.G x.M x.cells po

def lpRunRefBandRefRectCost (x : BandRefineMapInput) : ℕ := bandRefineMapCost x + 200

/-! ## 3. `lpRunRefBandCallSkel`: dispatch `lpRunRefBandSkel` from descriptors -/

wram_def lpRunRefBandCallSkel (skelP : ℕ) (pCropDesc, pRectDesc, hpA, pSkelMeta, hpSkel) {
  pOmG := mem[pCropDesc + 0]
  holeOut := mem[pCropDesc + 34]
  omLen := mem[pCropDesc + 35]
  pAT0 := mem[hpA + 2]
  pAT1 := mem[hpA + 3]
  pInX := mem[pRectDesc + 18]
  pInR := mem[pRectDesc + 19]
  pInY := mem[pRectDesc + 20]
  pInL := mem[pRectDesc + 21]
  x1 := mem[pRectDesc + 30]
  xR := mem[pRectDesc + 31]
  yR := mem[pRectDesc + 32]
  y1 := mem[pRectDesc + 33]
  lenInX := mem[pRectDesc + 34]
  lenInR := mem[pRectDesc + 35]
  lenInY := mem[pRectDesc + 36]
  lenInL := mem[pRectDesc + 37]
  hpPaste := skelP(pOmG, omLen, holeOut, pAT0, pAT1, x1, xR, yR, y1,
    pInX, lenInX, pInY, lenInY, pInR, lenInR, pInL, lenInL, pSkelMeta, hpSkel)
  return hpPaste
}

def lpRunRefBandCallSkelSpec (w : ℕ) :
    Spec (LpRunRefBandSkelInput × List ℕ × List ℕ × List ℕ) where
  pre := fun (x, cropD, rectD, annD) args =>
    let pOmG := cropD.getD 0 0
    let pAT0 := annD.getD 2 0; let pAT1 := annD.getD 3 0
    let pInX := rectD.getD 18 0; let pInR := rectD.getD 19 0
    let pInY := rectD.getD 20 0; let pInL := rectD.getD 21 0
    ⨆ (pCropDesc : ℕ) (pRectDesc : ℕ) (hpA : ℕ) (pSkelMeta : ℕ) (hpSkel : ℕ),
      ⌜args = [pCropDesc, pRectDesc, hpA, pSkelMeta, hpSkel] ∧
        cropD.length = 49 ∧ rectD.length = 38 ∧ annD.length = 11 ∧
        cropD.getD 34 0 = x.holeOut ∧ cropD.getD 35 0 = x.Ω.length ∧
        rectD.getD 30 0 = x.x1 ∧ rectD.getD 31 0 = x.xR ∧
        rectD.getD 32 0 = x.yR ∧ rectD.getD 33 0 = x.y1 ∧
        rectD.getD 34 0 = x.inX.length ∧ rectD.getD 35 0 = x.inR.length ∧
        rectD.getD 36 0 = x.inY.length ∧ rectD.getD 37 0 = x.inL.length ∧
        x.holeOut < x.M_A.F ∧
        x.inX.length + 2 ≤ x.iYR ∧ x.iYR + x.inY.length + 2 ≤ x.Ω.length ∧
        4 + x.inX.length + x.inG1.length + x.inY.length + x.inG2.length = x.Ω.length ∧
        (∀ c ∈ [x.x1, x.xR, x.yR, x.y1], c + 1 < 2 ^ w) ∧
        (∀ u ∈ x.flatL, u + 1 < 2 ^ w) ∧
        pCropDesc + 49 < 2 ^ w ∧ pRectDesc + 38 < 2 ^ w ∧ hpA + 11 < 2 ^ w ∧
        pOmG + x.Ω.length < 2 ^ w ∧ pAT0 + x.M_A.F < 2 ^ w ∧ pAT1 + x.M_A.F < 2 ^ w ∧
        pInX + x.inX.length < 2 ^ w ∧ pInY + x.inY.length < 2 ^ w ∧
        pInR + x.inR.length < 2 ^ w ∧ pInL + x.inL.length < 2 ^ w ∧
        pSkelMeta + 8 < 2 ^ w ∧ hpSkel + lpRunRefBandSkelSpace x < 2 ^ w ∧
        2 * x.Ω.length < 2 ^ w ∧ x.BF + 4 < 2 ^ w ∧ 49 < 2 ^ w⌝ *
      Assn.list pCropDesc cropD * Assn.list pRectDesc rectD * Assn.list hpA annD *
      Assn.list pOmG x.Ω *
      Assn.list pAT0 (mapT0Table x.M_A.toMap) * Assn.list pAT1 (mapT1Table x.M_A.toMap) *
      Assn.list pInX x.inX * Assn.list pInY x.inY *
      Assn.list pInR x.inR * Assn.list pInL x.inL *
      Assn.free pSkelMeta 8 * Assn.free hpSkel (lpRunRefBandSkelSpace x)
  post := fun (x, cropD, rectD, annD) args ret =>
    let pOmG := cropD.getD 0 0
    let pAT0 := annD.getD 2 0; let pAT1 := annD.getD 3 0
    let pInX := rectD.getD 18 0; let pInR := rectD.getD 19 0
    let pInY := rectD.getD 20 0; let pInL := rectD.getD 21 0
    ⨆ (pCropDesc : ℕ) (pRectDesc : ℕ) (hpA : ℕ) (pSkelMeta : ℕ) (hpSkel : ℕ),
      let pInG1 := hpSkel
      let pInG2 := hpSkel + x.inG1.length
      let outB := hpSkel + x.inG1.length + x.inG2.length
      ⌜args = [pCropDesc, pRectDesc, hpA, pSkelMeta, hpSkel] ∧
        ret = hpSkel + lpRunRefBandSkelSpace x⌝ *
      Assn.list pCropDesc cropD * Assn.list pRectDesc rectD * Assn.list hpA annD *
      Assn.list pOmG x.Ω *
      Assn.list pAT0 (mapT0Table x.M_A.toMap) * Assn.list pAT1 (mapT1Table x.M_A.toMap) *
      Assn.list pInX x.inX * Assn.list pInY x.inY *
      Assn.list pInR x.inR * Assn.list pInL x.inL *
      Assn.list pInG1 x.inG1 * Assn.list pInG2 x.inG2 * Assn.list outB x.B.encode *
      Assn.list pSkelMeta [x.shift, x.inG1.length, x.inG2.length, x.x1Face,
        pInG1, pInG2, outB, x.BF]

def lpRunRefBandCallSkelCost (x : LpRunRefBandSkelInput) : ℕ := lpRunRefBandSkelCost x + 200

/-! ## 4. `lpRunRefBandCallPaste`: dispatch `lpRunRefBandPaste` from descriptors -/

wram_def lpRunRefBandCallPaste (pasteP : ℕ)
    (pCropDesc, pRectDesc, hpA, hpR, pSkelMeta, pPasteMeta, hpPaste) {
  FA := mem[hpA + 0]
  pAT0 := mem[hpA + 2]
  pAT1 := mem[hpA + 3]
  pAT2 := mem[hpA + 4]
  pALb := mem[hpA + 5]
  FR := mem[hpR + 0]
  pRT0 := mem[hpR + 2]
  pRT1 := mem[hpR + 3]
  pRT2 := mem[hpR + 4]
  pRLb := mem[hpR + 5]
  x1f := mem[pSkelMeta + 3]
  outB := mem[pSkelMeta + 6]
  BF := mem[pSkelMeta + 7]
  outerOut := mem[pCropDesc + 33]
  omLen := mem[pCropDesc + 35]
  fRect := mem[pRectDesc + 25]
  lenR := 4 + mem[pRectDesc + 34] + mem[pRectDesc + 35] + mem[pRectDesc + 36] + mem[pRectDesc + 37]
  hpCells := pasteP(pAT0, pAT1, pAT2, pALb, FA, outB, BF, pRT0, pRT1, pRT2, pRLb, FR,
    x1f, fRect, outerOut, omLen, lenR, pPasteMeta, hpPaste)
  return hpCells
}

def lpRunRefBandCallPasteSpec (w : ℕ) :
    Spec (LpRunRefBandPasteInput × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (x, cropD, rectD, annD, rectRefD, skelM) args =>
    let pAT0 := annD.getD 2 0; let pAT1 := annD.getD 3 0
    let pAT2 := annD.getD 4 0; let pALb := annD.getD 5 0
    let pRT0 := rectRefD.getD 2 0; let pRT1 := rectRefD.getD 3 0
    let pRT2 := rectRefD.getD 4 0; let pRLb := rectRefD.getD 5 0
    let outB := skelM.getD 6 0
    ⨆ (pCropDesc : ℕ) (pRectDesc : ℕ) (hpA : ℕ) (hpR : ℕ)
      (pSkelMeta : ℕ) (pPasteMeta : ℕ) (hpPaste : ℕ),
      ⌜args = [pCropDesc, pRectDesc, hpA, hpR, pSkelMeta, pPasteMeta, hpPaste] ∧
        LpRunRefBandPasteHyp x ∧
        cropD.length = 49 ∧ rectD.length = 38 ∧ annD.length = 11 ∧
        rectRefD.length = 11 ∧ skelM.length = 8 ∧
        annD.getD 0 0 = x.M_A.F ∧ rectRefD.getD 0 0 = x.M_R.F ∧
        skelM.getD 3 0 = x.x1_face ∧ skelM.getD 7 0 = x.B.F ∧
        cropD.getD 33 0 = x.outer_out ∧ cropD.getD 35 0 = x.omLen ∧
        rectD.getD 25 0 = x.f_rect ∧
        4 + rectD.getD 34 0 + rectD.getD 35 0 + rectD.getD 36 0 + rectD.getD 37 0 = x.lenR ∧
        x.lenR < 2 ^ w ∧
        pCropDesc + 49 < 2 ^ w ∧ pRectDesc + 38 < 2 ^ w ∧
        hpA + 11 < 2 ^ w ∧ hpR + 11 < 2 ^ w ∧ pSkelMeta + 8 < 2 ^ w ∧
        pAT0 + x.M_A.F < 2 ^ w ∧ pAT1 + x.M_A.F < 2 ^ w ∧
        pAT2 + x.M_A.F < 2 ^ w ∧ pALb + x.M_A.F < 2 ^ w ∧
        outB + x.B.encode.length < 2 ^ w ∧
        pRT0 + x.M_R.F < 2 ^ w ∧ pRT1 + x.M_R.F < 2 ^ w ∧
        pRT2 + x.M_R.F < 2 ^ w ∧ pRLb + x.M_R.F < 2 ^ w ∧
        pPasteMeta + 10 < 2 ^ w ∧ hpPaste + lpRunRefBandPasteSpace x < 2 ^ w ∧
        4 * (x.M_A.F + x.B.F) + 1 < 2 ^ w ∧ 4 * (x.p1.1.F + x.M_R.F) + 1 < 2 ^ w ∧
        49 < 2 ^ w⌝ *
      Assn.list pCropDesc cropD * Assn.list pRectDesc rectD *
      Assn.list hpA annD * Assn.list hpR rectRefD * Assn.list pSkelMeta skelM *
      Assn.list pAT0 (mapT0Table x.M_A.toMap) * Assn.list pAT1 (mapT1Table x.M_A.toMap) *
      Assn.list pAT2 (mapT2Table x.M_A.toMap) * Assn.list pALb (nodeMapLabEnc x.M_A) *
      Assn.list outB x.B.encode *
      Assn.list pRT0 (mapT0Table x.M_R.toMap) * Assn.list pRT1 (mapT1Table x.M_R.toMap) *
      Assn.list pRT2 (mapT2Table x.M_R.toMap) * Assn.list pRLb (nodeMapLabEnc x.M_R) *
      Assn.free pPasteMeta 10 * Assn.free hpPaste (lpRunRefBandPasteSpace x)
  post := fun (x, cropD, rectD, annD, rectRefD, skelM) args ret =>
    let pAT0 := annD.getD 2 0; let pAT1 := annD.getD 3 0
    let pAT2 := annD.getD 4 0; let pALb := annD.getD 5 0
    let pRT0 := rectRefD.getD 2 0; let pRT1 := rectRefD.getD 3 0
    let pRT2 := rectRefD.getD 4 0; let pRLb := rectRefD.getD 5 0
    let outB := skelM.getD 6 0
    ⨆ (pCropDesc : ℕ) (pRectDesc : ℕ) (hpA : ℕ) (hpR : ℕ)
      (pSkelMeta : ℕ) (pPasteMeta : ℕ) (hpPaste : ℕ)
      (pRefT0 : ℕ) (pRefT1 : ℕ) (pRefT2 : ℕ) (pRefLb : ℕ) (pMapA : ℕ) (pMapR : ℕ),
      ⌜args = [pCropDesc, pRectDesc, hpA, hpR, pSkelMeta, pPasteMeta, hpPaste] ∧
        ret = hpPaste + lpRunRefBandPasteSpace x ∧
        pRefT0 + x.M_ref.F < 2 ^ w ∧ pRefT1 + x.M_ref.F < 2 ^ w ∧
        pRefT2 + x.M_ref.F < 2 ^ w ∧ pRefLb + x.M_ref.F < 2 ^ w ∧
        pMapA + x.M_A.F < 2 ^ w ∧ pMapR + x.M_R.F < 2 ^ w⌝ *
      Assn.list pCropDesc cropD * Assn.list pRectDesc rectD *
      Assn.list hpA annD * Assn.list hpR rectRefD * Assn.list pSkelMeta skelM *
      Assn.list pAT0 (mapT0Table x.M_A.toMap) * Assn.list pAT1 (mapT1Table x.M_A.toMap) *
      Assn.list pAT2 (mapT2Table x.M_A.toMap) * Assn.list pALb (nodeMapLabEnc x.M_A) *
      Assn.list outB x.B.encode *
      Assn.list pRT0 (mapT0Table x.M_R.toMap) * Assn.list pRT1 (mapT1Table x.M_R.toMap) *
      Assn.list pRT2 (mapT2Table x.M_R.toMap) * Assn.list pRLb (nodeMapLabEnc x.M_R) *
      Assn.list pRefT0 (mapT0Table x.M_ref.toMap) *
      Assn.list pRefT1 (mapT1Table x.M_ref.toMap) *
      Assn.list pRefT2 (mapT2Table x.M_ref.toMap) *
      Assn.list pRefLb (nodeMapLabEnc x.M_ref) *
      Assn.list pMapA (tab x.M_A.F x.mapAFn) *
      Assn.list pMapR (tab x.M_R.F x.mapRFn) *
      Assn.list pPasteMeta [pRefT0, pRefT1, pRefT2, pRefLb, x.M_ref.F,
        x.outer_ref, x.f_open1, x.f_open2, pMapA, pMapR]

noncomputable def lpRunRefBandCallPasteCost (x : LpRunRefBandPasteInput) : ℕ :=
  lpRunRefBandPasteCost x + 300

/-! ## 5. `lpRunRefBandFinishCsr`: concatenate the 3 cell CSR tables -/

wram_def lpRunRefBandFinishCsr (concatCsrP : ℕ) (pCropDesc, pRectDesc, pDesc) {
  nA := mem[pCropDesc + 37]
  nR := mem[pRectDesc + 26]
  pAF := mem[pCropDesc + 9]; pAO := mem[pCropDesc + 10]; aL := mem[pCropDesc + 46]
  pRF := mem[pRectDesc + 10]; pRO := mem[pRectDesc + 11]; rL := mem[pRectDesc + 27]
  qF := mem[pDesc + 6]; qO := mem[pDesc + 7]
  u := concatCsrP(nA, pAF, pAO, aL, nR, pRF, pRO, rL, qF, qO)
  pAF := mem[pCropDesc + 11]; pAO := mem[pCropDesc + 12]; aL := mem[pCropDesc + 47]
  pRF := mem[pRectDesc + 12]; pRO := mem[pRectDesc + 13]; rL := mem[pRectDesc + 28]
  qF := mem[pDesc + 8]; qO := mem[pDesc + 9]
  u := concatCsrP(nA, pAF, pAO, aL, nR, pRF, pRO, rL, qF, qO)
  pAF := mem[pCropDesc + 13]; pAO := mem[pCropDesc + 14]; aL := mem[pCropDesc + 48]
  pRF := mem[pRectDesc + 14]; pRO := mem[pRectDesc + 15]; rL := mem[pRectDesc + 29]
  qF := mem[pDesc + 10]; qO := mem[pDesc + 11]
  u := concatCsrP(nA, pAF, pAO, aL, nR, pRF, pRO, rL, qF, qO)
  return 0
}

structure LpRunRefBandFinishCsrInput where
  ops : List (List ℕ)
  rps : List (List ℕ)
  ovs : List (List ℕ)
  rvs : List (List ℕ)
  oes : List (List ℕ)
  res : List (List ℕ)
  cropD : List ℕ
  rectD : List ℕ
  outD : List ℕ

def lpRunRefBandFinishCsrSpec (w : ℕ) : Spec LpRunRefBandFinishCsrInput where
  pre := fun x args =>
    let nA := x.ops.length; let nR := x.rps.length
    let pOPF := x.cropD.getD 9 0; let pOPO := x.cropD.getD 10 0
    let pOVF := x.cropD.getD 11 0; let pOVO := x.cropD.getD 12 0
    let pOEF := x.cropD.getD 13 0; let pOEO := x.cropD.getD 14 0
    let pRPF := x.rectD.getD 10 0; let pRPO := x.rectD.getD 11 0
    let pRVF := x.rectD.getD 12 0; let pRVO := x.rectD.getD 13 0
    let pREF := x.rectD.getD 14 0; let pREO := x.rectD.getD 15 0
    let pSPF := x.outD.getD 6 0; let pSPO := x.outD.getD 7 0
    let pSVF := x.outD.getD 8 0; let pSVO := x.outD.getD 9 0
    let pSEF := x.outD.getD 10 0; let pSEO := x.outD.getD 11 0
    ⨆ (pCropDesc : ℕ) (pRectDesc : ℕ) (pDesc : ℕ),
      ⌜args = [pCropDesc, pRectDesc, pDesc] ∧
        x.ovs.length = nA ∧ x.oes.length = nA ∧ x.rvs.length = nR ∧ x.res.length = nR ∧
        x.cropD.length = 49 ∧ x.rectD.length = 38 ∧ x.outD.length = 28 ∧
        x.cropD.getD 37 0 = nA ∧ x.rectD.getD 26 0 = nR ∧
        x.cropD.getD 46 0 = x.ops.flatten.length ∧
        x.cropD.getD 47 0 = x.ovs.flatten.length ∧
        x.cropD.getD 48 0 = x.oes.flatten.length ∧
        x.rectD.getD 27 0 = x.rps.flatten.length ∧
        x.rectD.getD 28 0 = x.rvs.flatten.length ∧
        x.rectD.getD 29 0 = x.res.flatten.length ∧
        pCropDesc + 49 < 2 ^ w ∧ pRectDesc + 38 < 2 ^ w ∧ pDesc + 28 < 2 ^ w ∧
        pOPF + x.ops.flatten.length < 2 ^ w ∧ pOPO + nA + 1 < 2 ^ w ∧
        pOVF + x.ovs.flatten.length < 2 ^ w ∧ pOVO + nA + 1 < 2 ^ w ∧
        pOEF + x.oes.flatten.length < 2 ^ w ∧ pOEO + nA + 1 < 2 ^ w ∧
        pRPF + x.rps.flatten.length < 2 ^ w ∧ pRPO + nR + 1 < 2 ^ w ∧
        pRVF + x.rvs.flatten.length < 2 ^ w ∧ pRVO + nR + 1 < 2 ^ w ∧
        pREF + x.res.flatten.length < 2 ^ w ∧ pREO + nR + 1 < 2 ^ w ∧
        pSPF + (x.ops.flatten.length + x.rps.flatten.length) < 2 ^ w ∧ pSPO + (nA + nR + 1) < 2 ^ w ∧
        pSVF + (x.ovs.flatten.length + x.rvs.flatten.length) < 2 ^ w ∧ pSVO + (nA + nR + 1) < 2 ^ w ∧
        pSEF + (x.oes.flatten.length + x.res.flatten.length) < 2 ^ w ∧ pSEO + (nA + nR + 1) < 2 ^ w ∧
        49 < 2 ^ w⌝ *
      Assn.list pCropDesc x.cropD * Assn.list pRectDesc x.rectD * Assn.list pDesc x.outD *
      Assn.list pOPF x.ops.flatten * Assn.list pOPO (csrListOffs x.ops) *
      Assn.list pOVF x.ovs.flatten * Assn.list pOVO (csrListOffs x.ovs) *
      Assn.list pOEF x.oes.flatten * Assn.list pOEO (csrListOffs x.oes) *
      Assn.list pRPF x.rps.flatten * Assn.list pRPO (csrListOffs x.rps) *
      Assn.list pRVF x.rvs.flatten * Assn.list pRVO (csrListOffs x.rvs) *
      Assn.list pREF x.res.flatten * Assn.list pREO (csrListOffs x.res) *
      Assn.free pSPF (x.ops.flatten.length + x.rps.flatten.length) * Assn.free pSPO (nA + nR + 1) *
      Assn.free pSVF (x.ovs.flatten.length + x.rvs.flatten.length) * Assn.free pSVO (nA + nR + 1) *
      Assn.free pSEF (x.oes.flatten.length + x.res.flatten.length) * Assn.free pSEO (nA + nR + 1)
  post := fun x args ret =>
    let pOPF := x.cropD.getD 9 0; let pOPO := x.cropD.getD 10 0
    let pOVF := x.cropD.getD 11 0; let pOVO := x.cropD.getD 12 0
    let pOEF := x.cropD.getD 13 0; let pOEO := x.cropD.getD 14 0
    let pRPF := x.rectD.getD 10 0; let pRPO := x.rectD.getD 11 0
    let pRVF := x.rectD.getD 12 0; let pRVO := x.rectD.getD 13 0
    let pREF := x.rectD.getD 14 0; let pREO := x.rectD.getD 15 0
    let pSPF := x.outD.getD 6 0; let pSPO := x.outD.getD 7 0
    let pSVF := x.outD.getD 8 0; let pSVO := x.outD.getD 9 0
    let pSEF := x.outD.getD 10 0; let pSEO := x.outD.getD 11 0
    ⨆ (pCropDesc : ℕ) (pRectDesc : ℕ) (pDesc : ℕ),
      ⌜args = [pCropDesc, pRectDesc, pDesc] ∧ ret = 0⌝ *
      Assn.list pCropDesc x.cropD * Assn.list pRectDesc x.rectD * Assn.list pDesc x.outD *
      Assn.list pOPF x.ops.flatten * Assn.list pOPO (csrListOffs x.ops) *
      Assn.list pOVF x.ovs.flatten * Assn.list pOVO (csrListOffs x.ovs) *
      Assn.list pOEF x.oes.flatten * Assn.list pOEO (csrListOffs x.oes) *
      Assn.list pRPF x.rps.flatten * Assn.list pRPO (csrListOffs x.rps) *
      Assn.list pRVF x.rvs.flatten * Assn.list pRVO (csrListOffs x.rvs) *
      Assn.list pREF x.res.flatten * Assn.list pREO (csrListOffs x.res) *
      Assn.list pSPF (x.ops ++ x.rps).flatten * Assn.list pSPO (csrListOffs (x.ops ++ x.rps)) *
      Assn.list pSVF (x.ovs ++ x.rvs).flatten * Assn.list pSVO (csrListOffs (x.ovs ++ x.rvs)) *
      Assn.list pSEF (x.oes ++ x.res).flatten * Assn.list pSEO (csrListOffs (x.oes ++ x.res))

def lpRunRefBandFinishCsrCost (x : LpRunRefBandFinishCsrInput) : ℕ :=
  lpRunRefBandConcatCsrCost x.ops x.rps +
  lpRunRefBandConcatCsrCost x.ovs x.rvs +
  lpRunRefBandConcatCsrCost x.oes x.res + 400

/-! ## 6. `lpRunRefBandFinishMeta`: dispatch `lpRunRefBandSurfMeta` from descriptors -/

wram_def lpRunRefBandFinishMeta (surfMetaP : ℕ)
    (pCropDesc, pRectDesc, hpA, hpR, pPasteMeta, pDesc) {
  nA := mem[pCropDesc + 37]
  nR := mem[pRectDesc + 26]
  pFAA := mem[hpA + 6]
  pFBA := mem[hpA + 7]
  pChA := mem[hpA + 8]
  pMapA := mem[pPasteMeta + 8]
  pFAR := mem[hpR + 6]
  pFBR := mem[hpR + 7]
  pChR := mem[hpR + 8]
  pMapR := mem[pPasteMeta + 9]
  pOutNp := mem[pCropDesc + 8]
  pRectNp := mem[pRectDesc + 9]
  pSurfFace := mem[pDesc + 4]
  pSurfNp := mem[pDesc + 5]
  pSurfFA := mem[pDesc + 12]
  pSurfFB := mem[pDesc + 13]
  pSurfCh := mem[pDesc + 14]
  u := surfMetaP(nA, nR, pFAA, pFBA, pChA, pMapA, pFAR, pFBR, pChR, pMapR,
    pOutNp, pRectNp, pSurfFace, pSurfNp, pSurfFA, pSurfFB, pSurfCh)
  return 0
}

def lpRunRefBandFinishMetaSpec (w : ℕ) :
    Spec (LpRunRefBandSurfMetaInput × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (x, cropD, rectD, annD, rectRefD, pasteM, outD) args =>
    let nA := x.fAA.length; let nR := x.fAR.length
    let pFAA := annD.getD 6 0; let pFBA := annD.getD 7 0; let pChA := annD.getD 8 0
    let pMapA := pasteM.getD 8 0; let pMapR := pasteM.getD 9 0
    let pFAR := rectRefD.getD 6 0; let pFBR := rectRefD.getD 7 0; let pChR := rectRefD.getD 8 0
    let pOutNp := cropD.getD 8 0; let pRectNp := rectD.getD 9 0
    let pSurfFace := outD.getD 4 0; let pSurfNp := outD.getD 5 0
    let pSurfFA := outD.getD 12 0; let pSurfFB := outD.getD 13 0; let pSurfCh := outD.getD 14 0
    ⨆ (pCropDesc : ℕ) (pRectDesc : ℕ) (hpA : ℕ) (hpR : ℕ) (pPasteMeta : ℕ) (pDesc : ℕ),
      ⌜args = [pCropDesc, pRectDesc, hpA, hpR, pPasteMeta, pDesc] ∧
        cropD.length = 49 ∧ rectD.length = 38 ∧ annD.length = 11 ∧
        rectRefD.length = 11 ∧ pasteM.length = 10 ∧ outD.length = 28 ∧
        cropD.getD 37 0 = nA ∧ rectD.getD 26 0 = nR ∧
        x.fBA.length = nA ∧ x.npA.length = nA ∧ 10 * nA ≤ x.chA.length ∧
        x.fBR.length = nR ∧ x.npR.length = nR ∧ 10 * nR ≤ x.chR.length ∧
        (∀ z ∈ x.fAA, z < x.mapA.length) ∧ (∀ z ∈ x.fBA, z < x.mapA.length) ∧
        (∀ z ∈ x.fAR, z < x.mapR.length) ∧ (∀ z ∈ x.fBR, z < x.mapR.length) ∧
        (∀ k < nA, ∀ z ∈ (x.chA.drop (10 * k + 4)).take 6, z < x.mapA.length) ∧
        (∀ k < nR, ∀ z ∈ (x.chR.drop (10 * k + 4)).take 6, z < x.mapR.length) ∧
        pCropDesc + 49 < 2 ^ w ∧ pRectDesc + 38 < 2 ^ w ∧
        hpA + 11 < 2 ^ w ∧ hpR + 11 < 2 ^ w ∧ pPasteMeta + 10 < 2 ^ w ∧ pDesc + 28 < 2 ^ w ∧
        pFAA + nA < 2 ^ w ∧ pFBA + nA < 2 ^ w ∧ pChA + x.chA.length < 2 ^ w ∧
        pMapA + x.mapA.length < 2 ^ w ∧
        pFAR + nR < 2 ^ w ∧ pFBR + nR < 2 ^ w ∧ pChR + x.chR.length < 2 ^ w ∧
        pMapR + x.mapR.length < 2 ^ w ∧
        pOutNp + nA < 2 ^ w ∧ pRectNp + nR < 2 ^ w ∧
        pSurfFace + (nA + nR) < 2 ^ w ∧ pSurfNp + (nA + nR) < 2 ^ w ∧
        pSurfFA + (nA + nR) < 2 ^ w ∧ pSurfFB + (nA + nR) < 2 ^ w ∧
        pSurfCh + 10 * (nA + nR) < 2 ^ w ∧ 10 * (nA + nR) + 10 < 2 ^ w ∧ 49 < 2 ^ w⌝ *
      Assn.list pCropDesc cropD * Assn.list pRectDesc rectD *
      Assn.list hpA annD * Assn.list hpR rectRefD *
      Assn.list pPasteMeta pasteM * Assn.list pDesc outD *
      Assn.list pFAA x.fAA * Assn.list pFBA x.fBA *
      Assn.list pChA x.chA * Assn.list pMapA x.mapA *
      Assn.list pFAR x.fAR * Assn.list pFBR x.fBR *
      Assn.list pChR x.chR * Assn.list pMapR x.mapR *
      Assn.list pOutNp x.npA * Assn.list pRectNp x.npR *
      Assn.free pSurfFace (nA + nR) * Assn.free pSurfNp (nA + nR) *
      Assn.free pSurfFA (nA + nR) * Assn.free pSurfFB (nA + nR) *
      Assn.free pSurfCh (10 * (nA + nR))
  post := fun (x, cropD, rectD, annD, rectRefD, pasteM, outD) args ret =>
    let nA := x.fAA.length; let nR := x.fAR.length
    let pFAA := annD.getD 6 0; let pFBA := annD.getD 7 0; let pChA := annD.getD 8 0
    let pMapA := pasteM.getD 8 0; let pMapR := pasteM.getD 9 0
    let pFAR := rectRefD.getD 6 0; let pFBR := rectRefD.getD 7 0; let pChR := rectRefD.getD 8 0
    let pOutNp := cropD.getD 8 0; let pRectNp := rectD.getD 9 0
    let pSurfFace := outD.getD 4 0; let pSurfNp := outD.getD 5 0
    let pSurfFA := outD.getD 12 0; let pSurfFB := outD.getD 13 0; let pSurfCh := outD.getD 14 0
    let sFA := x.fAA.map (x.mapA.getD · 0) ++ x.fAR.map (x.mapR.getD · 0)
    let sFB := x.fBA.map (x.mapA.getD · 0) ++ x.fBR.map (x.mapR.getD · 0)
    let sCh := lpRunRefBandRemapTab x.mapA x.chA nA ++ lpRunRefBandRemapTab x.mapR x.chR nR
    ⨆ (pCropDesc : ℕ) (pRectDesc : ℕ) (hpA : ℕ) (hpR : ℕ) (pPasteMeta : ℕ) (pDesc : ℕ),
      ⌜args = [pCropDesc, pRectDesc, hpA, hpR, pPasteMeta, pDesc] ∧ ret = 0⌝ *
      Assn.list pCropDesc cropD * Assn.list pRectDesc rectD *
      Assn.list hpA annD * Assn.list hpR rectRefD *
      Assn.list pPasteMeta pasteM * Assn.list pDesc outD *
      Assn.list pFAA x.fAA * Assn.list pFBA x.fBA *
      Assn.list pChA x.chA * Assn.list pMapA x.mapA *
      Assn.list pFAR x.fAR * Assn.list pFBR x.fBR *
      Assn.list pChR x.chR * Assn.list pMapR x.mapR *
      Assn.list pOutNp x.npA * Assn.list pRectNp x.npR *
      Assn.list pSurfFace sFA * Assn.list pSurfNp (x.npA ++ x.npR) *
      Assn.list pSurfFA sFA * Assn.list pSurfFB sFB *
      Assn.list pSurfCh sCh

def lpRunRefBandFinishMetaCost (nA nR : ℕ) : ℕ := lpRunRefBandSurfMetaCost nA nR + 300

end

/-! ## Verification Theorems -/

private lemma step_getElem_eq {L : List ℕ} {i v : ℕ} (hi : i < L.length) (h : L.getD i 0 = v) :
    L[i]'hi = v := by
  rw [← List.getD_eq_getElem L 0 hi]; exact h

private lemma step_getElem_getD {L : List ℕ} {i : ℕ} (hi : i < L.length) :
    L[i]'hi = L.getD i 0 :=
  (List.getD_eq_getElem L 0 hi).symm

set_option maxHeartbeats 800000 in
public theorem lpRunRefBandRefAnn_meets {w : ℕ} {p : Program} {fn refineMapP : ℕ}
    (hp : p.procs[fn]? = some (lpRunRefBandRefAnn refineMapP))
    (hRef : Meets w p refineMapP ((bandRefineMapSpec w).withCost fun x _ => bandRefineMapCost x)) :
    Meets w p fn ((lpRunRefBandRefAnnSpec w).withCost fun x _ => lpRunRefBandRefAnnCost x.1) := by
  sep_enter ⟨x, cropD⟩ with hFacts hDL h36 h37
    hpCD hpT0 hpT1 hpT2 hpLb hpFa hpNp hpPF hpPO hpEF hpEO hhp hw49
  dsimp only [lpRunRefBandRefAnnCost] at *
  have hsp : bandRefineMapSpace x = 4 * x.M.F + 66 * x.cells.length + x.G.n + x.G.m + 11 := rfl
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  simp only [step_getElem_eq (by wr_omega) h36, step_getElem_eq (by wr_omega) h37,
    step_getElem_getD]
  sep_step from x with hu hpoDesc hpoFits
  sep_step

set_option maxHeartbeats 800000 in
public theorem lpRunRefBandRefRect_meets {w : ℕ} {p : Program} {fn refineMapP : ℕ}
    (hp : p.procs[fn]? = some (lpRunRefBandRefRect refineMapP))
    (hRef : Meets w p refineMapP ((bandRefineMapSpec w).withCost fun x _ => bandRefineMapCost x)) :
    Meets w p fn ((lpRunRefBandRefRectSpec w).withCost fun x _ => lpRunRefBandRefRectCost x.1) := by
  sep_enter ⟨x, rectD⟩ with hFacts hDL h24 h26
    hpRD hpT0 hpT1 hpT2 hpLb hpFa hpNp hpPF hpPO hpEF hpEO hhp hw38
  dsimp only [lpRunRefBandRefRectCost] at *
  have hsp : bandRefineMapSpace x = 4 * x.M.F + 66 * x.cells.length + x.G.n + x.G.m + 11 := rfl
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  simp only [step_getElem_eq (by wr_omega) h24, step_getElem_eq (by wr_omega) h26,
    step_getElem_getD]
  sep_step from x with hu hpoDesc hpoFits
  sep_step

set_option maxHeartbeats 800000 in
public theorem lpRunRefBandCallSkel_meets {w : ℕ} {p : Program} {fn skelP : ℕ}
    (hp : p.procs[fn]? = some (lpRunRefBandCallSkel skelP))
    (hSkel : Meets w p skelP ((lpRunRefBandSkelSpec w).withCost fun x _ => lpRunRefBandSkelCost x)) :
    Meets w p fn ((lpRunRefBandCallSkelSpec w).withCost fun x _ => lpRunRefBandCallSkelCost x.1) := by
  sep_enter ⟨x, cropD, rectD, annD⟩ with hcL hrL haL hc34 hc35
    hr30 hr31 hr32 hr33 hr34 hr35 hr36 hr37
    hHoleLt hSl1 hSl2 hOmEq hCnrLt hFlatLt hpCD hpRD hhpA hpOm hpT0 hpT1
    hpX hpY hpR hpL hpSM hhpS h2Om hBFw hw49
  dsimp only [lpRunRefBandCallSkelCost] at *
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step
  simp only [step_getElem_eq (by wr_omega) hc34, step_getElem_eq (by wr_omega) hc35,
    step_getElem_eq (by wr_omega) hr30, step_getElem_eq (by wr_omega) hr31,
    step_getElem_eq (by wr_omega) hr32, step_getElem_eq (by wr_omega) hr33,
    step_getElem_eq (by wr_omega) hr34, step_getElem_eq (by wr_omega) hr35,
    step_getElem_eq (by wr_omega) hr36, step_getElem_eq (by wr_omega) hr37,
    step_getElem_getD]
  sep_step from x
  sep_run

set_option maxHeartbeats 1200000 in
public theorem lpRunRefBandCallPaste_meets {w : ℕ} {p : Program} {fn pasteP : ℕ}
    (hp : p.procs[fn]? = some (lpRunRefBandCallPaste pasteP))
    (hPaste : Meets w p pasteP ((lpRunRefBandPasteSpec w).withCost fun x _ => lpRunRefBandPasteCost x)) :
    Meets w p fn ((lpRunRefBandCallPasteSpec w).withCost fun x _ => lpRunRefBandCallPasteCost x.1) := by
  sep_enter ⟨x, cropD, rectD, annD, rectRefD, skelM⟩ with hHyp hcL hrL haL hrrL hsL
    ha0 hrr0 hs3 hs7 hc33 hc35 hr25 hlenR hlenRw
    hpCD hpRD hhpA hhpR hpSM hpAT0 hpAT1 hpAT2 hpALb houtB hpRT0 hpRT1 hpRT2 hpRLb
    hpPM hhpP hF1w hF2w hw49
  dsimp only [lpRunRefBandCallPasteCost] at *
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step
  have hr34 : rectD[34]'(by wr_omega) = rectD.getD 34 0 := (List.getD_eq_getElem rectD 0 (by wr_omega)).symm
  have hr35 : rectD[35]'(by wr_omega) = rectD.getD 35 0 := (List.getD_eq_getElem rectD 0 (by wr_omega)).symm
  have hr36 : rectD[36]'(by wr_omega) = rectD.getD 36 0 := (List.getD_eq_getElem rectD 0 (by wr_omega)).symm
  have hr37 : rectD[37]'(by wr_omega) = rectD.getD 37 0 := (List.getD_eq_getElem rectD 0 (by wr_omega)).symm
  sep_step
  simp only [hr34, hr35, hr36, hr37, hlenR] at hlenR_1; subst lenR
  simp only [step_getElem_eq (by wr_omega) ha0, step_getElem_eq (by wr_omega) hrr0,
    step_getElem_eq (by wr_omega) hs3, step_getElem_eq (by wr_omega) hs7,
    step_getElem_eq (by wr_omega) hc33, step_getElem_eq (by wr_omega) hc35,
    step_getElem_eq (by wr_omega) hr25, step_getElem_getD]
  sep_step from x with hret hRT0w hRT1w hRT2w hRLbw hMAw hMRw
  sep_run

set_option maxHeartbeats 1200000 in
public theorem lpRunRefBandFinishCsr_meets {w : ℕ} {p : Program} {fn concatCsrP : ℕ}
    (hp : p.procs[fn]? = some (lpRunRefBandFinishCsr concatCsrP))
    (hCsr : Meets w p concatCsrP ((lpRunRefBandConcatCsrSpec w).withCost fun x _ =>
      lpRunRefBandConcatCsrCost x.1 x.2)) :
    Meets w p fn ((lpRunRefBandFinishCsrSpec w).withCost fun x _ => lpRunRefBandFinishCsrCost x) := by
  sep_enter x with hovsL hoesL hrvsL hresL hcL hrL hoL hc37 hr26
    hc46 hc47 hc48 hr27 hr28 hr29
    hpCD hpRD hpD hpOPF hpOPO hpOVF hpOVO hpOEF hpOEO
    hpRPF hpRPO hpRVF hpRVO hpREF hpREO hpSPF hpSPO hpSVF hpSVO hpSEF hpSEO hw49
  rcases x with ⟨ops, rps, ovs, rvs, oes, res, cropD, rectD, outD⟩
  dsimp only [lpRunRefBandFinishCsrCost] at *
  sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  simp only [step_getElem_eq (by wr_omega) hc37, step_getElem_eq (by wr_omega) hr26,
    step_getElem_eq (by wr_omega) hc46, step_getElem_eq (by wr_omega) hr27,
    step_getElem_getD] at *
  sep_step from (ops, rps)
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  simp only [step_getElem_eq (by wr_omega) hc47, step_getElem_eq (by wr_omega) hr28,
    step_getElem_getD] at *
  sep_step from (ovs, rvs)
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  simp only [step_getElem_eq (by wr_omega) hc48, step_getElem_eq (by wr_omega) hr29,
    step_getElem_getD] at *
  sep_step from (oes, res)
  sep_run

set_option maxHeartbeats 1200000 in
public theorem lpRunRefBandFinishMeta_meets {w : ℕ} {p : Program} {fn surfMetaP : ℕ}
    (hp : p.procs[fn]? = some (lpRunRefBandFinishMeta surfMetaP))
    (hMeta : Meets w p surfMetaP ((lpRunRefBandSurfMetaSpec w).withCost fun x _ =>
      lpRunRefBandSurfMetaCost x.fAA.length x.fAR.length)) :
    Meets w p fn ((lpRunRefBandFinishMetaSpec w).withCost fun x _ =>
      lpRunRefBandFinishMetaCost x.1.fAA.length x.1.fAR.length) := by
  sep_enter ⟨x, cropD, rectD, annD, rectRefD, pasteM, outD⟩ with hcL hrL haL hrrL hpML hoL
    hc37 hr26 hfBA hnpA hchA hfBR hnpR hchR hbdAA hbdBA hbdAR hbdBR hbdChA hbdChR
    hpCD hpRD hhpA hhpR hpPM hpD hpFAA hpFBA hpChA hpMapA hpFAR hpFBR hpChR hpMapR
    hpONp hpRNp hpSF hpSNp hpSFA hpSFB hpSCh h10w hw49
  dsimp only [lpRunRefBandFinishMetaCost] at *
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step
  simp only [step_getElem_eq (by wr_omega) hc37, step_getElem_eq (by wr_omega) hr26,
    step_getElem_getD]
  sep_step from x
  sep_run

end MinorDecomp
