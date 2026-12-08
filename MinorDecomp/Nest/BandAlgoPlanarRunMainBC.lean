/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunMainAux
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Planar Picture Driver — Stages (b) and (c) (`BandAlgoPlanarRunMainBC`)

Implements and verifies `lpRunMainStageB` and `lpRunMainStageC`. They compute the Stage (b) and
Stage (c) heap allocations from `lpRunCropDesc`, `outBuf`, and `lpRunRectDesc`. Stage (b) invokes
`lpRunRect` at `hp2` and returns `hp3 = hp2 + lpRunMainRectAlloc I st`. Stage (c) invokes
`lpRunRefBand` at `hp3` and returns `hp4 = hp3 + lpRunMainRefAlloc I st`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Stage (b) wrapper: reads `mzOut, qOut, outBuf` from `pStripDesc`, computes `rectAlloc`
from `pCropDesc` and `outBuf`, invokes `rectP` at `hp2`, and returns `hp3 = hp2 + rectAlloc`. -/
wram_def lpRunMainStageB (rectP : ℕ) (n, gn, gm, pCropDesc, pStripDesc, hp2) {
  mzOut := mem[pStripDesc]
  qOut := mem[pStripDesc + 1]
  outBuf := mem[pStripDesc + 2]
  acc := mem[pCropDesc + 40]
  acc := 3 + 4 * acc
  tmp := mem[pCropDesc + 39]
  acc := acc + 3 * tmp
  tmp := mem[pCropDesc + 44]
  acc := acc + 2 * tmp
  tmp := mem[outBuf]
  acc := acc + tmp
  tmp := mem[outBuf + 1]
  acc := acc + tmp
  tmp := mem[outBuf + 6]
  acc := acc + tmp + gn + gm + n
  acc := 38 + 2000 * acc
  hp3 := hp2 + acc
  tmp := rectP(n, gn, gm, pCropDesc, mzOut, qOut, outBuf, hp2)
  return hp3
}

/-- Stage (c) wrapper: computes `refAlloc` from `pCropDesc` and `hp2` (`pRectDesc`), invokes
`refP` at `hp3`, and returns `hp4 = hp3 + refAlloc`. -/
wram_def lpRunMainStageC (refP : ℕ) (gn, gm, pCropDesc, hp2, hp3) {
  omLen := mem[pCropDesc + 35]
  acc := 200 + 2 * gn + 2 * gm + 2 * omLen
  tmp := mem[pCropDesc + 36]
  nA := mem[pCropDesc + 37]
  tmp := tmp + 12 * nA
  acc := acc + 27 * tmp + 83 * nA
  tmp := mem[hp2 + 24]
  nR := mem[hp2 + 26]
  tmp := tmp + 12 * nR
  acc := acc + 20 * tmp + 83 * nR
  tmp := mem[hp2 + 35]
  fl := omLen + tmp
  tmp := mem[hp2 + 37]
  fl := fl + tmp
  acc := acc + 26 * (24 + 4 * fl) + fl
  tmp := mem[pCropDesc + 46]
  acc := acc + tmp
  tmp := mem[pCropDesc + 47]
  acc := acc + tmp
  tmp := mem[pCropDesc + 48]
  acc := acc + tmp
  tmp := mem[hp2 + 27]
  acc := acc + tmp
  tmp := mem[hp2 + 28]
  acc := acc + tmp
  tmp := mem[hp2 + 29]
  acc := acc + tmp
  hp4 := hp3 + acc
  tmp := refP(gn, gm, pCropDesc, hp2, hp3)
  return hp4
}

/-- Specification of `lpRunMainStageB`. -/
noncomputable def lpRunMainStageBSpec (w : ℕ) :
    Spec (Lemma107PlanarInput × PlanarStripOut × ℕ) where
  pre := fun (I, st, remB) args =>
    let cr := planarCropDet I
    ⨆ (pStripDesc : ℕ) (mzOut0 : ℕ) (qOut0 : ℕ) (outBuf0 : ℕ) (hp2 : ℕ) (rPtr0 : ℕ)
      (ptCrop0 : LpRunCropPtrs),
      ⌜args = [I.n, I.S.graph.n, I.S.graph.m, ptCrop0.pDesc, pStripDesc, hp2] ∧
        I.Pre lemma107PlanarD ∧
        (∃ (cc : PlanarCropCert I) (srem : ℕ),
          PlanarStripPost (planarStripInput cc cr.Gd_crop cr.mCI0 srem) st) ∧
        ptCrop0.Fits I w ∧
        pStripDesc + 4 < 2 ^ w ∧
        mzOut0 + st.M_Z.length < 2 ^ w ∧
        qOut0 + st.Q_orig.encode.length < 2 ^ w ∧
        outBuf0 + flatBlockOutSpace cr.S_g.graph.n cr.S_g.graph.m cr.S_g.sites.length < 2 ^ w ∧
        rPtr0 + st.R_st.encode.length < 2 ^ w ∧
        hp2 + lpRunMainRectAlloc I st + remB < 2 ^ w⌝ *
      lpRunCropTabs I ptCrop0 *
      Assn.list pStripDesc [mzOut0, qOut0, outBuf0, hp2] *
      Assn.list mzOut0 st.M_Z *
      Assn.list qOut0 st.Q_orig.encode *
      lpRunStripHitMem outBuf0 hp2 cr.S_g st rPtr0 *
      Assn.free hp2 (lpRunMainRectAlloc I st + remB)
  post := fun (I, st, remB) args ret =>
    ⨆ (pStripDesc : ℕ) (mzOut : ℕ) (hp2 : ℕ)
      (ptCrop : LpRunCropPtrs) (ptRect : LpRunRectPtrs),
      ⌜args = [I.n, I.S.graph.n, I.S.graph.m, ptCrop.pDesc, pStripDesc, hp2] ∧
        ret = hp2 + lpRunMainRectAlloc I st ∧
        ptCrop.Fits I w ∧
        ptRect.pDesc = hp2 ∧ ptRect.Fits I st w ∧
        lpRectTabsCard I st ≤ lpRunRectSpace I st⌝ *
      (pStripDesc ↦ mzOut) *
      lpRunCropTabs I ptCrop *
      lpRunRectTabs I st ptRect *
      Assn.free ret remB * Assn.gc

/-- Specification of `lpRunMainStageC`. -/
noncomputable def lpRunMainStageCSpec (w : ℕ) :
    Spec (Lemma107PlanarInput × PlanarStripOut × ℕ) where
  pre := fun (I, st, rem) args =>
    let cr := planarCropDet I
    ⨆ (hp2 : ℕ) (hp3 : ℕ) (ptCrop0 : LpRunCropPtrs) (ptRect0 : LpRunRectPtrs),
      ⌜args = [I.S.graph.n, I.S.graph.m, ptCrop0.pDesc, hp2, hp3] ∧
        I.Pre lemma107PlanarD ∧
        (∃ (cc : PlanarCropCert I) (srem : ℕ),
          PlanarStripPost (planarStripInput cc cr.Gd_crop cr.mCI0 srem) st) ∧
        ptCrop0.Fits I w ∧
        ptRect0.pDesc = hp2 ∧ ptRect0.Fits I st w ∧
        lpRectTabsCard I st ≤ lpRunRectSpace I st ∧
        hp3 + lpRunMainRefAlloc I st + rem < 2 ^ w⌝ *
      lpRunCropTabs I ptCrop0 *
      lpRunRectTabs I st ptRect0 *
      Assn.free hp3 (lpRunMainRefAlloc I st + rem)
  post := fun (I, st, rem) args ret =>
    let cr := planarCropDet I
    let rc2 := planarRectDet I cr st
    let rb := planarRefBandDet cr rc2
    ⨆ (hp2 : ℕ) (hp3 : ℕ)
      (ptCrop : LpRunCropPtrs) (ptRect : LpRunRectPtrs) (ptRef : LpRunRefBandPtrs)
      (surfCh : List ℕ),
      ⌜args = [I.S.graph.n, I.S.graph.m, ptCrop.pDesc, hp2, hp3] ∧
        ret = hp3 + lpRunMainRefAlloc I st ∧
        ptCrop.Fits I w ∧
        ptRect.pDesc = hp2 ∧ ptRect.Fits I st w ∧
        ptRef.pDesc = hp3 ∧ ptRef.Fits I st w ∧
        LpSurfChordOk rb surfCh ∧
        lpRefBandTabsCard I st surfCh ≤ lpRunRefBandSpace I st⌝ *
      lpRunCropTabs I ptCrop *
      lpRunRectTabs I st ptRect *
      lpRunRefBandTabs I st ptRef surfCh *
      Assn.free ret rem * Assn.gc

end

section StageBCProof

private lemma lpRunMainBC_rectAlloc_eq (I : Lemma107PlanarInput) (st : PlanarStripOut) :
    38 + 2000 * (3 + 4 * (planarCropDet I).S_g.graph.m + 3 * (planarCropDet I).S_g.graph.n +
        2 * (planarCropDet I).P_crop.encode.length +
        st.XQ.length + st.YQ.length + st.R_st.encode.length +
        I.S.graph.n + I.S.graph.m + I.n) =
      lpRunMainRectAlloc I st := by
  unfold lpRunMainRectAlloc lpRunMainRectSz; rfl

private lemma lpRunMainBC_refAlloc_eq (I : Lemma107PlanarInput) (st : PlanarStripOut) :
    let cr := planarCropDet I
    let rc2 := planarRectDet I cr st
    let omLen := cr.Ω_g.length
    let FA0 := cr.M_out.F
    let nA := cr.outerCells.length
    let FR0 := rc2.M_rect.F
    let nR := rc2.rectCells.length
    let fl := omLen + rc2.inR.length + rc2.inL.length
    200 + 2 * I.S.graph.n + 2 * I.S.graph.m + 2 * omLen +
      27 * (FA0 + 12 * nA) + 83 * nA +
      20 * (FR0 + 12 * nR) + 83 * nR +
      26 * (24 + 4 * fl) + fl +
      (cr.outerCells.map Cell.ports).flatten.length +
      (cr.outerCells.map Cell.verts).flatten.length +
      (cr.outerCells.map Cell.edges).flatten.length +
      (rc2.rectCells.map Cell.ports).flatten.length +
      (rc2.rectCells.map Cell.verts).flatten.length +
      (rc2.rectCells.map Cell.edges).flatten.length =
      lpRunMainRefAlloc I st := by
  unfold lpRunMainRefAlloc; dsimp only; ring

private lemma lpRunMainBC_stripInSz_pos (I : Lemma107PlanarInput) :
    1 ≤ lpRunStripInSz I := by
  unfold lpRunStripInSz stripSingleInputSize
  dsimp only; wr_omega

private lemma lpRunMainBC_list49_slots
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22
     a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43
     a44 a45 a46 a47 a48 : ℕ) :
    let L := [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
      a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35,
      a36, a37, a38, a39, a40, a41, a42, a43, a44, a45, a46, a47, a48]
    ∃ (_ : L.length = 49),
      L[35]'(by wr_omega) = a35 ∧ L[36]'(by wr_omega) = a36 ∧ L[37]'(by wr_omega) = a37 ∧
      L[39]'(by wr_omega) = a39 ∧ L[40]'(by wr_omega) = a40 ∧ L[44]'(by wr_omega) = a44 ∧
      L[46]'(by wr_omega) = a46 ∧ L[47]'(by wr_omega) = a47 ∧ L[48]'(by wr_omega) = a48 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma lpRunMainBC_list38_slots
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19
     a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 : ℕ) :
    let L := [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
      a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35,
      a36, a37]
    ∃ (_ : L.length = 38),
      L[24]'(by wr_omega) = a24 ∧ L[26]'(by wr_omega) = a26 ∧ L[27]'(by wr_omega) = a27 ∧
      L[28]'(by wr_omega) = a28 ∧ L[29]'(by wr_omega) = a29 ∧ L[35]'(by wr_omega) = a35 ∧
      L[37]'(by wr_omega) = a37 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma lpRunMainBC_list4_split (a x0 x1 x2 x3 : ℕ) :
    Assn.list a [x0, x1, x2, x3] =
      (a ↦ x0) * (a + 1 ↦ x1) * (a + 2 ↦ x2) * (a + 3 ↦ x3) := by
  simp only [Assn.list, mul_one]
  have h2 : a + 1 + 1 = a + 2 := by wr_omega
  have h3 : a + 2 + 1 = a + 3 := by wr_omega
  rw [h2, h3]
  ac_rfl

private lemma lpRunMainBC_list8_split (a x0 x1 x2 x3 x4 x5 x6 x7 : ℕ) :
    Assn.list a [x0, x1, x2, x3, x4, x5, x6, x7] =
      (a ↦ x0) * (a + 1 ↦ x1) * (a + 2 ↦ x2) * (a + 3 ↦ x3) *
      (a + 4 ↦ x4) * (a + 5 ↦ x5) * (a + 6 ↦ x6) * (a + 7 ↦ x7) := by
  simp only [Assn.list, mul_one]
  have h2 : a + 1 + 1 = a + 2 := by wr_omega
  have h3 : a + 2 + 1 = a + 3 := by wr_omega
  have h4 : a + 3 + 1 = a + 4 := by wr_omega
  have h5 : a + 4 + 1 = a + 5 := by wr_omega
  have h6 : a + 5 + 1 = a + 6 := by wr_omega
  have h7 : a + 6 + 1 = a + 7 := by wr_omega
  rw [h2, h3, h4, h5, h6, h7]
  ac_rfl

attribute [local irreducible] planarCropDet planarRectDet planarRefBandDet
  cylParts encParts Lemma107PlanarInput.enc planarPictureCost

private lemma lpRunMainBC_cropDesc_slots (I : Lemma107PlanarInput) (pt : LpRunCropPtrs) :
    ∃ (D : List ℕ) (_ : D.length = 49),
      D = lpRunCropDesc I pt ∧
      D[35]'(by wr_omega) = (planarCropDet I).Ω_g.length ∧
      D[36]'(by wr_omega) = (planarCropDet I).M_out.F ∧
      D[37]'(by wr_omega) = (planarCropDet I).outerCells.length ∧
      D[39]'(by wr_omega) = (planarCropDet I).S_g.graph.n ∧
      D[40]'(by wr_omega) = (planarCropDet I).S_g.graph.m ∧
      D[44]'(by wr_omega) = (planarCropDet I).P_crop.encode.length ∧
      D[46]'(by wr_omega) = ((planarCropDet I).outerCells.map Cell.ports).flatten.length ∧
      D[47]'(by wr_omega) = ((planarCropDet I).outerCells.map Cell.verts).flatten.length ∧
      D[48]'(by wr_omega) = ((planarCropDet I).outerCells.map Cell.edges).flatten.length := by
  obtain ⟨hL, h35, h36, h37, h39, h40, h44, h46, h47, h48⟩ :=
    lpRunMainBC_list49_slots pt.pOmG pt.pVMask pt.pEMask
      pt.pOutT0 pt.pOutT1 pt.pOutT2 pt.pOutLb
      pt.pOutFace pt.pOutNp pt.pOutPF pt.pOutPO pt.pOutVF pt.pOutVO pt.pOutEF pt.pOutEO
      pt.pSgG pt.pSgSites pt.pR0Verts
      pt.pKeptV pt.pKeptE pt.pBRay pt.pBX0 pt.pBY0 pt.pXsub pt.pYsub
      pt.pPcrop pt.pGdcrop pt.pMCI0
      (planarCropDet I).g (planarCropDet I).x0 (planarCropDet I).xLast
      (planarCropDet I).yFirst (planarCropDet I).yLast
      (planarCropDet I).outer_out (planarCropDet I).hole_out
      (planarCropDet I).Ω_g.length (planarCropDet I).M_out.F
      (planarCropDet I).outerCells.length (planarCropDet I).S_g.graph.encode.length
      (planarCropDet I).S_g.graph.n (planarCropDet I).S_g.graph.m
      (if h : I.c + 1 < I.s then (I.C ⟨I.c + 1, h⟩).verts.length else 0)
      (planarCropDet I).X_sub.length (planarCropDet I).Y_sub.length
      (planarCropDet I).P_crop.encode.length (planarCropDet I).Gd_crop.encode.length
      ((planarCropDet I).outerCells.map Cell.ports).flatten.length
      ((planarCropDet I).outerCells.map Cell.verts).flatten.length
      ((planarCropDet I).outerCells.map Cell.edges).flatten.length
  exact ⟨lpRunCropDesc I pt, hL, rfl, h35, h36, h37, h39, h40, h44, h46, h47, h48⟩

private lemma lpRunMainBC_rectDesc_slots (I : Lemma107PlanarInput) (st : PlanarStripOut)
    (pt : LpRunRectPtrs) :
    let rc2 := planarRectDet I (planarCropDet I) st
    ∃ (D : List ℕ) (_ : D.length = 38),
      D = lpRunRectDesc I st pt ∧
      D[24]'(by wr_omega) = rc2.M_rect.F ∧
      D[26]'(by wr_omega) = rc2.rectCells.length ∧
      D[27]'(by wr_omega) = (rc2.rectCells.map Cell.ports).flatten.length ∧
      D[28]'(by wr_omega) = (rc2.rectCells.map Cell.verts).flatten.length ∧
      D[29]'(by wr_omega) = (rc2.rectCells.map Cell.edges).flatten.length ∧
      D[35]'(by wr_omega) = rc2.inR.length ∧
      D[37]'(by wr_omega) = rc2.inL.length := by
  wr_set cr := planarCropDet I
  wr_set rc2 := planarRectDet I cr st
  obtain ⟨hL, h24, h26, h27, h28, h29, h35, h37⟩ :=
    lpRunMainBC_list38_slots pt.pZl pt.pZMask pt.pSelAll pt.pRailsS
      pt.pRectT0 pt.pRectT1 pt.pRectT2 pt.pRectLb
      pt.pRectFace pt.pRectNp pt.pRectPF pt.pRectPO
      pt.pRectVF pt.pRectVO pt.pRectEF pt.pRectEO
      pt.pRectVMask pt.pRectEMask pt.pInX pt.pInR pt.pInY pt.pInL
      rc2.Zl.length (Transaction.mk rc2.rails_S).encode.length
      rc2.M_rect.F rc2.f_rect rc2.rectCells.length
      (rc2.rectCells.map Cell.ports).flatten.length
      (rc2.rectCells.map Cell.verts).flatten.length
      (rc2.rectCells.map Cell.edges).flatten.length
      rc2.x1 rc2.xR rc2.yR rc2.y1
      rc2.inX.length rc2.inR.length rc2.inY.length rc2.inL.length
  exact ⟨lpRunRectDesc I st pt, hL, rfl, h24, h26, h27, h28, h29, h35, h37⟩

private lemma lpRunMainBC_hitMem_noDebt (outBuf newHp : ℕ) (S : Society)
    (st : PlanarStripOut) (rPtr : ℕ) :
    Assn.NoDebt (lpRunStripHitMem outBuf newHp S st rPtr) := by
  unfold lpRunStripHitMem; dsimp only
  repeat apply Assn.NoDebt.mul
  all_goals
    first
    | exact Assn.noDebt_pointsTo _ _
    | exact Assn.noDebt_list _ _
    | exact Assn.noDebt_block _ _

attribute [local irreducible] lpRunMainRectAlloc lpRunMainRefAlloc
  lpRunRectSpace lpRunRefBandSpace lpRunRectCost lpRunRefBandCost
  lpRunCropTabs lpRunRectTabs lpRunRefBandTabs lpRunStripHitMem
  lpRunCropDesc lpRunRectDesc

/-- `lpRunMainStageB` meets `lpRunMainStageBSpec` with cost `lpRunRectCost I st + 200`. -/
public theorem lpRunMainStageB_meets {w : ℕ} {p : Program} {fn rectP : ℕ}
    (hproc : p.procs[fn]? = some (lpRunMainStageB rectP))
    (hrect : Meets w p rectP ((lpRunRectSpec w).withCost fun x _ => lpRunRectCost x.1 x.2)) :
    Meets w p fn ((lpRunMainStageBSpec w).withCost fun x _ =>
      lpRunRectCost x.1 x.2.1 + 200) := by
  have hrectB := lpRunRect_bound hrect
  clear hrect
  sep_enter ⟨I, st, remB⟩ with hpre hstEx hcropFit hsdFit hmzFit hqFit hobFit hrFit hhpFit
  obtain ⟨cc, srem, hst⟩ := hstEx
  obtain ⟨_, _, _, _, hXle, hYle, hOVle, hOEle⟩ := lpRunMain_strip_out_lens hst
  have hRle0 : st.R_st.encode.length ≤ lpRunStripSpace (fun _ => st.R_st.encode.length) I := by
    have hpos := lpRunMainBC_stripInSz_pos I
    unfold lpRunStripSpace; dsimp only
    have := Nat.le_mul_of_pos_right st.R_st.encode.length (by wr_omega : 0 < lpRunStripInSz I)
    wr_omega
  have hRectSpLe : lpRunRectSpace I st ≤ lpRunMainRectAlloc I st :=
    (lpRunMain_rect_bounds (fun _ => st.R_st.encode.length) hpre hst hRle0).1
  have hstEx' : ∃ (cc : PlanarCropCert I) (rem_1 : ℕ),
      PlanarStripPost (planarStripInput cc (planarCropDet I).Gd_crop (planarCropDet I).mCI0 rem_1) st :=
    ⟨cc, srem, hst⟩
  clear cc srem hst hRle0
  have hDescFit1 : ptCrop0.pDesc + 49 < 2 ^ w := hcropFit.1
  have hob8 : outBuf0 + 8 < 2 ^ w := by
    dsimp only [flatBlockOutSpace] at hobFit; wr_omega
  sep_apply lpRunMainBC_list4_split pStripDesc mzOut0 qOut0 outBuf0 hp2
  sep_apply lpRunMain_crop_split I ptCrop0
  obtain ⟨Dc, hDcL, hDcEq, _, _, _, hDc39, hDc40, hDc44, _, _, _⟩ :=
    lpRunMainBC_cropDesc_slots I ptCrop0
  sep_apply (show Assn.list ptCrop0.pDesc (lpRunCropDesc I ptCrop0) = Assn.list ptCrop0.pDesc Dc by
    rw [hDcEq])
  sep_apply lpRunMain_hit_split outBuf0 hp2 (planarCropDet I).S_g st rPtr0
  sep_apply lpRunMainBC_list8_split outBuf0 st.XQ.length st.YQ.length 1
    (subOrigV (planarCropDet I).S_g.graph.n (markPred st.M_V)).length
    (maskOrigE (planarCropDet I).S_g.graph st.M_E).length rPtr0 st.R_st.encode.length hp2
  have hRectDef := lpRunMainBC_rectAlloc_eq I st
  sep_step; sep_step; sep_step
  sep_step; rw [hDc40]; sep_step
  sep_step; rw [hDc39]; sep_step
  sep_step; rw [hDc44]; sep_step
  sep_step; sep_step
  sep_step; sep_step
  sep_step; sep_step
  sep_step; sep_step
  clear hDc39 hDc40 hDc44
  sep_apply (show Assn.list ptCrop0.pDesc Dc = Assn.list ptCrop0.pDesc (lpRunCropDesc I ptCrop0) by
    rw [hDcEq])
  sep_apply (lpRunMain_crop_split I ptCrop0).symm
  sep_apply (lpRunMainBC_list8_split outBuf0 st.XQ.length st.YQ.length 1
    (subOrigV (planarCropDet I).S_g.graph.n (markPred st.M_V)).length
    (maskOrigE (planarCropDet I).S_g.graph st.M_E).length rPtr0 st.R_st.encode.length hp2).symm
  sep_apply (lpRunMain_hit_split outBuf0 hp2 (planarCropDet I).S_g st rPtr0).symm
  have hspRect : Assn.free hp2 (lpRunMainRectAlloc I st + remB) =
      Assn.free hp2 (lpRunRectSpace I st) *
      Assn.free (hp2 + lpRunRectSpace I st) (lpRunMainRectAlloc I st - lpRunRectSpace I st) *
      Assn.free (hp2 + lpRunMainRectAlloc I st) remB := by
    rw [Assn.free_add']
    conv_lhs =>
      arg 1
      rw [show lpRunMainRectAlloc I st =
        lpRunRectSpace I st + (lpRunMainRectAlloc I st - lpRunRectSpace I st) by wr_omega,
        Assn.free_add']
  sep_apply hspRect
  sep_step from (I, st)
  sep_step
  exact Assn.NoDebt.le_gc (Assn.NoDebt.mul (Assn.noDebt_credits (by wr_omega))
    (Assn.NoDebt.mul (Assn.noDebt_pointsTo _ _)
      (Assn.NoDebt.mul (Assn.noDebt_pointsTo _ _)
        (Assn.NoDebt.mul (Assn.noDebt_pointsTo _ _)
          (Assn.NoDebt.mul (Assn.noDebt_free _ _)
            (Assn.NoDebt.mul (Assn.noDebt_list _ _)
              (Assn.NoDebt.mul (Assn.noDebt_list _ _)
                (lpRunMainBC_hitMem_noDebt _ _ _ _ _))))))))

/-- `lpRunMainStageC` meets `lpRunMainStageCSpec` with cost `lpRunRefBandCost I st + 300`. -/
public theorem lpRunMainStageC_meets {w : ℕ} {p : Program} {fn refP : ℕ}
    (hproc : p.procs[fn]? = some (lpRunMainStageC refP))
    (href : Meets w p refP ((lpRunRefBandSpec w).withCost fun x _ => lpRunRefBandCost x.1 x.2)) :
    Meets w p fn ((lpRunMainStageCSpec w).withCost fun x _ =>
      lpRunRefBandCost x.1 x.2.1 + 300) := by
  have hrefB := lpRunRefBand_bound href
  clear href
  sep_enter ⟨I, st, rem⟩ with hpre hstEx hcropFit hrectDesc hrectFit hrectCard hhpFit
  subst hrectDesc
  obtain ⟨cc, srem, hst⟩ := hstEx
  have hRle0 : st.R_st.encode.length ≤ lpRunStripSpace (fun _ => st.R_st.encode.length) I := by
    have hpos := lpRunMainBC_stripInSz_pos I
    unfold lpRunStripSpace; dsimp only
    have := Nat.le_mul_of_pos_right st.R_st.encode.length (by wr_omega : 0 < lpRunStripInSz I)
    wr_omega
  have hRefSpLe : lpRunRefBandSpace I st ≤ lpRunMainRefAlloc I st :=
    (lpRunMain_ref_bounds (fun _ => st.R_st.encode.length) hpre hst hRle0 hrectCard).1
  have hstEx' : ∃ (cc : PlanarCropCert I) (rem_1 : ℕ),
      PlanarStripPost (planarStripInput cc (planarCropDet I).Gd_crop (planarCropDet I).mCI0 rem_1) st :=
    ⟨cc, srem, hst⟩
  clear cc srem hst hRle0
  have hCropDescFit : ptCrop0.pDesc + 49 < 2 ^ w := hcropFit.1
  have hRectDescFit : ptRect0.pDesc + 38 < 2 ^ w := hrectFit.1
  sep_apply lpRunMain_crop_split I ptCrop0
  obtain ⟨Dc, hDcL, hDcEq, hDc35, hDc36, hDc37, _, _, _, hDc46, hDc47, hDc48⟩ :=
    lpRunMainBC_cropDesc_slots I ptCrop0
  sep_apply (show Assn.list ptCrop0.pDesc (lpRunCropDesc I ptCrop0) = Assn.list ptCrop0.pDesc Dc by
    rw [hDcEq])
  sep_apply lpRunMain_rect_split I st ptRect0
  obtain ⟨Dr, hDrL, hDrEq, hDr24, hDr26, hDr27, hDr28, hDr29, hDr35, hDr37⟩ :=
    lpRunMainBC_rectDesc_slots I st ptRect0
  sep_apply (show Assn.list ptRect0.pDesc (lpRunRectDesc I st ptRect0) = Assn.list ptRect0.pDesc Dr by
    rw [hDrEq])
  have hRefDef := lpRunMainBC_refAlloc_eq I st
  sep_step; rw [hDc35]; sep_step
  sep_step; rw [hDc36]
  sep_step; rw [hDc37]
  sep_step; sep_step
  sep_step; rw [hDr24]
  sep_step; rw [hDr26]
  sep_step; sep_step
  sep_step; rw [hDr35]; sep_step
  sep_step; rw [hDr37]; sep_step; sep_step
  sep_step; rw [hDc46]; sep_step
  sep_step; rw [hDc47]; sep_step
  sep_step; rw [hDc48]; sep_step
  sep_step; rw [hDr27]; sep_step
  sep_step; rw [hDr28]; sep_step
  sep_step; rw [hDr29]; sep_step
  have hAccEq : acc_9 = lpRunMainRefAlloc I st := by wr_omega
  rw [hAccEq]
  sep_step
  clear hRefDef hAccEq hDc35 hDc36 hDc37 hDc46 hDc47 hDc48 hDr24 hDr26 hDr27 hDr28 hDr29 hDr35 hDr37
  sep_apply (show Assn.list ptCrop0.pDesc Dc = Assn.list ptCrop0.pDesc (lpRunCropDesc I ptCrop0) by
    rw [hDcEq])
  sep_apply (lpRunMain_crop_split I ptCrop0).symm
  sep_apply (show Assn.list ptRect0.pDesc Dr = Assn.list ptRect0.pDesc (lpRunRectDesc I st ptRect0) by
    rw [hDrEq])
  sep_apply (lpRunMain_rect_split I st ptRect0).symm
  have hspRef : Assn.free hp3 (lpRunMainRefAlloc I st + rem) =
      Assn.free hp3 (lpRunRefBandSpace I st) *
      Assn.free (hp3 + lpRunRefBandSpace I st) (lpRunMainRefAlloc I st - lpRunRefBandSpace I st) *
      Assn.free (hp3 + lpRunMainRefAlloc I st) rem := by
    rw [Assn.free_add']
    conv_lhs =>
      arg 1
      rw [show lpRunMainRefAlloc I st =
        lpRunRefBandSpace I st + (lpRunMainRefAlloc I st - lpRunRefBandSpace I st) by wr_omega,
        Assn.free_add']
  sep_apply hspRef
  sep_step from (I, st)
  sep_step

end StageBCProof

end MinorDecomp
