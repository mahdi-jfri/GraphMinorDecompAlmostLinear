/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunMainAux
public import MinorDecomp.Nest.BandAlgoPlanarRunMainCyclesFacts
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Planar Picture Driver — Stage (d) (`BandAlgoPlanarRunMainD`)

Implements and verifies `lpRunMainStageD`, which reads `txLen` from `lpRunRectDesc`, computes
the exact Stage (d) space `lpRunCyclesSpace I st`, invokes `lpRunCycles` at `hp4` via
`lpRunCyclesKeepSpec`, and returns `hp5 = hp4 + lpRunCyclesSpace I st`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Stage (d) wrapper: reads `txLen` from `pRectDesc + 23`, computes `cycSp = lpRunCyclesSpace`,
invokes `cyclesP` at `hp4`, and returns `hp5 = hp4 + cycSp`. -/
wram_def lpRunMainStageD (cyclesP : ℕ)
    (n, r, s, K, gn, gm, E, inPtr, pCropDesc, pRectDesc, pRefDesc, hp4) {
  txLen := mem[pRectDesc + 23]
  nLev := 3 * n + 2
  cap := 3 * E + txLen + 8
  t1 := nLev * cap
  t2 := 6 * (t1 + nLev + 1)
  t3 := nLev * (27 * cap)
  cycSp := 18 + gn + gm + 8 * n + t2 + t3
  hp5 := hp4 + cycSp
  z := cyclesP(n, r, s, K, gn, gm, E, inPtr, pCropDesc, pRectDesc, pRefDesc, hp4)
  return hp5
}

/-- Pointer- and chord-table-preserving specification of `lpRunMainStageD`. -/
noncomputable def lpRunMainStageDSpec (w : ℕ) :
    Spec (Lemma107PlanarInput × PlanarStripOut × ℕ × LpRunCropPtrs × LpRunRectPtrs ×
      LpRunRefBandPtrs × List ℕ × ℕ) where
  pre := fun (I, st, inPtr, ptCrop, ptRect, ptRef, surfCh, rem) args =>
    let cr := planarCropDet I
    let rc2 := planarRectDet I cr st
    let rb := planarRefBandDet cr rc2
    ⨆ (hp4 : ℕ),
      ⌜args = [I.n, I.r, I.s, I.K, I.S.graph.n, I.S.graph.m, I.enc.length, inPtr, ptCrop.pDesc,
          ptRect.pDesc, ptRef.pDesc, hp4] ∧
        I.Pre lemma107PlanarD ∧
        (∃ (cc : PlanarCropCert I) (srem : ℕ),
          PlanarStripPost (planarStripInput cc cr.Gd_crop cr.mCI0 srem) st) ∧
        LpSurfChordOk rb surfCh ∧
        ptCrop.Fits I w ∧ ptRect.Fits I st w ∧ ptRef.Fits I st w ∧
        inPtr + I.enc.length < 2 ^ w ∧
        hp4 + lpRunCyclesSpace I st + rem < 2 ^ w⌝ *
      Assn.list inPtr I.enc *
      lpRunCropTabs I ptCrop *
      lpRunRectTabs I st ptRect *
      lpRunRefBandTabs I st ptRef surfCh *
      Assn.free hp4 (lpRunCyclesSpace I st + rem)
  post := fun (I, st, inPtr, ptCrop, ptRect, ptRef, surfCh, rem) args ret =>
    ⨆ (hp4 : ℕ) (ptCyc : LpRunCyclesPtrs),
      ⌜args = [I.n, I.r, I.s, I.K, I.S.graph.n, I.S.graph.m, I.enc.length, inPtr, ptCrop.pDesc,
          ptRect.pDesc, ptRef.pDesc, hp4] ∧
        ret = hp4 + lpRunCyclesSpace I st ∧
        ptCyc.pDesc = hp4 ∧ ptCyc.Fits I st w⌝ *
      Assn.list inPtr I.enc *
      lpRunCropTabs I ptCrop *
      lpRunRectTabs I st ptRect *
      lpRunRefBandTabs I st ptRef surfCh *
      lpRunCyclesTabs I st ptCyc *
      Assn.free ret rem * Assn.gc

end

section StageDProof

private lemma lpRunMainD_railsS_len (I : Lemma107PlanarInput) (st : PlanarStripOut) :
    (planarRectDet I (planarCropDet I) st).rails_S.length = 8 * I.n := by
  unfold planarRectDet; simp

private lemma lpRunMainD_cycSp_eq (I : Lemma107PlanarInput) (st : PlanarStripOut) :
    let txLen := (Transaction.mk (planarRectDet I (planarCropDet I) st).rails_S).encode.length
    let nLev := 3 * I.n + 2
    let cap := 3 * I.enc.length + txLen + 8
    18 + I.S.graph.n + I.S.graph.m + 8 * I.n +
      6 * (nLev * cap + nLev + 1) + nLev * (27 * cap) =
      lpRunCyclesSpace I st := by
  unfold lpRunCyclesSpace lpRunCyclesCap
  rw [lpRunMainD_railsS_len]
  ring

private lemma lpRunMainD_cycSp_sub_bounds (I : Lemma107PlanarInput) (st : PlanarStripOut) :
    let txLen := (Transaction.mk (planarRectDet I (planarCropDet I) st).rails_S).encode.length
    let nLev := 3 * I.n + 2
    let cap := 3 * I.enc.length + txLen + 8
    nLev ≤ lpRunCyclesSpace I st ∧
    cap ≤ lpRunCyclesSpace I st ∧
    nLev * cap ≤ lpRunCyclesSpace I st ∧
    6 * (nLev * cap + nLev + 1) ≤ lpRunCyclesSpace I st ∧
    27 * cap ≤ lpRunCyclesSpace I st ∧
    nLev * (27 * cap) ≤ lpRunCyclesSpace I st := by
  have heq := lpRunMainD_cycSp_eq I st
  dsimp only at heq ⊢
  wr_set txLen := (Transaction.mk (planarRectDet I (planarCropDet I) st).rails_S).encode.length
  wr_set nLev := 3 * I.n + 2
  wr_set cap := 3 * I.enc.length + txLen + 8
  have hn2 : 2 ≤ nLev := by wr_omega
  have hc1 : cap ≤ nLev * cap := Nat.le_mul_of_pos_left cap (by wr_omega)
  have h27 : 27 * cap ≤ nLev * (27 * cap) := Nat.le_mul_of_pos_left (27 * cap) (by wr_omega)
  wr_omega

private lemma lpRunMainD_list38_slot23
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19
     a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 : ℕ) :
    let L := [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
      a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35,
      a36, a37]
    ∃ (_ : L.length = 38), L[23]'(by wr_omega) = a23 :=
  ⟨rfl, rfl⟩

attribute [local irreducible] planarCropDet planarRectDet planarRefBandDet
  cylParts encParts Lemma107PlanarInput.enc planarPictureCost

private lemma lpRunMainD_rectDesc_slot23 (I : Lemma107PlanarInput) (st : PlanarStripOut)
    (pt : LpRunRectPtrs) :
    ∃ (D : List ℕ) (_ : D.length = 38),
      D = lpRunRectDesc I st pt ∧
      D[23]'(by wr_omega) = (Transaction.mk (planarRectDet I (planarCropDet I) st).rails_S).encode.length := by
  wr_set cr := planarCropDet I
  wr_set rc2 := planarRectDet I cr st
  obtain ⟨hL, h23⟩ :=
    lpRunMainD_list38_slot23 pt.pZl pt.pZMask pt.pSelAll pt.pRailsS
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
  exact ⟨lpRunRectDesc I st pt, hL, rfl, h23⟩

attribute [local irreducible] lpRunCyclesSpace lpRunCyclesCost
  lpRunCropTabs lpRunRectTabs lpRunRefBandTabs lpRunCyclesTabs lpRunRectDesc

/-- `lpRunMainStageD` meets `lpRunMainStageDSpec` with cost `lpRunCyclesCost I st + 400`. -/
public theorem lpRunMainStageD_meets {w : ℕ} {p : Program} {fn cyclesP : ℕ}
    (hproc : p.procs[fn]? = some (lpRunMainStageD cyclesP))
    (hcyc : Meets w p cyclesP ((lpRunCyclesKeepSpec w).withCost fun x _ =>
      lpRunCyclesCost x.1 x.2.1)) :
    Meets w p fn ((lpRunMainStageDSpec w).withCost fun x _ =>
      lpRunCyclesCost x.1 x.2.1 + 400) := by
  sep_enter ⟨I, st, inPtr, ptCrop, ptRect, ptRef, surfCh, rem⟩ with
    hpre hstEx hch hfc hfr hff hin hhp
  obtain ⟨cc, srem, hst⟩ := hstEx
  have hFacts : LpRunCyclesFacts I st surfCh := lpRunCyclesFacts_of_pre hpre hst hch
  clear cc srem hst
  have hRectDescFit : ptRect.pDesc + 38 < 2 ^ w := hfr.1
  have hSpEq := lpRunMainD_cycSp_eq I st
  obtain ⟨hB1, hB2, hB3, hB4, hB5, hB6⟩ := lpRunMainD_cycSp_sub_bounds I st
  sep_apply lpRunMain_rect_split I st ptRect
  obtain ⟨Dr, hDrL, hDrEq, hDr23⟩ := lpRunMainD_rectDesc_slot23 I st ptRect
  sep_apply (show Assn.list ptRect.pDesc (lpRunRectDesc I st ptRect) = Assn.list ptRect.pDesc Dr by
    rw [hDrEq])
  sep_step; rw [hDr23]
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  have hCycSpEq : cycSp = lpRunCyclesSpace I st := by
    rw [hcycSp, ht3, ht2, hcap, hnLev]; exact hSpEq
  rw [hCycSpEq]
  sep_step
  clear hSpEq hB1 hB2 hB3 hB4 hB5 hB6 hDr23 hCycSpEq
  sep_apply (show Assn.list ptRect.pDesc Dr = Assn.list ptRect.pDesc (lpRunRectDesc I st ptRect) by
    rw [hDrEq])
  sep_apply (lpRunMain_rect_split I st ptRect).symm
  sep_apply Assn.free_add' hp4 (lpRunCyclesSpace I st) rem
  sep_step from (I, st, inPtr, ptCrop, ptRect, ptRef, surfCh)
  sep_step

end StageDProof

end MinorDecomp
