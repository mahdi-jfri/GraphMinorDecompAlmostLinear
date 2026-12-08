/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunMainAS
public import MinorDecomp.Nest.BandAlgoPlanarRunMainBC
public import MinorDecomp.Nest.BandAlgoPlanarRunMainD
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Top-Level Planar Picture Driver (`BandAlgoPlanarRunMain`)

Implements and verifies `bandPlanarPictureRun`, the top-level driver for Lemma 10.7
(`lem:band-step`, Section 10). It reads `(s, K, gn, gm)` from `I.enc`, invokes
Stages (a) + 2a (`lpRunMainStageAS`), Stage (b) (`lpRunMainStageB`), Stage (c)
(`lpRunMainStageC`), Stage (d) (`lpRunMainStageD`), Stage (e) (`lpRunSpheresHost`), and Stage (f)
(`lpRunPack`), copies `(outPtr, outLen)` into `(hp, hp + 1)`, and returns `v`.

Reclaiming internal work memory via `bandPlanarPictureRun_reclaim` yields
`bandPlanarPictureRun_meets` (`lemma107PlanarRunSpec`), `bandPlanarPictureRun_meets_stages`
(directly from the seven stage specifications), and `bandPlanarPictureRun_meets_pictureSpec`
(`planarPictureSpec w wallBandStepD (bandPlanarPictureRunC C_crop C_strip C_sh)`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Top-level planar picture driver: reads `(s, K, gn, gm)` from `inPtr`, sequences Stages
(a)+2a, (b), (c), (d), (e), and (f), copies `(outPtr, outLen)` to `(hp, hp + 1)`, and returns
the new heap pointer `v`. -/
wram_def bandPlanarPictureRun
    (stageASP stageBP stageCP stageDP spheresHostP packP : ℕ)
    (pParam, n, c, r, inPtr, encLen, hp) {
  cylOff := mem[inPtr + 1]
  cylPtr := inPtr + cylOff
  h0Off := mem[cylPtr + 1]
  gOff := mem[cylPtr + 2]
  s := mem[cylPtr + h0Off]
  K := mem[cylPtr + h0Off + 1]
  gn := mem[cylPtr + gOff]
  gm := mem[cylPtr + gOff + 1]
  hp2 := stageASP(pParam, n, c, r, inPtr, encLen, hp)
  hp1 := mem[hp]
  hp3 := stageBP(n, gn, gm, hp + 1, hp1, hp2)
  hp4 := stageCP(gn, gm, hp + 1, hp2, hp3)
  hp5 := stageDP(n, r, s, K, gn, gm, encLen, inPtr, hp + 1, hp2, hp3, hp4)
  hp6 := spheresHostP(pParam, n, c, r, inPtr, encLen, hp + 1, hp2, hp3, hp4, hp5)
  v := packP(pParam, n, inPtr, hp + 1, hp2, hp4, hp5, hp6)
  outPtr := mem[hp6]
  outLen := mem[hp6 + 1]
  mem[hp] := outPtr
  mem[hp + 1] := outLen
  return v
}

end

section PlanarMainProof

attribute [local irreducible] planarCropDet planarRectDet planarRefBandDet
  planarCyclesDet planarPictureDet cylParts encParts Lemma107PlanarInput.enc

private lemma lpRunMain_cropDesc_head (I : Lemma107PlanarInput) (pt : LpRunCropPtrs) :
    ∃ (tl : List ℕ), lpRunCropDesc I pt = pt.pOmG :: tl := by
  exact ⟨_, rfl⟩

private lemma lpRunMain_noDebt_cropTail (I : Lemma107PlanarInput) (pt : LpRunCropPtrs) :
    Assn.NoDebt (lpRunMainCropTail I pt) := by
  unfold lpRunMainCropTail; dsimp only
  repeat (first | exact Assn.noDebt_list _ _ | apply Assn.NoDebt.mul)

private lemma lpRunMain_noDebt_rectTabs (I : Lemma107PlanarInput) (st : PlanarStripOut)
    (pt : LpRunRectPtrs) : Assn.NoDebt (lpRunRectTabs I st pt) := by
  unfold lpRunRectTabs; dsimp only
  repeat (first | exact Assn.noDebt_list _ _ | apply Assn.NoDebt.mul)

private lemma lpRunMain_noDebt_refTabs (I : Lemma107PlanarInput) (st : PlanarStripOut)
    (pt : LpRunRefBandPtrs) (surfCh : List ℕ) :
    Assn.NoDebt (lpRunRefBandTabs I st pt surfCh) := by
  unfold lpRunRefBandTabs; dsimp only
  repeat (first | exact Assn.noDebt_list _ _ | apply Assn.NoDebt.mul)

private lemma lpRunMain_noDebt_cycTabs (I : Lemma107PlanarInput) (st : PlanarStripOut)
    (pt : LpRunCyclesPtrs) : Assn.NoDebt (lpRunCyclesTabs I st pt) := by
  unfold lpRunCyclesTabs; dsimp only
  repeat (first | exact Assn.noDebt_list _ _ | apply Assn.NoDebt.mul)

private lemma lpRunMain_noDebt_sphTabs (I : Lemma107PlanarInput) (st : PlanarStripOut)
    (pt : LpRunSpheresPtrs) (ch0 ch1 : List ℕ) :
    Assn.NoDebt (lpRunSpheresTabs I st pt ch0 ch1) := by
  unfold lpRunSpheresTabs lpRunSphTabs; dsimp only
  repeat (first | exact Assn.noDebt_list _ _ | apply Assn.NoDebt.mul)

private lemma lpRunMain_stageAS_space_lt (C_crop : ℕ × ℕ → ℕ) (C_strip : ℕ → ℕ)
    (C_sh : ℕ × ℕ → ℕ) (I : Lemma107PlanarInput) (hpre : I.Pre lemma107PlanarD) :
    1 + planarPictureCost C_crop I + lpRunStripSpace C_strip I + 1 ≤
      planarPictureCost (bandPlanarPictureRunC C_crop C_strip C_sh) I := by
  obtain ⟨_, hStSp, _⟩ := lpRunMain_strip_bounds C_strip I hpre
  unfold planarPictureCost bandPlanarPictureRunC
  dsimp only
  have h1 : (C_crop (I.p, I.n) + C_sh (I.p, I.n) + lpRunMainPackC C_strip (I.p, I.n) +
        (3 * I.n + 2) * (80000000 * C_strip I.p + 350000000) +
        1100000000 * C_strip I.p + 5000000000) * (I.enc.length + 1) =
      C_crop (I.p, I.n) * (I.enc.length + 1) +
      (6 * C_strip I.p + 10) * (I.enc.length + 1) +
      (C_sh (I.p, I.n) + lpRunMainPackC C_strip (I.p, I.n) +
        (3 * I.n + 2) * (80000000 * C_strip I.p + 350000000) +
        1099999994 * C_strip I.p + 4999999990) * (I.enc.length + 1) := by ring
  have hge2 : 2 ≤ (C_sh (I.p, I.n) + lpRunMainPackC C_strip (I.p, I.n) +
        (3 * I.n + 2) * (80000000 * C_strip I.p + 350000000) +
        1099999994 * C_strip I.p + 4999999990) * (I.enc.length + 1) :=
    le_trans (by wr_omega : 2 ≤ 4999999990 * 1) (Nat.mul_le_mul (by wr_omega) (by wr_omega))
  wr_omega

private lemma lpRunMain_stageB_space_le (C_crop : ℕ × ℕ → ℕ) (C_strip : ℕ → ℕ)
    (C_sh : ℕ × ℕ → ℕ) {I : Lemma107PlanarInput} {st : PlanarStripOut}
    {cc : PlanarCropCert I} {srem : ℕ}
    (hpre : I.Pre lemma107PlanarD)
    (hst : PlanarStripPost (planarStripInput cc (planarCropDet I).Gd_crop (planarCropDet I).mCI0 srem) st)
    (hRle : st.R_st.encode.length ≤ lpRunStripSpace C_strip I) :
    1 + planarPictureCost C_crop I + lpRunStripSpace C_strip I + lpRunMainRectAlloc I st ≤
      planarPictureCost (bandPlanarPictureRunC C_crop C_strip C_sh) I := by
  obtain ⟨_, hStSp, _⟩ := lpRunMain_strip_bounds C_strip I hpre
  obtain ⟨_, hRcAl, _⟩ := lpRunMain_rect_bounds C_strip hpre hst hRle
  unfold planarPictureCost bandPlanarPictureRunC
  dsimp only
  have h1 : (C_crop (I.p, I.n) + C_sh (I.p, I.n) + lpRunMainPackC C_strip (I.p, I.n) +
        (3 * I.n + 2) * (80000000 * C_strip I.p + 350000000) +
        1100000000 * C_strip I.p + 5000000000) * (I.enc.length + 1) =
      C_crop (I.p, I.n) * (I.enc.length + 1) +
      (6 * C_strip I.p + 10) * (I.enc.length + 1) +
      (12000 * C_strip I.p + 50004) * (I.enc.length + 1) +
      (C_sh (I.p, I.n) + lpRunMainPackC C_strip (I.p, I.n) +
        (3 * I.n + 2) * (80000000 * C_strip I.p + 350000000) +
        1099987994 * C_strip I.p + 4999949986) * (I.enc.length + 1) := by ring
  have hge1 : 1 ≤ (C_sh (I.p, I.n) + lpRunMainPackC C_strip (I.p, I.n) +
        (3 * I.n + 2) * (80000000 * C_strip I.p + 350000000) +
        1099987994 * C_strip I.p + 4999949986) * (I.enc.length + 1) :=
    le_trans (by wr_omega : 1 ≤ 4999949986 * 1) (Nat.mul_le_mul (by wr_omega) (by wr_omega))
  wr_omega

private lemma lpRunMain_stageC_space_le (C_crop : ℕ × ℕ → ℕ) (C_strip : ℕ → ℕ)
    (C_sh : ℕ × ℕ → ℕ) {I : Lemma107PlanarInput} {st : PlanarStripOut}
    {cc : PlanarCropCert I} {srem : ℕ}
    (hpre : I.Pre lemma107PlanarD)
    (hst : PlanarStripPost (planarStripInput cc (planarCropDet I).Gd_crop (planarCropDet I).mCI0 srem) st)
    (hRle : st.R_st.encode.length ≤ lpRunStripSpace C_strip I)
    (hRectCard : lpRectTabsCard I st ≤ lpRunRectSpace I st) :
    1 + planarPictureCost C_crop I + lpRunStripSpace C_strip I +
      lpRunMainRectAlloc I st + lpRunMainRefAlloc I st ≤
      planarPictureCost (bandPlanarPictureRunC C_crop C_strip C_sh) I := by
  obtain ⟨_, hStSp, _⟩ := lpRunMain_strip_bounds C_strip I hpre
  obtain ⟨_, hRcAl, _⟩ := lpRunMain_rect_bounds C_strip hpre hst hRle
  obtain ⟨_, hRfAl, _⟩ := lpRunMain_ref_bounds C_strip hpre hst hRle hRectCard
  unfold planarPictureCost bandPlanarPictureRunC
  dsimp only
  have h1 : (C_crop (I.p, I.n) + C_sh (I.p, I.n) + lpRunMainPackC C_strip (I.p, I.n) +
        (3 * I.n + 2) * (80000000 * C_strip I.p + 350000000) +
        1100000000 * C_strip I.p + 5000000000) * (I.enc.length + 1) =
      C_crop (I.p, I.n) * (I.enc.length + 1) +
      (6 * C_strip I.p + 10) * (I.enc.length + 1) +
      (12000 * C_strip I.p + 50004) * (I.enc.length + 1) +
      (3960000 * C_strip I.p + 16502100) * (I.enc.length + 1) +
      (C_sh (I.p, I.n) + lpRunMainPackC C_strip (I.p, I.n) +
        (3 * I.n + 2) * (80000000 * C_strip I.p + 350000000) +
        1096027994 * C_strip I.p + 4983447886) * (I.enc.length + 1) := by ring
  have hge1 : 1 ≤ (C_sh (I.p, I.n) + lpRunMainPackC C_strip (I.p, I.n) +
        (3 * I.n + 2) * (80000000 * C_strip I.p + 350000000) +
        1096027994 * C_strip I.p + 4983447886) * (I.enc.length + 1) :=
    le_trans (by wr_omega : 1 ≤ 4983447886 * 1) (Nat.mul_le_mul (by wr_omega) (by wr_omega))
  wr_omega

private lemma lpRunMain_rectAlloc_ge38 (I : Lemma107PlanarInput) (st : PlanarStripOut) :
    38 ≤ lpRunMainRectAlloc I st := by
  unfold lpRunMainRectAlloc; wr_omega

private lemma lpRunMain_enc_slots (I : Lemma107PlanarInput) :
    let cylPs := cylParts I.T I.hR I.arcChoice I.hN I.P
    let cylOff := partStart I.parts 0
    let h0Off := partStart cylPs 0
    let gOff := partStart cylPs 1
    ∃ (h1 : 1 < I.enc.length) (hc1 : cylOff + 1 < I.enc.length) (hc2 : cylOff + 2 < I.enc.length)
      (hh0 : cylOff + h0Off < I.enc.length) (hh1 : cylOff + h0Off + 1 < I.enc.length)
      (hg0 : cylOff + gOff < I.enc.length) (hg1 : cylOff + gOff + 1 < I.enc.length),
      I.enc[1]'h1 = cylOff ∧
      I.enc[cylOff + 1]'hc1 = h0Off ∧
      I.enc[cylOff + 2]'hc2 = gOff ∧
      I.enc[cylOff + h0Off]'hh0 = I.s ∧
      I.enc[cylOff + h0Off + 1]'hh1 = I.K ∧
      I.enc[cylOff + gOff]'hg0 = I.S.graph.n ∧
      I.enc[cylOff + gOff + 1]'hg1 = I.S.graph.m := by
  obtain ⟨h1, hg1, hc2, hgc1, hgc2, hh1, hgh0, hgh1, hg1', hgg0, hgg1⟩ := lpRunMain_enc_reads I
  refine ⟨h1, by wr_omega, hc2, by wr_omega, hh1, by wr_omega, hg1', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← List.getD_eq_getElem I.enc 0 h1]; exact hg1
  · rw [← List.getD_eq_getElem I.enc 0 (by wr_omega)]; exact hgc1
  · rw [← List.getD_eq_getElem I.enc 0 hc2]; exact hgc2
  · rw [← List.getD_eq_getElem I.enc 0 (by wr_omega)]; exact hgh0
  · rw [← List.getD_eq_getElem I.enc 0 hh1]; exact hgh1
  · rw [← List.getD_eq_getElem I.enc 0 (by wr_omega)]; exact hgg0
  · rw [← List.getD_eq_getElem I.enc 0 hg1']; exact hgg1

attribute [local irreducible] planarPictureCost
  lpRunMainRectAlloc lpRunMainRefAlloc lpRunStripSpace lpRunStripCost
  lpRunRectSpace lpRunRectCost lpRunRefBandSpace lpRunRefBandCost
  lpRunCyclesSpace lpRunCyclesCost lpRunPackMainSpace lpRunPackMainCost
  lpRunCropTabs lpRunRectTabs lpRunRefBandTabs lpRunCyclesTabs lpRunSpheresTabs
  lpRunStripHitMem lpRunCropDesc

/-- `bandPlanarPictureRun` meets `lemma107PlanarRunGcSpec` (before memory reclamation) from the
six stage-driver specs. -/
public theorem bandPlanarPictureRun_meets_gc {w : ℕ} {p : Program}
    {fn stageASP stageBP stageCP stageDP spheresHostP packP : ℕ}
    {C_crop : ℕ × ℕ → ℕ} {C_strip : ℕ → ℕ} {C_sh : ℕ × ℕ → ℕ}
    (hproc : p.procs[fn]? = some
      (bandPlanarPictureRun stageASP stageBP stageCP stageDP spheresHostP packP))
    (hAS : Meets w p stageASP ((lpRunMainStageASSpec w C_crop C_strip).withCost fun x _ =>
      planarPictureCost C_crop x.1 + lpRunStripCost C_strip x.1 + 400))
    (hB : Meets w p stageBP ((lpRunMainStageBSpec w).withCost fun x _ =>
      lpRunRectCost x.1 x.2.1 + 200))
    (hC : Meets w p stageCP ((lpRunMainStageCSpec w).withCost fun x _ =>
      lpRunRefBandCost x.1 x.2.1 + 300))
    (hD : Meets w p stageDP ((lpRunMainStageDSpec w).withCost fun x _ =>
      lpRunCyclesCost x.1 x.2.1 + 400))
    (hSH : Meets w p spheresHostP ((lpRunMainSpheresHostSpec w C_sh C_strip).withCost fun x _ =>
      planarPictureCost C_sh x.1))
    (hPack : Meets w p packP ((lpRunMainPackSpec w).withCost fun x _ =>
      lpRunPackMainCost x.1 x.2.1)) :
    Meets w p fn (lemma107PlanarRunGcSpec w (bandPlanarPictureRunC C_crop C_strip C_sh)) := by
  sep_enter ⟨I, rem⟩ with hpre hin hhp
  wr_set tot := planarPictureCost (bandPlanarPictureRunC C_crop C_strip C_sh) I
  have hpreL : I.Pre lemma107PlanarD := hpre
  obtain ⟨h1, hc1, hc2, hh0, hh1, hg0, hg1, he1, hec1, hec2, heh0, heh1, heg0, heg1⟩ :=
    lpRunMain_enc_slots I
  -- Read cylOff, cylPtr, h0Off, gOff, s, K, gn, gm from I.enc
  sep_step; rw [he1] at hcylOff; subst hcylOff
  sep_step; subst hcylPtr
  sep_step; rw [hec1] at hh0Off; subst hh0Off
  sep_step; rw [hec2] at hgOff; subst hgOff
  sep_step; rw [heh0] at hs; subst hs
  sep_step; rw [heh1] at hK; subst hK
  sep_step; rw [heg0] at hgn; subst hgn
  sep_step; rw [heg1] at hgm; subst hgm
  clear h1 hc1 hc2 hh0 hh1 hg0 hg1 he1 hec1 hec2 heh0 heh1 heg0 heg1
  -- Stage (a) + Stage 2a
  have hASSp := lpRunMain_stageAS_space_lt C_crop C_strip C_sh I hpreL
  wr_set remAS := (tot - (1 + planarPictureCost C_crop I + lpRunStripSpace C_strip I)) + rem
  have hFreeAS : Assn.free hp (tot + rem) =
      Assn.free hp (1 + planarPictureCost C_crop I + lpRunStripSpace C_strip I + remAS) := by
    congr 1; wr_omega
  sep_apply hFreeAS
  sep_step from (I, inPtr, remAS) with
    hcropDesc hcropFit hhp1Ge hhp1Le hhp2Ge hhp2Le hmzEq hqEq hobEq hmzFit hqFit hobFit hrFit hRle hstEx
  obtain ⟨cc, hst⟩ := hstEx
  have hstEx2 : ∃ (cc : PlanarCropCert I) (srem : ℕ),
      PlanarStripPost (planarStripInput cc (planarCropDet I).Gd_crop (planarCropDet I).mCI0 srem) st :=
    ⟨cc, remAS, hst⟩
  -- Load hp1 := mem[hp]
  sep_step
  -- Stage (b)
  have hBSp := lpRunMain_stageB_space_le C_crop C_strip C_sh hpreL hst hRle
  wr_set remB := remAS - lpRunMainRectAlloc I st
  have hFreeB : Assn.free hp2 remAS = Assn.free hp2 (lpRunMainRectAlloc I st + remB) := by
    congr 1; wr_omega
  sep_apply hFreeB
  sep_step from (I, st, remB) with hhp3Eq hcropFitB hrectDescB hrectFitB hRectCard
  -- Stage (c)
  have hCSp := lpRunMain_stageC_space_le C_crop C_strip C_sh hpreL hst hRle hRectCard
  wr_set remC := remB - lpRunMainRefAlloc I st
  have hFreeC : Assn.free hp3 remB = Assn.free hp3 (lpRunMainRefAlloc I st + remC) := by
    congr 1; wr_omega
  sep_apply hFreeC
  sep_step from (I, st, remC) with hhp4Eq hcropFitC hrectDescC hrectFitC hrefDescC hrefFitC hchOk hRefCard
  -- Now we have both hRectCard and hRefCard: invoke lpRunMain_total_bounds!
  obtain ⟨hTotSp, hTotCo⟩ := lpRunMain_total_bounds C_crop C_strip C_sh hpreL hst hRle hRectCard hRefCard
  clear cc hst
  -- Stage (d)
  wr_set remD := remC - lpRunCyclesSpace I st
  have hFreeD : Assn.free hp4 remC = Assn.free hp4 (lpRunCyclesSpace I st + remD) := by
    congr 1; wr_omega
  sep_apply hFreeD
  sep_step from (I, st, inPtr, ptCrop_2, ptRect_1, ptRef, surfCh, remD) with hhp5Eq hcycDesc hcycFit
  -- Stage (e)
  wr_set remSH := remD - planarPictureCost C_sh I
  have hFreeSH : Assn.free hp5 remD = Assn.free hp5 (planarPictureCost C_sh I + remSH) := by
    congr 1; wr_omega
  sep_apply hFreeSH
  sep_step from (I, st, inPtr, ptCrop_2, ptRect_1, ptRef, ptCyc, surfCh, remSH) with
    hsphDesc hsphFit hch0Ok hch1Ok hhp6Ge hhp6Le
  -- Stage (f)
  have hFreePack : Assn.free newHp remSH =
      Assn.free newHp (lpRunPackMainSpace I st + rem) *
      Assn.free (newHp + (lpRunPackMainSpace I st + rem))
        (remSH - (lpRunPackMainSpace I st + rem)) := by
    rw [← Assn.free_add']
    congr 1; wr_omega
  sep_apply hFreePack
  sep_step from (I, st, inPtr, ptCrop_2, ptRect_1, ptCyc, ptSph, ch0, ch1, rem) with
    _ _ _ _ houtGe houtLe hvLe houtEq
  -- Read outPtr and outLen, expose hp + 1 from lpRunCropTabs, write mem[hp] and mem[hp + 1]
  have hge38 := lpRunMain_rectAlloc_ge38 I st
  sep_step; sep_step
  sep_apply lpRunMain_crop_split I ptCrop_2
  obtain ⟨cTl, hcTl⟩ := lpRunMain_cropDesc_head I ptCrop_2
  sep_apply (show Assn.list ptCrop_2.pDesc (lpRunCropDesc I ptCrop_2) =
      (hp + 1 ↦ ptCrop_2.pOmG) * Assn.list (hp + 1 + 1) cTl by
    rw [hcTl, Assn.list_cons, ‹hp + 1 = ptCrop_2.pDesc›])
  sep_step
  sep_step
  -- Return v and match lemma107PlanarRunGcSpec
  sep_step
  refine le_trans ?_ (Assn.mul_le_mul_of_le
    (Assn.mul_le_mul_of_le (le_iSup_of_le (LpRunOutWitness.mk inPtr hp outPtr out) le_rfl) le_rfl)
    le_rfl)
  refine le_trans ?_ (Assn.le_mul_gc _)
  dsimp only [lpRunPostCore]
  have hPost : lemma107PlanarRunPost I out := ⟨st, hstEx2, houtEq⟩
  have hList2 : (hp ↦ outPtr) * (hp + 1 ↦ out.length) = Assn.list hp [outPtr, out.length] := by
    simp [Assn.list, mul_one]
  have hCond : True ∧
      hp + 2 ≤ outPtr ∧ outPtr + out.length ≤ v ∧ v ≤ hp + tot ∧
      lemma107PlanarRunPost I out :=
    ⟨trivial, by wr_omega, houtLe, by wr_omega, hPost⟩
  simp only [List.prod_cons, List.prod_nil, mul_one]
  let R : Assn :=
    $ (↑tot - 51 - ↑(planarPictureCost C_crop I + lpRunStripCost C_strip I + 400) - 13 -
        ↑(lpRunRectCost I st + 200) - 10 - ↑(lpRunRefBandCost I st + 300) - 9 -
        ↑(lpRunCyclesCost I st + 400) - 16 - ↑(planarPictureCost C_sh I) - 15 -
        ↑(lpRunPackMainCost I st) - 34) *
    Assn.block (qOut + st.Q_orig.encode.length)
      ((planarCropDet I).P_crop.encode.length - st.Q_orig.encode.length) *
    (hp1 ↦ mzOut_1) *
    lpRunRefBandTabs I st ptRef surfCh *
    Assn.free (newHp + (lpRunPackMainSpace I st + rem)) (remSH - (lpRunPackMainSpace I st + rem)) *
    Assn.list (hp + 1 + 1) cTl *
    lpRunMainCropTail I ptCrop_2 *
    lpRunRectTabs I st ptRect_1 *
    lpRunCyclesTabs I st ptCyc *
    lpRunSpheresTabs I st ptSph ch0 ch1 *
    (newHp ↦ outPtr) *
    (newHp + 1 ↦ out.length) *
    Assn.block (newHp + 2) (outPtr - (newHp + 2)) *
    Assn.block (outPtr + out.length) (v - (outPtr + out.length))
  calc _ = (Assn.list inPtr I.enc * ((hp ↦ outPtr) * (hp + 1 ↦ out.length)) *
            Assn.list outPtr out * Assn.free v rem) * R := by
        dsimp only [R]; ac_rfl
    _ ≤ _ := Assn.mul_le_mul_of_le ?_ (Assn.NoDebt.le_gc ?_)
  · rw [hList2]
    exact le_trans (Assn.le_pure_mul hCond le_rfl) (le_of_eq (by ac_rfl))
  · dsimp only [R]
    repeat
      (first
        | exact Assn.noDebt_credits (by wr_omega)
        | exact Assn.noDebt_pointsTo _ _
        | exact Assn.noDebt_list _ _
        | exact Assn.noDebt_block _ _
        | exact lpRunMain_noDebt_cropTail _ _
        | exact lpRunMain_noDebt_rectTabs _ _ _
        | exact lpRunMain_noDebt_refTabs _ _ _ _
        | exact lpRunMain_noDebt_cycTabs _ _ _
        | exact lpRunMain_noDebt_sphTabs _ _ _ _ _
        | apply Assn.NoDebt.mul)

/-- `bandPlanarPictureRun` meets `lemma107PlanarRunSpec` (with all internal work memory reclaimed
into the two `Assn.block`s around `outPtr`). -/
public theorem bandPlanarPictureRun_meets {w : ℕ} {p : Program}
    {fn stageASP stageBP stageCP stageDP spheresHostP packP : ℕ}
    {C_crop : ℕ × ℕ → ℕ} {C_strip : ℕ → ℕ} {C_sh : ℕ × ℕ → ℕ}
    (hproc : p.procs[fn]? = some
      (bandPlanarPictureRun stageASP stageBP stageCP stageDP spheresHostP packP))
    (hAS : Meets w p stageASP ((lpRunMainStageASSpec w C_crop C_strip).withCost fun x _ =>
      planarPictureCost C_crop x.1 + lpRunStripCost C_strip x.1 + 400))
    (hB : Meets w p stageBP ((lpRunMainStageBSpec w).withCost fun x _ =>
      lpRunRectCost x.1 x.2.1 + 200))
    (hC : Meets w p stageCP ((lpRunMainStageCSpec w).withCost fun x _ =>
      lpRunRefBandCost x.1 x.2.1 + 300))
    (hD : Meets w p stageDP ((lpRunMainStageDSpec w).withCost fun x _ =>
      lpRunCyclesCost x.1 x.2.1 + 400))
    (hSH : Meets w p spheresHostP ((lpRunMainSpheresHostSpec w C_sh C_strip).withCost fun x _ =>
      planarPictureCost C_sh x.1))
    (hPack : Meets w p packP ((lpRunMainPackSpec w).withCost fun x _ =>
      lpRunPackMainCost x.1 x.2.1)) :
    Meets w p fn (lemma107PlanarRunSpec w (bandPlanarPictureRunC C_crop C_strip C_sh)) :=
  bandPlanarPictureRun_reclaim (bandPlanarPictureRun_meets_gc hproc hAS hB hC hD hSH hPack)

/-- `bandPlanarPictureRun` meets `lemma107PlanarRunSpec` directly from the seven stage
specifications (Stages (a), 2a, (b), (c), (d), (e), (f)). -/
public theorem bandPlanarPictureRun_meets_stages {w : ℕ} {p : Program}
    {fn stageASP stageBP stageCP stageDP cropP stripP rectP refP cyclesP spheresHostP packP : ℕ}
    {C_crop : ℕ × ℕ → ℕ} {C_strip : ℕ → ℕ} {C_sh : ℕ × ℕ → ℕ}
    (hproc : p.procs[fn]? = some
      (bandPlanarPictureRun stageASP stageBP stageCP stageDP spheresHostP packP))
    (hprocAS : p.procs[stageASP]? = some (lpRunMainStageAS cropP stripP))
    (hprocB : p.procs[stageBP]? = some (lpRunMainStageB rectP))
    (hprocC : p.procs[stageCP]? = some (lpRunMainStageC refP))
    (hprocD : p.procs[stageDP]? = some (lpRunMainStageD cyclesP))
    (hcrop : Meets w p cropP ((lpRunMainCropSpec w C_crop).withCost fun x _ =>
      planarPictureCost C_crop x.1))
    (hstrip : Meets w p stripP ((lpRunStripSpec w C_strip).withCost fun x _ =>
      lpRunStripCost C_strip x.1))
    (hrect : Meets w p rectP ((lpRunRectSpec w).withCost fun x _ => lpRunRectCost x.1 x.2))
    (href : Meets w p refP ((lpRunRefBandSpec w).withCost fun x _ => lpRunRefBandCost x.1 x.2))
    (hcyc : Meets w p cyclesP ((lpRunCyclesKeepSpec w).withCost fun x _ =>
      lpRunCyclesCost x.1 x.2.1))
    (hSH : Meets w p spheresHostP ((lpRunMainSpheresHostSpec w C_sh C_strip).withCost fun x _ =>
      planarPictureCost C_sh x.1))
    (hPack : Meets w p packP ((lpRunMainPackSpec w).withCost fun x _ =>
      lpRunPackMainCost x.1 x.2.1)) :
    Meets w p fn (lemma107PlanarRunSpec w (bandPlanarPictureRunC C_crop C_strip C_sh)) :=
  bandPlanarPictureRun_meets hproc
    (lpRunMainStageAS_meets hprocAS hcrop hstrip)
    (lpRunMainStageB_meets hprocB hrect)
    (lpRunMainStageC_meets hprocC href)
    (lpRunMainStageD_meets hprocD hcyc)
    hSH hPack

/-- `bandPlanarPictureRun` meets `planarPictureSpec w wallBandStepD` directly from the seven
stage specifications. -/
public theorem bandPlanarPictureRun_meets_pictureSpec {w : ℕ} {p : Program}
    {fn stageASP stageBP stageCP stageDP cropP stripP rectP refP cyclesP spheresHostP packP : ℕ}
    {C_crop : ℕ × ℕ → ℕ} {C_strip : ℕ → ℕ} {C_sh : ℕ × ℕ → ℕ}
    (hproc : p.procs[fn]? = some
      (bandPlanarPictureRun stageASP stageBP stageCP stageDP spheresHostP packP))
    (hprocAS : p.procs[stageASP]? = some (lpRunMainStageAS cropP stripP))
    (hprocB : p.procs[stageBP]? = some (lpRunMainStageB rectP))
    (hprocC : p.procs[stageCP]? = some (lpRunMainStageC refP))
    (hprocD : p.procs[stageDP]? = some (lpRunMainStageD cyclesP))
    (hcrop : Meets w p cropP ((lpRunMainCropSpec w C_crop).withCost fun x _ =>
      planarPictureCost C_crop x.1))
    (hstrip : Meets w p stripP ((lpRunStripSpec w C_strip).withCost fun x _ =>
      lpRunStripCost C_strip x.1))
    (hrect : Meets w p rectP ((lpRunRectSpec w).withCost fun x _ => lpRunRectCost x.1 x.2))
    (href : Meets w p refP ((lpRunRefBandSpec w).withCost fun x _ => lpRunRefBandCost x.1 x.2))
    (hcyc : Meets w p cyclesP ((lpRunCyclesKeepSpec w).withCost fun x _ =>
      lpRunCyclesCost x.1 x.2.1))
    (hSH : Meets w p spheresHostP ((lpRunMainSpheresHostSpec w C_sh C_strip).withCost fun x _ =>
      planarPictureCost C_sh x.1))
    (hPack : Meets w p packP ((lpRunMainPackSpec w).withCost fun x _ =>
      lpRunPackMainCost x.1 x.2.1)) :
    Meets w p fn
      (planarPictureSpec w wallBandStepD (bandPlanarPictureRunC C_crop C_strip C_sh)) :=
  lemma107PlanarRun_meets_pictureSpec
    (bandPlanarPictureRun_meets_stages hproc hprocAS hprocB hprocC hprocD
      hcrop hstrip hrect href hcyc hSH hPack)

end PlanarMainProof

end MinorDecomp
