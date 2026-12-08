/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoGluePiece2
public import MinorDecomp.Nest.BandAlgoPasteProcs
import MinorDecomp.Nest.BandAlgoGlueMap
import MinorDecomp.Nest.BandAlgoLetterHandleRunSpherePrims
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (e) Handle Near-Side Peel (`BandAlgoLetterHandleRunHostPeelNear`)

Two-call procedure `lhRunHostPeelNear` composing `lcPeelNearMap` and `bandEmitEncodedMap` directly
on the exact top trace `Γ_top` at `pGamTop` from Stage (d). Keeps `pSide`, `pOTN`, `pNT0`, `pNT1`,
`pNLab`, `pBdry`, and `pEnc`, and returns `nearM.F`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Input record for `lhRunHostPeelNear`. -/
structure LhRunHostPeelNearIn where
  A_sph : NodeMap
  Γ_top : List ℕ
  fOut : ℕ
  hfOut : fOut < A_sph.F
  pT0 : ℕ
  pT1 : ℕ
  pT2 : ℕ
  pLab : ℕ
  pGamTop : ℕ
  pSide : ℕ
  pOTN : ℕ
  pNT0 : ℕ
  pNT1 : ℕ
  pNLab : ℕ
  pBdry : ℕ
  pEnc : ℕ
  pScr : ℕ

/-- Output tuple `lcPeelDet x.A_sph (lcFlagsFin x.A_sph x.Γ_top) ⟨x.fOut, x.hfOut⟩`. -/
noncomputable def LhRunHostPeelNearIn.peel (x : LhRunHostPeelNearIn) :
    NodeMap × List ℕ × List ℕ × ℕ :=
  lcPeelDet x.A_sph (lcFlagsFin x.A_sph x.Γ_top) ⟨x.fOut, x.hfOut⟩

/-- Scratch size required by `lhRunHostPeelNear`. -/
def lhRunHostPeelNearScrSize (F gamLen : ℕ) : ℕ :=
  gamLen + 3 * F

/-- Peel `A_sph` along `Γ_top` (at `pGamTop`) with outer seed `fOut` and emit `nearM.encode` at
`pEnc` (2 calls). Keeps `pSide`, `pOTN`, `pNT0`, `pNT1`, `pNLab`, `pBdry`, `pEnc`, and returns
`nearM.F`. -/
wram_def lhRunHostPeelNear (peelNearP emitMapP : ℕ)
    (pT0, pT1, pT2, pLab, F, pGamTop, gamLen, fOut,
     pSide, pOTN, pNT0, pNT1, pNLab, pBdry, pEnc, pScr) {
  pCycA := pScr
  pOnC := pCycA + gamLen
  pKept := pOnC + F
  pNT2 := pKept + F
  F' := peelNearP(pT0, pT1, pT2, pLab, F, pGamTop, gamLen, fOut,
    pOnC, pSide, pCycA, pKept, pOTN, pNT0, pNT1, pNT2, pNLab, pBdry)
  encLen := emitMapP(pNT0, pNT1, pNT2, pNLab, F', pEnc)
  return F'
}

/-- Linear cost of `lhRunHostPeelNear`. -/
def lhRunHostPeelNearCost (x : LhRunHostPeelNearIn) : ℕ :=
  lcPeelNearMapCost x.A_sph.F x.Γ_top.length + 142 * x.A_sph.F + 300

/-- Preconditions for `lhRunHostPeelNear`. -/
def LhRunHostPeelNearIn.Ok (x : LhRunHostPeelNearIn) (w : ℕ) : Prop :=
  let F := x.A_sph.F
  x.A_sph.IsValid ∧ x.A_sph.eulerChar = 2 ∧
  x.A_sph.toMap.IsCycle (lcFlagsFin x.A_sph x.Γ_top) ∧
  (∀ z ∈ x.Γ_top, z < F) ∧
  F + 4 < 2 ^ w ∧
  x.pT0 + F < 2 ^ w ∧ x.pT1 + F < 2 ^ w ∧ x.pT2 + F < 2 ^ w ∧ x.pLab + F < 2 ^ w ∧
  x.pGamTop + x.Γ_top.length < 2 ^ w ∧
  x.pSide + F + F < 2 ^ w ∧ x.pOTN + F < 2 ^ w ∧
  x.pNT0 + F < 2 ^ w ∧ x.pNT1 + F < 2 ^ w ∧ x.pNLab + F < 2 ^ w ∧
  x.pBdry + 1 < 2 ^ w ∧ x.pEnc + (1 + 4 * F) < 2 ^ w ∧
  x.pScr + lhRunHostPeelNearScrSize F x.Γ_top.length < 2 ^ w ∧ 2 < 2 ^ w

/-- Specification of `lhRunHostPeelNear`. -/
def lhRunHostPeelNearSpec (w : ℕ) : Spec LhRunHostPeelNearIn where
  pre := fun x args =>
    let F := x.A_sph.F
    ⌜args = [x.pT0, x.pT1, x.pT2, x.pLab, F, x.pGamTop, x.Γ_top.length, x.fOut,
        x.pSide, x.pOTN, x.pNT0, x.pNT1, x.pNLab, x.pBdry, x.pEnc, x.pScr] ∧ x.Ok w⌝ *
    Assn.list x.pT0 (mapT0Table x.A_sph.toMap) * Assn.list x.pT1 (mapT1Table x.A_sph.toMap) *
    Assn.list x.pT2 (mapT2Table x.A_sph.toMap) * Assn.list x.pLab (nodeMapLabEnc x.A_sph) *
    Assn.list x.pGamTop x.Γ_top *
    Assn.free x.pSide (F + F) * Assn.free x.pOTN F *
    Assn.free x.pNT0 F * Assn.free x.pNT1 F * Assn.free x.pNLab F *
    Assn.free x.pBdry 1 * Assn.free x.pEnc (1 + 4 * F) *
    Assn.free x.pScr (lhRunHostPeelNearScrSize F x.Γ_top.length)
  post := fun x args ret =>
    let F := x.A_sph.F
    let pl := x.peel
    ⌜args = [x.pT0, x.pT1, x.pT2, x.pLab, F, x.pGamTop, x.Γ_top.length, x.fOut,
        x.pSide, x.pOTN, x.pNT0, x.pNT1, x.pNLab, x.pBdry, x.pEnc, x.pScr] ∧
      ret = pl.1.F ∧ pl.1.F ≤ F ∧ pl.1.encode.length = 1 + 4 * pl.1.F⌝ *
    Assn.list x.pT0 (mapT0Table x.A_sph.toMap) * Assn.list x.pT1 (mapT1Table x.A_sph.toMap) *
    Assn.list x.pT2 (mapT2Table x.A_sph.toMap) * Assn.list x.pLab (nodeMapLabEnc x.A_sph) *
    Assn.list x.pGamTop x.Γ_top *
    Assn.list x.pSide pl.2.1 * Assn.block (x.pSide + F) F *
    Assn.list x.pOTN pl.2.2.1 *
    Assn.list x.pNT0 (tab pl.1.F pl.1.t0N) * Assn.block (x.pNT0 + pl.1.F) (F - pl.1.F) *
    Assn.list x.pNT1 (tab pl.1.F pl.1.t1N) * Assn.block (x.pNT1 + pl.1.F) (F - pl.1.F) *
    Assn.list x.pNLab (tab pl.1.F pl.1.labN) * Assn.block (x.pNLab + pl.1.F) (F - pl.1.F) *
    Assn.list x.pBdry [pl.2.2.2] *
    Assn.list x.pEnc pl.1.encode *
    Assn.block (x.pEnc + pl.1.encode.length) (1 + 4 * F - pl.1.encode.length) *
    Assn.block x.pScr (lhRunHostPeelNearScrSize F x.Γ_top.length)

end

private lemma peelNear_F_le (M : NodeMap) (C : List (Fin M.F)) (f : Fin M.F) :
    (lcPeelDet M C f).1.F ≤ M.F := by
  unfold lcPeelDet; dsimp only [concretePeelMap, keptFlagsBySide]
  calc ((List.finRange M.F).filter _).length ≤ (List.finRange M.F).length :=
        List.length_filter_le _ _
    _ = M.F := List.length_finRange

private lemma peelNear_kept_len (M : NodeMap) (C : List (Fin M.F)) (f : Fin M.F) :
    ((keptFlagsBySide M.toMap (lcPeelDet M C f).2.1).map Fin.val).length =
      (lcPeelDet M C f).1.F := by
  simp [lcPeelDet, concretePeelMap]

private lemma peelNear_flags_len (M : NodeMap) (Φ : List ℕ) (hΦ : ∀ z ∈ Φ, z < M.F) :
    (lcFlagsFin M Φ).length = Φ.length := by
  induction Φ with
  | nil => simp [lcFlagsFin]
  | cons a tl ih =>
    simp [lcFlagsFin, hΦ a (by simp)]
    exact fun z hz => hΦ z (by simp [hz])

private lemma peelNear_scr_split (p F gl : ℕ) :
    Assn.free p (lhRunHostPeelNearScrSize F gl) =
    Assn.free p gl * Assn.free (p + gl) F *
    Assn.free (p + gl + F) F * Assn.free (p + gl + F + F) F := by
  have h1 : lhRunHostPeelNearScrSize F gl = gl + (F + (F + F)) := by
    unfold lhRunHostPeelNearScrSize; wr_omega
  rw [h1, lhRunSph_free_peel p gl, lhRunSph_free_peel (p + gl) F,
    lhRunSph_free_peel (p + gl + F) F]
  ac_rfl

private lemma peelNear_scr_merge (p F gl : ℕ) :
    Assn.block p gl * Assn.block (p + gl) F *
    Assn.block (p + gl + F) F * Assn.block (p + gl + F + F) F =
    Assn.block p (lhRunHostPeelNearScrSize F gl) := by
  rw [lhRunSph_block_add_eq rfl, lhRunSph_block_add_eq (by wr_omega),
    lhRunSph_block_add_eq (by wr_omega)]
  congr 1; unfold lhRunHostPeelNearScrSize; wr_omega

private lemma peelNear_scr_bounds {p F gl pEnc plF w : ℕ}
    (hplF : plF ≤ F) (hpScr : p + lhRunHostPeelNearScrSize F gl < 2 ^ w)
    (hpEnc : pEnc + (1 + 4 * F) < 2 ^ w) (hFw : F + 4 < 2 ^ w) :
    p + gl < 2 ^ w ∧ p + gl + F < 2 ^ w ∧ p + gl + F + F < 2 ^ w ∧
    p + gl + F + F + F < 2 ^ w ∧ p + gl + F + F + plF < 2 ^ w ∧
    pEnc + 1 + 4 * plF < 2 ^ w ∧ plF + 4 < 2 ^ w := by
  unfold lhRunHostPeelNearScrSize at hpScr; wr_omega

private lemma peelNear_pair_block {a n F : ℕ} (hle : n ≤ F) :
    Assn.block a n * Assn.block (a + n) (F - n) = Assn.block a F := by
  rw [← Assn.block_add]; congr 1; wr_omega

attribute [local irreducible] lcPeelDet lcFlagsFin

public section

/-- Verification of `lhRunHostPeelNear`. -/
theorem lhRunHostPeelNear_meets {w : ℕ} {p : Program}
    {fn peelNearP emitMapP : ℕ}
    (hp : p.procs[fn]? = some (lhRunHostPeelNear peelNearP emitMapP))
    (hPeel : Meets w p peelNearP ((lcPeelNearMapSpec w).withCost fun s _ =>
      lcPeelNearMapCost s.A_sph.F s.Γ_top.length))
    (hEmit : Meets w p emitMapP ((bandEmitEncodedMapSpec w).withCost fun x _ => 140 * x.1.F + 50)) :
    Meets w p fn ((lhRunHostPeelNearSpec w).withCost fun x _ => lhRunHostPeelNearCost x) := by
  sep_enter x with hOk
  rcases hOk with ⟨hVal, hχ, hCyc, hGt, hFw,
    hpT0, hpT1, hpT2, hpLb, hpGam, hpSi, hpOT, hpN0, hpN1, hpNL, hpBd, hpEn, hpScr, hw2⟩
  wr_set F := x.A_sph.F
  wr_set C := lcFlagsFin x.A_sph x.Γ_top
  wr_set pl := lcPeelDet x.A_sph C ⟨x.fOut, x.hfOut⟩
  have hplF : pl.1.F ≤ F := peelNear_F_le x.A_sph C ⟨x.fOut, x.hfOut⟩
  have hCL : C.length = x.Γ_top.length := peelNear_flags_len x.A_sph x.Γ_top hGt
  have hEncL : pl.1.encode.length = 1 + 4 * pl.1.F := by
    simp [NodeMap.encode, Map.encode]; wr_omega
  obtain ⟨hpOnC, hpKept, hpNT2, hpEnd, hpNT2p, hpEnp, hplFw⟩ :=
    peelNear_scr_bounds hplF hpScr hpEn hFw
  have hpN0p : x.pNT0 + pl.1.F < 2 ^ w := by wr_omega
  have hpN1p : x.pNT1 + pl.1.F < 2 ^ w := by wr_omega
  have hpNLp : x.pNLab + pl.1.F < 2 ^ w := by wr_omega
  have hw1 : 1 < 2 ^ w := by wr_omega
  dsimp only [lhRunHostPeelNearCost]
  sep_apply peelNear_scr_split x.pScr F x.Γ_top.length
  sep_apply (show Assn.free x.pSide (F + F) = Assn.tank x.pSide (F + F + 0) * $ (-((F + F : ℕ) : ℤ)) by
    rw [Nat.add_zero, Assn.tank, mul_assoc, Assn.credits_mul_credits_neg, mul_one])
  sep_apply lhRunSph_free_peel_le x.pEnc (1 + 4 * pl.1.F) (1 + 4 * F) (by wr_omega)
  sep_step; sep_step; sep_step; sep_step
  subst pOnC pNT2
  sep_step from (⟨x.A_sph, x.Γ_top, x.fOut, x.hfOut, 0⟩ : PeelNearInput)
  sep_apply (show Assn.tank (x.pSide + (F + F)) 0 = 1 by simp [Assn.tank, Assn.free])
  sep_apply (show Assn.list x.pNT0 (mapT0Table pl.1.toMap) = Assn.list x.pNT0 (tab pl.1.F pl.1.t0N) by
    rw [mapT0Table_eq_tab])
  sep_apply (show Assn.list x.pNT1 (mapT1Table pl.1.toMap) = Assn.list x.pNT1 (tab pl.1.F pl.1.t1N) by
    rw [mapT1Table_eq_tab])
  sep_apply (show Assn.list (x.pScr + x.Γ_top.length + F + F) (mapT2Table pl.1.toMap) =
      Assn.list (x.pScr + x.Γ_top.length + F + F) (tab pl.1.F pl.1.t2N) by
    rw [mapT2Table_eq_tab])
  sep_apply (show Assn.list x.pNLab (nodeMapLabEnc pl.1) = Assn.list x.pNLab (tab pl.1.F pl.1.labN) from rfl)
  sep_step from (pl.1, pl.1.F)
  sep_apply lhRunSph_free_le_block (x.pNT0 + pl.1.F) (F - pl.1.F)
  sep_apply lhRunSph_free_le_block (x.pNT1 + pl.1.F) (F - pl.1.F)
  sep_apply lhRunSph_free_le_block (x.pNLab + pl.1.F) (F - pl.1.F)
  sep_apply (show Assn.free (x.pEnc + (1 + 4 * pl.1.F)) (1 + 4 * F - (1 + 4 * pl.1.F)) ≤
      Assn.block (x.pEnc + pl.1.encode.length) (1 + 4 * F - pl.1.encode.length) by
    rw [hEncL]; exact lhRunSph_free_le_block _ _)
  sep_apply (Assn.list_le_block (a := x.pScr)
    (l := (alignCycleBySideDet x.A_sph.toMap C pl.2.1).map Fin.val) (n := x.Γ_top.length)
    (by simp [alignCycleBySideDet, hCL]))
  sep_apply (Assn.list_le_block (a := x.pScr + x.Γ_top.length)
    (l := cycleMarkArray x.A_sph.toMap C) (n := F) (by simp [cycleMarkArray, F]))
  sep_apply (Assn.list_le_block (a := x.pScr + x.Γ_top.length + F)
    (l := (keptFlagsBySide x.A_sph.toMap pl.2.1).map Fin.val) (n := pl.1.F) (peelNear_kept_len _ _ _))
  sep_apply lhRunSph_free_le_block (x.pScr + x.Γ_top.length + F + pl.1.F) (F - pl.1.F)
  sep_apply (Assn.list_le_block (a := x.pScr + x.Γ_top.length + F + F)
    (l := tab pl.1.F pl.1.t2N) (n := pl.1.F) (surf_length_tab _ _))
  sep_apply lhRunSph_free_le_block (x.pScr + x.Γ_top.length + F + F + pl.1.F) (F - pl.1.F)
  sep_apply peelNear_pair_block (a := x.pScr + x.Γ_top.length + F) hplF
  sep_apply peelNear_pair_block (a := x.pScr + x.Γ_top.length + F + F) hplF
  sep_apply peelNear_scr_merge x.pScr F x.Γ_top.length
  dsimp only [lhRunHostPeelNearSpec, LhRunHostPeelNearIn.peel, Spec.withCost]
  sep_run

end

end MinorDecomp
