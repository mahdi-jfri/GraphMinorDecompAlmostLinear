/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoGlueHandle2Far
public import MinorDecomp.Nest.BandAlgoGluePiece
public import MinorDecomp.Nest.BandAlgoPasteProcs
import MinorDecomp.Nest.BandAlgoGlueMap
import MinorDecomp.Nest.BandAlgoLetterHandleRunSpherePrims
import WordRAM.Sep.Tactic
import WordRAM.Syntax

/-!
# Stage (e) Handle Far-Side Peel (`BandAlgoLetterHandleRunHostPeelFar`)

Three-call procedure `lhRunHostPeelFar` composing `lhFarCycleProc`, `lcPeelCycle`, and
`bandEmitEncodedMap`. Handles both the 4-chord annulus far peel (`farA`) and the two 2-chord
rectangle far peels (`farR 0`, `farR 1`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Input record for `lhRunHostPeelFar`. -/
structure LhRunHostPeelFarIn where
  M : NodeMap
  f : Fin M.F
  len : ℕ
  chs : List (ℕ × ℕ × List ℕ)
  capCyc : ℕ
  pT0 : ℕ
  pT1 : ℕ
  pT2 : ℕ
  pLab : ℕ
  pI1 : ℕ
  pI2 : ℕ
  pPhiF : ℕ
  pPhiO : ℕ
  pSide : ℕ
  pOTN : ℕ
  pNT0 : ℕ
  pNT1 : ℕ
  pBdry : ℕ
  pEnc : ℕ
  pScr : ℕ

/-- Output tuple `lcPeelDet x.M tc.1 tc.2` for `tc = lhFarCycleDet x.M x.f x.len x.chs`. -/
noncomputable def LhRunHostPeelFarIn.peel (x : LhRunHostPeelFarIn) :
    NodeMap × List ℕ × List ℕ × ℕ :=
  let tc := lhFarCycleDet x.M x.f x.len x.chs
  lcPeelDet x.M tc.1 tc.2

/-- Scratch size required by `lhRunHostPeelFar`. -/
def lhRunHostPeelFarScrSize (F capCyc : ℕ) : ℕ :=
  2 + 2 * capCyc + 4 * F

/-- Build the `k`-chord far cycle via `lhFarCycleProc`, peel it via `lcPeelCycle`, and emit
`pl.1.encode` at `pEnc` via `bandEmitEncodedMap` (3 calls). Keeps `pSide`, `pOTN`, `pNT0`,
`pNT1`, `pBdry`, and `pEnc`, and returns `pl.1.F`. -/
wram_def lhRunHostPeelFar (farCycleP peelCycleP emitMapP : ℕ)
    (pT0, pT1, pT2, pLab, F, f, len, k, pI1, pI2, pPhiF, pPhiO,
     pSide, pOTN, pNT0, pNT1, pBdry, pEnc, pScr, capCyc) {
  pMeta := pScr
  pCyc := pScr + 2
  pCycA := pCyc + capCyc
  pOnC := pCycA + capCyc
  pKept := pOnC + F
  pNT2 := pKept + F
  pNLab := pNT2 + F
  cycLen := farCycleP(pT0, pT1, pT2, f, len, k, pI1, pI2, pPhiF, pPhiO, pCyc, pMeta)
  fSide := mem[pMeta + 1]
  F' := peelCycleP(pT0, pT1, pT2, pLab, F, pCyc, cycLen, fSide,
    pOnC, pSide, pCycA, pKept, pOTN, pNT0, pNT1, pNT2, pNLab, pBdry)
  encLen := emitMapP(pNT0, pNT1, pNT2, pNLab, F', pEnc)
  return F'
}

/-- Linear cost of `lhRunHostPeelFar`. -/
def lhRunHostPeelFarCost (x : LhRunHostPeelFarIn) : ℕ :=
  let tc := lhFarCycleDet x.M x.f x.len x.chs
  lhFarCycleProcCost ⟨x.M, x.M.F, x.f, x.len, x.chs, x.capCyc⟩ +
    lcPeelCycleCost x.M.F tc.1.length + 142 * x.M.F + 400

/-- Preconditions for `lhRunHostPeelFar`. -/
def LhRunHostPeelFarIn.Ok (x : LhRunHostPeelFarIn) (w : ℕ) : Prop :=
  let F := x.M.F
  let k := x.chs.length
  let phis := x.chs.map (·.2.2)
  let tc := lhFarCycleDet x.M x.f x.len x.chs
  x.M.IsValid ∧ x.M.eulerChar = 2 ∧ x.M.toMap.IsCycle tc.1 ∧
  0 < k ∧
  (∀ c ∈ x.chs, c.1 < x.len ∧ c.2.1 < x.len ∧ ∀ z ∈ c.2.2, z < F) ∧
  tc.1.length ≤ x.capCyc ∧
  2 * x.len < 2 ^ w ∧ F + 4 < 2 ^ w ∧
  x.pT0 + F < 2 ^ w ∧ x.pT1 + F < 2 ^ w ∧ x.pT2 + F < 2 ^ w ∧ x.pLab + F < 2 ^ w ∧
  x.pI1 + k < 2 ^ w ∧ x.pI2 + k < 2 ^ w ∧
  x.pPhiF + phis.flatten.length < 2 ^ w ∧ x.pPhiO + k + 1 < 2 ^ w ∧
  x.pSide + F + F < 2 ^ w ∧ x.pOTN + F < 2 ^ w ∧
  x.pNT0 + F < 2 ^ w ∧ x.pNT1 + F < 2 ^ w ∧ x.pBdry + 1 < 2 ^ w ∧
  x.pEnc + (1 + 4 * F) < 2 ^ w ∧
  x.pScr + lhRunHostPeelFarScrSize F x.capCyc < 2 ^ w ∧ 2 < 2 ^ w

/-- Specification of `lhRunHostPeelFar`. -/
def lhRunHostPeelFarSpec (w : ℕ) : Spec LhRunHostPeelFarIn where
  pre := fun x args =>
    let F := x.M.F
    let k := x.chs.length
    let i1s := x.chs.map (·.1)
    let i2s := x.chs.map (·.2.1)
    let phis := x.chs.map (·.2.2)
    ⌜args = [x.pT0, x.pT1, x.pT2, x.pLab, F, x.f.1, x.len, k,
        x.pI1, x.pI2, x.pPhiF, x.pPhiO,
        x.pSide, x.pOTN, x.pNT0, x.pNT1, x.pBdry, x.pEnc, x.pScr, x.capCyc] ∧ x.Ok w⌝ *
    Assn.list x.pT0 (mapT0Table x.M.toMap) * Assn.list x.pT1 (mapT1Table x.M.toMap) *
    Assn.list x.pT2 (mapT2Table x.M.toMap) * Assn.list x.pLab (nodeMapLabEnc x.M) *
    Assn.list x.pI1 i1s * Assn.list x.pI2 i2s *
    Assn.list x.pPhiF phis.flatten * Assn.list x.pPhiO (csrListOffs phis) *
    Assn.free x.pSide (F + F) * Assn.free x.pOTN F *
    Assn.free x.pNT0 F * Assn.free x.pNT1 F * Assn.free x.pBdry 1 *
    Assn.free x.pEnc (1 + 4 * F) * Assn.free x.pScr (lhRunHostPeelFarScrSize F x.capCyc)
  post := fun x args ret =>
    let F := x.M.F
    let k := x.chs.length
    let i1s := x.chs.map (·.1)
    let i2s := x.chs.map (·.2.1)
    let phis := x.chs.map (·.2.2)
    let pl := x.peel
    ⌜args = [x.pT0, x.pT1, x.pT2, x.pLab, F, x.f.1, x.len, k,
        x.pI1, x.pI2, x.pPhiF, x.pPhiO,
        x.pSide, x.pOTN, x.pNT0, x.pNT1, x.pBdry, x.pEnc, x.pScr, x.capCyc] ∧
      ret = pl.1.F ∧ pl.1.F ≤ F ∧ pl.1.encode.length = 1 + 4 * pl.1.F⌝ *
    Assn.list x.pT0 (mapT0Table x.M.toMap) * Assn.list x.pT1 (mapT1Table x.M.toMap) *
    Assn.list x.pT2 (mapT2Table x.M.toMap) * Assn.list x.pLab (nodeMapLabEnc x.M) *
    Assn.list x.pI1 i1s * Assn.list x.pI2 i2s *
    Assn.list x.pPhiF phis.flatten * Assn.list x.pPhiO (csrListOffs phis) *
    Assn.list x.pSide pl.2.1 * Assn.block (x.pSide + F) F *
    Assn.list x.pOTN pl.2.2.1 *
    Assn.list x.pNT0 (tab pl.1.F pl.1.t0N) * Assn.block (x.pNT0 + pl.1.F) (F - pl.1.F) *
    Assn.list x.pNT1 (tab pl.1.F pl.1.t1N) * Assn.block (x.pNT1 + pl.1.F) (F - pl.1.F) *
    Assn.list x.pBdry [pl.2.2.2] *
    Assn.list x.pEnc pl.1.encode *
    Assn.block (x.pEnc + pl.1.encode.length) (1 + 4 * F - pl.1.encode.length) *
    Assn.block x.pScr (lhRunHostPeelFarScrSize F x.capCyc)

end

private lemma peelFar_F_le (M : NodeMap) (C : List (Fin M.F)) (f : Fin M.F) :
    (lcPeelDet M C f).1.F ≤ M.F := by
  unfold lcPeelDet; dsimp only [concretePeelMap, keptFlagsBySide]
  calc ((List.finRange M.F).filter _).length ≤ (List.finRange M.F).length :=
        List.length_filter_le _ _
    _ = M.F := List.length_finRange

private lemma peelFar_kept_len (M : NodeMap) (C : List (Fin M.F)) (f : Fin M.F) :
    ((keptFlagsBySide M.toMap (lcPeelDet M C f).2.1).map Fin.val).length =
      (lcPeelDet M C f).1.F := by
  simp [lcPeelDet, concretePeelMap]

private lemma peelFar_scr_split (p F capCyc cl : ℕ) (hcl : cl ≤ capCyc) :
    Assn.free p (lhRunHostPeelFarScrSize F capCyc) =
    Assn.free p 2 * Assn.free (p + 2) capCyc *
    Assn.free (p + 2 + capCyc) cl * Assn.free (p + 2 + capCyc + cl) (capCyc - cl) *
    Assn.free (p + 2 + capCyc + capCyc) F *
    Assn.free (p + 2 + capCyc + capCyc + F) F *
    Assn.free (p + 2 + capCyc + capCyc + F + F) F *
    Assn.free (p + 2 + capCyc + capCyc + F + F + F) F := by
  have h1 : lhRunHostPeelFarScrSize F capCyc =
      2 + (capCyc + (cl + ((capCyc - cl) + (F + (F + (F + F)))))) := by
    unfold lhRunHostPeelFarScrSize; wr_omega
  rw [h1, lhRunSph_free_peel p 2,
    lhRunSph_free_peel (p + 2) capCyc,
    lhRunSph_free_peel (p + 2 + capCyc) cl,
    lhRunSph_free_peel (p + 2 + capCyc + cl) (capCyc - cl),
    show p + 2 + capCyc + cl + (capCyc - cl) = p + 2 + capCyc + capCyc by wr_omega,
    lhRunSph_free_peel (p + 2 + capCyc + capCyc) F,
    lhRunSph_free_peel (p + 2 + capCyc + capCyc + F) F,
    lhRunSph_free_peel (p + 2 + capCyc + capCyc + F + F) F]
  ac_rfl

private lemma peelFar_scr_merge (p F capCyc cl : ℕ) (hcl : cl ≤ capCyc) :
    Assn.block p 2 * Assn.block (p + 2) capCyc *
    Assn.block (p + 2 + capCyc) cl * Assn.block (p + 2 + capCyc + cl) (capCyc - cl) *
    Assn.block (p + 2 + capCyc + capCyc) F *
    Assn.block (p + 2 + capCyc + capCyc + F) F *
    Assn.block (p + 2 + capCyc + capCyc + F + F) F *
    Assn.block (p + 2 + capCyc + capCyc + F + F + F) F =
    Assn.block p (lhRunHostPeelFarScrSize F capCyc) := by
  rw [lhRunSph_block_add_eq rfl, lhRunSph_block_add_eq (by wr_omega),
    lhRunSph_block_add_eq (by wr_omega), lhRunSph_block_add_eq (by wr_omega),
    lhRunSph_block_add_eq (by wr_omega), lhRunSph_block_add_eq (by wr_omega),
    lhRunSph_block_add_eq (by wr_omega)]
  congr 1; unfold lhRunHostPeelFarScrSize; wr_omega

private lemma peelFar_scr_bounds {p F capCyc cl pEnc plF w : ℕ}
    (hcl : cl ≤ capCyc) (hplF : plF ≤ F)
    (hpScr : p + lhRunHostPeelFarScrSize F capCyc < 2 ^ w)
    (hpEnc : pEnc + (1 + 4 * F) < 2 ^ w) (hFw : F + 4 < 2 ^ w) :
    p + 2 < 2 ^ w ∧ p + 1 < 2 ^ w ∧
    p + 2 + capCyc < 2 ^ w ∧ p + 2 + cl < 2 ^ w ∧
    p + 2 + capCyc + cl < 2 ^ w ∧
    p + 2 + capCyc + capCyc < 2 ^ w ∧
    p + 2 + capCyc + capCyc + F < 2 ^ w ∧
    p + 2 + capCyc + capCyc + F + F < 2 ^ w ∧
    p + 2 + capCyc + capCyc + F + F + F < 2 ^ w ∧
    p + 2 + capCyc + capCyc + F + F + F + F < 2 ^ w ∧
    p + 2 + capCyc + capCyc + F + F + plF < 2 ^ w ∧
    p + 2 + capCyc + capCyc + F + F + F + plF < 2 ^ w ∧
    pEnc + 1 + 4 * plF < 2 ^ w ∧
    plF + 4 < 2 ^ w := by
  unfold lhRunHostPeelFarScrSize at hpScr; wr_omega

private lemma peelFar_pad_le_block {a : ℕ} {l : List ℕ} {cap : ℕ} (h : l.length ≤ cap) :
    Assn.list a l * Assn.list (a + l.length) (List.replicate (cap - l.length) 0) ≤
    Assn.block a cap := by
  rw [← Assn.list_append]
  exact Assn.list_le_block (by rw [List.length_append, List.length_replicate]; wr_omega)

private lemma peelFar_pair_block {a n F : ℕ} (hle : n ≤ F) :
    Assn.block a n * Assn.block (a + n) (F - n) = Assn.block a F := by
  rw [← Assn.block_add]; congr 1; wr_omega

attribute [local irreducible] lhFarCycleDet lcPeelDet

public section

set_option maxHeartbeats 400000 in
/-- Verification of `lhRunHostPeelFar`. -/
theorem lhRunHostPeelFar_meets {w : ℕ} {p : Program}
    {fn farCycleP peelCycleP emitMapP : ℕ}
    (hp : p.procs[fn]? = some (lhRunHostPeelFar farCycleP peelCycleP emitMapP))
    (hFC : Meets w p farCycleP ((lhFarCycleProcSpec w).withCost fun x _ => lhFarCycleProcCost x))
    (hPeel : Meets w p peelCycleP ((lcPeelCycleSpec w).withCost fun s _ =>
      lcPeelCycleCost s.M.F s.C.length))
    (hEmit : Meets w p emitMapP ((bandEmitEncodedMapSpec w).withCost fun x _ => 140 * x.1.F + 50)) :
    Meets w p fn ((lhRunHostPeelFarSpec w).withCost fun x _ => lhRunHostPeelFarCost x) := by
  sep_enter x with hOk
  rcases hOk with ⟨hVal, hχ, hCyc, hk, hChs, hcl, h2len, hFw,
    hpT0, hpT1, hpT2, hpLb, hpI1, hpI2, hpPF, hpPO,
    hpSi, hpOT, hpN0, hpN1, hpBd, hpEn, hpScr, hw2⟩
  wr_set F := x.M.F
  wr_set tc := lhFarCycleDet x.M x.f x.len x.chs
  wr_set pl := lcPeelDet x.M tc.1 tc.2
  have hplF : pl.1.F ≤ F := peelFar_F_le x.M tc.1 tc.2
  have hEncL : pl.1.encode.length = 1 + 4 * pl.1.F := by
    simp [NodeMap.encode, Map.encode]; wr_omega
  obtain ⟨hp2, hp1, hpCyc, hpCl, hpCycACl, hpOnC, hpKept, hpNT2, hpNLab, hpEnd,
    hpNT2p, hpNLabp, hpEnp, hplFw⟩ :=
    peelFar_scr_bounds hcl hplF hpScr hpEn hFw
  have hpN0p : x.pNT0 + pl.1.F < 2 ^ w := by wr_omega
  have hpN1p : x.pNT1 + pl.1.F < 2 ^ w := by wr_omega
  have hSi0 : x.pSide + (F + F + 0) < 2 ^ w := by wr_omega
  dsimp only [lhRunHostPeelFarCost]
  sep_apply peelFar_scr_split x.pScr F x.capCyc tc.1.length hcl
  sep_apply (show Assn.free x.pSide (F + F) = Assn.tank x.pSide (F + F + 0) * $ (-((F + F : ℕ) : ℤ)) by
    rw [Nat.add_zero, Assn.tank, mul_assoc, Assn.credits_mul_credits_neg, mul_one])
  sep_apply lhRunSph_free_peel_le x.pEnc (1 + 4 * pl.1.F) (1 + 4 * F) (by wr_omega)
  sep_apply (show Assn.list x.pT0 (mapT0Table x.M.toMap) = Assn.list x.pT0 (tab F x.M.t0N) by
    rw [mapT0Table_eq_tab])
  sep_apply (show Assn.list x.pT1 (mapT1Table x.M.toMap) = Assn.list x.pT1 (tab F x.M.t1N) by
    rw [mapT1Table_eq_tab])
  sep_apply (show Assn.list x.pT2 (mapT2Table x.M.toMap) = Assn.list x.pT2 (tab F x.M.t2N) by
    rw [mapT2Table_eq_tab])
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  subst pCyc pCycA pOnC pKept pNT2 pNLab
  sep_step from (⟨x.M, F, x.f, x.len, x.chs, x.capCyc⟩ : FarCycleInput)
  sep_step
  subst cycLen fSide
  sep_apply (show Assn.list x.pT0 (tab F x.M.t0N) = Assn.list x.pT0 (mapT0Table x.M.toMap) by
    rw [mapT0Table_eq_tab])
  sep_apply (show Assn.list x.pT1 (tab F x.M.t1N) = Assn.list x.pT1 (mapT1Table x.M.toMap) by
    rw [mapT1Table_eq_tab])
  sep_apply (show Assn.list x.pT2 (tab F x.M.t2N) = Assn.list x.pT2 (mapT2Table x.M.toMap) by
    rw [mapT2Table_eq_tab])
  sep_apply Assn.list_append (a := x.pScr + 2) (l₁ := tc.1.map Fin.val)
    (l₂ := List.replicate (x.capCyc - tc.1.length) 0)
  sep_step from (⟨x.M, tc.1, tc.2, 0⟩ : PeelMapInput)
  sep_apply (show Assn.tank (x.pSide + (F + F)) 0 = 1 by simp [Assn.tank, Assn.free])
  sep_apply (show Assn.list x.pNT0 (mapT0Table pl.1.toMap) = Assn.list x.pNT0 (tab pl.1.F pl.1.t0N) by
    rw [mapT0Table_eq_tab])
  sep_apply (show Assn.list x.pNT1 (mapT1Table pl.1.toMap) = Assn.list x.pNT1 (tab pl.1.F pl.1.t1N) by
    rw [mapT1Table_eq_tab])
  sep_apply (show Assn.list (x.pScr + 2 + x.capCyc + x.capCyc + F + F) (mapT2Table pl.1.toMap) =
      Assn.list (x.pScr + 2 + x.capCyc + x.capCyc + F + F) (tab pl.1.F pl.1.t2N) by
    rw [mapT2Table_eq_tab])
  sep_apply (show Assn.list (x.pScr + 2 + x.capCyc + x.capCyc + F + F + F) (nodeMapLabEnc pl.1) =
      Assn.list (x.pScr + 2 + x.capCyc + x.capCyc + F + F + F) (tab pl.1.F pl.1.labN) from rfl)
  sep_step from (pl.1, pl.1.F)
  sep_apply lhRunSph_free_le_block (x.pNT0 + pl.1.F) (F - pl.1.F)
  sep_apply lhRunSph_free_le_block (x.pNT1 + pl.1.F) (F - pl.1.F)
  sep_apply (show Assn.free (x.pEnc + (1 + 4 * pl.1.F)) (1 + 4 * F - (1 + 4 * pl.1.F)) ≤
      Assn.block (x.pEnc + pl.1.encode.length) (1 + 4 * F - pl.1.encode.length) by
    rw [hEncL]; exact lhRunSph_free_le_block _ _)
  sep_apply (Assn.list_le_block (a := x.pScr) (l := [tc.1.length, tc.2.1]) (n := 2) rfl)
  sep_apply peelFar_pad_le_block (a := x.pScr + 2) (l := tc.1.map Fin.val) (cap := x.capCyc)
    (by simp [hcl])
  sep_apply (Assn.list_le_block (a := x.pScr + 2 + x.capCyc)
    (l := (alignCycleBySideDet x.M.toMap tc.1 pl.2.1).map Fin.val) (n := tc.1.length)
    (by simp [alignCycleBySideDet]))
  sep_apply lhRunSph_free_le_block (x.pScr + 2 + x.capCyc + tc.1.length) (x.capCyc - tc.1.length)
  sep_apply (Assn.list_le_block (a := x.pScr + 2 + x.capCyc + x.capCyc)
    (l := cycleMarkArray x.M.toMap tc.1) (n := F) (by simp [cycleMarkArray, F]))
  sep_apply (Assn.list_le_block (a := x.pScr + 2 + x.capCyc + x.capCyc + F)
    (l := (keptFlagsBySide x.M.toMap pl.2.1).map Fin.val) (n := pl.1.F) (peelFar_kept_len _ _ _))
  sep_apply lhRunSph_free_le_block (x.pScr + 2 + x.capCyc + x.capCyc + F + pl.1.F) (F - pl.1.F)
  sep_apply (Assn.list_le_block (a := x.pScr + 2 + x.capCyc + x.capCyc + F + F)
    (l := tab pl.1.F pl.1.t2N) (n := pl.1.F) (surf_length_tab _ _))
  sep_apply lhRunSph_free_le_block (x.pScr + 2 + x.capCyc + x.capCyc + F + F + pl.1.F) (F - pl.1.F)
  sep_apply (Assn.list_le_block (a := x.pScr + 2 + x.capCyc + x.capCyc + F + F + F)
    (l := tab pl.1.F pl.1.labN) (n := pl.1.F) (surf_length_tab _ _))
  sep_apply lhRunSph_free_le_block (x.pScr + 2 + x.capCyc + x.capCyc + F + F + F + pl.1.F) (F - pl.1.F)
  sep_apply peelFar_pair_block (a := x.pScr + 2 + x.capCyc + x.capCyc + F) hplF
  sep_apply peelFar_pair_block (a := x.pScr + 2 + x.capCyc + x.capCyc + F + F) hplF
  sep_apply peelFar_pair_block (a := x.pScr + 2 + x.capCyc + x.capCyc + F + F + F) hplF
  sep_apply peelFar_scr_merge x.pScr F x.capCyc tc.1.length hcl
  dsimp only [lhRunHostPeelFarSpec, LhRunHostPeelFarIn.peel, Spec.withCost]
  sep_run
  dsimp only [F, tc] at hplF ⊢; wr_omega

end

end MinorDecomp
