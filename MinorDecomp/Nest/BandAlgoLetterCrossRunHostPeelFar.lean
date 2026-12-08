/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunHostCycle
public import MinorDecomp.Nest.BandAlgoPasteProcs
import MinorDecomp.Nest.BandAlgoLetterRunHostPeel
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (e) Far-Side Two-Chord Peel (`BandAlgoLetterCrossRunHostPeelFar`)

Word-RAM procedure `lcRunHostPeelFar`: builds the two-chord far-side cycle via
`lcRunHostTwoChordCycle`, peels it via `lcPeelCycle`, and emits the peeled map encoding via
`bandEmitEncodedMap` (3 calls). Used twice in Stage (e): once for `farA` (`M_A`) and once for
`farR` (`M_R`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Build the two-chord far cycle in `M`, peel it (`lcPeelDet`), and emit the peeled map encoding
to `pEnc`. Keeps `pSide` (`pl.2.1`), `pOTN` (`pl.2.2.1`), `pNT0`/`pNT1` (`pl.1.t0N`/`t1N`),
`pBdry` (`[pl.2.2.2]`), and `pEnc` (`pl.1.encode`). Returns `pl.1.F`. -/
wram_def lcRunHostPeelFar (twoChordCycle peelCycle emitMap : ℕ)
    (pT0, pT1, pT2, pLab, F, f, len, s1, e1, s2, e2, pPhi1, l1, pPhi2, l2,
     pSide, pOTN, pNT0, pNT1, pBdry, pEnc, pScr) {
  s12 := (e1 + len - s2) % len
  s21 := (e2 + len - s1) % len
  cycLen := s12 + l1 + s21 + l2
  pRing := pScr
  pCyc := pRing + len
  pCycA := pCyc + cycLen
  pOnC := pCycA + cycLen
  pKept := pOnC + F
  pNT2 := pKept + F
  pNLab := pNT2 + F
  fSide := twoChordCycle(pT0, pT1, pT2, f, len, s1, e1, s2, e2, pPhi1, l1, pPhi2, l2, pRing, pCyc)
  F' := peelCycle(pT0, pT1, pT2, pLab, F, pCyc, cycLen, fSide,
    pOnC, pSide, pCycA, pKept, pOTN, pNT0, pNT1, pNT2, pNLab, pBdry)
  encLen := emitMap(pNT0, pNT1, pNT2, pNLab, F', pEnc)
  return F'
}

/-- Output tuple `lcPeelDet x.M tc.1 tc.2` for a two-chord far peel input. -/
noncomputable def LcRunHostTwoChordIn.peel (x : LcRunHostTwoChordIn) :
    NodeMap × List ℕ × List ℕ × ℕ :=
  let tc := lcTwoChordCycleDet x.M ⟨x.f, x.hf⟩ x.len x.s1 x.e1 x.s2 x.e2 x.Φ1 x.Φ2
  lcPeelDet x.M tc.1 tc.2

/-- Exact two-chord cycle length of `x`. -/
def LcRunHostTwoChordIn.cycLen (x : LcRunHostTwoChordIn) : ℕ :=
  (x.e1 + x.len - x.s2) % x.len + x.Φ1.length + (x.e2 + x.len - x.s1) % x.len + x.Φ2.length

/-- Scratch size required by `lcRunHostPeelFar`. -/
def lcRunHostPeelFarScrSize (x : LcRunHostTwoChordIn) : ℕ :=
  x.len + 2 * x.cycLen + 4 * x.M.F

/-- Linear cost of `lcRunHostPeelFar`. -/
def lcRunHostPeelFarCost (x : LcRunHostTwoChordIn) : ℕ :=
  lcRunHostTwoChordCycleCost x.len x.Φ1.length x.Φ2.length +
    lcPeelCycleCost x.M.F x.cycLen + 142 * x.M.F + 400

/-- Specification of `lcRunHostPeelFar`. -/
def lcRunHostPeelFarSpec (w : ℕ) : Spec LcRunHostTwoChordIn where
  pre := fun x args =>
    let F := x.M.F
    let tc := lcTwoChordCycleDet x.M ⟨x.f, x.hf⟩ x.len x.s1 x.e1 x.s2 x.e2 x.Φ1 x.Φ2
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLab : ℕ) (pPhi1 : ℕ) (pPhi2 : ℕ)
      (pSide : ℕ) (pOTN : ℕ) (pNT0 : ℕ) (pNT1 : ℕ) (pBdry : ℕ) (pEnc : ℕ) (pScr : ℕ),
      ⌜args = [pT0, pT1, pT2, pLab, F, x.f, x.len, x.s1, x.e1, x.s2, x.e2,
          pPhi1, x.Φ1.length, pPhi2, x.Φ2.length,
          pSide, pOTN, pNT0, pNT1, pBdry, pEnc, pScr] ∧
        x.M.IsValid ∧ x.M.eulerChar = 2 ∧ x.M.toMap.IsCycle tc.1 ∧
        0 < x.len ∧ x.s1 < x.len ∧ x.e1 < x.len ∧ x.s2 < x.len ∧ x.e2 < x.len ∧
        (∀ z ∈ x.Φ1, z < F) ∧ (∀ z ∈ x.Φ2, z < F) ∧
        x.e1 + x.len < 2 ^ w ∧ x.e2 + x.len < 2 ^ w ∧
        x.s1 + x.len < 2 ^ w ∧ x.s2 + x.len < 2 ^ w ∧
        F + 4 < 2 ^ w ∧
        pT0 + F < 2 ^ w ∧ pT1 + F < 2 ^ w ∧ pT2 + F < 2 ^ w ∧ pLab + F < 2 ^ w ∧
        pPhi1 + x.Φ1.length < 2 ^ w ∧ pPhi2 + x.Φ2.length < 2 ^ w ∧
        pSide + F + F < 2 ^ w ∧ pOTN + F < 2 ^ w ∧
        pNT0 + F < 2 ^ w ∧ pNT1 + F < 2 ^ w ∧ pBdry + 1 < 2 ^ w ∧
        pEnc + (1 + 4 * F) < 2 ^ w ∧
        pScr + lcRunHostPeelFarScrSize x < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list pT0 (mapT0Table x.M.toMap) * Assn.list pT1 (mapT1Table x.M.toMap) *
      Assn.list pT2 (mapT2Table x.M.toMap) * Assn.list pLab (nodeMapLabEnc x.M) *
      Assn.list pPhi1 x.Φ1 * Assn.list pPhi2 x.Φ2 *
      Assn.free pSide (F + F) * Assn.free pOTN F *
      Assn.free pNT0 F * Assn.free pNT1 F * Assn.free pBdry 1 *
      Assn.free pEnc (1 + 4 * F) * Assn.free pScr (lcRunHostPeelFarScrSize x)
  post := fun x args ret =>
    let F := x.M.F
    let pl := x.peel
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLab : ℕ) (pPhi1 : ℕ) (pPhi2 : ℕ)
      (pSide : ℕ) (pOTN : ℕ) (pNT0 : ℕ) (pNT1 : ℕ) (pBdry : ℕ) (pEnc : ℕ) (pScr : ℕ),
      ⌜args = [pT0, pT1, pT2, pLab, F, x.f, x.len, x.s1, x.e1, x.s2, x.e2,
          pPhi1, x.Φ1.length, pPhi2, x.Φ2.length,
          pSide, pOTN, pNT0, pNT1, pBdry, pEnc, pScr] ∧
        ret = pl.1.F ∧ pl.1.F ≤ F ∧ pl.1.encode.length = 1 + 4 * pl.1.F⌝ *
      Assn.list pT0 (mapT0Table x.M.toMap) * Assn.list pT1 (mapT1Table x.M.toMap) *
      Assn.list pT2 (mapT2Table x.M.toMap) * Assn.list pLab (nodeMapLabEnc x.M) *
      Assn.list pPhi1 x.Φ1 * Assn.list pPhi2 x.Φ2 *
      Assn.list pSide pl.2.1 * Assn.block (pSide + F) F *
      Assn.list pOTN pl.2.2.1 *
      Assn.list pNT0 (tab pl.1.F pl.1.t0N) * Assn.block (pNT0 + pl.1.F) (F - pl.1.F) *
      Assn.list pNT1 (tab pl.1.F pl.1.t1N) * Assn.block (pNT1 + pl.1.F) (F - pl.1.F) *
      Assn.list pBdry [pl.2.2.2] *
      Assn.list pEnc pl.1.encode *
      Assn.block (pEnc + pl.1.encode.length) (1 + 4 * F - pl.1.encode.length) *
      Assn.block pScr (lcRunHostPeelFarScrSize x)

end

private lemma tc_cyc_len (x : LcRunHostTwoChordIn)
    (h1 : ∀ z ∈ x.Φ1, z < x.M.F) (h2 : ∀ z ∈ x.Φ2, z < x.M.F) :
    (lcTwoChordCycleDet x.M ⟨x.f, x.hf⟩ x.len x.s1 x.e1 x.s2 x.e2 x.Φ1 x.Φ2).1.length =
      x.cycLen := by
  simp only [lcTwoChordCycleDet, LcRunHostTwoChordIn.cycLen, List.length_append, List.length_map,
    List.length_range, List.length_reverse, letterRunHost_flags_len x.M x.Φ1 h1,
    letterRunHost_flags_len x.M x.Φ2 h2]

set_option maxHeartbeats 2400000 in
public theorem lcRunHostPeelFar_meets {w : ℕ} {p : Program}
    {fn twoChordCycle peelCycle emitMap : ℕ}
    (hp : p.procs[fn]? = some (lcRunHostPeelFar twoChordCycle peelCycle emitMap))
    (hTc : Meets w p twoChordCycle ((lcRunHostTwoChordCycleSpec w).withCost fun x _ =>
      lcRunHostTwoChordCycleCost x.len x.Φ1.length x.Φ2.length))
    (hPeel : Meets w p peelCycle ((lcPeelCycleSpec w).withCost fun s _ =>
      lcPeelCycleCost s.M.F s.C.length))
    (hEmit : Meets w p emitMap ((bandEmitEncodedMapSpec w).withCost fun x _ => 140 * x.1.F + 50)) :
    Meets w p fn ((lcRunHostPeelFarSpec w).withCost fun x _ => lcRunHostPeelFarCost x) := by
  sep_enter x with hVal hχ hCyc hlen hs1 he1 hs2 he2 hΦ1 hΦ2 he1w he2w hs1w hs2w hFw
    hp0 hp1 hp2 hpL hpP1 hpP2 hpSi hpOT hpN0 hpN1 hpBd hpEn hpScr hw2
  wr_set F := x.M.F
  wr_set tc := lcTwoChordCycleDet x.M ⟨x.f, x.hf⟩ x.len x.s1 x.e1 x.s2 x.e2 x.Φ1 x.Φ2
  wr_set pl := lcPeelDet x.M tc.1 tc.2
  wr_set cl := x.cycLen
  have htcL : tc.1.length = cl := tc_cyc_len x hΦ1 hΦ2
  have hplF : pl.1.F ≤ F := letterRunHost_peel_F_le x.M tc.1 tc.2
  have hEncL : pl.1.encode.length = 1 + 4 * pl.1.F := letterRunHost_peel_enc_len pl.1
  sep_apply (show Assn.free pScr (lcRunHostPeelFarScrSize x) =
      Assn.free pScr x.len * Assn.free (pScr + x.len) cl *
      Assn.free (pScr + x.len + cl) cl * Assn.free (pScr + x.len + cl + cl) (4 * F) by
    rw [show lcRunHostPeelFarScrSize x = x.len + cl + cl + 4 * F by
      simp [lcRunHostPeelFarScrSize, cl, F]; wr_omega,
      Assn.free_add', Assn.free_add', Assn.free_add']
    simp only [Nat.add_assoc])
  sep_apply letterRunHost_peel4F_split (pScr + x.len + cl + cl) F
  sep_apply letterRunHost_free_to_tank pSide F
  sep_apply letterRunHost_free_split_le pEnc (1 + 4 * pl.1.F) (1 + 4 * F) (by wr_omega)
  have hScrUnf : lcRunHostPeelFarScrSize x = x.len + 2 * cl + 4 * F := rfl
  have hclDef : cl = (x.e1 + x.len - x.s2) % x.len + x.Φ1.length +
      (x.e2 + x.len - x.s1) % x.len + x.Φ2.length := rfl
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  subst pCyc pOnC pNT2
  sep_step from x
  sep_step from (⟨x.M, tc.1, tc.2, 0⟩ : PeelMapInput)
  sep_apply letterRunHost_tank_zero (pSide + (F + F))
  sep_apply letterRunHost_peel_tabs_to_tab pNT0 pNT1
    (pScr + x.len + cycLen + cycLen + F + F) (pScr + x.len + cycLen + cycLen + F + F + F) pl.1
  sep_step from (pl.1, pl.1.F)
  sep_apply letterRunHost_free_le_block (pNT0 + pl.1.F) (F - pl.1.F)
  sep_apply letterRunHost_free_le_block (pNT1 + pl.1.F) (F - pl.1.F)
  sep_apply letterRunHost_enc_tail_le_block (p := pEnc) (F := F) hEncL
  sep_apply (Assn.list_le_block (a := pScr) (n := x.len) (lcFaceRing_length _ _ _))
  sep_apply (Assn.list_le_block (a := pScr + x.len) (n := cl) (by simp [htcL]))
  sep_apply (Assn.list_le_block (a := pScr + x.len + cycLen)
    (l := (alignCycleBySideDet x.M.toMap tc.1 pl.2.1).map Fin.val) (n := cl)
    (by simp [alignCycleBySideDet, htcL]))
  sep_apply letterRunHost_peel4F_fold (p := pScr + x.len + cycLen + cycLen) x.M tc.1 tc.2
  sep_apply (show Assn.block pScr x.len * Assn.block (pScr + x.len) cl *
      Assn.block (pScr + x.len + cycLen) cl *
      Assn.block (pScr + x.len + cycLen + cycLen) (4 * F) =
      Assn.block pScr (lcRunHostPeelFarScrSize x) by
    rw [show cycLen = cl by wr_omega,
      letterRunHost_block_merge pScr x.len cl rfl,
      letterRunHost_block_merge pScr (x.len + cl) cl (by wr_omega),
      letterRunHost_block_merge pScr (x.len + cl + cl) (4 * F) (by wr_omega)]
    congr 1; simp [lcRunHostPeelFarScrSize, cl, F]; wr_omega)
  dsimp only [lcRunHostPeelFarSpec, LcRunHostTwoChordIn.peel, lcRunHostPeelFarCost]
  sep_run
  rw [htcL]; dsimp only [cl]; wr_omega

end MinorDecomp
