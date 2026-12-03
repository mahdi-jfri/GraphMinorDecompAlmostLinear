/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunHostCycle
public import MinorDecomp.Nest.BandAlgoPasteProcs
import MinorDecomp.Nest.BandAlgoGlueMap
import WordRAM.Sep.Tactic
import WordRAM.Syntax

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

private lemma lcFlagsFin_len_of_lt (M : NodeMap) (Φ : List ℕ) (hΦ : ∀ z ∈ Φ, z < M.F) :
    (lcFlagsFin M Φ).length = Φ.length := by
  induction Φ with
  | nil => simp [lcFlagsFin]
  | cons a tl _ =>
    have ha : a < M.F := hΦ a (by simp)
    have htl : ∀ z ∈ tl, z < M.F := fun z hz => hΦ z (by simp [hz])
    simp [lcFlagsFin, ha]; exact htl

private lemma tc_cyc_len (x : LcRunHostTwoChordIn)
    (h1 : ∀ z ∈ x.Φ1, z < x.M.F) (h2 : ∀ z ∈ x.Φ2, z < x.M.F) :
    (lcTwoChordCycleDet x.M ⟨x.f, x.hf⟩ x.len x.s1 x.e1 x.s2 x.e2 x.Φ1 x.Φ2).1.length =
      x.cycLen := by
  simp only [lcTwoChordCycleDet, LcRunHostTwoChordIn.cycLen, List.length_append, List.length_map,
    List.length_range, List.length_reverse, lcFlagsFin_len_of_lt x.M x.Φ1 h1,
    lcFlagsFin_len_of_lt x.M x.Φ2 h2]

private lemma peel_F_le' (M : NodeMap) (C : List (Fin M.F)) (f : Fin M.F) :
    (lcPeelDet M C f).1.F ≤ M.F := by
  unfold lcPeelDet; dsimp only [concretePeelMap, keptFlagsBySide]
  calc ((List.finRange M.F).filter _).length ≤ (List.finRange M.F).length :=
        List.length_filter_le _ _
    _ = M.F := List.length_finRange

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
  have hplF : pl.1.F ≤ F := peel_F_le' x.M tc.1 tc.2
  have hEncL : pl.1.encode.length = 1 + 4 * pl.1.F := by
    simp [NodeMap.encode, Map.encode]; wr_omega
  -- Split `Assn.free pScr (x.len + 2 * cl + 4 * F)` into its 7 scratch sub-buffers
  sep_apply (show Assn.free pScr (lcRunHostPeelFarScrSize x) =
      Assn.free pScr x.len *
      Assn.free (pScr + x.len) cl *
      Assn.free (pScr + x.len + cl) cl *
      Assn.free (pScr + x.len + cl + cl) F *
      Assn.free (pScr + x.len + cl + cl + F) F *
      Assn.free (pScr + x.len + cl + cl + F + F) F *
      Assn.free (pScr + x.len + cl + cl + F + F + F) F by
    have hsz : lcRunHostPeelFarScrSize x = x.len + cl + cl + F + F + F + F := by
      simp [lcRunHostPeelFarScrSize, cl, F]; wr_omega
    rw [hsz]
    simp only [Assn.free, List.replicate_add, Assn.list_append, List.length_replicate, Nat.add_assoc]
    ac_rfl)
  -- Convert `Assn.free pSide (F + F)` into `Assn.tank pSide (F + F + 0)`
  sep_apply (show Assn.free pSide (F + F) = Assn.tank pSide (F + F + 0) * $ (-((F + F : ℕ) : ℤ)) by
    rw [Nat.add_zero, Assn.tank, mul_assoc, Assn.credits_mul_credits_neg, mul_one])
  -- Split `Assn.free pEnc (1 + 4 * F)` into `1 + 4 * pl.1.F` + tail
  sep_apply (show Assn.free pEnc (1 + 4 * F) =
      Assn.free pEnc (1 + 4 * pl.1.F) *
      Assn.free (pEnc + (1 + 4 * pl.1.F)) (1 + 4 * F - (1 + 4 * pl.1.F)) by
    have hsz : 1 + 4 * F = (1 + 4 * pl.1.F) + (1 + 4 * F - (1 + 4 * pl.1.F)) := by wr_omega
    conv_lhs => rw [hsz]
    simp only [Assn.free, List.replicate_add, Assn.list_append, List.length_replicate,
      List.length_append])
  -- 1. Compute offsets & call `twoChordCycle`
  have hScrUnf : lcRunHostPeelFarScrSize x = x.len + 2 * cl + 4 * F := rfl
  have hclDef : cl = (x.e1 + x.len - x.s2) % x.len + x.Φ1.length +
      (x.e2 + x.len - x.s1) % x.len + x.Φ2.length := rfl
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step from x
  -- 2. Call `peelCycle`
  sep_step from (⟨x.M, tc.1, tc.2, 0⟩ : PeelMapInput)
  -- Drop empty `Assn.tank _ 0`
  sep_apply (show Assn.tank (pSide + (F + F)) 0 = 1 by simp [Assn.tank, Assn.free])
  -- Convert `mapT*Table pl.1.toMap` to `tab pl.1.F pl.1.t*N`
  sep_apply (show Assn.list pNT0 (mapT0Table pl.1.toMap) = Assn.list pNT0 (tab pl.1.F pl.1.t0N) by
    rw [mapT0Table_eq_tab])
  sep_apply (show Assn.list pNT1 (mapT1Table pl.1.toMap) = Assn.list pNT1 (tab pl.1.F pl.1.t1N) by
    rw [mapT1Table_eq_tab])
  sep_apply (show Assn.list pNT2 (mapT2Table pl.1.toMap) = Assn.list pNT2 (tab pl.1.F pl.1.t2N) by
    rw [mapT2Table_eq_tab])
  sep_apply (show Assn.list (pNT2 + F) (nodeMapLabEnc pl.1) =
      Assn.list (pNT2 + F) (tab pl.1.F pl.1.labN) from rfl)
  -- 3. Call `emitMap`
  sep_step from (pl.1, pl.1.F)
  -- Fold kept free tails into `Assn.block`
  have hfb : ∀ a n, Assn.free a n ≤ Assn.block a n := fun a n =>
    Assn.list_le_block (a := a) (l := List.replicate n 0) List.length_replicate
  sep_apply (hfb (pNT0 + pl.1.F) (F - pl.1.F))
  sep_apply (hfb (pNT1 + pl.1.F) (F - pl.1.F))
  sep_apply (show Assn.free (pEnc + (1 + 4 * pl.1.F)) (1 + 4 * F - (1 + 4 * pl.1.F)) ≤
      Assn.block (pEnc + pl.1.encode.length) (1 + 4 * F - pl.1.encode.length) by
    rw [hEncL]; exact hfb _ _)
  -- Fold all 7 scratch buffers back into `Assn.block pScr (lcRunHostPeelFarScrSize x)`
  have hringL : (lcFaceRing x.M.toMap ⟨x.f, x.hf⟩ x.len).length = x.len :=
    lcFaceRing_length _ _ _
  have hcycAL : ((alignCycleBySideDet x.M.toMap tc.1 pl.2.1).map Fin.val).length = cl := by
    simp only [List.length_map, alignCycleBySideDet]; exact htcL
  have honCL : (cycleMarkArray x.M.toMap tc.1).length = F := by
    simp [cycleMarkArray, F]
  have hkeptL : ((keptFlagsBySide x.M.toMap pl.2.1).map Fin.val).length = pl.1.F := by
    simp [pl, lcPeelDet, concretePeelMap]
  sep_apply (Assn.list_le_block (a := pScr) (n := x.len) hringL)
  sep_apply (Assn.list_le_block (a := pCyc) (n := cl) (by simp [htcL]))
  sep_apply (Assn.list_le_block (a := pCyc + cycLen) (n := cl) hcycAL)
  sep_apply (Assn.list_le_block (a := pOnC) (n := F) honCL)
  sep_apply (Assn.list_le_block (a := pOnC + F) (n := pl.1.F) hkeptL)
  sep_apply (hfb (pOnC + F + pl.1.F) (F - pl.1.F))
  sep_apply (Assn.list_le_block (a := pNT2) (n := pl.1.F) (surf_length_tab _ _))
  sep_apply (hfb (pNT2 + pl.1.F) (F - pl.1.F))
  sep_apply (Assn.list_le_block (a := pNT2 + F) (n := pl.1.F) (surf_length_tab _ _))
  sep_apply (hfb (pNT2 + F + pl.1.F) (F - pl.1.F))
  sep_apply (show Assn.block (pOnC + F) pl.1.F * Assn.block (pOnC + F + pl.1.F) (F - pl.1.F) =
      Assn.block (pOnC + F) F by rw [← Assn.block_add]; congr 1; wr_omega)
  sep_apply (show Assn.block pNT2 pl.1.F * Assn.block (pNT2 + pl.1.F) (F - pl.1.F) =
      Assn.block pNT2 F by rw [← Assn.block_add]; congr 1; wr_omega)
  sep_apply (show Assn.block (pNT2 + F) pl.1.F * Assn.block (pNT2 + F + pl.1.F) (F - pl.1.F) =
      Assn.block (pNT2 + F) F by rw [← Assn.block_add]; congr 1; wr_omega)
  sep_apply (show
      Assn.block pScr x.len *
      Assn.block pCyc cl *
      Assn.block (pCyc + cycLen) cl *
      Assn.block pOnC F *
      Assn.block (pOnC + F) F *
      Assn.block pNT2 F *
      Assn.block (pNT2 + F) F =
      Assn.block pScr (lcRunHostPeelFarScrSize x) by
    rw [hpNT2, hpOnC, hpCyc, h_6, htcL]
    rw [← Assn.block_add pScr x.len cl,
      Nat.add_assoc pScr x.len cl, ← Assn.block_add pScr _ cl,
      Nat.add_assoc pScr _ cl, ← Assn.block_add pScr _ F,
      Nat.add_assoc pScr _ F, ← Assn.block_add pScr _ F,
      Nat.add_assoc pScr _ F, ← Assn.block_add pScr _ F,
      Nat.add_assoc pScr _ F, ← Assn.block_add pScr _ F]
    congr 1; simp [lcRunHostPeelFarScrSize, cl, F]; wr_omega)
  dsimp only [lcRunHostPeelFarSpec, LcRunHostTwoChordIn.peel, lcRunHostPeelFarCost]
  sep_run
  rw [htcL]; dsimp only [cl]; wr_omega

end MinorDecomp
