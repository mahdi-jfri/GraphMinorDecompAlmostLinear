/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoGluePlanarParts
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Glue procedures of the band programs: planar band output packing (`lpPackBandWords`)

Top-level packer: writes `encParts (lpBandParts b)` (equal to `planarPictureWordsDet`
by `encParts_lpBandParts_ofDet`) at `pOut`, stores `[pOut, out.length]` at `[hp, hp + 1]`, and
returns `out.length` in strictly linear time `O((encParts (lpBandParts b)).length + 1)`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall

@[expose] public section

/-- Pack all 13 part groups of `BandSphereData.parts` (`lpBandParts b`) into `encParts (lpBandParts b)`
at `pOut`, store `[pOut, out.length]` at `[hp, hp + 1]`, and return `out.length`. -/
wram_def lpPackBandWords (packA packB1 packB2 : ℕ) (pPtrsA, pPtrsB, pLens, pOut, hp) {
  nL0 := mem[pLens + 8]
  nL1 := mem[pLens + 9]
  jC := 13 + 2 * nL0 + 2 * nL1
  nParts := jC + 7
  mem[pOut + 0] := nParts
  cur := nParts + 2
  cur := packA(pPtrsA, pLens, pOut, cur)
  cur := packB1(pPtrsB, pLens, pOut, cur)
  cur := packB2(pPtrsB + 4, pLens, pOut, jC, cur)
  mem[pOut + (nParts + 1)] := cur
  mem[hp + 0] := pOut
  mem[hp + 1] := cur
  return cur
}

/-- Specification of `lpPackBandWords`: writes `encParts (lpBandParts b)` at `pOut`
(which equals `planarPictureWordsDet I st` by `encParts_lpBandParts_ofDet`), writes
`[pOut, out.length]` at `hp`, and returns `out.length`. The 21 table pointers stay fixed via `b`. -/
def lpPackBandWordsSpec (w : ℕ) : Spec PlanarBandPackInput where
  pre := fun b args =>
    let ps := lpBandParts b
    let pZ := b.pZ
    let pVout := b.pVout
    let pEout := b.pEout
    let pCut0 := b.pCut0
    let pCut1 := b.pCut1
    let pJoin0 := b.pJoin0
    let pJoin1 := b.pJoin1
    let pEnt0 := b.pEnt0
    let pEnt1 := b.pEnt1
    let pSel := b.pSel
    let pSph0 := b.pSph0
    let pSph1 := b.pSph1
    let pInV0 := b.pInV0
    let pInV1 := b.pInV1
    let pInE0 := b.pInE0
    let pInE1 := b.pInE1
    let pCV0 := b.pCV0
    let pCV1 := b.pCV1
    let pCE0 := b.pCE0
    let pCE1 := b.pCE1
    let pHost := b.pHost
    ⨆ (pPtrsA : ℕ) (pPtrsB : ℕ) (pLens : ℕ) (pOut : ℕ) (hp : ℕ),
      ⌜args = [pPtrsA, pPtrsB, pLens, pOut, hp] ∧ b.ValidLens ∧
        pPtrsA + 12 < 2 ^ w ∧ pPtrsB + 9 < 2 ^ w ∧ pLens + 15 < 2 ^ w ∧
        pOut + (encParts ps).length < 2 ^ w ∧ hp + 2 < 2 ^ w ∧
        pZ + b.zMask.length < 2 ^ w ∧ pVout + b.voutMask.length < 2 ^ w ∧
        pEout + b.eoutMask.length < 2 ^ w ∧ pCut0 + b.cut0.length < 2 ^ w ∧
        pCut1 + b.cut1.length < 2 ^ w ∧ pJoin0 + b.join0.length < 2 ^ w ∧
        pJoin1 + b.join1.length < 2 ^ w ∧ pEnt0 + b.enter0.length < 2 ^ w ∧
        pEnt1 + b.enter1.length < 2 ^ w ∧ pSel + b.sel.length < 2 ^ w ∧
        pSph0 + b.sph0Words.length < 2 ^ w ∧ pSph1 + b.sph1Words.length < 2 ^ w ∧
        pInV0 + b.inV0.flatten.length < 2 ^ w ∧ pInV1 + b.inV1.flatten.length < 2 ^ w ∧
        pInE0 + b.inE0.flatten.length < 2 ^ w ∧ pInE1 + b.inE1.flatten.length < 2 ^ w ∧
        pCV0 + b.coreV0.length < 2 ^ w ∧ pCV1 + b.coreV1.length < 2 ^ w ∧
        pCE0 + b.coreE0.length < 2 ^ w ∧ pCE1 + b.coreE1.length < 2 ^ w ∧
        pHost + b.hostEnc.length < 2 ^ w ∧
        b.g < 2 ^ w ∧ b.hole0 < 2 ^ w ∧ b.hole1 < 2 ^ w ∧ b.rev0 < 2 ^ w ∧ b.rev1 < 2 ^ w ∧
        20 < 2 ^ w⌝ *
      Assn.list pPtrsA [pZ, pVout, pEout, pCut0, pCut1, pJoin0, pJoin1, pEnt0, pEnt1, pSel, pSph0, pSph1] *
      Assn.list pPtrsB [pInV0, pInV1, pInE0, pInE1, pCV0, pCV1, pCE0, pCE1, pHost] *
      Assn.list pLens (lpBandLens b) *
      Assn.list pZ b.zMask * Assn.list pVout b.voutMask * Assn.list pEout b.eoutMask *
      Assn.list pCut0 b.cut0 * Assn.list pCut1 b.cut1 *
      Assn.list pJoin0 b.join0 * Assn.list pJoin1 b.join1 *
      Assn.list pEnt0 b.enter0 * Assn.list pEnt1 b.enter1 *
      Assn.list pSel b.sel * Assn.list pSph0 b.sph0Words * Assn.list pSph1 b.sph1Words *
      Assn.list pInV0 b.inV0.flatten * Assn.list pInV1 b.inV1.flatten *
      Assn.list pInE0 b.inE0.flatten * Assn.list pInE1 b.inE1.flatten *
      Assn.list pCV0 b.coreV0 * Assn.list pCV1 b.coreV1 *
      Assn.list pCE0 b.coreE0 * Assn.list pCE1 b.coreE1 *
      Assn.list pHost b.hostEnc *
      Assn.free pOut (encParts ps).length * Assn.free hp 2
  post := fun b args ret =>
    let ps := lpBandParts b
    let pZ := b.pZ
    let pVout := b.pVout
    let pEout := b.pEout
    let pCut0 := b.pCut0
    let pCut1 := b.pCut1
    let pJoin0 := b.pJoin0
    let pJoin1 := b.pJoin1
    let pEnt0 := b.pEnt0
    let pEnt1 := b.pEnt1
    let pSel := b.pSel
    let pSph0 := b.pSph0
    let pSph1 := b.pSph1
    let pInV0 := b.pInV0
    let pInV1 := b.pInV1
    let pInE0 := b.pInE0
    let pInE1 := b.pInE1
    let pCV0 := b.pCV0
    let pCV1 := b.pCV1
    let pCE0 := b.pCE0
    let pCE1 := b.pCE1
    let pHost := b.pHost
    ⨆ (pPtrsA : ℕ) (pPtrsB : ℕ) (pLens : ℕ) (pOut : ℕ) (hp : ℕ),
      ⌜args = [pPtrsA, pPtrsB, pLens, pOut, hp] ∧ ret = (encParts ps).length⌝ *
      Assn.list pPtrsA [pZ, pVout, pEout, pCut0, pCut1, pJoin0, pJoin1, pEnt0, pEnt1, pSel, pSph0, pSph1] *
      Assn.list pPtrsB [pInV0, pInV1, pInE0, pInE1, pCV0, pCV1, pCE0, pCE1, pHost] *
      Assn.list pLens (lpBandLens b) *
      Assn.list pZ b.zMask * Assn.list pVout b.voutMask * Assn.list pEout b.eoutMask *
      Assn.list pCut0 b.cut0 * Assn.list pCut1 b.cut1 *
      Assn.list pJoin0 b.join0 * Assn.list pJoin1 b.join1 *
      Assn.list pEnt0 b.enter0 * Assn.list pEnt1 b.enter1 *
      Assn.list pSel b.sel * Assn.list pSph0 b.sph0Words * Assn.list pSph1 b.sph1Words *
      Assn.list pInV0 b.inV0.flatten * Assn.list pInV1 b.inV1.flatten *
      Assn.list pInE0 b.inE0.flatten * Assn.list pInE1 b.inE1.flatten *
      Assn.list pCV0 b.coreV0 * Assn.list pCV1 b.coreV1 *
      Assn.list pCE0 b.coreE0 * Assn.list pCE1 b.coreE1 *
      Assn.list pHost b.hostEnc *
      Assn.list pOut (encParts ps) * Assn.list hp [pOut, (encParts ps).length]

/-- Cost of `lpPackBandWords`: strictly linear in `(encParts (lpBandParts b)).length + 1`. -/
def lpPackBandWordsCost (b : PlanarBandPackInput) : ℕ :=
  150 * (encParts (lpBandParts b)).length + 2400

end

private lemma lpPackBandWords_cost_le (nP sA sB1 sB2 nIn W : ℕ)
    (hW : W = nP + 2 + (sA + 1) + (sB1 + sB2 + 4))
    (hnP : nIn ≤ nP) :
    (45 * sA + 1200) + (45 * sB1 + 120 * nIn + 350) + (45 * sB2 + 600) + 160 ≤ 150 * W + 2400 := by
  wr_omega

set_option maxHeartbeats 4000000 in
/-- **`lpPackBandWords`**: packs all 13 groups of `BandSphereData.parts`
(`planarPicturePartsDet` / `planarPictureWordsDet`) into `encParts (lpBandParts b)` at `pOut`,
stores `[pOut, out.length]` at `hp`, and returns `out.length` in strictly linear time
`O((encParts (lpBandParts b)).length + 1)`. -/
public theorem lpPackBandWords_meets {w : ℕ} {p : Program} {fn packA packB1 packB2 : ℕ}
    (hp : p.procs[fn]? = some (lpPackBandWords packA packB1 packB2))
    (hA : Meets w p packA ((lpPackBandPartsASpec w).withCost fun b _ => lpPackBandPartsACost b))
    (hB1 : Meets w p packB1 ((lpPackBandPartsB1Spec w).withCost fun b _ => lpPackBandPartsB1Cost b))
    (hB2 : Meets w p packB2 ((lpPackBandPartsB2Spec w).withCost fun b _ => lpPackBandPartsB2Cost b)) :
    Meets w p fn ((lpPackBandWordsSpec w).withCost fun b _ => lpPackBandWordsCost b) := by
  sep_enter b with hVL hpPA hpPB hpL hpOut hhp hpZ hpVo hpEo hpC0 hpC1 hpJ0 hpJ1 hpE0 hpE1 hpSl
    hpS0 hpS1 hpIV0 hpIV1 hpIE0 hpIE1 hpCV0 hpCV1 hpCE0 hpCE1 hpH hg hh0 hh1 hr0 hr1 h20
  dsimp only [lpPackBandWordsCost] at *
  have hE0 := hVL.2.2.2.2.2.2.2.1
  have hE1 := hVL.2.2.2.2.2.2.2.2.1
  have hjCEq : 13 + 2 * b.inV0.length + 2 * b.inV1.length =
      13 + b.inV0.length + b.inV1.length + b.inE0.length + b.inE1.length := by wr_omega
  have hpsL : (lpBandParts b).length =
      13 + b.inV0.length + b.inV1.length + b.inE0.length + b.inE1.length + 7 := by
    have h1 := lpBandParts_length b; wr_omega
  have hW_decomp := lpBandParts_encParts_length b
  have hps0 : partStart (lpBandParts b) 0 = (lpBandParts b).length + 2 :=
    partStart_zero (lpBandParts b)
  have hpsFull : partStart (lpBandParts b) (lpBandParts b).length = (encParts (lpBandParts b)).length :=
    partStart_full (lpBandParts b)
  have hcost : lpPackBandPartsACost b + lpPackBandPartsB1Cost b + lpPackBandPartsB2Cost b + 160 ≤
      150 * (encParts (lpBandParts b)).length + 2400 := by
    dsimp only [lpPackBandPartsACost, lpPackBandPartsB1Cost, lpPackBandPartsB2Cost]
    have hnIn : b.inV0.length + b.inV1.length + b.inE0.length + b.inE1.length ≤
        (lpBandParts b).length := by
      have h1 := lpBandParts_length b; wr_omega
    exact lpPackBandWords_cost_le (lpBandParts b).length
      (b.zMask.length + b.voutMask.length + b.eoutMask.length +
       b.cut0.length + b.cut1.length + b.join0.length + b.join1.length +
       b.enter0.length + b.enter1.length + b.sel.length +
       b.sph0Words.length + b.sph1Words.length)
      (b.inV0.flatten.length + b.inV1.flatten.length +
       b.inE0.flatten.length + b.inE1.flatten.length)
      (b.coreV0.length + b.coreV1.length + b.coreE0.length + b.coreE1.length +
       b.hostEnc.length)
      (b.inV0.length + b.inV1.length + b.inE0.length + b.inE1.length)
      (encParts (lpBandParts b)).length (by wr_omega) hnIn
  sep_words
  sep_apply (show Assn.list pLens (lpBandLens b) =
      Assn.list pLens [b.n, b.m, b.g, b.cut0.length, b.cut1.length, b.sel.length,
        b.sph0Words.length, b.sph1Words.length, b.inV0.length, b.inV1.length,
        b.hostEnc.length, b.hole0, b.hole1, b.rev0, b.rev1] from rfl)
  sep_step; subst nL0
  sep_step; subst nL1
  sep_apply (show Assn.list pLens [b.n, b.m, b.g, b.cut0.length, b.cut1.length, b.sel.length,
      b.sph0Words.length, b.sph1Words.length, b.inV0.length, b.inV1.length,
      b.hostEnc.length, b.hole0, b.hole1, b.rev0, b.rev1] = Assn.list pLens (lpBandLens b) from rfl)
  sep_step; rw [hjCEq] at hjC; subst jC
  sep_step; rw [← hpsL] at hnParts; subst nParts
  sep_apply (show Assn.free pOut (encParts (lpBandParts b)).length =
      Assn.list pOut (List.replicate ((lpBandParts b).length + 2) 0) *
      Assn.free (pOut + partStart (lpBandParts b) 0)
        ((encParts (lpBandParts b)).length - partStart (lpBandParts b) 0) by
    have h := assn_encParts_init pOut (lpBandParts b) 0
    simpa using h)
  sep_step
  rw [l131EncHdrPref_set_zero (lpBandParts b)]
  sep_apply (show Assn.list pOut (l131EncHdrPref (lpBandParts b) 0) =
      Assn.list pOut (l131EncHdrPref (lpBandParts b) 0) *
      Assn.list (pOut + ((lpBandParts b).length + 2)) ((lpBandParts b).take 0).flatten by simp)
  sep_step; rw [← hps0] at hcur; subst cur
  sep_step from b
  sep_apply (show Assn.list pPtrsB [b.pInV0, b.pInV1, b.pInE0, b.pInE1, b.pCV0, b.pCV1, b.pCE0, b.pCE1, b.pHost] =
      Assn.list pPtrsB [b.pInV0, b.pInV1, b.pInE0, b.pInE1] *
      Assn.list (pPtrsB + 4) [b.pCV0, b.pCV1, b.pCE0, b.pCE1, b.pHost] by
    rw [show [b.pInV0, b.pInV1, b.pInE0, b.pInE1, b.pCV0, b.pCV1, b.pCE0, b.pCE1, b.pHost] =
        [b.pInV0, b.pInV1, b.pInE0, b.pInE1] ++ [b.pCV0, b.pCV1, b.pCE0, b.pCE1, b.pHost] from rfl,
      Assn.list_append]; rfl)
  sep_step from b
  sep_step from b
  sep_apply (show Assn.list pPtrsB [b.pInV0, b.pInV1, b.pInE0, b.pInE1] *
      Assn.list (pPtrsB + 4) [b.pCV0, b.pCV1, b.pCE0, b.pCE1, b.pHost] =
      Assn.list pPtrsB [b.pInV0, b.pInV1, b.pInE0, b.pInE1, b.pCV0, b.pCV1, b.pCE0, b.pCE1, b.pHost] by
    rw [show [b.pInV0, b.pInV1, b.pInE0, b.pInE1, b.pCV0, b.pCV1, b.pCE0, b.pCE1, b.pHost] =
        [b.pInV0, b.pInV1, b.pInE0, b.pInE1] ++ [b.pCV0, b.pCV1, b.pCE0, b.pCE1, b.pHost] from rfl,
      Assn.list_append]; rfl)
  subst cur_2
  have hhdrL : (l131EncHdrPref (lpBandParts b) (lpBandParts b).length).length =
      (lpBandParts b).length + 2 := l131EncHdrPref_length (lpBandParts b) (by wr_omega)
  sep_step
  rw [l131EncHdrPref_set_step (lpBandParts b) le_rfl]
  sep_apply (assn_encParts_finish pOut (lpBandParts b))
  sep_step
  sep_step
  sep_apply (show Assn.list hp_1
      (((List.replicate 2 0).set 0 pOut).set 1 (partStart (lpBandParts b) (lpBandParts b).length)) =
      Assn.list hp_1 [pOut, (encParts (lpBandParts b)).length] by rw [hpsFull]; rfl)
  sep_run

end MinorDecomp
