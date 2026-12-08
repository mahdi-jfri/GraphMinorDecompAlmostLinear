/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoGlueHostLists
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSpherePaste
public import MinorDecomp.Nest.BandAlgoLetterCrossRunSphereHelpers
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (e) Crosscap Host Cycle Paste (`BandAlgoLetterCrossRunHostPaste`)

Word-RAM procedure `lcRunHostPaste`: computes the three alignment flags `[xA, xR, xN]` via
`lcCrossHostFlags`, populates `pTrack` with `[0, 2, 16] ++ range farA.F ++ range farR.F ++
range nearM.F` via three calls to `lcRunRange`, and pastes the three pieces onto `B_host` via
`lhRunPasteRing` (5 calls total).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep MinorDecomp.Nest MinorDecomp.Wram

@[expose] public section

/-- Compute `[xA, xR, xN]`, build the tracking array `pTrack`, and run `lhRunPasteRing` with
`k = 3` (`farA`, `farR`, `nearM`). Writes `pFinal` (`H_map.encode`) into `mem[pOutPtr]`, leaves
`mpA`, `mpR`, `mpN` at `pTrack + 3`, `pTrack + 3 + farAF`, `pTrack + 3 + farAF + farRF`, and
returns the updated bump pointer `hpOut`. -/
wram_def lcRunHostPaste (crossHostFlags rangeP pasteRingP : ℕ)
    (pXb, lenXb, w2Start, s1Start, c0, c1, c3, pFlat, pOffs,
     pAT0, pAT1, bdryA, farAF, pEncA,
     pRT0, pRT1, bdryR, farRF, pEncR,
     pNT0, pNT1, pNLb, nearF, fOutNear, pEncN,
     pB, pTrack, hp0, pOutPtr, pScr) {
  pPieces := pScr
  pXs := pPieces + 3
  pLens := pXs + 3
  d0 := crossHostFlags(pXb, lenXb, w2Start, s1Start, c0, c1, c3, pFlat, pOffs,
    pAT0, pAT1, bdryA, pRT0, pRT1, bdryR, pNT0, pNT1, pNLb, nearF, fOutNear, pXs)
  mem[pPieces + 0] := pEncA
  mem[pPieces + 1] := pEncR
  mem[pPieces + 2] := pEncN
  mem[pLens + 0] := farAF
  mem[pLens + 1] := farRF
  mem[pLens + 2] := nearF
  mem[pTrack + 0] := 0
  mem[pTrack + 1] := 2
  mem[pTrack + 2] := 16
  d1 := rangeP(farAF, pTrack + 3)
  d2 := rangeP(farRF, pTrack + 3 + farAF)
  d3 := rangeP(nearF, pTrack + 3 + farAF + farRF)
  hpOut := pasteRingP(pB, 3, pPieces, pXs, pLens, 0, pTrack, hp0, pOutPtr)
  return hpOut
}

/-- Pure input record for `lcRunHostPaste`. -/
structure LcRunHostPasteIn where
  flags : CrossHostFlagsInput
  B : NodeMap
  rem : ℕ

/-- The 3-piece list `[(0, farA, xA), (2, farR, xR), (16, nearM, xN)]` pasted onto `B`. -/
def LcRunHostPasteIn.pcs (x : LcRunHostPasteIn) : List (ℕ × NodeMap × ℕ) :=
  let f := x.flags
  let rA := (lcBankSeg f.Xb f.w2Start f.c0).length
  let rR := (lcBankSeg f.Xb f.s1Start f.c0).length
  let xA := (f.farA.faceStep^[rA] f.farA_bdry).1
  let xR := (f.farR.faceStep^[rR] f.farR_bdry).1
  let xN := lcAlignFlag f.nearM f.fOut_near f.c1 ((f.sR ++ [f.c3]).headD 0)
  [(0, f.farA, xA), (2, f.farR, xR), (16, f.nearM, xN)]

/-- Track length `3 + farA.F + farR.F + nearM.F`. -/
def LcRunHostPasteIn.trackLen (x : LcRunHostPasteIn) : ℕ :=
  3 + x.flags.farA.F + x.flags.farR.F + x.flags.nearM.F

/-- Heap space bound for `lcRunHostPaste`. -/
def lcRunHostPasteSpace (x : LcRunHostPasteIn) : ℕ :=
  lhRunPasteRingSpace x.B x.pcs

/-- Linear cost of `lcRunHostPaste`. -/
def lcRunHostPasteCost (x : LcRunHostPasteIn) : ℕ :=
  lcCrossHostFlagsCost x.flags.Xb.length x.flags.nearM.F +
    35 * (x.flags.farA.F + x.flags.farR.F + x.flags.nearM.F) +
    3 * (700 * lhRunPasteTotF x.B x.pcs + 120 * x.trackLen + 1120) + 600

/-- Specification of `lcRunHostPaste`. -/
def lcRunHostPasteSpec (w : ℕ) : Spec LcRunHostPasteIn where
  pre := fun x args =>
    let f := x.flags
    let pcs := x.pcs
    let totF := lhRunPasteTotF x.B pcs
    let space := lcRunHostPasteSpace x
    ⨆ (pXb : ℕ) (pFlat : ℕ) (pOffs : ℕ)
      (pAT0 : ℕ) (pAT1 : ℕ) (pEncA : ℕ)
      (pRT0 : ℕ) (pRT1 : ℕ) (pEncR : ℕ)
      (pNT0 : ℕ) (pNT1 : ℕ) (pNLb : ℕ) (pEncN : ℕ)
      (pB : ℕ) (pTrack : ℕ) (hp0 : ℕ) (pOutPtr : ℕ) (pScr : ℕ),
      ⌜args = [pXb, f.Xb.length, f.w2Start, f.s1Start, f.c0, f.c1, f.c3, pFlat, pOffs,
          pAT0, pAT1, f.farA_bdry.1, f.farA.F, pEncA,
          pRT0, pRT1, f.farR_bdry.1, f.farR.F, pEncR,
          pNT0, pNT1, pNLb, f.nearM.F, f.fOut_near.1, pEncN,
          pB, pTrack, hp0, pOutPtr, pScr] ∧
        f.Xb.idxOf f.w2Start < f.Xb.length ∧ f.Xb.idxOf f.s1Start < f.Xb.length ∧
        f.Xb.idxOf f.c0 < f.Xb.length ∧
        f.edgesOffs.length = 7 ∧
        (f.edgesFlat.drop (f.edgesOffs.getD 4 0)).take
          (f.edgesOffs.getD 5 0 - f.edgesOffs.getD 4 0) = f.sR ∧
        f.edgesOffs.getD 4 0 ≤ f.edgesOffs.getD 5 0 ∧
        f.edgesOffs.getD 5 0 ≤ f.edgesFlat.length ∧
        f.farA.F ≤ f.capA ∧ f.farR.F ≤ f.capR ∧ f.nearM.F ≤ f.capN ∧
        LhRunPasteRingValid x.B pcs ∧ 16 ≤ x.B.F ∧
        pXb + f.Xb.length < 2 ^ w ∧ pFlat + f.edgesFlat.length < 2 ^ w ∧ pOffs + 7 < 2 ^ w ∧
        pAT0 + f.capA < 2 ^ w ∧ pAT1 + f.capA < 2 ^ w ∧ pEncA + 1 + 4 * f.farA.F < 2 ^ w ∧
        pRT0 + f.capR < 2 ^ w ∧ pRT1 + f.capR < 2 ^ w ∧ pEncR + 1 + 4 * f.farR.F < 2 ^ w ∧
        pNT0 + f.capN < 2 ^ w ∧ pNT1 + f.capN < 2 ^ w ∧ pNLb + f.capN < 2 ^ w ∧
        pEncN + 1 + 4 * f.nearM.F < 2 ^ w ∧
        pB + 1 + 4 * x.B.F < 2 ^ w ∧ pTrack + x.trackLen < 2 ^ w ∧
        hp0 + space + x.rem < 2 ^ w ∧ pOutPtr + 1 < 2 ^ w ∧ pScr + 9 < 2 ^ w ∧
        2 * totF + 2 < 2 ^ w ∧
        f.w2Start < 2 ^ w ∧ f.s1Start < 2 ^ w ∧ f.c0 < 2 ^ w ∧
        f.c1 + 1 < 2 ^ w ∧ f.c3 + 1 < 2 ^ w ∧ ((f.sR ++ [f.c3]).headD 0) + 1 < 2 ^ w ∧
        16 < 2 ^ w⌝ *
      Assn.list pXb f.Xb * Assn.list pFlat f.edgesFlat * Assn.list pOffs f.edgesOffs *
      Assn.list pAT0 (tab f.capA f.farA.t0N) * Assn.list pAT1 (tab f.capA f.farA.t1N) *
      Assn.list pEncA f.farA.encode *
      Assn.list pRT0 (tab f.capR f.farR.t0N) * Assn.list pRT1 (tab f.capR f.farR.t1N) *
      Assn.list pEncR f.farR.encode *
      Assn.list pNT0 (tab f.capN f.nearM.t0N) * Assn.list pNT1 (tab f.capN f.nearM.t1N) *
      Assn.list pNLb (tab f.capN f.nearM.labN) * Assn.list pEncN f.nearM.encode *
      Assn.list pB x.B.encode *
      Assn.free pTrack x.trackLen *
      Assn.free hp0 (space + x.rem) *
      Assn.free pOutPtr 1 *
      Assn.free pScr 9
  post := fun x args ret =>
    let f := x.flags
    let pcs := x.pcs
    let res := letterPasteRingDet x.B pcs
    let space := lcRunHostPasteSpace x
    ⨆ (pXb : ℕ) (pFlat : ℕ) (pOffs : ℕ)
      (pAT0 : ℕ) (pAT1 : ℕ) (pEncA : ℕ)
      (pRT0 : ℕ) (pRT1 : ℕ) (pEncR : ℕ)
      (pNT0 : ℕ) (pNT1 : ℕ) (pNLb : ℕ) (pEncN : ℕ)
      (pB : ℕ) (pTrack : ℕ) (hp0 : ℕ) (pOutPtr : ℕ) (pScr : ℕ)
      (pFinal : ℕ) (junk : Assn),
      ⌜args = [pXb, f.Xb.length, f.w2Start, f.s1Start, f.c0, f.c1, f.c3, pFlat, pOffs,
          pAT0, pAT1, f.farA_bdry.1, f.farA.F, pEncA,
          pRT0, pRT1, f.farR_bdry.1, f.farR.F, pEncR,
          pNT0, pNT1, pNLb, f.nearM.F, f.fOut_near.1, pEncN,
          pB, pTrack, hp0, pOutPtr, pScr] ∧
        hp0 ≤ ret ∧ ret ≤ hp0 + space ∧
        pFinal + res.1.encode.length ≤ ret ∧
        Assn.list pFinal res.1.encode * junk ≤ Assn.block hp0 (ret - hp0)⌝ *
      Assn.list pXb f.Xb * Assn.list pFlat f.edgesFlat * Assn.list pOffs f.edgesOffs *
      Assn.list pAT0 (tab f.capA f.farA.t0N) * Assn.list pAT1 (tab f.capA f.farA.t1N) *
      Assn.list pEncA f.farA.encode *
      Assn.list pRT0 (tab f.capR f.farR.t0N) * Assn.list pRT1 (tab f.capR f.farR.t1N) *
      Assn.list pEncR f.farR.encode *
      Assn.list pNT0 (tab f.capN f.nearM.t0N) * Assn.list pNT1 (tab f.capN f.nearM.t1N) *
      Assn.list pNLb (tab f.capN f.nearM.labN) * Assn.list pEncN f.nearM.encode *
      Assn.list pB x.B.encode *
      Assn.block pTrack 3 *
      Assn.list (pTrack + 3) ((List.range f.farA.F).map (res.2.2.getD 0 id)) *
      Assn.list (pTrack + 3 + f.farA.F) ((List.range f.farR.F).map (res.2.2.getD 1 id)) *
      Assn.list (pTrack + 3 + f.farA.F + f.farR.F) ((List.range f.nearM.F).map (res.2.2.getD 2 id)) *
      Assn.list pFinal res.1.encode *
      Assn.free ret (hp0 + space + x.rem - ret) *
      Assn.list pOutPtr [pFinal] *
      Assn.block pScr 9 *
      junk

end

private lemma trackBuf_three (B : NodeMap) (q0 q1 q2 x0 x1 x2 : ℕ) (M0 M1 M2 : NodeMap) :
    let pcs := [(q0, M0, x0), (q1, M1, x1), (q2, M2, x2)]
    let slots := [List.range M0.F, List.range M1.F, List.range M2.F]
    let res := letterPasteRingDet B pcs
    lhRunPasteTrackBuf B pcs [] slots 3 =
      [res.2.1 q0, res.2.1 q1, res.2.1 q2] ++
      (List.range M0.F).map (res.2.2.getD 0 id) ++
      (List.range M1.F).map (res.2.2.getD 1 id) ++
      (List.range M2.F).map (res.2.2.getD 2 id) := by
  dsimp only [lhRunPasteTrackBuf, lhRunPasteTrackActive]
  have hpref : lhRunPastePref B [(q0, M0, x0), (q1, M1, x1), (q2, M2, x2)] 3 =
      letterPasteRingDet B [(q0, M0, x0), (q1, M1, x1), (q2, M2, x2)] := by
    simp [lhRunPastePref, letterPasteRingDet]
  rw [hpref]
  simp [List.range_succ, List.append_assoc]

set_option maxHeartbeats 2400000 in
public theorem lcRunHostPaste_meets {w : ℕ} {p : Program}
    {fn crossHostFlags rangeP pasteRingP : ℕ}
    (hp : p.procs[fn]? = some (lcRunHostPaste crossHostFlags rangeP pasteRingP))
    (hFlags : Meets w p crossHostFlags ((lcCrossHostFlagsSpec w).withCost fun x _ =>
      lcCrossHostFlagsCost x.Xb.length x.nearM.F))
    (hRange : Meets w p rangeP ((lcRunRangeSpec w).withCost fun k _ => lcRunRangeCost k))
    (hPaste : Meets w p pasteRingP ((lhRunPasteRingSpec w).withCost fun x _ =>
      lhRunPasteRingCost x)) :
    Meets w p fn ((lcRunHostPasteSpec w).withCost fun x _ => lcRunHostPasteCost x) := by
  sep_enter x with hw2s hs1s hc0 hoffL hsR hoff45 hoff5F hcapA hcapR hcapN hRingV hBF16
    hpXb hpFl hpOf hpAT0 hpAT1 hpEA hpRT0 hpRT1 hpER hpNT0 hpNT1 hpNL hpEN
    hpB hpTr hhp hpOut hpScr htotF hw2w hs1w hc0w hc1w hc3w hsRw hw16
  rcases x with ⟨f, B, rem⟩
  dsimp only [LcRunHostPasteIn.pcs, LcRunHostPasteIn.trackLen, lcRunHostPasteSpace,
    lcRunHostPasteCost] at *
  wr_set rA := (lcBankSeg f.Xb f.w2Start f.c0).length
  wr_set rR := (lcBankSeg f.Xb f.s1Start f.c0).length
  wr_set xA := (f.farA.faceStep^[rA] f.farA_bdry).1
  wr_set xR := (f.farR.faceStep^[rR] f.farR_bdry).1
  wr_set xN := lcAlignFlag f.nearM f.fOut_near f.c1 ((f.sR ++ [f.c3]).headD 0)
  wr_set pcs : List (ℕ × NodeMap × ℕ) := [(0, f.farA, xA), (2, f.farR, xR), (16, f.nearM, xN)]
  wr_set slots : List (List ℕ) := [List.range f.farA.F, List.range f.farR.F, List.range f.nearM.F]
  wr_set res := letterPasteRingDet B pcs
  -- Split `pScr` (9 = 3 + 3 + 3) and `pTrack` (3 + farA.F + farR.F + nearM.F)
  sep_apply (show Assn.free pScr 9 =
      Assn.list pScr [0, 0, 0] * Assn.free (pScr + 3) 3 * Assn.list (pScr + 3 + 3) [0, 0, 0] by
    have h9 : (9 : ℕ) = 3 + 3 + 3 := rfl
    rw [h9, Assn.free, List.replicate_add, List.replicate_add, Assn.list_append, Assn.list_append]
    simp only [Assn.free, List.length_append, List.length_cons, List.length_nil,
      show List.replicate 3 0 = [0, 0, 0] from rfl, Nat.add_assoc])
  sep_apply (show Assn.free pTrack (3 + f.farA.F + f.farR.F + f.nearM.F) =
      Assn.list pTrack [0, 0, 0] *
      Assn.free (pTrack + 3) f.farA.F *
      Assn.free (pTrack + 3 + f.farA.F) f.farR.F *
      Assn.free (pTrack + 3 + f.farA.F + f.farR.F) f.nearM.F by
    simp only [Assn.free, List.replicate_add, Assn.list_append, List.length_replicate,
      List.replicate_succ, List.replicate_zero, Nat.add_assoc]
    ac_rfl)
  -- 1. Compute `[xA, xR, xN]` at `pScr + 3`
  sep_step; sep_step; sep_step
  sep_step from f
  -- 2. Fill `pPieces`, `pLens`, and `pTrack[0..2]`
  sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step
  -- 3. Populate the three `List.range` slices
  sep_step from f.farA.F
  sep_step from f.farR.F
  sep_step from f.nearM.F
  -- Combine `pTrack` into `[0, 2, 16] ++ [] ++ slots.flatten` and pieces into `lhRunPieceMapsAssn`
  sep_apply (show
      Assn.list pTrack [0, 2, 16] *
      Assn.list (pTrack + 3) (List.range f.farA.F) *
      Assn.list (pTrack + 3 + f.farA.F) (List.range f.farR.F) *
      Assn.list (pTrack + 3 + f.farA.F + f.farR.F) (List.range f.nearM.F) =
      Assn.list pTrack ((pcs.map fun pc => pc.1) ++ [] ++ slots.flatten) by
    simp only [pcs, slots, List.map_cons, List.map_nil, List.append_nil, List.flatten_cons,
      List.flatten_nil, ← List.append_assoc, Assn.list_append, List.length_append,
      show ([0, 2, 16] : List ℕ).length = 3 from rfl, List.length_range, Nat.add_assoc])
  sep_apply (show
      Assn.list pEncA f.farA.encode * Assn.list pEncR f.farR.encode * Assn.list pEncN f.nearM.encode =
      lhRunPieceMapsAssn [pEncA, pEncR, pEncN] pcs by
    simp only [lhRunPieceMapsAssn, pcs]; ac_rfl)
  -- 4. Call `lhRunPasteRing`
  let pin : LhRunPasteRingInput :=
    { B := B, pcs := pcs, extras := [], slots := slots, piecePtrs := [pEncA, pEncR, pEncN], rem := rem }
  have hpcsL : pcs.length = 3 := rfl
  have hpcsPos : 0 < pin.pcs.length := by simp [pin, pcs]
  have hslotsL : slots.length = 3 := rfl
  have hptrsL : ([pEncA, pEncR, pEncN] : List ℕ).length = 3 := rfl
  have hex : ∀ z ∈ pin.extras, z ≤ pin.B.F := by simp [pin]
  have hpc1 : ∀ pc ∈ pcs, pc.1 ≤ B.F := by
    intro pc hpc; simp only [pcs, List.mem_cons, List.not_mem_nil, or_false] at hpc
    rcases hpc with rfl | rfl | rfl <;> wr_omega
  have hslot_le : ∀ i (hi : i < pcs.length), ∀ z ∈ slots.getD i [], z ≤ (pcs[i]'hi).2.1.F := by
    intro i hi z hz
    match i with
    | 0 => simp only [slots, List.getD_cons_zero, List.mem_range] at hz; exact le_of_lt hz
    | 1 => simp only [slots, List.getD_cons_succ, List.getD_cons_zero, List.mem_range] at hz; exact le_of_lt hz
    | 2 => simp only [slots, List.getD_cons_succ, List.getD_cons_zero, List.mem_range] at hz; exact le_of_lt hz
    | i + 3 => simp [hpcsL] at hi
  have hptr_w : ∀ i (hi : i < pcs.length),
      ([pEncA, pEncR, pEncN] : List ℕ).getD i 0 + 1 + 4 * (pcs[i]'hi).2.1.F < 2 ^ w := by
    intro i hi
    match i with
    | 0 => exact hpEA
    | 1 => exact hpER
    | 2 => exact hpEN
    | i + 3 => simp [hpcsL] at hi
  have htrLen : lhRunPasteTrackLen pin.pcs pin.extras pin.slots =
      3 + f.farA.F + f.farR.F + f.nearM.F := by
    simp [pin, lhRunPasteTrackLen, pcs, slots]; wr_omega
  have hpScr_pcs : pScr + 3 + pin.pcs.length < 2 ^ w := by simp only [pin, hpcsL]; wr_omega
  have hpLens_pcs : pLens + pin.pcs.length < 2 ^ w := by simp only [pin, hpcsL]; wr_omega
  sep_step from pin
  -- Unpack piece maps and split `pTrack` back into `block pTrack 3 * mpA * mpR * mpN`
  sep_apply (show lhRunPieceMapsAssn [pEncA, pEncR, pEncN] pcs =
      Assn.list pEncA f.farA.encode * Assn.list pEncR f.farR.encode * Assn.list pEncN f.nearM.encode by
    simp only [lhRunPieceMapsAssn, pcs]; ac_rfl)
  sep_apply (show Assn.list pTrack (lhRunPasteTrackBuf B pcs [] slots pcs.length) =
      Assn.list pTrack [res.2.1 0, res.2.1 2, res.2.1 16] *
      Assn.list (pTrack + 3) ((List.range f.farA.F).map (res.2.2.getD 0 id)) *
      Assn.list (pTrack + 3 + f.farA.F) ((List.range f.farR.F).map (res.2.2.getD 1 id)) *
      Assn.list (pTrack + 3 + f.farA.F + f.farR.F) ((List.range f.nearM.F).map (res.2.2.getD 2 id)) by
    rw [hpcsL, trackBuf_three B 0 2 16 xA xR xN f.farA f.farR f.nearM]
    simp only [res, pcs, Assn.list_append, List.length_append,
      show ([res.2.1 0, res.2.1 2, res.2.1 16] : List ℕ).length = 3 from rfl,
      List.length_map, List.length_range, Nat.add_assoc])
  sep_apply (Assn.list_le_block (a := pTrack) (l := [res.2.1 0, res.2.1 2, res.2.1 16]) (n := 3) rfl)
  -- Fold `pScr` (3 + 3 + 3 = 9)
  sep_apply (Assn.list_le_block (a := pScr) (l := [pEncA, pEncR, pEncN]) (n := 3) rfl)
  sep_apply (Assn.list_le_block (a := pScr + 3) (l := pcs.map fun pc => pc.2.2) (n := 3) rfl)
  sep_apply (Assn.list_le_block (a := pScr + 3 + 3) (l := slots.map List.length) (n := 3)
    (by simp [slots]))
  sep_apply (show Assn.block pScr 3 * Assn.block (pScr + 3) 3 * Assn.block (pScr + 3 + 3) 3 =
      Assn.block pScr 9 by
    rw [← Assn.block_add pScr 3 3, Nat.add_assoc pScr 3 3, ← Assn.block_add pScr (3 + 3) 3])
  have hCostAux : lhRunPasteRingCost pin + lcRunRangeCost f.farA.F + lcRunRangeCost f.farR.F +
      lcRunRangeCost f.nearM.F ≤
      35 * (f.farA.F + f.farR.F + f.nearM.F) +
      3 * (700 * lhRunPasteTotF B pcs + 120 * (3 + f.farA.F + f.farR.F + f.nearM.F) + 1120) + 250 := by
    simp only [lhRunPasteRingCost, lcRunRangeCost, htrLen]
    dsimp only [pin, pcs, List.length_cons, List.length_nil]
    wr_omega
  dsimp only [lcRunHostPasteSpec, LcRunHostPasteIn.pcs, LcRunHostPasteIn.trackLen,
    lcRunHostPasteSpace, lcRunHostPasteCost]
  sep_run
  · rw [hpLens]; simp [pin, slots]

end MinorDecomp
