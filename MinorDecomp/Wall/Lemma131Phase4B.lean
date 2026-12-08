module

public import MinorDecomp.Wall.Lemma131WorkDriver
public import MinorDecomp.Wall.Lemma131RadialsAlgo
import MinorDecomp.Wram.FastArithHook

/-!
# Word-RAM Phase-4B Working Rendition, Cycles, Radial paths, and Marked-Rows Drivers for Lemma 13.1

Composes the remaining Phase-4 verified primitives from `Lemma131WorkDriver`, `Lemma131RingsAlgo`,
and `Lemma131RadialsAlgo` for **Lemma 13.1** (`lem:wall-state`, Section 13) of
M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time*
(version of November 27, 2026) into three small sub-drivers (each at most 20 statements and at most
3 procedure calls):

- `l131Phase4WorkRend`: invokes `workEmitRendHead` and `emitWorkOrdCells`, then appends the trailing
  `center = 0` word to emit `R_work.encode` verbatim.
- `l131Phase4Rings`: unpacks the four reusable wall-tracing scratch buffers from `pScr4` and invokes
  `liftAllRings` to emit `encodeCycles C_work`.
- `l131Phase4RadialsRows`: allocates `pIdE, pRM, pPwork, pRows`, runs `fillIdArr`, initializes
  `pRM`, and invokes `buildAllRadials` and `emitMarkedRows` to emit `Transaction.encode P_work` and
  `encList rows`.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

private lemma free_split_p4b (a m n : ℕ) :
    Assn.free a (m + n) = Assn.free a m * Assn.free (a + m) n := by
  simp only [Assn.free, List.replicate_add, Assn.list_append, List.length_replicate]

private lemma targets_succ_zero_split (f : ℕ → List ℕ) (k : ℕ) :
    targets (k + 1) f = f 0 ++ (targets (k + 1) f).drop (f 0).length := by
  have h : targets (k + 1) f = f 0 ++ ((List.range k).map (· + 1)).flatMap f := by
    change (List.range (k + 1)).flatMap f = _
    rw [List.range_succ_eq_map, List.flatMap_cons]
  conv_lhs => rw [h]
  conv_rhs => rw [h, List.drop_left]

/-! ## 1. `l131Phase4WorkRend`: Emit `R_work.encode` Verbatim -/

@[expose] public section

/-- Emit the non-vortex cells of `R_work` starting at `pos` via `emitOrdP`, then write the trailing
`center = 0` word at `pRwork + pos`, returning `lenRwork = pos + 1`. -/
wram_def l131Phase4WorkRendTail (emitOrdP : ℕ) (pOrd10, pRwork, pos) {
  pAnn := mem[pOrd10 + 0]; kAnn := mem[pOrd10 + 1]
  pPO := mem[pOrd10 + 2]; pPD := mem[pOrd10 + 3]
  pVO := mem[pOrd10 + 4]; pVD := mem[pOrd10 + 5]
  pWBOff := mem[pOrd10 + 6]; pWBDat := mem[pOrd10 + 7]
  pCF2 := mem[pOrd10 + 8]; pVTW := mem[pOrd10 + 9]
  pos := emitOrdP(pAnn, kAnn, pPO, pPD, pVO, pVD, pWBOff, pWBDat, pCF2, pVTW, pRwork, pos)
  mem[pRwork + pos] := 0
  pos := pos + 1
  return pos
}

structure L131WorkRendTailInput where
  (idxs cellFace vToWork pref : List ℕ)
  nC : ℕ
  (fP fV fE : ℕ → List ℕ)
  rem : ℕ
  (pAnn pPO pPD pVO pVD pWBO pWBD pCF2 pVTW : ℕ)

def L131WorkRendTailInput.ordEnc (s : L131WorkRendTailInput) : List ℕ :=
  (EmitWorkOrdInput.mk s.idxs s.nC s.fP s.fV s.fE s.cellFace s.vToWork s.pref 0).encoded s.idxs.length

def l131Phase4WorkRendTailSpec (w : ℕ) : Spec (L131WorkRendTailInput × ℕ × ℕ) where
  pre := fun (s, pOrd10, pRwork) args =>
    let k := s.idxs.length
    ⌜args = [pOrd10, pRwork, s.pref.length] ∧
      s.cellFace.length = s.nC ∧
      (∀ i ∈ s.idxs, i < s.nC ∧
        (∀ v ∈ s.fP i, v < s.vToWork.length) ∧
        (∀ v ∈ s.fV i, v < s.vToWork.length) ∧
        s.cellFace.getD i 0 < 2 ^ w) ∧
      s.ordEnc.length + 1 ≤ s.rem ∧
      pOrd10 + 10 < 2 ^ w ∧ pRwork + s.pref.length + s.rem < 2 ^ w ∧
      s.pAnn + k < 2 ^ w ∧ s.pPO + s.nC + 1 < 2 ^ w ∧ s.pPD + start s.fP s.nC < 2 ^ w ∧
      s.pVO + s.nC + 1 < 2 ^ w ∧ s.pVD + start s.fV s.nC < 2 ^ w ∧
      s.pWBO + (k + 1) + 1 < 2 ^ w ∧ s.pWBD + start s.fE (k + 1) < 2 ^ w ∧
      s.pCF2 + s.nC < 2 ^ w ∧ s.pVTW + s.vToWork.length < 2 ^ w⌝ *
    Assn.list pOrd10 [s.pAnn, k, s.pPO, s.pPD, s.pVO, s.pVD, s.pWBO, s.pWBD, s.pCF2, s.pVTW] *
    Assn.list s.pAnn s.idxs *
    Assn.adj s.pPO s.pPD s.nC s.fP * Assn.adj s.pVO s.pVD s.nC s.fV *
    Assn.adj s.pWBO s.pWBD (k + 1) s.fE *
    Assn.list s.pCF2 s.cellFace * Assn.list s.pVTW s.vToWork *
    Assn.list pRwork s.pref * Assn.free (pRwork + s.pref.length) s.rem
  post := fun (s, pOrd10, pRwork) args ret =>
    let k := s.idxs.length
    let out := (s.pref ++ s.ordEnc) ++ [0]
    ⌜args = [pOrd10, pRwork, s.pref.length] ∧ ret = out.length⌝ *
    Assn.list pOrd10 [s.pAnn, k, s.pPO, s.pPD, s.pVO, s.pVD, s.pWBO, s.pWBD, s.pCF2, s.pVTW] *
    Assn.list s.pAnn s.idxs *
    Assn.adj s.pPO s.pPD s.nC s.fP * Assn.adj s.pVO s.pVD s.nC s.fV *
    Assn.adj s.pWBO s.pWBD (k + 1) s.fE *
    Assn.list s.pCF2 s.cellFace * Assn.list s.pVTW s.vToWork *
    Assn.list pRwork out * Assn.free (pRwork + out.length) (s.rem - (s.ordEnc.length + 1))

def l131Phase4WorkRendTailCost (ordLen kAnn : ℕ) : ℕ :=
  75 * ordLen + 70 * kAnn + 280

/-- Run `workEmitRendHead` and `l131Phase4WorkRendTail`, returning `lenRwork`. -/
wram_def l131Phase4WorkRend (emitHeadP workTailP : ℕ) (pM7, pC7, pOrd10, pRwork) {
  pVTW := mem[pOrd10 + 9]
  pos := emitHeadP(pM7, pC7, pVTW, pRwork)
  lenR := workTailP(pOrd10, pRwork, pos)
  return lenR
}

structure L131WorkRendInput where
  M_work0 : NodeMap
  (outerW fEW : ℕ)
  (omE ceV idxs cellFace vToWork : List ℕ)
  nC : ℕ
  (fP fV fE : ℕ → List ℕ)
  capR : ℕ
  (pWT0 pWT1 pWT2 pWLab pOm pCV pAnn pPO pPD pVO pVD pWBO pWBD pCF2 pVTW : ℕ)

def L131WorkRendInput.headIn (s : L131WorkRendInput) : WorkEmitHeadInput :=
  ⟨s.M_work0, s.outerW, s.fEW, s.idxs.length, s.omE, s.ceV, s.fE 0, s.vToWork,
   s.pWT0, s.pWT1, s.pWT2, s.pWLab, s.pOm, s.pCV, s.pWBD, s.capR⟩

def L131WorkRendInput.tailIn (s : L131WorkRendInput) : L131WorkRendTailInput :=
  ⟨s.idxs, s.cellFace, s.vToWork, s.headIn.headPref, s.nC, s.fP, s.fV, s.fE,
   s.capR - s.headIn.headPref.length, s.pAnn, s.pPO, s.pPD, s.pVO, s.pVD,
   s.pWBO, s.pWBD, s.pCF2, s.pVTW⟩

def L131WorkRendInput.fullEnc (s : L131WorkRendInput) : List ℕ :=
  (s.headIn.headPref ++ s.tailIn.ordEnc) ++ [0]

def l131Phase4WorkRendSpec (w : ℕ) : Spec (L131WorkRendInput × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (s, pM7, pC7, pOrd10, pRwork) args =>
    let k := s.idxs.length
    ⌜args = [pM7, pC7, pOrd10, pRwork] ∧
      (∀ z : Fin s.M_work0.F, ∃ v, s.M_work0.lab z = some v ∧
        v < s.vToWork.length ∧ s.vToWork.getD v 0 + 1 < 2 ^ w) ∧
      (∀ v ∈ s.omE, v < s.vToWork.length) ∧ (∀ v ∈ s.ceV, v < s.vToWork.length) ∧
      s.outerW < 2 ^ w ∧ k + 1 < 2 ^ w ∧ s.fEW < 2 ^ w ∧
      s.cellFace.length = s.nC ∧
      (∀ i ∈ s.idxs, i < s.nC ∧
        (∀ v ∈ s.fP i, v < s.vToWork.length) ∧
        (∀ v ∈ s.fV i, v < s.vToWork.length) ∧
        s.cellFace.getD i 0 < 2 ^ w) ∧
      s.fullEnc.length ≤ s.capR ∧
      pM7 + 7 < 2 ^ w ∧ pC7 + 7 < 2 ^ w ∧ pOrd10 + 10 < 2 ^ w ∧ pRwork + s.capR < 2 ^ w ∧
      s.pWT0 + s.M_work0.F < 2 ^ w ∧ s.pWT1 + s.M_work0.F < 2 ^ w ∧
      s.pWT2 + s.M_work0.F < 2 ^ w ∧ s.pWLab + s.M_work0.F < 2 ^ w ∧
      s.pOm + s.omE.length < 2 ^ w ∧ s.pCV + s.ceV.length < 2 ^ w ∧
      s.pAnn + k < 2 ^ w ∧ s.pPO + s.nC + 1 < 2 ^ w ∧ s.pPD + start s.fP s.nC < 2 ^ w ∧
      s.pVO + s.nC + 1 < 2 ^ w ∧ s.pVD + start s.fV s.nC < 2 ^ w ∧
      s.pWBO + (k + 1) + 1 < 2 ^ w ∧ s.pWBD + start s.fE (k + 1) < 2 ^ w ∧
      s.pCF2 + s.nC < 2 ^ w ∧ s.pVTW + s.vToWork.length < 2 ^ w⌝ *
    Assn.list pM7 [s.pWT0, s.pWT1, s.pWT2, s.pWLab, s.M_work0.F, s.outerW, s.fEW] *
    Assn.list pC7 [s.pOm, s.omE.length, s.pCV, s.ceV.length, s.pWBD, (s.fE 0).length, k] *
    Assn.list pOrd10 [s.pAnn, k, s.pPO, s.pPD, s.pVO, s.pVD, s.pWBO, s.pWBD, s.pCF2, s.pVTW] *
    Assn.list s.pWT0 (mapT0Table s.M_work0.toMap) * Assn.list s.pWT1 (mapT1Table s.M_work0.toMap) *
    Assn.list s.pWT2 (mapT2Table s.M_work0.toMap) * Assn.list s.pWLab (nodeMapLabTable s.M_work0) *
    Assn.list s.pOm s.omE * Assn.list s.pCV s.ceV * Assn.list s.pAnn s.idxs *
    Assn.adj s.pPO s.pPD s.nC s.fP * Assn.adj s.pVO s.pVD s.nC s.fV *
    Assn.adj s.pWBO s.pWBD (k + 1) s.fE *
    Assn.list s.pCF2 s.cellFace * Assn.list s.pVTW s.vToWork * Assn.free pRwork s.capR
  post := fun (s, pM7, pC7, pOrd10, pRwork) args ret =>
    let k := s.idxs.length
    ⌜args = [pM7, pC7, pOrd10, pRwork] ∧ ret = s.fullEnc.length⌝ *
    Assn.list pM7 [s.pWT0, s.pWT1, s.pWT2, s.pWLab, s.M_work0.F, s.outerW, s.fEW] *
    Assn.list pC7 [s.pOm, s.omE.length, s.pCV, s.ceV.length, s.pWBD, (s.fE 0).length, k] *
    Assn.list pOrd10 [s.pAnn, k, s.pPO, s.pPD, s.pVO, s.pVD, s.pWBO, s.pWBD, s.pCF2, s.pVTW] *
    Assn.list s.pWT0 (mapT0Table s.M_work0.toMap) * Assn.list s.pWT1 (mapT1Table s.M_work0.toMap) *
    Assn.list s.pWT2 (mapT2Table s.M_work0.toMap) * Assn.list s.pWLab (nodeMapLabTable s.M_work0) *
    Assn.list s.pOm s.omE * Assn.list s.pCV s.ceV * Assn.list s.pAnn s.idxs *
    Assn.adj s.pPO s.pPD s.nC s.fP * Assn.adj s.pVO s.pVD s.nC s.fV *
    Assn.adj s.pWBO s.pWBD (k + 1) s.fE *
    Assn.list s.pCF2 s.cellFace * Assn.list s.pVTW s.vToWork *
    Assn.list pRwork s.fullEnc * Assn.free (pRwork + s.fullEnc.length) (s.capR - s.fullEnc.length)

def l131Phase4WorkRendCost (capR kAnn : ℕ) : ℕ :=
  250 * capR + 100 * kAnn + 750

/-! ## 2. `l131Phase4Rings` and `l131Phase4RadialsRows` -/

/-- Unpack `[pCR, pCC, pDV, pDE]` from `pScr4` and invoke `liftAllRings`, returning `lenCwork`. -/
wram_def l131Phase4Rings (liftRingsP : ℕ) (pWD, sigma, pVTW, pETW, pScr4, pCwork) {
  pCR := mem[pScr4 + 0]; pCC := mem[pScr4 + 1]
  pDV := mem[pScr4 + 2]; pDE := mem[pScr4 + 3]
  lenC := liftRingsP(pWD, sigma, pVTW, pETW, pCR, pCC, pDV, pDE, pCwork)
  return lenC
}

structure L131RingsInput where
  pWD : ℕ
  d : WallDesc
  sigma : ℕ
  (vToWork eToWork : List ℕ)
  (pVTW pETW pCR pCC pDV pDE capC capV capCwork : ℕ)

def L131RingsInput.rings (s : L131RingsInput) : List Cycle :=
  (LiftAllRingsInput.mk s.pWD s.d s.sigma s.vToWork s.eToWork s.capC s.capV s.capCwork).rings s.sigma

def l131Phase4RingsSpec (w : ℕ) : Spec (L131RingsInput × ℕ × ℕ) where
  pre := fun (s, pScr4, pCwork) args =>
    let enc := encodeCycles s.rings
    ⌜args = [s.pWD, s.sigma, s.pVTW, s.pETW, pScr4, pCwork] ∧
      s.d.Fits w ∧ s.pWD + 13 < 2 ^ w ∧
      2 * (s.sigma + 4) + 2 < s.d.h ∧ 8 * s.d.h ≤ s.capC ∧
      (∀ r < s.sigma,
        let cs := layerCoords s.d.h (r + 4)
        WallCoordCycleValid s.d.gHV s.d.gHE s.d.gVV s.d.gVE s.eToWork s.d.Q s.d.rInt s.d.jInt
          (cs.map Prod.fst) (cs.map Prod.snd) ∧
        (layerRawEs s.d s.eToWork (r + 4)).length ≤ s.capV ∧
        (∀ v ∈ layerRawVs s.d (r + 4), v < s.vToWork.length)) ∧
      enc.length ≤ s.capCwork ∧
      pScr4 + 4 < 2 ^ w ∧ s.pVTW + s.vToWork.length < 2 ^ w ∧ s.pETW + s.eToWork.length < 2 ^ w ∧
      s.pCR + s.capC < 2 ^ w ∧ s.pCC + s.capC < 2 ^ w ∧
      s.pDV + s.capV < 2 ^ w ∧ s.pDE + s.capV < 2 ^ w ∧ pCwork + s.capCwork < 2 ^ w⌝ *
    s.d.assn s.pWD * Assn.list s.pVTW s.vToWork * Assn.list s.pETW s.eToWork *
    Assn.list pScr4 [s.pCR, s.pCC, s.pDV, s.pDE] *
    Assn.free s.pCR s.capC * Assn.free s.pCC s.capC *
    Assn.free s.pDV s.capV * Assn.free s.pDE s.capV * Assn.free pCwork s.capCwork
  post := fun (s, pScr4, pCwork) args ret =>
    let enc := encodeCycles s.rings
    ⌜args = [s.pWD, s.sigma, s.pVTW, s.pETW, pScr4, pCwork] ∧ ret = enc.length⌝ *
    s.d.assn s.pWD * Assn.list s.pVTW s.vToWork * Assn.list s.pETW s.eToWork *
    Assn.list pScr4 [s.pCR, s.pCC, s.pDV, s.pDE] *
    Assn.free s.pCR s.capC * Assn.free s.pCC s.capC *
    Assn.free s.pDV s.capV * Assn.free s.pDE s.capV *
    Assn.list pCwork enc * Assn.free (pCwork + enc.length) (s.capCwork - enc.length)

/-- Allocate `pIdE (mG)`, `pRM (4)`, `pPwork (capP)`, and `pRows (3 * sigma + 5)` in `pBuf`,
run `fillIdArr`, `buildAllRadials`, and `emitMarkedRows`, write `[pPwork, lenP, pRows, pNext]` to
`pOut`, and return `pNext`. -/
wram_def l131Phase4RadialsRows (fillIdP radialsP rowsP : ℕ) (pA, pBuf, pOut) {
  pWD := mem[pA + 0]; mG := mem[pA + 1]; sigma := mem[pA + 2]
  pOnW := mem[pA + 3]; pOmM := mem[pA + 4]; pVTW := mem[pA + 5]; pETW := mem[pA + 6]
  pDV := mem[pA + 7]; pDE := mem[pA + 8]; capP := mem[pA + 9]
  rowCap := sigma + sigma + sigma + 5
  pIdE := pBuf; pRM := pIdE + mG; pPwork := pRM + 4; pRows := pPwork + capP; pNext := pRows + rowCap
  tmp := fillIdP(pIdE, mG)
  mem[pRM + 0] := pOnW; mem[pRM + 1] := pOmM; mem[pRM + 2] := pVTW; mem[pRM + 3] := pETW
  lenP := radialsP(pWD, sigma, pIdE, pRM, pDV, pDE, pPwork)
  r0 := mem[pWD + 10]
  tmp := rowsP(r0, sigma, pRows)
  mem[pOut + 0] := pPwork; mem[pOut + 1] := lenP; mem[pOut + 2] := pRows; mem[pOut + 3] := pNext
  return pNext
}

def l131Phase4RadRowsSpace (mG sigma capP : ℕ) : ℕ :=
  mG + 4 + capP + (3 * sigma + 5)

structure L131RadRowsInput where
  pWD : ℕ
  d : WallDesc
  (mG sigma : ℕ)
  rm : RadMaps
  (pDV pDE capV capP : ℕ)

def L131RadRowsInput.argWords (s : L131RadRowsInput) : List ℕ :=
  [s.pWD, s.mG, s.sigma, s.rm.pOnW, s.rm.pOnE, s.rm.pVTW, s.rm.pETW, s.pDV, s.pDE, s.capP]

def L131RadRowsInput.radials (s : L131RadRowsInput) : List Path :=
  (BuildAllRadialsInput.mk s.pWD s.d s.sigma (List.range s.mG) 0 s.rm s.capV s.capP).radials s.sigma

def l131Phase4RadialsRowsSpec (w : ℕ) : Spec (L131RadRowsInput × ℕ × ℕ × ℕ) where
  pre := fun (s, pA, pBuf, pOut) args =>
    let enc := Transaction.encode ⟨s.radials⟩
    let sz := l131Phase4RadRowsSpace s.mG s.sigma s.capP
    ⌜args = [pA, pBuf, pOut] ∧
      s.d.Fits w ∧ s.pWD + 13 < 2 ^ w ∧
      s.rm.Fits w ∧ 2 * s.sigma + 14 < 2 ^ w ∧
      s.d.rInt + 4 * s.sigma + 11 < 2 ^ w ∧
      (∀ k < s.sigma, (BuildRadialInput.mk s.pWD s.d (2 * s.sigma + 6 - k) s.sigma (List.range s.mG)
        (pBuf + s.mG) s.rm s.capV [] 0).Valid) ∧
      enc.length ≤ s.capP ∧
      pA + 10 < 2 ^ w ∧ pBuf + sz < 2 ^ w ∧ pOut + 4 < 2 ^ w ∧
      s.pDV + s.capV < 2 ^ w ∧ s.pDE + s.capV < 2 ^ w⌝ *
    Assn.list pA s.argWords * Assn.free pBuf sz * Assn.free pOut 4 *
    s.d.assn s.pWD *
    Assn.list s.rm.pOnW s.rm.onW * Assn.list s.rm.pOnE s.rm.onE *
    Assn.list s.rm.pVTW s.rm.vToWork * Assn.list s.rm.pETW s.rm.eToWork *
    Assn.free s.pDV s.capV * Assn.free s.pDE s.capV
  post := fun (s, pA, pBuf, pOut) args ret =>
    let enc := Transaction.encode ⟨s.radials⟩
    let sz := l131Phase4RadRowsSpace s.mG s.sigma s.capP
    let pIdE := pBuf; let pRM := pIdE + s.mG
    let pPwork := pRM + 4; let pRows := pPwork + s.capP
    ⌜args = [pA, pBuf, pOut] ∧ ret = pBuf + sz⌝ *
    Assn.list pA s.argWords *
    Assn.list pOut [pPwork, enc.length, pRows, pBuf + sz] *
    s.d.assn s.pWD *
    Assn.list s.rm.pOnW s.rm.onW * Assn.list s.rm.pOnE s.rm.onE *
    Assn.list s.rm.pVTW s.rm.vToWork * Assn.list s.rm.pETW s.rm.eToWork *
    Assn.free s.pDV s.capV * Assn.free s.pDE s.capV *
    Assn.block pIdE s.mG * Assn.block pRM 4 *
    Assn.list pPwork enc * Assn.free (pPwork + enc.length) (s.capP - enc.length) *
    Assn.list pRows (encList (markedRowsList s.d.rInt s.sigma))

def l131Phase4RadialsRowsCost (mG sigma capV : ℕ) : ℕ :=
  fillIdArrCost mG + buildAllRadialsCost sigma capV + emitMarkedRowsCost sigma + 360

end

public theorem l131Phase4WorkRendTail_meets {w : ℕ} {p : Program} {f emitOrdP : ℕ}
    (hp : p.procs[f]? = some (l131Phase4WorkRendTail emitOrdP))
    (hEO : Meets w p emitOrdP ((emitWorkOrdCellsSpec w).withCost fun s _ => emitWorkOrdCellsCost s)) :
    Meets w p f ((l131Phase4WorkRendTailSpec w).withCost fun (s, _, _) _ =>
      l131Phase4WorkRendTailCost s.ordEnc.length s.idxs.length) := by
  sep_enter ⟨s, pOrd10, pRwork⟩ with hcfL hidxOk hrem hpOrd10 hpR hpAnn hpPO hpPD hpVO hpVD hpWBO hpWBD hpCF2 hpVTW
  sep_step; (try subst pAnn); sep_step; (try subst kAnn)
  sep_step; (try subst pPO); sep_step; (try subst pPD)
  sep_step; (try subst pVO); sep_step; (try subst pVD)
  sep_step; (try subst pWBOff); sep_step; (try subst pWBDat)
  sep_step; (try subst pCF2); sep_step; (try subst pVTW)
  have hord_eq : (EmitWorkOrdInput.mk s.idxs s.nC s.fP s.fV s.fE s.cellFace s.vToWork s.pref s.rem).encoded s.idxs.length =
      s.ordEnc := rfl
  have hord_le : s.ordEnc.length ≤ s.rem := by wr_omega
  have hord_le' : ((EmitWorkOrdInput.mk s.idxs s.nC s.fP s.fV s.fE s.cellFace s.vToWork s.pref s.rem).encoded s.idxs.length).length ≤ s.rem := hord_le
  sep_step from (⟨s.idxs, s.nC, s.fP, s.fV, s.fE, s.cellFace, s.vToWork, s.pref, s.rem⟩ : EmitWorkOrdInput)
  (try subst pos)
  rw [hord_eq]
  have hsp1 : Assn.free (pRwork + (s.pref.length + s.ordEnc.length)) (s.rem - s.ordEnc.length) =
      (pRwork + (s.pref.length + s.ordEnc.length) ↦ 0) *
      Assn.free (pRwork + (s.pref.length + s.ordEnc.length + 1)) (s.rem - (s.ordEnc.length + 1)) := by
    have h1 := free_split_p4b (pRwork + (s.pref.length + s.ordEnc.length)) 1 (s.rem - (s.ordEnc.length + 1))
    rw [show 1 + (s.rem - (s.ordEnc.length + 1)) = s.rem - s.ordEnc.length by wr_omega,
        Assn.free_succ, Assn.free_zero, mul_one,
        show pRwork + (s.pref.length + s.ordEnc.length) + 1 = pRwork + (s.pref.length + s.ordEnc.length + 1) by wr_omega] at h1
    exact h1
  sep_apply hsp1
  sep_step
  sep_step; (try subst pos)
  have hout_len : ((s.pref ++ s.ordEnc) ++ [0]).length = s.pref.length + s.ordEnc.length + 1 := by simp; wr_omega
  sep_apply (show Assn.list pRwork (s.pref ++ s.ordEnc) * (pRwork + (s.pref.length + s.ordEnc.length) ↦ 0) =
      Assn.list pRwork ((s.pref ++ s.ordEnc) ++ [0]) by
    conv_rhs => rw [Assn.list_append, List.length_append, Assn.list_cons, Assn.list_nil, mul_one])
  rw [← hout_len]
  dsimp only [l131Phase4WorkRendTailCost, emitWorkOrdCellsCost]
  rw [hord_eq]
  sep_step

public theorem l131Phase4WorkRend_meets {w : ℕ} {p : Program} {f emitHeadP workTailP : ℕ}
    (hp : p.procs[f]? = some (l131Phase4WorkRend emitHeadP workTailP))
    (hEH : Meets w p emitHeadP ((workEmitRendHeadSpec w).withCost fun s _ => workEmitRendHeadCost s))
    (hWT : Meets w p workTailP ((l131Phase4WorkRendTailSpec w).withCost fun (s, _, _) _ =>
      l131Phase4WorkRendTailCost s.ordEnc.length s.idxs.length)) :
    Meets w p f ((l131Phase4WorkRendSpec w).withCost fun (s, _, _, _, _) _ =>
      l131Phase4WorkRendCost s.capR s.idxs.length) := by
  sep_enter ⟨s, pM7, pC7, pOrd10, pRwork⟩ with hlab homLt hcvLt houW hkW hfEW hcfL hidxOk hcapR
    hpM7 hpC7 hpOrd10 hpR hp0 hp1 hp2 hpL hpOm hpCV hpAnn hpPO hpPD hpVO hpVD hpWBO hpWBD hpCF2 hpVTW
  sep_step; (try subst pVTW)
  have hfe0_le : (s.fE 0).length ≤ start s.fE (s.idxs.length + 1) := by
    have h1 : start s.fE 1 = (s.fE 0).length := by simp [start]
    rw [← h1]; exact start_mono s.fE (by wr_omega)
  have hpWBD0 : s.pWBD + (s.fE 0).length < 2 ^ w := by wr_omega
  have hadj_sp : Assn.adj s.pWBO s.pWBD (s.idxs.length + 1) s.fE =
      Assn.list s.pWBO (offsets (s.idxs.length + 1) s.fE) *
      Assn.list s.pWBD (s.fE 0) *
      Assn.list (s.pWBD + (s.fE 0).length) ((targets (s.idxs.length + 1) s.fE).drop (s.fE 0).length) := by
    change Assn.list s.pWBO (offsets (s.idxs.length + 1) s.fE) *
      Assn.list s.pWBD (targets (s.idxs.length + 1) s.fE) = _
    conv_lhs => rw [targets_succ_zero_split s.fE s.idxs.length, Assn.list_append]
    rw [mul_assoc]
  sep_apply hadj_sp
  have hfull_len : s.fullEnc.length = s.headIn.headPref.length + s.tailIn.ordEnc.length + 1 := by
    simp [L131WorkRendInput.fullEnc]; wr_omega
  have hhead_le : s.headIn.headPref.length ≤ s.capR := by wr_omega
  have hord_le : s.tailIn.ordEnc.length + 1 ≤ s.capR - s.headIn.headPref.length := by wr_omega
  have hpR_tail : pRwork + s.headIn.headPref.length + (s.capR - s.headIn.headPref.length) < 2 ^ w := by wr_omega
  have hhead_le' : (WorkEmitHeadInput.mk s.M_work0 s.outerW s.fEW s.idxs.length s.omE s.ceV (s.fE 0)
      s.vToWork s.pWT0 s.pWT1 s.pWT2 s.pWLab s.pOm s.pCV s.pWBD s.capR).headPref.length ≤ s.capR := hhead_le
  sep_step from (⟨s.M_work0, s.outerW, s.fEW, s.idxs.length, s.omE, s.ceV, s.fE 0, s.vToWork,
    s.pWT0, s.pWT1, s.pWT2, s.pWLab, s.pOm, s.pCV, s.pWBD, s.capR⟩ : WorkEmitHeadInput)
  (try subst pos)
  rw [show WorkEmitHeadInput.headPref ⟨s.M_work0, s.outerW, s.fEW, s.idxs.length, s.omE, s.ceV,
      s.fE 0, s.vToWork, s.pWT0, s.pWT1, s.pWT2, s.pWLab, s.pOm, s.pCV, s.pWBD, s.capR⟩ =
      s.headIn.headPref from rfl]
  sep_apply hadj_sp.symm
  have hord_le' : (L131WorkRendTailInput.mk s.idxs s.cellFace s.vToWork s.headIn.headPref s.nC s.fP s.fV s.fE
      (s.capR - s.headIn.headPref.length) s.pAnn s.pPO s.pPD s.pVO s.pVD
      s.pWBO s.pWBD s.pCF2 s.pVTW).ordEnc.length + 1 ≤ s.capR - s.headIn.headPref.length := hord_le
  sep_step from ((⟨s.idxs, s.cellFace, s.vToWork, s.headIn.headPref, s.nC, s.fP, s.fV, s.fE,
    s.capR - s.headIn.headPref.length, s.pAnn, s.pPO, s.pPD, s.pVO, s.pVD,
    s.pWBO, s.pWBD, s.pCF2, s.pVTW⟩ : L131WorkRendTailInput), pOrd10, pRwork)
  (try subst lenR)
  have hmL : (s.M_work0.relabelNodes fun v => s.vToWork.getD v 0).encode.length = 1 + 4 * s.M_work0.F := by
    simpa [NodeMap.relabelNodes] using nodeMap_encode_length (s.M_work0.relabelNodes fun v => s.vToWork.getD v 0)
  have hcL : s.headIn.centerCell.encode.length = s.omE.length + s.ceV.length + (s.fE 0).length + 4 := by
    simp [L131WorkRendInput.headIn, WorkEmitHeadInput.centerCell, cell_encode_length]
  have hpL : s.headIn.headPref.length = 1 + 4 * s.M_work0.F + 2 + (s.omE.length + s.ceV.length + (s.fE 0).length + 4) := by
    simp only [WorkEmitHeadInput.headPref, List.length_append, List.length_cons, hcL]
    change (s.M_work0.relabelNodes fun v => s.vToWork.getD v 0).encode.length + _ = _
    rw [hmL]; wr_omega
  have htail_eq : (s.headIn.headPref ++ s.tailIn.ordEnc) ++ [0] = s.fullEnc := rfl
  have hrem_eq : s.capR - s.headIn.headPref.length - (s.tailIn.ordEnc.length + 1) = s.capR - s.fullEnc.length := by
    wr_omega
  change SE _ _ _ _ _ _ _ _
  rw [show L131WorkRendTailInput.ordEnc ⟨s.idxs, s.cellFace, s.vToWork, s.headIn.headPref, s.nC,
        s.fP, s.fV, s.fE, s.capR - s.headIn.headPref.length, s.pAnn, s.pPO, s.pPD, s.pVO, s.pVD,
        s.pWBO, s.pWBD, s.pCF2, s.pVTW⟩ = s.tailIn.ordEnc from rfl,
      htail_eq, hrem_eq]
  have hcost : l131Phase4WorkRendCost s.capR s.idxs.length ≥
      workEmitRendHeadCost s.headIn + l131Phase4WorkRendTailCost s.tailIn.ordEnc.length s.idxs.length + 120 := by
    dsimp only [l131Phase4WorkRendCost, workEmitRendHeadCost, emitNodeMapRelabelCost,
      emitCellRelabelCost, emitRelabelSliceCost, emitSliceCost, l131Phase4WorkRendTailCost,
      L131WorkRendInput.headIn]
    wr_omega
  sep_step
  · have : workEmitRendHeadCost ⟨s.M_work0, s.outerW, s.fEW, s.idxs.length, s.omE, s.ceV, s.fE 0,
        s.vToWork, s.pWT0, s.pWT1, s.pWT2, s.pWLab, s.pOm, s.pCV, s.pWBD, s.capR⟩ =
        workEmitRendHeadCost s.headIn := rfl
    rw [this]; wr_omega

public theorem l131Phase4Rings_meets {w : ℕ} {p : Program} {f liftRingsP : ℕ}
    (hp : p.procs[f]? = some (l131Phase4Rings liftRingsP))
    (hLR : Meets w p liftRingsP ((liftAllRingsSpec w).withCost fun s _ =>
      liftAllRingsCost s.sigma s.d.h s.capV)) :
    Meets w p f ((l131Phase4RingsSpec w).withCost fun (s, _, _) _ =>
      liftAllRingsCost s.sigma s.d.h s.capV + 140) := by
  sep_enter ⟨s, pScr4, pCwork⟩ with hFits hpWD hsh hcapC hAll hrem hpS4 hpVTW hpETW hpCR hpCC hpDV hpDE hpC
  sep_step; (try subst pCR); sep_step; (try subst pCC)
  sep_step; (try subst pDV); sep_step; (try subst pDE)
  have hrem' : (encodeCycles ((LiftAllRingsInput.mk s.pWD s.d s.sigma s.vToWork s.eToWork s.capC s.capV s.capCwork).rings s.sigma)).length ≤ s.capCwork := hrem
  sep_step from (⟨s.pWD, s.d, s.sigma, s.vToWork, s.eToWork, s.capC, s.capV, s.capCwork⟩ : LiftAllRingsInput)
  (try subst lenC)
  rw [show (LiftAllRingsInput.mk s.pWD s.d s.sigma s.vToWork s.eToWork s.capC s.capV s.capCwork).rings s.sigma =
      s.rings from rfl]
  sep_step

public theorem l131Phase4RadialsRows_meets {w : ℕ} {p : Program} {f fillIdP radialsP rowsP : ℕ}
    (hp : p.procs[f]? = some (l131Phase4RadialsRows fillIdP radialsP rowsP))
    (hFI : Meets w p fillIdP ((fillIdArrSpec w).withCost fun n _ => fillIdArrCost n))
    (hBR : Meets w p radialsP ((buildAllRadialsSpec w).withCost fun s _ =>
      buildAllRadialsCost s.sigma s.capV))
    (hMR : Meets w p rowsP ((emitMarkedRowsSpec w).withCost fun x _ => emitMarkedRowsCost x.2.1)) :
    Meets w p f ((l131Phase4RadialsRowsSpec w).withCost fun (s, _, _, _) _ =>
      l131Phase4RadialsRowsCost s.mG s.sigma s.capV) := by
  sep_enter ⟨s, pA, pBuf, pOut⟩ with hFits hpWD hrmFits hsigW hrIntW hAll hcapP hpA hpBuf hpOut hpDV hpDE
  wr_set rowCap := 3 * s.sigma + 5
  wr_set pIdE := pBuf; wr_set pRM := pIdE + s.mG; wr_set pPwork := pRM + 4; wr_set pRows := pPwork + s.capP
  have hsp_eq : pRows + rowCap = pBuf + l131Phase4RadRowsSpace s.mG s.sigma s.capP := by
    dsimp only [pRows, pPwork, pRM, pIdE, rowCap, l131Phase4RadRowsSpace]; wr_omega
  have hsp : Assn.free pBuf (l131Phase4RadRowsSpace s.mG s.sigma s.capP) =
      Assn.free pIdE s.mG * Assn.free pRM 4 * Assn.free pPwork s.capP * Assn.free pRows rowCap := by
    rw [show l131Phase4RadRowsSpace s.mG s.sigma s.capP = s.mG + (4 + (s.capP + rowCap)) by
      dsimp only [l131Phase4RadRowsSpace, rowCap]; wr_omega,
      free_split_p4b, free_split_p4b, free_split_p4b, ← mul_assoc, ← mul_assoc]
  sep_apply hsp
  have hAW : s.argWords =
      [s.pWD, s.mG, s.sigma, s.rm.pOnW, s.rm.pOnE, s.rm.pVTW, s.rm.pETW, s.pDV, s.pDE, s.capP] := rfl
  sep_apply (congrArg (Assn.list pA) hAW)
  sep_apply (show Assn.free pRM 4 = Assn.list pRM (List.replicate 4 0) from rfl)
  sep_apply (show Assn.free pOut 4 = Assn.list pOut (List.replicate 4 0) from rfl)
  sep_step; (try subst pWD); sep_step; (try subst mG); sep_step; (try subst sigma)
  sep_step; (try subst pOnW); sep_step; (try subst pOmM); sep_step; (try subst pVTW); sep_step; (try subst pETW)
  sep_step; (try subst pDV); sep_step; (try subst pDE); sep_step; (try subst capP)
  sep_step; subst rowCap_1; rw [show s.sigma + s.sigma + s.sigma + 5 = rowCap by dsimp only [rowCap]; wr_omega]
  sep_step; sep_step; (try subst pRM_1); sep_step; (try subst pPwork_1)
  sep_step; (try subst pRows_1); sep_step; (try subst pNext)
  sep_step from s.mG
  sep_step; sep_step; sep_step; sep_step
  have hrm_pack : Assn.list pRM [s.rm.pOnW, s.rm.pOnE, s.rm.pVTW, s.rm.pETW] *
      Assn.list s.rm.pOnW s.rm.onW * Assn.list s.rm.pOnE s.rm.onE *
      Assn.list s.rm.pVTW s.rm.vToWork * Assn.list s.rm.pETW s.rm.eToWork = s.rm.assn pRM := by
    simp only [RadMaps.assn, RadMaps.words, mul_assoc]
  sep_apply hrm_pack
  have hrm_eq : (BuildAllRadialsInput.mk s.pWD s.d s.sigma (List.range s.mG) pRM s.rm s.capV s.capP).radials s.sigma =
      s.radials := rfl
  have hcapP' : ({ paths := (BuildAllRadialsInput.mk s.pWD s.d s.sigma (List.range s.mG) pRM s.rm s.capV s.capP).radials s.sigma } : Transaction).encode.length ≤ s.capP := hcapP
  sep_step from (⟨s.pWD, s.d, s.sigma, List.range s.mG, pRM, s.rm, s.capV, s.capP⟩ : BuildAllRadialsInput)
  (try subst lenP)
  sep_apply hrm_pack.symm
  have hwd_unp : s.d.assn s.pWD = Assn.list s.pWD s.d.words *
      wallReadAssn s.d.pOH s.d.pVH s.d.pOHE s.d.pHE s.d.pOV s.d.pVV s.d.pOVE s.d.pVE s.d.pBT s.d.Q
        s.d.gHV s.d.gHE s.d.gVV s.d.gVE s.d.bt := rfl
  have hwd_len : s.d.words.length = 13 := rfl
  have hwd_10 : s.d.words[10]'(by wr_omega) = s.d.rInt := rfl
  sep_apply hwd_unp
  sep_step; subst r0; rw [hwd_10]
  sep_apply hwd_unp.symm
  sep_step from (s.d.rInt, s.sigma, rowCap)
  sep_step; sep_step; sep_step; sep_step
  rw [hsp_eq, hrm_eq]
  sep_apply (Assn.list_le_block (a := pIdE) (n := s.mG) (by simp))
  sep_apply (Assn.list_le_block (a := pRM) (n := 4) (by simp))
  sep_apply (show Assn.list pRows (encList (markedRowsList s.d.rInt s.sigma)) *
      Assn.free (pRows + (3 * s.sigma + 5)) (rowCap - (3 * s.sigma + 5)) =
      Assn.list pRows (encList (markedRowsList s.d.rInt s.sigma)) by
    simp [rowCap, Assn.free])
  sep_apply (congrArg (Assn.list pA) hAW.symm)
  dsimp only [l131Phase4RadialsRowsCost]
  sep_step

end MinorDecomp.Wall
