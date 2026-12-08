module

public import MinorDecomp.Wall.Lemma131RunPhase4B
import MinorDecomp.Wram.FastArithHook

/-!
# Word-RAM Phase-4C Glue Coordinators (Cycles, Radial paths, Marked Rows, and Output Header) for
Lemma 13.1

Composes the remaining Phase-4B drivers (`l131Phase4Rings`, `l131Phase4RadialsRows`) and writes the
23-word live output header at `hp .. hp + 22` for **Lemma 13.1** (`lem:wall-state`, Section 13) of
M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of
November 27, 2026):

- `l131FillRadRowsA`, `l131RunPhase4RingsRad`: emits `encodeCycles C_work`,
  `Transaction.encode P_work`, and `encList rows`, returning `vEnd`.
- `l131WriteHeaderA`, `l131WriteHeaderB`: writes the 23-word Lemma 13.1 output header at
  `hp .. hp + 22`.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram GraphMinor

private lemma free_split_r4c (a m n : ℕ) :
    Assn.free a (m + n) = Assn.free a m * Assn.free (a + m) n := by
  simp only [Assn.free, List.replicate_add, Assn.list_append, List.length_replicate]

private lemma r4c_hide_post {w : ℕ} {p : Program} {names : List String} {l : List ℕ}
    {c : ℤ} {Hs : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : ∀ Q' : Outcome → Regs → Assn, Q' = Q → SE w p names l c Hs s Q') :
    SE w p names l c Hs s Q := h Q rfl

/-! ## 1. Cycles, Radial paths, and Marked Rows: `l131FillRadRowsA` and `l131RunPhase4RingsRad` -/

@[expose] public section

/-- Fill the 10-word `L131RadRowsInput.argWords` array `[pWD, mG, sigma, pOnW, pOmM, pVTW, pETW,
pDV, pDE, capP]` at `pA`. -/
wram_def l131FillRadRowsA (pWD, pMeta, pP2, pP3Tr, pVOut, p4Post, p4V, p4E, capP, pA) {
  mem[pA + 0] := pWD
  a := mem[pMeta + 2]; mem[pA + 1] := a
  a := mem[pP2 + 4]; mem[pA + 2] := a
  a := mem[p4Post + 10]; mem[pA + 3] := a
  a := mem[pVOut + 0]; mem[pA + 4] := a
  a := mem[p4V + 12]; mem[pA + 5] := a
  a := mem[p4E + 10]; mem[pA + 6] := a
  a := mem[pP3Tr + 3]; mem[pA + 7] := a
  a := mem[pP3Tr + 4]; mem[pA + 8] := a
  mem[pA + 9] := capP
  return 0
}

def l131FillRadRowsASpec (w : ℕ) :
    Spec (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ ×
      ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (metaW, p2W, outA, vOut, postPtrs, vOut4, ePtrs,
      pWD, pMeta, pP2, pP3Tr, pVOut, p4Post, p4V, p4E, capP, pA) args =>
    ⌜args = [pWD, pMeta, pP2, pP3Tr, pVOut, p4Post, p4V, p4E, capP, pA] ∧
      metaW.length = 11 ∧ p2W.length = 12 ∧ outA.length = 10 ∧ vOut.length = 4 ∧
      postPtrs.length = 6 ∧ vOut4.length = 4 ∧ ePtrs.length = 10 ∧
      pWD < 2 ^ w ∧ capP < 2 ^ w ∧
      pMeta + 11 < 2 ^ w ∧ pP2 + 12 < 2 ^ w ∧ pP3Tr + 10 < 2 ^ w ∧ pVOut + 4 < 2 ^ w ∧
      p4Post + 14 < 2 ^ w ∧ p4V + 14 < 2 ^ w ∧ p4E + 18 < 2 ^ w ∧ pA + 10 < 2 ^ w⌝ *
    Assn.list pMeta metaW * Assn.list pP2 p2W * Assn.list pP3Tr outA * Assn.list pVOut vOut *
    Assn.list (p4Post + 8) postPtrs * Assn.list (p4V + 10) vOut4 * Assn.list (p4E + 8) ePtrs *
    Assn.free pA 10
  post := fun (metaW, p2W, outA, vOut, postPtrs, vOut4, ePtrs,
      pWD, pMeta, pP2, pP3Tr, pVOut, p4Post, p4V, p4E, capP, pA) args ret =>
    ⌜args = [pWD, pMeta, pP2, pP3Tr, pVOut, p4Post, p4V, p4E, capP, pA] ∧ ret = 0⌝ *
    Assn.list pMeta metaW * Assn.list pP2 p2W * Assn.list pP3Tr outA * Assn.list pVOut vOut *
    Assn.list (p4Post + 8) postPtrs * Assn.list (p4V + 10) vOut4 * Assn.list (p4E + 8) ePtrs *
    Assn.list pA [pWD, metaW.getD 2 0, p2W.getD 4 0, postPtrs.getD 2 0, vOut.getD 0 0,
      vOut4.getD 2 0, ePtrs.getD 2 0, outA.getD 3 0, outA.getD 4 0, capP]

def l131RunPhase4RingsRadSpace (mG sigma capCwork capP : ℕ) : ℕ :=
  16 + capCwork + l131Phase4RadRowsSpace mG sigma capP

/-- Bundled descriptor tables read by `l131RunPhase4RingsRad`. -/
def l131RingsRadDescAssn (pMeta pP2 pP3Tr pVOut p4Post p4V p4E : ℕ)
    (metaW p2W outA vOut postPtrs vOut4 ePtrs : List ℕ) : Assn :=
  Assn.list pMeta metaW * Assn.list pP2 p2W * Assn.list pP3Tr outA * Assn.list pVOut vOut *
  Assn.list (p4Post + 8) postPtrs * Assn.list (p4V + 10) vOut4 * Assn.list (p4E + 8) ePtrs

/-- Run `l131Phase4Rings` into `pCwork = pBuf + 16` and `l131Phase4RadialsRows` into
`pRadBuf = pBuf + 16 + capCwork`, writing `[pCwork, lenC]` at `pBuf + 10` and
`[pPwork, lenP, pRows, pNext]` at `pBuf + 12`, returning `pNext`. -/
wram_def l131RunPhase4RingsRad (fillRad ringsP radRowsP : ℕ)
    (pWD, pMeta, pP2, pP3Tr, pVOut, p4Post, p4V, p4E, capCwork, capP, pBuf) {
  sigma := mem[pP2 + 4]; pVTW := mem[p4V + 12]; pETW := mem[p4E + 10]; pScr4 := mem[pP3Tr + 0]
  pRadA := pBuf; pOutC := pBuf + 10; pOutRR := pBuf + 12
  pCwork := pBuf + 16; pRadBuf := pCwork + capCwork
  lenC := ringsP(pWD, sigma, pVTW, pETW, pScr4, pCwork)
  mem[pOutC + 0] := pCwork; mem[pOutC + 1] := lenC
  tmp := fillRad(pWD, pMeta, pP2, pP3Tr, pVOut, p4Post, p4V, p4E, capP, pRadA)
  pNext := radRowsP(pRadA, pRadBuf, pOutRR)
  return pNext
}

structure L131RunPhase4RingsRadInput where
  pWD : ℕ
  d : WallDesc
  (n mG sigma capCwork capP : ℕ)
  rm : RadMaps
  (pTrBuf pMeta pP2 pP3Tr pVOut p4Post p4V p4E pBuf : ℕ)
  (metaW p2W outA vOut postPtrs vOut4 ePtrs : List ℕ)

def L131RunPhase4RingsRadInput.ringsIn (u : L131RunPhase4RingsRadInput) : L131RingsInput :=
  let capC := 8 * u.d.h; let capV := u.n + 1
  let pCR := u.pTrBuf + 4; let pCC := pCR + capC; let pDV := pCC + capC; let pDE := pDV + capV
  ⟨u.pWD, u.d, u.sigma, u.rm.vToWork, u.rm.eToWork, u.rm.pVTW, u.rm.pETW,
   pCR, pCC, pDV, pDE, capC, capV, u.capCwork⟩

def L131RunPhase4RingsRadInput.radIn (u : L131RunPhase4RingsRadInput) : L131RadRowsInput :=
  let capC := 8 * u.d.h; let capV := u.n + 1
  let pDV := u.pTrBuf + 4 + capC + capC; let pDE := pDV + capV
  ⟨u.pWD, u.d, u.mG, u.sigma, u.rm, pDV, pDE, capV, u.capP⟩

def L131RunPhase4RingsRadInput.ArgsMatch (u : L131RunPhase4RingsRadInput) : Prop :=
  let capC := 8 * u.d.h; let capV := u.n + 1
  let pDV := u.pTrBuf + 4 + capC + capC; let pDE := pDV + capV
  u.p2W.getD 4 0 = u.sigma ∧ u.vOut4.getD 2 0 = u.rm.pVTW ∧ u.ePtrs.getD 2 0 = u.rm.pETW ∧
  u.outA.getD 0 0 = u.pTrBuf ∧
  [u.pWD, u.metaW.getD 2 0, u.p2W.getD 4 0, u.postPtrs.getD 2 0, u.vOut.getD 0 0,
   u.vOut4.getD 2 0, u.ePtrs.getD 2 0, u.outA.getD 3 0, u.outA.getD 4 0, u.capP] =
    [u.pWD, u.mG, u.sigma, u.rm.pOnW, u.rm.pOnE, u.rm.pVTW, u.rm.pETW, pDV, pDE, u.capP]

def l131RunPhase4RingsRadSpec (w : ℕ) : Spec L131RunPhase4RingsRadInput where
  pre := fun u args =>
    let capC := 8 * u.d.h; let capV := u.n + 1
    let pCR := u.pTrBuf + 4; let pCC := pCR + capC; let pDV := pCC + capC; let pDE := pDV + capV
    let pRadBuf := u.pBuf + 16 + u.capCwork
    let encC := encodeCycles u.ringsIn.rings
    let encP := Transaction.encode ⟨u.radIn.radials⟩
    ⌜args = [u.pWD, u.pMeta, u.pP2, u.pP3Tr, u.pVOut, u.p4Post, u.p4V, u.p4E,
        u.capCwork, u.capP, u.pBuf] ∧
      u.metaW.length = 11 ∧ u.p2W.length = 12 ∧ u.outA.length = 10 ∧ u.vOut.length = 4 ∧
      u.postPtrs.length = 6 ∧ u.vOut4.length = 4 ∧ u.ePtrs.length = 10 ∧ u.ArgsMatch ∧
      u.d.Fits w ∧ u.pWD + 13 < 2 ^ w ∧ u.rm.Fits w ∧
      2 * (u.sigma + 4) + 2 < u.d.h ∧ 2 * u.sigma + 14 < 2 ^ w ∧
      u.d.rInt + 4 * u.sigma + 11 < 2 ^ w ∧
      (∀ r < u.sigma,
        let cs := layerCoords u.d.h (r + 4)
        WallCoordCycleValid u.d.gHV u.d.gHE u.d.gVV u.d.gVE u.rm.eToWork u.d.Q u.d.rInt u.d.jInt
          (cs.map Prod.fst) (cs.map Prod.snd) ∧
        (layerRawEs u.d u.rm.eToWork (r + 4)).length ≤ capV ∧
        (∀ v ∈ layerRawVs u.d (r + 4), v < u.rm.vToWork.length)) ∧
      (∀ k < u.sigma, (BuildRadialInput.mk u.pWD u.d (2 * u.sigma + 6 - k) u.sigma
        (List.range u.mG) (pRadBuf + u.mG) u.rm capV [] 0).Valid) ∧
      encC.length ≤ u.capCwork ∧ encP.length ≤ u.capP ∧
      u.pMeta + 11 < 2 ^ w ∧ u.pP2 + 12 < 2 ^ w ∧ u.pP3Tr + 10 < 2 ^ w ∧ u.pVOut + 4 < 2 ^ w ∧
      u.p4Post + 14 < 2 ^ w ∧ u.p4V + 14 < 2 ^ w ∧ u.p4E + 18 < 2 ^ w ∧
      u.pTrBuf + 4 < 2 ^ w ∧ pCR + capC < 2 ^ w ∧ pCC + capC < 2 ^ w ∧
      pDV + capV < 2 ^ w ∧ pDE + capV < 2 ^ w ∧
      u.pBuf + l131RunPhase4RingsRadSpace u.mG u.sigma u.capCwork u.capP < 2 ^ w⌝ *
    l131RingsRadDescAssn u.pMeta u.pP2 u.pP3Tr u.pVOut u.p4Post u.p4V u.p4E
      u.metaW u.p2W u.outA u.vOut u.postPtrs u.vOut4 u.ePtrs *
    u.d.assn u.pWD * l131TraceScratchAssn u.pTrBuf u.n u.d.h *
    Assn.list u.rm.pOnW u.rm.onW * Assn.list u.rm.pOnE u.rm.onE *
    Assn.list u.rm.pVTW u.rm.vToWork * Assn.list u.rm.pETW u.rm.eToWork *
    Assn.free u.pBuf (l131RunPhase4RingsRadSpace u.mG u.sigma u.capCwork u.capP)
  post := fun u args ret =>
    let pCwork := u.pBuf + 16; let pRadBuf := pCwork + u.capCwork
    let pPwork := pRadBuf + u.mG + 4; let pRows := pPwork + u.capP
    let encC := encodeCycles u.ringsIn.rings
    let encP := Transaction.encode ⟨u.radIn.radials⟩
    let vEnd := u.pBuf + l131RunPhase4RingsRadSpace u.mG u.sigma u.capCwork u.capP
    ⌜args = [u.pWD, u.pMeta, u.pP2, u.pP3Tr, u.pVOut, u.p4Post, u.p4V, u.p4E,
        u.capCwork, u.capP, u.pBuf] ∧ ret = vEnd⌝ *
    l131RingsRadDescAssn u.pMeta u.pP2 u.pP3Tr u.pVOut u.p4Post u.p4V u.p4E
      u.metaW u.p2W u.outA u.vOut u.postPtrs u.vOut4 u.ePtrs *
    u.d.assn u.pWD *
    Assn.list (u.pBuf + 10) [pCwork, encC.length] *
    Assn.list (u.pBuf + 12) [pPwork, encP.length, pRows, vEnd] *
    Assn.list pCwork encC *
    Assn.list pPwork encP *
    Assn.list pRows (encList (markedRowsList u.d.rInt u.sigma))

def l131RunPhase4RingsRadCost (mG sigma h n : ℕ) : ℕ :=
  liftAllRingsCost sigma h (n + 1) + l131Phase4RadialsRowsCost mG sigma (n + 1) + 620

/-! ## 2. Output Header Writers: `l131WriteHeaderA` and `l131WriteHeaderB` -/

/-- Write words `0..11` of the 23-word Lemma 13.1 output header at `hp .. hp + 11`:
`[zCnt, pZList, pMz, 1, pRsph, lenRsph, pGws, lenGws, f_e, f_ext, pSwork, lenSwork]`. -/
wram_def l131WriteHeaderA (pCAHp, p3BE, p3B1, pP3Tr, pP3P1, p4Soc, hp) {
  a := mem[pCAHp + 0]; mem[hp + 0] := a
  a := mem[pCAHp + 1]; mem[hp + 1] := a
  a := mem[pCAHp + 2]; mem[hp + 2] := a
  mem[hp + 3] := 1
  a := mem[p3BE + 21]; mem[hp + 4] := a
  a := mem[p3BE + 22]; mem[hp + 5] := a
  a := mem[p3B1 + 17]; mem[hp + 6] := a
  a := mem[pP3Tr + 11]; mem[hp + 7] := a
  a := mem[pP3P1 + 16]; mem[hp + 8] := a
  a := mem[pP3P1 + 17]; mem[hp + 9] := a
  a := mem[p4Soc + 7]; mem[hp + 10] := a
  a := mem[p4Soc + 8]; mem[hp + 11] := a
  return 0
}

def l131WriteHeaderASpec (w : ℕ) :
    Spec (ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ ×
      ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (zCnt, pZList, pMz, outSph, pePtrs, outL, outF1, outSoc,
      pCAHp, p3BE, p3B1, pP3Tr, pP3P1, p4Soc, hp) args =>
    ⌜args = [pCAHp, p3BE, p3B1, pP3Tr, pP3P1, p4Soc, hp] ∧ 1 < 2 ^ w ∧
      outSph.length = 2 ∧ pePtrs.length = 12 ∧ outL.length = 2 ∧ outF1.length = 3 ∧ outSoc.length = 2 ∧
      pCAHp + 3 < 2 ^ w ∧ p3BE + 23 < 2 ^ w ∧ p3B1 + 27 < 2 ^ w ∧
      pP3Tr + 12 < 2 ^ w ∧ pP3P1 + 18 < 2 ^ w ∧ p4Soc + 9 < 2 ^ w ∧ hp + 12 < 2 ^ w⌝ *
    (pCAHp ↦ zCnt) * (pCAHp + 1 ↦ pZList) * (pCAHp + 2 ↦ pMz) *
    Assn.list (p3BE + 21) outSph * Assn.list (p3B1 + 15) pePtrs *
    Assn.list (pP3Tr + 10) outL * Assn.list (pP3P1 + 15) outF1 *
    Assn.list (p4Soc + 7) outSoc * Assn.free hp 12
  post := fun (zCnt, pZList, pMz, outSph, pePtrs, outL, outF1, outSoc,
      pCAHp, p3BE, p3B1, pP3Tr, pP3P1, p4Soc, hp) args ret =>
    ⌜args = [pCAHp, p3BE, p3B1, pP3Tr, pP3P1, p4Soc, hp] ∧ ret = 0⌝ *
    (pCAHp ↦ zCnt) * (pCAHp + 1 ↦ pZList) * (pCAHp + 2 ↦ pMz) *
    Assn.list (p3BE + 21) outSph * Assn.list (p3B1 + 15) pePtrs *
    Assn.list (pP3Tr + 10) outL * Assn.list (pP3P1 + 15) outF1 *
    Assn.list (p4Soc + 7) outSoc *
    Assn.list hp [zCnt, pZList, pMz, 1, outSph.getD 0 0, outSph.getD 1 0,
      pePtrs.getD 2 0, outL.getD 1 0, outF1.getD 1 0, outF1.getD 2 0,
      outSoc.getD 0 0, outSoc.getD 1 0]

/-- Write words `12..22` of the 23-word Lemma 13.1 output header at `hp + 12 .. hp + 22`:
`[pRwork, lenRwork, pVsWork, nWork, pEdgesWork, mWork, pCwork, lenCwork, pPwork, lenPwork, pRows]`. -/
wram_def l131WriteHeaderB (p4Rend, p4V, p4E, p4RR, hp) {
  a := mem[p4Rend + 24]; mem[hp + 12] := a
  a := mem[p4Rend + 25]; mem[hp + 13] := a
  a := mem[p4V + 10]; mem[hp + 14] := a
  a := mem[p4V + 11]; mem[hp + 15] := a
  a := mem[p4E + 9]; mem[hp + 16] := a
  a := mem[p4E + 18]; mem[hp + 17] := a
  a := mem[p4RR + 10]; mem[hp + 18] := a
  a := mem[p4RR + 11]; mem[hp + 19] := a
  a := mem[p4RR + 12]; mem[hp + 20] := a
  a := mem[p4RR + 13]; mem[hp + 21] := a
  a := mem[p4RR + 14]; mem[hp + 22] := a
  return 0
}

def l131WriteHeaderBSpec (w : ℕ) :
    Spec (List ℕ × List ℕ × List ℕ × ℕ × List ℕ × List ℕ ×
      ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (outR, vOut4, ePtrs, mW, outC, outRR, p4Rend, p4V, p4E, p4RR, hp) args =>
    ⌜args = [p4Rend, p4V, p4E, p4RR, hp] ∧
      outR.length = 2 ∧ vOut4.length = 4 ∧ ePtrs.length = 10 ∧ outC.length = 2 ∧ outRR.length = 4 ∧
      p4Rend + 26 < 2 ^ w ∧ p4V + 14 < 2 ^ w ∧ p4E + 19 < 2 ^ w ∧ p4RR + 16 < 2 ^ w ∧
      hp + 23 < 2 ^ w⌝ *
    Assn.list (p4Rend + 24) outR * Assn.list (p4V + 10) vOut4 *
    Assn.list (p4E + 8) ePtrs * Assn.list (p4E + 18) [mW] *
    Assn.list (p4RR + 10) outC * Assn.list (p4RR + 12) outRR *
    Assn.free (hp + 12) 11
  post := fun (outR, vOut4, ePtrs, mW, outC, outRR, p4Rend, p4V, p4E, p4RR, hp) args ret =>
    ⌜args = [p4Rend, p4V, p4E, p4RR, hp] ∧ ret = 0⌝ *
    Assn.list (p4Rend + 24) outR * Assn.list (p4V + 10) vOut4 *
    Assn.list (p4E + 8) ePtrs * Assn.list (p4E + 18) [mW] *
    Assn.list (p4RR + 10) outC * Assn.list (p4RR + 12) outRR *
    Assn.list (hp + 12) [outR.getD 0 0, outR.getD 1 0, vOut4.getD 0 0, vOut4.getD 1 0,
      ePtrs.getD 1 0, mW, outC.getD 0 0, outC.getD 1 0,
      outRR.getD 0 0, outRR.getD 1 0, outRR.getD 2 0]

end

/-! ## 3. Proofs -/

public theorem l131FillRadRowsA_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l131FillRadRowsA) :
    Meets w p f ((l131FillRadRowsASpec w).withCost fun _ _ => 240) := by
  sep_enter ⟨metaW, p2W, outA, vOut, postPtrs, vOut4, ePtrs,
      pWD, pMeta, pP2, pP3Tr, pVOut, p4Post, p4V, p4E, capP, pA⟩ with
    hmL hp2L hoaL hvoL hppL hvo4L hepL hpWD hcapP hpM hpP2 hpTr hpVO hp4Post hp4V hp4E hpA
  rcases metaW with _ | ⟨m0, _ | ⟨m1, _ | ⟨m2, _ | ⟨m3, _ | ⟨m4, _ | ⟨m5, _ | ⟨m6, _ | ⟨m7, _ | ⟨m8, _ | ⟨m9, _ | ⟨m10, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hmL; done)
  rcases p2W with _ | ⟨q0, _ | ⟨q1, _ | ⟨q2, _ | ⟨q3, _ | ⟨q4, _ | ⟨q5, _ | ⟨q6, _ | ⟨q7, _ | ⟨q8, _ | ⟨q9, _ | ⟨q10, _ | ⟨q11, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hp2L; done)
  rcases outA with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | ⟨a8, _ | ⟨a9, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hoaL; done)
  rcases vOut with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩⟩
  all_goals try (simp at hvoL; done)
  rcases postPtrs with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | ⟨t4, _ | ⟨t5, _ | _⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hppL; done)
  rcases vOut4 with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | _⟩⟩⟩⟩
  all_goals try (simp at hvo4L; done)
  rcases ePtrs with _ | ⟨e0, _ | ⟨e1, _ | ⟨e2, _ | ⟨e3, _ | ⟨e4, _ | ⟨e5, _ | ⟨e6, _ | ⟨e7, _ | ⟨e8, _ | ⟨e9, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hepL; done)
  sep_apply (show Assn.free pA 10 =
      Assn.list pA (List.replicate 5 0) * Assn.list (pA + 5) (List.replicate 5 0) by
    have := free_split_r4c pA 5 5; simpa [Assn.free] using this)
  sep_step
  sep_step; sep_step
  sep_step; sep_step
  sep_step; sep_step
  sep_step; (try subst a); sep_step
  sep_step; sep_step
  sep_step; sep_step
  sep_step; sep_step
  sep_step; (try subst a); sep_step
  sep_step
  sep_apply (show Assn.list pA [pWD, m2, q4, t2, v0] * Assn.list (pA + 5) [w2, e2, a3, a4, capP] =
      Assn.list pA [pWD, m2, q4, t2, v0, w2, e2, a3, a4, capP] by
    rw [show pA + 5 = pA + ([pWD, m2, q4, t2, v0] : List ℕ).length from rfl, ← Assn.list_append]; rfl)
  sep_step

public theorem l131RunPhase4RingsRad_meets {w : ℕ} {p : Program} {f fillRad ringsP radRowsP : ℕ}
    (hp : p.procs[f]? = some (l131RunPhase4RingsRad fillRad ringsP radRowsP))
    (hFR : Meets w p fillRad ((l131FillRadRowsASpec w).withCost fun _ _ => 240))
    (hRG : Meets w p ringsP ((l131Phase4RingsSpec w).withCost fun (s, _, _) _ =>
      liftAllRingsCost s.sigma s.d.h s.capV + 140))
    (hRR : Meets w p radRowsP ((l131Phase4RadialsRowsSpec w).withCost fun (s, _, _, _) _ =>
      l131Phase4RadialsRowsCost s.mG s.sigma s.capV)) :
    Meets w p f ((l131RunPhase4RingsRadSpec w).withCost fun u _ =>
      l131RunPhase4RingsRadCost u.mG u.sigma u.d.h u.n) := by
  sep_enter u with hmL hp2L hoaL hvoL hppL hvo4L hepL hMatch hFits hpWD hrmFits hsh hsigW hrIntW
    hAllC hAllR hcapC hcapP hpM hpP2 hpTr hpVO hp4Post hp4V hp4E hpTrB hpCR hpCC hpDV hpDE hpBuf
  apply r4c_hide_post; intro Q' hQ'
  wr_set capC := 8 * u.d.h; wr_set capV := u.n + 1
  wr_set pCR := u.pTrBuf + 4; wr_set pCC := pCR + capC; wr_set pDV := pCC + capC; wr_set pDE := pDV + capV
  wr_set pRadA := u.pBuf; wr_set pOutC := u.pBuf + 10; wr_set pOutRR := u.pBuf + 12
  wr_set pCwork := u.pBuf + 16; wr_set pRadBuf := pCwork + u.capCwork
  have hp2_4 : u.p2W[4]'(by wr_omega) = u.sigma := by rw [← List.getD_eq_getElem]; exact hMatch.1
  have hv4_2 : u.vOut4[2]'(by wr_omega) = u.rm.pVTW := by rw [← List.getD_eq_getElem]; exact hMatch.2.1
  have he_2 : u.ePtrs[2]'(by wr_omega) = u.rm.pETW := by rw [← List.getD_eq_getElem]; exact hMatch.2.2.1
  have hoa_0 : u.outA[0]'(by wr_omega) = u.pTrBuf := by rw [← List.getD_eq_getElem]; exact hMatch.2.2.2.1
  have hpCwork_lt : pCwork + u.capCwork < 2 ^ w := by
    dsimp only [pCwork, l131RunPhase4RingsRadSpace] at hpBuf ⊢; wr_omega
  have hpRadBuf_lt : pRadBuf + l131Phase4RadRowsSpace u.mG u.sigma u.capP < 2 ^ w := by
    dsimp only [pRadBuf, pCwork, l131RunPhase4RingsRadSpace] at hpBuf ⊢; wr_omega
  have hpRadA_lt : pRadA + 10 < 2 ^ w := by dsimp only [pRadA, l131RunPhase4RingsRadSpace] at hpBuf ⊢; wr_omega
  have hpOutRR_lt : pOutRR + 4 < 2 ^ w := by dsimp only [pOutRR, l131RunPhase4RingsRadSpace] at hpBuf ⊢; wr_omega
  have hrmV : u.rm.pVTW + u.rm.vToWork.length < 2 ^ w := hrmFits.2.2.1
  have hrmE : u.rm.pETW + u.rm.eToWork.length < 2 ^ w := hrmFits.2.2.2
  have hcapC' : (encodeCycles (L131RingsInput.mk u.pWD u.d u.sigma u.rm.vToWork u.rm.eToWork
      u.rm.pVTW u.rm.pETW pCR pCC pDV pDE capC capV u.capCwork).rings).length ≤ u.capCwork := hcapC
  have hcapP' : (Transaction.encode ⟨(L131RadRowsInput.mk u.pWD u.d u.mG u.sigma u.rm
      pDV pDE capV u.capP).radials⟩).length ≤ u.capP := hcapP
  have hBnds := And.intro hpWD (And.intro hsh (And.intro hsigW (And.intro hrIntW
    (And.intro hcapC (And.intro hcapC' (And.intro hcapP (And.intro hcapP' (And.intro hpM
      (And.intro hpP2 (And.intro hpTr (And.intro hpVO (And.intro hp4Post (And.intro hp4V
        (And.intro hp4E (And.intro hpTrB (And.intro hpCR (And.intro hpCC (And.intro hpDV
          (And.intro hpDE (And.intro hpBuf (And.intro hpCwork_lt (And.intro hpRadBuf_lt
            (And.intro hpRadA_lt (And.intro hpOutRR_lt (And.intro hrmV hrmE)))))))))))))))))))))))))
  clear hpWD hsh hsigW hrIntW hcapC hcapC' hcapP hcapP' hpM hpP2 hpTr hpVO hp4Post hp4V hp4E hpTrB
    hpCR hpCC hpDV hpDE hpBuf hpCwork_lt hpRadBuf_lt hpRadA_lt hpOutRR_lt hrmV hrmE
  sep_apply (show Assn.free u.pBuf (l131RunPhase4RingsRadSpace u.mG u.sigma u.capCwork u.capP) =
      Assn.free pRadA 10 * Assn.free pOutC 2 * Assn.free pOutRR 4 *
      Assn.free pCwork u.capCwork * Assn.free pRadBuf (l131Phase4RadRowsSpace u.mG u.sigma u.capP) by
    rw [show l131RunPhase4RingsRadSpace u.mG u.sigma u.capCwork u.capP =
        10 + (2 + (4 + (u.capCwork + l131Phase4RadRowsSpace u.mG u.sigma u.capP))) by
      dsimp only [l131RunPhase4RingsRadSpace]; wr_omega]
    simp only [free_split_r4c, mul_assoc]
    have h1 : u.pBuf + 10 + 2 = pOutRR := by wr_omega
    have h2 : pOutRR + 4 = pCwork := by wr_omega
    simp only [h1, h2]; rfl)
  sep_apply (show l131RingsRadDescAssn u.pMeta u.pP2 u.pP3Tr u.pVOut u.p4Post u.p4V u.p4E
        u.metaW u.p2W u.outA u.vOut u.postPtrs u.vOut4 u.ePtrs =
      Assn.list u.pMeta u.metaW * Assn.list u.pP2 u.p2W * Assn.list u.pP3Tr u.outA *
      Assn.list u.pVOut u.vOut * Assn.list (u.p4Post + 8) u.postPtrs *
      Assn.list (u.p4V + 10) u.vOut4 * Assn.list (u.p4E + 8) u.ePtrs from rfl)
  sep_step; subst sigma; rw [hp2_4]
  sep_step; subst pVTW; rw [hv4_2]
  sep_step; subst pETW; rw [he_2]
  sep_step; subst pScr4; rw [hoa_0]
  clear hp2_4 hv4_2 he_2 hoa_0
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_apply (show l131TraceScratchAssn u.pTrBuf u.n u.d.h =
      Assn.list u.pTrBuf [pCR, pCC, pDV, pDE] *
      Assn.free pCR capC * Assn.free pCC capC * Assn.free pDV capV * Assn.free pDE capV from rfl)
  sep_step from ((⟨u.pWD, u.d, u.sigma, u.rm.vToWork, u.rm.eToWork, u.rm.pVTW, u.rm.pETW,
    pCR, pCC, pDV, pDE, capC, capV, u.capCwork⟩ : L131RingsInput), u.pTrBuf, pCwork)
  (try subst lenC)
  sep_apply (show Assn.free pOutC 2 = Assn.list pOutC (List.replicate 2 0) from rfl)
  sep_step; sep_step
  sep_step from (u.metaW, u.p2W, u.outA, u.vOut, u.postPtrs, u.vOut4, u.ePtrs,
    u.pWD, u.pMeta, u.pP2, u.pP3Tr, u.pVOut, u.p4Post, u.p4V, u.p4E, u.capP, pRadA)
  sep_apply (show Assn.list u.pMeta u.metaW * Assn.list u.pP2 u.p2W * Assn.list u.pP3Tr u.outA *
      Assn.list u.pVOut u.vOut * Assn.list (u.p4Post + 8) u.postPtrs *
      Assn.list (u.p4V + 10) u.vOut4 * Assn.list (u.p4E + 8) u.ePtrs =
      l131RingsRadDescAssn u.pMeta u.pP2 u.pP3Tr u.pVOut u.p4Post u.p4V u.p4E
        u.metaW u.p2W u.outA u.vOut u.postPtrs u.vOut4 u.ePtrs from rfl)
  sep_apply (show Assn.list pRadA [u.pWD, u.metaW.getD 2 0, u.p2W.getD 4 0, u.postPtrs.getD 2 0,
      u.vOut.getD 0 0, u.vOut4.getD 2 0, u.ePtrs.getD 2 0, u.outA.getD 3 0, u.outA.getD 4 0, u.capP] =
      Assn.list pRadA (L131RadRowsInput.argWords
        ⟨u.pWD, u.d, u.mG, u.sigma, u.rm, pDV, pDE, capV, u.capP⟩) by rw [hMatch.2.2.2.2]; rfl)
  sep_step from ((⟨u.pWD, u.d, u.mG, u.sigma, u.rm, pDV, pDE, capV, u.capP⟩ : L131RadRowsInput),
    pRadA, pRadBuf, pOutRR)
  (try subst pNext)
  have hEnd : pRadBuf + l131Phase4RadRowsSpace u.mG u.sigma u.capP =
      u.pBuf + l131RunPhase4RingsRadSpace u.mG u.sigma u.capCwork u.capP := by
    dsimp only [pRadBuf, pCwork, l131RunPhase4RingsRadSpace]; wr_omega
  rw [hEnd]
  have hcost : l131RunPhase4RingsRadCost u.mG u.sigma u.d.h u.n ≥
      (liftAllRingsCost u.sigma u.d.h capV + 140) + 240 +
      l131Phase4RadialsRowsCost u.mG u.sigma capV + 180 := by
    dsimp only [l131RunPhase4RingsRadCost, capV]; wr_omega
  subst hQ'
  sep_step

public theorem l131WriteHeaderA_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l131WriteHeaderA) :
    Meets w p f ((l131WriteHeaderASpec w).withCost fun _ _ => 280) := by
  sep_enter ⟨zCnt, pZList, pMz, outSph, pePtrs, outL, outF1, outSoc,
      pCAHp, p3BE, p3B1, pP3Tr, pP3P1, p4Soc, hp0⟩ with
    hw1 hosL hpeL holL hofL hsocL hpCA hp3BE hp3B1 hpTr hpP1 hp4S hpH
  rcases outSph with _ | ⟨s0, _ | ⟨s1, _ | _⟩⟩
  all_goals try (simp at hosL; done)
  rcases pePtrs with _ | ⟨e0, _ | ⟨e1, _ | ⟨e2, _ | ⟨e3, _ | ⟨e4, _ | ⟨e5, _ | ⟨e6, _ | ⟨e7, _ | ⟨e8, _ | ⟨e9, _ | ⟨e10, _ | ⟨e11, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hpeL; done)
  rcases outL with _ | ⟨l0, _ | ⟨l1, _ | _⟩⟩
  all_goals try (simp at holL; done)
  rcases outF1 with _ | ⟨f0, _ | ⟨f1, _ | ⟨f2, _ | _⟩⟩⟩
  all_goals try (simp at hofL; done)
  rcases outSoc with _ | ⟨u0, _ | ⟨u1, _ | _⟩⟩
  all_goals try (simp at hsocL; done)
  sep_apply (show Assn.free hp0 12 =
      Assn.list hp0 (List.replicate 4 0) * Assn.list (hp0 + 4) (List.replicate 4 0) *
      Assn.list (hp0 + 8) (List.replicate 4 0) by
    have h1 := free_split_r4c hp0 4 8; have h2 := free_split_r4c (hp0 + 4) 4 4
    rw [show (12 : ℕ) = 4 + 8 by rfl, h1, show (8 : ℕ) = 4 + 4 by rfl, h2]
    simp only [Nat.add_assoc, Assn.free, mul_assoc])
  sep_step; sep_step
  sep_step; sep_step
  sep_step; sep_step
  sep_step
  sep_step; sep_step
  sep_step; sep_step
  sep_step; sep_step
  sep_step; (try subst a); sep_step
  sep_step; sep_step
  sep_step; sep_step
  sep_step; sep_step
  sep_step; (try subst a); sep_step
  sep_apply (show Assn.list hp0 [zCnt, pZList, pMz, 1] *
      Assn.list (hp0 + 4) [s0, s1, e2, l1] * Assn.list (hp0 + 8) [f1, f2, u0, u1] =
      Assn.list hp0 [zCnt, pZList, pMz, 1, s0, s1, e2, l1, f1, f2, u0, u1] by
    rw [show hp0 + 4 = hp0 + ([zCnt, pZList, pMz, 1] : List ℕ).length from rfl, ← Assn.list_append]
    simp only [List.cons_append, List.nil_append]
    rw [show hp0 + 8 = hp0 + ([zCnt, pZList, pMz, 1, s0, s1, e2, l1] : List ℕ).length from rfl,
      ← Assn.list_append]; rfl)
  sep_step

public theorem l131WriteHeaderB_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l131WriteHeaderB) :
    Meets w p f ((l131WriteHeaderBSpec w).withCost fun _ _ => 260) := by
  sep_enter ⟨outR, vOut4, ePtrs, mW, outC, outRR, p4Rend, p4V, p4E, p4RR, hp0⟩ with
    horL hvo4L hepL hocL horrL hp4R hp4V hp4E hp4RR hpH
  rcases outR with _ | ⟨r0, _ | ⟨r1, _ | _⟩⟩
  all_goals try (simp at horL; done)
  rcases vOut4 with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩⟩
  all_goals try (simp at hvo4L; done)
  rcases ePtrs with _ | ⟨e0, _ | ⟨e1, _ | ⟨e2, _ | ⟨e3, _ | ⟨e4, _ | ⟨e5, _ | ⟨e6, _ | ⟨e7, _ | ⟨e8, _ | ⟨e9, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hepL; done)
  rcases outC with _ | ⟨c0, _ | ⟨c1, _ | _⟩⟩
  all_goals try (simp at hocL; done)
  rcases outRR with _ | ⟨q0, _ | ⟨q1, _ | ⟨q2, _ | ⟨q3, _ | _⟩⟩⟩⟩
  all_goals try (simp at horrL; done)
  sep_apply (show Assn.free (hp0 + 12) 11 =
      Assn.list (hp0 + 12) (List.replicate 4 0) * Assn.list (hp0 + 16) (List.replicate 4 0) *
      Assn.list (hp0 + 20) (List.replicate 3 0) by
    have h1 := free_split_r4c (hp0 + 12) 4 7; have h2 := free_split_r4c (hp0 + 16) 4 3
    rw [show (11 : ℕ) = 4 + 7 by rfl, h1, show hp0 + 12 + 4 = hp0 + 16 by wr_omega,
      show (7 : ℕ) = 4 + 3 by rfl, h2, show hp0 + 16 + 4 = hp0 + 20 by wr_omega]
    simp only [Assn.free, mul_assoc])
  sep_step; sep_step
  sep_step; sep_step
  sep_step; sep_step
  sep_step; (try subst a); sep_step
  sep_step; sep_step
  sep_step; sep_step
  sep_step; sep_step
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step
  sep_apply (show Assn.list (hp0 + 12) [r0, r1, v0, v1] *
      Assn.list (hp0 + 16) [e1, mW, c0, c1] * Assn.list (hp0 + 20) [q0, q1, q2] =
      Assn.list (hp0 + 12) [r0, r1, v0, v1, e1, mW, c0, c1, q0, q1, q2] by
    rw [show hp0 + 16 = (hp0 + 12) + ([r0, r1, v0, v1] : List ℕ).length by simp, ← Assn.list_append]
    simp only [List.cons_append, List.nil_append]
    rw [show hp0 + 20 = (hp0 + 12) + ([r0, r1, v0, v1, e1, mW, c0, c1] : List ℕ).length by simp,
      ← Assn.list_append]; rfl)
  sep_step

end MinorDecomp.Wall
