module

public import MinorDecomp.Wall.Lemma131WorkDriver
import MinorDecomp.Wram.FastArithHook

/-!
# Word-RAM Phase-4A Working-Society Composed Drivers for Lemma 13.1

Composes the verified working-cylinder post-peel, vertex/edge extraction, edge bucketing, and
society-serialization primitives from `Lemma131WorkDriver` and `Lemma131WorkAlgo` for Phase 4 of
**Lemma 13.1** (`lem:wall-state`, Section 13) of M. Hajiaghayi and M. JafariRaviz,
*Graph Minor Decomposition in Almost-Linear Time* (version of November 27, 2026) into six small
sub-drivers (each at most 20 statements and at most 2 procedure calls):

- `l131Phase4PostAlloc` and `l131Phase4WorkPost`: allocate buffers and run `workPostPeel`, producing
  `Ω_work`, `onW`, `annIdxs`, and `cellFace₂`.
- `l131Phase4WorkVerts`: allocates `pWVM, pVsW, pVTW` and runs `workMarkVerts` + `collectWorkVerts`,
  producing `vs_work`, `nWork`, and `vToWork`.
- `l131Phase4WorkEdgesAlloc` and `l131Phase4WorkEdges`: allocate edge/bucket/society buffers and run
  `workMarkEdges` + `workCollectBucketEdges`, producing `edges_work`, `mWork`, `eToWork`, and the
  `kAnn + 1` CSR edge buckets `(pWBOff, pWBDat)`.
- `l131Phase4EmitSoc`: runs `emitWorkSociety` to emit `S_work.encode` verbatim.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

private lemma free_split_p4a (a m n : ℕ) :
    Assn.free a (m + n) = Assn.free a m * Assn.free (a + m) n := by
  simp only [Assn.free, List.replicate_add, Assn.list_append, List.length_replicate]

/-! ## 1. `l131Phase4PostAlloc`, `l131Phase4WorkPost`, and `l131Phase4WorkVerts` -/

@[expose] public section

/-- Bump-allocate `[pOut4, pOmW, pOnW, pAnn, pCF2, pNext]` in `pBuf` and write all 6 words to
`pPtrs`, returning `pNext`. -/
wram_def l131Phase4PostAlloc (lenW, nG, kSph, nC, pBuf, pPtrs) {
  cur := pBuf
  mem[pPtrs + 0] := cur; cur := cur + 4
  mem[pPtrs + 1] := cur; cur := cur + lenW
  mem[pPtrs + 2] := cur; cur := cur + nG
  mem[pPtrs + 3] := cur; cur := cur + kSph
  mem[pPtrs + 4] := cur; cur := cur + nC
  mem[pPtrs + 5] := cur
  return cur
}

def l131Phase4PostSpace (lenW nG kSph nC : ℕ) : ℕ :=
  4 + lenW + nG + kSph + nC

def l131Phase4PostPtrs (lenW nG kSph nC pBuf : ℕ) : List ℕ :=
  let pOmW := pBuf + 4; let pOnW := pOmW + lenW; let pAnn := pOnW + nG
  let pCF2 := pAnn + kSph; let pNext := pCF2 + nC
  [pBuf, pOmW, pOnW, pAnn, pCF2, pNext]

def l131Phase4PostAllocSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (lenW, nG, kSph, nC, pBuf, pPtrs) args =>
    ⌜args = [lenW, nG, kSph, nC, pBuf, pPtrs] ∧
      pBuf + l131Phase4PostSpace lenW nG kSph nC < 2 ^ w ∧ pPtrs + 6 < 2 ^ w⌝ *
    Assn.free pPtrs 6
  post := fun (lenW, nG, kSph, nC, pBuf, pPtrs) args ret =>
    ⌜args = [lenW, nG, kSph, nC, pBuf, pPtrs] ∧
      ret = pBuf + l131Phase4PostSpace lenW nG kSph nC⌝ *
    Assn.list pPtrs (l131Phase4PostPtrs lenW nG kSph nC pBuf)

/-- Initialize `pOut4` and invoke `workPostPeel`, returning `kAnn`. -/
wram_def l131Phase4WorkPost (workPostP : ℕ) (pA, pPtrs) {
  pSLab := mem[pA + 0]; pGws := mem[pA + 1]; lenW := mem[pA + 2]
  pKept := mem[pA + 3]; kSph := mem[pA + 4]; pCF1 := mem[pA + 5]
  pSide2 := mem[pA + 6]; pOTN2 := mem[pA + 7]
  pOut4 := mem[pPtrs + 0]; pOmW := mem[pPtrs + 1]; pOnW := mem[pPtrs + 2]
  pAnn := mem[pPtrs + 3]; pCF2 := mem[pPtrs + 4]
  mem[pOut4 + 0] := pOmW; mem[pOut4 + 1] := pOnW; mem[pOut4 + 2] := pAnn; mem[pOut4 + 3] := pCF2
  kAnn := workPostP(pSLab, pGws, lenW, pKept, kSph, pCF1, pSide2, pOTN2, pOut4)
  return kAnn
}

structure L131WorkPostInput where
  (sLab gws kept cFace1 side2 otn2 : List ℕ)
  nG : ℕ
  (pSLab pGws pKept pCF1 pSide2 pOTN2 pBuf : ℕ)

def L131WorkPostInput.argWords (s : L131WorkPostInput) : List ℕ :=
  [s.pSLab, s.pGws, s.gws.length, s.pKept, s.kept.length, s.pCF1, s.pSide2, s.pOTN2]

def l131Phase4WorkPostSpec (w : ℕ) : Spec (L131WorkPostInput × ℕ × ℕ) where
  pre := fun (s, pA, pPtrs) args =>
    let k := s.kept.length; let nC := s.cFace1.length
    let pOut4 := s.pBuf; let pOmW := pOut4 + 4; let pOnW := pOmW + s.gws.length
    let pAnn := pOnW + s.nG; let pCF2 := pAnn + k
    ⌜args = [pA, pPtrs] ∧ 1 < 2 ^ w ∧
      (∀ x ∈ s.gws, x < s.sLab.length ∧ s.sLab.getD x 0 < s.nG) ∧
      (∀ i ∈ s.kept, i < nC ∧ s.cFace1.getD i 0 < s.side2.length ∧ s.cFace1.getD i 0 < s.otn2.length) ∧
      pA + 8 < 2 ^ w ∧ pPtrs + 6 < 2 ^ w ∧
      s.pBuf + l131Phase4PostSpace s.gws.length s.nG k nC < 2 ^ w ∧
      s.pSLab + s.sLab.length < 2 ^ w ∧ s.pGws + s.gws.length < 2 ^ w ∧
      s.pKept + k < 2 ^ w ∧ s.pCF1 + nC < 2 ^ w ∧
      s.pSide2 + s.side2.length < 2 ^ w ∧ s.pOTN2 + s.otn2.length < 2 ^ w⌝ *
    Assn.list pA s.argWords *
    Assn.list pPtrs (l131Phase4PostPtrs s.gws.length s.nG k nC s.pBuf) *
    Assn.list s.pSLab s.sLab * Assn.list s.pGws s.gws * Assn.list s.pKept s.kept *
    Assn.list s.pCF1 s.cFace1 * Assn.list s.pSide2 s.side2 * Assn.list s.pOTN2 s.otn2 *
    Assn.free pOut4 4 * Assn.free pOmW s.gws.length * Assn.free pOnW s.nG *
    Assn.free pAnn k * Assn.free pCF2 nC
  post := fun (s, pA, pPtrs) args ret =>
    let k := s.kept.length; let nC := s.cFace1.length
    let pOut4 := s.pBuf; let pOmW := pOut4 + 4; let pOnW := pOmW + s.gws.length
    let pAnn := pOnW + s.nG; let pCF2 := pAnn + k
    let wp : WorkPostPeelInput := ⟨s.sLab, s.gws, s.kept, s.cFace1, s.side2, s.otn2, s.nG, pOmW, pOnW, pAnn, pCF2⟩
    let ann := filterSubCellsPref s.kept s.cFace1 s.side2 k
    ⌜args = [pA, pPtrs] ∧ ret = ann.length⌝ *
    Assn.list pA s.argWords *
    Assn.list pPtrs (l131Phase4PostPtrs s.gws.length s.nG k nC s.pBuf) *
    Assn.list s.pSLab s.sLab * Assn.list s.pGws s.gws * Assn.list s.pKept s.kept *
    Assn.list s.pCF1 s.cFace1 * Assn.list s.pSide2 s.side2 * Assn.list s.pOTN2 s.otn2 *
    Assn.block pOut4 4 *
    Assn.list pOmW (workOmW wp) * Assn.list pOnW (workOnW wp) *
    Assn.list pAnn ann * Assn.free (pAnn + ann.length) (k - ann.length) *
    Assn.list pCF2 (mapSubFacesFold s.kept s.cFace1 s.otn2 nC k)

/-- Allocate `pWVM, pVsW, pVTW` (`3 * nG` words), run `workMarkVerts` and `collectWorkVerts`, and
write `[pVsW, nWork, pVTW, pNext]` to `pOut`. -/
wram_def l131Phase4WorkVerts (workMarkVP colWorkVP : ℕ) (pA, pBuf, pOut) {
  nG := mem[pA + 0]; pInZ := mem[pA + 1]; pWLab := mem[pA + 2]; fWork := mem[pA + 3]
  pCeV := mem[pA + 4]; ceVLen := mem[pA + 5]; pAnn := mem[pA + 6]; kAnn := mem[pA + 7]
  pVO := mem[pA + 8]; pVD := mem[pA + 9]
  pWVM := pBuf; pVsW := pWVM + nG; pVTW := pVsW + nG; pNext := pVTW + nG
  tmp := workMarkVP(pWLab, fWork, pCeV, ceVLen, pAnn, kAnn, pVO, pVD, pWVM)
  nWork := colWorkVP(nG, pInZ, pWVM, pVsW, pVTW)
  mem[pOut + 0] := pVsW; mem[pOut + 1] := nWork; mem[pOut + 2] := pVTW; mem[pOut + 3] := pNext
  return pNext
}

structure L131WorkVertsInput where
  (inZ wLab ceV ann : List ℕ)
  nC : ℕ
  fV : ℕ → List ℕ
  (pInZ pWLab pCeV pAnn pVO pVD : ℕ)

def L131WorkVertsInput.argWords (s : L131WorkVertsInput) : List ℕ :=
  [s.inZ.length, s.pInZ, s.pWLab, s.wLab.length, s.pCeV, s.ceV.length, s.pAnn, s.ann.length, s.pVO, s.pVD]

def l131Phase4WorkVertsSpec (w : ℕ) : Spec (L131WorkVertsInput × ℕ × ℕ × ℕ) where
  pre := fun (s, pA, pBuf, pOut) args =>
    let nG := s.inZ.length
    ⌜args = [pA, pBuf, pOut] ∧ 1 < 2 ^ w ∧
      (∀ v ∈ s.wLab, v < nG) ∧ (∀ v ∈ s.ceV, v < nG) ∧
      (∀ i ∈ s.ann, i < s.nC ∧ ∀ v ∈ s.fV i, v < nG) ∧
      pA + 10 < 2 ^ w ∧ pBuf + 3 * nG < 2 ^ w ∧ pOut + 4 < 2 ^ w ∧
      s.pInZ + nG < 2 ^ w ∧ s.pWLab + s.wLab.length < 2 ^ w ∧ s.pCeV + s.ceV.length < 2 ^ w ∧
      s.pAnn + s.ann.length < 2 ^ w ∧ s.pVO + s.nC + 1 < 2 ^ w ∧ s.pVD + start s.fV s.nC < 2 ^ w⌝ *
    Assn.list pA s.argWords * Assn.free pBuf (3 * nG) * Assn.free pOut 4 *
    Assn.list s.pInZ s.inZ * Assn.list s.pWLab s.wLab * Assn.list s.pCeV s.ceV *
    Assn.list s.pAnn s.ann * Assn.adj s.pVO s.pVD s.nC s.fV
  post := fun (s, pA, pBuf, pOut) args ret =>
    let nG := s.inZ.length
    let wm : WorkMarkVertsInput := ⟨s.wLab, s.ceV, s.ann, s.nC, nG, s.fV⟩
    let wvm := workVMarkList wm
    let vs := workVertsPref s.inZ wvm nG
    let pWVM := pBuf; let pVsW := pWVM + nG; let pVTW := pVsW + nG
    ⌜args = [pA, pBuf, pOut] ∧ ret = pBuf + 3 * nG⌝ *
    Assn.list pA s.argWords *
    Assn.list pOut [pVsW, vs.length, pVTW, pBuf + 3 * nG] *
    Assn.list s.pInZ s.inZ * Assn.list s.pWLab s.wLab * Assn.list s.pCeV s.ceV *
    Assn.list s.pAnn s.ann * Assn.adj s.pVO s.pVD s.nC s.fV *
    Assn.block pWVM nG *
    Assn.list pVsW vs * Assn.free (pVsW + vs.length) (nG - vs.length) *
    Assn.list pVTW (vToWorkFold s.inZ wvm nG nG)

def l131Phase4WorkVertsCost (fWork ceVLen kAnn totV nG : ℕ) : ℕ :=
  markSliceValCost fWork + markSliceValCost ceVLen + 80 * kAnn + 50 * totV + 40 +
  collectWorkVertsCost nG + 300

end

public theorem l131Phase4PostAlloc_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l131Phase4PostAlloc) :
    Meets w p f ((l131Phase4PostAllocSpec w).withCost fun _ _ => 180) := by
  sep_enter ⟨lenW, nG, kSph, nC, pBuf, pPtrs⟩ with hpB hpP
  have hsp : l131Phase4PostSpace lenW nG kSph nC = 4 + lenW + nG + kSph + nC := rfl
  rw [hsp] at hpB
  sep_apply (show Assn.free pPtrs 6 = Assn.list pPtrs (List.replicate 6 0) from rfl)
  sep_step
  sep_step; sep_step
  sep_step; sep_step; (try subst cur)
  sep_step; sep_step; (try subst cur)
  sep_step; sep_step; (try subst cur)
  sep_step; sep_step; (try subst cur)
  sep_step
  sep_step

public theorem l131Phase4WorkPost_meets {w : ℕ} {p : Program} {f workPostP : ℕ}
    (hp : p.procs[f]? = some (l131Phase4WorkPost workPostP))
    (hWP : Meets w p workPostP ((workPostPeelSpec w).withCost fun s _ =>
      workPostPeelCost s.gws.length s.kept.length)) :
    Meets w p f ((l131Phase4WorkPostSpec w).withCost fun (s, _, _) _ =>
      workPostPeelCost s.gws.length s.kept.length + 220) := by
  sep_enter ⟨s, pA, pPtrs⟩ with hw1 hgws hkept hpA hpP hpB hpSL hpGws hpKept hpCF1 hpS2 hpO2
  wr_set k := s.kept.length; wr_set nC := s.cFace1.length
  wr_set pOut4 := s.pBuf; wr_set pOmW := pOut4 + 4; wr_set pOnW := pOmW + s.gws.length
  wr_set pAnn := pOnW + s.nG; wr_set pCF2 := pAnn + k; wr_set pNext := pCF2 + nC
  have hsp_eq : pNext = s.pBuf + l131Phase4PostSpace s.gws.length s.nG k nC := by
    dsimp only [pNext, pCF2, pAnn, pOnW, pOmW, pOut4, l131Phase4PostSpace]; wr_omega
  have hAW : s.argWords =
      [s.pSLab, s.pGws, s.gws.length, s.pKept, k, s.pCF1, s.pSide2, s.pOTN2] := rfl
  have hPW : l131Phase4PostPtrs s.gws.length s.nG k nC s.pBuf =
      [pOut4, pOmW, pOnW, pAnn, pCF2, pNext] := rfl
  sep_apply (congrArg (Assn.list pA) hAW)
  sep_apply (congrArg (Assn.list pPtrs) hPW)
  sep_apply (show Assn.free pOut4 4 = Assn.list pOut4 (List.replicate 4 0) from rfl)
  sep_step; (try subst pSLab); sep_step; (try subst pGws); sep_step; (try subst lenW)
  sep_step; (try subst pKept); sep_step; (try subst kSph); sep_step; (try subst pCF1)
  sep_step; (try subst pSide2); sep_step; (try subst pOTN2)
  sep_step; (try subst pOut4_1); sep_step; (try subst pOmW_1); sep_step; (try subst pOnW_1)
  sep_step; (try subst pAnn_1); sep_step; (try subst pCF2_1)
  sep_step; sep_step; sep_step; sep_step
  sep_step from (⟨s.sLab, s.gws, s.kept, s.cFace1, s.side2, s.otn2, s.nG, pOmW, pOnW, pAnn, pCF2⟩ : WorkPostPeelInput)
  (try subst kAnn)
  sep_apply (Assn.list_le_block (a := pOut4) (n := 4) (by simp))
  sep_apply (congrArg (Assn.list pA) hAW.symm)
  sep_apply (congrArg (Assn.list pPtrs) hPW.symm)
  sep_step
  · dsimp only [k]; wr_omega

public theorem l131Phase4WorkVerts_meets {w : ℕ} {p : Program} {f workMarkVP colWorkVP : ℕ}
    (hp : p.procs[f]? = some (l131Phase4WorkVerts workMarkVP colWorkVP))
    (hMV : Meets w p workMarkVP ((workMarkVertsSpec w).withCost fun s _ => workMarkVertsCost s))
    (hCV : Meets w p colWorkVP ((collectWorkVertsSpec w).withCost fun x _ => collectWorkVertsCost x.1.length)) :
    Meets w p f ((l131Phase4WorkVertsSpec w).withCost fun (s, _, _, _) _ =>
      l131Phase4WorkVertsCost s.wLab.length s.ceV.length s.ann.length
        (s.ann.map fun i => (s.fV i).length).sum s.inZ.length) := by
  sep_enter ⟨s, pA, pBuf, pOut⟩ with hw1 hwl hcv hann hpA hpBuf hpOut hpZ hpWL hpCV hpAnn hpVO hpVD
  wr_set nG := s.inZ.length
  wr_set pWVM := pBuf; wr_set pVsW := pWVM + nG; wr_set pVTW := pVsW + nG
  have hsp : Assn.free pBuf (3 * nG) = Assn.free pWVM nG * Assn.free pVsW nG * Assn.free pVTW nG := by
    rw [show 3 * nG = nG + (nG + nG) by wr_omega, free_split_p4a, free_split_p4a, ← mul_assoc]
  sep_apply hsp
  have hAW : s.argWords =
      [nG, s.pInZ, s.pWLab, s.wLab.length, s.pCeV, s.ceV.length, s.pAnn, s.ann.length, s.pVO, s.pVD] := rfl
  sep_apply (congrArg (Assn.list pA) hAW)
  sep_apply (show Assn.free pOut 4 = Assn.list pOut (List.replicate 4 0) from rfl)
  sep_step; (try subst nG_1); sep_step; (try subst pInZ); sep_step; (try subst pWLab); sep_step; (try subst fWork)
  sep_step; (try subst pCeV); sep_step; (try subst ceVLen); sep_step; (try subst pAnn); sep_step; (try subst kAnn)
  sep_step; (try subst pVO); sep_step; (try subst pVD)
  sep_step; sep_step; sep_step; (try subst pVTW_1); sep_step; (try subst pNext)
  let wm : WorkMarkVertsInput := ⟨s.wLab, s.ceV, s.ann, s.nC, nG, s.fV⟩
  sep_step from wm
  have hwvmL : (workVMarkList wm).length = nG := by
    simp [workVMarkList, wm, markCellsFold_length, markSliceFold_length]
  sep_step from (s.inZ, workVMarkList wm)
  (try subst nWork)
  sep_step; sep_step; sep_step; sep_step
  rw [show pBuf + nG + nG + nG = pBuf + 3 * nG by wr_omega]
  sep_apply (Assn.list_le_block (a := pWVM) (n := nG) hwvmL)
  sep_apply (congrArg (Assn.list pA) hAW.symm)
  dsimp only [l131Phase4WorkVertsCost, workMarkVertsCost, markCellsValCost, wm, nG]
  sep_step

/-! ## 2. `l131Phase4WorkEdgesAlloc`, `l131Phase4WorkEdges`, and `l131Phase4EmitSoc` -/

@[expose] public section

/-- Bump-allocate the 9 working-edge, bucket, and society buffers in `pBuf`, writing the 10-word
table `[pWEOw, pEW, pETW, pEWOw, pB3, pWBOff, pWBCur, pWBDat, pSwork, pNext]` to `pPtrs` and
returning `pNext`. -/
wram_def l131Phase4WorkEdgesAlloc (mG, kAnn, capS, pBuf, pPtrs) {
  k1 := kAnn + 1; k2 := k1 + 1; cur := pBuf
  mem[pPtrs + 0] := cur; cur := cur + mG
  mem[pPtrs + 1] := cur; cur := cur + mG
  mem[pPtrs + 2] := cur; cur := cur + mG
  mem[pPtrs + 3] := cur; cur := cur + mG
  mem[pPtrs + 4] := cur; cur := cur + 3
  mem[pPtrs + 5] := cur; cur := cur + k2
  mem[pPtrs + 6] := cur; cur := cur + k1
  mem[pPtrs + 7] := cur; cur := cur + mG
  mem[pPtrs + 8] := cur; cur := cur + capS
  mem[pPtrs + 9] := cur
  return cur
}

def l131Phase4WorkEdgesSpace (mG kAnn capS : ℕ) : ℕ :=
  6 + 5 * mG + 2 * kAnn + capS

def l131Phase4WorkEdgesPtrs (mG kAnn capS pBuf : ℕ) : List ℕ :=
  let pEW := pBuf + mG; let pETW := pEW + mG; let pEWOw := pETW + mG; let pB3 := pEWOw + mG
  let pWBOff := pB3 + 3; let pWBCur := pWBOff + (kAnn + 2); let pWBDat := pWBCur + (kAnn + 1)
  let pSwork := pWBDat + mG; let pNext := pSwork + capS
  [pBuf, pEW, pETW, pEWOw, pB3, pWBOff, pWBCur, pWBDat, pSwork, pNext]

def l131Phase4WorkEdgesAllocSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (mG, kAnn, capS, pBuf, pPtrs) args =>
    ⌜args = [mG, kAnn, capS, pBuf, pPtrs] ∧
      pBuf + l131Phase4WorkEdgesSpace mG kAnn capS < 2 ^ w ∧ pPtrs + 10 < 2 ^ w⌝ *
    Assn.free pPtrs 10
  post := fun (mG, kAnn, capS, pBuf, pPtrs) args ret =>
    ⌜args = [mG, kAnn, capS, pBuf, pPtrs] ∧
      ret = pBuf + l131Phase4WorkEdgesSpace mG kAnn capS⌝ *
    Assn.list pPtrs (l131Phase4WorkEdgesPtrs mG kAnn capS pBuf)

/-- Initialize `pB3`, run `workMarkEdges` and `workCollectBucketEdges`, returning `mWork`. -/
wram_def l131Phase4WorkEdges (workMarkEP colBuckEP : ℕ) (pA, pPtrs) {
  mG := mem[pA + 0]; pCeE := mem[pA + 1]; ceELen := mem[pA + 2]
  pAnn := mem[pA + 3]; kAnn := mem[pA + 4]; pEO := mem[pA + 5]
  pED := mem[pA + 6]; pCTG := mem[pA + 7]
  pWEOw := mem[pPtrs + 0]; pEW := mem[pPtrs + 1]; pETW := mem[pPtrs + 2]
  pEWOw := mem[pPtrs + 3]; pB3 := mem[pPtrs + 4]
  pWBOff := mem[pPtrs + 5]; pWBCur := mem[pPtrs + 6]; pWBDat := mem[pPtrs + 7]
  mem[pB3 + 0] := pWBOff; mem[pB3 + 1] := pWBCur; mem[pB3 + 2] := pWBDat
  tmp := workMarkEP(pCeE, ceELen, pAnn, kAnn, pEO, pED, pCTG, pWEOw)
  mW := colBuckEP(mG, kAnn, pWEOw, pEW, pETW, pEWOw, pB3)
  return mW
}

structure L131WorkEdgesInput where
  (ceE ann compEdgeToG : List ℕ)
  (nC mG capS : ℕ)
  fE : ℕ → List ℕ
  (pCeE pAnn pEO pED pCTG pBuf : ℕ)

def L131WorkEdgesInput.argWords (s : L131WorkEdgesInput) : List ℕ :=
  [s.mG, s.pCeE, s.ceE.length, s.pAnn, s.ann.length, s.pEO, s.pED, s.pCTG]

def l131Phase4WorkEdgesSpec (w : ℕ) : Spec (L131WorkEdgesInput × ℕ × ℕ) where
  pre := fun (s, pA, pPtrs) args =>
    let k := s.ann.length
    let pWEOw := s.pBuf; let pEW := pWEOw + s.mG; let pETW := pEW + s.mG
    let pEWOw := pETW + s.mG; let pB3 := pEWOw + s.mG; let pWBOff := pB3 + 3
    let pWBCur := pWBOff + (k + 2); let pWBDat := pWBCur + (k + 1)
    ⌜args = [pA, pPtrs] ∧
      (∀ e ∈ s.ceE, e < s.mG) ∧
      (∀ i ∈ s.ann, i < s.nC ∧ ∀ j ∈ s.fE i, j < s.compEdgeToG.length ∧ s.compEdgeToG.getD j 0 < s.mG) ∧
      2 + k < 2 ^ w ∧
      pA + 8 < 2 ^ w ∧ pPtrs + 10 < 2 ^ w ∧
      s.pBuf + l131Phase4WorkEdgesSpace s.mG k s.capS < 2 ^ w ∧
      s.pCeE + s.ceE.length < 2 ^ w ∧ s.pAnn + k < 2 ^ w ∧
      s.pEO + s.nC + 1 < 2 ^ w ∧ s.pED + start s.fE s.nC < 2 ^ w ∧
      s.pCTG + s.compEdgeToG.length < 2 ^ w⌝ *
    Assn.list pA s.argWords *
    Assn.list pPtrs (l131Phase4WorkEdgesPtrs s.mG k s.capS s.pBuf) *
    Assn.list s.pCeE s.ceE * Assn.list s.pAnn s.ann *
    Assn.adj s.pEO s.pED s.nC s.fE * Assn.list s.pCTG s.compEdgeToG *
    Assn.free pWEOw s.mG * Assn.free pEW s.mG * Assn.free pETW s.mG * Assn.free pEWOw s.mG *
    Assn.free pB3 3 * Assn.free pWBOff (k + 2) * Assn.free pWBCur (k + 1) * Assn.free pWBDat s.mG
  post := fun (s, pA, pPtrs) args ret =>
    let k := s.ann.length
    let pWEOw := s.pBuf; let pEW := pWEOw + s.mG; let pETW := pEW + s.mG
    let pEWOw := pETW + s.mG; let pB3 := pEWOw + s.mG; let pWBOff := pB3 + 3
    let pWBCur := pWBOff + (k + 2); let pWBDat := pWBCur + (k + 1)
    let ow := workEOwnerList ⟨s.ceE, s.ann, s.nC, s.mG, s.fE, s.compEdgeToG⟩
    let es := workEdgesPref ow s.mG
    let ewOw := workEdgeOwners ow s.mG
    let totB := start (bucketList ewOw es.length) (k + 1)
    ⌜args = [pA, pPtrs] ∧ ret = es.length⌝ *
    Assn.list pA s.argWords *
    Assn.list pPtrs (l131Phase4WorkEdgesPtrs s.mG k s.capS s.pBuf) *
    Assn.list s.pCeE s.ceE * Assn.list s.pAnn s.ann *
    Assn.adj s.pEO s.pED s.nC s.fE * Assn.list s.pCTG s.compEdgeToG *
    Assn.block pWEOw s.mG * Assn.block pEWOw s.mG * Assn.block pB3 3 * Assn.block pWBCur (k + 1) *
    Assn.list pEW es * Assn.free (pEW + es.length) (s.mG - es.length) *
    Assn.list pETW (eToWorkFold ow s.mG s.mG) *
    Assn.adj pWBOff pWBDat (k + 1) (bucketList ewOw es.length) *
    Assn.free (pWBDat + totB) (s.mG - totB)

def l131Phase4WorkEdgesCost (ceELen kAnn totE mG : ℕ) : ℕ :=
  markSliceValCost ceELen + 90 * kAnn + 60 * totE + 40 +
  workCollectBucketEdgesCost mG kAnn + 340

/-- Emit `concreteWorkSociety.encode` at `pSwork`, reading `[pG, pEW, mW, nW, pVTW, pOmW, lenW]`
from `pA` and returning `lenSwork`. -/
wram_def l131Phase4EmitSoc (emitSocP : ℕ) (pA, pSwork) {
  pG := mem[pA + 0]; pEW := mem[pA + 1]; mW := mem[pA + 2]; nW := mem[pA + 3]
  pVTW := mem[pA + 4]; pOmW := mem[pA + 5]; lenW := mem[pA + 6]
  lenS := emitSocP(pG, pEW, mW, nW, pVTW, pOmW, lenW, pSwork, 0)
  return lenS
}

structure L131EmitSocInput where
  G : Graph
  vs_work : List ℕ
  edges_work : List (Fin G.m)
  (vToWork omW : List ℕ)
  capS : ℕ
  (pG pEW pVTW pOmW : ℕ)

def L131EmitSocInput.argWords (s : L131EmitSocInput) : List ℕ :=
  [s.pG, s.pEW, s.edges_work.length, s.vs_work.length, s.pVTW, s.pOmW, s.omW.length]

def l131Phase4EmitSocSpec (w : ℕ) : Spec (L131EmitSocInput × ℕ × ℕ) where
  pre := fun (s, pA, pSwork) args =>
    let len := 2 + 2 * s.edges_work.length + s.omW.length + 1
    ⌜args = [pA, pSwork] ∧
      s.G.IsValid ∧ s.vToWork.length = s.G.n ∧
      (∀ e ∈ s.edges_work, (s.G.edge e).1 ∈ s.vs_work ∧ (s.G.edge e).2 ∈ s.vs_work) ∧
      (∀ v ∈ s.omW, v < s.G.n ∧ v ∈ s.vs_work) ∧
      (∀ v ∈ s.vs_work, s.vToWork.getD v 0 = s.vs_work.idxOf v) ∧
      len ≤ s.capS ∧ s.vs_work.length < 2 ^ w ∧
      pA + 7 < 2 ^ w ∧ s.pG + s.G.encode.length < 2 ^ w ∧
      s.pEW + s.edges_work.length < 2 ^ w ∧ s.pVTW + s.G.n < 2 ^ w ∧
      s.pOmW + s.omW.length < 2 ^ w ∧ pSwork + s.capS < 2 ^ w⌝ *
    Assn.list pA s.argWords *
    Assn.list s.pG s.G.encode * Assn.list s.pEW (s.edges_work.map Fin.val) *
    Assn.list s.pVTW s.vToWork * Assn.list s.pOmW s.omW * Assn.free pSwork s.capS
  post := fun (s, pA, pSwork) args ret =>
    let Sw := concreteWorkSociety s.G s.vs_work s.edges_work s.omW
    let len := 2 + 2 * s.edges_work.length + s.omW.length + 1
    ⌜args = [pA, pSwork] ∧ ret = len⌝ *
    Assn.list pA s.argWords *
    Assn.list s.pG s.G.encode * Assn.list s.pEW (s.edges_work.map Fin.val) *
    Assn.list s.pVTW s.vToWork * Assn.list s.pOmW s.omW *
    Assn.list pSwork Sw.encode * Assn.free (pSwork + len) (s.capS - len)

end

private lemma markSliceFold_le_p4 (src : List ℕ) (off val : ℕ) (dst : List ℕ) (m : ℕ)
    (h0 : ∀ x < dst.length, dst.getD x 0 ≤ val) :
    ∀ x < (markSliceFold src off val dst m).length, (markSliceFold src off val dst m).getD x 0 ≤ val := by
  induction m with
  | zero => exact h0
  | succ k ih =>
    intro x hx
    simp only [markSliceFold] at hx ⊢
    have hlen : (markSliceFold src off val dst k).length = dst.length := markSliceFold_length ..
    rw [List.length_set] at hx
    by_cases h : x = src.getD (off + k) 0
    · rw [h, List.getD_eq_getElem _ _ (by rw [List.length_set]; exact h ▸ hx), List.getElem_set_self]
    · rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; exact hx), List.getElem_set_ne (Ne.symm h),
          ← List.getD_eq_getElem _ _ hx]
      exact ih x hx

private lemma markCellsMappedFold_le_p4 (idxs : List ℕ) (f : ℕ → List ℕ) (mapTbl : List ℕ)
    (baseVal : ℕ) (dst : List ℕ) (h0 : ∀ x < dst.length, dst.getD x 0 ≤ baseVal - 1) :
    ∀ k ≤ idxs.length, ∀ x < dst.length,
      (markCellsMappedFold idxs f mapTbl baseVal dst k).getD x 0 ≤ baseVal + k - 1 := by
  intro k
  induction k with
  | zero => intro _ x hx; simpa [markCellsMappedFold] using h0 x hx
  | succ m ih =>
    intro hm x hx
    have hlen := markCellsMappedFold_length idxs f mapTbl baseVal dst m
    simp only [markCellsMappedFold]
    rw [markMappedFold_getD _ 0 mapTbl (baseVal + m) _ _ x (by rw [hlen]; exact hx)]
    split_ifs
    · wr_omega
    · have := ih (by wr_omega) x hx; wr_omega

public theorem l131Phase4WorkEdgesAlloc_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l131Phase4WorkEdgesAlloc) :
    Meets w p f ((l131Phase4WorkEdgesAllocSpec w).withCost fun _ _ => 280) := by
  sep_enter ⟨mG, kAnn, capS, pBuf, pPtrs⟩ with hpB hpP
  wr_set k1 := kAnn + 1; wr_set k2 := k1 + 1
  have hsp : l131Phase4WorkEdgesSpace mG kAnn capS = mG + mG + mG + mG + 3 + k2 + k1 + mG + capS := by
    dsimp only [l131Phase4WorkEdgesSpace, k2, k1]; wr_omega
  rw [hsp] at hpB
  sep_apply (show Assn.free pPtrs 10 =
      Assn.list pPtrs (List.replicate 5 0) * Assn.list (pPtrs + 5) (List.replicate 5 0) by
    have := free_split_p4a pPtrs 5 5; simpa [Assn.free] using this)
  sep_step; sep_step; subst k2_1; rw [show kAnn + 1 + 1 = k2 by rfl]; sep_step
  sep_step; sep_step
  sep_step; sep_step; (try subst cur)
  sep_step; sep_step; (try subst cur)
  sep_step; sep_step; (try subst cur)
  sep_step; sep_step; (try subst cur)
  sep_step; sep_step; (try subst cur)
  sep_step; sep_step; (try subst cur)
  sep_step; sep_step; (try subst cur)
  sep_step; sep_step; (try subst cur)
  sep_step
  have hjoin : Assn.list pPtrs
        [pBuf, pBuf + mG, pBuf + mG + mG, pBuf + mG + mG + mG, pBuf + mG + mG + mG + mG] *
      Assn.list (pPtrs + 5)
        [pBuf + mG + mG + mG + mG + 3,
         pBuf + mG + mG + mG + mG + 3 + k2,
         pBuf + mG + mG + mG + mG + 3 + k2 + k1,
         pBuf + mG + mG + mG + mG + 3 + k2 + k1 + mG,
         pBuf + mG + mG + mG + mG + 3 + k2 + k1 + mG + capS] =
      Assn.list pPtrs (l131Phase4WorkEdgesPtrs mG kAnn capS pBuf) := by
    rw [show pPtrs + 5 = pPtrs + ([pBuf, pBuf + mG, pBuf + mG + mG, pBuf + mG + mG + mG,
      pBuf + mG + mG + mG + mG] : List ℕ).length from rfl, ← Assn.list_append]
    rfl
  sep_apply hjoin
  sep_step

public theorem l131Phase4WorkEdges_meets {w : ℕ} {p : Program} {f workMarkEP colBuckEP : ℕ}
    (hp : p.procs[f]? = some (l131Phase4WorkEdges workMarkEP colBuckEP))
    (hME : Meets w p workMarkEP ((workMarkEdgesSpec w).withCost fun s _ => workMarkEdgesCost s))
    (hCB : Meets w p colBuckEP ((workCollectBucketEdgesSpec w).withCost fun s _ =>
      workCollectBucketEdgesCost s.wEOwner.length s.kAnn)) :
    Meets w p f ((l131Phase4WorkEdgesSpec w).withCost fun (s, _, _) _ =>
      l131Phase4WorkEdgesCost s.ceE.length s.ann.length
        (s.ann.map fun i => (s.fE i).length).sum s.mG) := by
  sep_enter ⟨s, pA, pPtrs⟩ with hce hann h2k hpA hpP hpB hpCE hpAnn hpEO hpED hpCTG
  wr_set k := s.ann.length
  wr_set pWEOw := s.pBuf; wr_set pEW := pWEOw + s.mG; wr_set pETW := pEW + s.mG
  wr_set pEWOw := pETW + s.mG; wr_set pB3 := pEWOw + s.mG; wr_set pWBOff := pB3 + 3
  wr_set pWBCur := pWBOff + (k + 2); wr_set pWBDat := pWBCur + (k + 1)
  wr_set pSwork := pWBDat + s.mG; wr_set pNext := pSwork + s.capS
  have hsp_eq : pNext = s.pBuf + l131Phase4WorkEdgesSpace s.mG k s.capS := by
    dsimp only [pNext, pSwork, pWBDat, pWBCur, pWBOff, pB3, pEWOw, pETW, pEW, pWEOw,
      l131Phase4WorkEdgesSpace]; wr_omega
  have hAW : s.argWords = [s.mG, s.pCeE, s.ceE.length, s.pAnn, k, s.pEO, s.pED, s.pCTG] := rfl
  have hPW : l131Phase4WorkEdgesPtrs s.mG k s.capS s.pBuf =
      [pWEOw, pEW, pETW, pEWOw, pB3, pWBOff, pWBCur, pWBDat, pSwork, pNext] := rfl
  sep_apply (congrArg (Assn.list pA) hAW)
  sep_apply (congrArg (Assn.list pPtrs) hPW)
  sep_apply (show Assn.free pB3 3 = Assn.list pB3 (List.replicate 3 0) from rfl)
  sep_step; (try subst mG); sep_step; (try subst pCeE); sep_step; (try subst ceELen)
  sep_step; (try subst pAnn); sep_step; (try subst kAnn); sep_step; (try subst pEO)
  sep_step; (try subst pED); sep_step; (try subst pCTG)
  sep_step; (try subst pWEOw_1); sep_step; (try subst pEW_1); sep_step; (try subst pETW_1)
  sep_step; (try subst pEWOw_1); sep_step; (try subst pB3_1)
  sep_step; (try subst pWBOff_1); sep_step; (try subst pWBCur_1); sep_step; (try subst pWBDat_1)
  sep_step; sep_step; sep_step
  let me : WorkMarkEdgesInput := ⟨s.ceE, s.ann, s.nC, s.mG, s.fE, s.compEdgeToG⟩
  have hpWEOw_fit : pWEOw + me.mG < 2 ^ w := by
    dsimp only [pWEOw, me, l131Phase4WorkEdgesSpace] at hpB ⊢; wr_omega
  sep_step from me
  let ow := workEOwnerList me
  have howL : ow.length = s.mG := by
    simp [ow, workEOwnerList, me, markCellsMappedFold_length, markSliceFold_length]
  have howLe : ∀ e < ow.length, ow.getD e 0 ≤ k + 1 := by
    intro e he
    have he1 : ∀ x < (markSliceFold s.ceE 0 1 (List.replicate s.mG 0) s.ceE.length).length,
        (markSliceFold s.ceE 0 1 (List.replicate s.mG 0) s.ceE.length).getD x 0 ≤ 1 := fun x hx =>
      markSliceFold_le_p4 s.ceE 0 1 (List.replicate s.mG 0) s.ceE.length
        (fun y hy => by simp) x hx
    have hlt1 : e < (markSliceFold s.ceE 0 1 (List.replicate s.mG 0) s.ceE.length).length := by
      rw [markSliceFold_length, List.length_replicate, ← howL]; exact he
    have h2 := markCellsMappedFold_le_p4 s.ann s.fE s.compEdgeToG 2
      (markSliceFold s.ceE 0 1 (List.replicate s.mG 0) s.ceE.length) he1 k le_rfl e hlt1
    dsimp only [ow, workEOwnerList, me, k] at h2 ⊢
    wr_omega
  rw [← howL]
  sep_step from (⟨ow, k, pWBOff, pWBCur, pWBDat⟩ : WorkCollectBucketInput)
  (try subst mW)
  rw [howL]
  have hes_le : (workEdgesPref ow s.mG).length ≤ s.mG := by
    simpa [workEdgesPref] using List.length_filter_le _ (List.range s.mG)
  sep_apply (Assn.list_le_block (a := pB3) (n := 3) (by simp))
  sep_apply (Assn.list_le_block (a := pWEOw) (n := s.mG) howL)
  sep_apply (show Assn.list pEWOw (workEdgeOwners ow s.mG) *
      Assn.free (pEWOw + (workEdgesPref ow s.mG).length) (s.mG - (workEdgesPref ow s.mG).length) ≤
      Assn.block pEWOw s.mG by
    have hl : (workEdgeOwners ow s.mG).length = (workEdgesPref ow s.mG).length := by simp [workEdgeOwners]
    rw [show pEWOw + (workEdgesPref ow s.mG).length = pEWOw + (workEdgeOwners ow s.mG).length by rw [hl],
      Assn.free, ← Assn.list_append]
    exact Assn.list_le_block (by simp [hl]; wr_omega))
  sep_apply (congrArg (Assn.list pA) hAW.symm)
  sep_apply (congrArg (Assn.list pPtrs) hPW.symm)
  dsimp only [l131Phase4WorkEdgesCost, workMarkEdgesCost, markCellsMappedValCost, me, k]
  sep_step

public theorem l131Phase4EmitSoc_meets {w : ℕ} {p : Program} {f emitSocP : ℕ}
    (hp : p.procs[f]? = some (l131Phase4EmitSoc emitSocP))
    (hES : Meets w p emitSocP ((emitWorkSocietySpec w).withCost fun s _ =>
      emitWorkSocietyCost s.edges_work.length s.omW.length)) :
    Meets w p f ((l131Phase4EmitSocSpec w).withCost fun (s, _, _) _ =>
      emitWorkSocietyCost s.edges_work.length s.omW.length + 180) := by
  sep_enter ⟨s, pA, pSwork⟩ with hG hvtwL heMem homMem hvtwEq hcap hnwW hpA hpG hpEW hpVTW hpOm hpS
  have hAW : s.argWords =
      [s.pG, s.pEW, s.edges_work.length, s.vs_work.length, s.pVTW, s.pOmW, s.omW.length] := rfl
  sep_apply (congrArg (Assn.list pA) hAW)
  sep_apply (show Assn.free pSwork s.capS = Assn.list pSwork [] * Assn.free (pSwork + ([] : List ℕ).length) s.capS by
    simp [Assn.list_nil])
  sep_step; (try subst pG); sep_step; (try subst pEW); sep_step; (try subst mW); sep_step; (try subst nW)
  sep_step; (try subst pVTW); sep_step; (try subst pOmW); sep_step; (try subst lenW)
  sep_step from (⟨s.G, s.vs_work, s.edges_work, s.vToWork, s.omW, [], s.capS⟩ : EmitWorkSocInput)
  (try subst lenS)
  simp only [List.length_nil, Nat.zero_add]
  sep_apply (congrArg (Assn.list pA) hAW.symm)
  sep_step

end MinorDecomp.Wall
