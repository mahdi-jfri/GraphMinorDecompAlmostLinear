module

public import MinorDecomp.Wall.Lemma131SphereDriver
import MinorDecomp.Wram.FastArithHook

/-!
# Word-RAM Phase-3 Sphere-Rendition Composed Drivers for Lemma 13.1

Composes the verified sphere-rendition primitives from `Lemma131SphereDriver` and
`Lemma131SphereAlgo` for Phase 3 of **Lemma 13.1** (`lem:wall-state`, Section 13)
of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time*
(version of November 27, 2026) into five small sub-drivers (each at most 20 statements and at most 2
procedure calls):

- `l131Phase3SphPEAlloc`: bump-allocates the 11 post-peel and edge-bucketing buffers.
- `l131Phase3SphPost`: initializes `pOut4` and runs `spherePostPeel`, producing `Ω_e`, `Γ_work_sph`,
  `keptSphIdxs`, and `cellFace₁`.
- `l131Phase3SphEdges`: initializes `pB3` and runs `sphereEdgesPhase`, producing bucketed non-vortex
  cell edges and `c_e.edges`.
- `l131Phase3SphVerts`: allocates `pOmM, pVM, pCeV` and runs `sphereMarkVerts` +
  `collectCenterVerts`, producing `omMark` (reused as `onE` in Phase 4) and `c_e.verts`.
- `l131Phase3SphEmit`: runs `sphereEmitHead` and `emitSphOrdCells` to emit `R_sph.encode` verbatim.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

private lemma free_split_p3s (a m n : ℕ) :
    Assn.free a (m + n) = Assn.free a m * Assn.free (a + m) n := by
  simp only [Assn.free, List.replicate_add, Assn.list_append, List.length_replicate]

/-! ## 1. `l131Phase3SphPEAlloc`, `l131Phase3SphPost`, and `l131Phase3SphEdges` -/

@[expose] public section

/-- Bump-allocate the 11 sphere post-peel and edge-bucketing buffers in `pBuf`, writing the 12-word
table `[pOut4, pOmE, pGws, pKept, pCF1, pEOw, pB3, pBOff, pBCur, pBDat, pCeE, pNext]` to `pPtrs`
and returning `pNext`. -/
wram_def l131Phase3SphPEAlloc (lenE, lenW, nC, mG, pBuf, pPtrs) {
  nC1 := nC + 1; cur := pBuf
  mem[pPtrs + 0] := cur; cur := cur + 4
  mem[pPtrs + 1] := cur; cur := cur + lenE
  mem[pPtrs + 2] := cur; cur := cur + lenW
  mem[pPtrs + 3] := cur; cur := cur + nC
  mem[pPtrs + 4] := cur; cur := cur + nC
  mem[pPtrs + 5] := cur; cur := cur + mG
  mem[pPtrs + 6] := cur; cur := cur + 3
  mem[pPtrs + 7] := cur; cur := cur + nC1
  mem[pPtrs + 8] := cur; cur := cur + nC
  mem[pPtrs + 9] := cur; cur := cur + mG
  mem[pPtrs + 10] := cur; cur := cur + mG
  mem[pPtrs + 11] := cur
  return cur
}

def l131Phase3SphPESpace (lenE lenW nC mG : ℕ) : ℕ :=
  8 + lenE + lenW + 4 * nC + 3 * mG

def l131Phase3SphPEPtrs (lenE lenW nC mG pBuf : ℕ) : List ℕ :=
  let pOmE := pBuf + 4; let pGws := pOmE + lenE; let pKept := pGws + lenW
  let pCF1 := pKept + nC; let pEOw := pCF1 + nC; let pB3 := pEOw + mG
  let pBOff := pB3 + 3; let pBCur := pBOff + (nC + 1); let pBDat := pBCur + nC
  let pCeE := pBDat + mG; let pNext := pCeE + mG
  [pBuf, pOmE, pGws, pKept, pCF1, pEOw, pB3, pBOff, pBCur, pBDat, pCeE, pNext]

def l131Phase3SphPEAllocSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (lenE, lenW, nC, mG, pBuf, pPtrs) args =>
    ⌜args = [lenE, lenW, nC, mG, pBuf, pPtrs] ∧
      pBuf + l131Phase3SphPESpace lenE lenW nC mG < 2 ^ w ∧ pPtrs + 12 < 2 ^ w⌝ *
    Assn.free pPtrs 12
  post := fun (lenE, lenW, nC, mG, pBuf, pPtrs) args ret =>
    ⌜args = [lenE, lenW, nC, mG, pBuf, pPtrs] ∧
      ret = pBuf + l131Phase3SphPESpace lenE lenW nC mG⌝ *
    Assn.list pPtrs (l131Phase3SphPEPtrs lenE lenW nC mG pBuf)

/-- Initialize `pOut4` and invoke `spherePostPeel`, returning `kSph`. -/
wram_def l131Phase3SphPost (postPeelP : ℕ) (pA1, pPtrs) {
  pLab := mem[pA1 + 0]; pGe := mem[pA1 + 1]; lenE := mem[pA1 + 2]
  pGw := mem[pA1 + 3]; lenW := mem[pA1 + 4]; pOTN1 := mem[pA1 + 5]
  pSide1 := mem[pA1 + 6]; pSh := mem[pA1 + 7]; nC := mem[pA1 + 8]
  pOut4 := mem[pPtrs + 0]; pOmE := mem[pPtrs + 1]; pGws := mem[pPtrs + 2]
  pKept := mem[pPtrs + 3]; pCF1 := mem[pPtrs + 4]
  mem[pOut4 + 0] := pOmE; mem[pOut4 + 1] := pGws; mem[pOut4 + 2] := pKept; mem[pOut4 + 3] := pCF1
  kSph := postPeelP(pLab, pGe, lenE, pGw, lenW, pOTN1, pSide1, pSh, nC, pOut4)
  return kSph
}

structure L131SphPostInput where
  (lab ge gw otn side shrunk : List ℕ)
  (pLab pGe pGw pOTN pSide pSh : ℕ)
  (mG pBuf : ℕ)

def L131SphPostInput.argWords (s : L131SphPostInput) : List ℕ :=
  [s.pLab, s.pGe, s.ge.length, s.pGw, s.gw.length, s.pOTN, s.pSide, s.pSh, s.shrunk.length]

def l131Phase3SphPostSpec (w : ℕ) : Spec (L131SphPostInput × ℕ × ℕ) where
  pre := fun (s, pA1, pPtrs) args =>
    let nC := s.shrunk.length
    let pOut4 := s.pBuf; let pOmE := pOut4 + 4; let pGws := pOmE + s.ge.length
    let pKept := pGws + s.gw.length; let pCF1 := pKept + nC
    ⌜args = [pA1, pPtrs] ∧
      (∀ x ∈ s.ge, x < s.lab.length) ∧ (∀ x ∈ s.gw, x < s.otn.length) ∧
      (∀ fc ∈ s.shrunk, fc < s.side.length ∧ fc < s.otn.length) ∧
      pA1 + 9 < 2 ^ w ∧ pPtrs + 12 < 2 ^ w ∧
      s.pBuf + l131Phase3SphPESpace s.ge.length s.gw.length nC s.mG < 2 ^ w ∧
      s.pLab + s.lab.length < 2 ^ w ∧ s.pGe + s.ge.length < 2 ^ w ∧
      s.pGw + s.gw.length < 2 ^ w ∧ s.pOTN + s.otn.length < 2 ^ w ∧
      s.pSide + s.side.length < 2 ^ w ∧ s.pSh + nC < 2 ^ w⌝ *
    Assn.list pA1 s.argWords *
    Assn.list pPtrs (l131Phase3SphPEPtrs s.ge.length s.gw.length nC s.mG s.pBuf) *
    Assn.list s.pLab s.lab * Assn.list s.pGe s.ge * Assn.list s.pGw s.gw *
    Assn.list s.pOTN s.otn * Assn.list s.pSide s.side * Assn.list s.pSh s.shrunk *
    Assn.free pOut4 4 * Assn.free pOmE s.ge.length * Assn.free pGws s.gw.length *
    Assn.free pKept nC * Assn.free pCF1 nC
  post := fun (s, pA1, pPtrs) args ret =>
    let nC := s.shrunk.length
    let kept := filterCellsPref s.shrunk s.side nC
    let pOut4 := s.pBuf; let pOmE := pOut4 + 4; let pGws := pOmE + s.ge.length
    let pKept := pGws + s.gw.length; let pCF1 := pKept + nC
    ⌜args = [pA1, pPtrs] ∧ ret = kept.length⌝ *
    Assn.list pA1 s.argWords *
    Assn.list pPtrs (l131Phase3SphPEPtrs s.ge.length s.gw.length nC s.mG s.pBuf) *
    Assn.list s.pLab s.lab * Assn.list s.pGe s.ge * Assn.list s.pGw s.gw *
    Assn.list s.pOTN s.otn * Assn.list s.pSide s.side * Assn.list s.pSh s.shrunk *
    Assn.block pOut4 4 *
    Assn.list pOmE (s.ge.map fun x => s.lab.getD x 0) *
    Assn.list pGws (s.gw.map fun x => s.otn.getD x 0) *
    Assn.list pKept kept * Assn.free (pKept + kept.length) (nC - kept.length) *
    Assn.list pCF1 (mapFacesPref s.shrunk s.otn nC)

/-- Initialize `pB3` and invoke `sphereEdgesPhase`, returning `ceELen`. -/
wram_def l131Phase3SphEdges (edgesP : ℕ) (pA2, kSph, pPtrs) {
  pG := mem[pA2 + 0]; mG := mem[pA2 + 1]; pInZ := mem[pA2 + 2]
  pEO := mem[pA2 + 3]; pED := mem[pA2 + 4]; pCTG := mem[pA2 + 5]
  pKept := mem[pPtrs + 3]; pEOw := mem[pPtrs + 5]; pB3 := mem[pPtrs + 6]
  pBOff := mem[pPtrs + 7]; pBCur := mem[pPtrs + 8]; pBDat := mem[pPtrs + 9]; pCeE := mem[pPtrs + 10]
  mem[pB3 + 0] := pBOff; mem[pB3 + 1] := pBCur; mem[pB3 + 2] := pBDat
  ceELen := edgesP(pG, mG, pInZ, pKept, kSph, pEO, pED, pCTG, pEOw, pB3, pCeE)
  return ceELen
}

structure L131SphEdgesInput where
  G : Graph
  (inZ kept compEdgeToG : List ℕ)
  (nC lenE lenW : ℕ)
  fE : ℕ → List ℕ
  (pG pInZ pEO pED pCTG pBuf : ℕ)

def L131SphEdgesInput.argWords (s : L131SphEdgesInput) : List ℕ :=
  [s.pG, s.G.m, s.pInZ, s.pEO, s.pED, s.pCTG]

def l131Phase3SphEdgesSpec (w : ℕ) : Spec (L131SphEdgesInput × ℕ × ℕ) where
  pre := fun (s, pA2, pPtrs) args =>
    let pKept := s.pBuf + 4 + s.lenE + s.lenW
    let pEOw := pKept + s.nC + s.nC; let pB3 := pEOw + s.G.m
    let pBOff := pB3 + 3; let pBCur := pBOff + (s.nC + 1)
    let pBDat := pBCur + s.nC; let pCeE := pBDat + s.G.m
    ⌜args = [pA2, s.kept.length, pPtrs] ∧
      s.G.IsValid ∧ s.inZ.length = s.G.n ∧ (∀ v < s.G.n, s.inZ.getD v 0 ≤ 1) ∧
      s.kept.length ≤ s.nC ∧ (∀ i ∈ s.kept, i < s.nC) ∧ 1 + s.kept.length < 2 ^ w ∧
      (∀ i ∈ s.kept, ∀ j ∈ s.fE i, j < s.compEdgeToG.length ∧ s.compEdgeToG.getD j 0 < s.G.m) ∧
      pA2 + 6 < 2 ^ w ∧ pPtrs + 12 < 2 ^ w ∧
      s.pBuf + l131Phase3SphPESpace s.lenE s.lenW s.nC s.G.m < 2 ^ w ∧
      s.pG + s.G.encode.length < 2 ^ w ∧ s.pInZ + s.G.n < 2 ^ w ∧
      s.pEO + s.nC + 1 < 2 ^ w ∧ s.pED + start s.fE s.nC < 2 ^ w ∧
      s.pCTG + s.compEdgeToG.length < 2 ^ w⌝ *
    Assn.list pA2 s.argWords *
    Assn.list pPtrs (l131Phase3SphPEPtrs s.lenE s.lenW s.nC s.G.m s.pBuf) *
    Assn.list s.pG s.G.encode * Assn.list s.pInZ s.inZ * Assn.list pKept s.kept *
    Assn.adj s.pEO s.pED s.nC s.fE * Assn.list s.pCTG s.compEdgeToG *
    Assn.free pEOw s.G.m * Assn.free pB3 3 * Assn.free pBOff (s.nC + 1) *
    Assn.free pBCur s.nC * Assn.free pBDat s.G.m * Assn.free pCeE s.G.m
  post := fun (s, pA2, pPtrs) args ret =>
    let k := s.kept.length
    let pKept := s.pBuf + 4 + s.lenE + s.lenW
    let pEOw := pKept + s.nC + s.nC; let pB3 := pEOw + s.G.m
    let pBOff := pB3 + 3; let pBCur := pBOff + (s.nC + 1)
    let pBDat := pBCur + s.nC; let pCeE := pBDat + s.G.m
    let ow := markCellsMappedFold s.kept s.fE s.compEdgeToG 1 (List.replicate s.G.m 0) k
    let ceE := centerEdgesPref s.G s.inZ ow s.G.m
    let totB := start (bucketList ow s.G.m) k
    ⌜args = [pA2, k, pPtrs] ∧ ret = ceE.length⌝ *
    Assn.list pA2 s.argWords *
    Assn.list pPtrs (l131Phase3SphPEPtrs s.lenE s.lenW s.nC s.G.m s.pBuf) *
    Assn.list s.pG s.G.encode * Assn.list s.pInZ s.inZ * Assn.list pKept s.kept *
    Assn.adj s.pEO s.pED s.nC s.fE * Assn.list s.pCTG s.compEdgeToG *
    Assn.block pEOw s.G.m * Assn.block pB3 3 * Assn.block pBCur s.nC *
    Assn.adj pBOff pBDat k (bucketList ow s.G.m) *
    Assn.free (pBOff + (k + 1)) (s.nC - k) * Assn.free (pBDat + totB) (s.G.m - totB) *
    Assn.list pCeE ceE * Assn.free (pCeE + ceE.length) (s.G.m - ceE.length)

def l131Phase3SphEdgesCost (k mG totE : ℕ) : ℕ :=
  90 * k + 60 * totE + 40 + bucketByOwnerCost k mG + collectCenterEdgesCost mG + 360

end

public theorem l131Phase3SphPost_meets {w : ℕ} {p : Program} {f postPeelP : ℕ}
    (hp : p.procs[f]? = some (l131Phase3SphPost postPeelP))
    (hPP : Meets w p postPeelP ((spherePostPeelSpec w).withCost fun s _ =>
      spherePostPeelCost s.ge.length s.gw.length s.shrunk.length)) :
    Meets w p f ((l131Phase3SphPostSpec w).withCost fun (s, _, _) _ =>
      spherePostPeelCost s.ge.length s.gw.length s.shrunk.length + 220) := by
  sep_enter ⟨s, pA1, pPtrs⟩ with hge hgw hsh hpA1 hpP hpB hpL hpGe hpGw hpO hpS hpSh
  wr_set nC := s.shrunk.length
  wr_set pOut4 := s.pBuf; wr_set pOmE := pOut4 + 4; wr_set pGws := pOmE + s.ge.length
  wr_set pKept := pGws + s.gw.length; wr_set pCF1 := pKept + nC; wr_set pEOw := pCF1 + nC
  wr_set pB3 := pEOw + s.mG; wr_set pBOff := pB3 + 3; wr_set pBCur := pBOff + (nC + 1)
  wr_set pBDat := pBCur + nC; wr_set pCeE := pBDat + s.mG; wr_set pNext := pCeE + s.mG
  have hsp_eq : pNext = s.pBuf + l131Phase3SphPESpace s.ge.length s.gw.length nC s.mG := by
    dsimp only [pNext, pCeE, pBDat, pBCur, pBOff, pB3, pEOw, pCF1, pKept, pGws, pOmE, pOut4,
      l131Phase3SphPESpace]; wr_omega
  have hAW : s.argWords =
      [s.pLab, s.pGe, s.ge.length, s.pGw, s.gw.length, s.pOTN, s.pSide, s.pSh, nC] := rfl
  have hPW : l131Phase3SphPEPtrs s.ge.length s.gw.length nC s.mG s.pBuf =
      [pOut4, pOmE, pGws, pKept, pCF1, pEOw, pB3, pBOff, pBCur, pBDat, pCeE, pNext] := rfl
  sep_apply (congrArg (Assn.list pA1) hAW)
  sep_apply (congrArg (Assn.list pPtrs) hPW)
  sep_apply (show Assn.free pOut4 4 = Assn.list pOut4 (List.replicate 4 0) from rfl)
  sep_step; (try subst pLab); sep_step; (try subst pGe); sep_step; (try subst lenE)
  sep_step; (try subst pGw); sep_step; (try subst lenW); sep_step; (try subst pOTN1)
  sep_step; (try subst pSide1); sep_step; (try subst pSh); sep_step; (try subst nC_1)
  sep_step; (try subst pOut4_1); sep_step; (try subst pOmE_1); sep_step; (try subst pGws_1)
  sep_step; (try subst pKept_1); sep_step; (try subst pCF1_1)
  sep_step; sep_step; sep_step; sep_step
  sep_step from (⟨s.lab, s.ge, s.gw, s.otn, s.side, s.shrunk, pOmE, pGws, pKept, pCF1⟩ : SpherePostPeelInput)
  (try subst kSph)
  sep_apply (Assn.list_le_block (a := pOut4) (n := 4) (by simp))
  sep_apply (congrArg (Assn.list pA1) hAW.symm)
  sep_apply (congrArg (Assn.list pPtrs) hPW.symm)
  sep_step
  · dsimp only [nC]; wr_omega

public theorem l131Phase3SphEdges_meets {w : ℕ} {p : Program} {f edgesP : ℕ}
    (hp : p.procs[f]? = some (l131Phase3SphEdges edgesP))
    (hEd : Meets w p edgesP ((sphereEdgesPhaseSpec w).withCost fun s _ => sphereEdgesPhaseCost s)) :
    Meets w p f ((l131Phase3SphEdgesSpec w).withCost fun (s, _, _) _ =>
      l131Phase3SphEdgesCost s.kept.length s.G.m (s.kept.map fun i => (s.fE i).length).sum) := by
  sep_enter ⟨s, pA2, pPtrs⟩ with hG hzL hzLe hkLe hkLt h1k hfE hpA2 hpP hpB hpG hpZ hpEO hpED hpCTG
  wr_set pOut4 := s.pBuf; wr_set pOmE := pOut4 + 4; wr_set pGws := pOmE + s.lenE
  wr_set pKept := pGws + s.lenW; wr_set pCF1 := pKept + s.nC; wr_set pEOw := pCF1 + s.nC
  wr_set pB3 := pEOw + s.G.m; wr_set pBOff := pB3 + 3; wr_set pBCur := pBOff + (s.nC + 1)
  wr_set pBDat := pBCur + s.nC; wr_set pCeE := pBDat + s.G.m; wr_set pNext := pCeE + s.G.m
  have hsp_eq : pNext = s.pBuf + l131Phase3SphPESpace s.lenE s.lenW s.nC s.G.m := by
    dsimp only [pNext, pCeE, pBDat, pBCur, pBOff, pB3, pEOw, pCF1, pKept, pGws, pOmE, pOut4,
      l131Phase3SphPESpace]; wr_omega
  have hAW : s.argWords = [s.pG, s.G.m, s.pInZ, s.pEO, s.pED, s.pCTG] := rfl
  have hPW : l131Phase3SphPEPtrs s.lenE s.lenW s.nC s.G.m s.pBuf =
      [pOut4, pOmE, pGws, pKept, pCF1, pEOw, pB3, pBOff, pBCur, pBDat, pCeE, pNext] := rfl
  sep_apply (congrArg (Assn.list pA2) hAW)
  sep_apply (congrArg (Assn.list pPtrs) hPW)
  sep_apply (show Assn.free pB3 3 = Assn.list pB3 (List.replicate 3 0) from rfl)
  sep_apply (show Assn.free pBOff (s.nC + 1) =
      Assn.free pBOff (s.kept.length + 1) * Assn.free (pBOff + (s.kept.length + 1)) (s.nC - s.kept.length) by
    rw [← free_split_p3s, show s.kept.length + 1 + (s.nC - s.kept.length) = s.nC + 1 by wr_omega])
  sep_apply (show Assn.free pBCur s.nC =
      Assn.free pBCur s.kept.length * Assn.free (pBCur + s.kept.length) (s.nC - s.kept.length) by
    rw [← free_split_p3s, Nat.add_sub_of_le hkLe])
  sep_step; (try subst pG); sep_step; (try subst mG); sep_step; (try subst pInZ)
  sep_step; (try subst pEO); sep_step; (try subst pED); sep_step; (try subst pCTG)
  sep_step; (try subst pKept_1); sep_step; (try subst pEOw_1); sep_step; (try subst pB3_1)
  sep_step; (try subst pBOff_1); sep_step; (try subst pBCur_1); sep_step; (try subst pBDat_1)
  sep_step; (try subst pCeE_1)
  sep_step; sep_step; sep_step
  have hfE' : ∀ i ∈ s.kept, i < s.nC ∧ ∀ j ∈ s.fE i, j < s.compEdgeToG.length ∧ s.compEdgeToG.getD j 0 < s.G.m :=
    fun i hi => ⟨hkLt i hi, hfE i hi⟩
  sep_step from (⟨s.G, s.inZ, s.kept, s.nC, s.fE, s.compEdgeToG, pBOff, pBCur, pBDat⟩ : SphereEdgesInput)
  (try subst ceELen)
  sep_apply (Assn.list_le_block (a := pB3) (n := 3) (by simp))
  sep_apply (Assn.list_le_block (a := pEOw) (n := s.G.m)
    (by simp only [sphereEdgesOwner]; rw [markCellsMappedFold_length, List.length_replicate]))
  sep_apply (show Assn.block pBCur s.kept.length * Assn.free (pBCur + s.kept.length) (s.nC - s.kept.length) ≤
      Assn.block pBCur s.nC by
    have h1 : Assn.free (pBCur + s.kept.length) (s.nC - s.kept.length) ≤
        Assn.block (pBCur + s.kept.length) (s.nC - s.kept.length) := Assn.list_le_block (by simp)
    exact le_trans (Assn.mul_le_mul_of_le le_rfl h1)
      (by rw [← Assn.block_add, Nat.add_sub_of_le hkLe]))
  sep_apply (congrArg (Assn.list pA2) hAW.symm)
  sep_apply (congrArg (Assn.list pPtrs) hPW.symm)
  dsimp only [sphereEdgesOwner, l131Phase3SphEdgesCost, sphereEdgesPhaseCost, markCellsMappedValCost]
  sep_step

/-! ## 2. `l131Phase3SphVerts` and `l131Phase3SphEmit` -/

@[expose] public section

/-- Allocate `pOmM, pVM, pCeV` (`3 * nG` words), run `sphereMarkVerts` and `collectCenterVerts`,
and write `[pOmM, pCeV, ceVLen, pNext]` to `pOut`. -/
wram_def l131Phase3SphVerts (markVertsP colVertsP : ℕ) (pV, pBuf, pOut) {
  nG := mem[pV + 0]; pInZ := mem[pV + 1]; pOmE := mem[pV + 2]; lenE := mem[pV + 3]
  pSLab := mem[pV + 4]; fSph := mem[pV + 5]; pKept := mem[pV + 6]; kSph := mem[pV + 7]
  pVO := mem[pV + 8]; pVD := mem[pV + 9]
  pOmM := pBuf; pVM := pOmM + nG; pCeV := pVM + nG; pNext := pCeV + nG
  tmp := markVertsP(pOmE, lenE, pSLab, fSph, pKept, kSph, pVO, pVD, pOmM, pVM)
  ceVLen := colVertsP(nG, pInZ, pOmM, pVM, pCeV)
  mem[pOut + 0] := pOmM; mem[pOut + 1] := pCeV; mem[pOut + 2] := ceVLen; mem[pOut + 3] := pNext
  return pNext
}

structure L131SphVertsInput where
  (inZ omE sLab kept : List ℕ)
  nC : ℕ
  fV : ℕ → List ℕ
  (pInZ pOmE pSLab pKept pVO pVD : ℕ)

def L131SphVertsInput.argWords (s : L131SphVertsInput) : List ℕ :=
  [s.inZ.length, s.pInZ, s.pOmE, s.omE.length, s.pSLab, s.sLab.length, s.pKept, s.kept.length, s.pVO, s.pVD]

def l131Phase3SphVertsSpec (w : ℕ) : Spec (L131SphVertsInput × ℕ × ℕ × ℕ) where
  pre := fun (s, pV, pBuf, pOut) args =>
    let nG := s.inZ.length
    ⌜args = [pV, pBuf, pOut] ∧ 1 < 2 ^ w ∧
      (∀ v ∈ s.omE, v < nG) ∧ (∀ v ∈ s.sLab, v < nG) ∧
      (∀ i ∈ s.kept, i < s.nC ∧ ∀ v ∈ s.fV i, v < nG) ∧
      pV + 10 < 2 ^ w ∧ pBuf + 3 * nG < 2 ^ w ∧ pOut + 4 < 2 ^ w ∧
      s.pInZ + nG < 2 ^ w ∧ s.pOmE + s.omE.length < 2 ^ w ∧ s.pSLab + s.sLab.length < 2 ^ w ∧
      s.pKept + s.kept.length < 2 ^ w ∧ s.pVO + s.nC + 1 < 2 ^ w ∧ s.pVD + start s.fV s.nC < 2 ^ w⌝ *
    Assn.list pV s.argWords * Assn.free pBuf (3 * nG) * Assn.free pOut 4 *
    Assn.list s.pInZ s.inZ * Assn.list s.pOmE s.omE * Assn.list s.pSLab s.sLab *
    Assn.list s.pKept s.kept * Assn.adj s.pVO s.pVD s.nC s.fV
  post := fun (s, pV, pBuf, pOut) args ret =>
    let nG := s.inZ.length
    let mv : SphereMarkVertsInput := ⟨s.omE, s.sLab, s.kept, s.nC, nG, s.fV⟩
    let omM := sphereOmMark mv
    let ceV := centerVertsPref s.inZ omM (sphereVMark mv) nG
    let pOmM := pBuf; let pVM := pOmM + nG; let pCeV := pVM + nG
    ⌜args = [pV, pBuf, pOut] ∧ ret = pBuf + 3 * nG⌝ *
    Assn.list pV s.argWords *
    Assn.list pOut [pOmM, pCeV, ceV.length, pBuf + 3 * nG] *
    Assn.list s.pInZ s.inZ * Assn.list s.pOmE s.omE * Assn.list s.pSLab s.sLab *
    Assn.list s.pKept s.kept * Assn.adj s.pVO s.pVD s.nC s.fV *
    Assn.list pOmM omM * Assn.block pVM nG *
    Assn.list pCeV ceV * Assn.free (pCeV + ceV.length) (nG - ceV.length)

def l131Phase3SphVertsCost (lenE fSph kSph totV nG : ℕ) : ℕ :=
  markSliceValCost lenE + markSliceValCost fSph + 80 * kSph + 50 * totV + 40 +
  collectCenterVertsCost nG + 280

/-- Run `sphereEmitHead` and `emitSphOrdCells` using `pM5 = [pST0, pST1, pST2, pSLab, fSph]`,
`pC7 = [pOmE, lenE, pCeV, ceVLen, pCeE, ceELen, fE]`, and
`pOrd9 = [pKept, kSph, pPO, pPD, pVO, pVD, pBOff, pBDat, pCF1]`, returning `lenRsph`. -/
wram_def l131Phase3SphEmit (emitHeadP emitOrdP : ℕ) (pM5, pC7, pOrd9, pRsph) {
  fSph := mem[pM5 + 4]
  pKept := mem[pOrd9 + 0]; kSph := mem[pOrd9 + 1]
  pPO := mem[pOrd9 + 2]; pPD := mem[pOrd9 + 3]
  pVO := mem[pOrd9 + 4]; pVD := mem[pOrd9 + 5]
  pBOff := mem[pOrd9 + 6]; pBDat := mem[pOrd9 + 7]; pCF1 := mem[pOrd9 + 8]
  pos := emitHeadP(pM5, fSph, pC7, kSph, pRsph)
  lenR := emitOrdP(pKept, kSph, pPO, pPD, pVO, pVD, pBOff, pBDat, pCF1, pRsph, pos)
  return lenR
}

structure L131SphEmitInput where
  M_sph : NodeMap
  c_e : Cell
  (idxs cellFace : List ℕ)
  nC : ℕ
  (fP fV fE : ℕ → List ℕ)
  capR : ℕ
  (pST0 pST1 pST2 pSLab pOm pCV pCE pKept pPO pPD pVO pVD pBO pBD pCF1 : ℕ)

def L131SphEmitInput.fullEnc (s : L131SphEmitInput) : List ℕ :=
  let pref := s.M_sph.encode ++ (s.idxs.length + 1) :: s.c_e.encode
  pref ++ (EmitSphOrdInput.mk s.idxs s.nC s.fP s.fV s.fE s.cellFace pref 0).encoded s.idxs.length

def l131Phase3SphEmitSpec (w : ℕ) : Spec (L131SphEmitInput × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (s, pM5, pC7, pOrd9, pRsph) args =>
    let k := s.idxs.length
    ⌜args = [pM5, pC7, pOrd9, pRsph] ∧
      (∀ z : Fin s.M_sph.F, ∃ v, s.M_sph.lab z = some v ∧ v + 1 < 2 ^ w) ∧
      k + 1 < 2 ^ w ∧ s.c_e.face < 2 ^ w ∧
      s.cellFace.length = s.nC ∧ (∀ i ∈ s.idxs, i < s.nC) ∧
      s.fullEnc.length ≤ s.capR ∧
      pM5 + 5 < 2 ^ w ∧ pC7 + 7 < 2 ^ w ∧ pOrd9 + 9 < 2 ^ w ∧ pRsph + s.capR < 2 ^ w ∧
      s.pST0 + s.M_sph.F < 2 ^ w ∧ s.pST1 + s.M_sph.F < 2 ^ w ∧
      s.pST2 + s.M_sph.F < 2 ^ w ∧ s.pSLab + s.M_sph.F < 2 ^ w ∧
      s.pOm + s.c_e.ports.length < 2 ^ w ∧ s.pCV + s.c_e.verts.length < 2 ^ w ∧
      s.pCE + s.c_e.edges.length < 2 ^ w ∧ s.pKept + k < 2 ^ w ∧
      s.pPO + s.nC + 1 < 2 ^ w ∧ s.pPD + start s.fP s.nC < 2 ^ w ∧
      s.pVO + s.nC + 1 < 2 ^ w ∧ s.pVD + start s.fV s.nC < 2 ^ w ∧
      s.pBO + k + 1 < 2 ^ w ∧ s.pBD + start s.fE k < 2 ^ w ∧ s.pCF1 + s.nC < 2 ^ w⌝ *
    Assn.list pM5 [s.pST0, s.pST1, s.pST2, s.pSLab, s.M_sph.F] *
    Assn.list pC7 [s.pOm, s.c_e.ports.length, s.pCV, s.c_e.verts.length, s.pCE, s.c_e.edges.length, s.c_e.face] *
    Assn.list pOrd9 [s.pKept, k, s.pPO, s.pPD, s.pVO, s.pVD, s.pBO, s.pBD, s.pCF1] *
    Assn.list s.pST0 (mapT0Table s.M_sph.toMap) * Assn.list s.pST1 (mapT1Table s.M_sph.toMap) *
    Assn.list s.pST2 (mapT2Table s.M_sph.toMap) * Assn.list s.pSLab (nodeMapLabTable s.M_sph) *
    Assn.list s.pOm s.c_e.ports * Assn.list s.pCV s.c_e.verts * Assn.list s.pCE s.c_e.edges *
    Assn.list s.pKept s.idxs * Assn.adj s.pPO s.pPD s.nC s.fP *
    Assn.adj s.pVO s.pVD s.nC s.fV * Assn.adj s.pBO s.pBD k s.fE *
    Assn.list s.pCF1 s.cellFace * Assn.free pRsph s.capR
  post := fun (s, pM5, pC7, pOrd9, pRsph) args ret =>
    let k := s.idxs.length
    ⌜args = [pM5, pC7, pOrd9, pRsph] ∧ ret = s.fullEnc.length⌝ *
    Assn.list pM5 [s.pST0, s.pST1, s.pST2, s.pSLab, s.M_sph.F] *
    Assn.list pC7 [s.pOm, s.c_e.ports.length, s.pCV, s.c_e.verts.length, s.pCE, s.c_e.edges.length, s.c_e.face] *
    Assn.list pOrd9 [s.pKept, k, s.pPO, s.pPD, s.pVO, s.pVD, s.pBO, s.pBD, s.pCF1] *
    Assn.list s.pST0 (mapT0Table s.M_sph.toMap) * Assn.list s.pST1 (mapT1Table s.M_sph.toMap) *
    Assn.list s.pST2 (mapT2Table s.M_sph.toMap) * Assn.list s.pSLab (nodeMapLabTable s.M_sph) *
    Assn.list s.pOm s.c_e.ports * Assn.list s.pCV s.c_e.verts * Assn.list s.pCE s.c_e.edges *
    Assn.list s.pKept s.idxs * Assn.adj s.pPO s.pPD s.nC s.fP *
    Assn.adj s.pVO s.pVD s.nC s.fV * Assn.adj s.pBO s.pBD k s.fE *
    Assn.list s.pCF1 s.cellFace *
    Assn.list pRsph s.fullEnc * Assn.free (pRsph + s.fullEnc.length) (s.capR - s.fullEnc.length)

def l131Phase3SphEmitCost (capR kSph : ℕ) : ℕ :=
  250 * capR + 100 * kSph + 700

end

public theorem l131Phase3SphVerts_meets {w : ℕ} {p : Program} {f markVertsP colVertsP : ℕ}
    (hp : p.procs[f]? = some (l131Phase3SphVerts markVertsP colVertsP))
    (hMV : Meets w p markVertsP ((sphereMarkVertsSpec w).withCost fun s _ => sphereMarkVertsCost s))
    (hCV : Meets w p colVertsP ((collectCenterVertsSpec w).withCost fun x _ => collectCenterVertsCost x.1.length)) :
    Meets w p f ((l131Phase3SphVertsSpec w).withCost fun (s, _, _, _) _ =>
      l131Phase3SphVertsCost s.omE.length s.sLab.length s.kept.length
        (s.kept.map fun i => (s.fV i).length).sum s.inZ.length) := by
  sep_enter ⟨s, pV, pBuf, pOut⟩ with hw1 homL hslL hkept hpV hpBuf hpOut hpZ hpOm hpSL hpKept hpVO hpVD
  wr_set nG := s.inZ.length
  wr_set pOmM := pBuf; wr_set pVM := pOmM + nG; wr_set pCeV := pVM + nG
  have hsp : Assn.free pBuf (3 * nG) = Assn.free pOmM nG * Assn.free pVM nG * Assn.free pCeV nG := by
    rw [show 3 * nG = nG + (nG + nG) by wr_omega, free_split_p3s, free_split_p3s, ← mul_assoc]
  sep_apply hsp
  have hAW : s.argWords =
      [nG, s.pInZ, s.pOmE, s.omE.length, s.pSLab, s.sLab.length, s.pKept, s.kept.length, s.pVO, s.pVD] := rfl
  sep_apply (congrArg (Assn.list pV) hAW)
  sep_apply (show Assn.free pOut 4 = Assn.list pOut (List.replicate 4 0) from rfl)
  sep_step; (try subst nG_1); sep_step; (try subst pInZ); sep_step; (try subst pOmE); sep_step; (try subst lenE)
  sep_step; (try subst pSLab); sep_step; (try subst fSph); sep_step; (try subst pKept); sep_step; (try subst kSph)
  sep_step; (try subst pVO); sep_step; (try subst pVD)
  sep_step; sep_step; sep_step; (try subst pCeV_1); sep_step; (try subst pNext)
  let mv : SphereMarkVertsInput := ⟨s.omE, s.sLab, s.kept, s.nC, nG, s.fV⟩
  sep_step from mv
  have homML : (sphereOmMark mv).length = nG := by simp [sphereOmMark, mv, markSliceFold_length]
  have hvmML : (sphereVMark mv).length = nG := by simp [sphereVMark, mv, markCellsFold_length, markSliceFold_length]
  sep_step from (s.inZ, sphereOmMark mv, sphereVMark mv)
  (try subst ceVLen)
  sep_step; sep_step; sep_step; sep_step
  rw [show pBuf + nG + nG + nG = pBuf + 3 * nG by wr_omega]
  sep_apply (Assn.list_le_block (a := pVM) (n := nG) hvmML)
  sep_apply (congrArg (Assn.list pV) hAW.symm)
  sep_step
  · dsimp only [l131Phase3SphVertsCost, sphereMarkVertsCost, markCellsValCost, mv, nG]; wr_omega

public theorem l131Phase3SphEmit_meets {w : ℕ} {p : Program} {f emitHeadP emitOrdP : ℕ}
    (hp : p.procs[f]? = some (l131Phase3SphEmit emitHeadP emitOrdP))
    (hEH : Meets w p emitHeadP ((sphereEmitHeadSpec w).withCost fun s _ => sphereEmitHeadCost s))
    (hEO : Meets w p emitOrdP ((emitSphOrdCellsSpec w).withCost fun s _ => emitSphOrdCellsCost s)) :
    Meets w p f ((l131Phase3SphEmitSpec w).withCost fun (s, _, _, _, _) _ =>
      l131Phase3SphEmitCost s.capR s.idxs.length) := by
  sep_enter ⟨s, pM5, pC7, pOrd9, pRsph⟩ with hlab hkW hfW hcfL hidxLt hcapR
    hpM5 hpC7 hpOrd9 hpR hp0 hp1 hp2 hpL hpOm hpCV hpCE hpK hpPO hpPD hpVO hpVD hpBO hpBD hpCF1
  sep_step; (try subst fSph)
  sep_step; (try subst pKept); sep_step; (try subst kSph)
  sep_step; (try subst pPO); sep_step; (try subst pPD)
  sep_step; (try subst pVO); sep_step; (try subst pVD)
  sep_step; (try subst pBOff); sep_step; (try subst pBDat); sep_step; (try subst pCF1)
  have hm5_sp : Assn.list pM5 [s.pST0, s.pST1, s.pST2, s.pSLab, s.M_sph.F] =
      Assn.list pM5 [s.pST0, s.pST1, s.pST2, s.pSLab] * (pM5 + 4 ↦ s.M_sph.F) := by
    rw [show ([s.pST0, s.pST1, s.pST2, s.pSLab, s.M_sph.F] : List ℕ) =
      [s.pST0, s.pST1, s.pST2, s.pSLab] ++ [s.M_sph.F] from rfl, Assn.list_append]
    simp [Assn.list_cons, Assn.list_nil]
  sep_apply hm5_sp
  let pref := s.M_sph.encode ++ (s.idxs.length + 1) :: s.c_e.encode
  let encOrd := (EmitSphOrdInput.mk s.idxs s.nC s.fP s.fV s.fE s.cellFace pref (s.capR - pref.length)).encoded s.idxs.length
  have hprefL : pref.length = 1 + 4 * s.M_sph.F + 1 + s.c_e.encode.length := by
    simp [pref, nodeMap_encode_length]; wr_omega
  have hfullL : (pref ++ encOrd).length ≤ s.capR := hcapR
  have hhead_le : 1 + 4 * s.M_sph.F + 1 + s.c_e.encode.length ≤ s.capR := by
    rw [List.length_append] at hfullL; wr_omega
  have henc_le : encOrd.length ≤ s.capR - pref.length := by
    rw [List.length_append] at hfullL; wr_omega
  sep_step from (⟨s.M_sph, s.c_e, s.idxs.length, s.pST0, s.pST1, s.pST2, s.pSLab, s.pOm, s.pCV, s.pCE, s.capR⟩ : SphereEmitHeadInput)
  (try subst pos)
  sep_step from (⟨s.idxs, s.nC, s.fP, s.fV, s.fE, s.cellFace, pref, s.capR - pref.length⟩ : EmitSphOrdInput)
  (try subst lenR)
  sep_apply hm5_sp.symm
  have hfe_eq : pref ++ encOrd = s.fullEnc := rfl
  have hcl := cell_encode_length s.c_e
  have hml := nodeMap_encode_length s.M_sph
  have hlen_full : s.fullEnc.length = 1 + 4 * s.M_sph.F + 1 + (s.c_e.ports.length + s.c_e.verts.length + s.c_e.edges.length + 4) + encOrd.length := by
    rw [← hfe_eq, List.length_append, hprefL, hcl]
  rw [Nat.sub_sub, ← List.length_append, hfe_eq]
  dsimp only [l131Phase3SphEmitCost, sphereEmitHeadCost, emitNodeMapCost, emitCellCost, emitSliceCost,
      emitSphOrdCellsCost]
  rw [show (EmitSphOrdInput.mk s.idxs s.nC s.fP s.fV s.fE s.cellFace pref
      (s.capR - pref.length)).encoded s.idxs.length = encOrd from rfl]
  sep_step

end MinorDecomp.Wall
