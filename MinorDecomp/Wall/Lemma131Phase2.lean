module

public import MinorDecomp.Wall.Lemma131PrepDriver
public import MinorDecomp.Wall.Lemma131Concrete
import MinorDecomp.Wram.FastArithHook
set_option fastArith false

/-!
# Word-RAM Phase-2 Composed Drivers (Unpack, Compass Edges, and Chord Refinement) for Lemma 13.1

Composes the verified Phase-2 primitives of **Lemma 13.1** (`lem:wall-state`, Section 13) of M.
Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of
November 27, 2026) into compact sub-drivers (each ≤ 20 statements, ≤ 2 calls):

- `l131Phase2PrepAlloc`, `l131Phase2PrepEdges`, `l131Phase2PrepMap`: build the `0/1` apex mask
  `inZ`, edge maps `(delEdgeToG, compEdgeToG, gToComp)`, and unpacked map tables
  `(t0, t1, t2, lab, isNode)`.
- `l131Phase2RefineAlloc`, `l131Phase2UnpackCore`, `l131Phase2RunRefine`: unpack cell CSRs
  (`unpackCells`), locate `i_core` (`readCoreFromDesc`), run chord refinement (`refineOrdCells`),
  and emit `TracedMapDesc`.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram GraphMinor

private lemma free_split_p2 (a m n : ℕ) :
    Assn.free a (m + n) = Assn.free a m * Assn.free (a + m) n := by
  simp only [Assn.free, List.replicate_add, Assn.list_append, List.length_replicate]

/-! ## 1. Phase-2 Prep: `l131Phase2PrepAlloc`, `l131Phase2PrepEdges`, `l131Phase2PrepMap` -/

@[expose] public section

def l131Phase2PrepSpace (n m oeLen rLen : ℕ) : ℕ :=
  2 * n + 2 * m + oeLen + 16 * rLen

def l131Phase2PrepPtrs (n m oeLen rLen pBuf : ℕ) : List ℕ :=
  let capF := 4 * rLen
  let pInZ := pBuf; let pDel := pInZ + n; let pCTG := pDel + m
  let pGTC := pCTG + oeLen; let pT0 := pGTC + m; let pT1 := pT0 + capF
  let pT2 := pT1 + capF; let pLab := pT2 + capF; let pIsN := pLab + capF
  [pInZ, pDel, pCTG, pGTC, pT0, pT1, pT2, pLab, pIsN, pIsN + n]

/-- Bump-allocate the 9 Phase-2 prep arrays from `pMeta` into `pBuf`, writing
`[pInZ, pDel, pCTG, pGTC, pT0, pT1, pT2, pLab, pIsN, pNext]` to `pOut` and returning `pNext`. -/
wram_def l131Phase2PrepAlloc (n, m, oeLen, rLen, pBuf, pOut) {
  capF := rLen + rLen + rLen + rLen
  cur := pBuf
  mem[pOut + 0] := cur; cur := cur + n
  mem[pOut + 1] := cur; cur := cur + m
  mem[pOut + 2] := cur; cur := cur + oeLen
  mem[pOut + 3] := cur; cur := cur + m
  mem[pOut + 4] := cur; cur := cur + capF
  mem[pOut + 5] := cur; cur := cur + capF
  mem[pOut + 6] := cur; cur := cur + capF
  mem[pOut + 7] := cur; cur := cur + capF
  mem[pOut + 8] := cur; cur := cur + n
  mem[pOut + 9] := cur
  return cur
}

/-- Mark `inZ` from `zList[0..zCnt)` and build `(delEdgeToG, compEdgeToG, gToComp)`. -/
wram_def l131Phase2PrepEdges (markSlP prepEdgesP : ℕ) (pMeta, pP2Ptr) {
  pG := mem[pMeta + 0]; pZList := mem[pMeta + 3]; zCnt := mem[pMeta + 4]
  pMz := mem[pMeta + 5]; pOE := mem[pMeta + 9]; oeLen := mem[pMeta + 10]
  pInZ := mem[pP2Ptr + 0]; pDel := mem[pP2Ptr + 1]
  pCTG := mem[pP2Ptr + 2]; pGTC := mem[pP2Ptr + 3]
  tmp := markSlP(pZList, 0, zCnt, 1, pInZ)
  dLen := prepEdgesP(pG, pMz, pDel, pOE, oeLen, pCTG, pGTC)
  return dLen
}

/-- Unpack `R_ind.map` into `(t0, t1, t2, lab, isNode)` and return `R_ind.map.F`. -/
wram_def l131Phase2PrepMap (unpackMapP : ℕ) (pMeta, pP2Ptr) {
  pR := mem[pMeta + 6]; pOV := mem[pMeta + 8]
  pT0 := mem[pP2Ptr + 4]; pT1 := mem[pP2Ptr + 5]; pT2 := mem[pP2Ptr + 6]
  pLab := mem[pP2Ptr + 7]; pIsN := mem[pP2Ptr + 8]
  f0 := unpackMapP(pR, pOV, pT0, pT1, pT2, pLab, pIsN)
  return f0
}

structure L131Phase2PrepInput where
  G : Graph
  Z : Finset ℕ
  (zList mz origV origE : List ℕ)
  zCnt : ℕ
  R_ind : Rendition
  (pG pZList pMz pR pOV pOE : ℕ)

def L131Phase2PrepInput.metaWords (s : L131Phase2PrepInput) : List ℕ :=
  [s.pG, s.G.n, s.G.m, s.pZList, s.zCnt, s.pMz, s.pR, s.R_ind.encode.length,
   s.pOV, s.pOE, s.origE.length]

def l131Phase2PrepAllocSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (n, m, oeLen, rLen, pBuf, pOut) args =>
    ⌜args = [n, m, oeLen, rLen, pBuf, pOut] ∧
      pBuf + l131Phase2PrepSpace n m oeLen rLen < 2 ^ w ∧ pOut + 10 < 2 ^ w⌝ *
    Assn.free pOut 10
  post := fun (n, m, oeLen, rLen, pBuf, pOut) args ret =>
    ⌜args = [n, m, oeLen, rLen, pBuf, pOut] ∧ ret = pBuf + l131Phase2PrepSpace n m oeLen rLen⌝ *
    Assn.list pOut (l131Phase2PrepPtrs n m oeLen rLen pBuf)

def l131Phase2PrepEdgesSpec (w : ℕ) : Spec (L131Phase2PrepInput × ℕ × ℕ × ℕ) where
  pre := fun (s, pMeta, pBuf, pP2Ptr) args =>
    let rLen := s.R_ind.encode.length
    let delToG := delEdgeToG s.G s.Z
    let pInZ := pBuf; let pDel := pInZ + s.G.n; let pCTG := pDel + s.G.m; let pGTC := pCTG + s.origE.length
    ⌜args = [pMeta, pP2Ptr] ∧ s.G.IsValid ∧ 1 < 2 ^ w ∧
      s.zCnt ≤ s.zList.length ∧ (∀ t < s.zCnt, s.zList.getD t 0 < s.G.n) ∧
      s.mz.length = s.G.n ∧ (∀ v < s.G.n, s.mz.getD v 0 ≠ 0 ↔ v ∈ s.Z) ∧
      (∀ j < s.origE.length, s.origE.getD j 0 < delToG.length ∧ delToG.getD (s.origE.getD j 0) 0 < s.G.m) ∧
      pMeta + 11 < 2 ^ w ∧ pP2Ptr + 10 < 2 ^ w ∧ pBuf + l131Phase2PrepSpace s.G.n s.G.m s.origE.length rLen < 2 ^ w ∧
      s.pG + s.G.encode.length < 2 ^ w ∧ s.pZList + s.zList.length < 2 ^ w ∧
      s.pMz + s.G.n < 2 ^ w ∧ s.pOE + s.origE.length < 2 ^ w⌝ *
    Assn.list pMeta s.metaWords * Assn.list pP2Ptr (l131Phase2PrepPtrs s.G.n s.G.m s.origE.length rLen pBuf) *
    Assn.list s.pG s.G.encode * Assn.list s.pZList s.zList * Assn.list s.pMz s.mz * Assn.list s.pOE s.origE *
    Assn.free pInZ s.G.n * Assn.free pDel s.G.m * Assn.free pCTG s.origE.length * Assn.free pGTC s.G.m
  post := fun (s, pMeta, pBuf, pP2Ptr) args ret =>
    let rLen := s.R_ind.encode.length
    let delToG := delEdgeToG s.G s.Z
    let pInZ := pBuf; let pDel := pInZ + s.G.n; let pCTG := pDel + s.G.m; let pGTC := pCTG + s.origE.length
    let inZ := markSliceFold s.zList 0 1 (List.replicate s.G.n 0) s.zCnt
    let ctg := s.origE.map fun d => delToG.getD d 0
    let gtc := invEdgeTable s.G.m s.origE delToG s.origE.length
    ⌜args = [pMeta, pP2Ptr] ∧ ret = delToG.length⌝ *
    Assn.list pMeta s.metaWords * Assn.list pP2Ptr (l131Phase2PrepPtrs s.G.n s.G.m s.origE.length rLen pBuf) *
    Assn.list s.pG s.G.encode * Assn.list s.pZList s.zList * Assn.list s.pMz s.mz * Assn.list s.pOE s.origE *
    Assn.list pInZ inZ * Assn.list pCTG ctg * Assn.list pGTC gtc

def l131Phase2PrepMapSpec (w : ℕ) : Spec (L131Phase2PrepInput × ℕ × ℕ × ℕ) where
  pre := fun (s, pMeta, pBuf, pP2Ptr) args =>
    let rLen := s.R_ind.encode.length; let capF := 4 * rLen
    let pT0 := pBuf + s.G.n + s.G.m + s.origE.length + s.G.m
    let pT1 := pT0 + capF; let pT2 := pT1 + capF; let pLab := pT2 + capF; let pIsN := pLab + capF
    ⌜args = [pMeta, pP2Ptr] ∧ 1 < 2 ^ w ∧
      s.R_ind.map.F ≤ capF ∧
      (∀ z : Fin s.R_ind.map.F, ∃ u < s.origV.length, s.R_ind.map.lab z = some u) ∧
      (∀ u < s.origV.length, s.origV.getD u 0 < s.G.n) ∧
      pMeta + 11 < 2 ^ w ∧ pP2Ptr + 10 < 2 ^ w ∧ pBuf + l131Phase2PrepSpace s.G.n s.G.m s.origE.length rLen < 2 ^ w ∧
      s.pR + rLen < 2 ^ w ∧ s.pOV + s.origV.length < 2 ^ w⌝ *
    Assn.list pMeta s.metaWords * Assn.list pP2Ptr (l131Phase2PrepPtrs s.G.n s.G.m s.origE.length rLen pBuf) *
    Assn.list s.pR s.R_ind.encode * Assn.list s.pOV s.origV *
    Assn.free pT0 capF * Assn.free pT1 capF * Assn.free pT2 capF * Assn.free pLab capF * Assn.free pIsN s.G.n
  post := fun (s, pMeta, pBuf, pP2Ptr) args ret =>
    let rLen := s.R_ind.encode.length; let capF := 4 * rLen
    let R0 := relabelRendToCompass s.origV s.R_ind
    let pT0 := pBuf + s.G.n + s.G.m + s.origE.length + s.G.m
    let pT1 := pT0 + capF; let pT2 := pT1 + capF; let pLab := pT2 + capF; let pIsN := pLab + capF
    ⌜args = [pMeta, pP2Ptr] ∧ ret = s.R_ind.map.F⌝ *
    Assn.list pMeta s.metaWords * Assn.list pP2Ptr (l131Phase2PrepPtrs s.G.n s.G.m s.origE.length rLen pBuf) *
    Assn.list s.pR s.R_ind.encode * Assn.list s.pOV s.origV *
    Assn.list pT0 (mapT0Table R0.map.toMap) * Assn.free (pT0 + R0.map.F) (capF - R0.map.F) *
    Assn.list pT1 (mapT1Table R0.map.toMap) * Assn.free (pT1 + R0.map.F) (capF - R0.map.F) *
    Assn.list pT2 (mapT2Table R0.map.toMap) * Assn.free (pT2 + R0.map.F) (capF - R0.map.F) *
    Assn.list pLab (nodeMapLabTable R0.map) * Assn.free (pLab + R0.map.F) (capF - R0.map.F) *
    Assn.list pIsN (isNodeTablePrefix R0.map s.G.n R0.map.F)

end

public theorem l131Phase2PrepAlloc_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l131Phase2PrepAlloc) :
    Meets w p f ((l131Phase2PrepAllocSpec w).withCost fun _ _ => 250) := by
  sep_enter ⟨n, m, oeLen, rLen, pBuf, pOut⟩ with hpB hpO
  wr_set capF := 4 * rLen
  have hsp : l131Phase2PrepSpace n m oeLen rLen = n + m + oeLen + m + capF + capF + capF + capF + n := by
    dsimp only [l131Phase2PrepSpace, capF]; wr_omega
  rw [hsp] at hpB
  sep_apply (show Assn.free pOut 10 =
      Assn.list pOut (List.replicate 5 0) * Assn.list (pOut + 5) (List.replicate 5 0) by
    have := free_split_p2 pOut 5 5; simpa [Assn.free] using this)
  sep_step; subst capF_1; rw [show rLen + rLen + rLen + rLen = capF by dsimp only [capF]; wr_omega]
  sep_step
  sep_step; sep_step
  sep_step; sep_step; (try subst cur)
  sep_step; sep_step; (try subst cur)
  sep_step; sep_step; (try subst cur)
  sep_step; sep_step; (try subst cur)
  sep_step; sep_step; (try subst cur)
  sep_step; sep_step
  sep_step; sep_step
  sep_step; sep_step
  sep_step
  have hjoin : Assn.list pOut
        [pBuf, pBuf + n, pBuf + n + m, pBuf + n + m + oeLen, pBuf + n + m + oeLen + m] *
      Assn.list (pOut + 5)
        [pBuf + n + m + oeLen + m + capF,
         pBuf + n + m + oeLen + m + capF + capF,
         pBuf + n + m + oeLen + m + capF + capF + capF,
         pBuf + n + m + oeLen + m + capF + capF + capF + capF,
         pBuf + n + m + oeLen + m + capF + capF + capF + capF + n] =
      Assn.list pOut (l131Phase2PrepPtrs n m oeLen rLen pBuf) := by
    rw [show pOut + 5 = pOut + ([pBuf, pBuf + n, pBuf + n + m, pBuf + n + m + oeLen,
        pBuf + n + m + oeLen + m] : List ℕ).length from rfl, ← Assn.list_append]; rfl
  sep_apply hjoin
  sep_step

public theorem l131Phase2PrepEdges_meets {w : ℕ} {p : Program} {f markSlP prepEdgesP : ℕ}
    (hp : p.procs[f]? = some (l131Phase2PrepEdges markSlP prepEdgesP))
    (hSl : Meets w p markSlP ((markSliceValSpec w).withCost fun x _ => markSliceValCost x.2.2.1))
    (hPE : Meets w p prepEdgesP ((prepCompassEdgesSpec w).withCost fun s _ =>
      prepCompassEdgesCost s.G.m s.origE.length)) :
    Meets w p f ((l131Phase2PrepEdgesSpec w).withCost fun (s, _, _, _) _ =>
      markSliceValCost s.zCnt + prepCompassEdgesCost s.G.m s.origE.length + 140) := by
  sep_enter ⟨s, pMeta, pBuf, pP2Ptr⟩ with hG hw1 hzLe hzLt hmzL hmz hoe hpM hpP hpB hpG hpZ hpMz hpOE
  wr_set rLen := s.R_ind.encode.length; wr_set capF := 4 * rLen
  wr_set pInZ := pBuf; wr_set pDel := pInZ + s.G.n; wr_set pCTG := pDel + s.G.m; wr_set pGTC := pCTG + s.origE.length
  wr_set pT0 := pGTC + s.G.m; wr_set pT1 := pT0 + capF; wr_set pT2 := pT1 + capF; wr_set pLab := pT2 + capF; wr_set pIsN := pLab + capF
  have hsp_eq : pIsN + s.G.n = pBuf + l131Phase2PrepSpace s.G.n s.G.m s.origE.length rLen := by
    dsimp only [pIsN, pLab, pT2, pT1, pT0, pGTC, pCTG, pDel, pInZ, l131Phase2PrepSpace, capF]; wr_omega
  have hMW : s.metaWords = [s.pG, s.G.n, s.G.m, s.pZList, s.zCnt, s.pMz, s.pR, rLen, s.pOV, s.pOE, s.origE.length] := rfl
  have hPW : l131Phase2PrepPtrs s.G.n s.G.m s.origE.length rLen pBuf =
      [pInZ, pDel, pCTG, pGTC, pT0, pT1, pT2, pLab, pIsN, pIsN + s.G.n] := rfl
  sep_apply (congrArg (Assn.list pMeta) hMW)
  sep_apply (congrArg (Assn.list pP2Ptr) hPW)
  sep_apply (show Assn.free pInZ s.G.n = Assn.list pInZ (List.replicate s.G.n 0) from rfl)
  sep_step; (try subst pG); sep_step; (try subst pZList); sep_step; (try subst zCnt)
  sep_step; (try subst pMz); sep_step; (try subst pOE); sep_step; (try subst oeLen)
  sep_step; (try subst pInZ_1); sep_step; (try subst pDel_1)
  sep_step; (try subst pCTG_1); sep_step; (try subst pGTC_1)
  have hzLt' : ∀ t < s.zCnt, s.zList.getD (0 + t) 0 < (List.replicate s.G.n 0).length := fun t ht => by
    rw [List.length_replicate, Nat.zero_add]; exact hzLt t ht
  sep_step from (s.zList, 0, s.zCnt, 1, List.replicate s.G.n 0)
  have hoe1 : ∀ j < s.origE.length, s.origE.getD j 0 < (delEdgeToG s.G s.Z).length := fun j hj => (hoe j hj).1
  have hoe2 : ∀ j < s.origE.length, (delEdgeToG s.G s.Z).getD (s.origE.getD j 0) 0 < s.G.m := fun j hj => (hoe j hj).2
  sep_step from (⟨s.G, s.Z, s.mz, s.origE⟩ : PrepEdgesInput)
  sep_apply (congrArg (Assn.list pMeta) hMW.symm)
  sep_apply (congrArg (Assn.list pP2Ptr) hPW.symm)
  sep_step

public theorem l131Phase2PrepMap_meets {w : ℕ} {p : Program} {f unpackMapP : ℕ}
    (hp : p.procs[f]? = some (l131Phase2PrepMap unpackMapP))
    (hUM : Meets w p unpackMapP ((unpackMapTablesSpec w).withCost fun x _ => unpackMapTablesCost x.1.map.F)) :
    Meets w p f ((l131Phase2PrepMapSpec w).withCost fun (s, _, _, _) _ =>
      unpackMapTablesCost s.R_ind.map.F + 120) := by
  sep_enter ⟨s, pMeta, pBuf, pP2Ptr⟩ with hw1 hFle hlab hov hpM hpP hpB hpR hpOV
  wr_set rLen := s.R_ind.encode.length; wr_set capF := 4 * rLen
  wr_set pInZ := pBuf; wr_set pDel := pInZ + s.G.n; wr_set pCTG := pDel + s.G.m; wr_set pGTC := pCTG + s.origE.length
  wr_set pT0 := pGTC + s.G.m; wr_set pT1 := pT0 + capF; wr_set pT2 := pT1 + capF; wr_set pLab := pT2 + capF; wr_set pIsN := pLab + capF
  have hsp_eq : pIsN + s.G.n = pBuf + l131Phase2PrepSpace s.G.n s.G.m s.origE.length rLen := by
    dsimp only [pIsN, pLab, pT2, pT1, pT0, pGTC, pCTG, pDel, pInZ, l131Phase2PrepSpace, capF]; wr_omega
  have hMW : s.metaWords = [s.pG, s.G.n, s.G.m, s.pZList, s.zCnt, s.pMz, s.pR, rLen, s.pOV, s.pOE, s.origE.length] := rfl
  have hPW : l131Phase2PrepPtrs s.G.n s.G.m s.origE.length rLen pBuf =
      [pInZ, pDel, pCTG, pGTC, pT0, pT1, pT2, pLab, pIsN, pIsN + s.G.n] := rfl
  sep_apply (congrArg (Assn.list pMeta) hMW)
  sep_apply (congrArg (Assn.list pP2Ptr) hPW)
  sep_step; (try subst pR); sep_step; (try subst pOV)
  sep_step; (try subst pT0_1); sep_step; (try subst pT1_1); sep_step; (try subst pT2_1)
  sep_step; (try subst pLab_1); sep_step; (try subst pIsN_1)
  sep_step from (s.R_ind, s.origV, capF, s.G.n)
  sep_apply (congrArg (Assn.list pMeta) hMW.symm)
  sep_apply (congrArg (Assn.list pP2Ptr) hPW.symm)
  sep_step

/-! ## 2. Phase-2 Refine: `l131Phase2RefineAlloc`, `l131Phase2UnpackCore`, `l131Phase2RunRefine` -/

@[expose] public section

def l131Phase2RefineSpace (nC rLen oeLen : ℕ) : ℕ :=
  6 * nC + 3 + 3 * rLen + oeLen

def l131Phase2RefinePtrs (nC rLen oeLen pBuf : ℕ) : List ℕ :=
  let pPO := pBuf; let pPD := pPO + (nC + 1); let pVO := pPD + rLen
  let pVD := pVO + (nC + 1); let pEO := pVD + rLen; let pED := pEO + (nC + 1)
  let pCF := pED + rLen; let pEC := pCF + nC; let pBase := pEC + oeLen; let pSh := pBase + nC
  [nC, pPO, pPD, pVO, pVD, pEO, pED, pCF, pEC, pBase, pSh, pSh + nC]

/-- Read `nC` from `R_ind.encode` and bump-allocate the 10 Phase-2 refine arrays inside `pBuf`,
writing `[nC, pPO, pPD, pVO, pVD, pEO, pED, pCF, pEC, pBase, pSh, pNext]` to `pRef12`. -/
wram_def l131Phase2RefineAlloc (pR, rLen, oeLen, f0, pBuf, pRef12) {
  nCOff := 1 + f0 + f0 + f0 + f0 + 1
  nC := mem[pR + nCOff]; nC1 := nC + 1
  cur := pBuf
  mem[pRef12 + 0] := nC
  mem[pRef12 + 1] := cur; cur := cur + nC1
  mem[pRef12 + 2] := cur; cur := cur + rLen
  mem[pRef12 + 3] := cur; cur := cur + nC1
  mem[pRef12 + 4] := cur; cur := cur + rLen
  mem[pRef12 + 5] := cur; cur := cur + nC1
  mem[pRef12 + 6] := cur; cur := cur + rLen
  mem[pRef12 + 7] := cur; cur := cur + nC
  mem[pRef12 + 8] := cur; cur := cur + oeLen
  mem[pRef12 + 9] := cur; cur := cur + nC
  mem[pRef12 + 10] := cur; cur := cur + nC
  mem[pRef12 + 11] := cur
  return cur
}

/-- Unpack cell CSRs (`unpackCellsP`) and locate `i_core` (`readCoreP`), returning `i_core`. -/
wram_def l131Phase2UnpackCore (unpackCellsP readCoreP : ℕ) (pP2, pWD, pRef12) {
  pR := mem[pP2 + 0]; pOV := mem[pP2 + 2]; sigma := mem[pP2 + 4]; pGTC := mem[pP2 + 5]
  pPO := mem[pRef12 + 1]; pPD := mem[pRef12 + 2]; pVO := mem[pRef12 + 3]; pVD := mem[pRef12 + 4]
  pEO := mem[pRef12 + 5]; pED := mem[pRef12 + 6]; pCF := mem[pRef12 + 7]; pEC := mem[pRef12 + 8]
  tmp := unpackCellsP(pR, pOV, pPO, pPD, pVO, pVD, pEO, pED, pCF, pEC)
  iCore := readCoreP(pWD, sigma, pGTC, pEC)
  return iCore
}

/-- Write the 6-word `TracedMapDesc` header `[pIsN, pEC, pPO, pCF, pBase, pLab]` at `pTD`. -/
wram_def l131WriteTracedDesc (pP2, pRef12, pTD) {
  a := mem[pP2 + 10]; mem[pTD + 0] := a
  a := mem[pRef12 + 8]; mem[pTD + 1] := a
  a := mem[pRef12 + 1]; mem[pTD + 2] := a
  a := mem[pRef12 + 7]; mem[pTD + 3] := a
  a := mem[pRef12 + 9]; mem[pTD + 4] := a
  a := mem[pP2 + 9]; mem[pTD + 5] := a
  return 0
}

/-- Run `refineOrdCells` on the unpacked map and cells, returning `fFin`. -/
wram_def l131Phase2RunRefine (refineP : ℕ) (pP2, pRef12, iCore) {
  pT0 := mem[pP2 + 6]; pT1 := mem[pP2 + 7]; pT2 := mem[pP2 + 8]
  pLab := mem[pP2 + 9]; f0 := mem[pP2 + 11]
  nC := mem[pRef12 + 0]; pPO := mem[pRef12 + 1]; pCF := mem[pRef12 + 7]
  pBase := mem[pRef12 + 9]; pSh := mem[pRef12 + 10]
  fFin := refineP(pT0, pT1, pT2, pLab, f0, nC, iCore, pPO, pCF, pBase, pSh)
  return fFin
}

structure L131Phase2RefineInput where
  R_ind : Rendition
  (origV isNode gToComp : List ℕ)
  (oeLen sigma : ℕ)
  pWD : ℕ
  d : WallDesc
  (pR pOV pGTC pT0 pT1 pT2 pLab pIsN : ℕ)

def L131Phase2RefineInput.p2Words (s : L131Phase2RefineInput) : List ℕ :=
  [s.pR, s.R_ind.encode.length, s.pOV, s.oeLen, s.sigma, s.pGTC,
   s.pT0, s.pT1, s.pT2, s.pLab, s.pIsN, s.R_ind.map.F]

def l131Phase2RefineAllocSpec (w : ℕ) : Spec (Rendition × ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (R_ind, pR, oeLen, pBuf, pRef12, _) args =>
    let rLen := R_ind.encode.length; let nC := R_ind.cells.length
    ⌜args = [pR, rLen, oeLen, R_ind.map.F, pBuf, pRef12] ∧
      pR + rLen < 2 ^ w ∧ pBuf + l131Phase2RefineSpace nC rLen oeLen < 2 ^ w ∧ pRef12 + 12 < 2 ^ w⌝ *
    Assn.list pR R_ind.encode * Assn.free pRef12 12
  post := fun (R_ind, pR, oeLen, pBuf, pRef12, _) args ret =>
    let rLen := R_ind.encode.length; let nC := R_ind.cells.length
    ⌜args = [pR, rLen, oeLen, R_ind.map.F, pBuf, pRef12] ∧ ret = pBuf + l131Phase2RefineSpace nC rLen oeLen⌝ *
    Assn.list pR R_ind.encode * Assn.list pRef12 (l131Phase2RefinePtrs nC rLen oeLen pBuf)

def l131Phase2UnpackCoreSpec (w : ℕ) : Spec (L131Phase2RefineInput × ℕ × ℕ × ℕ) where
  pre := fun (s, pP2, pBuf, pRef12) args =>
    let rLen := s.R_ind.encode.length; let R0 := relabelRendToCompass s.origV s.R_ind
    let nC := s.R_ind.cells.length; let eIdx := readCoreEdgeIdx s.d s.sigma
    let pPO := pBuf; let pPD := pPO + (nC + 1); let pVO := pPD + rLen; let pVD := pVO + (nC + 1)
    let pEO := pVD + rLen; let pED := pEO + (nC + 1); let pCF := pED + rLen; let pEC := pCF + nC
    ⌜args = [pP2, s.pWD, pRef12] ∧ s.d.Fits w ∧ s.pWD + 13 < 2 ^ w ∧
      start (fun i => (R0.cells.getD i emptyCell).ports) nC ≤ rLen ∧
      start (fun i => (R0.cells.getD i emptyCell).verts) nC ≤ rLen ∧
      start (fun i => (R0.cells.getD i emptyCell).edges) nC ≤ rLen ∧
      (∀ c ∈ s.R_ind.cells, (∀ u ∈ c.ports, u < s.origV.length) ∧
        (∀ u ∈ c.verts, u < s.origV.length) ∧ (∀ e ∈ c.edges, e < s.oeLen)) ∧
      s.d.rInt + (s.sigma + 7) < s.d.Q ∧
      s.d.jInt + (2 * (s.sigma + 7) + (s.sigma + 7) % 2) < 2 * s.d.Q - 1 ∧
      0 < (s.d.gHE eIdx).length ∧ (s.d.gHV eIdx).length = (s.d.gHE eIdx).length + 1 ∧
      (∀ e ∈ s.d.gHE eIdx, e < s.gToComp.length ∧ s.gToComp.getD e 0 < s.oeLen) ∧
      pP2 + 12 < 2 ^ w ∧ pRef12 + 12 < 2 ^ w ∧ pBuf + l131Phase2RefineSpace nC rLen s.oeLen < 2 ^ w ∧
      s.pR + rLen < 2 ^ w ∧ s.pOV + s.origV.length < 2 ^ w ∧ s.pGTC + s.gToComp.length < 2 ^ w⌝ *
    Assn.list pP2 s.p2Words * s.d.assn s.pWD * Assn.list pRef12 (l131Phase2RefinePtrs nC rLen s.oeLen pBuf) *
    Assn.list s.pR s.R_ind.encode * Assn.list s.pOV s.origV * Assn.list s.pGTC s.gToComp *
    Assn.free pPO (nC + 1) * Assn.free pPD rLen * Assn.free pVO (nC + 1) * Assn.free pVD rLen *
    Assn.free pEO (nC + 1) * Assn.free pED rLen * Assn.free pCF nC * Assn.free pEC s.oeLen
  post := fun (s, pP2, pBuf, pRef12) args ret =>
    let rLen := s.R_ind.encode.length; let R0 := relabelRendToCompass s.origV s.R_ind
    let nC := s.R_ind.cells.length
    let fP := fun i => (R0.cells.getD i emptyCell).ports
    let fV := fun i => (R0.cells.getD i emptyCell).verts
    let fE := fun i => (R0.cells.getD i emptyCell).edges
    let eToC := edgeToCellPrefix R0.cells s.oeLen nC
    let pPO := pBuf; let pPD := pPO + (nC + 1); let pVO := pPD + rLen; let pVD := pVO + (nC + 1)
    let pEO := pVD + rLen; let pED := pEO + (nC + 1); let pCF := pED + rLen; let pEC := pCF + nC
    ⌜args = [pP2, s.pWD, pRef12] ∧ ret = readCoreCellVal s.d s.sigma s.gToComp eToC⌝ *
    Assn.list pP2 s.p2Words * s.d.assn s.pWD * Assn.list pRef12 (l131Phase2RefinePtrs nC rLen s.oeLen pBuf) *
    Assn.list s.pR s.R_ind.encode * Assn.list s.pOV s.origV * Assn.list s.pGTC s.gToComp *
    Assn.adj pPO pPD nC fP * Assn.free (pPD + start fP nC) (rLen - start fP nC) *
    Assn.adj pVO pVD nC fV * Assn.free (pVD + start fV nC) (rLen - start fV nC) *
    Assn.adj pEO pED nC fE * Assn.free (pED + start fE nC) (rLen - start fE nC) *
    Assn.list pCF (R0.cells.map Cell.face) * Assn.list pEC eToC

def l131WriteTracedDescSpec (w : ℕ) : Spec (L131Phase2RefineInput × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (s, pP2, pBuf, pRef12, pTD) args =>
    let rLen := s.R_ind.encode.length; let nC := s.R_ind.cells.length
    ⌜args = [pP2, pRef12, pTD] ∧ pP2 + 12 < 2 ^ w ∧ pRef12 + 12 < 2 ^ w ∧ pTD + 6 < 2 ^ w⌝ *
    Assn.list pP2 s.p2Words * Assn.list pRef12 (l131Phase2RefinePtrs nC rLen s.oeLen pBuf) * Assn.free pTD 6
  post := fun (s, pP2, pBuf, pRef12, pTD) args ret =>
    let rLen := s.R_ind.encode.length; let nC := s.R_ind.cells.length
    let pPO := pBuf; let pCF := pBuf + (nC + 1) + rLen + (nC + 1) + rLen + (nC + 1) + rLen
    let pEC := pCF + nC; let pBase := pEC + s.oeLen
    ⌜args = [pP2, pRef12, pTD] ∧ ret = 0⌝ *
    Assn.list pP2 s.p2Words * Assn.list pRef12 (l131Phase2RefinePtrs nC rLen s.oeLen pBuf) *
    Assn.list pTD [s.pIsN, pEC, pPO, pCF, pBase, s.pLab]

public structure L131RunRefineInput where
  M₀ : BaseMap
  cells : List Cell
  capF : ℕ
  iCore : ℕ
  pT0 : ℕ
  pT1 : ℕ
  pT2 : ℕ
  pLab : ℕ
  pPO : ℕ
  pCF : ℕ
  pBase : ℕ
  pSh : ℕ
  w0 : ℕ
  w1 : ℕ
  w2 : ℕ
  w3 : ℕ
  w4 : ℕ
  w5 : ℕ
  w10 : ℕ
  r2 : ℕ
  r3 : ℕ
  r4 : ℕ
  r5 : ℕ
  r6 : ℕ
  r8 : ℕ
  r11 : ℕ

public def L131RunRefineInput.p2Words (u : L131RunRefineInput) : List ℕ :=
  [u.w0, u.w1, u.w2, u.w3, u.w4, u.w5, u.pT0, u.pT1, u.pT2, u.pLab, u.w10, u.M₀.F]

public def L131RunRefineInput.refWords (u : L131RunRefineInput) : List ℕ :=
  [u.cells.length, u.pPO, u.r2, u.r3, u.r4, u.r5, u.r6, u.pCF, u.r8, u.pBase, u.pSh, u.r11]

def l131Phase2RunRefineSpec (w : ℕ) : Spec (L131RunRefineInput × ℕ × ℕ) where
  pre := fun (u, pP2, pRef12) args =>
    let nC := u.cells.length
    let fP := fun i => (u.cells.getD i emptyCell).ports
    ⌜args = [pP2, pRef12, u.iCore] ∧ u.iCore < 2 ^ w ∧
      u.M₀.F + 12 * nC ≤ u.capF ∧
      (∀ c ∈ u.cells, c.face < u.M₀.F) ∧
      pP2 + 12 < 2 ^ w ∧ pRef12 + 12 < 2 ^ w ∧
      u.pPO + nC + 1 < 2 ^ w ∧ u.pCF + nC < 2 ^ w ∧
      u.pBase + nC < 2 ^ w ∧ u.pSh + nC < 2 ^ w ∧
      u.pT0 + u.capF < 2 ^ w ∧ u.pT1 + u.capF < 2 ^ w ∧ u.pT2 + u.capF < 2 ^ w ∧
      u.pLab + u.capF < 2 ^ w⌝ *
    Assn.list pP2 u.p2Words * Assn.list pRef12 u.refWords *
    Assn.list u.pT0 (mapT0Table u.M₀.toMap) * Assn.free (u.pT0 + u.M₀.F) (u.capF - u.M₀.F) *
    Assn.list u.pT1 (mapT1Table u.M₀.toMap) * Assn.free (u.pT1 + u.M₀.F) (u.capF - u.M₀.F) *
    Assn.list u.pT2 (mapT2Table u.M₀.toMap) * Assn.free (u.pT2 + u.M₀.F) (u.capF - u.M₀.F) *
    Assn.list u.pLab (nodeMapLabTable u.M₀.toNodeMap) * Assn.free (u.pLab + u.M₀.F) (u.capF - u.M₀.F) *
    Assn.list u.pPO (offsets nC fP) * Assn.list u.pCF (u.cells.map Cell.face) *
    Assn.free u.pBase nC * Assn.free u.pSh nC
  post := fun (u, pP2, pRef12) args ret =>
    let nC := u.cells.length
    let fP := fun i => (u.cells.getD i emptyCell).ports
    let Mf := diskRefineFold u.M₀ u.cells u.iCore nC
    ⌜args = [pP2, pRef12, u.iCore] ∧ ret = Mf.F⌝ *
    Assn.list pP2 u.p2Words * Assn.list pRef12 u.refWords *
    Assn.list u.pT0 (mapT0Table Mf.toMap) * Assn.free (u.pT0 + Mf.F) (u.capF - Mf.F) *
    Assn.list u.pT1 (mapT1Table Mf.toMap) * Assn.free (u.pT1 + Mf.F) (u.capF - Mf.F) *
    Assn.list u.pT2 (mapT2Table Mf.toMap) * Assn.free (u.pT2 + Mf.F) (u.capF - Mf.F) *
    Assn.list u.pLab (nodeMapLabTable Mf.toNodeMap) * Assn.free (u.pLab + Mf.F) (u.capF - Mf.F) *
    Assn.list u.pPO (offsets nC fP) * Assn.list u.pCF (u.cells.map Cell.face) *
    Assn.list u.pBase (cBasePref u.M₀ u.cells u.iCore nC) *
    Assn.list u.pSh (cShrunkPref u.M₀ u.cells u.iCore nC)

end

public theorem l131Phase2RefineAlloc_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l131Phase2RefineAlloc) :
    Meets w p f ((l131Phase2RefineAllocSpec w).withCost fun _ _ => 300) := by
  sep_enter ⟨R_ind, pR, oeLen, pBuf, pRef12, _⟩ with hpR hpB hpRef
  wr_set rLen := R_ind.encode.length; wr_set nC := R_ind.cells.length; wr_set f0 := R_ind.map.F
  wr_set nC1 := nC + 1
  have hsp : l131Phase2RefineSpace nC rLen oeLen =
      nC1 + rLen + nC1 + rLen + nC1 + rLen + nC + oeLen + nC + nC := by
    dsimp only [l131Phase2RefineSpace, nC1]; wr_omega
  rw [hsp] at hpB
  obtain ⟨_, _, _, _, hnC_get, _⟩ := rendition_encode_map_getElem R_ind
  have hf4 : 1 + 4 * f0 + 1 < rLen := by have := rendition_encode_length R_ind; wr_omega
  sep_apply (show Assn.free pRef12 12 =
      Assn.list pRef12 (List.replicate 4 0) * Assn.list (pRef12 + 4) (List.replicate 4 0) *
      Assn.list (pRef12 + 8) (List.replicate 4 0) by
    have h1 := free_split_p2 pRef12 4 8; have h2 := free_split_p2 (pRef12 + 4) 4 4
    rw [show (12 : ℕ) = 4 + 8 by rfl, h1, show (8 : ℕ) = 4 + 4 by rfl, h2]
    simp only [Nat.add_assoc, Assn.free, mul_assoc])
  sep_step; subst nCOff; rw [show 1 + f0 + f0 + f0 + f0 + 1 = 1 + 4 * f0 + 1 by wr_omega]
  sep_step; subst nC_1; rw [hnC_get]
  sep_step; (try subst nC1_1)
  sep_step
  sep_step
  sep_step; sep_step
  sep_step; sep_step; (try subst cur)
  sep_step; sep_step; (try subst cur)
  sep_step; sep_step; (try subst cur)
  sep_step; sep_step; (try subst cur)
  sep_step; sep_step; (try subst cur)
  sep_step; sep_step; (try subst cur)
  sep_step; sep_step; (try subst cur)
  sep_step; sep_step; (try subst cur)
  sep_step; sep_step; (try subst cur)
  sep_step
  have hjoin : Assn.list pRef12 [nC, pBuf, pBuf + nC1, pBuf + nC1 + rLen] *
      Assn.list (pRef12 + 4)
        [pBuf + nC1 + rLen + nC1, pBuf + nC1 + rLen + nC1 + rLen,
         pBuf + nC1 + rLen + nC1 + rLen + nC1, pBuf + nC1 + rLen + nC1 + rLen + nC1 + rLen] *
      Assn.list (pRef12 + 8)
        [pBuf + nC1 + rLen + nC1 + rLen + nC1 + rLen + nC,
         pBuf + nC1 + rLen + nC1 + rLen + nC1 + rLen + nC + oeLen,
         pBuf + nC1 + rLen + nC1 + rLen + nC1 + rLen + nC + oeLen + nC,
         pBuf + nC1 + rLen + nC1 + rLen + nC1 + rLen + nC + oeLen + nC + nC] =
      Assn.list pRef12 (l131Phase2RefinePtrs nC rLen oeLen pBuf) := by
    rw [show pRef12 + 4 = pRef12 + ([nC, pBuf, pBuf + nC1, pBuf + nC1 + rLen] : List ℕ).length from rfl,
      ← Assn.list_append]
    rw [show pRef12 + 8 = pRef12 + ([nC, pBuf, pBuf + nC1, pBuf + nC1 + rLen] ++
        [pBuf + nC1 + rLen + nC1, pBuf + nC1 + rLen + nC1 + rLen,
         pBuf + nC1 + rLen + nC1 + rLen + nC1, pBuf + nC1 + rLen + nC1 + rLen + nC1 + rLen]).length from rfl,
      ← Assn.list_append]; rfl
  sep_apply hjoin
  sep_step
  · dsimp only [l131Phase2RefineSpace, nC1]; wr_omega

public theorem l131Phase2UnpackCore_meets {w : ℕ} {p : Program} {f unpackCellsP readCoreP : ℕ}
    (hp : p.procs[f]? = some (l131Phase2UnpackCore unpackCellsP readCoreP))
    (hUC : Meets w p unpackCellsP ((unpackCellsSpec w).withCost fun x _ => unpackCellsCost x.1.encode.length))
    (hRC : Meets w p readCoreP ((readCoreFromDescSpec w).withCost fun _ _ => readCoreFromDescCost)) :
    Meets w p f ((l131Phase2UnpackCoreSpec w).withCost fun (s, _, _, _) _ =>
      unpackCellsCost s.R_ind.encode.length + readCoreFromDescCost + 300) := by
  sep_enter ⟨s, pP2, pBuf, pRef12⟩ with hFits hpWD hPcap hVcap hEcap hcells hrow hcol hpos hlen heMem
    hpP2 hpRef hpB hpR hpOV hpGTC
  wr_set rLen := s.R_ind.encode.length; wr_set nC := s.R_ind.cells.length
  wr_set R0 := relabelRendToCompass s.origV s.R_ind
  wr_set pPO := pBuf; wr_set pPD := pPO + (nC + 1); wr_set pVO := pPD + rLen; wr_set pVD := pVO + (nC + 1)
  wr_set pEO := pVD + rLen; wr_set pED := pEO + (nC + 1); wr_set pCF := pED + rLen; wr_set pEC := pCF + nC
  wr_set pBase := pEC + s.oeLen; wr_set pSh := pBase + nC
  have hsp_eq : pSh + nC = pBuf + l131Phase2RefineSpace nC rLen s.oeLen := by
    dsimp only [pSh, pBase, pEC, pCF, pED, pEO, pVD, pVO, pPD, pPO, l131Phase2RefineSpace]; wr_omega
  have hP2W : s.p2Words = [s.pR, rLen, s.pOV, s.oeLen, s.sigma, s.pGTC,
      s.pT0, s.pT1, s.pT2, s.pLab, s.pIsN, s.R_ind.map.F] := rfl
  have hRW : l131Phase2RefinePtrs nC rLen s.oeLen pBuf =
      [nC, pPO, pPD, pVO, pVD, pEO, pED, pCF, pEC, pBase, pSh, pSh + nC] := rfl
  sep_apply (congrArg (Assn.list pP2) hP2W)
  sep_apply (congrArg (Assn.list pRef12) hRW)
  sep_step; (try subst pR); sep_step; (try subst pOV); sep_step; (try subst sigma); sep_step; (try subst pGTC)
  sep_step; (try subst pPO_1); sep_step; (try subst pPD_1); sep_step; (try subst pVO_1); sep_step; (try subst pVD_1)
  sep_step; (try subst pEO_1); sep_step; (try subst pED_1); sep_step; (try subst pCF_1); sep_step; (try subst pEC_1)
  sep_step from (s.R_ind, s.origV, rLen, rLen, rLen, s.oeLen)
  let eToC := edgeToCellPrefix R0.cells s.oeLen nC
  have heToC_len : eToC.length = s.oeLen := edgeToCellPrefix_length R0.cells s.oeLen nC
  have heMem' : ∀ e ∈ s.d.gHE (readCoreEdgeIdx s.d s.sigma),
      e < s.gToComp.length ∧ s.gToComp.getD e 0 < eToC.length := by
    rw [heToC_len]; exact heMem
  unfold readCoreEdgeIdx at hpos hlen
  sep_step from (⟨s.pWD, s.d, s.sigma, s.gToComp, eToC⟩ : ReadCoreDescInput)
  sep_apply (congrArg (Assn.list pP2) hP2W.symm)
  sep_apply (congrArg (Assn.list pRef12) hRW.symm)
  sep_step
  · dsimp only [unpackCellsCost, readCoreFromDescCost]; wr_omega

public theorem l131WriteTracedDesc_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l131WriteTracedDesc) :
    Meets w p f ((l131WriteTracedDescSpec w).withCost fun _ _ => 140) := by
  sep_enter ⟨s, pP2, pBuf, pRef12, pTD⟩ with hpP2 hpRef hpTD
  wr_set rLen := s.R_ind.encode.length; wr_set nC := s.R_ind.cells.length
  wr_set pPO := pBuf; wr_set pPD := pPO + (nC + 1); wr_set pVO := pPD + rLen; wr_set pVD := pVO + (nC + 1)
  wr_set pEO := pVD + rLen; wr_set pED := pEO + (nC + 1); wr_set pCF := pED + rLen; wr_set pEC := pCF + nC
  wr_set pBase := pEC + s.oeLen; wr_set pSh := pBase + nC
  have hP2W : s.p2Words = [s.pR, rLen, s.pOV, s.oeLen, s.sigma, s.pGTC,
      s.pT0, s.pT1, s.pT2, s.pLab, s.pIsN, s.R_ind.map.F] := rfl
  have hRW : l131Phase2RefinePtrs nC rLen s.oeLen pBuf =
      [nC, pPO, pPD, pVO, pVD, pEO, pED, pCF, pEC, pBase, pSh, pSh + nC] := rfl
  sep_apply (congrArg (Assn.list pP2) hP2W)
  sep_apply (congrArg (Assn.list pRef12) hRW)
  sep_apply (show Assn.free pTD 6 = Assn.list pTD (List.replicate 6 0) from rfl)
  sep_step; (try subst a); sep_step; sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step; sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step; sep_step; (try subst a); sep_step
  sep_apply (congrArg (Assn.list pP2) hP2W.symm)
  sep_apply (congrArg (Assn.list pRef12) hRW.symm)
  sep_step

public theorem l131Phase2RunRefine_meets {w : ℕ} {p : Program} {f refineP : ℕ}
    (hp : p.procs[f]? = some (l131Phase2RunRefine refineP))
    (hRf : Meets w p refineP ((refineOrdCellsSpec w).withCost fun x _ => refineOrdCellsCost x.2.1.length)) :
    Meets w p f ((l131Phase2RunRefineSpec w).withCost fun (u, _, _) _ =>
      refineOrdCellsCost u.cells.length + 220) := by
  sep_enter ⟨u, pP2, pRef12⟩ with hiC hFcap hfaces hpP2 hpRef hbPO hbCF hbBase hbSh hpT0 hpT1 hpT2 hpLab
  have hP2W : u.p2Words =
      [u.w0, u.w1, u.w2, u.w3, u.w4, u.w5, u.pT0, u.pT1, u.pT2, u.pLab, u.w10, u.M₀.F] := rfl
  have hRW : u.refWords =
      [u.cells.length, u.pPO, u.r2, u.r3, u.r4, u.r5, u.r6, u.pCF, u.r8, u.pBase, u.pSh, u.r11] := rfl
  sep_apply (congrArg (Assn.list pP2) hP2W)
  sep_apply (congrArg (Assn.list pRef12) hRW)
  sep_step; (try subst pT0); sep_step; (try subst pT1); sep_step; (try subst pT2)
  sep_step; (try subst pLab); sep_step; (try subst f0)
  sep_step; (try subst nC); sep_step; (try subst pPO); sep_step; (try subst pCF)
  sep_step; (try subst pBase); sep_step; (try subst pSh)
  sep_step from (u.M₀, u.cells, u.iCore, u.capF)
  sep_apply (congrArg (Assn.list pP2) hP2W.symm)
  sep_apply (congrArg (Assn.list pRef12) hRW.symm)
  sep_step

end MinorDecomp.Wall
