/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterChildWrap
public import MinorDecomp.Nest.BandAlgoLetterChildEntryHSpec
public import MinorDecomp.Nest.BandAlgoLetterHandleCertChild
import MinorDecomp.Nest.BandAlgoLetterHandleCertifies
import MinorDecomp.Nest.Lemma108SepMask
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# The child cylinder call of the handle program (`letterChildCylHandle`)

Call 31 of the handle program writes the child cylinder `(letterHandleDet idx st).cyl'`. It is an
instantiation of the shared child-cylinder wrapper `letterChildCylWrap`
(`Nest/BandAlgoLetterChildWrap.lean`) at the handle sphere-descriptor offsets `lhChildOffsets`
(66 words for stage (d) and 7 words for stage (f)).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall

@[expose] public section

/-- Sphere-descriptor slot offsets for call 31 of the handle program (`66`-word Stage (d)
descriptor). -/
def lhChildOffsets : LetterChildOffsets where
  descLen := 66
  nF := 12; fOpen := 13; fOut := 14; nc := 15
  pT0 := 35; pT1 := 36; pT2 := 37; pLb := 38
  pFace := 41; pPF := 43; pPO := 44; pVF := 45; pVO := 46; pEF := 47; pEO := 48
  pFA := 49; pFB := 50; pCh := 51
  pDvF := 53; pDvO := 54; pDeF := 55; pDeO := 56; pGfF := 57; pGfO := 58
  pCoreV := 62; pCoreE := 63

/-- **Call 31 of the handle program:** instantiates `letterChildCylWrap` at `lhChildOffsets`. -/
abbrev letterChildCylHandle (childP : ℕ) : Stmt :=
  letterChildCylWrap lhChildOffsets childP

/-- The time of call 31: `lhRunChildCylCost` of the lengths of the cylinder words, of the sphere
words and of the `idx.n` gap radial paths. -/
noncomputable def letterChildCylHandleCost
    (x : Lemma107Idx × LetterHandleStripOut × LhRunInputPtrs × LhRunSpherePtrs ×
      LhRunOutAuxPtrs × ℕ) : ℕ :=
  lhRunChildCylCost x.1.n x.1.cylEnc.length
    (lpSphereWords (lhSphRec (idx := x.1) (lhSpD x.1 x.2.1) (lhOutD x.1 x.2.1).opening)).length
    x.1.n

/-- The sphere record of the handle, with the fields that `letterChildCyl` reads written out (it
is `lhSphRec`, by `rfl`). -/
noncomputable abbrev letterChildCylHandleSph (idx : Lemma107Idx) (st : LetterHandleStripOut) :
    PlanarSphereDet :=
  ⟨(lhSpD idx st).A_sph, (lhSpD idx st).fOpen, (lhSpD idx st).fOut, (lhOutD idx st).opening,
    (lhSpD idx st).sphCells, (lhSpD idx st).sphFaceAs, (lhSpD idx st).sphFaceBs,
    (lhSpD idx st).sphChord, (lhSpD idx st).D, (lhSpD idx st).lv.Γ, (lhSpD idx st).lv.insideV,
    (lhSpD idx st).lv.insideE, (lhSpD idx st).lv.coreVTop, (lhSpD idx st).lv.coreETop,
    (lhSphRec (idx := idx) (lhSpD idx st) (lhOutD idx st).opening).topList⟩

/-- **The input of `letterChildCyl` for the handle**: the band data `d` of the certificate at
level `0`, with no extra deletions and every vertex sent to the opening `0`; the sphere record
`letterChildCylHandleSph`; the chord table of stage (d); the masks of the top core of stage (d);
the outstanding masks, cuts and joins of stage (f). -/
noncomputable abbrev letterChildCylHandleIn (idx : Lemma107Idx) (st : LetterHandleStripOut)
    {blk : Fin ((BandKind.letter .handle).blocks * idx.r) → Fin idx.K}
    (d : BandSphereData wallBandStepD idx.p idx.n idx.T idx.hR idx.arcChoice idx.hN idx.P idx.c
        (.letter .handle) idx.r blk idx.L [] [] (fun _ => idx.n) (fun _ => idx.gap))
    (hs : 0 < idx.s) (hP : idx.T.IsRays idx.hR idx.arcChoice idx.hN hs idx.P)
    (hgap : StrictMono idx.gap)
    (hA : d.IsAssign 0 ∅ (fun _ => some ⟨0, Nat.one_pos⟩)) : LetterChildCylInput :=
  ⟨⟨wallBandStepD, idx.p, idx.n, idx.S, idx.R, idx.T, idx.hR, idx.arcChoice, idx.s, idx.C,
      idx.hN, idx.K, idx.P, idx.c, .letter .handle, idx.r, blk, idx.L, [], [], fun _ => idx.n,
      fun _ => idx.gap, d, hs, hP, fun _ => hgap, 0, 3 * idx.n, Nat.zero_add _, ∅,
      fun _ => some ⟨0, Nat.one_pos⟩, hA, ⟨0, Nat.one_pos⟩⟩,
    letterChildCylHandleSph idx st,
    lhRunSphChordTab (letterHandleCropDet idx) (lhRcD idx st) (lhRfA idx) (lhRfR idx st)
      (lhSpD idx st),
    (lhSpD idx st).lv.coreVTop, (lhSpD idx st).lv.coreETop, (lhOutD idx st).voutMask,
    (lhOutD idx st).eoutMask, (lhOutD idx st).cut, (lhOutD idx st).join⟩

/-- The 29 table pointers passed to `letterChildCyl` by the handle wrapper. -/
def lhChildCylPtrs (ptIn : LhRunInputPtrs) (ptSp : LhRunSpherePtrs)
    (ptAux : LhRunOutAuxPtrs) : LetterChildCylPtrs :=
  ⟨ptIn.cylPtr, ptIn.gapPtr, ptSp.pSphT0, ptSp.pSphT1, ptSp.pSphT2, ptSp.pSphLb, ptAux.pOpening,
    ptSp.pSCFace, ptSp.pSCPF, ptSp.pSCPO, ptSp.pSCVF, ptSp.pSCVO, ptSp.pSCEF, ptSp.pSCEO,
    ptSp.pSCFA, ptSp.pSCFB, ptSp.pSCCh, ptSp.pDVFlat, ptSp.pDVOffs, ptSp.pDEFlat, ptSp.pDEOffs,
    ptSp.pGamFlat, ptSp.pGamOffs, ptSp.pCoreVTop, ptSp.pCoreETop, ptAux.pVout, ptAux.pEout,
    ptAux.pCut, ptAux.pJoin⟩

end

public section

/-- The 28 handle tables untouched by `letterChildCyl`, packed into a single frame assertion. -/
noncomputable def letterChildCylHandleFrame (idx : Lemma107Idx) (st : LetterHandleStripOut)
    (ptIn : LhRunInputPtrs) (ptSp : LhRunSpherePtrs) (ptAux : LhRunOutAuxPtrs) : Assn :=
  Assn.list ptIn.linkPtr idx.linkEnc *
  Assn.list ptAux.pSel (lhOutD idx st).sel *
  (Assn.list ptSp.pChDesc (ptSp.chDesc (lhSpD idx st)) *
    Assn.list ptSp.pXbA ((lhSpD idx st).Xb 0) * Assn.list ptSp.pYbA ((lhSpD idx st).Yb 0) *
    Assn.list ptSp.pLamA ((lhSpD idx st).Λ 0) *
    Assn.list ptSp.pXbB ((lhSpD idx st).Xb 1) * Assn.list ptSp.pYbB ((lhSpD idx st).Yb 1) *
    Assn.list ptSp.pLamB ((lhSpD idx st).Λ 1) *
    Assn.list ptSp.pOmC (lhSpD idx st).Ωc *
    Assn.list ptSp.pInG1 (lhSpD idx st).inG1 * Assn.list ptSp.pInG2 (lhSpD idx st).inG2 *
    Assn.list ptSp.pInG3 (lhSpD idx st).inG3 * Assn.list ptSp.pInG4 (lhSpD idx st).inG4 *
    lhRunChordTabs (lhSpD idx st).W1 ptSp.w1 * lhRunChordTabs (lhSpD idx st).W2 ptSp.w2 *
    lhRunChordTabs (lhSpD idx st).W3 ptSp.w3 * lhRunChordTabs (lhSpD idx st).W4 ptSp.w4 *
    lhRunChordTabs ((lhSpD idx st).S1 0) ptSp.sA1 *
    lhRunChordTabs ((lhSpD idx st).S2 0) ptSp.sA2 *
    lhRunChordTabs ((lhSpD idx st).S1 1) ptSp.sB1 *
    lhRunChordTabs ((lhSpD idx st).S2 1) ptSp.sB2) *
  (Assn.list ptSp.pSphLabTab (nodeMapLabTable (lhSpD idx st).A_sph) *
    Assn.list ptSp.pSphIsNode (lcNodeMaskDet (lhSpD idx st).A_sph idx.S.graph.n)) *
  Assn.list ptSp.pSCNp ((lhSpD idx st).sphCells.map fun c => c.ports.length) *
  Assn.list ptSp.pSphEdgeCell (lcEdgeCellTabDet (lhSpD idx st).sphCells idx.S.graph.m) *
  (Assn.list ptSp.pInV (lhSpD idx st).lv.insideV.flatten *
    Assn.list ptSp.pInE (lhSpD idx st).lv.insideE.flatten *
    Assn.list ptSp.pCoreE (lhSpD idx st).lv.coreE.flatten) *
  (Assn.list ptSp.pGamTop ((lhSpD idx st).lv.Γ.getD (3 * idx.n + 1) []) *
    Assn.list ptSp.pDTopV ((lhSpD idx st).D.getD (3 * idx.n + 1) ⟨[], []⟩).verts)

attribute [local irreducible] letterHandleCropDet letterHandleRectDet letterRefineDet
  letterHandleSphereDet letterHandleOutDet in
/-- Splitting the three handle table bundles into descriptors, `letterChildCylTables`, and the
untouched frame `letterChildCylHandleFrame`. -/
theorem letterChildCylHandle_tabs_split (idx : Lemma107Idx) (st : LetterHandleStripOut)
    (ptIn : LhRunInputPtrs) (ptSp : LhRunSpherePtrs) (ptAux : LhRunOutAuxPtrs)
    {blk : Fin ((BandKind.letter .handle).blocks * idx.r) → Fin idx.K}
    (d : BandSphereData wallBandStepD idx.p idx.n idx.T idx.hR idx.arcChoice idx.hN idx.P idx.c
        (.letter .handle) idx.r blk idx.L [] [] (fun _ => idx.n) (fun _ => idx.gap))
    (hs : 0 < idx.s) (hP : idx.T.IsRays idx.hR idx.arcChoice idx.hN hs idx.P)
    (hgap : StrictMono idx.gap)
    (hA : d.IsAssign 0 ∅ (fun _ => some ⟨0, Nat.one_pos⟩)) :
    lhRunInputTabs idx ptIn *
      lhRunSphereTabs idx (letterHandleCropDet idx) (lhRcD idx st) (lhRfA idx) (lhRfR idx st) ptSp *
      lhRunOutAuxTabs idx st ptAux =
      Assn.list ptSp.pDesc (ptSp.desc idx (lhSpD idx st)) *
      Assn.list ptAux.pDesc (lhRunOutAuxDesc idx st ptAux) *
      letterChildCylTables (letterChildCylHandleIn idx st d hs hP hgap hA)
        (lhChildCylPtrs ptIn ptSp ptAux) *
      letterChildCylHandleFrame idx st ptIn ptSp ptAux := by
  dsimp only [lhRunInputTabs, lhRunSphereTabs, lhRunOutAuxTabs, letterChildCylTables,
    letterChildCylHandleFrame, lhChildCylPtrs, letterChildCylHandleIn, letterChildCylHandleSph,
    lhSpD, lhOutD, lhRcD, lhRfA, lhRfR, Lemma107Idx.cylEnc, LetterChildCylInput.cylEnc]
  generalize lhRunSphChordTab _ _ _ _ _ = chTab
  generalize letterHandleSphereDet _ _ _ _ _ = sp
  generalize letterHandleOutDet _ _ _ _ = out
  ac_rfl

/-- The time of the call is the time of `letterChildCyl` and `5000` steps more. -/
theorem letterChildCylHandle_cost_le (n cl sl : ℕ) :
    letterChildCylCost n cl sl n + 5000 ≤ lhRunChildCylCost n cl sl n := by
  unfold letterChildCylCost lhRunChildCylCost
  have hK : 0 < (n + 1) * (cl + sl + n + 1) := Nat.mul_pos (by wr_omega) (by wr_omega)
  rw [Nat.mul_assoc, Nat.mul_assoc]
  wr_omega

attribute [local irreducible] letterHandleCropDet letterHandleRectDet letterRefineDet
  letterHandleSphereDet letterHandleOutDet in
/-- **`letterChildCylHandle` meets `lhRunChildCylSpec`**, when `letterChildCyl` meets its spec.
Delegates symbolic execution entirely to `letterChildCylWrap_se_of_tabs`. -/
theorem letterChildCylHandle_meets {w : ℕ} {p : Program} {fn childP : ℕ}
    (hp : p.procs[fn]? = some (letterChildCylHandle childP))
    (hchild : Meets w p childP ((letterChildCylSpec w).withCost fun x _ =>
      letterChildCylCost x.s.n x.cylEnc.length (lpSphereWords x.sp).length x.s.n)) :
    Meets w p fn ((lhRunChildCylSpec w).withCost fun x _ => letterChildCylHandleCost x) := by
  sep_enter ⟨idx, st, ptIn, ptSp, ptAux, rem⟩ with hpre hℓ hst hchok hfIn hfSp hfAux hfH hw10
  obtain ⟨H, cc, M_CI0, rem0, hhyp⟩ := hst
  obtain ⟨run, hrun⟩ := letterHandleRun_of_hit cc hhyp
  obtain ⟨pc⟩ := lhPasteCert_nonempty hrun
  obtain ⟨G, hG, -, -⟩ := lhGivenW_exists pc
  have hA := lhData_isAssign G
  obtain ⟨hwords, hvout, heout, hcoreV, hcoreE, hcut, hjoin, hrev⟩ :=
    letterHandleDet_childParts G pc hG
  have hcyl := letterHandleDet_cyl G pc hG hA
  obtain ⟨_, _, hSv, _, _, hs', _, hP, _, _, _, _, hgap, _⟩ := hpre
  obtain ⟨hGv, -⟩ := hSv
  obtain ⟨hfCyl, -, hfGap⟩ := hfIn
  obtain ⟨hFA, hFB, hch10, hagree⟩ := hchok
  obtain ⟨hfSD, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    hfFace, -, hfPF, hfPO, hfVF, hfVO, hfEF, hfEO, hfFA, hfFB, hfCh, -, hfDvF, hfDvO, hfDeF,
    hfDeO, hfGfF, hfGfO, -, -, -, hfCV, hfCE, -, -⟩ := hfSp
  obtain ⟨hfAuxD, hfOp, hfVo, hfEo, hfCut, hfJoin, -⟩ := hfAux
  let x := letterChildCylHandleIn idx st (lhData G) hs' hP hgap hA
  let pt := lhChildCylPtrs ptIn ptSp ptAux
  have hD : lhChildOffsets.Matches (ptSp.desc idx (lhSpD idx st)) x pt := by
    dsimp only [LetterChildOffsets.Matches, lhChildOffsets, LhRunSpherePtrs.desc, x, pt,
      lhChildCylPtrs, letterChildCylHandleIn, letterChildCylHandleSph]
    generalize lhSpD idx st = sp
    exact ⟨rfl, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hAuxM : LetterChildAuxMatches (lhRunOutAuxDesc idx st ptAux) x pt := by
    dsimp only [LetterChildAuxMatches, lhRunOutAuxDesc, x, pt, lhChildCylPtrs,
      letterChildCylHandleIn, letterChildCylHandleSph, lhOutD, lhSpD, lhRcD, lhRfA, lhRfR]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hparts : LetterChildCylParts x :=
    ⟨rfl, rfl, rfl, rfl, hrev, rfl, hGv, hwords, lhSpD_D_length, lhSpD_lvΓ_length,
      hcoreV.symm, hcoreE.symm, hvout.symm, heout.symm, hcut.symm, hjoin.symm⟩
  have hok : LetterChildCylSphOk w x.sp x.chTab pt.pPorts pt.pFace pt.pPF pt.pPO pt.pVF pt.pVO
      pt.pEF pt.pEO pt.pFA pt.pFB pt.pCh pt.pDvF pt.pDvO pt.pDeF pt.pDeO pt.pGfF pt.pGfO :=
    ⟨hFA, hFB, hch10, hagree, hfOp, hfFace, hfPF, hfPO, hfVF, hfVO, hfEF, hfEO, hfFA, hfFB, hfCh,
      hfDvF, hfDvO, hfDeF, hfDeO, hfGfF, hfGfO⟩
  have hfits : LetterChildCylFits w x pt.cylP pt.gapP pt.pCoreV pt.pCoreE pt.pVout pt.pEout
      pt.pCut pt.pJoin hpCyl :=
    ⟨hfCyl, hfGap, by rw [hcoreV, Lemma107PlanarInput.setMask_length] at hfCV; exact hfCV,
      by rw [hcoreE, Lemma107PlanarInput.setMask_length] at hfCE; exact hfCE, hfVo, hfEo, hfCut,
      hfJoin, lt_of_le_of_lt (Nat.le_add_right _ rem) hfH, hw10⟩
  exact letterChildCylWrap_se_of_tabs hchild x pt ptSp.pDesc ptAux.pDesc hpCyl _ rem _
    (ptSp.desc idx (lhSpD idx st)) (lhRunOutAuxDesc idx st ptAux)
    (lhRunInputTabs idx ptIn)
    (lhRunSphereTabs idx (letterHandleCropDet idx) (lhRcD idx st) (lhRfA idx) (lhRfR idx st) ptSp)
    (lhRunOutAuxTabs idx st ptAux)
    (letterChildCylHandleFrame idx st ptIn ptSp ptAux)
    rfl (letterChildCylHandle_tabs_split idx st ptIn ptSp ptAux (lhData G) hs' hP hgap hA)
    hD hAuxM hfSD hfAuxD hparts hok hfits (letterChildCylHandle_cost_le _ _ _) _
    fun pCyl regs hlo hhi => by
      have hout : x.out = (letterHandleDet idx st).cyl' := hcyl.symm
      rw [hout] at hhi ⊢
      refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.le_iSup_of hpCyl
        (Assn.le_iSup_of pCyl le_rfl)) le_rfl)
      simp only [mul_assoc]
      exact Assn.le_pure_mul ⟨trivial, hlo, hhi, le_rfl⟩ le_rfl

end

end MinorDecomp
