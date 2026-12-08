/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterChildWrap
public import MinorDecomp.Nest.BandAlgoLetterCrossRunTabs2
public import MinorDecomp.Nest.BandAlgoLetterCrossCert
public import MinorDecomp.Nest.BandAlgoLetterCrossCertSphereUnpack
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# The child cylinder call of the crosscap program (`letterChildCylCross`)

Call 29 of the crosscap program writes the child cylinder `(letterCrossDet idx st).cyl'`. It is an
instantiation of the shared child-cylinder wrapper `letterChildCylWrap`
(`Nest/BandAlgoLetterChildWrap.lean`) at the crosscap sphere-descriptor offsets `lcChildOffsets`
(75 words for stage (d) and 7 words for stage (f)).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall

@[expose] public section

/-- Sphere-descriptor slot offsets for call 29 of the crosscap program (`75`-word Stage (d)
descriptor). -/
def lcChildOffsets : LetterChildOffsets where
  descLen := 75
  nF := 67; fOpen := 43; fOut := 44; nc := 68
  pT0 := 14; pT1 := 15; pT2 := 16; pLb := 17
  pFace := 20; pPF := 22; pPO := 23; pVF := 24; pVO := 25; pEF := 26; pEO := 27
  pFA := 28; pFB := 29; pCh := 30
  pDvF := 31; pDvO := 32; pDeF := 33; pDeO := 34; pGfF := 35; pGfO := 36
  pCoreV := 40; pCoreE := 41

/-- **Call 29 of the crosscap program:** instantiates `letterChildCylWrap` at `lcChildOffsets`. -/
abbrev letterChildCylCross (childP : ℕ) : Stmt :=
  letterChildCylWrap lcChildOffsets childP

/-- The time of call 29: `lcRunChildCylCost` of the lengths of the cylinder words, of the sphere
words and of the `idx.n` gap radial paths. -/
noncomputable def letterChildCylCrossCost
    (x : Lemma107Idx × LetterCrossStripOut × LcRunInputPtrs × LcRunSpherePtrs × LcRunOutAuxPtrs ×
      ℕ) : ℕ :=
  lcRunChildCylCost x.1.n x.1.cylEnc.length
    (lpSphereWords (lcSphRec x.1.n (letterCrossStage4 x.1 x.2.1)
      (letterCrossStage6 x.1 x.2.1).opening)).length x.1.n

/-- The sphere record of the crosscap, with the fields that `letterChildCyl` reads written out
(it is `lcSphRec`, by `rfl`). -/
noncomputable abbrev letterChildCylCrossSph (idx : Lemma107Idx) (st : LetterCrossStripOut) :
    PlanarSphereDet :=
  ⟨(letterCrossStage4 idx st).A_sph, (letterCrossStage4 idx st).fOpen,
    (letterCrossStage4 idx st).fOut, (letterCrossStage6 idx st).opening,
    (letterCrossStage4 idx st).sphCells, (letterCrossStage4 idx st).sphFaceAs,
    (letterCrossStage4 idx st).sphFaceBs, (letterCrossStage4 idx st).sphChord,
    (letterCrossStage4 idx st).D, (letterCrossStage4 idx st).Γ,
    (letterCrossStage4 idx st).insideV, (letterCrossStage4 idx st).insideE,
    (letterCrossStage4 idx st).coreVTop, (letterCrossStage4 idx st).coreETop,
    (lcSphRec idx.n (letterCrossStage4 idx st) (letterCrossStage6 idx st).opening).topList⟩

/-- **The input of `letterChildCyl` for the crosscap**: the band data `d` of the certificate at
level `0`, with no extra deletions and every vertex sent to the opening `0`; the sphere record
`letterChildCylCrossSph`; the chord table of stage (d); the masks of the top core of stage (d);
the outstanding masks, cuts and joins of stage (f). -/
noncomputable abbrev letterChildCylCrossIn (idx : Lemma107Idx) (st : LetterCrossStripOut)
    {hK : (BandKind.letter .crosscap).blocks * idx.r ≤ idx.K}
    (d : BandSphereData wallBandStepD idx.p idx.n idx.T idx.hR idx.arcChoice idx.hN idx.P idx.c
        (.letter .crosscap) idx.r (fun i => ⟨i.1, lt_of_lt_of_le i.2 hK⟩) idx.L [] []
        (fun _ => idx.n) (fun _ => idx.gap))
    (hs : 0 < idx.s) (hP : idx.T.IsRays idx.hR idx.arcChoice idx.hN hs idx.P)
    (hgap : StrictMono idx.gap)
    (hA : d.IsAssign 0 ∅ (fun _ => some ⟨0, Nat.one_pos⟩)) : LetterChildCylInput :=
  ⟨⟨wallBandStepD, idx.p, idx.n, idx.S, idx.R, idx.T, idx.hR, idx.arcChoice, idx.s, idx.C,
      idx.hN, idx.K, idx.P, idx.c, .letter .crosscap, idx.r,
      (fun i => ⟨i.1, lt_of_lt_of_le i.2 hK⟩), idx.L, [], [], fun _ => idx.n,
      fun _ => idx.gap, d, hs, hP, fun _ => hgap, 0, 3 * idx.n, Nat.zero_add _, ∅,
      fun _ => some ⟨0, Nat.one_pos⟩, hA, ⟨0, Nat.one_pos⟩⟩,
    letterChildCylCrossSph idx st, lcRunSphChordTab idx st, (letterCrossStage4 idx st).coreVTop,
    (letterCrossStage4 idx st).coreETop, (letterCrossStage6 idx st).voutMask,
    (letterCrossStage6 idx st).eoutMask, (letterCrossStage6 idx st).cut,
    (letterCrossStage6 idx st).join⟩

/-- The 29 table pointers passed to `letterChildCyl` by the crosscap wrapper. -/
def lcChildCylPtrs (ptIn : LcRunInputPtrs) (ptSp : LcRunSpherePtrs)
    (ptAux : LcRunOutAuxPtrs) : LetterChildCylPtrs :=
  ⟨ptIn.cylPtr, ptIn.gapPtr, ptSp.pSphT0, ptSp.pSphT1, ptSp.pSphT2, ptSp.pSphLb, ptAux.pOpening,
    ptSp.pSphFace, ptSp.pSphPF, ptSp.pSphPO, ptSp.pSphVF, ptSp.pSphVO, ptSp.pSphEF, ptSp.pSphEO,
    ptSp.pSphFA, ptSp.pSphFB, ptSp.pSphChord, ptSp.pDVFlat, ptSp.pDVOffs, ptSp.pDEFlat,
    ptSp.pDEOffs, ptSp.pGamFlat, ptSp.pGamOffs, ptSp.pCoreVTop, ptSp.pCoreETop, ptAux.pVout,
    ptAux.pEout, ptAux.pCut, ptAux.pJoin⟩

end

public section

/-- The 22 crosscap tables untouched by `letterChildCyl`, packed into a single frame assertion. -/
noncomputable def letterChildCylCrossFrame (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (ptIn : LcRunInputPtrs) (ptSp : LcRunSpherePtrs) (ptAux : LcRunOutAuxPtrs) : Assn :=
  Assn.list ptIn.linkPtr idx.linkEnc *
  Assn.list ptAux.pSel (letterCrossStage6 idx st).sel *
  (Assn.list ptSp.pXb (letterCrossStage4 idx st).Xb *
    Assn.list ptSp.pYb (letterCrossStage4 idx st).Yb *
    Assn.list ptSp.pInG1 (letterCrossStage4 idx st).inG1 *
    Assn.list ptSp.pInG2 (letterCrossStage4 idx st).inG2 *
    Assn.list ptSp.pOmC (letterCrossStage4 idx st).Ωc *
    Assn.list ptSp.pLam (letterCrossStage4 idx st).Λ *
    Assn.list ptSp.pW1Phi (letterCrossStage4 idx st).W1.Φ *
    Assn.list ptSp.pW1Nds (letterCrossStage4 idx st).W1.nds *
    Assn.list ptSp.pS1Phi (letterCrossStage4 idx st).S1.Φ *
    Assn.list ptSp.pS1Nds (letterCrossStage4 idx st).S1.nds *
    Assn.list ptSp.pW2Phi (letterCrossStage4 idx st).W2.Φ *
    Assn.list ptSp.pW2Nds (letterCrossStage4 idx st).W2.nds *
    Assn.list ptSp.pS2Phi (letterCrossStage4 idx st).S2.Φ *
    Assn.list ptSp.pS2Nds (letterCrossStage4 idx st).S2.nds) *
  (Assn.list ptSp.pSphNodeMask (lcNodeMaskDet (letterCrossStage4 idx st).A_sph idx.S.graph.n) *
    Assn.list ptSp.pSphEdgeCell
      (lcEdgeCellTabDet (letterCrossStage4 idx st).sphCells idx.S.graph.m)) *
  Assn.list ptSp.pSphNp ((letterCrossStage4 idx st).sphCells.map fun c => c.ports.length) *
  (Assn.list ptSp.pInVAll (letterCrossStage4 idx st).insideV.flatten *
    Assn.list ptSp.pInEAll (letterCrossStage4 idx st).insideE.flatten *
    Assn.list ptSp.pCoreEAll (letterCrossStage4 idx st).coreE.flatten)

attribute [local irreducible] letterCrossSphereDet letterCrossOutDet letterCrossCropDet
  letterCrossRectDet letterCrossRefineDet in
/-- Splitting the three crosscap table bundles into descriptors, `letterChildCylTables`, and the
untouched frame `letterChildCylCrossFrame`. -/
theorem letterChildCylCross_tabs_split (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (ptIn : LcRunInputPtrs) (ptSp : LcRunSpherePtrs) (ptAux : LcRunOutAuxPtrs)
    {hK : (BandKind.letter .crosscap).blocks * idx.r ≤ idx.K}
    (d : BandSphereData wallBandStepD idx.p idx.n idx.T idx.hR idx.arcChoice idx.hN idx.P idx.c
        (.letter .crosscap) idx.r (fun i => ⟨i.1, lt_of_lt_of_le i.2 hK⟩) idx.L [] []
        (fun _ => idx.n) (fun _ => idx.gap))
    (hs : 0 < idx.s) (hP : idx.T.IsRays idx.hR idx.arcChoice idx.hN hs idx.P)
    (hgap : StrictMono idx.gap)
    (hA : d.IsAssign 0 ∅ (fun _ => some ⟨0, Nat.one_pos⟩)) :
    lcRunInputTabs idx ptIn * lcRunSphereTabs idx st ptSp * lcRunOutAuxTabs idx st ptAux =
      Assn.list ptSp.pDesc (lcRunSphereDesc idx st ptSp) *
      Assn.list ptAux.pDesc (lcRunOutAuxDesc idx st ptAux) *
      letterChildCylTables (letterChildCylCrossIn (hK := hK) idx st d hs hP hgap hA)
        (lcChildCylPtrs ptIn ptSp ptAux) *
      letterChildCylCrossFrame idx st ptIn ptSp ptAux := by
  dsimp only [lcRunInputTabs, lcRunSphereTabs, lcRunOutAuxTabs, letterChildCylTables,
    letterChildCylCrossFrame, lcChildCylPtrs, letterChildCylCrossIn, letterChildCylCrossSph,
    letterCrossStage4, letterCrossStage6, Lemma107Idx.cylEnc, LetterChildCylInput.cylEnc]
  generalize lcRunSphChordTab idx st = chTab
  generalize letterCrossSphereDet _ _ _ _ = sp
  generalize letterCrossOutDet _ _ _ _ = out
  ac_rfl

/-- The level cycles and the traces of stage (d) are `3 * idx.n + 2`. The count of the cycles is
the one of the certificate of stage (d) (`letterCrossCycles_cert`); the traces are one per cycle
(`letterCrossSphereDet_layers_unpack`). -/
theorem letterChildCylCross_D_length (idx : Lemma107Idx) (hℓ : idx.ℓ = .crosscap)
    (hpre : Lemma107Pre wallBandStepD idx)
    {hn : 10 ≤ idx.n} {hs : 0 < idx.s}
    {hc_room : idx.c + wallBandStepD idx.p * idx.n < idx.s}
    {hK : (BandKind.letter .crosscap).blocks * idx.r ≤ idx.K}
    (cc : LetterCrossCropCert idx hn hs hc_room hK) (st : LetterCrossStripOut)
    (hValid : LetterCrossStripValid idx hn hs hc_room hK cc st) :
    (letterCrossStage4 idx st).D.length = 3 * idx.n + 2 ∧
      (letterCrossStage4 idx st).Γ.length = 3 * idx.n + 2 := by
  obtain ⟨sc⟩ := letterCrossStrip_cert idx hn hs hc_room hK cc st hValid
  obtain ⟨rc⟩ := letterCrossRect_cert idx hℓ hpre hn hs hc_room hK cc st hValid sc
  obtain ⟨rfc⟩ := letterCrossRefine_cert idx hℓ hpre hn hs hc_room hK cc st sc rc
  have hD := (letterCrossCycles_cert idx hn hs hc_room hK cc st sc rc rfc).hD_len
  refine ⟨hD, ?_⟩
  have hΓ := (letterCrossSphereDet_layers_unpack idx (letterCrossCropDet idx)
    (letterCrossRectDet idx (letterCrossCropDet idx) st)
    (letterCrossRefineDet (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st))).1
  rw [hΓ, List.length_map]
  with_reducible exact hD

/-- The time of the call is the time of `letterChildCyl` and `5000` steps more. -/
theorem letterChildCylCross_cost_le (n cl sl : ℕ) :
    letterChildCylCost n cl sl n + 5000 ≤ lcRunChildCylCost n cl sl n := by
  unfold letterChildCylCost lcRunChildCylCost
  have hK : 0 < (n + 1) * (cl + sl + n + 1) := Nat.mul_pos (by wr_omega) (by wr_omega)
  rw [Nat.mul_assoc, Nat.mul_assoc]
  wr_omega

attribute [local irreducible] letterCrossSphereDet letterCrossOutDet letterCrossCropDet
  letterCrossRectDet letterCrossRefineDet in
/-- **`letterChildCylCross` meets `lcRunChildCylSpec`**, when `letterChildCyl` meets its spec.
Delegates symbolic execution entirely to `letterChildCylWrap_se_of_tabs`. -/
theorem letterChildCylCross_meets {w : ℕ} {p : Program} {fn childP : ℕ}
    (hp : p.procs[fn]? = some (letterChildCylCross childP))
    (hchild : Meets w p childP ((letterChildCylSpec w).withCost fun x _ =>
      letterChildCylCost x.s.n x.cylEnc.length (lpSphereWords x.sp).length x.s.n)) :
    Meets w p fn ((lcRunChildCylSpec w).withCost fun x _ => letterChildCylCrossCost x) := by
  sep_enter ⟨idx, st, ptIn, ptSp, ptAux, rem⟩ with hpre hℓ hvs hchok hfIn hfSp hfAux hfH hw10
  obtain ⟨hn, hs, hc_room, hK, cc, hValid⟩ := hvs
  obtain ⟨d, hA, hwords, hvout, heout, hcoreV, hcoreE, hcut, hjoin, hrev, hcyl⟩ :=
    letterCrossDet_childParts idx hℓ hpre cc st hValid
  obtain ⟨hDl, hΓl⟩ := letterChildCylCross_D_length idx hℓ hpre cc st hValid
  obtain ⟨_, _, hSv, _, _, hs', _, hP, _, _, _, _, hgap, _⟩ := hpre
  obtain ⟨hGv, -⟩ := hSv
  obtain ⟨hfCyl, -, hfGap⟩ := hfIn
  obtain ⟨hFA, hFB, hch10, hagree⟩ := hchok
  obtain ⟨hfSD, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hfFace, -, hfPF, hfPO,
    hfVF, hfVO, hfEF, hfEO, hfFA, hfFB, hfCh, hfDvF, hfDvO, hfDeF, hfDeO, hfGfF, hfGfO, -, -, -,
    hfCV, hfCE⟩ := hfSp
  obtain ⟨hfAuxD, hfOp, hfVo, hfEo, hfCut, hfJoin, -⟩ := hfAux
  let x := letterChildCylCrossIn (hK := hK) idx st d hs' hP hgap hA
  let pt := lcChildCylPtrs ptIn ptSp ptAux
  have hD : lcChildOffsets.Matches (lcRunSphereDesc idx st ptSp) x pt := by
    dsimp only [LetterChildOffsets.Matches, lcChildOffsets, lcRunSphereDesc, x, pt,
      lcChildCylPtrs, letterChildCylCrossIn, letterChildCylCrossSph, letterCrossStage4]
    generalize letterCrossSphereDet idx (letterCrossCropDet idx)
      (letterCrossRectDet idx (letterCrossCropDet idx) st)
      (letterCrossRefineDet (letterCrossCropDet idx)
        (letterCrossRectDet idx (letterCrossCropDet idx) st)) = sp
    exact ⟨rfl, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hAuxM : LetterChildAuxMatches (lcRunOutAuxDesc idx st ptAux) x pt := by
    dsimp only [LetterChildAuxMatches, lcRunOutAuxDesc, x, pt, lcChildCylPtrs,
      letterChildCylCrossIn, letterChildCylCrossSph, letterCrossStage6]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hparts : LetterChildCylParts x :=
    ⟨rfl, rfl, rfl, rfl, hrev, rfl, hGv, hwords, hDl, hΓl, hcoreV, hcoreE, hvout, heout, hcut,
      hjoin⟩
  have hok : LetterChildCylSphOk w x.sp x.chTab pt.pPorts pt.pFace pt.pPF pt.pPO pt.pVF pt.pVO
      pt.pEF pt.pEO pt.pFA pt.pFB pt.pCh pt.pDvF pt.pDvO pt.pDeF pt.pDeO pt.pGfF pt.pGfO :=
    ⟨hFA, hFB, hch10, hagree, hfOp, hfFace, hfPF, hfPO, hfVF, hfVO, hfEF, hfEO, hfFA, hfFB, hfCh,
      hfDvF, by rw [← hDl] at hfDvO; exact hfDvO, hfDeF, by rw [← hDl] at hfDeO; exact hfDeO,
      hfGfF, by rw [← hΓl] at hfGfO; exact hfGfO⟩
  have hfits : LetterChildCylFits w x pt.cylP pt.gapP pt.pCoreV pt.pCoreE pt.pVout pt.pEout
      pt.pCut pt.pJoin hpCyl :=
    ⟨hfCyl, hfGap, hfCV, hfCE, hfVo, hfEo, hfCut, hfJoin,
      lt_of_le_of_lt (Nat.le_add_right _ rem) hfH, hw10⟩
  exact letterChildCylWrap_se_of_tabs hchild x pt ptSp.pDesc ptAux.pDesc hpCyl _ rem _
    (lcRunSphereDesc idx st ptSp) (lcRunOutAuxDesc idx st ptAux)
    (lcRunInputTabs idx ptIn) (lcRunSphereTabs idx st ptSp) (lcRunOutAuxTabs idx st ptAux)
    (letterChildCylCrossFrame idx st ptIn ptSp ptAux)
    rfl (letterChildCylCross_tabs_split idx st ptIn ptSp ptAux d hs' hP hgap hA)
    hD hAuxM hfSD hfAuxD hparts hok hfits (letterChildCylCross_cost_le _ _ _) _
    fun pCyl regs hlo hhi => by
      have hout : x.out = (letterCrossDet idx st).cyl' := (hcyl hP).symm
      rw [hout] at hhi ⊢
      refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.le_iSup_of hpCyl
        (Assn.le_iSup_of pCyl le_rfl)) le_rfl)
      simp only [mul_assoc]
      exact Assn.le_pure_mul ⟨trivial, hlo, hhi, le_rfl⟩ le_rfl

end

end MinorDecomp
