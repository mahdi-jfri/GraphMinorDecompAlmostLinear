/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterChildEntry
public import MinorDecomp.Nest.BandAlgoLetterChildEntryHSpec
public import MinorDecomp.Nest.BandAlgoLetterHandleCertChild
import MinorDecomp.Nest.BandAlgoLetterHandleCertifies
import MinorDecomp.Nest.Lemma108SepMask
import WordRAM.Sep.Tactic
import WordRAM.Syntax

/-!
# The child cylinder call of the handle program (`letterChildCylHandle`)

Call 31 of the handle program writes the child cylinder `(letterHandleDet idx st).cyl'`. It gets
its tables through two descriptors: the `66` words of stage (d) (the sphere; scalars in slots
`0`–`22`, pointers in slots `23`–`65`) and the `7` words of the tables of stage (f).

`letterChildCylHandle` reads from them the pointers and sizes that `letterChildCyl` takes and
calls it. `letterChildCylHandle_meets` shows that it meets `lhRunChildCylSpec`. The band data and
the facts that link the tables to it come from the certificate of the handle
(`letterHandleDet_childParts`, `letterHandleDet_cyl`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall

@[expose] public section

/-- **Call 31 of the handle program.** It reads the sphere tables from the descriptor at `pSD`
(slots `12`–`15`, `35`–`38`, `41`, `43`–`51`, `53`–`58`, `62`, `63`) and the tables of stage (f)
from the descriptor at `pAux` (slots `0`–`4`, `6`), and calls `letterChildCyl`. -/
wram_def letterChildCylHandle (childP : ℕ) (n, cylP, gapP, pSD, pAux, hpCyl) {
  nF := mem[pSD + 12]
  fOpen := mem[pSD + 13]
  fOut := mem[pSD + 14]
  nc := mem[pSD + 15]
  pT0 := mem[pSD + 35]
  pT1 := mem[pSD + 36]
  pT2 := mem[pSD + 37]
  pLb := mem[pSD + 38]
  pFace := mem[pSD + 41]
  pPF := mem[pSD + 43]
  pPO := mem[pSD + 44]
  pVF := mem[pSD + 45]
  pVO := mem[pSD + 46]
  pEF := mem[pSD + 47]
  pEO := mem[pSD + 48]
  pFA := mem[pSD + 49]
  pFB := mem[pSD + 50]
  pCh := mem[pSD + 51]
  pDvF := mem[pSD + 53]
  pDvO := mem[pSD + 54]
  pDeF := mem[pSD + 55]
  pDeO := mem[pSD + 56]
  pGfF := mem[pSD + 57]
  pGfO := mem[pSD + 58]
  pCoreV := mem[pSD + 62]
  pCoreE := mem[pSD + 63]
  pPorts := mem[pAux + 0]
  pVout := mem[pAux + 1]
  pEout := mem[pAux + 2]
  pCut := mem[pAux + 3]
  pJoin := mem[pAux + 4]
  nPorts := mem[pAux + 6]
  r := childP(n, cylP, gapP, pT0, pT1, pT2, pLb, nF, pPorts, nPorts, pFace, pPF, pPO, pVF, pVO,
    pEF, pEO, pFA, pFB, pCh, nc, fOpen, fOut, pDvF, pDvO, pDeF, pDeO, pGfF, pGfO, pCoreV, pCoreE,
    pVout, pEout, pCut, pJoin, hpCyl)
  return r
}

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

end

public section

/-! ## The tables of the run, atom by atom -/

/-- The input tables of the run, with the cylinder and the gap words written out. -/
theorem letterChildCylHandle_inTabs (idx : Lemma107Idx) (pt : LhRunInputPtrs) :
    lhRunInputTabs idx pt =
      Assn.list pt.cylPtr (encodeCylinder idx.T idx.hR idx.arcChoice idx.hN idx.P) *
      Assn.list pt.linkPtr idx.linkEnc *
      Assn.list pt.gapPtr (List.ofFn fun k => (idx.gap k).1) := rfl

/-- The tables of stage (f) after the descriptor, one by one. -/
@[expose] noncomputable def letterChildCylHandleAuxRest (idx : Lemma107Idx)
    (st : LetterHandleStripOut) (pt : LhRunOutAuxPtrs) : Assn :=
  Assn.list pt.pOpening (lhOutD idx st).opening *
    Assn.list pt.pVout (lhOutD idx st).voutMask *
    Assn.list pt.pEout (lhOutD idx st).eoutMask *
    Assn.list pt.pCut (lhOutD idx st).cut *
    Assn.list pt.pJoin (lhOutD idx st).join *
    Assn.list pt.pSel (lhOutD idx st).sel

/-- The tables of stage (f) that call 31 reads: the descriptor, then the others. -/
theorem letterChildCylHandle_auxTabs (idx : Lemma107Idx) (st : LetterHandleStripOut)
    (pt : LhRunOutAuxPtrs) :
    lhRunOutAuxTabs idx st pt =
      Assn.list pt.pDesc (lhRunOutAuxDesc idx st pt) * letterChildCylHandleAuxRest idx st pt := by
  simp only [lhRunOutAuxTabs, letterChildCylHandleAuxRest, mul_assoc]

/-- The tables of stage (f) after the descriptor, written out. -/
theorem letterChildCylHandle_auxRest_eq (idx : Lemma107Idx) (st : LetterHandleStripOut)
    (pt : LhRunOutAuxPtrs) :
    letterChildCylHandleAuxRest idx st pt =
      Assn.list pt.pOpening (lhOutD idx st).opening *
      Assn.list pt.pVout (lhOutD idx st).voutMask *
      Assn.list pt.pEout (lhOutD idx st).eoutMask *
      Assn.list pt.pCut (lhOutD idx st).cut *
      Assn.list pt.pJoin (lhOutD idx st).join *
      Assn.list pt.pSel (lhOutD idx st).sel := rfl

/-- The tables of stage (d) after the descriptor, one by one (the chord pieces stay as
`lhRunChordTabs`). -/
@[expose] noncomputable def letterChildCylHandleSphRest (idx : Lemma107Idx)
    (st : LetterHandleStripOut) (pt : LhRunSpherePtrs) : Assn :=
  Assn.list pt.pChDesc (pt.chDesc (lhSpD idx st)) *
    Assn.list pt.pXbA ((lhSpD idx st).Xb 0) * Assn.list pt.pYbA ((lhSpD idx st).Yb 0) *
    Assn.list pt.pLamA ((lhSpD idx st).Λ 0) *
    Assn.list pt.pXbB ((lhSpD idx st).Xb 1) * Assn.list pt.pYbB ((lhSpD idx st).Yb 1) *
    Assn.list pt.pLamB ((lhSpD idx st).Λ 1) *
    Assn.list pt.pOmC (lhSpD idx st).Ωc *
    Assn.list pt.pInG1 (lhSpD idx st).inG1 * Assn.list pt.pInG2 (lhSpD idx st).inG2 *
    Assn.list pt.pInG3 (lhSpD idx st).inG3 * Assn.list pt.pInG4 (lhSpD idx st).inG4 *
    lhRunChordTabs (lhSpD idx st).W1 pt.w1 * lhRunChordTabs (lhSpD idx st).W2 pt.w2 *
    lhRunChordTabs (lhSpD idx st).W3 pt.w3 * lhRunChordTabs (lhSpD idx st).W4 pt.w4 *
    lhRunChordTabs ((lhSpD idx st).S1 0) pt.sA1 * lhRunChordTabs ((lhSpD idx st).S2 0) pt.sA2 *
    lhRunChordTabs ((lhSpD idx st).S1 1) pt.sB1 * lhRunChordTabs ((lhSpD idx st).S2 1) pt.sB2 *
    Assn.list pt.pSphT0 (mapT0Table (lhSpD idx st).A_sph.toMap) *
    Assn.list pt.pSphT1 (mapT1Table (lhSpD idx st).A_sph.toMap) *
    Assn.list pt.pSphT2 (mapT2Table (lhSpD idx st).A_sph.toMap) *
    Assn.list pt.pSphLb (nodeMapLabEnc (lhSpD idx st).A_sph) *
    Assn.list pt.pSphLabTab (nodeMapLabTable (lhSpD idx st).A_sph) *
    Assn.list pt.pSphIsNode (lcNodeMaskDet (lhSpD idx st).A_sph idx.S.graph.n) *
    Assn.list pt.pSCFace ((lhSpD idx st).sphCells.map Cell.face) *
    Assn.list pt.pSCNp ((lhSpD idx st).sphCells.map fun c => c.ports.length) *
    Assn.list pt.pSCPF ((lhSpD idx st).sphCells.map Cell.ports).flatten *
    Assn.list pt.pSCPO (csrListOffs ((lhSpD idx st).sphCells.map Cell.ports)) *
    Assn.list pt.pSCVF ((lhSpD idx st).sphCells.map Cell.verts).flatten *
    Assn.list pt.pSCVO (csrListOffs ((lhSpD idx st).sphCells.map Cell.verts)) *
    Assn.list pt.pSCEF ((lhSpD idx st).sphCells.map Cell.edges).flatten *
    Assn.list pt.pSCEO (csrListOffs ((lhSpD idx st).sphCells.map Cell.edges)) *
    Assn.list pt.pSCFA (lhSpD idx st).sphFaceAs * Assn.list pt.pSCFB (lhSpD idx st).sphFaceBs *
    Assn.list pt.pSCCh (lhRunSphChordTab (letterHandleCropDet idx) (lhRcD idx st) (lhRfA idx)
      (lhRfR idx st) (lhSpD idx st)) *
    Assn.list pt.pSphEdgeCell (lcEdgeCellTabDet (lhSpD idx st).sphCells idx.S.graph.m) *
    Assn.list pt.pDVFlat ((lhSpD idx st).D.map Cycle.verts).flatten *
    Assn.list pt.pDVOffs (csrListOffs ((lhSpD idx st).D.map Cycle.verts)) *
    Assn.list pt.pDEFlat ((lhSpD idx st).D.map Cycle.edges).flatten *
    Assn.list pt.pDEOffs (csrListOffs ((lhSpD idx st).D.map Cycle.edges)) *
    Assn.list pt.pGamFlat (lhSpD idx st).lv.Γ.flatten *
    Assn.list pt.pGamOffs (csrListOffs (lhSpD idx st).lv.Γ) *
    Assn.list pt.pInV (lhSpD idx st).lv.insideV.flatten *
    Assn.list pt.pInE (lhSpD idx st).lv.insideE.flatten *
    Assn.list pt.pCoreE (lhSpD idx st).lv.coreE.flatten *
    Assn.list pt.pCoreVTop (lhSpD idx st).lv.coreVTop *
    Assn.list pt.pCoreETop (lhSpD idx st).lv.coreETop *
    Assn.list pt.pGamTop ((lhSpD idx st).lv.Γ.getD (3 * idx.n + 1) []) *
    Assn.list pt.pDTopV ((lhSpD idx st).D.getD (3 * idx.n + 1) ⟨[], []⟩).verts

/-- The tables of stage (d): the descriptor, then the others (`letterChildCylHandleSphRest`). The
descriptor comes first, so that the reads of the descriptor find it at once. -/
theorem letterChildCylHandle_sphTabs (idx : Lemma107Idx) (st : LetterHandleStripOut)
    (pt : LhRunSpherePtrs) :
    lhRunSphereTabs idx (letterHandleCropDet idx) (lhRcD idx st) (lhRfA idx) (lhRfR idx st) pt =
      Assn.list pt.pDesc (pt.desc idx (lhSpD idx st)) * letterChildCylHandleSphRest idx st pt := by
  simp only [lhRunSphereTabs, letterChildCylHandleSphRest, mul_assoc]

/-- The tables of stage (d) after the descriptor, written out. -/
theorem letterChildCylHandle_sphRest_eq (idx : Lemma107Idx) (st : LetterHandleStripOut)
    (pt : LhRunSpherePtrs) :
    letterChildCylHandleSphRest idx st pt =
      Assn.list pt.pChDesc (pt.chDesc (lhSpD idx st)) *
      Assn.list pt.pXbA ((lhSpD idx st).Xb 0) * Assn.list pt.pYbA ((lhSpD idx st).Yb 0) *
      Assn.list pt.pLamA ((lhSpD idx st).Λ 0) *
      Assn.list pt.pXbB ((lhSpD idx st).Xb 1) * Assn.list pt.pYbB ((lhSpD idx st).Yb 1) *
      Assn.list pt.pLamB ((lhSpD idx st).Λ 1) *
      Assn.list pt.pOmC (lhSpD idx st).Ωc *
      Assn.list pt.pInG1 (lhSpD idx st).inG1 * Assn.list pt.pInG2 (lhSpD idx st).inG2 *
      Assn.list pt.pInG3 (lhSpD idx st).inG3 * Assn.list pt.pInG4 (lhSpD idx st).inG4 *
      lhRunChordTabs (lhSpD idx st).W1 pt.w1 * lhRunChordTabs (lhSpD idx st).W2 pt.w2 *
      lhRunChordTabs (lhSpD idx st).W3 pt.w3 * lhRunChordTabs (lhSpD idx st).W4 pt.w4 *
      lhRunChordTabs ((lhSpD idx st).S1 0) pt.sA1 * lhRunChordTabs ((lhSpD idx st).S2 0) pt.sA2 *
      lhRunChordTabs ((lhSpD idx st).S1 1) pt.sB1 * lhRunChordTabs ((lhSpD idx st).S2 1) pt.sB2 *
      Assn.list pt.pSphT0 (mapT0Table (lhSpD idx st).A_sph.toMap) *
      Assn.list pt.pSphT1 (mapT1Table (lhSpD idx st).A_sph.toMap) *
      Assn.list pt.pSphT2 (mapT2Table (lhSpD idx st).A_sph.toMap) *
      Assn.list pt.pSphLb (nodeMapLabEnc (lhSpD idx st).A_sph) *
      Assn.list pt.pSphLabTab (nodeMapLabTable (lhSpD idx st).A_sph) *
      Assn.list pt.pSphIsNode (lcNodeMaskDet (lhSpD idx st).A_sph idx.S.graph.n) *
      Assn.list pt.pSCFace ((lhSpD idx st).sphCells.map Cell.face) *
      Assn.list pt.pSCNp ((lhSpD idx st).sphCells.map fun c => c.ports.length) *
      Assn.list pt.pSCPF ((lhSpD idx st).sphCells.map Cell.ports).flatten *
      Assn.list pt.pSCPO (csrListOffs ((lhSpD idx st).sphCells.map Cell.ports)) *
      Assn.list pt.pSCVF ((lhSpD idx st).sphCells.map Cell.verts).flatten *
      Assn.list pt.pSCVO (csrListOffs ((lhSpD idx st).sphCells.map Cell.verts)) *
      Assn.list pt.pSCEF ((lhSpD idx st).sphCells.map Cell.edges).flatten *
      Assn.list pt.pSCEO (csrListOffs ((lhSpD idx st).sphCells.map Cell.edges)) *
      Assn.list pt.pSCFA (lhSpD idx st).sphFaceAs * Assn.list pt.pSCFB (lhSpD idx st).sphFaceBs *
      Assn.list pt.pSCCh (lhRunSphChordTab (letterHandleCropDet idx) (lhRcD idx st) (lhRfA idx)
        (lhRfR idx st) (lhSpD idx st)) *
      Assn.list pt.pSphEdgeCell (lcEdgeCellTabDet (lhSpD idx st).sphCells idx.S.graph.m) *
      Assn.list pt.pDVFlat ((lhSpD idx st).D.map Cycle.verts).flatten *
      Assn.list pt.pDVOffs (csrListOffs ((lhSpD idx st).D.map Cycle.verts)) *
      Assn.list pt.pDEFlat ((lhSpD idx st).D.map Cycle.edges).flatten *
      Assn.list pt.pDEOffs (csrListOffs ((lhSpD idx st).D.map Cycle.edges)) *
      Assn.list pt.pGamFlat (lhSpD idx st).lv.Γ.flatten *
      Assn.list pt.pGamOffs (csrListOffs (lhSpD idx st).lv.Γ) *
      Assn.list pt.pInV (lhSpD idx st).lv.insideV.flatten *
      Assn.list pt.pInE (lhSpD idx st).lv.insideE.flatten *
      Assn.list pt.pCoreE (lhSpD idx st).lv.coreE.flatten *
      Assn.list pt.pCoreVTop (lhSpD idx st).lv.coreVTop *
      Assn.list pt.pCoreETop (lhSpD idx st).lv.coreETop *
      Assn.list pt.pGamTop ((lhSpD idx st).lv.Γ.getD (3 * idx.n + 1) []) *
      Assn.list pt.pDTopV ((lhSpD idx st).D.getD (3 * idx.n + 1) ⟨[], []⟩).verts := rfl

/-- The sizes in slots `12`–`15` of the descriptor of stage (d). -/
theorem letterChildCylHandle_desc_sizes (pt : LhRunSpherePtrs) (idx : Lemma107Idx)
    (sp : LetterHandleSphereDet) :
    (∀ h, (pt.desc idx sp)[12]'h = sp.A_sph.F) ∧ (∀ h, (pt.desc idx sp)[13]'h = sp.fOpen) ∧
    (∀ h, (pt.desc idx sp)[14]'h = sp.fOut) ∧
    (∀ h, (pt.desc idx sp)[15]'h = sp.sphCells.length) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- The size in slot `6` of the descriptor of stage (f). -/
theorem letterChildCylHandle_auxDesc_size (idx : Lemma107Idx) (st : LetterHandleStripOut)
    (pt : LhRunOutAuxPtrs) (h : 6 < (lhRunOutAuxDesc idx st pt).length) :
    (lhRunOutAuxDesc idx st pt)[6]'h = (lhOutD idx st).opening.length := by
  simp only [lhRunOutAuxDesc, List.getElem_cons_succ, List.getElem_cons_zero]

/-- The time of the call is the time of `letterChildCyl` and `5000` steps more. -/
theorem letterChildCylHandle_cost_le (n cl sl : ℕ) :
    letterChildCylCost n cl sl n + 5000 ≤ lhRunChildCylCost n cl sl n := by
  unfold letterChildCylCost lhRunChildCylCost
  have hK : 0 < (n + 1) * (cl + sl + n + 1) := Nat.mul_pos (by wr_omega) (by wr_omega)
  rw [Nat.mul_assoc, Nat.mul_assoc]
  wr_omega

/-! ## The proof -/

set_option maxHeartbeats 2000000 in
attribute [local irreducible] letterHandleCropDet letterHandleRectDet letterRefineDet
  letterHandleSphereDet letterHandleOutDet in
/-- **`letterChildCylHandle` meets `lhRunChildCylSpec`**, when `letterChildCyl` meets its spec.
The band data `lhData G` comes from the certificate of the handle, as in
`letterHandleDet_certifies`; the facts of `LetterChildCylParts` are those of
`letterHandleDet_childParts`, and the child words are `cyl'` by `letterHandleDet_cyl`. -/
theorem letterChildCylHandle_meets {w : ℕ} {p : Program} {fn childP : ℕ}
    (hp : p.procs[fn]? = some (letterChildCylHandle childP))
    (hchild : Meets w p childP ((letterChildCylSpec w).withCost fun x _ =>
      letterChildCylCost x.s.n x.cylEnc.length (lpSphereWords x.sp).length x.s.n)) :
    Meets w p fn ((lhRunChildCylSpec w).withCost fun x _ => letterChildCylHandleCost x) := by
  sep_enter ⟨idx, st, ptIn, ptSp, ptAux, rem⟩ with hpre hℓ hst hchok hfIn hfSp hfAux hfH hw10
  -- The band data of the certificate, as in `letterHandleDet_certifies`.
  obtain ⟨H, cc, M_CI0, rem0, hhyp⟩ := hst
  obtain ⟨run, hrun⟩ := letterHandleRun_of_hit cc hhyp
  obtain ⟨pc⟩ := lhPasteCert_nonempty hrun
  obtain ⟨G, hG, -, -⟩ := lhGivenW_exists pc
  have hA := lhData_isAssign G
  obtain ⟨hwords, hvout, heout, hcoreV, hcoreE, hcut, hjoin, hrev⟩ :=
    letterHandleDet_childParts G pc hG
  have hcyl := letterHandleDet_cyl G pc hG hA
  obtain ⟨_, _, hSv, _, _, hs', _, hP, _, _, _, _, hgap, _⟩ := hpre
  sep_apply (letterChildCylHandle_inTabs idx ptIn)
  sep_apply (letterChildCylHandle_sphTabs idx st ptSp)
  sep_apply (letterChildCylHandle_auxTabs idx st ptAux)
  have hdl : (ptSp.desc idx (lhSpD idx st)).length = 66 := rfl
  have hal : (lhRunOutAuxDesc idx st ptAux).length = 7 := rfl
  iterate 32 sep_step
  sep_apply (letterChildCylHandle_sphRest_eq idx st ptSp)
  sep_apply (letterChildCylHandle_auxRest_eq idx st ptAux)
  -- The values read from the descriptors.
  obtain rfl : nF = (lhSpD idx st).A_sph.F :=
    hnF.trans ((letterChildCylHandle_desc_sizes ptSp idx (lhSpD idx st)).1 _)
  obtain rfl : fOpen = (lhSpD idx st).fOpen :=
    hfOpen.trans ((letterChildCylHandle_desc_sizes ptSp idx (lhSpD idx st)).2.1 _)
  obtain rfl : fOut = (lhSpD idx st).fOut :=
    hfOut.trans ((letterChildCylHandle_desc_sizes ptSp idx (lhSpD idx st)).2.2.1 _)
  obtain rfl : nc = (lhSpD idx st).sphCells.length :=
    hnc.trans ((letterChildCylHandle_desc_sizes ptSp idx (lhSpD idx st)).2.2.2 _)
  obtain rfl : pT0 = ptSp.pSphT0 := by assumption
  obtain rfl : pT1 = ptSp.pSphT1 := by assumption
  obtain rfl : pT2 = ptSp.pSphT2 := by assumption
  obtain rfl : pLb = ptSp.pSphLb := by assumption
  obtain rfl : pFace = ptSp.pSCFace := by assumption
  obtain rfl : pPF = ptSp.pSCPF := by assumption
  obtain rfl : pPO = ptSp.pSCPO := by assumption
  obtain rfl : pVF = ptSp.pSCVF := by assumption
  obtain rfl : pVO = ptSp.pSCVO := by assumption
  obtain rfl : pEF = ptSp.pSCEF := by assumption
  obtain rfl : pEO = ptSp.pSCEO := by assumption
  obtain rfl : pFA = ptSp.pSCFA := by assumption
  obtain rfl : pFB = ptSp.pSCFB := by assumption
  obtain rfl : pCh = ptSp.pSCCh := by assumption
  obtain rfl : pDvF = ptSp.pDVFlat := by assumption
  obtain rfl : pDvO = ptSp.pDVOffs := by assumption
  obtain rfl : pDeF = ptSp.pDEFlat := by assumption
  obtain rfl : pDeO = ptSp.pDEOffs := by assumption
  obtain rfl : pGfF = ptSp.pGamFlat := by assumption
  obtain rfl : pGfO = ptSp.pGamOffs := by assumption
  obtain rfl : pCoreV = ptSp.pCoreVTop := by assumption
  obtain rfl : pCoreE = ptSp.pCoreETop := by assumption
  obtain rfl : pPorts = ptAux.pOpening := by assumption
  obtain rfl : pVout = ptAux.pVout := by assumption
  obtain rfl : pEout = ptAux.pEout := by assumption
  obtain rfl : pCut = ptAux.pCut := by assumption
  obtain rfl : pJoin = ptAux.pJoin := by assumption
  obtain rfl : nPorts = (lhOutD idx st).opening.length :=
    hnPorts.trans (letterChildCylHandle_auxDesc_size idx st ptAux _)
  -- The facts of the call.
  obtain ⟨hGv, -⟩ := hSv
  obtain ⟨hfCyl, -, hfGap⟩ := hfIn
  have hparts : LetterChildCylParts (letterChildCylHandleIn idx st (lhData G) hs' hP hgap hA) :=
    ⟨rfl, rfl, rfl, rfl, hrev, rfl, hGv, hwords, lhSpD_D_length, lhSpD_lvΓ_length,
      hcoreV.symm, hcoreE.symm, hvout.symm, heout.symm, hcut.symm, hjoin.symm⟩
  obtain ⟨hFA, hFB, hch10, hagree⟩ := hchok
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    hfFace, -, hfPF, hfPO, hfVF, hfVO, hfEF, hfEO, hfFA, hfFB, hfCh, -, hfDvF, hfDvO, hfDeF,
    hfDeO, hfGfF, hfGfO, -, -, -, hfCV, hfCE, -, -⟩ := hfSp
  obtain ⟨-, hfOp, hfVo, hfEo, hfCut, hfJoin, -⟩ := hfAux
  have hok : LetterChildCylSphOk w (letterChildCylHandleSph idx st)
      (lhRunSphChordTab (letterHandleCropDet idx) (lhRcD idx st) (lhRfA idx) (lhRfR idx st)
        (lhSpD idx st))
      ptAux.pOpening ptSp.pSCFace ptSp.pSCPF ptSp.pSCPO ptSp.pSCVF ptSp.pSCVO ptSp.pSCEF
      ptSp.pSCEO ptSp.pSCFA ptSp.pSCFB ptSp.pSCCh ptSp.pDVFlat ptSp.pDVOffs ptSp.pDEFlat
      ptSp.pDEOffs ptSp.pGamFlat ptSp.pGamOffs :=
    ⟨hFA, hFB, hch10, hagree, hfOp, hfFace, hfPF, hfPO, hfVF, hfVO, hfEF, hfEO, hfFA, hfFB, hfCh,
      hfDvF, hfDvO, hfDeF, hfDeO, hfGfF, hfGfO⟩
  have hspEq : lhRunChildCylSpace idx.n idx.cylEnc.length
      (lpSphereWords (lhSphRec (idx := idx) (lhSpD idx st) (lhOutD idx st).opening)).length
        idx.n =
      (letterChildCylHandleIn idx st (lhData G) hs' hP hgap hA).space := rfl
  have hfits : LetterChildCylFits w (letterChildCylHandleIn idx st (lhData G) hs' hP hgap hA)
      ptIn.cylPtr ptIn.gapPtr ptSp.pCoreVTop ptSp.pCoreETop ptAux.pVout ptAux.pEout ptAux.pCut
      ptAux.pJoin hpCyl :=
    ⟨hfCyl, hfGap, by rw [hcoreV, Lemma107PlanarInput.setMask_length] at hfCV; exact hfCV,
      by rw [hcoreE, Lemma107PlanarInput.setMask_length] at hfCE; exact hfCE, hfVo, hfEo, hfCut,
      hfJoin,
      lt_of_le_of_lt (Nat.le_add_right _ rem) hfH, hw10⟩
  have hcost : letterChildCylCost (letterChildCylHandleIn idx st (lhData G) hs' hP hgap hA).s.n
      (letterChildCylHandleIn idx st (lhData G) hs' hP hgap hA).cylEnc.length
      (lpSphereWords (letterChildCylHandleIn idx st (lhData G) hs' hP hgap hA).sp).length
      (letterChildCylHandleIn idx st (lhData G) hs' hP hgap hA).s.n + 5000 ≤
      letterChildCylHandleCost (idx, st, ptIn, ptSp, ptAux, rem) :=
    letterChildCylHandle_cost_le _ _ _
  -- The memory of the call, and the rest.
  sep_apply (show Assn.free hpCyl (lhRunChildCylSpace idx.n idx.cylEnc.length
      (lpSphereWords (lhSphRec (idx := idx) (lhSpD idx st) (lhOutD idx st).opening)).length
        idx.n + rem) =
      Assn.free hpCyl (letterChildCylHandleIn idx st (lhData G) hs' hP hgap hA).space *
        Assn.free (hpCyl + (letterChildCylHandleIn idx st (lhData G) hs' hP hgap hA).space) rem
      from Assn.free_add' _ _ _)
  sep_step from (letterChildCylHandleIn idx st (lhData G) hs' hP hgap hA)
  -- The child words are `cyl'`; the tables go back to the form of the run.
  obtain rfl : out = (letterHandleDet idx st).cyl' := by rwa [hcyl]
  sep_apply (letterChildCylHandle_inTabs idx ptIn).symm
  sep_apply (letterChildCylHandle_sphRest_eq idx st ptSp).symm
  sep_apply (letterChildCylHandle_sphTabs idx st ptSp).symm
  sep_apply (letterChildCylHandle_auxRest_eq idx st ptAux).symm
  sep_apply (letterChildCylHandle_auxTabs idx st ptAux).symm
  sep_step
  all_goals first | wr_omega | (subst_vars; exact le_of_eq rfl)

end

end MinorDecomp
