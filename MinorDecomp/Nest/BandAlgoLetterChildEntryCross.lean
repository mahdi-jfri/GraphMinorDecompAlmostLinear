/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterChildEntry
public import MinorDecomp.Nest.BandAlgoLetterCrossRunTabs2
public import MinorDecomp.Nest.BandAlgoLetterCrossCert
public import MinorDecomp.Nest.BandAlgoLetterCrossCertSphereUnpack
import WordRAM.Sep.Tactic
import WordRAM.Syntax

/-!
# The child cylinder call of the crosscap program (`letterChildCylCross`)

Call 29 of the crosscap program writes the child cylinder `(letterCrossDet idx st).cyl'`. It gets
its tables through two descriptors: the `75` words of stage (d) (the sphere) and the `7` words of
the tables of stage (f) (the opening, the outstanding masks, the cuts and the joins).

`letterChildCylCross` reads from them the pointers and sizes that `letterChildCyl` takes and calls
it. `letterChildCylCross_meets` shows that it meets `lcRunChildCylSpec`. The band data and the
facts that link the tables to it come from the certificate of the crosscap,
`letterCrossDet_childParts`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall

@[expose] public section

/-- **Call 29 of the crosscap program.** It reads the sphere tables from the descriptor at `pSD`
(slots `14`–`17`, `20`, `22`–`36`, `40`, `41`, `43`, `44`, `67`, `68`) and the tables of stage (f)
from the descriptor at `pAux` (slots `0`–`4`, `6`), and calls `letterChildCyl`. -/
wram_def letterChildCylCross (childP : ℕ) (n, cylP, gapP, pSD, pAux, hpCyl) {
  pT0 := mem[pSD + 14]
  pT1 := mem[pSD + 15]
  pT2 := mem[pSD + 16]
  pLb := mem[pSD + 17]
  pFace := mem[pSD + 20]
  pPF := mem[pSD + 22]
  pPO := mem[pSD + 23]
  pVF := mem[pSD + 24]
  pVO := mem[pSD + 25]
  pEF := mem[pSD + 26]
  pEO := mem[pSD + 27]
  pFA := mem[pSD + 28]
  pFB := mem[pSD + 29]
  pCh := mem[pSD + 30]
  pDvF := mem[pSD + 31]
  pDvO := mem[pSD + 32]
  pDeF := mem[pSD + 33]
  pDeO := mem[pSD + 34]
  pGfF := mem[pSD + 35]
  pGfO := mem[pSD + 36]
  pCoreV := mem[pSD + 40]
  pCoreE := mem[pSD + 41]
  fOpen := mem[pSD + 43]
  fOut := mem[pSD + 44]
  nF := mem[pSD + 67]
  nc := mem[pSD + 68]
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

end

public section

/-! ## The tables of the run, atom by atom -/

/-- The input tables of the run, with the cylinder and the gap words written out. -/
theorem letterChildCylCross_inTabs (idx : Lemma107Idx) (pt : LcRunInputPtrs) :
    lcRunInputTabs idx pt =
      Assn.list pt.cylPtr (encodeCylinder idx.T idx.hR idx.arcChoice idx.hN idx.P) *
      Assn.list pt.linkPtr idx.linkEnc *
      Assn.list pt.gapPtr (List.ofFn fun k => (idx.gap k).1) := rfl

/-- The tables of stage (f) after the descriptor, one by one. -/
@[expose] noncomputable def letterChildCylCrossAuxRest (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (pt : LcRunOutAuxPtrs) : Assn :=
  Assn.list pt.pOpening (letterCrossStage6 idx st).opening *
    Assn.list pt.pVout (letterCrossStage6 idx st).voutMask *
    Assn.list pt.pEout (letterCrossStage6 idx st).eoutMask *
    Assn.list pt.pCut (letterCrossStage6 idx st).cut *
    Assn.list pt.pJoin (letterCrossStage6 idx st).join *
    Assn.list pt.pSel (letterCrossStage6 idx st).sel

/-- The tables of stage (f) that call 29 reads: the descriptor, then the others. -/
theorem letterChildCylCross_auxTabs (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (pt : LcRunOutAuxPtrs) :
    lcRunOutAuxTabs idx st pt =
      Assn.list pt.pDesc (lcRunOutAuxDesc idx st pt) * letterChildCylCrossAuxRest idx st pt := by
  simp only [lcRunOutAuxTabs, letterChildCylCrossAuxRest, mul_assoc]

/-- The tables of stage (d) after the descriptor, one by one. -/
@[expose] noncomputable def letterChildCylCrossSphRest (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (pt : LcRunSpherePtrs) : Assn :=
  Assn.list pt.pXb (letterCrossStage4 idx st).Xb *
    Assn.list pt.pYb (letterCrossStage4 idx st).Yb *
    Assn.list pt.pInG1 (letterCrossStage4 idx st).inG1 *
    Assn.list pt.pInG2 (letterCrossStage4 idx st).inG2 *
    Assn.list pt.pOmC (letterCrossStage4 idx st).Ωc *
    Assn.list pt.pLam (letterCrossStage4 idx st).Λ *
    Assn.list pt.pW1Phi (letterCrossStage4 idx st).W1.Φ *
    Assn.list pt.pW1Nds (letterCrossStage4 idx st).W1.nds *
    Assn.list pt.pS1Phi (letterCrossStage4 idx st).S1.Φ *
    Assn.list pt.pS1Nds (letterCrossStage4 idx st).S1.nds *
    Assn.list pt.pW2Phi (letterCrossStage4 idx st).W2.Φ *
    Assn.list pt.pW2Nds (letterCrossStage4 idx st).W2.nds *
    Assn.list pt.pS2Phi (letterCrossStage4 idx st).S2.Φ *
    Assn.list pt.pS2Nds (letterCrossStage4 idx st).S2.nds *
    Assn.list pt.pSphT0 (mapT0Table (letterCrossStage4 idx st).A_sph.toMap) *
    Assn.list pt.pSphT1 (mapT1Table (letterCrossStage4 idx st).A_sph.toMap) *
    Assn.list pt.pSphT2 (mapT2Table (letterCrossStage4 idx st).A_sph.toMap) *
    Assn.list pt.pSphLb (nodeMapLabEnc (letterCrossStage4 idx st).A_sph) *
    Assn.list pt.pSphNodeMask (lcNodeMaskDet (letterCrossStage4 idx st).A_sph idx.S.graph.n) *
    Assn.list pt.pSphEdgeCell
      (lcEdgeCellTabDet (letterCrossStage4 idx st).sphCells idx.S.graph.m) *
    Assn.list pt.pSphFace ((letterCrossStage4 idx st).sphCells.map Cell.face) *
    Assn.list pt.pSphNp ((letterCrossStage4 idx st).sphCells.map fun c => c.ports.length) *
    Assn.list pt.pSphPF ((letterCrossStage4 idx st).sphCells.map Cell.ports).flatten *
    Assn.list pt.pSphPO (csrListOffs ((letterCrossStage4 idx st).sphCells.map Cell.ports)) *
    Assn.list pt.pSphVF ((letterCrossStage4 idx st).sphCells.map Cell.verts).flatten *
    Assn.list pt.pSphVO (csrListOffs ((letterCrossStage4 idx st).sphCells.map Cell.verts)) *
    Assn.list pt.pSphEF ((letterCrossStage4 idx st).sphCells.map Cell.edges).flatten *
    Assn.list pt.pSphEO (csrListOffs ((letterCrossStage4 idx st).sphCells.map Cell.edges)) *
    Assn.list pt.pSphFA (letterCrossStage4 idx st).sphFaceAs *
    Assn.list pt.pSphFB (letterCrossStage4 idx st).sphFaceBs *
    Assn.list pt.pSphChord (lcRunSphChordTab idx st) *
    Assn.list pt.pDVFlat ((letterCrossStage4 idx st).D.map Cycle.verts).flatten *
    Assn.list pt.pDVOffs (csrListOffs ((letterCrossStage4 idx st).D.map Cycle.verts)) *
    Assn.list pt.pDEFlat ((letterCrossStage4 idx st).D.map Cycle.edges).flatten *
    Assn.list pt.pDEOffs (csrListOffs ((letterCrossStage4 idx st).D.map Cycle.edges)) *
    Assn.list pt.pGamFlat (letterCrossStage4 idx st).Γ.flatten *
    Assn.list pt.pGamOffs (csrListOffs (letterCrossStage4 idx st).Γ) *
    Assn.list pt.pInVAll (letterCrossStage4 idx st).insideV.flatten *
    Assn.list pt.pInEAll (letterCrossStage4 idx st).insideE.flatten *
    Assn.list pt.pCoreEAll (letterCrossStage4 idx st).coreE.flatten *
    Assn.list pt.pCoreVTop (letterCrossStage4 idx st).coreVTop *
    Assn.list pt.pCoreETop (letterCrossStage4 idx st).coreETop

/-- The tables of stage (d): the descriptor, then the others (`letterChildCylCrossSphRest`). The
descriptor comes first, so that the reads of the descriptor find it at once. -/
theorem letterChildCylCross_sphTabs (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (pt : LcRunSpherePtrs) :
    lcRunSphereTabs idx st pt =
      Assn.list pt.pDesc (lcRunSphereDesc idx st pt) * letterChildCylCrossSphRest idx st pt := by
  simp only [lcRunSphereTabs, letterChildCylCrossSphRest, mul_assoc]

/-- The tables of stage (d) after the descriptor, written out. -/
theorem letterChildCylCross_sphRest_eq (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (pt : LcRunSpherePtrs) :
    letterChildCylCrossSphRest idx st pt =
      Assn.list pt.pXb (letterCrossStage4 idx st).Xb *
      Assn.list pt.pYb (letterCrossStage4 idx st).Yb *
      Assn.list pt.pInG1 (letterCrossStage4 idx st).inG1 *
      Assn.list pt.pInG2 (letterCrossStage4 idx st).inG2 *
      Assn.list pt.pOmC (letterCrossStage4 idx st).Ωc *
      Assn.list pt.pLam (letterCrossStage4 idx st).Λ *
      Assn.list pt.pW1Phi (letterCrossStage4 idx st).W1.Φ *
      Assn.list pt.pW1Nds (letterCrossStage4 idx st).W1.nds *
      Assn.list pt.pS1Phi (letterCrossStage4 idx st).S1.Φ *
      Assn.list pt.pS1Nds (letterCrossStage4 idx st).S1.nds *
      Assn.list pt.pW2Phi (letterCrossStage4 idx st).W2.Φ *
      Assn.list pt.pW2Nds (letterCrossStage4 idx st).W2.nds *
      Assn.list pt.pS2Phi (letterCrossStage4 idx st).S2.Φ *
      Assn.list pt.pS2Nds (letterCrossStage4 idx st).S2.nds *
      Assn.list pt.pSphT0 (mapT0Table (letterCrossStage4 idx st).A_sph.toMap) *
      Assn.list pt.pSphT1 (mapT1Table (letterCrossStage4 idx st).A_sph.toMap) *
      Assn.list pt.pSphT2 (mapT2Table (letterCrossStage4 idx st).A_sph.toMap) *
      Assn.list pt.pSphLb (nodeMapLabEnc (letterCrossStage4 idx st).A_sph) *
      Assn.list pt.pSphNodeMask (lcNodeMaskDet (letterCrossStage4 idx st).A_sph idx.S.graph.n) *
      Assn.list pt.pSphEdgeCell
        (lcEdgeCellTabDet (letterCrossStage4 idx st).sphCells idx.S.graph.m) *
      Assn.list pt.pSphFace ((letterCrossStage4 idx st).sphCells.map Cell.face) *
      Assn.list pt.pSphNp ((letterCrossStage4 idx st).sphCells.map fun c => c.ports.length) *
      Assn.list pt.pSphPF ((letterCrossStage4 idx st).sphCells.map Cell.ports).flatten *
      Assn.list pt.pSphPO (csrListOffs ((letterCrossStage4 idx st).sphCells.map Cell.ports)) *
      Assn.list pt.pSphVF ((letterCrossStage4 idx st).sphCells.map Cell.verts).flatten *
      Assn.list pt.pSphVO (csrListOffs ((letterCrossStage4 idx st).sphCells.map Cell.verts)) *
      Assn.list pt.pSphEF ((letterCrossStage4 idx st).sphCells.map Cell.edges).flatten *
      Assn.list pt.pSphEO (csrListOffs ((letterCrossStage4 idx st).sphCells.map Cell.edges)) *
      Assn.list pt.pSphFA (letterCrossStage4 idx st).sphFaceAs *
      Assn.list pt.pSphFB (letterCrossStage4 idx st).sphFaceBs *
      Assn.list pt.pSphChord (lcRunSphChordTab idx st) *
      Assn.list pt.pDVFlat ((letterCrossStage4 idx st).D.map Cycle.verts).flatten *
      Assn.list pt.pDVOffs (csrListOffs ((letterCrossStage4 idx st).D.map Cycle.verts)) *
      Assn.list pt.pDEFlat ((letterCrossStage4 idx st).D.map Cycle.edges).flatten *
      Assn.list pt.pDEOffs (csrListOffs ((letterCrossStage4 idx st).D.map Cycle.edges)) *
      Assn.list pt.pGamFlat (letterCrossStage4 idx st).Γ.flatten *
      Assn.list pt.pGamOffs (csrListOffs (letterCrossStage4 idx st).Γ) *
      Assn.list pt.pInVAll (letterCrossStage4 idx st).insideV.flatten *
      Assn.list pt.pInEAll (letterCrossStage4 idx st).insideE.flatten *
      Assn.list pt.pCoreEAll (letterCrossStage4 idx st).coreE.flatten *
      Assn.list pt.pCoreVTop (letterCrossStage4 idx st).coreVTop *
      Assn.list pt.pCoreETop (letterCrossStage4 idx st).coreETop := rfl

/-- The tables of stage (f) after the descriptor, written out. -/
theorem letterChildCylCross_auxRest_eq (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (pt : LcRunOutAuxPtrs) :
    letterChildCylCrossAuxRest idx st pt =
      Assn.list pt.pOpening (letterCrossStage6 idx st).opening *
      Assn.list pt.pVout (letterCrossStage6 idx st).voutMask *
      Assn.list pt.pEout (letterCrossStage6 idx st).eoutMask *
      Assn.list pt.pCut (letterCrossStage6 idx st).cut *
      Assn.list pt.pJoin (letterCrossStage6 idx st).join *
      Assn.list pt.pSel (letterCrossStage6 idx st).sel := rfl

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

/-- The sizes in slots `43`, `44`, `67`, `68` of the descriptor of stage (d). -/
theorem letterChildCylCross_desc_sizes (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (pt : LcRunSpherePtrs) :
    (∀ h, (lcRunSphereDesc idx st pt)[43]'h = (letterCrossStage4 idx st).fOpen) ∧
    (∀ h, (lcRunSphereDesc idx st pt)[44]'h = (letterCrossStage4 idx st).fOut) ∧
    (∀ h, (lcRunSphereDesc idx st pt)[67]'h = (letterCrossStage4 idx st).A_sph.F) ∧
    (∀ h, (lcRunSphereDesc idx st pt)[68]'h = (letterCrossStage4 idx st).sphCells.length) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    simp only [lcRunSphereDesc, List.getElem_cons_succ, List.getElem_cons_zero]

/-- The size in slot `6` of the descriptor of stage (f). -/
theorem letterChildCylCross_auxDesc_size (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (pt : LcRunOutAuxPtrs) (h : 6 < (lcRunOutAuxDesc idx st pt).length) :
    (lcRunOutAuxDesc idx st pt)[6]'h = (letterCrossStage6 idx st).opening.length := by
  simp only [lcRunOutAuxDesc, List.getElem_cons_succ, List.getElem_cons_zero]

/-- The time of the call is the time of `letterChildCyl` and `5000` steps more. -/
theorem letterChildCylCross_cost_le (n cl sl : ℕ) :
    letterChildCylCost n cl sl n + 5000 ≤ lcRunChildCylCost n cl sl n := by
  unfold letterChildCylCost lcRunChildCylCost
  have hK : 0 < (n + 1) * (cl + sl + n + 1) := Nat.mul_pos (by wr_omega) (by wr_omega)
  rw [Nat.mul_assoc, Nat.mul_assoc]
  wr_omega

/-! ## The proof -/

set_option maxHeartbeats 2000000 in
attribute [local irreducible] letterCrossSphereDet letterCrossOutDet letterCrossCropDet
  letterCrossRectDet letterCrossRefineDet in
/-- **`letterChildCylCross` meets `lcRunChildCylSpec`**, when `letterChildCyl` meets its spec.
The facts of `LetterChildCylParts` are those of `letterCrossDet_childParts`; the facts on the
chord table are `LcRunSphChordOk`; the bounds are those of the run. -/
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
  sep_apply (letterChildCylCross_inTabs idx ptIn)
  sep_apply (letterChildCylCross_sphTabs idx st ptSp)
  sep_apply (letterChildCylCross_auxTabs idx st ptAux)
  have hdl : (lcRunSphereDesc idx st ptSp).length = 75 := rfl
  have hal : (lcRunOutAuxDesc idx st ptAux).length = 7 := rfl
  iterate 32 sep_step
  sep_apply (letterChildCylCross_sphRest_eq idx st ptSp)
  sep_apply (letterChildCylCross_auxRest_eq idx st ptAux)
  -- The values read from the descriptors.
  obtain rfl : pT0 = ptSp.pSphT0 := by assumption
  obtain rfl : pT1 = ptSp.pSphT1 := by assumption
  obtain rfl : pT2 = ptSp.pSphT2 := by assumption
  obtain rfl : pLb = ptSp.pSphLb := by assumption
  obtain rfl : pFace = ptSp.pSphFace := by assumption
  obtain rfl : pPF = ptSp.pSphPF := by assumption
  obtain rfl : pPO = ptSp.pSphPO := by assumption
  obtain rfl : pVF = ptSp.pSphVF := by assumption
  obtain rfl : pVO = ptSp.pSphVO := by assumption
  obtain rfl : pEF = ptSp.pSphEF := by assumption
  obtain rfl : pEO = ptSp.pSphEO := by assumption
  obtain rfl : pFA = ptSp.pSphFA := by assumption
  obtain rfl : pFB = ptSp.pSphFB := by assumption
  obtain rfl : pCh = ptSp.pSphChord := by assumption
  obtain rfl : pDvF = ptSp.pDVFlat := by assumption
  obtain rfl : pDvO = ptSp.pDVOffs := by assumption
  obtain rfl : pDeF = ptSp.pDEFlat := by assumption
  obtain rfl : pDeO = ptSp.pDEOffs := by assumption
  obtain rfl : pGfF = ptSp.pGamFlat := by assumption
  obtain rfl : pGfO = ptSp.pGamOffs := by assumption
  obtain rfl : pCoreV = ptSp.pCoreVTop := by assumption
  obtain rfl : pCoreE = ptSp.pCoreETop := by assumption
  obtain rfl : fOpen = (letterCrossStage4 idx st).fOpen :=
    hfOpen.trans ((letterChildCylCross_desc_sizes idx st ptSp).1 _)
  obtain rfl : fOut = (letterCrossStage4 idx st).fOut :=
    hfOut.trans ((letterChildCylCross_desc_sizes idx st ptSp).2.1 _)
  obtain rfl : nF = (letterCrossStage4 idx st).A_sph.F :=
    hnF.trans ((letterChildCylCross_desc_sizes idx st ptSp).2.2.1 _)
  obtain rfl : nc = (letterCrossStage4 idx st).sphCells.length :=
    hnc.trans ((letterChildCylCross_desc_sizes idx st ptSp).2.2.2 _)
  obtain rfl : pPorts = ptAux.pOpening := by assumption
  obtain rfl : pVout = ptAux.pVout := by assumption
  obtain rfl : pEout = ptAux.pEout := by assumption
  obtain rfl : pCut = ptAux.pCut := by assumption
  obtain rfl : pJoin = ptAux.pJoin := by assumption
  obtain rfl : nPorts = (letterCrossStage6 idx st).opening.length :=
    hnPorts.trans (letterChildCylCross_auxDesc_size idx st ptAux _)
  -- The facts of the call.
  obtain ⟨hGv, -⟩ := hSv
  obtain ⟨hfCyl, -, hfGap⟩ := hfIn
  have hparts : LetterChildCylParts (letterChildCylCrossIn (hK := hK) idx st d hs' hP hgap hA) :=
    ⟨rfl, rfl, rfl, rfl, hrev, rfl, hGv, hwords, hDl, hΓl, hcoreV, hcoreE, hvout, heout, hcut,
      hjoin⟩
  obtain ⟨hFA, hFB, hch10, hagree⟩ := hchok
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hfFace, -, hfPF, hfPO,
    hfVF, hfVO, hfEF, hfEO, hfFA, hfFB, hfCh, hfDvF, hfDvO, hfDeF, hfDeO, hfGfF, hfGfO, -, -, -,
    hfCV, hfCE⟩ := hfSp
  obtain ⟨-, hfOp, hfVo, hfEo, hfCut, hfJoin, -⟩ := hfAux
  have hok : LetterChildCylSphOk w (letterChildCylCrossSph idx st) (lcRunSphChordTab idx st)
      ptAux.pOpening ptSp.pSphFace ptSp.pSphPF ptSp.pSphPO ptSp.pSphVF ptSp.pSphVO ptSp.pSphEF
      ptSp.pSphEO ptSp.pSphFA ptSp.pSphFB ptSp.pSphChord ptSp.pDVFlat ptSp.pDVOffs ptSp.pDEFlat
      ptSp.pDEOffs ptSp.pGamFlat ptSp.pGamOffs :=
    ⟨hFA, hFB, hch10, hagree, hfOp, hfFace, hfPF, hfPO, hfVF, hfVO, hfEF, hfEO, hfFA, hfFB, hfCh,
      hfDvF, by rw [← hDl] at hfDvO; exact hfDvO, hfDeF, by rw [← hDl] at hfDeO; exact hfDeO,
      hfGfF, by rw [← hΓl] at hfGfO; exact hfGfO⟩
  have hspEq : lcRunChildCylSpace idx.n idx.cylEnc.length
      (lpSphereWords (lcSphRec idx.n (letterCrossStage4 idx st)
        (letterCrossStage6 idx st).opening)).length idx.n =
      (letterChildCylCrossIn (hK := hK) idx st d hs' hP hgap hA).space := rfl
  have hfits : LetterChildCylFits w (letterChildCylCrossIn (hK := hK) idx st d hs' hP hgap hA)
      ptIn.cylPtr ptIn.gapPtr ptSp.pCoreVTop ptSp.pCoreETop ptAux.pVout ptAux.pEout ptAux.pCut
      ptAux.pJoin hpCyl :=
    ⟨hfCyl, hfGap, hfCV, hfCE, hfVo, hfEo, hfCut, hfJoin,
      lt_of_le_of_lt (Nat.le_add_right _ rem) hfH, hw10⟩
  have hcost : letterChildCylCost (letterChildCylCrossIn (hK := hK) idx st d hs' hP hgap hA).s.n
      (letterChildCylCrossIn (hK := hK) idx st d hs' hP hgap hA).cylEnc.length
      (lpSphereWords (letterChildCylCrossIn (hK := hK) idx st d hs' hP hgap hA).sp).length
      (letterChildCylCrossIn (hK := hK) idx st d hs' hP hgap hA).s.n + 5000 ≤
      letterChildCylCrossCost (idx, st, ptIn, ptSp, ptAux, rem) :=
    letterChildCylCross_cost_le _ _ _
  -- The memory of the call, and the rest.
  sep_apply (show Assn.free hpCyl (lcRunChildCylSpace idx.n idx.cylEnc.length
      (lpSphereWords (lcSphRec idx.n (letterCrossStage4 idx st)
        (letterCrossStage6 idx st).opening)).length idx.n + rem) =
      Assn.free hpCyl (letterChildCylCrossIn (hK := hK) idx st d hs' hP hgap hA).space *
        Assn.free (hpCyl + (letterChildCylCrossIn (hK := hK) idx st d hs' hP hgap hA).space)
          rem from
      Assn.free_add' _ _ _)
  sep_step from (letterChildCylCrossIn (hK := hK) idx st d hs' hP hgap hA)
  -- The child words are `cyl'`; the tables go back to the form of the run.
  obtain rfl : out = (letterCrossDet idx st).cyl' := by rwa [hcyl hP]
  sep_apply (letterChildCylCross_inTabs idx ptIn).symm
  sep_apply (letterChildCylCross_sphRest_eq idx st ptSp).symm
  sep_apply (letterChildCylCross_sphTabs idx st ptSp).symm
  sep_apply (letterChildCylCross_auxRest_eq idx st ptAux).symm
  sep_apply (letterChildCylCross_auxTabs idx st ptAux).symm
  sep_step
  all_goals first | wr_omega | (subst_vars; exact le_of_eq rfl)

end

end MinorDecomp
