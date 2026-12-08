/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoRefineMapRun
public import MinorDecomp.Nest.BandAlgoLetterHandleRunTabs
public import MinorDecomp.Nest.BandAlgoLetterHandleCertFront
public import MinorDecomp.Nest.Lemma107LetterHandleCells
import MinorDecomp.Nest.BandAlgoSepPack
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (c) of the handle program: refining the three maps (`lhRunRefine`)

The handle program `letterHandleDet` refines the cells of three maps before it cuts them along
the chords: the outer annulus of the restricted graph and the rectangles of the two families
(`letterRefineDet`). Stage (c) does this with three calls of `bandRefineMap`, which serves any
map (`Nest/BandAlgoRefineMapRun.lean`).

1. *The facts* (`lhRunRefine_facts`). Each of the three maps meets the hypotheses of
   `bandRefineMap`. They come from the pieces of the run read from the programs: the restriction of
   the annulus (`RingCropData`) and the lifted rectangles (`rectMapLift_props`).
2. *The procedure* (`lhRunRefine`). It reads the pointers of the tables from the descriptors of
   stages (a) and (b) and calls `bandRefineMap` three times, one block of free words after the
   other.
3. *The spec* (`lhRunRefineSpec`) and its proof (`lhRunRefine_meets`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-! ## 1. The facts -/

/-- The input of `bandRefineMap` for the outer annulus of the handle restriction. -/
noncomputable abbrev lhRunRefAnn (idx : Lemma107Idx) : BandRefineMapInput :=
  ⟨idx.S.graph, (letterHandleCropDet idx).ring.M_out, (letterHandleCropDet idx).ring.outerCells⟩

/-- The input of `bandRefineMap` for the rectangle of family `φ`. -/
noncomputable abbrev lhRunRefRect (idx : Lemma107Idx) (st : LetterHandleStripOut) (φ : Fin 2) :
    BandRefineMapInput :=
  ⟨idx.S.graph, (lhRcD idx st φ).M_rect, (lhRcD idx st φ).rectCells⟩

/-- The facts of `bandRefineMap` move along equal maps and equal cells. -/
private theorem lhRunRef_facts_of_eq {G : Graph} {M M' : NodeMap} {cells cells' : List Cell}
    (hM : M = M') (hC : cells = cells') (h : BandRefineMapFacts ⟨G, M', cells'⟩) :
    BandRefineMapFacts ⟨G, M, cells⟩ := by
  subst hM hC
  exact h

/-- **The three maps meet the hypotheses of `bandRefineMap`.** Take the post of the strip entry
on `st`. Then a run of the pieces matches the programs (`letterHandleRun_of_hit`). The annulus of
the program is the annulus of its restriction (`lhCr_M_out`, `lhCr_outerCells`), so the facts come
from the fields of `RingCropData`. The rectangle of family `φ` is a lifted rectangle (`lhRcD_spec`),
so they come from `rectMapLift_props`. In both cases the terminals are vertices of the cells, which
are vertices of `G` (`ann_nd`, `rect_nd`). -/
theorem lhRunRefine_facts {idx : Lemma107Idx} {st : LetterHandleStripOut}
    (hst : ∃ (H : LetterHandlePre idx) (cc : LetterHandleCropCert H) (M_CI0 : List ℕ) (rem : ℕ),
      LetterHandleStripHyp (letterHandleStripInput cc M_CI0 rem) st) :
    BandRefineMapFacts (lhRunRefAnn idx) ∧ ∀ φ, BandRefineMapFacts (lhRunRefRect idx st φ) := by
  obtain ⟨H, cc, M_CI0, rem, hhyp⟩ := hst
  obtain ⟨run, hrun⟩ := letterHandleRun_of_hit cc hhyp
  refine ⟨lhRunRef_facts_of_eq (lhCr_M_out hrun) (lhCr_outerCells hrun) ?_, fun φ => ?_⟩
  · refine ⟨(lhSetup hrun).ext.rc.hM_out_valid, fun c hc => ?_,
      (lhSetup hrun).ext.rc.houterCells_disj, fun c hc a ha => ?_⟩
    · obtain ⟨hnd, -, -, h, hA, -⟩ := (lhSetup hrun).ext.rc.houterCells_props c hc
      exact ⟨hnd, (lhSetup hrun).ext.rc.houterCells_ord c hc, h, hA⟩
    · have h := LetterHandleSetup.Chords.PieceRing.ann_nd hc
      exact h.2.2.2 a (h.2.2.1 a ha)
  · obtain ⟨hM, -, hC, -⟩ := lhRcD_spec hrun φ
    refine lhRunRef_facts_of_eq hM hC ?_
    have hP := rectMapLift_props (lhSetup hrun).ext.rc ((lhSetup hrun).prep.rect φ)
    dsimp only at hP
    refine ⟨hP.1, fun c hc => ?_, hP.2.2.2.2.2.2.2.2.2.2.1, fun c hc a ha => ?_⟩
    · obtain ⟨hnd, hle, -, -, h, hA, -⟩ := hP.2.2.2.2.2.2.2.2.2.1 c hc
      exact ⟨hnd, hle, h, hA⟩
    · have h := LetterHandleSetup.Chords.PieceRing.rect_nd hc
      exact h.2.2.2 a (h.2.2.1 a ha)

/-! ## 2. The procedure -/

/-- Refine the annulus and the two rectangles. The descriptors of stage (a) at `cDesc` and of
stage (b) at `aDesc` and `bDesc` give the sizes and the tables. The three refined maps take one
block of free words each, from `hp` on. Return `hp`. -/
wram_def lhRunRefine (refineMap : ℕ) (cDesc, aDesc, bDesc, hp) {
  gn := mem[cDesc + 4]
  gm := mem[cDesc + 5]
  F := mem[cDesc + 6]
  nc := mem[cDesc + 9]
  t0 := mem[cDesc + 23]
  t1 := mem[cDesc + 24]
  t2 := mem[cDesc + 25]
  lb := mem[cDesc + 26]
  fc := mem[cDesc + 27]
  np := mem[cDesc + 28]
  pf := mem[cDesc + 29]
  pof := mem[cDesc + 30]
  ef := mem[cDesc + 33]
  eo := mem[cDesc + 34]
  r := refineMap(t0, t1, t2, lb, F, nc, fc, np, pf, pof, ef, eo, gn, gm, hp)
  hpA := hp + 4 * F + 33 * nc + 33 * nc + gn + gm + 11
  F := mem[aDesc + 2]
  nc := mem[aDesc + 4]
  t0 := mem[aDesc + 20]
  t1 := mem[aDesc + 21]
  t2 := mem[aDesc + 22]
  lb := mem[aDesc + 23]
  fc := mem[aDesc + 24]
  np := mem[aDesc + 25]
  pf := mem[aDesc + 26]
  pof := mem[aDesc + 27]
  ef := mem[aDesc + 30]
  eo := mem[aDesc + 31]
  r := refineMap(t0, t1, t2, lb, F, nc, fc, np, pf, pof, ef, eo, gn, gm, hpA)
  hpB := hpA + 4 * F + 33 * nc + 33 * nc + gn + gm + 11
  F := mem[bDesc + 2]
  nc := mem[bDesc + 4]
  t0 := mem[bDesc + 20]
  t1 := mem[bDesc + 21]
  t2 := mem[bDesc + 22]
  lb := mem[bDesc + 23]
  fc := mem[bDesc + 24]
  np := mem[bDesc + 25]
  pf := mem[bDesc + 26]
  pof := mem[bDesc + 27]
  ef := mem[bDesc + 30]
  eo := mem[bDesc + 31]
  r := refineMap(t0, t1, t2, lb, F, nc, fc, np, pf, pof, ef, eo, gn, gm, hpB)
  return hp
}

/-! ## 3. The spec -/

/-- The free words that stage (c) uses: one block of `bandRefineMap` for each of the three
maps. -/
noncomputable def lhRunRefineSpace (idx : Lemma107Idx) (st : LetterHandleStripOut) : ℕ :=
  bandRefineMapSpace (lhRunRefAnn idx) + bandRefineMapSpace (lhRunRefRect idx st 0) +
    bandRefineMapSpace (lhRunRefRect idx st 1)

/-- The cost of stage (c): the three calls of `bandRefineMap` and `400` more steps. -/
noncomputable def lhRunRefineCost (idx : Lemma107Idx) (st : LetterHandleStripOut) : ℕ :=
  bandRefineMapCost (lhRunRefAnn idx) + bandRefineMapCost (lhRunRefRect idx st 0) +
    bandRefineMapCost (lhRunRefRect idx st 1) + 400

/-- **The spec of stage (c).** The value is the index `idx` and the strip output `st`. The pre
owns the tables of stage (a) and of stage (b) for both families, and `lhRunRefineSpace` free
words at `hp`. Its pure fact is the post of the strip entry on `st`. The post keeps the tables of
stages (a) and (b), and owns the tables
`lhRunRefineTabs` of the three refined maps. Their descriptors are at `hp` and after the block
of the annulus and the block of the first rectangle. -/
noncomputable def lhRunRefineSpec (w : ℕ) : Spec (Lemma107Idx × LetterHandleStripOut) where
  pre := fun (idx, st) args =>
    ⨆ (ptc : LhRunCropPtrs) (pr0 : LhRunRectPtrs) (pr1 : LhRunRectPtrs) (hp : ℕ),
      ⌜args = [ptc.pDesc, pr0.pDesc, pr1.pDesc, hp] ∧
        (∃ (H : LetterHandlePre idx) (cc : LetterHandleCropCert H) (M_CI0 : List ℕ) (rem : ℕ),
          LetterHandleStripHyp (letterHandleStripInput cc M_CI0 rem) st) ∧
        ptc.Fits idx w ∧ pr0.Fits idx.S.graph (lhRcD idx st 0) w ∧
        pr1.Fits idx.S.graph (lhRcD idx st 1) w ∧ hp + lhRunRefineSpace idx st < 2 ^ w⌝ *
      lhRunCropTabs idx ptc * lhRunRectTabs idx.S.graph (lhRcD idx st 0) pr0 *
      lhRunRectTabs idx.S.graph (lhRcD idx st 1) pr1 * Assn.free hp (lhRunRefineSpace idx st)
  post := fun (idx, st) args ret =>
    ⨆ (ptc : LhRunCropPtrs) (pr0 : LhRunRectPtrs) (pr1 : LhRunRectPtrs) (hp : ℕ)
      (po : LhRunRefinePtrs),
      ⌜args = [ptc.pDesc, pr0.pDesc, pr1.pDesc, hp] ∧ ret = hp ∧ po.ann.pDesc = hp ∧
        po.recA.pDesc = hp + bandRefineMapSpace (lhRunRefAnn idx) ∧
        po.recB.pDesc = hp + bandRefineMapSpace (lhRunRefAnn idx) +
          bandRefineMapSpace (lhRunRefRect idx st 0) ∧
        po.Fits idx (letterHandleCropDet idx) (lhRcD idx st) w⌝ *
      lhRunCropTabs idx ptc * lhRunRectTabs idx.S.graph (lhRcD idx st 0) pr0 *
      lhRunRectTabs idx.S.graph (lhRcD idx st 1) pr1 *
      lhRunRefineTabs idx (letterHandleCropDet idx) (lhRcD idx st) po

end

/-! ## 4. The proof -/

/-- The tables of stage (a) after the cells, which stage (c) does not read. -/
@[irreducible] private def lhRunRefCropRest (idx : Lemma107Idx) (pt : LhRunCropPtrs) : Assn :=
  let cr := letterHandleCropDet idx
  let rc := cr.ring
  let r0Verts := (lhRing idx (idx.c + 1)).verts.map fun v => rc.vInv.getD v 0
  Assn.list pt.pSgG rc.S_g.graph.encode * (Assn.list pt.pSgSites rc.S_g.sites *
  (Assn.list pt.pXSubA (cr.X_sub 0) * (Assn.list pt.pYSubA (cr.Y_sub 0) *
  (Assn.list pt.pXSubB (cr.X_sub 1) * (Assn.list pt.pYSubB (cr.Y_sub 1) *
  (Assn.list pt.pPcropA (cr.P_crop 0).encode * (Assn.list pt.pPcropB (cr.P_crop 1).encode *
  (Assn.list pt.pR0Verts r0Verts * (Assn.list pt.pMCI0 rc.mCI0 *
  (Assn.list pt.pKeptV rc.keptV * (Assn.list pt.pKeptE rc.keptE *
  (Assn.list pt.pOmG rc.Ω_g * (Assn.list pt.pOmMask rc.omMask * (Assn.list pt.pB0 rc.b0 *
  (Assn.list pt.pVMask rc.vMask_g * Assn.list pt.pEMask rc.eMask_g)))))))))))))))

/-- The tables of stage (a), with the ones after the cells folded. -/
private theorem lhRunRefCrop_split (idx : Lemma107Idx) (pt : LhRunCropPtrs) :
    lhRunCropTabs idx pt =
      Assn.list pt.pDesc (pt.desc idx) *
      Assn.list pt.pOutT0 (mapT0Table (letterHandleCropDet idx).ring.M_out.toMap) *
      Assn.list pt.pOutT1 (mapT1Table (letterHandleCropDet idx).ring.M_out.toMap) *
      Assn.list pt.pOutT2 (mapT2Table (letterHandleCropDet idx).ring.M_out.toMap) *
      Assn.list pt.pOutLb (nodeMapLabEnc (letterHandleCropDet idx).ring.M_out) *
      Assn.list pt.pOCFace ((letterHandleCropDet idx).ring.outerCells.map Cell.face) *
      Assn.list pt.pOCNp ((letterHandleCropDet idx).ring.outerCells.map fun c => c.ports.length) *
      Assn.list pt.pOCPF ((letterHandleCropDet idx).ring.outerCells.map Cell.ports).flatten *
      Assn.list pt.pOCPO (csrListOffs ((letterHandleCropDet idx).ring.outerCells.map Cell.ports)) *
      Assn.list pt.pOCVF ((letterHandleCropDet idx).ring.outerCells.map Cell.verts).flatten *
      Assn.list pt.pOCVO (csrListOffs ((letterHandleCropDet idx).ring.outerCells.map Cell.verts)) *
      Assn.list pt.pOCEF ((letterHandleCropDet idx).ring.outerCells.map Cell.edges).flatten *
      Assn.list pt.pOCEO (csrListOffs ((letterHandleCropDet idx).ring.outerCells.map Cell.edges)) *
      lhRunRefCropRest idx pt := by
  unfold lhRunRefCropRest lhRunCropTabs
  simp only [mul_assoc]

/-- The tables of stage (b) before the map, which stage (c) does not read. -/
@[irreducible] private def lhRunRefRectFront (G : Graph) (rc : LetterCrossRectDet)
    (pt : LhRunRectPtrs) : Assn :=
  Assn.list pt.pZl rc.Zl * (Assn.list pt.pZMask (markListMask G.n rc.Zl) *
  (Assn.list pt.pSelAll rc.selAll * Assn.list pt.pRailsS (Transaction.mk rc.rails_S).encode))

/-- The tables of stage (b) after the cells, which stage (c) does not read. -/
@[irreducible] private def lhRunRefRectBack (rc : LetterCrossRectDet) (pt : LhRunRectPtrs) :
    Assn :=
  Assn.list pt.pRVMask rc.rectVMask * (Assn.list pt.pREMask rc.rectEMask *
  (Assn.list pt.pInX rc.inX * (Assn.list pt.pInR rc.inR * (Assn.list pt.pInY rc.inY *
  Assn.list pt.pInL rc.inL))))

/-- The tables of stage (b), with the ones before the map and after the cells folded. -/
private theorem lhRunRefRect_split (G : Graph) (rc : LetterCrossRectDet) (pt : LhRunRectPtrs) :
    lhRunRectTabs G rc pt =
      Assn.list pt.pDesc (pt.desc rc) * lhRunRefRectFront G rc pt *
      Assn.list pt.pRectT0 (mapT0Table rc.M_rect.toMap) *
      Assn.list pt.pRectT1 (mapT1Table rc.M_rect.toMap) *
      Assn.list pt.pRectT2 (mapT2Table rc.M_rect.toMap) *
      Assn.list pt.pRectLb (nodeMapLabEnc rc.M_rect) *
      Assn.list pt.pRCFace (rc.rectCells.map Cell.face) *
      Assn.list pt.pRCNp (rc.rectCells.map fun c => c.ports.length) *
      Assn.list pt.pRCPF (rc.rectCells.map Cell.ports).flatten *
      Assn.list pt.pRCPO (csrListOffs (rc.rectCells.map Cell.ports)) *
      Assn.list pt.pRCVF (rc.rectCells.map Cell.verts).flatten *
      Assn.list pt.pRCVO (csrListOffs (rc.rectCells.map Cell.verts)) *
      Assn.list pt.pRCEF (rc.rectCells.map Cell.edges).flatten *
      Assn.list pt.pRCEO (csrListOffs (rc.rectCells.map Cell.edges)) *
      lhRunRefRectBack rc pt := by
  unfold lhRunRefRectFront lhRunRefRectBack lhRunRectTabs
  simp only [mul_assoc]

set_option maxHeartbeats 1000000 in
public theorem lhRunRefine_meets {w : ℕ} {p : Program} {fn refineMap : ℕ}
    (hproc : p.procs[fn]? = some (lhRunRefine refineMap))
    (hRM : Meets w p refineMap ((bandRefineMapSpec w).withCost fun x _ => bandRefineMapCost x)) :
    Meets w p fn ((lhRunRefineSpec w).withCost fun x _ => lhRunRefineCost x.1 x.2) := by
  sep_enter ⟨idx, st⟩ with hst hfc hfa hfb hhp
  obtain ⟨hfA, hfR⟩ := lhRunRefine_facts hst
  simp only [LhRunCropPtrs.Fits] at hfc
  simp only [LhRunRectPtrs.Fits] at hfa hfb
  obtain ⟨hcD, hcT0, hcT1, hcT2, hcLb, hcFa, hcNp, hcPF, hcPO, -, -, hcEF, hcEO, -⟩ := hfc
  obtain ⟨haD, -, -, -, -, haT0, haT1, haT2, haLb, haFa, haNp, haPF, haPO, -, -, haEF, haEO, -⟩ :=
    hfa
  obtain ⟨hbD, -, -, -, -, hbT0, hbT1, hbT2, hbLb, hbFa, hbNp, hbPF, hbPO, -, -, hbEF, hbEO, -⟩ :=
    hfb
  have hs0 : bandRefineMapSpace (lhRunRefAnn idx) = 4 * (letterHandleCropDet idx).ring.M_out.F +
      66 * (letterHandleCropDet idx).ring.outerCells.length + idx.S.graph.n + idx.S.graph.m + 11 :=
    rfl
  have hs1 : ∀ φ, bandRefineMapSpace (lhRunRefRect idx st φ) = 4 * (lhRcD idx st φ).M_rect.F +
      66 * (lhRcD idx st φ).rectCells.length + idx.S.graph.n + idx.S.graph.m + 11 := fun _ => rfl
  have hS : lhRunRefineSpace idx st = bandRefineMapSpace (lhRunRefAnn idx) +
      bandRefineMapSpace (lhRunRefRect idx st 0) + bandRefineMapSpace (lhRunRefRect idx st 1) :=
    rfl
  have hs10 := hs1 0
  have hs11 := hs1 1
  have hA : hp + bandRefineMapSpace (lhRunRefAnn idx) =
      hp + 4 * (letterHandleCropDet idx).ring.M_out.F +
        33 * (letterHandleCropDet idx).ring.outerCells.length +
        33 * (letterHandleCropDet idx).ring.outerCells.length + idx.S.graph.n + idx.S.graph.m +
        11 := by
    rw [hs0]; wr_omega
  have hB : hp + (bandRefineMapSpace (lhRunRefAnn idx) +
        bandRefineMapSpace (lhRunRefRect idx st 0)) =
      hp + 4 * (letterHandleCropDet idx).ring.M_out.F +
        33 * (letterHandleCropDet idx).ring.outerCells.length +
        33 * (letterHandleCropDet idx).ring.outerCells.length + idx.S.graph.n + idx.S.graph.m +
        11 + 4 * (lhRcD idx st 0).M_rect.F + 33 * (lhRcD idx st 0).rectCells.length +
        33 * (lhRcD idx st 0).rectCells.length + idx.S.graph.n + idx.S.graph.m + 11 := by
    rw [hs0, hs10]; wr_omega
  sep_apply (show Assn.free hp (lhRunRefineSpace idx st) =
      Assn.free hp (bandRefineMapSpace (lhRunRefAnn idx)) *
      Assn.free (hp + 4 * (letterHandleCropDet idx).ring.M_out.F +
        33 * (letterHandleCropDet idx).ring.outerCells.length +
        33 * (letterHandleCropDet idx).ring.outerCells.length + idx.S.graph.n + idx.S.graph.m +
        11) (bandRefineMapSpace (lhRunRefRect idx st 0)) *
      Assn.free (hp + 4 * (letterHandleCropDet idx).ring.M_out.F +
        33 * (letterHandleCropDet idx).ring.outerCells.length +
        33 * (letterHandleCropDet idx).ring.outerCells.length + idx.S.graph.n + idx.S.graph.m +
        11 + 4 * (lhRcD idx st 0).M_rect.F + 33 * (lhRcD idx st 0).rectCells.length +
        33 * (lhRcD idx st 0).rectCells.length + idx.S.graph.n + idx.S.graph.m + 11)
        (bandRefineMapSpace (lhRunRefRect idx st 1)) by
    rw [hS, Assn.free_add', Assn.free_add', ← hB, ← hA])
  -- Abstract postcondition `Q` into 1-node `Q'`.
  refine se_abstract_post fun Q' hQ => ?_
  -- Call 1 (Annulus): keep ONLY `lhRunCropTabs` and `free hp` visible; hide rect tabs & other blocks.
  refine se_hide_mask [true, false, false, true, false, false] fun H1 hH1 => ?_
  dsimp only [listFilterBy, List.cons_append, List.nil_append] at hH1 ⊢
  sep_apply (lhRunRefCrop_split idx ptc)
  -- Hide all 14 non-descriptor atoms in 1-node `H1a` for the 14 loads (2 atoms total!).
  refine se_hide_mask [true] fun H1a hH1a => ?_
  dsimp only [listFilterBy, List.cons_append, List.nil_append] at hH1a ⊢
  dsimp only [LhRunCropPtrs.desc]
  iterate 14 sep_step
  simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hgn hgm hF hnc ht0 ht1 ht2
  simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hlb hfc hnp hpf hpof hef heo
  subst hgn hgm hF hnc ht0 ht1 ht2 hlb hfc hnp hpf hpof hef heo
  refine se_unpack_idx 1 rfl hH1a ?_; clear hH1a
  dsimp only [List.take, List.drop, List.cons_append, List.nil_append]
  sep_step from (lhRunRefAnn idx)
  -- Re-fold `lhRunCropTabs` before moving on!
  sep_apply (lhRunRefCrop_split idx ptc).symm
  have hfR0 := hfR 0
  have hfR1 := hfR 1
  sep_step
  -- Call 2 (Rect 0): unpack `H1`, keep ONLY `lhRunRectTabs 0` and `free hpA` visible.
  -- Currently Hs = [0:lhRunCropTabs, 1:H1, 2:refAnnTabs]
  refine se_unpack_idx 1 rfl hH1 ?_; clear hH1
  dsimp only [List.take, List.drop, List.cons_append, List.nil_append]
  -- Now Hs = [0:lhRunCropTabs, 1:lhRunRectTabs 0, 2:lhRunRectTabs 1, 3:free hpA, 4:free hpB, 5:refAnn]
  refine se_hide_mask [false, true, false, true, false, false] fun H2 hH2 => ?_
  dsimp only [listFilterBy, List.cons_append, List.nil_append] at hH2 ⊢
  sep_apply (lhRunRefRect_split idx.S.graph (lhRcD idx st 0) pr0)
  refine se_hide_mask [true] fun H2a hH2a => ?_
  dsimp only [listFilterBy, List.cons_append, List.nil_append] at hH2a ⊢
  dsimp only [LhRunRectPtrs.desc]
  iterate 12 sep_step
  simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hF hnc ht0 ht1 ht2 hlb
  simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hfc hnp hpf hpof hef heo
  subst hF hnc ht0 ht1 ht2 hlb hfc hnp hpf hpof hef heo
  refine se_unpack_idx 1 rfl hH2a ?_; clear hH2a
  dsimp only [List.take, List.drop, List.cons_append, List.nil_append]
  sep_step from (lhRunRefRect idx st 0)
  sep_apply (lhRunRefRect_split idx.S.graph (lhRcD idx st 0) pr0).symm
  sep_step
  -- Call 3 (Rect 1): unpack `H2`, keep ONLY `lhRunRectTabs 1` and `free hpB` visible.
  -- Currently Hs = [0:lhRunRectTabs 0, 1:H2, 2:refRect0]
  refine se_unpack_idx 1 rfl hH2 ?_; clear hH2
  dsimp only [List.take, List.drop, List.cons_append, List.nil_append]
  -- Now Hs = [0:lhRunRectTabs 0, 1:lhRunCropTabs, 2:lhRunRectTabs 1, 3:free hpB, 4:refAnn, 5:refRect0]
  refine se_hide_mask [false, false, true, true, false, false] fun H3 hH3 => ?_
  dsimp only [listFilterBy, List.cons_append, List.nil_append] at hH3 ⊢
  sep_apply (lhRunRefRect_split idx.S.graph (lhRcD idx st 1) pr1)
  refine se_hide_mask [true] fun H3a hH3a => ?_
  dsimp only [listFilterBy, List.cons_append, List.nil_append] at hH3a ⊢
  dsimp only [LhRunRectPtrs.desc]
  iterate 12 sep_step
  simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hF hnc ht0 ht1 ht2 hlb
  simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hfc hnp hpf hpof hef heo
  subst hF hnc ht0 ht1 ht2 hlb hfc hnp hpf hpof hef heo
  refine se_unpack_idx 1 rfl hH3a ?_; clear hH3a
  dsimp only [List.take, List.drop, List.cons_append, List.nil_append]
  sep_step from (lhRunRefRect idx st 1)
  sep_apply (lhRunRefRect_split idx.S.graph (lhRcD idx st 1) pr1).symm
  -- Unpack `H3` (index 1): only 6 compact atoms remain!
  refine se_unpack_idx 1 rfl hH3 ?_; clear hH3
  dsimp only [List.take, List.drop, List.cons_append, List.nil_append]
  rw [hQ]
  sep_step
  sep_exists ptc, pr0, pr1, hp, (⟨po, po_1, po_2⟩ : LhRunRefinePtrs)
  simp only [lhRunRefineTabs]
  sep_entail
  simp only [lhRunRefineCost]
  push_cast
  wr_omega

end MinorDecomp
