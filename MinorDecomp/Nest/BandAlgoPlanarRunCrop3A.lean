/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunCrop2B
public import MinorDecomp.Nest.BandAlgoGlueCrop
import MinorDecomp.Wall.L131CylEmitMath
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (a) Part 3A: Restriction Vertex and Edge Masks (`BandAlgoPlanarRunCrop3A`)

Implements `lpCropMasks`: computes `cr.vMask_g`, `cr.mCI0Old`, and `cr.eMask_g` via two calls to
`lcInnerVertMask` and one call to `layerMarkSideCells`, storing `[pVMask, pEMask, pMCI0Old]` at
`hp` and returning `hp + 3 + 2 * nG + mG`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. Pure Bridges for `vMask_g`, `eMask_g`, and `mCI0Old` -/

private lemma lpC3A_lcFlagsFin_map_val (M : NodeMap) (C : List (Fin M.F)) :
    lcFlagsFin M (C.map Fin.val) = C := by
  induction C with
  | nil => rfl
  | cons x xs _ => simp [lcFlagsFin, x.2]

private lemma lpC3A_alignBySide_eq (M : Map) (C : List (Fin M.F)) (f : Fin M.F) :
    alignCycleBySideDet M C (lcSideMaskDet M C f) = M.alignCycleToSide C f := by
  classical
  unfold alignCycleBySideDet Map.alignCycleToSide
  apply List.map_congr_left
  intro c _
  have hget : (lcSideMaskDet M C f).getD c.1 0 = if M.SameFaceSide C f c then 1 else 0 := by
    rw [List.getD_eq_getElem _ 0 (by simp [lcSideMaskDet, c.2])]
    simp [lcSideMaskDet]
  rw [hget]; split_ifs <;> simp_all

private lemma lpC3A_masks_eq (I : Lemma107PlanarInput) (hpre : I.Pre lemma107PlanarD)
    (hr0 : I.c + 1 < I.s) :
    let cr := planarCropDet I
    let shrunk := List.ofFn fun i : Fin I.R.cells.length => (I.T.shrunkFace I.arcChoice i).1
    let Fr0 := I.T.fullTrace I.hR (I.hN.grounded ⟨I.c + 1, hr0⟩)
      (I.hN.avoids_center ⟨I.c + 1, hr0⟩)
    let sideInR0 := lcSideMaskDet I.T.map.toMap Fr0 I.T.centerFlag
    let Ωr0 := (I.T.map.toMap.alignCycleToSide Fr0 I.T.centerFlag).map fun z => I.T.map.labN z.1 - 1
    closedInnerVertMask I.S.graph.n
      (innerSideVertMask I.S.graph.n I.R.cells shrunk (lcLabCodes I.T.map) cr.Ω_g cr.sideIn_g) [] =
      cr.vMask_g ∧
    closedInnerVertMask I.S.graph.n
      (innerSideVertMask I.S.graph.n I.R.cells shrunk (lcLabCodes I.T.map) Ωr0 sideInR0)
      (I.C ⟨I.c + 1, hr0⟩).verts = cr.mCI0Old ∧
    markSideCellsFold (I.R.cells.map Cell.edges) cr.sideIn_g shrunk I.R.cells.length
      (List.replicate I.S.graph.m 0) = cr.eMask_g := by
  have htr := lpCropTrace_ring_eq I hpre ⟨I.c + 1, hr0⟩
  have hring : lpRing I (I.c + 1) = I.C ⟨I.c + 1, hr0⟩ := by simp [lpRing, hr0]
  have hrawR0 : lcFlagsFin I.T.map (traceCycleDet (lpRing I (I.c + 1))
      (lcIsNodeFn I.T.map I.S.graph.n) (lcEdgeCellFn I.R.cells I.S.graph.m)
      (fun k a b => if hk : k < I.R.cells.length then
        if hc : k = I.R.center then 0 else ((I.T.cellData ⟨k, hk⟩ hc).chord a b).1 else 0)) =
      I.T.fullTrace I.hR (I.hN.grounded ⟨I.c + 1, hr0⟩)
        (I.hN.avoids_center ⟨I.c + 1, hr0⟩) := by
    rw [hring, htr.2.2.2.2]
    exact lpC3A_lcFlagsFin_map_val I.T.map _
  refine ⟨?_, ?_, ?_⟩
  · rw [closedInnerVertMask_nil]; rfl
  · dsimp only [planarCropDet]
    rw [hrawR0, lpC3A_alignBySide_eq, hring]; rfl
  · rw [markSideCellsFold_innerSideEdgeMask]; rfl

private lemma lpC3A_free_split (hp nG mG : ℕ) :
    Assn.free hp (3 + 2 * nG + mG) =
      Assn.list hp [0, 0, 0] * Assn.free (hp + 3) nG *
      Assn.free (hp + 3 + nG) mG * Assn.free (hp + 3 + nG + mG) nG := by
  have h3 : Assn.list hp [0, 0, 0] = Assn.free hp 3 := rfl
  rw [h3]
  symm; repeat rw [lpCS_fstep (by wr_omega)]
  congr 1; wr_omega

/-! ## 2. Sub-Procedure `lpCropMasks` (3 Calls: `lcInnerVertMask` × 2, `layerMarkSideCells`) -/

@[expose] public section

/-- Index for `lpCropMasksSpec`. -/
structure LpCropMasksInput where
  I : Lemma107PlanarInput
  hg : I.c + Wall.lemma106L I.p + 1 < I.s
  hr0 : I.c + 1 < I.s
  ptS : LpCropSetupPtrs
  ptO : LpCropOrientPtrs

/-- Computes `vMask_g`, `eMask_g`, `mCI0Old` into `[hp + 3 .. hp + 3 + 2*nG + mG)`, stores
`[pVMask, pEMask, pMCI0Old]` at `hp .. hp + 2`, and returns `hp + 3 + 2 * nG + mG`. -/
wram_def lpCropMasks (innerVertMaskP markSideCellsP : ℕ) (c, inPtr, pSD, pOD, hp) {
  a0 := mem[inPtr + 1]
  pCyl := inPtr + a0
  idx := 9 + c + 1
  aR0 := mem[pCyl + idx + 1]
  aR0N := mem[pCyl + idx + 2]
  pCr0V := pCyl + aR0
  nCr0V := aR0N - aR0
  pLbN := mem[pSD + 4]
  pVF := mem[pSD + 7]
  pVO := mem[pSD + 8]
  pEF := mem[pSD + 9]
  pEO := mem[pSD + 10]
  pShr := mem[pSD + 11]
  nc := mem[pSD + 16]
  nG := mem[pSD + 17]
  mG := mem[pSD + 18]
  F := mem[pSD + 19]
  lenFg := mem[pSD + 22]
  lenFr0 := mem[pSD + 23]
  pOnCg := mem[pOD]
  pSideG := mem[pOD + 1]
  pOnCr0 := mem[pOD + 2]
  pSideR0 := mem[pOD + 3]
  pOmR0 := mem[pOD + 4]
  pOmG := mem[pOD + 6]
  pVMask := hp + 3
  pEMask := pVMask + nG
  pMCI0 := pEMask + mG
  cur := pMCI0 + nG
  t := innerVertMaskP(pVF, pVO, nc, pShr, pLbN, F, pSideG, pOnCg, pOmG, lenFg, 0, 0, pVMask, nG)
  t := innerVertMaskP(pVF, pVO, nc, pShr, pLbN, F, pSideR0, pOnCr0, pOmR0, lenFr0, pCr0V, nCr0V, pMCI0, nG)
  t := markSideCellsP(pEF, pEO, nc, pSideG, pShr, pEMask, mG)
  mem[hp] := pVMask
  mem[hp + 1] := pEMask
  mem[hp + 2] := pMCI0
  return cur
}

def lpCropMasksSpace (I : Lemma107PlanarInput) : ℕ :=
  3 + 2 * I.S.graph.n + I.S.graph.m

def lpCropMasksCost (E : ℕ) : ℕ := 1500 * E + 1000

/-- Spec of `lpCropMasks` (owning only the touched tables of `pSD` and `pOD`). -/
def lpCropMasksSpec (w : ℕ) : Spec LpCropMasksInput where
  pre := fun x args =>
    let I := x.I
    let E := I.enc.length
    let F := I.T.map.F
    let cr := planarCropDet I
    let vss := I.R.cells.map Cell.verts
    let ess := I.R.cells.map Cell.edges
    let Fg := I.T.fullTrace I.hR (I.hN.grounded ⟨I.c + Wall.lemma106L I.p + 1, x.hg⟩)
      (I.hN.avoids_center ⟨I.c + Wall.lemma106L I.p + 1, x.hg⟩)
    let Fr0 := I.T.fullTrace I.hR (I.hN.grounded ⟨I.c + 1, x.hr0⟩)
      (I.hN.avoids_center ⟨I.c + 1, x.hr0⟩)
    let sideInR0 := lcSideMaskDet I.T.map.toMap Fr0 I.T.centerFlag
    let Ωr0 := (I.T.map.toMap.alignCycleToSide Fr0 I.T.centerFlag).map fun z => I.T.map.labN z.1 - 1
    ⨆ (inPtr : ℕ) (hp : ℕ),
      ⌜args = [I.c, inPtr, x.ptS.pSD, x.ptO.pOD, hp] ∧ I.Pre lemma107PlanarD ∧
        inPtr + E < 2 ^ w ∧
        x.ptS.pSD + 24 < 2 ^ w ∧ x.ptS.pLbN + F < 2 ^ w ∧
        x.ptS.pVF + E < 2 ^ w ∧ x.ptS.pVO + I.R.cells.length + 1 < 2 ^ w ∧
        x.ptS.pEF + E < 2 ^ w ∧ x.ptS.pEO + I.R.cells.length + 1 < 2 ^ w ∧
        x.ptS.pShrunk + I.R.cells.length < 2 ^ w ∧
        x.ptO.pOD + 17 < 2 ^ w ∧ x.ptO.pOnCg + F < 2 ^ w ∧ x.ptO.pSideG + F < 2 ^ w ∧
        x.ptO.pOnCr0 + F < 2 ^ w ∧ x.ptO.pSideR0 + F < 2 ^ w ∧
        x.ptO.pOmR0 + Fr0.length < 2 ^ w ∧ x.ptO.pOmG + Fg.length < 2 ^ w ∧
        hp + lpCropMasksSpace I < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list inPtr I.enc *
      Assn.list x.ptS.pSD (lpCropSetupDesc I x.ptS x.hg x.hr0) *
      Assn.list x.ptS.pLbN (tab F I.T.map.labN) *
      Assn.list x.ptS.pVF (vss.flatten ++ List.replicate (E - vss.flatten.length) 0) *
      Assn.list x.ptS.pVO (csrListOffs vss) *
      Assn.list x.ptS.pEF (ess.flatten ++ List.replicate (E - ess.flatten.length) 0) *
      Assn.list x.ptS.pEO (csrListOffs ess) *
      Assn.list x.ptS.pShrunk (List.ofFn fun i : Fin I.R.cells.length =>
        (I.T.shrunkFace I.arcChoice i).1) *
      Assn.list x.ptO.pOD (lpCropOrientDesc I x.ptO) *
      Assn.list x.ptO.pOnCg (cycleMarkArray I.T.map.toMap Fg) *
      Assn.list x.ptO.pSideG cr.sideIn_g *
      Assn.list x.ptO.pOnCr0 (cycleMarkArray I.T.map.toMap Fr0) *
      Assn.list x.ptO.pSideR0 sideInR0 *
      Assn.list x.ptO.pOmR0 Ωr0 *
      Assn.list x.ptO.pOmG cr.Ω_g *
      Assn.free hp (lpCropMasksSpace I)
  post := fun x args ret =>
    let I := x.I
    let E := I.enc.length
    let F := I.T.map.F
    let cr := planarCropDet I
    let vss := I.R.cells.map Cell.verts
    let ess := I.R.cells.map Cell.edges
    let Fg := I.T.fullTrace I.hR (I.hN.grounded ⟨I.c + Wall.lemma106L I.p + 1, x.hg⟩)
      (I.hN.avoids_center ⟨I.c + Wall.lemma106L I.p + 1, x.hg⟩)
    let Fr0 := I.T.fullTrace I.hR (I.hN.grounded ⟨I.c + 1, x.hr0⟩)
      (I.hN.avoids_center ⟨I.c + 1, x.hr0⟩)
    let sideInR0 := lcSideMaskDet I.T.map.toMap Fr0 I.T.centerFlag
    let Ωr0 := (I.T.map.toMap.alignCycleToSide Fr0 I.T.centerFlag).map fun z => I.T.map.labN z.1 - 1
    ⨆ (inPtr : ℕ) (hp : ℕ),
      let pVMask := hp + 3
      let pEMask := pVMask + I.S.graph.n
      let pMCI0 := pEMask + I.S.graph.m
      ⌜args = [I.c, inPtr, x.ptS.pSD, x.ptO.pOD, hp] ∧ ret = hp + lpCropMasksSpace I ∧
        (Assn.list hp [pVMask, pEMask, pMCI0] *
         Assn.list pVMask cr.vMask_g * Assn.list pEMask cr.eMask_g * Assn.list pMCI0 cr.mCI0Old ≤
           Assn.block hp (lpCropMasksSpace I))⌝ *
      Assn.list inPtr I.enc *
      Assn.list x.ptS.pSD (lpCropSetupDesc I x.ptS x.hg x.hr0) *
      Assn.list x.ptS.pLbN (tab F I.T.map.labN) *
      Assn.list x.ptS.pVF (vss.flatten ++ List.replicate (E - vss.flatten.length) 0) *
      Assn.list x.ptS.pVO (csrListOffs vss) *
      Assn.list x.ptS.pEF (ess.flatten ++ List.replicate (E - ess.flatten.length) 0) *
      Assn.list x.ptS.pEO (csrListOffs ess) *
      Assn.list x.ptS.pShrunk (List.ofFn fun i : Fin I.R.cells.length =>
        (I.T.shrunkFace I.arcChoice i).1) *
      Assn.list x.ptO.pOD (lpCropOrientDesc I x.ptO) *
      Assn.list x.ptO.pOnCg (cycleMarkArray I.T.map.toMap Fg) *
      Assn.list x.ptO.pSideG cr.sideIn_g *
      Assn.list x.ptO.pOnCr0 (cycleMarkArray I.T.map.toMap Fr0) *
      Assn.list x.ptO.pSideR0 sideInR0 *
      Assn.list x.ptO.pOmR0 Ωr0 *
      Assn.list x.ptO.pOmG cr.Ω_g *
      Assn.list hp [pVMask, pEMask, pMCI0] *
      Assn.list pVMask cr.vMask_g *
      Assn.list pEMask cr.eMask_g *
      Assn.list pMCI0 cr.mCI0Old

end

set_option maxHeartbeats 1200000 in
public theorem lpCropMasks_meets {w : ℕ} {prog : Program} {fn innerVertMaskP markSideCellsP : ℕ}
    (hp : prog.procs[fn]? = some (lpCropMasks innerVertMaskP markSideCellsP))
    (hIVM : Meets w prog innerVertMaskP ((lcInnerVertMaskSpec w).withCost fun x _ =>
      lcInnerVertMaskCost x))
    (hMSC : Meets w prog markSideCellsP ((layerMarkSideCellsSpec w).withCost fun x _ =>
      70 * x.1.flatten.length + 120 * x.1.length + 50)) :
    Meets w prog fn ((lpCropMasksSpec w).withCost fun x _ => lpCropMasksCost x.I.enc.length) := by
  sep_enter ⟨I, hg, hr0, ptS, ptO⟩ with
    hpre hinFit hpSD hpLb hpVF hpVO hpEF hpEO hpSh hpOD hpOCg hpSG hpOCr hpSR hpOR hpOG hhpFit hw2
  dsimp only [lpCropMasksCost]
  have hb := planarInputBounds I
  obtain ⟨rf⟩ := planarCropRunFacts_of_pre I hpre
  wr_set E := I.enc.length; wr_set F := I.T.map.F
  wr_set nG := I.S.graph.n; wr_set mG := I.S.graph.m; wr_set nc := I.R.cells.length
  wr_set cr := planarCropDet I with hcr_def
  wr_set Fg := I.T.fullTrace I.hR (I.hN.grounded ⟨I.c + Wall.lemma106L I.p + 1, hg⟩)
    (I.hN.avoids_center ⟨I.c + Wall.lemma106L I.p + 1, hg⟩) with hFg_def
  wr_set Fr0 := I.T.fullTrace I.hR (I.hN.grounded ⟨I.c + 1, hr0⟩)
    (I.hN.avoids_center ⟨I.c + 1, hr0⟩) with hFr0_def
  wr_set lG := Fg.length; wr_set lR := Fr0.length
  wr_set sideInR0 := lcSideMaskDet I.T.map.toMap Fr0 I.T.centerFlag with hsR0_def
  wr_set Ωr0 := (I.T.map.toMap.alignCycleToSide Fr0 I.T.centerFlag).map fun z => I.T.map.labN z.1 - 1 with hΩr0_def
  wr_set shrunk : List ℕ := List.ofFn fun i : Fin nc => (I.T.shrunkFace I.arcChoice i).1
  wr_set vss := I.R.cells.map Cell.verts; wr_set ess := I.R.cells.map Cell.edges
  wr_set cylPs := cylParts I.T I.hR I.arcChoice I.hN I.P with hcyl_def
  wr_set Cr0V := (I.C ⟨I.c + 1, hr0⟩).verts with hCr0_def
  have hE10 : 10 ≤ E := hb.hE_pos
  have hF_le : F ≤ E := hb.hF; have hnc_le : nc ≤ E := hb.hnc
  have hvfl_le : (I.R.cells.map Cell.verts).flatten.length ≤ E := hb.hverts_flat
  have hefl_le : (I.R.cells.map Cell.edges).flatten.length ≤ E := hb.hedges_flat
  have hefl_le' : ess.flatten.length ≤ E := hefl_le
  have hlG_le : lG ≤ E := le_trans rf.hrawG_len hF_le
  have hlR_le : lR ≤ E := le_trans rf.hrawR0_len hF_le
  have hCr0_le : Cr0V.length ≤ E := hb.hring_v ⟨I.c + 1, hr0⟩
  have hIpL : I.parts.length = 7 := hb.hparts_len
  have hE_enc : I.enc = encParts I.parts := rfl
  have hP0 : I.parts.getD 0 [] = encParts cylPs := by
    rw [hcyl_def]; exact (lpCO_parts_get I).1
  have hCpL : cylPs.length = 9 + 3 * I.s + 2 * I.K + nc := lpCS_cyl_len I
  have hCpE_ge : cylPs.length + 2 ≤ (encParts cylPs).length := by
    have := encParts_length cylPs; wr_omega
  have hCR0_v : cylPs.getD (9 + (I.c + 1)) [] = Cr0V := by
    simpa [cylPs, Cr0V] using cylParts_getD_ringVerts I.T I.hR I.arcChoice I.hN I.P ⟨I.c + 1, hr0⟩
  have hps0_le : partStart I.parts 0 + (encParts cylPs).length ≤ E := by
    have h := partStart_add_le I.parts (i := 0) (by wr_omega); rw [hP0] at h; dsimp only [E]; rw [hE_enc]; exact h
  have hpsR_le : partStart cylPs (9 + (I.c + 1)) + Cr0V.length ≤ (encParts cylPs).length := by
    have h := partStart_add_le cylPs (i := 9 + (I.c + 1)) (by wr_omega); rw [hCR0_v] at h; exact h
  have hpsR_succ : partStart cylPs (9 + (I.c + 1) + 1) = partStart cylPs (9 + (I.c + 1)) + Cr0V.length := by
    have h := partStart_succ cylPs (i := 9 + (I.c + 1)) (by wr_omega); rw [hCR0_v] at h; exact h
  have hshL : shrunk.length = nc := by simp [shrunk]
  have hshF : ∀ u ∈ shrunk, u < F := by
    intro u hu; simp [shrunk] at hu; rcases hu with ⟨i, rfl⟩; exact (I.T.shrunkFace I.arcChoice i).2
  have hsideGL : cr.sideIn_g.length = F := by
    rw [(lpCO_rawG_eq I hpre hg).2.1]; simp [lcSideMaskDet, F]
  have hsideR0L : sideInR0.length = F := by simp [sideInR0, lcSideMaskDet, F]
  have honCgL : (cycleMarkArray I.T.map.toMap Fg).length = F := by simp [cycleMarkArray, F]
  have honCr0L : (cycleMarkArray I.T.map.toMap Fr0).length = F := by simp [cycleMarkArray, F]
  have hΩgL : cr.Ω_g.length = lG := by
    have h := (lpCO_rawG_eq I hpre hg).2.2.2.2
    rw [← hcr_def] at h; rw [h]
    simp only [alignCycleBySideDet, lcOrientDir, List.length_map]
    split_ifs <;> simp [Map.reverseCycle, lG, Fg]
  have hΩr0L : Ωr0.length = lR := by simp [Ωr0, Map.alignCycleToSide, lR]
  have hvMaskL : cr.vMask_g.length = nG := by simp [cr, planarCropDet, innerSideVertMask, markListMask, nG]
  have heMaskL : cr.eMask_g.length = mG := by simp [cr, planarCropDet, innerSideEdgeMask, markListMask, mG]
  have hmCI0L : cr.mCI0Old.length = nG := by
    simp [cr, planarCropDet, closedInnerVertMask, orMasks, nG]
  have hsp : lpCropMasksSpace I = 3 + 2 * nG + mG := rfl
  have hhpW : hp_1 + 3 + 2 * nG + mG < 2 ^ w := by rw [hsp] at hhpFit; wr_omega
  obtain ⟨hvM_eq, hmCI_eq, heM_eq⟩ := lpC3A_masks_eq I hpre hr0
  have hshF_side : ∀ u ∈ shrunk, u < cr.sideIn_g.length := fun u hu => hsideGL ▸ hshF u hu
  have hessL : ess.length = nc := by simp [ess, nc]
  -- Freeze heavy terms before `sep_step` to avoid `whnf` unfolding
  dsimp only [lpCropSetupDesc, lpCropOrientDesc]
  rw [← hcr_def] at hvM_eq hmCI_eq heM_eq
  rw [← hFr0_def, ← hsR0_def, ← hΩr0_def, ← hCr0_def] at hmCI_eq
  rw [← hFg_def, ← hFr0_def, ← hcr_def]
  clear_value Fg Fr0 sideInR0 Ωr0 cr cylPs Cr0V
  -- Split `Assn.free hp_1` and padded flat arrays
  sep_apply (show Assn.free hp_1 (lpCropMasksSpace I) =
      Assn.list hp_1 [0, 0, 0] * Assn.free (hp_1 + 3) nG *
      Assn.free (hp_1 + 3 + nG) mG * Assn.free (hp_1 + 3 + nG + mG) nG from
    lpC3A_free_split hp_1 nG mG)
  sep_apply (show Assn.list ptS.pVF (vss.flatten ++ List.replicate (E - vss.flatten.length) 0) =
      Assn.list ptS.pVF vss.flatten *
      Assn.list (ptS.pVF + vss.flatten.length) (List.replicate (E - vss.flatten.length) 0) from
    Assn.list_append ptS.pVF _ _)
  sep_apply (show Assn.list ptS.pEF (ess.flatten ++ List.replicate (E - ess.flatten.length) 0) =
      Assn.list ptS.pEF ess.flatten *
      Assn.list (ptS.pEF + ess.flatten.length) (List.replicate (E - ess.flatten.length) 0) from
    Assn.list_append ptS.pEF _ _)
  -- Read `pCyl` and focus `encParts cylPs`
  sep_step
  have ha0' : a0 = partStart I.parts 0 := ha0.trans (lpCO_enc_part_get I.parts (i := 0) (by wr_omega) rfl _)
  subst ha0'; clear ha0
  sep_step; subst hpCyl
  sep_apply (show Assn.list inPtr I.enc =
      Assn.list inPtr (I.enc.take (partStart I.parts 0)) *
      Assn.list (inPtr + partStart I.parts 0) (encParts cylPs) *
      Assn.list (inPtr + partStart I.parts 0 + (encParts cylPs).length)
        (I.enc.drop (partStart I.parts 0 + (encParts cylPs).length)) by
    simpa only [hE_enc, hP0] using lp_encParts_focus inPtr I.parts (i := 0) (by wr_omega))
  -- Read `idx`, `aR0`, `aR0N`, `pCr0V`, `nCr0V`
  sep_step
  have hidx_eq : idx = 9 + (I.c + 1) := by wr_omega
  subst hidx_eq; clear hidx
  sep_step
  have haR0' : aR0 = partStart cylPs (9 + (I.c + 1)) :=
    haR0.trans (lpCO_enc_part_get cylPs (i := 9 + (I.c + 1)) (by wr_omega) (by wr_omega) _)
  subst haR0'; clear haR0
  sep_step
  have haR0N' : aR0N = partStart cylPs (9 + (I.c + 1) + 1) :=
    haR0N.trans (lpCO_enc_part_get cylPs (i := 9 + (I.c + 1) + 1) (by wr_omega) (by wr_omega) _)
  subst haR0N'; clear haR0N
  sep_step; subst hpCr0V
  sep_step
  have hnCr0V' : nCr0V = Cr0V.length := by wr_omega
  subst hnCr0V'; clear hnCr0V
  -- Focus `Cr0V` inside `encParts cylPs`
  wr_set pCyl0 := inPtr + partStart I.parts 0
  wr_set sR := partStart cylPs (9 + (I.c + 1))
  sep_apply (show Assn.list pCyl0 (encParts cylPs) =
      Assn.list pCyl0 ((encParts cylPs).take sR) *
      Assn.list (pCyl0 + sR) Cr0V *
      Assn.list (pCyl0 + sR + Cr0V.length) ((encParts cylPs).drop (sR + Cr0V.length)) by
    simpa only [hCR0_v, sR] using lp_encParts_focus pCyl0 cylPs (i := 9 + (I.c + 1)) (by wr_omega))
  -- Read `pSD` and `pOD` fields
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpLbN; subst hpLbN
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpVF_1; subst hpVF_1
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpVO_1; subst hpVO_1
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpEF_1; subst hpEF_1
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpEO_1; subst hpEO_1
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpShr; subst hpShr
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hnc_1; subst hnc_1
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hnG_1; subst hnG_1
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hmG_1; subst hmG_1
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hF_1; subst hF_1
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hlenFg; subst hlenFg
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hlenFr0; subst hlenFr0
  sep_step; simp only [List.getElem_cons_zero] at hpOnCg; subst hpOnCg
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpSideG; subst hpSideG
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpOnCr0; subst hpOnCr0
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpSideR0; subst hpSideR0
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpOmR0; subst hpOmR0
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpOmG; subst hpOmG
  -- Compute `pVMask, pEMask, pMCI0, cur`
  sep_step; sep_step; sep_step; sep_step
  have hpEM_eq : pEMask = hp_1 + 3 + nG := by wr_omega
  subst hpEM_eq
  have hpMC_eq : pMCI0 = hp_1 + 3 + nG + mG := by wr_omega
  subst hpMC_eq
  have hcur_eq : cur = hp_1 + 3 + nG + mG + nG := by wr_omega
  subst hcur_eq
  -- Call 1: `vMask_g`
  sep_apply (show Assn.list ptO.pOmG cr.Ω_g = Assn.list ptO.pOmG cr.Ω_g * Assn.list 0 [] by simp)
  sep_step from (⟨I.T.map, I.R.cells, shrunk, cr.sideIn_g, cycleMarkArray I.T.map.toMap Fg,
    cr.Ω_g, [], nG⟩ : InnerVertMaskInput)
  rw [hvM_eq]
  -- Call 2: `mCI0Old`
  sep_step from (⟨I.T.map, I.R.cells, shrunk, sideInR0, cycleMarkArray I.T.map.toMap Fr0,
    Ωr0, Cr0V, nG⟩ : InnerVertMaskInput)
  rw [hmCI_eq]
  -- Call 3: `eMask_g`
  sep_apply (show Assn.free (hp_1 + 3 + nG) mG = Assn.list (hp_1 + 3 + nG) (List.replicate mG 0) from rfl)
  sep_step from (ess, cr.sideIn_g, shrunk, List.replicate mG 0)
  rw [hessL, heM_eq]
  -- Unfocus `Cr0V` and `encParts cylPs` and rejoin `pVF`, `pEF`
  sep_apply (show Assn.list pCyl0 ((encParts cylPs).take sR) *
      Assn.list (pCyl0 + sR) Cr0V *
      Assn.list (pCyl0 + sR + Cr0V.length) ((encParts cylPs).drop (sR + Cr0V.length)) =
      Assn.list pCyl0 (encParts cylPs) by
    simpa only [hCR0_v, sR] using (lp_encParts_focus pCyl0 cylPs (i := 9 + (I.c + 1)) (by wr_omega)).symm)
  sep_apply (show Assn.list inPtr (I.enc.take (partStart I.parts 0)) *
      Assn.list pCyl0 (encParts cylPs) *
      Assn.list (pCyl0 + (encParts cylPs).length)
        (I.enc.drop (partStart I.parts 0 + (encParts cylPs).length)) =
      Assn.list inPtr I.enc by
    simpa only [hE_enc, hP0, pCyl0] using (lp_encParts_focus inPtr I.parts (i := 0) (by wr_omega)).symm)
  sep_apply (show Assn.list ptS.pVF vss.flatten *
      Assn.list (ptS.pVF + vss.flatten.length) (List.replicate (E - vss.flatten.length) 0) =
      Assn.list ptS.pVF (vss.flatten ++ List.replicate (E - vss.flatten.length) 0) from
    (Assn.list_append ptS.pVF _ _).symm)
  sep_apply (show Assn.list ptS.pEF ess.flatten *
      Assn.list (ptS.pEF + ess.flatten.length) (List.replicate (E - ess.flatten.length) 0) =
      Assn.list ptS.pEF (ess.flatten ++ List.replicate (E - ess.flatten.length) 0) from
    (Assn.list_append ptS.pEF _ _).symm)
  sep_apply (show Assn.list 0 [] = (1 : Assn) from rfl)
  -- Store descriptor words `[pVMask, pEMask, pMCI0]`
  sep_step; dsimp only [List.set_cons_zero]
  sep_step; dsimp only [List.set_cons_succ, List.set_cons_zero]
  sep_step; dsimp only [List.set_cons_succ, List.set_cons_zero]
  -- Block witness
  wr_set pVM := hp_1 + 3
  wr_set pEM := pVM + nG
  wr_set pMC := pEM + mG
  have hM_blk : Assn.list hp_1 [pVM, pEM, pMC] *
      Assn.list pVM cr.vMask_g * Assn.list pEM cr.eMask_g * Assn.list pMC cr.mCI0Old ≤
      Assn.block hp_1 (lpCropMasksSpace I) := by
    have h0 : Assn.list hp_1 [pVM, pEM, pMC] ≤ Assn.block hp_1 3 := Assn.list_le_block rfl
    have h1 : Assn.list pVM cr.vMask_g ≤ Assn.block pVM nG := Assn.list_le_block hvMaskL
    have h2 : Assn.list pEM cr.eMask_g ≤ Assn.block pEM mG := Assn.list_le_block heMaskL
    have h3 : Assn.list pMC cr.mCI0Old ≤ Assn.block pMC nG := Assn.list_le_block hmCI0L
    rw [show lpCropMasksSpace I = 3 + nG + mG + nG by rw [hsp]; wr_omega]
    exact lpCS_bstep' (lpCS_bstep' (lpCS_bstep' h0 h1 (by wr_omega)) h2 (by wr_omega)) h3 (by wr_omega)
  refine SE.ret (v := hp_1 + 3 + nG + mG + nG) (EvalsTo.reg _) rfl rfl ?_
  dsimp only [Expr.size, Spec.withCost, lpCropMasksSpec]
  refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.le_iSup_of inPtr (Assn.le_iSup_of hp_1 le_rfl)) le_rfl)
  dsimp only [lpCropSetupDesc, lpCropOrientDesc]
  rw [← hFg_def, ← hFr0_def, ← hsR0_def, ← hΩr0_def, ← hcr_def]
  sep_entail
  all_goals (try unfold lcInnerVertMaskCost; try simp only [List.length_nil]; wr_omega)

end MinorDecomp
