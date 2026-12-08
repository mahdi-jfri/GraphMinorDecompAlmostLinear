/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereChordPiecesLeafSpecs
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereChordPathsWFacts
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereLevelPrepRays
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d), Item 1f: Table Splits, Pointer Fit Helpers, and Block Collapses for `lhRunSphChordPathsW`

Pure separation-logic and arithmetic helpers supporting `lhRunSphChordPathsW_meets`
(`Nest/BandAlgoLetterHandleRunSphereChordPathsW.lean`):

1. Read-only table splits (`cpwInputTabs_split`, `cpwCropTabs_split`, `cpwRect0Tabs_split`,
   `cpwRect1Tabs_split`) exposing only the lists read by `lhRunSphChordPathsW` and framing the rest.
2. Workspace split (`cpw_free_split`) partitioning `Assn.free hp space` into the 11 contiguous
   regions used by the five calls.
3. Radial pointer fit lemmas (`cpw_radVFit`, `cpw_radEFit`) inside `pRayBuf .. pRayBuf + rayOff8`.
4. Zero-drop block collapse (`cpw_paths4_le_block`, `cpw_junk_le_block`) showing that the four
   emitted chord paths together with all temporary buffers lie in `Assn.block hp (ret - hp)`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

attribute [local irreducible] letterHandleCropDet letterHandleRectDet

@[expose] public section

/-! ## 1. Read-Only Table Splits -/

/-- Unused input tables framed across `lhRunSphChordPathsW`. -/
noncomputable def cpwInputRest (idx : Lemma107Idx) (pt : LhRunInputPtrs) : Assn :=
  Assn.list pt.linkPtr idx.linkEnc * Assn.list pt.gapPtr idx.gapEnc

/-- Unused Stage (a) restriction tables framed across `lhRunSphChordPathsW`. -/
noncomputable def cpwCropRest (idx : Lemma107Idx) (pt : LhRunCropPtrs) : Assn :=
  let cr := letterHandleCropDet idx; let rc := cr.ring
  let r0Verts := (lhRing idx (idx.c + 1)).verts.map fun v => rc.vInv.getD v 0
  let ops := rc.outerCells.map Cell.ports
  let ovs := rc.outerCells.map Cell.verts
  let oes := rc.outerCells.map Cell.edges
  Assn.list pt.pOutT0 (mapT0Table rc.M_out.toMap) *
  Assn.list pt.pOutT1 (mapT1Table rc.M_out.toMap) *
  Assn.list pt.pOutT2 (mapT2Table rc.M_out.toMap) *
  Assn.list pt.pOutLb (nodeMapLabEnc rc.M_out) *
  Assn.list pt.pOCFace (rc.outerCells.map Cell.face) *
  Assn.list pt.pOCNp (rc.outerCells.map fun c => c.ports.length) *
  Assn.list pt.pOCPF ops.flatten * Assn.list pt.pOCPO (csrListOffs ops) *
  Assn.list pt.pOCVF ovs.flatten * Assn.list pt.pOCVO (csrListOffs ovs) *
  Assn.list pt.pOCEF oes.flatten * Assn.list pt.pOCEO (csrListOffs oes) *
  Assn.list pt.pSgG rc.S_g.graph.encode * Assn.list pt.pSgSites rc.S_g.sites *
  Assn.list pt.pXSubA (cr.X_sub 0) * Assn.list pt.pYSubA (cr.Y_sub 0) *
  Assn.list pt.pXSubB (cr.X_sub 1) * Assn.list pt.pYSubB (cr.Y_sub 1) *
  Assn.list pt.pPcropB (cr.P_crop 1).encode *
  Assn.list pt.pR0Verts r0Verts * Assn.list pt.pMCI0 rc.mCI0 *
  Assn.list pt.pKeptV rc.keptV * Assn.list pt.pKeptE rc.keptE *
  Assn.list pt.pOmG rc.Ω_g * Assn.list pt.pVMask rc.vMask_g * Assn.list pt.pEMask rc.eMask_g

/-- Unused Stage (b) rectangle-0 tables framed across `lhRunSphChordPathsW`. -/
def cpwRect0Rest (G : Graph) (rc : LetterCrossRectDet) (pt : LhRunRectPtrs) : Assn :=
  let ops := rc.rectCells.map Cell.ports
  let ovs := rc.rectCells.map Cell.verts
  let oes := rc.rectCells.map Cell.edges
  Assn.list pt.pZl rc.Zl * Assn.list pt.pZMask (markListMask G.n rc.Zl) *
  Assn.list pt.pRectT0 (mapT0Table rc.M_rect.toMap) *
  Assn.list pt.pRectT1 (mapT1Table rc.M_rect.toMap) *
  Assn.list pt.pRectT2 (mapT2Table rc.M_rect.toMap) *
  Assn.list pt.pRectLb (nodeMapLabEnc rc.M_rect) *
  Assn.list pt.pRCFace (rc.rectCells.map Cell.face) *
  Assn.list pt.pRCNp (rc.rectCells.map fun c => c.ports.length) *
  Assn.list pt.pRCPF ops.flatten * Assn.list pt.pRCPO (csrListOffs ops) *
  Assn.list pt.pRCVF ovs.flatten * Assn.list pt.pRCVO (csrListOffs ovs) *
  Assn.list pt.pRCEF oes.flatten * Assn.list pt.pRCEO (csrListOffs oes) *
  Assn.list pt.pRVMask rc.rectVMask * Assn.list pt.pREMask rc.rectEMask *
  Assn.list pt.pInX rc.inX * Assn.list pt.pInR rc.inR *
  Assn.list pt.pInY rc.inY * Assn.list pt.pInL rc.inL

/-- Unused Stage (b) rectangle-1 tables framed across `lhRunSphChordPathsW`. -/
def cpwRect1Rest (G : Graph) (rc : LetterCrossRectDet) (pt : LhRunRectPtrs) : Assn :=
  Assn.list pt.pRailsS (Transaction.mk rc.rails_S).encode * cpwRect0Rest G rc pt

end

public section

theorem cpwInputTabs_split (idx : Lemma107Idx) (pt : LhRunInputPtrs) :
    lhRunInputTabs idx pt = Assn.list pt.cylPtr idx.cylEnc * cpwInputRest idx pt := by
  unfold lhRunInputTabs cpwInputRest; ac_rfl

theorem cpwCropTabs_split (idx : Lemma107Idx) (pt : LhRunCropPtrs) :
    lhRunCropTabs idx pt =
      Assn.list pt.pDesc (pt.desc idx) *
      Assn.list pt.pPcropA ((letterHandleCropDet idx).P_crop 0).encode *
      Assn.list pt.pOmMask (letterHandleCropDet idx).ring.omMask *
      Assn.list pt.pB0 (letterHandleCropDet idx).ring.b0 *
      cpwCropRest idx pt := by
  unfold lhRunCropTabs cpwCropRest; dsimp only; ac_rfl

theorem cpwRect0Tabs_split (G : Graph) (rc : LetterCrossRectDet) (pt : LhRunRectPtrs) :
    lhRunRectTabs G rc pt =
      Assn.list pt.pDesc (pt.desc rc) * Assn.list pt.pSelAll rc.selAll *
      Assn.list pt.pRailsS (Transaction.mk rc.rails_S).encode *
      cpwRect0Rest G rc pt := by
  unfold lhRunRectTabs cpwRect0Rest; dsimp only; ac_rfl

theorem cpwRect1Tabs_split (G : Graph) (rc : LetterCrossRectDet) (pt : LhRunRectPtrs) :
    lhRunRectTabs G rc pt =
      Assn.list pt.pDesc (pt.desc rc) * Assn.list pt.pSelAll rc.selAll *
      cpwRect1Rest G rc pt := by
  rw [cpwRect0Tabs_split]; unfold cpwRect1Rest; ac_rfl

/-! ## 2. Workspace Split and Radial Pointer Fits -/

/-- Partition `Assn.free hp space` into the 11 contiguous buffers used by `lhRunSphChordPathsW`. -/
theorem cpw_free_split (hp N rayOff8 lenC space : ℕ)
    (hFit : 121 + N + rayOff8 + 4 * (2 * lenC + 1) ≤ space) :
    let pMask := hp + 79
    let pAx := pMask + N
    let pCont := pAx + 8
    let pF := pCont + 8
    let pPos := pF + 8
    let pAv := pPos + 8
    let pArcLens := pAv + 6
    let pRayBuf := pArcLens + 4
    let pArcBuf := pRayBuf + rayOff8
    let pWBuf := pArcBuf + 4 * (2 * lenC + 1)
    let joinCap := space - (121 + N + rayOff8 + 4 * (2 * lenC + 1))
    Assn.free hp space =
      Assn.free hp 79 *
      Assn.list pMask (List.replicate N 0) *
      Assn.free pAx 8 *
      Assn.free pCont 8 *
      Assn.free pF 8 *
      Assn.free pPos 8 *
      Assn.free pAv 6 *
      Assn.free pArcLens 4 *
      Assn.free pRayBuf rayOff8 *
      Assn.free pArcBuf (4 * (2 * lenC + 1)) *
      Assn.free pWBuf joinCap := by
  dsimp only
  have h1 : Assn.free hp space = Assn.free hp 79 * Assn.free (hp + 79) (space - 79) := by
    rw [← lhRunSph_free_peel]; congr 1; wr_omega
  have h2 : Assn.free (hp + 79) (space - 79) =
      Assn.free (hp + 79) N * Assn.free (hp + 79 + N) (space - (79 + N)) := by
    rw [← lhRunSph_free_peel]; congr 1; wr_omega
  have h3 : Assn.free (hp + 79 + N) (space - (79 + N)) =
      Assn.free (hp + 79 + N) 8 * Assn.free (hp + 79 + N + 8) (space - (87 + N)) := by
    rw [← lhRunSph_free_peel]; congr 1; wr_omega
  have h4 : Assn.free (hp + 79 + N + 8) (space - (87 + N)) =
      Assn.free (hp + 79 + N + 8) 8 * Assn.free (hp + 79 + N + 8 + 8) (space - (95 + N)) := by
    rw [← lhRunSph_free_peel]; congr 1; wr_omega
  have h5 : Assn.free (hp + 79 + N + 8 + 8) (space - (95 + N)) =
      Assn.free (hp + 79 + N + 8 + 8) 8 *
        Assn.free (hp + 79 + N + 8 + 8 + 8) (space - (103 + N)) := by
    rw [← lhRunSph_free_peel]; congr 1; wr_omega
  have h6 : Assn.free (hp + 79 + N + 8 + 8 + 8) (space - (103 + N)) =
      Assn.free (hp + 79 + N + 8 + 8 + 8) 8 *
        Assn.free (hp + 79 + N + 8 + 8 + 8 + 8) (space - (111 + N)) := by
    rw [← lhRunSph_free_peel]; congr 1; wr_omega
  have h7 : Assn.free (hp + 79 + N + 8 + 8 + 8 + 8) (space - (111 + N)) =
      Assn.free (hp + 79 + N + 8 + 8 + 8 + 8) 6 *
        Assn.free (hp + 79 + N + 8 + 8 + 8 + 8 + 6) (space - (117 + N)) := by
    rw [← lhRunSph_free_peel]; congr 1; wr_omega
  have h8 : Assn.free (hp + 79 + N + 8 + 8 + 8 + 8 + 6) (space - (117 + N)) =
      Assn.free (hp + 79 + N + 8 + 8 + 8 + 8 + 6) 4 *
        Assn.free (hp + 79 + N + 8 + 8 + 8 + 8 + 6 + 4) (space - (121 + N)) := by
    rw [← lhRunSph_free_peel]; congr 1; wr_omega
  have h9 : Assn.free (hp + 79 + N + 8 + 8 + 8 + 8 + 6 + 4) (space - (121 + N)) =
      Assn.free (hp + 79 + N + 8 + 8 + 8 + 8 + 6 + 4) rayOff8 *
        Assn.free (hp + 79 + N + 8 + 8 + 8 + 8 + 6 + 4 + rayOff8) (space - (121 + N + rayOff8)) := by
    rw [← lhRunSph_free_peel]; congr 1; wr_omega
  have h10 : Assn.free (hp + 79 + N + 8 + 8 + 8 + 8 + 6 + 4 + rayOff8) (space - (121 + N + rayOff8)) =
      Assn.free (hp + 79 + N + 8 + 8 + 8 + 8 + 6 + 4 + rayOff8) (4 * (2 * lenC + 1)) *
        Assn.free (hp + 79 + N + 8 + 8 + 8 + 8 + 6 + 4 + rayOff8 + 4 * (2 * lenC + 1))
          (space - (121 + N + rayOff8 + 4 * (2 * lenC + 1))) := by
    rw [← lhRunSph_free_peel]; congr 1; wr_omega
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  have hfreeN : Assn.free (hp + 79) N = Assn.list (hp + 79) (List.replicate N 0) := rfl
  rw [hfreeN]
  ac_rfl

/-- Every copied radial vertex array fits below `2 ^ w` when `pRayBuf + rayOff8 < 2 ^ w`. -/
theorem cpw_radVFit (pIn : LhRunSphPrepRaysInput) (pRayBuf w : ℕ)
    (hBuf : pRayBuf + lhRunSphPrepRayOff pIn 8 < 2 ^ w) :
    ∀ j < 8,
      (lhRunSphPrepRadVPtrs pIn pRayBuf).getD j 0 +
        ((lhRunSphPrepRads pIn).getD j ⟨[], []⟩).verts.length < 2 ^ w := by
  intro j hj
  have hR8 : (lhRunSphPrepRads pIn).length = 8 := rfl
  have hstep : lhRunSphPrepRayOff pIn (j + 1) ≤ lhRunSphPrepRayOff pIn 8 := by
    dsimp only [lhRunSphPrepRayOff]
    have hsub : ((lhRunSphPrepRads pIn).map fun P => P.verts.length + P.edges.length).take (j + 1) <+:
        ((lhRunSphPrepRads pIn).map fun P => P.verts.length + P.edges.length).take 8 :=
      List.take_prefix_take_left (show j + 1 ≤ 8 by wr_omega)
    have hle : ((((lhRunSphPrepRads pIn).take (j + 1)).map fun P => P.verts.length + P.edges.length).sum) ≤
        ((((lhRunSphPrepRads pIn).take 8).map fun P => P.verts.length + P.edges.length).sum) := by
      rw [List.map_take, List.map_take]
      exact List.Sublist.sum_le_sum hsub.sublist fun _ _ => Nat.zero_le _
    wr_omega
  have hsucc : lhRunSphPrepRayOff pIn (j + 1) =
      lhRunSphPrepRayOff pIn j +
        (((lhRunSphPrepRads pIn).getD j ⟨[], []⟩).verts.length +
          ((lhRunSphPrepRads pIn).getD j ⟨[], []⟩).edges.length) := by
    dsimp only [lhRunSphPrepRayOff]
    rw [List.take_succ_eq_append_getElem (by rw [hR8]; exact hj), List.map_append,
      List.map_singleton, List.sum_append, List.sum_singleton,
      List.getD_eq_getElem _ _ (by rw [hR8]; exact hj)]
    wr_omega
  have hVP : (lhRunSphPrepRadVPtrs pIn pRayBuf).getD j 0 =
      pRayBuf + lhRunSphPrepRayOff pIn j := by
    rw [List.getD_eq_getElem _ _ (by simp [lhRunSphPrepRadVPtrs]; wr_omega)]
    simp [lhRunSphPrepRadVPtrs]
  rw [hVP]; wr_omega

/-- Every copied radial edge array fits below `2 ^ w` when `pRayBuf + rayOff8 < 2 ^ w`. -/
theorem cpw_radEFit (pIn : LhRunSphPrepRaysInput) (pRayBuf w : ℕ)
    (hBuf : pRayBuf + lhRunSphPrepRayOff pIn 8 < 2 ^ w) :
    ∀ j < 8,
      (lhRunSphPrepRadEPtrs pIn pRayBuf).getD j 0 +
        ((lhRunSphPrepRads pIn).getD j ⟨[], []⟩).edges.length < 2 ^ w := by
  intro j hj
  have hR8 : (lhRunSphPrepRads pIn).length = 8 := rfl
  have hstep : lhRunSphPrepRayOff pIn (j + 1) ≤ lhRunSphPrepRayOff pIn 8 := by
    dsimp only [lhRunSphPrepRayOff]
    have hsub : ((lhRunSphPrepRads pIn).map fun P => P.verts.length + P.edges.length).take (j + 1) <+:
        ((lhRunSphPrepRads pIn).map fun P => P.verts.length + P.edges.length).take 8 :=
      List.take_prefix_take_left (show j + 1 ≤ 8 by wr_omega)
    have hle : ((((lhRunSphPrepRads pIn).take (j + 1)).map fun P => P.verts.length + P.edges.length).sum) ≤
        ((((lhRunSphPrepRads pIn).take 8).map fun P => P.verts.length + P.edges.length).sum) := by
      rw [List.map_take, List.map_take]
      exact List.Sublist.sum_le_sum hsub.sublist fun _ _ => Nat.zero_le _
    wr_omega
  have hsucc : lhRunSphPrepRayOff pIn (j + 1) =
      lhRunSphPrepRayOff pIn j +
        (((lhRunSphPrepRads pIn).getD j ⟨[], []⟩).verts.length +
          ((lhRunSphPrepRads pIn).getD j ⟨[], []⟩).edges.length) := by
    dsimp only [lhRunSphPrepRayOff]
    rw [List.take_succ_eq_append_getElem (by rw [hR8]; exact hj), List.map_append,
      List.map_singleton, List.sum_append, List.sum_singleton,
      List.getD_eq_getElem _ _ (by rw [hR8]; exact hj)]
    wr_omega
  have hEP : (lhRunSphPrepRadEPtrs pIn pRayBuf).getD j 0 =
      pRayBuf + lhRunSphPrepRayOff pIn j + ((lhRunSphPrepRads pIn).getD j ⟨[], []⟩).verts.length := by
    rw [List.getD_eq_getElem _ _ (by simp [lhRunSphPrepRadEPtrs]; wr_omega)]
    simp [lhRunSphPrepRadEPtrs]
  rw [hEP]; wr_omega

/-! ## 3. Zero-Drop Block Collapses -/

/-- The 4 tightly packed chord paths occupy `Assn.block pBuf usedW`. -/
theorem cpw_paths4_le_block (x : LhRunSphChordJoin4WInput) (pBuf : ℕ) :
    lhRunSphChordPathsWAssn x pBuf ≤ Assn.block pBuf (lhRunSphChordPathsWUsed x) := by
  have h := lhRunSphChordPathsWAssn_le_block { x with cap := lhRunSphChordPathsWUsed x } pBuf le_rfl
  dsimp only [lhRunSphChordPathsWUsed, lhRunSphChordPathsWAssn, lhRunSphChordPathsW4] at h ⊢
  have h0 : Assn.free (pBuf + ((lcChordPathDet (x.rads.getD 2 ⟨[], []⟩) (x.ax.getD 2 0) (x.fs.getD 2 0) x.ar.1
      (x.rads.getD 1 ⟨[], []⟩) (x.ax.getD 1 0) (x.fs.getD 1 0)).verts.length +
      (lcChordPathDet (x.rads.getD 2 ⟨[], []⟩) (x.ax.getD 2 0) (x.fs.getD 2 0) x.ar.1
      (x.rads.getD 1 ⟨[], []⟩) (x.ax.getD 1 0) (x.fs.getD 1 0)).edges.length +
      ((lcChordPathDet (x.rads.getD 5 ⟨[], []⟩) (x.ax.getD 5 0) (x.fs.getD 5 0) x.ar.2.1
      (x.rads.getD 3 ⟨[], []⟩) (x.ax.getD 3 0) (x.fs.getD 3 0)).verts.length +
      (lcChordPathDet (x.rads.getD 5 ⟨[], []⟩) (x.ax.getD 5 0) (x.fs.getD 5 0) x.ar.2.1
      (x.rads.getD 3 ⟨[], []⟩) (x.ax.getD 3 0) (x.fs.getD 3 0)).edges.length) +
      ((lcChordPathDet (x.rads.getD 7 ⟨[], []⟩) (x.ax.getD 7 0) (x.fs.getD 7 0) x.ar.2.2.1
      (x.rads.getD 4 ⟨[], []⟩) (x.ax.getD 4 0) (x.fs.getD 4 0)).verts.length +
      (lcChordPathDet (x.rads.getD 7 ⟨[], []⟩) (x.ax.getD 7 0) (x.fs.getD 7 0) x.ar.2.2.1
      (x.rads.getD 4 ⟨[], []⟩) (x.ax.getD 4 0) (x.fs.getD 4 0)).edges.length) +
      ((lcChordPathDet (x.rads.getD 0 ⟨[], []⟩) (x.ax.getD 0 0) (x.fs.getD 0 0) x.ar.2.2.2
      (x.rads.getD 6 ⟨[], []⟩) (x.ax.getD 6 0) (x.fs.getD 6 0)).verts.length +
      (lcChordPathDet (x.rads.getD 0 ⟨[], []⟩) (x.ax.getD 0 0) (x.fs.getD 0 0) x.ar.2.2.2
      (x.rads.getD 6 ⟨[], []⟩) (x.ax.getD 6 0) (x.fs.getD 6 0)).edges.length))) 0 = (1 : Assn) := rfl
  rw [Nat.sub_self, h0, mul_one] at h
  exact h

/-- All temporary scratch buffers from `hp` up to `pWBuf` collapse into `Assn.block hp (pWBuf - hp)`. -/
theorem cpw_junk_le_block (pIn : LhRunSphPrepRaysInput)
    (hCapEq : pIn.cap = lhRunSphPrepRayOff pIn 8)
    (hp N : ℕ) (ax conts fs pos : List ℕ) (ar : Path × Path × Path × Path)
    (hAx8 : ax.length = 8) (hC8 : conts.length = 8) (hF8 : fs.length = 8) (hP8 : pos.length = 8)
    (hAr1 : ar.1.verts.length ≤ (lhRunSphPrepRing pIn).verts.length + 1 ∧
      ar.1.edges.length ≤ (lhRunSphPrepRing pIn).verts.length)
    (hAr2 : ar.2.1.verts.length ≤ (lhRunSphPrepRing pIn).verts.length + 1 ∧
      ar.2.1.edges.length ≤ (lhRunSphPrepRing pIn).verts.length)
    (hAr3 : ar.2.2.1.verts.length ≤ (lhRunSphPrepRing pIn).verts.length + 1 ∧
      ar.2.2.1.edges.length ≤ (lhRunSphPrepRing pIn).verts.length)
    (hAr4 : ar.2.2.2.verts.length ≤ (lhRunSphPrepRing pIn).verts.length + 1 ∧
      ar.2.2.2.edges.length ≤ (lhRunSphPrepRing pIn).verts.length) :
    let Ci := lhRunSphPrepRing pIn
    let rads := lhRunSphPrepRads pIn
    let rayOff8 := lhRunSphPrepRayOff pIn 8
    let pMask := hp + 79
    let pAx := pMask + N
    let pCont := pAx + 8
    let pF := pCont + 8
    let pPos := pF + 8
    let pAv := pPos + 8
    let pArcLens := pAv + 6
    let pRayBuf := pArcLens + 4
    let pArcBuf := pRayBuf + rayOff8
    Assn.list hp [pRayBuf, pRayBuf + Ci.verts.length, Ci.verts.length] *
    Assn.list (hp + 3) (lhRunSphPrepRadVPtrs pIn pRayBuf) *
    Assn.list (hp + 11) ((rads.map Path.verts).map List.length) *
    Assn.list (hp + 19) (lhRunSphPrepRadEPtrs pIn pRayBuf) *
    Assn.list (hp + 27) (lhRunSphPrepBVals pIn) *
    Assn.block (hp + 35) 44 *
    Assn.list pMask (List.replicate N 0) *
    Assn.list pAx ax *
    Assn.list pCont conts *
    Assn.list pF fs *
    Assn.list pPos pos *
    Assn.block pAv 6 *
    Assn.list pArcLens [ar.1.edges.length, ar.2.1.edges.length,
      ar.2.2.1.edges.length, ar.2.2.2.edges.length] *
    Assn.list pRayBuf Ci.verts *
    Assn.list (pRayBuf + Ci.verts.length) Ci.edges *
    lhRunListArrAssn (lhRunSphPrepRadVPtrs pIn pRayBuf) (rads.map Path.verts) *
    lhRunListArrAssn (lhRunSphPrepRadEPtrs pIn pRayBuf) (rads.map Path.edges) *
    lhRunSphFourArcsAssn pArcBuf Ci.verts.length ar ≤
    Assn.block hp (121 + N + rayOff8 + 4 * (2 * Ci.verts.length + 1)) := by
  dsimp only
  wr_set Ci := lhRunSphPrepRing pIn
  wr_set rads := lhRunSphPrepRads pIn
  wr_set rayOff8 := lhRunSphPrepRayOff pIn 8
  wr_set pMask := hp + 79
  wr_set pAx := pMask + N
  wr_set pCont := pAx + 8
  wr_set pF := pCont + 8
  wr_set pPos := pF + 8
  wr_set pAv := pPos + 8
  wr_set pArcLens := pAv + 6
  wr_set pRayBuf := pArcLens + 4
  wr_set pArcBuf := pRayBuf + rayOff8
  have hMeta : Assn.list hp [pRayBuf, pRayBuf + Ci.verts.length, Ci.verts.length] *
      Assn.list (hp + 3) (lhRunSphPrepRadVPtrs pIn pRayBuf) *
      Assn.list (hp + 11) ((rads.map Path.verts).map List.length) *
      Assn.list (hp + 19) (lhRunSphPrepRadEPtrs pIn pRayBuf) *
      Assn.list (hp + 27) (lhRunSphPrepBVals pIn) *
      Assn.block (hp + 35) 44 ≤ Assn.block hp 79 := by
    have b0 : Assn.list hp [pRayBuf, pRayBuf + Ci.verts.length, Ci.verts.length] ≤
        Assn.block hp 3 := Assn.list_le_block rfl
    have b1 : Assn.list (hp + 3) (lhRunSphPrepRadVPtrs pIn pRayBuf) ≤
        Assn.block (hp + 3) 8 := Assn.list_le_block (by simp [lhRunSphPrepRadVPtrs])
    have b2 : Assn.list (hp + 11) ((rads.map Path.verts).map List.length) ≤
        Assn.block (hp + 11) 8 := Assn.list_le_block (by simp [rads, lhRunSphPrepRads, lhRunSphPrepRayIdxs])
    have b3 : Assn.list (hp + 19) (lhRunSphPrepRadEPtrs pIn pRayBuf) ≤
        Assn.block (hp + 19) 8 := Assn.list_le_block (by simp [lhRunSphPrepRadEPtrs])
    have b4 : Assn.list (hp + 27) (lhRunSphPrepBVals pIn) ≤
        Assn.block (hp + 27) 8 := Assn.list_le_block (by simp [lhRunSphPrepBVals, lhRunSphPrepRayIdxs])
    have hjoin : Assn.block hp 3 * Assn.block (hp + 3) 8 * Assn.block (hp + 11) 8 *
        Assn.block (hp + 19) 8 * Assn.block (hp + 27) 8 * Assn.block (hp + 35) 44 =
        Assn.block hp 79 := by
      rw [lhRunSph_block_add_eq rfl, lhRunSph_block_add_eq (by wr_omega),
        lhRunSph_block_add_eq (by wr_omega), lhRunSph_block_add_eq (by wr_omega),
        lhRunSph_block_add_eq (by wr_omega)]
    rw [← hjoin]
    exact Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
      (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le b0 b1) b2) b3) b4) le_rfl
  have hMaskB : Assn.list pMask (List.replicate N 0) ≤ Assn.block pMask N :=
    Assn.list_le_block (List.length_replicate)
  have hMid : Assn.list pAx ax * Assn.list pCont conts * Assn.list pF fs * Assn.list pPos pos *
      Assn.block pAv 6 * Assn.list pArcLens [ar.1.edges.length, ar.2.1.edges.length,
        ar.2.2.1.edges.length, ar.2.2.2.edges.length] ≤ Assn.block pAx 42 := by
    have c1 : Assn.list pAx ax ≤ Assn.block pAx 8 := Assn.list_le_block hAx8
    have c2 : Assn.list pCont conts ≤ Assn.block pCont 8 := Assn.list_le_block hC8
    have c3 : Assn.list pF fs ≤ Assn.block pF 8 := Assn.list_le_block hF8
    have c4 : Assn.list pPos pos ≤ Assn.block pPos 8 := Assn.list_le_block hP8
    have c5 : Assn.list pArcLens [ar.1.edges.length, ar.2.1.edges.length,
        ar.2.2.1.edges.length, ar.2.2.2.edges.length] ≤ Assn.block pArcLens 4 :=
      Assn.list_le_block rfl
    have hjoin : Assn.block pAx 8 * Assn.block pCont 8 * Assn.block pF 8 *
        Assn.block pPos 8 * Assn.block pAv 6 * Assn.block pArcLens 4 = Assn.block pAx 42 := by
      rw [lhRunSph_block_add_eq (by wr_omega),
        lhRunSph_block_add_eq (by wr_omega),
        lhRunSph_block_add_eq (by wr_omega),
        lhRunSph_block_add_eq (by wr_omega),
        lhRunSph_block_add_eq (by wr_omega)]
    rw [← hjoin]
    exact Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
      (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le c1 c2) c3) c4) le_rfl) c5
  have hRaysB : Assn.list pRayBuf Ci.verts * Assn.list (pRayBuf + Ci.verts.length) Ci.edges *
      lhRunListArrAssn (lhRunSphPrepRadVPtrs pIn pRayBuf) (rads.map Path.verts) *
      lhRunListArrAssn (lhRunSphPrepRadEPtrs pIn pRayBuf) (rads.map Path.edges) ≤
      Assn.block pRayBuf rayOff8 := by
    have h := lhRunSphPrepRays_le_block pIn pRayBuf (by wr_omega)
    dsimp only at h
    have h0 : Assn.free (pRayBuf + rayOff8) (pIn.cap - rayOff8) = (1 : Assn) := by
      rw [hCapEq, Nat.sub_self]; rfl
    rw [h0, mul_one, hCapEq] at h
    exact h
  have hArcsB : lhRunSphFourArcsAssn pArcBuf Ci.verts.length ar ≤
      Assn.block pArcBuf (4 * (2 * Ci.verts.length + 1)) :=
    lhRunSphFourArcsAssn_le_block pArcBuf Ci.verts.length ar hAr1 hAr2 hAr3 hAr4
  have hAll : Assn.block hp 79 * Assn.block pMask N * Assn.block pAx 42 *
      Assn.block pRayBuf rayOff8 * Assn.block pArcBuf (4 * (2 * Ci.verts.length + 1)) =
      Assn.block hp (121 + N + rayOff8 + 4 * (2 * Ci.verts.length + 1)) := by
    rw [lhRunSph_block_add_eq rfl,
      lhRunSph_block_add_eq (by dsimp only [pAx, pMask]; wr_omega),
      lhRunSph_block_add_eq (by dsimp only [pRayBuf, pArcLens, pAv, pPos, pF, pCont, pAx, pMask]; wr_omega),
      lhRunSph_block_add_eq (by dsimp only [pArcBuf, pRayBuf, pArcLens, pAv, pPos, pF, pCont, pAx, pMask]; wr_omega)]
    congr 1; wr_omega
  calc _ = (Assn.list hp [pRayBuf, pRayBuf + Ci.verts.length, Ci.verts.length] *
            Assn.list (hp + 3) (lhRunSphPrepRadVPtrs pIn pRayBuf) *
            Assn.list (hp + 11) ((rads.map Path.verts).map List.length) *
            Assn.list (hp + 19) (lhRunSphPrepRadEPtrs pIn pRayBuf) *
            Assn.list (hp + 27) (lhRunSphPrepBVals pIn) *
            Assn.block (hp + 35) 44) *
           Assn.list pMask (List.replicate N 0) *
           (Assn.list pAx ax * Assn.list pCont conts * Assn.list pF fs * Assn.list pPos pos *
            Assn.block pAv 6 * Assn.list pArcLens [ar.1.edges.length, ar.2.1.edges.length,
              ar.2.2.1.edges.length, ar.2.2.2.edges.length]) *
           (Assn.list pRayBuf Ci.verts * Assn.list (pRayBuf + Ci.verts.length) Ci.edges *
            lhRunListArrAssn (lhRunSphPrepRadVPtrs pIn pRayBuf) (rads.map Path.verts) *
            lhRunListArrAssn (lhRunSphPrepRadEPtrs pIn pRayBuf) (rads.map Path.edges)) *
           lhRunSphFourArcsAssn pArcBuf Ci.verts.length ar := by ac_rfl
    _ ≤ Assn.block hp 79 * Assn.block pMask N * Assn.block pAx 42 *
        Assn.block pRayBuf rayOff8 * Assn.block pArcBuf (4 * (2 * Ci.verts.length + 1)) :=
      Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
        (Assn.mul_le_mul_of_le hMeta hMaskB) hMid) hRaysB) hArcsB
    _ = Assn.block hp (121 + N + rayOff8 + 4 * (2 * Ci.verts.length + 1)) := hAll

end

end MinorDecomp
