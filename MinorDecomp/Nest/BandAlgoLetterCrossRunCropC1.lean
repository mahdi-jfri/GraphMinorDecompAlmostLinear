/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunCropCMath
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage 1 Band-Restriction Post-Processing (`BandAlgoLetterCrossRunCropC1`)

Implements and verifies `lcRunCropBandFinish`, the second half of Stage 1 call 8:
extracts `nodeMapLabEnc cr.M_out` via `cropMapIdxSlice`, computes `cr.outer_out` and
`cr.hole_out` from `oldToNewTable` and `pScr`/`pPT2`, and writes slots `4..7`
(`outer_out, hole_out, xLen, yLen`) of the 8-word metadata block `pMeta`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Explicit linear time cost of `lcRunCropBandFinish`. -/
def lcRunCropBandFinishCost (F : ℕ) : ℕ := 200 * F + 200

/-- Post-`bandCropMain` helper: maps `nodeMapLabEnc cr.M_out` via `cropMapIdxSlice`, computes
`outer_out` and `hole_out`, and fills slots `4..7` of `pMeta`. -/
wram_def lcRunCropBandFinish (mapSlice : ℕ)
    (pLb, pPT2, F, outerF, pGamG, pScr, pKeptF, pOTN, pLens, pMeta, pOutLb, F') {
  t := mapSlice(pKeptF, 0, F', pLb, pOutLb)
  outO := mem[pOTN + outerF]
  xLen := mem[pLens]
  yLen := mem[pLens + 1]
  mem[pMeta + 4] := outO
  mem[pMeta + 6] := xLen
  mem[pMeta + 7] := yLen
  z0 := mem[pGamG]
  sd0 := mem[pScr + z0]
  hFlag := z0
  if sd0 == 1 {
    hFlag := mem[pPT2 + z0]
  }
  holeO := mem[pOTN + hFlag]
  mem[pMeta + 5] := holeO
  return 0
}

/-- Specification of `lcRunCropBandFinish`. -/
noncomputable def lcRunCropBandFinishSpec (w : ℕ) :
    Spec (Σ idx : Lemma107Idx, LetterCrossCropDet × List ℕ × List (Fin idx.T.map.F)) where
  pre := fun ⟨idx, cr, side, Γ_g_fin⟩ args =>
    let M := idx.T.map
    ⨆ (pLb : ℕ) (pPT2 : ℕ) (pGamG : ℕ) (pScr : ℕ) (pKeptF : ℕ)
      (pOTN : ℕ) (pLens : ℕ) (pMeta : ℕ) (pOutLb : ℕ),
      ⌜args = [pLb, pPT2, M.F, idx.T.outerFlag.1, pGamG, pScr, pKeptF, pOTN, pLens, pMeta,
               pOutLb, cr.M_out.F] ∧
        0 < Γ_g_fin.length ∧ cr.Γ_gFlags = Γ_g_fin.map Fin.val ∧
        side.length = M.F ∧
        (∀ z : Fin M.F, side.getD z.1 0 = 1 ↔ cr.sideOut_g.getD z.1 0 = 1) ∧
        concretePeelMap M (M.toMap.alignCycleToSide Γ_g_fin idx.T.outerFlag)
          (keptFlagsBySide M.toMap side) = cr.M_out ∧
        cr.M_out.F ≤ M.F ∧
        cr.outer_out = (oldToNewTable M.toMap cr.sideOut_g).getD idx.T.outerFlag.1 0 ∧
        cr.hole_out = (oldToNewTable M.toMap cr.sideOut_g).getD
          (let z0 := cr.Γ_gFlags.getD 0 0; if cr.sideOut_g.getD z0 0 = 1 then M.t2N z0 else z0) 0 ∧
        pLb + M.F < 2 ^ w ∧ pPT2 + M.F < 2 ^ w ∧ pGamG + cr.Γ_gFlags.length < 2 ^ w ∧
        pScr + M.F < 2 ^ w ∧ pKeptF + M.F < 2 ^ w ∧ pOTN + M.F < 2 ^ w ∧
        pLens + 2 < 2 ^ w ∧ pMeta + 8 < 2 ^ w ∧ pOutLb + M.F < 2 ^ w ∧ 10 < 2 ^ w⌝ *
      Assn.list pLb (tab M.F M.labN) *
      Assn.list pPT2 (mapT2Table M.toMap) *
      Assn.list pGamG cr.Γ_gFlags *
      Assn.list pScr side *
      Assn.list pKeptF ((keptFlagsBySide M.toMap side).map Fin.val) *
      Assn.list pOTN (oldToNewTable M.toMap side) *
      Assn.list pLens [cr.X_sub.length, cr.Y_sub.length] *
      Assn.list pMeta [cr.M_out.F, cr.S_g.graph.n, cr.S_g.graph.m, cr.S_g.graph.encode.length] *
      Assn.free (pMeta + 4) 4 *
      Assn.free pOutLb M.F
  post := fun ⟨idx, cr, side, _⟩ args ret =>
    let M := idx.T.map
    ⨆ (pLb : ℕ) (pPT2 : ℕ) (pGamG : ℕ) (pScr : ℕ) (pKeptF : ℕ)
      (pOTN : ℕ) (pLens : ℕ) (pMeta : ℕ) (pOutLb : ℕ),
      ⌜args = [pLb, pPT2, M.F, idx.T.outerFlag.1, pGamG, pScr, pKeptF, pOTN, pLens, pMeta,
               pOutLb, cr.M_out.F] ∧ ret = 0⌝ *
      Assn.list pLb (tab M.F M.labN) *
      Assn.list pPT2 (mapT2Table M.toMap) *
      Assn.list pGamG cr.Γ_gFlags *
      Assn.list pScr side *
      Assn.list pOTN (oldToNewTable M.toMap side) *
      Assn.list pMeta [cr.M_out.F, cr.S_g.graph.n, cr.S_g.graph.m, cr.S_g.graph.encode.length,
        cr.outer_out, cr.hole_out, cr.X_sub.length, cr.Y_sub.length] *
      Assn.list pOutLb (nodeMapLabEnc cr.M_out) * Assn.gc

end

section BandFinishProof

attribute [local irreducible] letterCrossCropDet cylParts encParts Lemma107Idx.cylEnc
  TracedMap.fullTrace lcSideMaskDet lcChordTabDet lcEdgeCellTabDet lcNodeMaskDet
  cropOuterMapDet concretePeelMap compactSocietyDet ascCompactList pullVertMask
  cropBanksDet oldToNewTable keptFlagsBySide alignCycleBySideDet lcOrientDir

set_option maxHeartbeats 400000 in
/-- Verification of `lcRunCropBandFinish` with explicit linear cost. -/
public theorem lcRunCropBandFinish_meets {w : ℕ} {p : Program} {fn mapSlice : ℕ}
    (hproc : p.procs[fn]? = some (lcRunCropBandFinish mapSlice))
    (hMS : Meets w p mapSlice ((cropMapIdxSliceSpec w).withCost fun x _ => cropMapIdxSliceCost x.len)) :
    Meets w p fn ((lcRunCropBandFinishSpec w).withCost fun x _ => lcRunCropBandFinishCost x.1.T.map.F) := by
  sep_enter ⟨idx, cr, side, Γ_g_fin⟩ with hΓ_pos hΓ_val hsideL hside_iff_cr hM'_eq hF'_le
    hOutO_eq hHoleO_eq hpLb hpPT2 hpGamG hpScr hpKeptF hpOTN hpLens hpMeta hpOutLb hw10
  let Fv := idx.T.map.F
  have hkeptF_len : (keptFlagsBySide idx.T.map.toMap side).length = cr.M_out.F := by
    rw [← hM'_eq, lcRun_concretePeelMap_F]
  have hkeptF_lt : ∀ v ∈ (((keptFlagsBySide idx.T.map.toMap side).map Fin.val).drop 0).take cr.M_out.F,
      v < (tab Fv idx.T.map.labN).length := by
    intro v hv; have hm := List.mem_of_mem_take hv; rw [List.drop_zero, List.mem_map] at hm
    obtain ⟨z, _, rfl⟩ := hm; simp [Fv, z.2]
  sep_apply (lcRun_free_split pOutLb cr.M_out.F Fv hF'_le)
  sep_step from ({
    src := (keptFlagsBySide idx.T.map.toMap side).map Fin.val,
    off := 0, len := cr.M_out.F, tbl := tab Fv idx.T.map.labN
  } : MapIdxSliceInput)
  have hLabEnc_eq : ((((keptFlagsBySide idx.T.map.toMap side).map Fin.val).drop 0).take cr.M_out.F).map
      (fun v => (tab Fv idx.T.map.labN).getD v 0) = nodeMapLabEnc cr.M_out := by
    rw [List.drop_zero, ← hkeptF_len, ← List.length_map (f := Fin.val), List.take_length,
      lcRun_peel_labN_map idx.T.map (idx.T.map.toMap.alignCycleToSide Γ_g_fin idx.T.outerFlag), hM'_eq]
  rw [hLabEnc_eq]
  have hotn_eq : oldToNewTable idx.T.map.toMap side = oldToNewTable idx.T.map.toMap cr.sideOut_g :=
    lcRun_oldToNewTable_congr hside_iff_cr
  have hotnL : (oldToNewTable idx.T.map.toMap side).length = Fv :=
    lcRun_oldToNewTable_length idx.T.map.toMap side
  have houter_lt : idx.T.outerFlag.1 < (oldToNewTable idx.T.map.toMap side).length := by
    rw [hotnL]; exact idx.T.outerFlag.2
  sep_step
  have houtO' : outO = cr.outer_out := by
    rw [houtO, ← List.getD_eq_getElem _ 0, hotn_eq, ← hOutO_eq]
  subst houtO'
  sep_step; have hxLen' : xLen = cr.X_sub.length := by simpa using hxLen
  subst hxLen'
  sep_step; have hyLen' : yLen = cr.Y_sub.length := by simpa using hyLen
  subst hyLen'
  sep_apply (show Assn.list pMeta [cr.M_out.F, cr.S_g.graph.n, cr.S_g.graph.m, cr.S_g.graph.encode.length] *
      Assn.free (pMeta + 4) 4 =
      Assn.list pMeta ([cr.M_out.F, cr.S_g.graph.n, cr.S_g.graph.m, cr.S_g.graph.encode.length] ++
        List.replicate 4 0) by rw [Assn.list_append, Assn.free]; rfl)
  sep_step; sep_step; sep_step
  have hΓ_pos' : 0 < cr.Γ_gFlags.length := by rw [hΓ_val, List.length_map]; exact hΓ_pos
  sep_step
  have hz0_eq : z0 = cr.Γ_gFlags.getD 0 0 := by rw [hz0, List.getD_eq_getElem _ 0 hΓ_pos']
  have hz0_lt : z0 < Fv := by
    rw [hz0]; simp only [hΓ_val, List.getElem_map]; exact (Γ_g_fin[0]'hΓ_pos).2
  have hz0_lt_side : z0 < side.length := by rw [hsideL]; exact hz0_lt
  sep_step
  sep_step
  have hz0_lt_pt2 : z0 < (mapT2Table idx.T.map.toMap).length := by simp [mapT2Table]; exact hz0_lt
  have hz0_lt_otn : z0 < (oldToNewTable idx.T.map.toMap side).length := by rw [hotnL]; exact hz0_lt
  sep_step
  · have hsd1 : cr.sideOut_g.getD (cr.Γ_gFlags.getD 0 0) 0 = 1 := by
      rw [← hz0_eq, ← hside_iff_cr ⟨z0, hz0_lt⟩, List.getD_eq_getElem _ 0 hz0_lt_side]; exact hcond
    sep_step
    have hhFlag_eq : hFlag = idx.T.map.t2N (cr.Γ_gFlags.getD 0 0) := by
      have hz0_lt' : z0 < idx.T.map.F := hz0_lt
      rw [hhFlag, ← hz0_eq]; simp [mapT2Table, Map.t2N, hz0_lt']
    have hhFlag_lt : hFlag < Fv := by
      have hz0_lt' : z0 < idx.T.map.F := hz0_lt
      rw [hhFlag_eq, ← hz0_eq]; unfold Map.t2N
      simp only [hz0_lt', ↓reduceDIte]; exact Fin.isLt _
    have hhFlag_lt_otn : hFlag < (oldToNewTable idx.T.map.toMap side).length := by
      rw [hotnL]; exact hhFlag_lt
    sep_step
    have hholeO' : holeO = cr.hole_out := by
      rw [hholeO, ← List.getD_eq_getElem _ 0, hotn_eq, hHoleO_eq]
      simp only [hsd1, ↓reduceIte, hhFlag_eq]
    subst hholeO'
    sep_step; rw [lcRun_meta_set4]
    dsimp only [cropMapIdxSliceCost, lcRunCropBandFinishCost, Fv]; sep_step
  · have hsd0 : cr.sideOut_g.getD (cr.Γ_gFlags.getD 0 0) 0 ≠ 1 := by
      intro h1; apply hcond
      rw [← List.getD_eq_getElem _ 0 hz0_lt_side, hside_iff_cr ⟨z0, hz0_lt⟩]
      show cr.sideOut_g.getD z0 0 = 1; rw [hz0_eq]; exact h1
    sep_step; sep_step
    have hholeO' : holeO = cr.hole_out := by
      rw [hholeO, ← List.getD_eq_getElem _ 0, hotn_eq, hHoleO_eq]
      simp only [hsd0, ↓reduceIte, hz0_eq]
    subst hholeO'
    sep_step; rw [lcRun_meta_set4]
    dsimp only [cropMapIdxSliceCost, lcRunCropBandFinishCost, Fv]; sep_step

end BandFinishProof

end MinorDecomp
