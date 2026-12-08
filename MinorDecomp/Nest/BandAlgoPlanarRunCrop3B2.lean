/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunCrop3B1
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (a) Part 3B2: Outer Label Table and Scalar Metadata (`BandAlgoPlanarRunCrop3B2`)

Implements `lpCropPostMain`: calls `cropMapIdxSlice` to build `nodeMapLabEnc cr.M_out` at `cur`,
reads `outer_out`, `hole_out`, `F'`, `n'`, `m'`, `gOutLen`, `xLen`, `yLen`, writes them at
`pCD + 18 .. 26`, and returns `cur + cr.M_out.F`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. Pure Bridges for `nodeMapLabEnc`, `outer_out`, and `hole_out` -/

private lemma lpC3B2_labN_eq (I : Lemma107PlanarInput) (rf : PlanarCropRunFacts I) :
    let cr := planarCropDet I
    let keptF := keptFlagsBySide I.T.map.toMap cr.sideOut_g
    (((keptF.map Fin.val).drop 0).take cr.M_out.F).map
      (fun v => (tab I.T.map.F I.T.map.labN).getD v 0) = nodeMapLabEnc cr.M_out := by
  dsimp only [nodeMapLabEnc]
  rw [← rf.hMout_labN, List.drop_zero]
  have hL : (keptFlagsBySide I.T.map.toMap (planarCropDet I).sideOut_g).length =
      (planarCropDet I).M_out.F := by
    have h := congrArg List.length rf.hMout_labN
    simpa only [List.length_map, surf_length_tab] using h
  rw [List.take_of_length_le (by simp [hL]), List.map_map]
  apply List.map_congr_left
  intro z _
  simp only [Function.comp_apply]
  rw [List.getD_eq_getElem _ 0 (by simp [z.2]), surf_getElem_tab]

private lemma lpC3B2_sideMask_iff (M : Map) (C : List (Fin M.F)) (f z : Fin M.F) :
    (lcSideMaskDet M C f).getD z.1 0 = 1 ↔ M.SameFaceSide C f z := by
  classical
  rw [List.getD_eq_getElem _ 0 (by simp [lcSideMaskDet, z.2])]
  simp [lcSideMaskDet]

private lemma lpC3B2_outer_hole_eq (I : Lemma107PlanarInput) (rf : PlanarCropRunFacts I) :
    let cr := planarCropDet I
    let Γg := lcFlagsFin I.T.map cr.Γ_gFlags
    let C' := I.T.map.toMap.alignCycleToSide Γg I.T.outerFlag
    let otn := oldToNewTable I.T.map.toMap cr.sideOut_g
    0 < C'.length ∧
    otn.getD I.T.outerFlag.1 0 = cr.outer_out ∧
    otn.getD (I.T.map.toMap.t2 (C'.getD 0 I.T.outerFlag)).1 0 = cr.hole_out := by
  wr_set Γg := lcFlagsFin I.T.map (planarCropDet I).Γ_gFlags
  wr_set s1 := lcSideMaskDet I.T.map.toMap Γg I.T.outerFlag
  have hs1L : s1.length = I.T.map.F := by simp only [s1, lcSideMaskDet, List.length_ofFn]
  have hs1Iff : ∀ z : Fin I.T.map.F,
      s1.getD z.1 0 = 1 ↔ I.T.map.toMap.SameFaceSide Γg I.T.outerFlag z :=
    lpC3B2_sideMask_iff I.T.map.toMap Γg I.T.outerFlag
  obtain ⟨-, hOTN, -, -, hOut, hHole⟩ := rf.hsideOut_bridge s1 hs1L hs1Iff
  have hpos : 0 < (I.T.map.toMap.alignCycleToSide Γg I.T.outerFlag).length := by
    have h1 := rf.hbank_ord.2.2
    have h2 : ((planarCropDet I).Ω_g.rotate ((planarCropDet I).Ω_g.idxOf (planarCropDet I).x0)).length =
        (planarCropDet I).Ω_g.length := List.length_rotate ..
    have h3 : Γg.length = (planarCropDet I).Γ_gFlags.length := by
      rw [← List.length_map Fin.val]; exact congrArg List.length rf.hΓg_val
    have h4 := rf.hΩg_len
    simp only [Map.alignCycleToSide, List.length_map]; wr_omega
  refine ⟨hpos, by rw [← hOTN]; exact hOut, by rw [← hOTN]; exact hHole⟩

/-! ## 2. Sub-Procedure `lpCropPostMain` (1 Call: `cropMapIdxSlice`) -/

@[expose] public section

/-- Index for `lpCropPostMainSpec`. -/
structure LpCropPostMainInput where
  I : Lemma107PlanarInput
  hg : I.c + Wall.lemma106L I.p + 1 < I.s
  hr0 : I.c + 1 < I.s
  ptS : LpCropSetupPtrs
  d18 : List ℕ
  pOTN : ℕ
  pKeptF : ℕ
  pCycA : ℕ
  pLens : ℕ
  pMeta : ℕ

/-- Builds `nodeMapLabEnc cr.M_out` at `cur` via `cropMapIdxSlice`, reads `outer_out`, `hole_out`,
and scalar sizes, writes them at `pCD + 18 .. 26`, and returns `cur + cr.M_out.F`. -/
wram_def lpCropPostMain (mapSliceP : ℕ) (pSD, pCD, cur) {
  pT2 := mem[pSD + 2]
  pLbN := mem[pSD + 4]
  outerF := mem[pSD + 20]
  pOTN := mem[pCD + 4]
  pKeptF := mem[pCD + 14]
  pCycA := mem[pCD + 15]
  pLens := mem[pCD + 16]
  pMeta := mem[pCD + 17]
  F' := mem[pMeta]
  n' := mem[pMeta + 1]
  m' := mem[pMeta + 2]
  gOutLen := mem[pMeta + 3]
  xLen := mem[pLens]
  yLen := mem[pLens + 1]
  outerOut := mem[pOTN + outerF]
  c0 := mem[pCycA]
  t2c0 := mem[pT2 + c0]
  holeOut := mem[pOTN + t2c0]
  pOutLb := cur
  t := mapSliceP(pKeptF, 0, F', pLbN, pOutLb)
  cur := cur + F'
  mem[pCD + 18] := pOutLb
  mem[pCD + 19] := outerOut
  mem[pCD + 20] := holeOut
  mem[pCD + 21] := F'
  mem[pCD + 22] := n'
  mem[pCD + 23] := m'
  mem[pCD + 24] := gOutLen
  mem[pCD + 25] := xLen
  mem[pCD + 26] := yLen
  return cur
}

def lpCropPostMainCost (E : ℕ) : ℕ := 150 * E + 250

/-- Spec of `lpCropPostMain`. -/
def lpCropPostMainSpec (w : ℕ) : Spec LpCropPostMainInput where
  pre := fun x args =>
    let I := x.I
    let F := I.T.map.F
    let cr := planarCropDet I
    let Γg := lcFlagsFin I.T.map cr.Γ_gFlags
    let C' := I.T.map.toMap.alignCycleToSide Γg I.T.outerFlag
    let keptF := keptFlagsBySide I.T.map.toMap cr.sideOut_g
    ⨆ (pCD : ℕ) (cur : ℕ),
      ⌜args = [x.ptS.pSD, pCD, cur] ∧ I.Pre lemma107PlanarD ∧
        x.d18.length = 18 ∧
        x.d18.getD 4 0 = x.pOTN ∧ x.d18.getD 14 0 = x.pKeptF ∧ x.d18.getD 15 0 = x.pCycA ∧
        x.d18.getD 16 0 = x.pLens ∧ x.d18.getD 17 0 = x.pMeta ∧
        x.ptS.pSD + 24 < 2 ^ w ∧ x.ptS.pT2 + F < 2 ^ w ∧ x.ptS.pLbN + F < 2 ^ w ∧
        pCD + 27 < 2 ^ w ∧ x.pOTN + F < 2 ^ w ∧ x.pKeptF + cr.M_out.F < 2 ^ w ∧
        x.pCycA + C'.length < 2 ^ w ∧ x.pLens + 2 < 2 ^ w ∧ x.pMeta + 4 < 2 ^ w ∧
        cur + cr.M_out.F < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list x.ptS.pSD (lpCropSetupDesc I x.ptS x.hg x.hr0) *
      Assn.list x.ptS.pT2 (mapT2Table I.T.map.toMap) *
      Assn.list x.ptS.pLbN (tab F I.T.map.labN) *
      Assn.list pCD x.d18 *
      Assn.free (pCD + 18) 9 *
      Assn.list x.pOTN (oldToNewTable I.T.map.toMap cr.sideOut_g) *
      Assn.list x.pKeptF (keptF.map Fin.val) *
      Assn.list x.pCycA (C'.map Fin.val) *
      Assn.list x.pLens [cr.X_sub.length, cr.Y_sub.length] *
      Assn.list x.pMeta [cr.M_out.F, cr.keptV.length, cr.keptE.length, 2 + 2 * cr.keptE.length] *
      Assn.free cur cr.M_out.F
  post := fun x args ret =>
    let I := x.I
    let F := I.T.map.F
    let cr := planarCropDet I
    let Γg := lcFlagsFin I.T.map cr.Γ_gFlags
    let C' := I.T.map.toMap.alignCycleToSide Γg I.T.outerFlag
    let keptF := keptFlagsBySide I.T.map.toMap cr.sideOut_g
    ⨆ (pCD : ℕ) (cur : ℕ),
      ⌜args = [x.ptS.pSD, pCD, cur] ∧ ret = cur + cr.M_out.F⌝ *
      Assn.list x.ptS.pSD (lpCropSetupDesc I x.ptS x.hg x.hr0) *
      Assn.list x.ptS.pT2 (mapT2Table I.T.map.toMap) *
      Assn.list x.ptS.pLbN (tab F I.T.map.labN) *
      Assn.list pCD (x.d18 ++ [cur, cr.outer_out, cr.hole_out, cr.M_out.F, cr.keptV.length,
        cr.keptE.length, 2 + 2 * cr.keptE.length, cr.X_sub.length, cr.Y_sub.length]) *
      Assn.list x.pOTN (oldToNewTable I.T.map.toMap cr.sideOut_g) *
      Assn.list x.pKeptF (keptF.map Fin.val) *
      Assn.list x.pCycA (C'.map Fin.val) *
      Assn.list x.pLens [cr.X_sub.length, cr.Y_sub.length] *
      Assn.list x.pMeta [cr.M_out.F, cr.keptV.length, cr.keptE.length, 2 + 2 * cr.keptE.length] *
      Assn.list cur (nodeMapLabEnc cr.M_out)

end

set_option maxHeartbeats 800000 in
public theorem lpCropPostMain_meets {w : ℕ} {prog : Program} {fn mapSliceP : ℕ}
    (hp : prog.procs[fn]? = some (lpCropPostMain mapSliceP))
    (hMap : Meets w prog mapSliceP ((cropMapIdxSliceSpec w).withCost fun x _ =>
      cropMapIdxSliceCost x.len)) :
    Meets w prog fn ((lpCropPostMainSpec w).withCost fun x _ => lpCropPostMainCost x.I.enc.length) := by
  sep_enter ⟨I, hg, hr0, ptS, d18, pOTN0, pKF0, pCA0, pLe0, pMe0⟩ with
    hpre hd18L hd4 hd14 hd15 hd16 hd17 hpSD hpT2 hpLb hpCD hpOT hpKF hpCA hpLe hpMe hcurFit hw2
  dsimp only [lpCropPostMainCost]
  have hb := planarInputBounds I
  obtain ⟨rf⟩ := planarCropRunFacts_of_pre I hpre
  wr_set F := I.T.map.F
  wr_set cr := planarCropDet I with hcr_def
  wr_set Γg := lcFlagsFin I.T.map cr.Γ_gFlags with hΓg_def
  wr_set C' := I.T.map.toMap.alignCycleToSide Γg I.T.outerFlag with hC'_def
  wr_set keptF := keptFlagsBySide I.T.map.toMap cr.sideOut_g with hKF_def
  have hF_le : F ≤ I.enc.length := hb.hF
  have hKFL : keptF.length = cr.M_out.F := by
    have h := congrArg List.length rf.hMout_labN
    simpa only [List.length_map, surf_length_tab] using h
  have hMoutF_le : cr.M_out.F ≤ F := by
    rw [← hKFL]; dsimp only [keptF, keptFlagsBySide]
    exact le_trans (List.length_filter_le _ _) (by simp [F])
  have hotnL : (oldToNewTable I.T.map.toMap cr.sideOut_g).length = F :=
    oldToNewPrefix_length I.T.map.toMap cr.sideOut_g F
  have hT2L : (mapT2Table I.T.map.toMap).length = F := mapT2Table_length _
  have hLbL : (tab F I.T.map.labN).length = F := by simp
  have hlab_eq := lpC3B2_labN_eq I rf
  obtain ⟨hC'pos, houter_eq, hhole_eq⟩ := lpC3B2_outer_hole_eq I rf
  have houter_lt : I.T.outerFlag.1 < F := I.T.outerFlag.2
  have hkf_lt : ∀ v ∈ ((keptF.map Fin.val).drop 0).take cr.M_out.F, v < (tab F I.T.map.labN).length := by
    intro v hv
    have hv' : v ∈ keptF.map Fin.val := List.mem_of_mem_drop (List.mem_of_mem_take hv)
    rcases List.mem_map.mp hv' with ⟨z, _, rfl⟩
    rw [hLbL]; exact z.2
  -- Freeze heavy terms
  dsimp only [lpCropSetupDesc]
  dsimp only at hlab_eq
  rw [← hcr_def] at hlab_eq hC'pos houter_eq hhole_eq
  rw [← hΓg_def] at hC'pos hhole_eq
  rw [← hC'_def] at hC'pos hhole_eq
  rw [← hKF_def] at hlab_eq
  clear_value cr Γg C' keptF
  have hc0_lt : (C'[0]'hC'pos).1 < F := (C'[0]'hC'pos).2
  have ht2_lt : (I.T.map.toMap.t2 (C'[0]'hC'pos)).1 < F := (I.T.map.toMap.t2 (C'[0]'hC'pos)).2
  sep_apply (show Assn.free (pCD + 18) 9 = Assn.list (pCD + 18) [0, 0, 0, 0, 0, 0, 0, 0, 0] from rfl)
  -- Reads from `pSD` and `pCD`
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpT2_1; subst hpT2_1
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpLbN; subst hpLbN
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at houterF; subst houterF
  have hd4' : d18[4]'(by wr_omega) = pOTN0 := by rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hd4
  have hd14' : d18[14]'(by wr_omega) = pKF0 := by rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hd14
  have hd15' : d18[15]'(by wr_omega) = pCA0 := by rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hd15
  have hd16' : d18[16]'(by wr_omega) = pLe0 := by rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hd16
  have hd17' : d18[17]'(by wr_omega) = pMe0 := by rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hd17
  sep_step; rw [hd4']
  sep_step; rw [hd14']
  sep_step; rw [hd15']
  sep_step; rw [hd16']
  sep_step; rw [hd17']
  -- Read scalars from `pMeta`, `pLens`, `pOTN`, `pCycA`, `pT2`
  sep_step; simp only [List.getElem_cons_zero] at hF'; subst hF'
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hn'; subst hn'
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hm'; subst hm'
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hgOutLen; subst hgOutLen
  sep_step; simp only [List.getElem_cons_zero] at hxLen; subst hxLen
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hyLen; subst hyLen
  sep_step
  have hOO : outerOut = cr.outer_out := by
    rw [houterOut, ← List.getD_eq_getElem _ 0 (by wr_omega)]; exact houter_eq
  subst hOO; clear houterOut
  sep_step
  have hc0' : c0 = (C'[0]'hC'pos).1 := by rw [hc0, List.getElem_map]
  subst hc0'; clear hc0
  sep_step
  have ht2' : t2c0 = (I.T.map.toMap.t2 (C'[0]'hC'pos)).1 := by
    rw [ht2c0]; simp [mapT2Table]
  subst ht2'; clear ht2c0
  sep_step
  have hHO : holeOut = cr.hole_out := by
    rw [hholeOut, ← List.getD_eq_getElem _ 0 (by wr_omega),
      ← List.getD_eq_getElem C' I.T.outerFlag hC'pos]
    exact hhole_eq
  subst hHO; clear hholeOut
  -- Call `cropMapIdxSlice`
  sep_step
  sep_step from (⟨keptF.map Fin.val, 0, cr.M_out.F, tab F I.T.map.labN⟩ : MapIdxSliceInput)
  rw [hlab_eq]
  sep_step
  have hcur1 : cur_1 = cur + cr.M_out.F := by wr_omega
  subst hcur1; clear hcur_1
  -- Store 9 words at `pCD + 18..26`
  sep_step; dsimp only [List.set_cons_zero]
  sep_step; dsimp only [List.set_cons_succ, List.set_cons_zero]
  sep_step; dsimp only [List.set_cons_succ, List.set_cons_zero]
  sep_step; dsimp only [List.set_cons_succ, List.set_cons_zero]
  sep_step; dsimp only [List.set_cons_succ, List.set_cons_zero]
  sep_step; dsimp only [List.set_cons_succ, List.set_cons_zero]
  sep_step; dsimp only [List.set_cons_succ, List.set_cons_zero]
  sep_step; dsimp only [List.set_cons_succ, List.set_cons_zero]
  sep_step; dsimp only [List.set_cons_succ, List.set_cons_zero]
  sep_apply (show Assn.list pCD d18 *
      Assn.list (pCD + 18) [cur, cr.outer_out, cr.hole_out, cr.M_out.F, cr.keptV.length,
        cr.keptE.length, 2 + 2 * cr.keptE.length, cr.X_sub.length, cr.Y_sub.length] =
      Assn.list pCD (d18 ++ [cur, cr.outer_out, cr.hole_out, cr.M_out.F, cr.keptV.length,
        cr.keptE.length, 2 + 2 * cr.keptE.length, cr.X_sub.length, cr.Y_sub.length]) by
    rw [show pCD + 18 = pCD + d18.length by wr_omega, ← Assn.list_append])
  refine SE.ret (v := cur + cr.M_out.F) (EvalsTo.reg _) rfl rfl ?_
  dsimp only [Expr.size, Spec.withCost, lpCropPostMainSpec]
  refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.le_iSup_of pCD (Assn.le_iSup_of cur le_rfl)) le_rfl)
  dsimp only [lpCropSetupDesc]
  rw [← hcr_def, ← hΓg_def, ← hC'_def, ← hKF_def]
  sep_entail
  all_goals
    try dsimp only [cropMapIdxSliceCost]
    try wr_omega

end MinorDecomp
