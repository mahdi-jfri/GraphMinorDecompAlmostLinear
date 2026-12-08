/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunCropD1
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage 1 Outer Cell Filtering & Post-Metadata (`BandAlgoLetterCrossRunCropD2`)

Implements and verifies `lcRunCropDoPostB` (second half of Stage 1 postprocessing):
1. Calls `lcFilterOuterCells` to write `cr.outerCells` in CSR layout at `pOutCells`.
2. Reads the total outer-cell port/vertex/edge counts `tp, tv, te` from the CSR offset arrays.
3. Writes `[kc, r0Len, pcLen, tp, tv, te]` to `pPostMeta` and returns `kc = cr.outerCells.length`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Explicit linear time cost of `lcRunCropDoPostB`. -/
def lcRunCropDoPostBCost (cylLen : ℕ) : ℕ :=
  1000 * cylLen + 300

/-- Second half of Stage 1 postprocessing: filters `cr.outerCells` into `pOutCells`
(`lcFilterOuterCells`), writes `[kc, r0Len, pcLen, tp, tv, te]` to `pPostMeta`, and returns
`kc = cr.outerCells.length`. -/
wram_def lcRunCropDoPostB (filterOuter : ℕ)
    (pWork, pSide, pOTN, pOutCells, r0Len, pcLen, pPostMeta) {
  pPF := mem[pWork + 11]
  pPO := mem[pWork + 12]
  pVF := mem[pWork + 13]
  pVO := mem[pWork + 14]
  pEF := mem[pWork + 15]
  pEO := mem[pWork + 16]
  pShr := mem[pWork + 19]
  nc := mem[pWork + 22]
  rCap := mem[pWork + 28]
  qPF := pOutCells + 2 * nc
  qVF := qPF + rCap + nc + 1
  qEF := qVF + rCap + nc + 1
  kc := filterOuter(nc, pShr, pSide, pOTN, pPF, pPO, pVF, pVO, pEF, pEO,
    pOutCells, pOutCells + nc, qPF, qPF + rCap, qVF, qVF + rCap, qEF, qEF + rCap)
  tp := mem[qPF + rCap + kc]
  tv := mem[qVF + rCap + kc]
  te := mem[qEF + rCap + kc]
  mem[pPostMeta] := kc
  mem[pPostMeta + 1] := r0Len
  mem[pPostMeta + 2] := pcLen
  mem[pPostMeta + 3] := tp
  mem[pPostMeta + 4] := tv
  mem[pPostMeta + 5] := te
  return kc
}

/-- Specification of `lcRunCropDoPostB`. -/
noncomputable def lcRunCropDoPostBSpec (w : ℕ) :
    Spec (Lemma107Idx × LcRunCropWorkPtrs × List ℕ) where
  pre := fun (idx, wp, side) args =>
    let cr := letterCrossCropDet idx
    let M := idx.T.map
    let nc := idx.R.cells.length; let rCap := idx.R.encode.length
    let r0 := idx.c + 1
    let r0Len := if h : r0 < idx.s then (idx.C ⟨r0, h⟩).verts.length else 0
    ⨆ (pSide : ℕ) (pOTN : ℕ) (pOutCells : ℕ) (pPostMeta : ℕ),
      ⌜args = [wp.pWork, pSide, pOTN, pOutCells, r0Len, cr.P_crop.encode.length, pPostMeta] ∧
        LcRunCropFacts idx ∧ wp.Fits idx w ∧
        side.length = M.F ∧
        (∀ z : Fin M.F, side.getD z.1 0 = 1 ↔ cr.sideOut_g.getD z.1 0 = 1) ∧
        pSide + M.F < 2 ^ w ∧ pOTN + M.F < 2 ^ w ∧
        pOutCells + 2 * nc + 3 * (rCap + nc + 1) < 2 ^ w ∧
        r0Len < 2 ^ w ∧ cr.P_crop.encode.length < 2 ^ w ∧
        pPostMeta + 6 < 2 ^ w ∧ 10 < 2 ^ w⌝ *
      lcRunCropWorkAssn idx wp *
      Assn.list pSide side *
      Assn.list pOTN (oldToNewTable M.toMap cr.sideOut_g) *
      Assn.free pOutCells (2 * nc + 3 * (rCap + nc + 1)) *
      Assn.free pPostMeta 6
  post := fun (idx, wp, side) args ret =>
    let cr := letterCrossCropDet idx
    let M := idx.T.map
    let nc := idx.R.cells.length; let rCap := idx.R.encode.length
    let r0 := idx.c + 1
    let r0Len := if h : r0 < idx.s then (idx.C ⟨r0, h⟩).verts.length else 0
    let ops := cr.outerCells.map Cell.ports
    let ovs := cr.outerCells.map Cell.verts
    let oes := cr.outerCells.map Cell.edges
    ⨆ (pSide : ℕ) (pOTN : ℕ) (pOutCells : ℕ) (pPostMeta : ℕ),
      let qPF := pOutCells + 2 * nc
      let qVF := qPF + rCap + nc + 1
      let qEF := qVF + rCap + nc + 1
      ⌜args = [wp.pWork, pSide, pOTN, pOutCells, r0Len, cr.P_crop.encode.length, pPostMeta] ∧
        ret = cr.outerCells.length ∧
        cr.outerCells.length ≤ nc ∧
        ops.flatten.length ≤ rCap ∧ ovs.flatten.length ≤ rCap ∧ oes.flatten.length ≤ rCap⌝ *
      lcRunCropWorkAssn idx wp *
      Assn.list pSide side *
      Assn.list pOTN (oldToNewTable M.toMap cr.sideOut_g) *
      Assn.list pOutCells (cr.outerCells.map Cell.face) *
      Assn.list (pOutCells + nc) (cr.outerCells.map fun c => c.ports.length) *
      Assn.list qPF ops.flatten * Assn.list (qPF + rCap) (csrListOffs ops) *
      Assn.list qVF ovs.flatten * Assn.list (qVF + rCap) (csrListOffs ovs) *
      Assn.list qEF oes.flatten * Assn.list (qEF + rCap) (csrListOffs oes) *
      Assn.list pPostMeta [cr.outerCells.length, r0Len, cr.P_crop.encode.length,
        ops.flatten.length, ovs.flatten.length, oes.flatten.length] * Assn.gc

end

private lemma lcRunCropDoPostB_work_getElems (idx : Lemma107Idx) (wp : LcRunCropWorkPtrs)
    {D : List ℕ} (hD : lcRunCropWorkDesc idx wp = D) :
    ∃ hL : D.length = 30,
    D[11]'(by wr_omega) = wp.pPF ∧ D[12]'(by wr_omega) = wp.pPO ∧ D[13]'(by wr_omega) = wp.pVF ∧
    D[14]'(by wr_omega) = wp.pVO ∧ D[15]'(by wr_omega) = wp.pEF ∧ D[16]'(by wr_omega) = wp.pEO ∧
    D[19]'(by wr_omega) = wp.pShr ∧ D[22]'(by wr_omega) = idx.R.cells.length ∧
    D[28]'(by wr_omega) = idx.R.encode.length := by
  subst hD; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma lcRun_postMeta_set6 (a b c d e f : ℕ) :
    ((((((List.replicate 6 0).set 0 a).set 1 b).set 2 c).set 3 d).set 4 e).set 5 f =
      [a, b, c, d, e, f] := rfl

private lemma lcRun_csrListOffs_last (xss : List (List ℕ)) :
    (csrListOffs xss)[xss.length]'(by simp [csrListOffs]) = xss.flatten.length := by
  cases xss with
  | nil => simp [csrListOffs]
  | cons x xs =>
    simp only [csrListOffs, List.length_cons, List.getElem_ofFn, List.length_flatten]
    rw [show xs.length + 1 = (x :: xs).length from rfl, List.take_length]

private lemma lcRun_outerCells_le (cells : List Cell) (shrunk : List ℕ) (M : Map) (side : List ℕ) :
    let O := cropOuterCellsDet cells shrunk M side
    O.length ≤ cells.length ∧
    (O.map Cell.ports).flatten.length ≤ (cells.map Cell.ports).flatten.length ∧
    (O.map Cell.verts).flatten.length ≤ (cells.map Cell.verts).flatten.length ∧
    (O.map Cell.edges).flatten.length ≤ (cells.map Cell.edges).flatten.length := by
  intro O
  have haux : ∀ k (hk : k ≤ cells.length),
      let Ok := (List.range k).filterMap fun i =>
        if side.getD (shrunk.getD i 0) 0 == 1 then
          some (Cell.mk (cells.getD i emptyCell).ports (cells.getD i emptyCell).verts
            (cells.getD i emptyCell).edges
            (((keptFlagsBySide M side).map Fin.val).idxOf (shrunk.getD i 0)))
        else none
      Ok.length ≤ k ∧
      (Ok.map Cell.ports).flatten.length ≤ ((cells.take k).map Cell.ports).flatten.length ∧
      (Ok.map Cell.verts).flatten.length ≤ ((cells.take k).map Cell.verts).flatten.length ∧
      (Ok.map Cell.edges).flatten.length ≤ ((cells.take k).map Cell.edges).flatten.length := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_lt : k < cells.length := by wr_omega
      obtain ⟨h1, h2, h3, h4⟩ := ih (by wr_omega)
      dsimp only at h1 h2 h3 h4 ⊢
      rw [List.range_succ, List.filterMap_append, List.take_succ_eq_append_getElem hk_lt]
      simp only [List.filterMap_cons, List.filterMap_nil, List.length_append, List.map_append,
        List.flatten_append, List.map_singleton, List.flatten_singleton]
      split_ifs
      · simp only [List.length_singleton, List.map_singleton, List.flatten_singleton,
          List.getD_eq_getElem _ _ hk_lt]
        exact ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩
      · simp only [List.length_nil, List.map_nil, List.flatten_nil, Nat.add_zero]
        exact ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩
  simpa [O, cropOuterCellsDet, List.take_length] using haux cells.length (le_refl _)

private def lcCropD2RestCells (idx : Lemma107Idx) (wp : LcRunCropWorkPtrs) : Assn :=
  Assn.list wp.pFace (idx.R.cells.map Cell.face) *
  Assn.list wp.pNp (idx.R.cells.map fun c => c.ports.length) *
  Assn.list wp.pChTab (lcChordTabDet idx.R.cells fun k =>
    (cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P).getD (9 + 3 * idx.s + 2 * idx.K + k) []) *
  Assn.list wp.pEdgeCell (lcEdgeCellTabDet idx.R.cells idx.S.graph.m)

section DoPostBProof

attribute [local irreducible] letterCrossCropDet cylParts encParts Lemma107Idx.cylEnc
  TracedMap.fullTrace lcSideMaskDet lcChordTabDet lcEdgeCellTabDet lcNodeMaskDet
  oldToNewTable keptFlagsBySide cropOuterCellsDet lcCropD2RestCells

set_option maxHeartbeats 800000 in
/-- Verification of `lcRunCropDoPostB` with explicit linear cost. -/
public theorem lcRunCropDoPostB_meets {w : ℕ} {p : Program}
    {fn filterOuter : ℕ}
    (hproc : p.procs[fn]? = some (lcRunCropDoPostB filterOuter))
    (hFO : Meets w p filterOuter ((lcFilterOuterCellsSpec w).withCost fun x _ => lcFilterOuterCellsCost x)) :
    Meets w p fn ((lcRunCropDoPostBSpec w).withCost fun x _ =>
      lcRunCropDoPostBCost x.1.cylEnc.length) := by
  sep_enter ⟨idx, wp, side⟩ with hf hwpFits hsideL hsideIff hpSide hpOTN hpOC hr0w hpcw hpPM hw10
  obtain ⟨hF_le, hR_le, _, _, hnc_le, _, _, _, _, hpF_le, hvF_le, heF_le⟩ :=
    lcRun_cylParts_size_bounds idx hf
  generalize hD_eq : lcRunCropWorkDesc idx wp = D
  obtain ⟨hDL, hD11, hD12, hD13, hD14, hD15, hD16, hD19, hD22, hD28⟩ :=
    lcRunCropDoPostB_work_getElems idx wp hD_eq
  generalize hcr_eq : letterCrossCropDet idx = cr at *
  have hOuter_eq : cr.outerCells = cropOuterCellsDet idx.R.cells
      (List.ofFn fun i : Fin idx.R.cells.length => (idx.T.shrunkFace idx.arcChoice i).1)
      idx.T.map.toMap cr.sideOut_g := by
    have hraw := hf.hRawG_eq; rw [hcr_eq] at hraw
    exact hraw.2.2.2.2.2.2.2.2.2.2.2.1
  have hLinks : lcRunCropWorkDesc idx wp = D ∧ letterCrossCropDet idx = cr := ⟨hD_eq, hcr_eq⟩
  clear hD_eq hcr_eq
  have hwpW : wp.pWork + 30 < 2 ^ w := hwpFits.1
  have hWorkUnp : lcRunCropWorkAssn idx wp = Assn.list wp.pWork D *
      lcRunCropMapAssn idx wp * lcRunCropCellsAssn idx wp := by rw [← hLinks.1]; rfl
  sep_apply hWorkUnp
  sep_step; rw [hD11]; sep_step; rw [hD12]; sep_step; rw [hD13]; sep_step; rw [hD14]
  sep_step; rw [hD15]; sep_step; rw [hD16]; sep_step; rw [hD19]; sep_step; rw [hD22]; sep_step; rw [hD28]
  clear hD11 hD12 hD13 hD14 hD15 hD16 hD19 hD22 hD28
  sep_step; sep_step; sep_step
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hwpPF, hwpPO, hwpVF, hwpVO, hwpEF, hwpEO, _, _, hwpShr⟩ := hwpFits
  let nc := idx.R.cells.length; let rCap := idx.R.encode.length
  have hOC_sp : Assn.free pOutCells (2 * nc + 3 * (rCap + nc + 1)) =
      Assn.free pOutCells nc * Assn.free (pOutCells + nc) nc *
      Assn.free qPF rCap * Assn.free (qPF + rCap) (nc + 1) *
      Assn.free qVF rCap * Assn.free (qVF + rCap) (nc + 1) *
      Assn.free qEF rCap * Assn.free (qEF + rCap) (nc + 1) := by
    have hsum : 2 * nc + 3 * (rCap + nc + 1) =
        nc + nc + rCap + (nc + 1) + rCap + (nc + 1) + rCap + (nc + 1) := by wr_omega
    rw [hsum, Assn.free_add', Assn.free_add', Assn.free_add', Assn.free_add',
        Assn.free_add', Assn.free_add', Assn.free_add']
    repeat apply congrArg₂ (· * ·)
    all_goals first | rfl | (apply congrArg (fun p => Assn.free p _); dsimp only [nc, rCap]; wr_omega)
  sep_apply hOC_sp
  have hCellsUnp : lcRunCropCellsAssn idx wp = lcCropD2RestCells idx wp *
      Assn.list wp.pPF ((idx.R.cells.map Cell.ports).flatten ++ List.replicate (rCap - (idx.R.cells.map Cell.ports).flatten.length) 0) *
      Assn.list wp.pPO (csrListOffs (idx.R.cells.map Cell.ports)) *
      Assn.list wp.pVF ((idx.R.cells.map Cell.verts).flatten ++ List.replicate (rCap - (idx.R.cells.map Cell.verts).flatten.length) 0) *
      Assn.list wp.pVO (csrListOffs (idx.R.cells.map Cell.verts)) *
      Assn.list wp.pEF ((idx.R.cells.map Cell.edges).flatten ++ List.replicate (rCap - (idx.R.cells.map Cell.edges).flatten.length) 0) *
      Assn.list wp.pEO (csrListOffs (idx.R.cells.map Cell.edges)) *
      Assn.list wp.pShr (List.ofFn fun i : Fin nc => (idx.T.shrunkFace idx.arcChoice i).1) := by
    unfold lcRunCropCellsAssn lcCropD2RestCells; dsimp only [nc, rCap]; ac_rfl
  sep_apply hCellsUnp
  have hsh_len : (List.ofFn fun i : Fin nc => (idx.T.shrunkFace idx.arcChoice i).1).length = nc :=
    List.length_ofFn
  have hsh_lt : ∀ u ∈ List.ofFn fun i : Fin nc => (idx.T.shrunkFace idx.arcChoice i).1, u < idx.T.map.F :=
    hf.hShrunk_lt
  rw [← lcRun_oldToNewTable_congr hsideIff]
  sep_step from ({
    cells := idx.R.cells,
    shrunk := List.ofFn fun i : Fin nc => (idx.T.shrunkFace idx.arcChoice i).1,
    M := idx.T.map.toMap, side := side, cap := rCap
  } : FilterOuterInput)
  rw [lcRun_oldToNewTable_congr hsideIff]
  have hO_eq : cropOuterCellsDet idx.R.cells
      (List.ofFn fun i : Fin nc => (idx.T.shrunkFace idx.arcChoice i).1)
      idx.T.map.toMap side = cr.outerCells := by
    rw [hOuter_eq]
    exact lcRun_cropOuterCellsDet_congr hsh_lt hsh_len hsideIff
  obtain ⟨hO_nc, hOp_le, hOv_le, hOe_le⟩ :=
    lcRun_outerCells_le idx.R.cells
      (List.ofFn fun i : Fin nc => (idx.T.shrunkFace idx.arcChoice i).1) idx.T.map.toMap side
  rw [hO_eq] at hO_nc hOp_le hOv_le hOe_le hkc ⊢
  rw [lcRun_list_pad_split pOutCells (cr.outerCells.map Cell.face) (nc - cr.outerCells.length),
      lcRun_list_pad_split (pOutCells + nc) (cr.outerCells.map fun c => c.ports.length) (nc - cr.outerCells.length),
      lcRun_list_pad_split qPF (cr.outerCells.map Cell.ports).flatten (rCap - (cr.outerCells.map Cell.ports).flatten.length),
      lcRun_list_pad_split (qPF + rCap) (csrListOffs (cr.outerCells.map Cell.ports)) (nc - cr.outerCells.length),
      lcRun_list_pad_split qVF (cr.outerCells.map Cell.verts).flatten (rCap - (cr.outerCells.map Cell.verts).flatten.length),
      lcRun_list_pad_split (qVF + rCap) (csrListOffs (cr.outerCells.map Cell.verts)) (nc - cr.outerCells.length),
      lcRun_list_pad_split qEF (cr.outerCells.map Cell.edges).flatten (rCap - (cr.outerCells.map Cell.edges).flatten.length),
      lcRun_list_pad_split (qEF + rCap) (csrListOffs (cr.outerCells.map Cell.edges)) (nc - cr.outerCells.length)]
  subst kc
  have hpoL : (csrListOffs (cr.outerCells.map Cell.ports)).length = cr.outerCells.length + 1 := by
    simp [csrListOffs]
  have hvoL : (csrListOffs (cr.outerCells.map Cell.verts)).length = cr.outerCells.length + 1 := by
    simp [csrListOffs]
  have heoL : (csrListOffs (cr.outerCells.map Cell.edges)).length = cr.outerCells.length + 1 := by
    simp [csrListOffs]
  sep_step; have htp' : tp = (cr.outerCells.map Cell.ports).flatten.length := by
    rw [htp]; simpa using lcRun_csrListOffs_last (cr.outerCells.map Cell.ports)
  subst tp
  sep_step; have htv' : tv = (cr.outerCells.map Cell.verts).flatten.length := by
    rw [htv]; simpa using lcRun_csrListOffs_last (cr.outerCells.map Cell.verts)
  subst tv
  sep_step; have hte' : te = (cr.outerCells.map Cell.edges).flatten.length := by
    rw [hte]; simpa using lcRun_csrListOffs_last (cr.outerCells.map Cell.edges)
  subst te
  sep_apply (show Assn.free pPostMeta 6 = Assn.list pPostMeta (List.replicate 6 0) from rfl)
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  rw [lcRun_postMeta_set6, htp', htv', hte']
  sep_apply hCellsUnp.symm
  sep_apply hWorkUnp.symm
  dsimp only [lcFilterOuterCellsCost, lcRunCropDoPostBCost, nc, rCap]
  refine SE.ret ((EvalsTo.reg 19).congr_val rfl) rfl rfl ?_
  dsimp only [Spec.withCost, lcRunCropDoPostBSpec]
  rw [hLinks.2]
  sep_exists pSide, pOTN, pOutCells, pPostMeta
  simp only [Expr.size]; wr_omega

end DoPostBProof

end MinorDecomp
