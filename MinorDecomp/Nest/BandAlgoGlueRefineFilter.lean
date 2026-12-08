/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoGlueRefine
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Glue procedures of the band programs: rectangle cells, masks, and inner paths

After peeling the rectangle map `M_rect` from `M_rim` (`lcRectPeelStage`), the band programs need:
- the cell arrays of `rectKeptCellsDet cells (fun k => faceAs.getD (k + 1) 0) side otn embV embE`,
- `rectVMask = markListMask n (lcNodeList M_rect ++ rectCells.flatMap Cell.verts)`,
- `rectEMask = markListMask m (rectCells.flatMap Cell.edges)`,
- `inR = trR_nds.tail.dropLast.map embV` and `inL = trL_nds.tail.dropLast.map embV`.

This file provides:
1. `lcMapCsrItem`: copies and maps list `i` of a flat CSR list through a table `pTbl` to the end
   of another flat CSR list (using `lcMapSliceOff`).
2. `lcFilterRectCellsCore`: one pass over `cells`, writing the cell arrays of `rectKeptCellsDet`
   in `O(|cells| + Σ |items| + 1)`.
3. `lcRectMasksAndIn`: writes `rectVMask`, `rectEMask`, `inR`, `inL` via `lcNodeMask`, `lcSetSlice`
   and `"bc.mapIdxSlice"`.
4. `lcFilterRectCells`: composes `lcFilterRectCellsCore` and `lcRectMasksAndIn`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall

public section

/-! ## Pure bridge lemmas -/

/-- `lcNodeMaskDet M n` equals `markListMask n (lcNodeList M)`. -/
theorem lcNodeMaskDet_eq_markListMask (M : NodeMap) (n : ℕ) :
    lcNodeMaskDet M n = markListMask n (lcNodeList M) := by
  have key : ∀ k, (List.range k).foldl (fun acc z =>
      let c := M.labN z
      if c = 0 then acc else if c - 1 < acc.length then acc.set (c - 1) 1 else acc)
      (List.replicate n 0) =
      markListMask n ((List.range k).filterMap fun z =>
        let c := M.labN z; if c = 0 then none else some (c - 1)) := by
    intro k
    induction k with
    | zero =>
      simp only [List.range_zero, List.foldl_nil, List.filterMap_nil]
      exact replicate_eq_markListMask_nil n
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, ih, List.filterMap_append]
      simp only [List.foldl_cons, List.foldl_nil, List.filterMap_cons, List.filterMap_nil]
      by_cases h0 : M.labN k = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        have h1 := lcSetFold_markListMask_append n [M.labN k - 1]
          ((List.range k).filterMap fun z => let c := M.labN z; if c = 0 then none else some (c - 1))
        simpa [lcSetFold] using h1
  exact key M.F

/-- Prefix of `rectKeptCellsDet` over the first `k` cells. -/
@[expose] def lcRectCell (cells : List Cell) (faceAs side otn embV embE : List ℕ) (i : ℕ) :
    Option Cell :=
  if side.getD (faceAs.getD (i + 1) 0) 0 = 1 then
    let c := cells.getD i emptyCell
    some ⟨c.ports.map (embV.getD · 0), c.verts.map (embV.getD · 0),
      c.edges.map (embE.getD · 0), otn.getD (faceAs.getD (i + 1) 0) 0⟩
  else none

@[expose] def lcRectPref (cells : List Cell) (faceAs side otn embV embE : List ℕ) (k : ℕ) :
    List Cell :=
  (List.range k).filterMap (lcRectCell cells faceAs side otn embV embE)

theorem lcRectPref_full (cells : List Cell) (faceAs side otn embV embE : List ℕ) :
    lcRectPref cells faceAs side otn embV embE cells.length =
      rectKeptCellsDet cells (fun k => faceAs.getD (k + 1) 0) side otn
        (embV.getD · 0) (embE.getD · 0) := by
  have key : ∀ l : List ℕ, l.filterMap (lcRectCell cells faceAs side otn embV embE) =
      (l.filter fun i => decide (side.getD (faceAs.getD (i + 1) 0) 0 = 1)).map fun i =>
        let c := cells.getD i { ports := [], verts := [], edges := [], face := 0 }
        { ports := c.ports.map (embV.getD · 0), verts := c.verts.map (embV.getD · 0),
          edges := c.edges.map (embE.getD · 0), face := otn.getD (faceAs.getD (i + 1) 0) 0 } := by
    intro l
    induction l with
    | nil => rfl
    | cons i is ih =>
      simp only [List.filterMap_cons, List.filter_cons]
      by_cases h : side.getD (faceAs.getD (i + 1) 0) 0 = 1
      · have hsome : lcRectCell cells faceAs side otn embV embE i =
            some ⟨(cells.getD i emptyCell).ports.map (embV.getD · 0),
              (cells.getD i emptyCell).verts.map (embV.getD · 0),
              (cells.getD i emptyCell).edges.map (embE.getD · 0),
              otn.getD (faceAs.getD (i + 1) 0) 0⟩ := by
          unfold lcRectCell; exact ite_eq_left h
        rw [hsome]
        simp only [h, decide_true, ↓reduceIte, List.map_cons, ih]
        rfl
      · have hnone : lcRectCell cells faceAs side otn embV embE i = none := by
          unfold lcRectCell; exact ite_eq_right h
        rw [hnone]
        simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact ih
  exact key (List.range cells.length)

theorem lcRectPref_succ (cells : List Cell) (faceAs side otn embV embE : List ℕ) (k : ℕ) :
    lcRectPref cells faceAs side otn embV embE (k + 1) =
      lcRectPref cells faceAs side otn embV embE k ++
        (lcRectCell cells faceAs side otn embV embE k).toList := by
  simp only [lcRectPref, List.range_succ, List.filterMap_append]
  cases h : lcRectCell cells faceAs side otn embV embE k <;> simp [h]

theorem lcRectPref_length_le (cells : List Cell) (faceAs side otn embV embE : List ℕ) (k : ℕ) :
    (lcRectPref cells faceAs side otn embV embE k).length ≤ k := by
  induction k with
  | zero => simp [lcRectPref]
  | succ k ih =>
    rw [lcRectPref_succ]
    cases lcRectCell cells faceAs side otn embV embE k <;> simp <;> wr_omega

theorem lcRectPref_flat_le (cells : List Cell) (faceAs side otn embV embE : List ℕ)
    (f : Cell → List ℕ)
    (hf : ∀ k c, lcRectCell cells faceAs side otn embV embE k = some c →
      (f c).length = (f (cells.getD k emptyCell)).length)
    (k : ℕ) (hk : k ≤ cells.length) :
    ((lcRectPref cells faceAs side otn embV embE k).map f).flatten.length ≤
      ((cells.map f).take k).flatten.length := by
  induction k with
  | zero => simp [lcRectPref]
  | succ k ih =>
    have ih := ih (by wr_omega)
    have hk' : k < cells.length := by wr_omega
    have hsucc : ((cells.map f).take (k + 1)).flatten.length =
        ((cells.map f).take k).flatten.length + (f cells[k]).length := by
      rw [glueFlat_take_succ (cells.map f) (by simpa using hk'), List.length_append,
        List.getElem_map]
    rw [lcRectPref_succ, hsucc]
    cases hc : lcRectCell cells faceAs side otn embV embE k with
    | none => simp only [Option.toList_none, List.append_nil]; wr_omega
    | some c =>
      have hfc := hf k c hc
      rw [List.getD_eq_getElem _ _ hk'] at hfc
      simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil,
        List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
        List.length_append, hfc]
      wr_omega

/-- For `xs.length ≥ 2`, `(xs.drop 1).take (xs.length - 2) = xs.tail.dropLast`. -/
theorem slice_tail_dropLast (xs : List ℕ) :
    (xs.drop 1).take (xs.length - 2) = xs.tail.dropLast := by
  cases xs with
  | nil => rfl
  | cons a as =>
    simp only [List.drop_succ_cons, List.drop_zero, List.tail_cons, List.length_cons]
    have hsub : as.length + 1 - 2 = as.length - 1 := by wr_omega
    rw [hsub, List.dropLast_eq_take]

end

/-! ## 1. `lcMapCsrItem`: map one CSR list through a table to the end of another CSR list -/

@[expose] public section

/-- Copy list `i` of the flat CSR list at `(pF, pO)`, mapped through `pTbl`, to position `t` of
the flat CSR list at `(qF, qO)`, writing `t` as offset `k` at `qO`. Return the list length. -/
wram_def lcMapCsrItem (mapSliceOff : ℕ) (pF, pO, i, pTbl, qF, qO, k, t) {
  lo := mem[pO + i]
  hi := mem[pO + i + 1]
  mem[qO + k] := t
  x := mapSliceOff(pF, lo, hi - lo, pTbl, qF, t)
  return hi - lo
}

/-- Input of `lcMapCsrItem`. -/
structure MapCsrItemInput where
  xss : List (List ℕ)
  R : List ℕ
  i : ℕ
  tbl : List ℕ
  yss : List (List ℕ)
  mF : ℕ
  mO : ℕ

/-- The post owns the flat list and offsets of `yss ++ [(xss.getD i []).map (tbl.getD · 0)]`. -/
def lcMapCsrItemSpec (w : ℕ) : Spec MapCsrItemInput where
  pre := fun x args =>
    ⨆ (pF : ℕ) (pO : ℕ) (pTbl : ℕ) (qF : ℕ) (qO : ℕ),
      ⌜args = [pF, pO, x.i, pTbl, qF, qO, x.yss.length, x.yss.flatten.length] ∧
        x.i < x.xss.length ∧ (x.xss.getD x.i []).length ≤ x.mF ∧ 0 < x.mO ∧
        (∀ v ∈ x.xss.getD x.i [], v < x.tbl.length) ∧
        pF + (x.xss.flatten ++ x.R).length < 2 ^ w ∧ pO + x.xss.length + 1 < 2 ^ w ∧
        pTbl + x.tbl.length < 2 ^ w ∧
        qF + x.yss.flatten.length + x.mF < 2 ^ w ∧ qO + x.yss.length + x.mO < 2 ^ w ∧
        1 < 2 ^ w⌝ *
      Assn.list pF (x.xss.flatten ++ x.R) * Assn.list pO (csrListOffs x.xss) *
      Assn.list pTbl x.tbl *
      Assn.list qF (x.yss.flatten ++ List.replicate x.mF 0) *
      Assn.list qO (lcOffsPref x.yss ++ List.replicate x.mO 0)
  post := fun x args ret =>
    ⨆ (pF : ℕ) (pO : ℕ) (pTbl : ℕ) (qF : ℕ) (qO : ℕ),
      let Y := (x.xss.getD x.i []).map (x.tbl.getD · 0)
      ⌜args = [pF, pO, x.i, pTbl, qF, qO, x.yss.length, x.yss.flatten.length] ∧
        ret = (x.xss.getD x.i []).length⌝ *
      Assn.list pF (x.xss.flatten ++ x.R) * Assn.list pO (csrListOffs x.xss) *
      Assn.list pTbl x.tbl *
      Assn.list qF ((x.yss ++ [Y]).flatten ++ List.replicate (x.mF - Y.length) 0) *
      Assn.list qO (lcOffsPref (x.yss ++ [Y]) ++ List.replicate (x.mO - 1) 0)

end

public theorem lcMapCsrItem_meets {w : ℕ} {p : Program} {fn mapSliceOff : ℕ}
    (hp : p.procs[fn]? = some (lcMapCsrItem mapSliceOff))
    (hms : Meets w p mapSliceOff ((lcMapSliceOffSpec w).withCost fun x _ => 50 * x.len + 20)) :
    Meets w p fn ((lcMapCsrItemSpec w).withCost fun x _ =>
      50 * (x.xss.getD x.i []).length + 65) := by
  sep_enter x with hix hmF hmO hvlt hpF hpO hpT hqF hqO hw
  rcases x with ⟨xss, R, i, tbl, yss, mF, mO⟩
  dsimp only at *
  wr_set X := xss.getD i [] with hX
  wr_set Y := X.map (tbl.getD · 0) with hY
  have hYL : Y.length = X.length := by simp [Y]
  have hXi : X = xss[i] := List.getD_eq_getElem _ _ hix
  have hsl := glue_flatten_slice xss hix R
  rw [← hXi] at hsl
  have hsucc := glueFlat_take_succ xss hix
  rw [← hXi] at hsucc
  have hsuccL : (xss.take (i + 1)).flatten.length = (xss.take i).flatten.length + X.length := by
    rw [hsucc, List.length_append]
  have hle := glueFlat_take_length_le xss (i + 1)
  have hoffs : ∀ j (hj : j < (csrListOffs xss).length), (csrListOffs xss)[j] =
      (xss.take j).flatten.length := by
    intro j hj; simp only [csrListOffs, List.getElem_ofFn]
  have hoL : (csrListOffs xss).length = xss.length + 1 := by simp [csrListOffs]
  sep_step
  have hlo' : lo = (xss.take i).flatten.length := hlo.trans (hoffs i (by wr_omega))
  subst hlo'
  sep_step
  have hhi' : hi = (xss.take i).flatten.length + X.length :=
    (hhi.trans (hoffs (i + 1) (by wr_omega))).trans hsuccL
  subst hhi'
  have hOPL := lcOffsPref_length yss
  sep_step
  rw [glue_set_after (lcOffsPref yss) yss.flatten.length hmO (lcOffsPref_length yss).symm,
    ← lcOffsPref_append yss Y]
  have hvmem : ∀ v ∈ ((xss.flatten ++ R).drop (xss.take i).flatten.length).take X.length,
      v < tbl.length := by rw [hsl.1]; exact hvlt
  sep_step from (⟨xss.flatten ++ R, (xss.take i).flatten.length, X.length, tbl,
    yss.flatten ++ List.replicate mF 0, yss.flatten.length⟩ : MapSliceOffInput)
  rw [hsl.1, ← hY, glue_copy_after_of yss.flatten Y rfl hYL.symm,
    show yss.flatten ++ Y = (yss ++ [Y]).flatten by simp]
  sep_run

/-! ## 2. `lcFilterRectCellsCore`: cell arrays of `rectKeptCellsDet` -/

@[expose] public section

/-- Filter and relabel rectangle cells (`rectKeptCellsDet`), reading cell faces from
`pFA + (i + 1)` and writing the kept cell arrays to `qFace, qNp, qPF, qPO, qVF, qVO, qEF, qEO`.
Returns the number of kept cells. -/
wram_def lcFilterRectCellsCore (mapCsr : ℕ)
    (nc, pFA, pSide, pOtn, pEmbV, pEmbE, pPF, pPO, pVF, pVO, pEF, pEO,
     qFace, qNp, qPF, qPO, qVF, qVO, qEF, qEO) {
  kc := 0
  tp := 0
  tv := 0
  te := 0
  for i in 0 .. nc {
    fa := mem[pFA + (i + 1)]
    sd := mem[pSide + fa]
    if sd == 1 {
      f := mem[pOtn + fa]
      mem[qFace + kc] := f
      np := mapCsr(pPF, pPO, i, pEmbV, qPF, qPO, kc, tp)
      mem[qNp + kc] := np
      tp := tp + np
      nv := mapCsr(pVF, pVO, i, pEmbV, qVF, qVO, kc, tv)
      tv := tv + nv
      ne := mapCsr(pEF, pEO, i, pEmbE, qEF, qEO, kc, te)
      te := te + ne
      kc := kc + 1
    }
  }
  mem[qPO + kc] := tp
  mem[qVO + kc] := tv
  mem[qEO + kc] := te
  return kc
}

/-- Input of `lcFilterRectCellsCore`. -/
structure FilterRectCoreInput where
  cells : List Cell
  faceAs : List ℕ
  side : List ℕ
  otn : List ℕ
  embV : List ℕ
  embE : List ℕ
  cap : ℕ

/-- The post owns the cell arrays of `rectKeptCellsDet`, padded with zeros. -/
def lcFilterRectCellsCoreSpec (w : ℕ) : Spec FilterRectCoreInput where
  pre := fun x args =>
    ⨆ (pFA : ℕ) (pSide : ℕ) (pOtn : ℕ) (pEmbV : ℕ) (pEmbE : ℕ)
      (pPF : ℕ) (pPO : ℕ) (pVF : ℕ) (pVO : ℕ) (pEF : ℕ) (pEO : ℕ)
      (qFace : ℕ) (qNp : ℕ) (qPF : ℕ) (qPO : ℕ) (qVF : ℕ) (qVO : ℕ) (qEF : ℕ) (qEO : ℕ),
      let nc := x.cells.length
      let ps := x.cells.map Cell.ports
      let vs := x.cells.map Cell.verts
      let es := x.cells.map Cell.edges
      ⌜args = [nc, pFA, pSide, pOtn, pEmbV, pEmbE, pPF, pPO, pVF, pVO, pEF, pEO,
          qFace, qNp, qPF, qPO, qVF, qVO, qEF, qEO] ∧
        nc + 1 ≤ x.faceAs.length ∧
        (∀ i < nc, x.faceAs.getD (i + 1) 0 < x.side.length ∧ x.faceAs.getD (i + 1) 0 < x.otn.length) ∧
        (∀ c ∈ x.cells, (∀ v ∈ c.ports, v < x.embV.length) ∧
          (∀ v ∈ c.verts, v < x.embV.length) ∧ (∀ e ∈ c.edges, e < x.embE.length)) ∧
        ps.flatten.length ≤ x.cap ∧ vs.flatten.length ≤ x.cap ∧ es.flatten.length ≤ x.cap ∧
        pFA + x.faceAs.length < 2 ^ w ∧ pSide + x.side.length < 2 ^ w ∧ pOtn + x.otn.length < 2 ^ w ∧
        pEmbV + x.embV.length < 2 ^ w ∧ pEmbE + x.embE.length < 2 ^ w ∧
        pPF + x.cap < 2 ^ w ∧ pVF + x.cap < 2 ^ w ∧ pEF + x.cap < 2 ^ w ∧
        pPO + nc + 1 < 2 ^ w ∧ pVO + nc + 1 < 2 ^ w ∧ pEO + nc + 1 < 2 ^ w ∧
        qFace + nc < 2 ^ w ∧ qNp + nc < 2 ^ w ∧
        qPF + x.cap < 2 ^ w ∧ qVF + x.cap < 2 ^ w ∧ qEF + x.cap < 2 ^ w ∧
        qPO + nc + 1 < 2 ^ w ∧ qVO + nc + 1 < 2 ^ w ∧ qEO + nc + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pFA x.faceAs * Assn.list pSide x.side * Assn.list pOtn x.otn *
      Assn.list pEmbV x.embV * Assn.list pEmbE x.embE *
      Assn.list pPF (ps.flatten ++ List.replicate (x.cap - ps.flatten.length) 0) *
      Assn.list pPO (csrListOffs ps) *
      Assn.list pVF (vs.flatten ++ List.replicate (x.cap - vs.flatten.length) 0) *
      Assn.list pVO (csrListOffs vs) *
      Assn.list pEF (es.flatten ++ List.replicate (x.cap - es.flatten.length) 0) *
      Assn.list pEO (csrListOffs es) *
      Assn.free qFace nc * Assn.free qNp nc * Assn.free qPF x.cap * Assn.free qPO (nc + 1) *
      Assn.free qVF x.cap * Assn.free qVO (nc + 1) * Assn.free qEF x.cap * Assn.free qEO (nc + 1)
  post := fun x args ret =>
    ⨆ (pFA : ℕ) (pSide : ℕ) (pOtn : ℕ) (pEmbV : ℕ) (pEmbE : ℕ)
      (pPF : ℕ) (pPO : ℕ) (pVF : ℕ) (pVO : ℕ) (pEF : ℕ) (pEO : ℕ)
      (qFace : ℕ) (qNp : ℕ) (qPF : ℕ) (qPO : ℕ) (qVF : ℕ) (qVO : ℕ) (qEF : ℕ) (qEO : ℕ),
      let nc := x.cells.length
      let ps := x.cells.map Cell.ports
      let vs := x.cells.map Cell.verts
      let es := x.cells.map Cell.edges
      let O := rectKeptCellsDet x.cells (fun k => x.faceAs.getD (k + 1) 0) x.side x.otn
        (x.embV.getD · 0) (x.embE.getD · 0)
      let ops := O.map Cell.ports
      let ovs := O.map Cell.verts
      let oes := O.map Cell.edges
      ⌜args = [nc, pFA, pSide, pOtn, pEmbV, pEmbE, pPF, pPO, pVF, pVO, pEF, pEO,
          qFace, qNp, qPF, qPO, qVF, qVO, qEF, qEO] ∧ ret = O.length⌝ *
      Assn.list pFA x.faceAs * Assn.list pSide x.side * Assn.list pOtn x.otn *
      Assn.list pEmbV x.embV * Assn.list pEmbE x.embE *
      Assn.list pPF (ps.flatten ++ List.replicate (x.cap - ps.flatten.length) 0) *
      Assn.list pPO (csrListOffs ps) *
      Assn.list pVF (vs.flatten ++ List.replicate (x.cap - vs.flatten.length) 0) *
      Assn.list pVO (csrListOffs vs) *
      Assn.list pEF (es.flatten ++ List.replicate (x.cap - es.flatten.length) 0) *
      Assn.list pEO (csrListOffs es) *
      Assn.list qFace (O.map Cell.face ++ List.replicate (nc - O.length) 0) *
      Assn.list qNp (O.map (fun c => c.ports.length) ++ List.replicate (nc - O.length) 0) *
      Assn.list qPF (ops.flatten ++ List.replicate (x.cap - ops.flatten.length) 0) *
      Assn.list qPO (csrListOffs ops ++ List.replicate (nc - O.length) 0) *
      Assn.list qVF (ovs.flatten ++ List.replicate (x.cap - ovs.flatten.length) 0) *
      Assn.list qVO (csrListOffs ovs ++ List.replicate (nc - O.length) 0) *
      Assn.list qEF (oes.flatten ++ List.replicate (x.cap - oes.flatten.length) 0) *
      Assn.list qEO (csrListOffs oes ++ List.replicate (nc - O.length) 0)

/-- Cost of `lcFilterRectCellsCore`: `O(|cells| + Σ |items| + 1)`. -/
def lcFilterRectCellsCoreCost (x : FilterRectCoreInput) : ℕ :=
  340 * x.cells.length + 55 * ((x.cells.map Cell.ports).flatten.length +
    (x.cells.map Cell.verts).flatten.length + (x.cells.map Cell.edges).flatten.length) + 70

end

set_option maxHeartbeats 4000000 in
public theorem lcFilterRectCellsCore_meets {w : ℕ} {p : Program} {fn mapCsr : ℕ}
    (hp : p.procs[fn]? = some (lcFilterRectCellsCore mapCsr))
    (hmc : Meets w p mapCsr ((lcMapCsrItemSpec w).withCost fun x _ =>
      50 * (x.xss.getD x.i []).length + 65)) :
    Meets w p fn ((lcFilterRectCellsCoreSpec w).withCost fun x _ => lcFilterRectCellsCoreCost x) := by
  sep_enter x with hfaL hfaB hcellsB hcP hcV hcE hpFA hpSd hpOt hpEV hpEE hpPF hpVF hpEF
    hpPO hpVO hpEO hqFa hqNp hqPF hqVF hqEF hqPO hqVO hqEO hw
  rcases x with ⟨cells, faceAs, side, otn, embV, embE, cap⟩
  dsimp only [lcFilterRectCellsCoreCost] at *
  wr_set nc := cells.length with hnc
  wr_set ps := cells.map Cell.ports with hps
  wr_set vs := cells.map Cell.verts with hvs
  wr_set es := cells.map Cell.edges with hes
  have hO0 : lcRectPref cells faceAs side otn embV embE 0 = [] := rfl
  have hOP0 : lcOffsPref [] = [] := List.eq_nil_of_length_eq_zero (lcOffsPref_length [])
  sep_apply (show Assn.free qFace nc = Assn.list qFace
      ((lcRectPref cells faceAs side otn embV embE 0).map Cell.face ++
        List.replicate (nc - (lcRectPref cells faceAs side otn embV embE 0).length) 0) by rw [hO0]; rfl)
  sep_apply (show Assn.free qNp nc = Assn.list qNp
      ((lcRectPref cells faceAs side otn embV embE 0).map (fun c => c.ports.length) ++
        List.replicate (nc - (lcRectPref cells faceAs side otn embV embE 0).length) 0) by rw [hO0]; rfl)
  sep_apply (show Assn.free qPF cap = Assn.list qPF
      (((lcRectPref cells faceAs side otn embV embE 0).map Cell.ports).flatten ++ List.replicate
        (cap - ((lcRectPref cells faceAs side otn embV embE 0).map Cell.ports).flatten.length) 0) by
    rw [hO0]; rfl)
  sep_apply (show Assn.free qVF cap = Assn.list qVF
      (((lcRectPref cells faceAs side otn embV embE 0).map Cell.verts).flatten ++ List.replicate
        (cap - ((lcRectPref cells faceAs side otn embV embE 0).map Cell.verts).flatten.length) 0) by
    rw [hO0]; rfl)
  sep_apply (show Assn.free qEF cap = Assn.list qEF
      (((lcRectPref cells faceAs side otn embV embE 0).map Cell.edges).flatten ++ List.replicate
        (cap - ((lcRectPref cells faceAs side otn embV embE 0).map Cell.edges).flatten.length) 0) by
    rw [hO0]; rfl)
  sep_apply (show Assn.free qPO (nc + 1) = Assn.list qPO
      (lcOffsPref ((lcRectPref cells faceAs side otn embV embE 0).map Cell.ports) ++ List.replicate
        (nc + 1 - ((lcRectPref cells faceAs side otn embV embE 0).map Cell.ports).length) 0) by
    rw [hO0, List.map_nil, hOP0]; rfl)
  sep_apply (show Assn.free qVO (nc + 1) = Assn.list qVO
      (lcOffsPref ((lcRectPref cells faceAs side otn embV embE 0).map Cell.verts) ++ List.replicate
        (nc + 1 - ((lcRectPref cells faceAs side otn embV embE 0).map Cell.verts).length) 0) by
    rw [hO0, List.map_nil, hOP0]; rfl)
  sep_apply (show Assn.free qEO (nc + 1) = Assn.list qEO
      (lcOffsPref ((lcRectPref cells faceAs side otn embV embE 0).map Cell.edges) ++ List.replicate
        (nc + 1 - ((lcRectPref cells faceAs side otn embV embE 0).map Cell.edges).length) 0) by
    rw [hO0, List.map_nil, hOP0]; rfl)
  sep_step; sep_step; sep_step; sep_step
  sep_for (fun i (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    let O := lcRectPref cells faceAs side otn embV embE i
    ⟨[nc, pFA, pSide, pOtn, pEmbV, pEmbE, pPF, pPO, pVF, pVO, pEF, pEO,
      qFace, qNp, qPF, qPO, qVF, qVO, qEF, qEO,
      O.length, (O.map Cell.ports).flatten.length, (O.map Cell.verts).flatten.length,
      (O.map Cell.edges).flatten.length, i,
      st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2],
     i ≤ nc, 310 * (nc - i) + 55 * (ps.flatten.length + vs.flatten.length + es.flatten.length -
       ((ps.take i).flatten.length + (vs.take i).flatten.length + (es.take i).flatten.length)) + 25,
     [Assn.list pFA faceAs, Assn.list pSide side, Assn.list pOtn otn,
      Assn.list pEmbV embV, Assn.list pEmbE embE,
      Assn.list pPF (ps.flatten ++ List.replicate (cap - ps.flatten.length) 0),
      Assn.list pPO (csrListOffs ps),
      Assn.list pVF (vs.flatten ++ List.replicate (cap - vs.flatten.length) 0),
      Assn.list pVO (csrListOffs vs),
      Assn.list pEF (es.flatten ++ List.replicate (cap - es.flatten.length) 0),
      Assn.list pEO (csrListOffs es),
      Assn.list qFace (O.map Cell.face ++ List.replicate (nc - O.length) 0),
      Assn.list qNp (O.map (fun c => c.ports.length) ++ List.replicate (nc - O.length) 0),
      Assn.list qPF ((O.map Cell.ports).flatten ++
        List.replicate (cap - (O.map Cell.ports).flatten.length) 0),
      Assn.list qPO (lcOffsPref (O.map Cell.ports) ++
        List.replicate (nc + 1 - (O.map Cell.ports).length) 0),
      Assn.list qVF ((O.map Cell.verts).flatten ++
        List.replicate (cap - (O.map Cell.verts).flatten.length) 0),
      Assn.list qVO (lcOffsPref (O.map Cell.verts) ++
        List.replicate (nc + 1 - (O.map Cell.verts).length) 0),
      Assn.list qEF ((O.map Cell.edges).flatten ++
        List.replicate (cap - (O.map Cell.edges).flatten.length) 0),
      Assn.list qEO (lcOffsPref (O.map Cell.edges) ++
        List.replicate (nc + 1 - (O.map Cell.edges).length) 0)]⟩)
    with ⟨fa0, sd0, f0, np0, nv0, ne0⟩
  · have hi : i < cells.length := by wr_omega
    wr_set O := lcRectPref cells faceAs side otn embV embE i with hOdef
    obtain ⟨hfaSd, hfaOt⟩ := hfaB i hi
    obtain ⟨hcP_b, hcV_b, hcE_b⟩ := hcellsB cells[i] (List.getElem_mem hi)
    have hOL : O.length ≤ i := lcRectPref_length_le cells faceAs side otn embV embE i
    have hOp : (O.map Cell.ports).flatten.length ≤ (ps.take i).flatten.length :=
      lcRectPref_flat_le cells faceAs side otn embV embE Cell.ports
        (fun k c h => by unfold lcRectCell at h; split_ifs at h; cases h; simp) i hinv
    have hOv : (O.map Cell.verts).flatten.length ≤ (vs.take i).flatten.length :=
      lcRectPref_flat_le cells faceAs side otn embV embE Cell.verts
        (fun k c h => by unfold lcRectCell at h; split_ifs at h; cases h; simp) i hinv
    have hOe : (O.map Cell.edges).flatten.length ≤ (es.take i).flatten.length :=
      lcRectPref_flat_le cells faceAs side otn embV embE Cell.edges
        (fun k c h => by unfold lcRectCell at h; split_ifs at h; cases h; simp) i hinv
    have hpS : ((ps.take (i + 1)).flatten).length =
        (ps.take i).flatten.length + cells[i].ports.length := by
      rw [glueFlat_take_succ ps (by simp [ps]; wr_omega), List.length_append]; simp [ps]
    have hvS : ((vs.take (i + 1)).flatten).length =
        (vs.take i).flatten.length + cells[i].verts.length := by
      rw [glueFlat_take_succ vs (by simp [vs]; wr_omega), List.length_append]; simp [vs]
    have heS : ((es.take (i + 1)).flatten).length =
        (es.take i).flatten.length + cells[i].edges.length := by
      rw [glueFlat_take_succ es (by simp [es]; wr_omega), List.length_append]; simp [es]
    have hpL := glueFlat_take_length_le ps (i + 1)
    have hvL := glueFlat_take_length_le vs (i + 1)
    have heL := glueFlat_take_length_le es (i + 1)
    have hgfa : faceAs.getD (i + 1) 0 = faceAs[i + 1]'(by wr_omega) :=
      List.getD_eq_getElem _ _ (by wr_omega)
    have hgc : cells.getD i emptyCell = cells[i] := List.getD_eq_getElem _ _ hi
    have hpi : ps.getD i [] = cells[i].ports := by
      rw [List.getD_eq_getElem _ _ (by simp [ps]; wr_omega)]; simp [ps]
    have hvi : vs.getD i [] = cells[i].verts := by
      rw [List.getD_eq_getElem _ _ (by simp [vs]; wr_omega)]; simp [vs]
    have hei : es.getD i [] = cells[i].edges := by
      rw [List.getD_eq_getElem _ _ (by simp [es]; wr_omega)]; simp [es]
    have hpS' : ((ps.take (i + 1)).flatten).length = (ps.take i).flatten.length + (ps.getD i []).length := by
      rw [hpi]; exact hpS
    have hvS' : ((vs.take (i + 1)).flatten).length = (vs.take i).flatten.length + (vs.getD i []).length := by
      rw [hvi]; exact hvS
    have heS' : ((es.take (i + 1)).flatten).length = (es.take i).flatten.length + (es.getD i []).length := by
      rw [hei]; exact heS
    have hfaSd' : faceAs[i + 1]'(by wr_omega) < side.length := by rw [← hgfa]; exact hfaSd
    have hfaOt' : faceAs[i + 1]'(by wr_omega) < otn.length := by rw [← hgfa]; exact hfaOt
    sep_step
    subst hfa
    sep_step
    sep_step
    · have hside1 : side.getD (faceAs.getD (i + 1) 0) 0 = 1 := by
        rw [hgfa, List.getD_eq_getElem _ _ hfaSd']; wr_omega
      wr_set c' : Cell := ⟨cells[i].ports.map (embV.getD · 0), cells[i].verts.map (embV.getD · 0),
        cells[i].edges.map (embE.getD · 0), otn.getD (faceAs.getD (i + 1) 0) 0⟩ with hc'
      have hsome : lcRectCell cells faceAs side otn embV embE i = some c' := by
        unfold lcRectCell; rw [ite_eq_left hside1, hgc]
      have hO1 : lcRectPref cells faceAs side otn embV embE (i + 1) = O ++ [c'] := by
        rw [lcRectPref_succ, hsome]; rfl
      have hBp : (lcRectPref cells faceAs side otn embV embE (i + 1)).map Cell.ports =
          O.map Cell.ports ++ [(ps.getD i []).map (embV.getD · 0)] := by rw [hO1, hpi]; simp [c']
      have hBv : (lcRectPref cells faceAs side otn embV embE (i + 1)).map Cell.verts =
          O.map Cell.verts ++ [(vs.getD i []).map (embV.getD · 0)] := by rw [hO1, hvi]; simp [c']
      have hBe : (lcRectPref cells faceAs side otn embV embE (i + 1)).map Cell.edges =
          O.map Cell.edges ++ [(es.getD i []).map (embE.getD · 0)] := by rw [hO1, hei]; simp [c']
      have hOL1 : (lcRectPref cells faceAs side otn embV embE (i + 1)).length = O.length + 1 := by
        rw [hO1]; simp
      have hTp : ((lcRectPref cells faceAs side otn embV embE (i + 1)).map Cell.ports).flatten.length =
          (O.map Cell.ports).flatten.length + (ps.getD i []).length := by rw [hBp]; simp
      have hTv : ((lcRectPref cells faceAs side otn embV embE (i + 1)).map Cell.verts).flatten.length =
          (O.map Cell.verts).flatten.length + (vs.getD i []).length := by rw [hBv]; simp
      have hTe : ((lcRectPref cells faceAs side otn embV embE (i + 1)).map Cell.edges).flatten.length =
          (O.map Cell.edges).flatten.length + (es.getD i []).length := by rw [hBe]; simp
      have hpk : (ps.getD i []).length ≤ cap - (O.map Cell.ports).flatten.length := by rw [hpi]; wr_omega
      have hvk : (vs.getD i []).length ≤ cap - (O.map Cell.verts).flatten.length := by rw [hvi]; wr_omega
      have hek : (es.getD i []).length ≤ cap - (O.map Cell.edges).flatten.length := by rw [hei]; wr_omega
      have hpsL : ps.length = nc := by simp [ps, nc]
      have hvsL : vs.length = nc := by simp [vs, nc]
      have hesL : es.length = nc := by simp [es, nc]
      have hcP_b' : ∀ v ∈ ps.getD i [], v < embV.length := by rw [hpi]; exact hcP_b
      have hcV_b' : ∀ v ∈ vs.getD i [], v < embV.length := by rw [hvi]; exact hcV_b
      have hcE_b' : ∀ e ∈ es.getD i [], e < embE.length := by rw [hei]; exact hcE_b
      sep_step
      have hf' : f = c'.face := by
        rw [hf, ← List.getD_eq_getElem _ 0 hfaOt', ← hgfa]
      sep_step
      rw [glue_set_after (m := nc - O.length) (o := O.length) (O.map Cell.face) _ (by wr_omega)
        (by simp)]
      sep_step from (⟨ps, List.replicate (cap - ps.flatten.length) 0, i, embV, O.map Cell.ports,
        cap - (O.map Cell.ports).flatten.length, nc + 1 - (O.map Cell.ports).length⟩ :
        MapCsrItemInput)
      rw [glue_pad_flat_step cap hBp, glue_pad_offs_step (nc + 1) hBp]
      have hnp' : np = c'.ports.length := by rw [hnp, hpi]; simp [c']
      sep_step
      rw [glue_set_after (m := nc - O.length) (o := O.length) (O.map fun c => c.ports.length) _
        (by wr_omega) (by simp)]
      sep_step
      sep_step from (⟨vs, List.replicate (cap - vs.flatten.length) 0, i, embV, O.map Cell.verts,
        cap - (O.map Cell.verts).flatten.length, nc + 1 - (O.map Cell.verts).length⟩ :
        MapCsrItemInput)
      rw [glue_pad_flat_step cap hBv, glue_pad_offs_step (nc + 1) hBv]
      sep_step
      sep_step from (⟨es, List.replicate (cap - es.flatten.length) 0, i, embE, O.map Cell.edges,
        cap - (O.map Cell.edges).flatten.length, nc + 1 - (O.map Cell.edges).length⟩ :
        MapCsrItemInput)
      rw [glue_pad_flat_step cap hBe, glue_pad_offs_step (nc + 1) hBe,
        glue_pad_word_step Cell.face nc hO1 hf',
        glue_pad_word_step (fun c => c.ports.length) nc hO1 hnp']
      subst hne
      sep_step
      sep_step
    · have hne : side.getD (faceAs.getD (i + 1) 0) 0 ≠ 1 := by
        rw [hgfa, List.getD_eq_getElem _ _ hfaSd', ← hsd]; exact hcond
      have hnone : lcRectCell cells faceAs side otn embV embE i = none := by
        unfold lcRectCell; exact ite_eq_right hne
      have hstay : lcRectPref cells faceAs side otn embV embE (i + 1) = O := by
        rw [lcRectPref_succ, hnone, Option.toList_none, List.append_nil]
      rw [← hstay]
      sep_step
  · wr_set O := lcRectPref cells faceAs side otn embV embE nc with hOdef
    have hOL : O.length ≤ nc := lcRectPref_length_le cells faceAs side otn embV embE nc
    have e1 : nc + 1 - (O.map Cell.ports).length - 1 = nc - O.length := by
      simp only [List.length_map]; wr_omega
    have e2 : nc + 1 - (O.map Cell.verts).length - 1 = nc - O.length := by
      simp only [List.length_map]; wr_omega
    have e3 : nc + 1 - (O.map Cell.edges).length - 1 = nc - O.length := by
      simp only [List.length_map]; wr_omega
    have hl1 := lcOffsPref_length (O.map Cell.ports)
    have hl2 := lcOffsPref_length (O.map Cell.verts)
    have hl3 := lcOffsPref_length (O.map Cell.edges)
    simp only [List.length_map] at hl1 hl2 hl3
    sep_step
    rw [glue_set_after (m := nc + 1 - (O.map Cell.ports).length) (o := O.length)
      (lcOffsPref (O.map Cell.ports)) _ (by simp; wr_omega) (by simp [lcOffsPref_length]),
      ← csrListOffs_eq_lcOffsPref, e1]
    sep_step
    rw [glue_set_after (m := nc + 1 - (O.map Cell.verts).length) (o := O.length)
      (lcOffsPref (O.map Cell.verts)) _ (by simp; wr_omega) (by simp [lcOffsPref_length]),
      ← csrListOffs_eq_lcOffsPref, e2]
    sep_step
    rw [glue_set_after (m := nc + 1 - (O.map Cell.edges).length) (o := O.length)
      (lcOffsPref (O.map Cell.edges)) _ (by simp; wr_omega) (by simp [lcOffsPref_length]),
      ← csrListOffs_eq_lcOffsPref, e3]
    have hfull : O = rectKeptCellsDet cells (fun k => faceAs.getD (k + 1) 0) side otn
        (embV.getD · 0) (embE.getD · 0) := lcRectPref_full cells faceAs side otn embV embE
    have ht1 := glueFlat_take_length_le ps nc
    have ht2 := glueFlat_take_length_le vs nc
    have ht3 := glueFlat_take_length_le es nc
    rw [hfull]
    sep_run

/-! ## 3. `lcRectMasksAndIn` and `lcFilterRectCells` -/

@[expose] public section

/-- Build `rectVMask`, `rectEMask`, `inR`, `inL` from the label codes of `M_rect`, the kept
rectangle cell vertex/edge flat lists, `embV`, and the traced path node lists `trR_nds`,
`trL_nds`. -/
wram_def lcRectMasksAndIn (nodeMask setSlice mapSlice : ℕ)
    (pLbR, FR, nG, mG, qVF, tv, qEF, te, pEmbV, pNdsR, nR, pNdsL, nL,
     pRVMask, pREMask, pInR, pInL) {
  r1 := nodeMask(pLbR, FR, nG, pRVMask)
  r2 := setSlice(qVF, 0, tv, pRVMask, nG, 1)
  r3 := setSlice(qEF, 0, te, pREMask, mG, 1)
  r4 := mapSlice(pNdsR, 1, nR - 2, pEmbV, pInR)
  r5 := mapSlice(pNdsL, 1, nL - 2, pEmbV, pInL)
  return 0
}

/-- Input of `lcRectMasksAndIn`. -/
structure RectMasksInput where
  M_rect : NodeMap
  capM : ℕ
  nG : ℕ
  mG : ℕ
  rectCells : List Cell
  capC : ℕ
  embV : List ℕ
  ndsR : List ℕ
  ndsL : List ℕ

/-- The post owns `rectVMask`, `rectEMask`, `inR`, and `inL` of `lcRectPeelStage`. -/
def lcRectMasksAndInSpec (w : ℕ) : Spec RectMasksInput where
  pre := fun x args =>
    ⨆ (pLbR : ℕ) (qVF : ℕ) (qEF : ℕ) (pEmbV : ℕ) (pNdsR : ℕ) (pNdsL : ℕ)
      (pRVMask : ℕ) (pREMask : ℕ) (pInR : ℕ) (pInL : ℕ),
      let ovs := (x.rectCells.map Cell.verts).flatten
      let oes := (x.rectCells.map Cell.edges).flatten
      ⌜args = [pLbR, x.M_rect.F, x.nG, x.mG, qVF, ovs.length, qEF, oes.length,
          pEmbV, pNdsR, x.ndsR.length, pNdsL, x.ndsL.length, pRVMask, pREMask, pInR, pInL] ∧
        x.M_rect.F ≤ x.capM ∧ ovs.length ≤ x.capC ∧ oes.length ≤ x.capC ∧
        2 ≤ x.ndsR.length ∧ 2 ≤ x.ndsL.length ∧
        (∀ v ∈ x.ndsR.tail.dropLast, v < x.embV.length) ∧
        (∀ v ∈ x.ndsL.tail.dropLast, v < x.embV.length) ∧
        pLbR + x.capM < 2 ^ w ∧ qVF + x.capC < 2 ^ w ∧ qEF + x.capC < 2 ^ w ∧
        pEmbV + x.embV.length < 2 ^ w ∧
        pNdsR + x.ndsR.length < 2 ^ w ∧ pNdsL + x.ndsL.length < 2 ^ w ∧
        pRVMask + x.nG < 2 ^ w ∧ pREMask + x.mG < 2 ^ w ∧
        pInR + (x.ndsR.length - 2) < 2 ^ w ∧ pInL + (x.ndsL.length - 2) < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list pLbR (tab x.capM x.M_rect.labN) *
      Assn.list qVF (ovs ++ List.replicate (x.capC - ovs.length) 0) *
      Assn.list qEF (oes ++ List.replicate (x.capC - oes.length) 0) *
      Assn.list pEmbV x.embV * Assn.list pNdsR x.ndsR * Assn.list pNdsL x.ndsL *
      Assn.free pRVMask x.nG * Assn.free pREMask x.mG *
      Assn.free pInR (x.ndsR.length - 2) * Assn.free pInL (x.ndsL.length - 2)
  post := fun x args ret =>
    ⨆ (pLbR : ℕ) (qVF : ℕ) (qEF : ℕ) (pEmbV : ℕ) (pNdsR : ℕ) (pNdsL : ℕ)
      (pRVMask : ℕ) (pREMask : ℕ) (pInR : ℕ) (pInL : ℕ),
      let ovs := (x.rectCells.map Cell.verts).flatten
      let oes := (x.rectCells.map Cell.edges).flatten
      ⌜args = [pLbR, x.M_rect.F, x.nG, x.mG, qVF, ovs.length, qEF, oes.length,
          pEmbV, pNdsR, x.ndsR.length, pNdsL, x.ndsL.length, pRVMask, pREMask, pInR, pInL] ∧
        ret = 0⌝ *
      Assn.list pLbR (tab x.capM x.M_rect.labN) *
      Assn.list qVF (ovs ++ List.replicate (x.capC - ovs.length) 0) *
      Assn.list qEF (oes ++ List.replicate (x.capC - oes.length) 0) *
      Assn.list pEmbV x.embV * Assn.list pNdsR x.ndsR * Assn.list pNdsL x.ndsL *
      Assn.list pRVMask (markListMask x.nG (lcNodeList x.M_rect ++ x.rectCells.flatMap Cell.verts)) *
      Assn.list pREMask (markListMask x.mG (x.rectCells.flatMap Cell.edges)) *
      Assn.list pInR (x.ndsR.tail.dropLast.map (x.embV.getD · 0)) *
      Assn.list pInL (x.ndsL.tail.dropLast.map (x.embV.getD · 0))

/-- Cost of `lcRectMasksAndIn`: `O(M_rect.F + |verts| + |edges| + |ndsR| + |ndsL| + 1)`. -/
def lcRectMasksAndInCost (x : RectMasksInput) : ℕ :=
  lcNodeMaskCost x.M_rect.F + 55 * (x.rectCells.map Cell.verts).flatten.length +
    55 * (x.rectCells.map Cell.edges).flatten.length +
    100 * x.ndsR.length + 100 * x.ndsL.length + 240

end

public theorem lcRectMasksAndIn_meets {w : ℕ} {p : Program}
    {fn nodeMask setSlice mapSlice : ℕ}
    (hp : p.procs[fn]? = some (lcRectMasksAndIn nodeMask setSlice mapSlice))
    (hnm : Meets w p nodeMask ((lcNodeMaskSpec w).withCost fun x _ => lcNodeMaskCost x.1.F))
    (hset : Meets w p setSlice ((lcSetSliceSpec w).withCost fun x _ => 55 * x.2.2.1 + 30))
    (hmap : Meets w p mapSlice ((cropMapIdxSliceSpec w).withCost fun x _ => cropMapIdxSliceCost x.len)) :
    Meets w p fn ((lcRectMasksAndInSpec w).withCost fun x _ => lcRectMasksAndInCost x) := by
  sep_enter x with hMFcap hvc hec hnR hnL hRlt hLlt hpLb hpVF hpEF hpEV hpNR hpNL hpVM hpEM hpIR hpIL hw
  rcases x with ⟨M_rect, capM, nG, mG, rectCells, capC, embV, ndsR, ndsL⟩
  dsimp only [lcRectMasksAndInCost] at *
  wr_set ovs := (rectCells.map Cell.verts).flatten with hovs
  wr_set oes := (rectCells.map Cell.edges).flatten with hoes
  have hflatV : ovs = rectCells.flatMap Cell.verts := by simp [ovs, List.flatMap_def]
  have hflatE : oes = rectCells.flatMap Cell.edges := by simp [oes, List.flatMap_def]
  sep_step from (M_rect, capM, nG)
  rw [lcNodeMaskDet_eq_markListMask]
  have hML : (markListMask nG (lcNodeList M_rect)).length = nG := markListMask_length _ _
  have hVtake : ((ovs ++ List.replicate (capC - ovs.length) 0).drop 0).take ovs.length = ovs := by
    simp
  have hEtake : ((oes ++ List.replicate (capC - oes.length) 0).drop 0).take oes.length = oes := by
    simp
  sep_step from (ovs ++ List.replicate (capC - ovs.length) 0, 0, ovs.length,
    markListMask nG (lcNodeList M_rect), 1)
  rw [hVtake, lcSetFold_markListMask_append, hflatV]
  sep_apply (show Assn.free pREMask mG = Assn.list pREMask (List.replicate mG 0) by rfl)
  sep_step from (oes ++ List.replicate (capC - oes.length) 0, 0, oes.length,
    List.replicate mG 0, 1)
  rw [hEtake, lcSetFold_markListMask, hflatE]
  have hRsl := slice_tail_dropLast ndsR
  have hLsl := slice_tail_dropLast ndsL
  have hRmem : ∀ v ∈ (ndsR.drop 1).take (ndsR.length - 2), v < embV.length := by rw [hRsl]; exact hRlt
  have hLmem : ∀ v ∈ (ndsL.drop 1).take (ndsL.length - 2), v < embV.length := by rw [hLsl]; exact hLlt
  sep_step from (⟨ndsR, 1, ndsR.length - 2, embV⟩ : MapIdxSliceInput)
  rw [hRsl]
  sep_step from (⟨ndsL, 1, ndsL.length - 2, embV⟩ : MapIdxSliceInput)
  rw [hLsl]
  dsimp only [cropMapIdxSliceCost]
  sep_run

@[expose] public section

/-- Full `lcFilterRectCells`: calls `lcFilterRectCellsCore`, reads `tv` and `te` from
the output offsets, and calls `lcRectMasksAndIn` to write `rectCells`, `rectVMask`, `rectEMask`,
`inR`, `inL`. Returns `rectCells.length`. -/
wram_def lcFilterRectCells (filterCore masksAndIn : ℕ)
    (nc, pFA, pSide, pOtn, pEmbV, pEmbE, pPF, pPO, pVF, pVO, pEF, pEO,
     pLbR, FR, nG, mG, pNdsR, nR, pNdsL, nL,
     qFace, qNp, qPF, qPO, qVF, qVO, qEF, qEO, pRVMask, pREMask, pInR, pInL) {
  kc := filterCore(nc, pFA, pSide, pOtn, pEmbV, pEmbE, pPF, pPO, pVF, pVO, pEF, pEO,
    qFace, qNp, qPF, qPO, qVF, qVO, qEF, qEO)
  tv := mem[qVO + kc]
  te := mem[qEO + kc]
  r := masksAndIn(pLbR, FR, nG, mG, qVF, tv, qEF, te, pEmbV, pNdsR, nR, pNdsL, nL,
    pRVMask, pREMask, pInR, pInL)
  return kc
}

/-- Input of `lcFilterRectCells`. -/
structure FilterRectInput where
  core : FilterRectCoreInput
  M_rect : NodeMap
  capM : ℕ
  nG : ℕ
  mG : ℕ
  ndsR : List ℕ
  ndsL : List ℕ

/-- Specification of `lcFilterRectCells`: writes the cell arrays of `rectCells`, `rectVMask`,
`rectEMask`, `inR`, and `inL`. -/
def lcFilterRectCellsSpec (w : ℕ) : Spec FilterRectInput where
  pre := fun x args =>
    ⨆ (pFA : ℕ) (pSide : ℕ) (pOtn : ℕ) (pEmbV : ℕ) (pEmbE : ℕ)
      (pPF : ℕ) (pPO : ℕ) (pVF : ℕ) (pVO : ℕ) (pEF : ℕ) (pEO : ℕ)
      (pLbR : ℕ) (pNdsR : ℕ) (pNdsL : ℕ)
      (qFace : ℕ) (qNp : ℕ) (qPF : ℕ) (qPO : ℕ) (qVF : ℕ) (qVO : ℕ) (qEF : ℕ) (qEO : ℕ)
      (pRVMask : ℕ) (pREMask : ℕ) (pInR : ℕ) (pInL : ℕ),
      let nc := x.core.cells.length
      let ps := x.core.cells.map Cell.ports
      let vs := x.core.cells.map Cell.verts
      let es := x.core.cells.map Cell.edges
      ⌜args = [nc, pFA, pSide, pOtn, pEmbV, pEmbE, pPF, pPO, pVF, pVO, pEF, pEO,
          pLbR, x.M_rect.F, x.nG, x.mG, pNdsR, x.ndsR.length, pNdsL, x.ndsL.length,
          qFace, qNp, qPF, qPO, qVF, qVO, qEF, qEO, pRVMask, pREMask, pInR, pInL] ∧
        nc + 1 ≤ x.core.faceAs.length ∧
        (∀ i < nc, x.core.faceAs.getD (i + 1) 0 < x.core.side.length ∧
          x.core.faceAs.getD (i + 1) 0 < x.core.otn.length) ∧
        (∀ c ∈ x.core.cells, (∀ v ∈ c.ports, v < x.core.embV.length) ∧
          (∀ v ∈ c.verts, v < x.core.embV.length) ∧ (∀ e ∈ c.edges, e < x.core.embE.length)) ∧
        ps.flatten.length ≤ x.core.cap ∧ vs.flatten.length ≤ x.core.cap ∧ es.flatten.length ≤ x.core.cap ∧
        x.M_rect.F ≤ x.capM ∧ 2 ≤ x.ndsR.length ∧ 2 ≤ x.ndsL.length ∧
        (∀ v ∈ x.ndsR.tail.dropLast, v < x.core.embV.length) ∧
        (∀ v ∈ x.ndsL.tail.dropLast, v < x.core.embV.length) ∧
        pFA + x.core.faceAs.length < 2 ^ w ∧ pSide + x.core.side.length < 2 ^ w ∧
        pOtn + x.core.otn.length < 2 ^ w ∧ pEmbV + x.core.embV.length < 2 ^ w ∧
        pEmbE + x.core.embE.length < 2 ^ w ∧
        pPF + x.core.cap < 2 ^ w ∧ pVF + x.core.cap < 2 ^ w ∧ pEF + x.core.cap < 2 ^ w ∧
        pPO + nc + 1 < 2 ^ w ∧ pVO + nc + 1 < 2 ^ w ∧ pEO + nc + 1 < 2 ^ w ∧
        pLbR + x.capM < 2 ^ w ∧ pNdsR + x.ndsR.length < 2 ^ w ∧ pNdsL + x.ndsL.length < 2 ^ w ∧
        qFace + nc < 2 ^ w ∧ qNp + nc < 2 ^ w ∧
        qPF + x.core.cap < 2 ^ w ∧ qVF + x.core.cap < 2 ^ w ∧ qEF + x.core.cap < 2 ^ w ∧
        qPO + nc + 1 < 2 ^ w ∧ qVO + nc + 1 < 2 ^ w ∧ qEO + nc + 1 < 2 ^ w ∧
        pRVMask + x.nG < 2 ^ w ∧ pREMask + x.mG < 2 ^ w ∧
        pInR + (x.ndsR.length - 2) < 2 ^ w ∧ pInL + (x.ndsL.length - 2) < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list pFA x.core.faceAs * Assn.list pSide x.core.side * Assn.list pOtn x.core.otn *
      Assn.list pEmbV x.core.embV * Assn.list pEmbE x.core.embE *
      Assn.list pPF (ps.flatten ++ List.replicate (x.core.cap - ps.flatten.length) 0) *
      Assn.list pPO (csrListOffs ps) *
      Assn.list pVF (vs.flatten ++ List.replicate (x.core.cap - vs.flatten.length) 0) *
      Assn.list pVO (csrListOffs vs) *
      Assn.list pEF (es.flatten ++ List.replicate (x.core.cap - es.flatten.length) 0) *
      Assn.list pEO (csrListOffs es) *
      Assn.list pLbR (tab x.capM x.M_rect.labN) *
      Assn.list pNdsR x.ndsR * Assn.list pNdsL x.ndsL *
      Assn.free qFace nc * Assn.free qNp nc * Assn.free qPF x.core.cap * Assn.free qPO (nc + 1) *
      Assn.free qVF x.core.cap * Assn.free qVO (nc + 1) * Assn.free qEF x.core.cap * Assn.free qEO (nc + 1) *
      Assn.free pRVMask x.nG * Assn.free pREMask x.mG *
      Assn.free pInR (x.ndsR.length - 2) * Assn.free pInL (x.ndsL.length - 2)
  post := fun x args ret =>
    ⨆ (pFA : ℕ) (pSide : ℕ) (pOtn : ℕ) (pEmbV : ℕ) (pEmbE : ℕ)
      (pPF : ℕ) (pPO : ℕ) (pVF : ℕ) (pVO : ℕ) (pEF : ℕ) (pEO : ℕ)
      (pLbR : ℕ) (pNdsR : ℕ) (pNdsL : ℕ)
      (qFace : ℕ) (qNp : ℕ) (qPF : ℕ) (qPO : ℕ) (qVF : ℕ) (qVO : ℕ) (qEF : ℕ) (qEO : ℕ)
      (pRVMask : ℕ) (pREMask : ℕ) (pInR : ℕ) (pInL : ℕ),
      let nc := x.core.cells.length
      let ps := x.core.cells.map Cell.ports
      let vs := x.core.cells.map Cell.verts
      let es := x.core.cells.map Cell.edges
      let O := rectKeptCellsDet x.core.cells (fun k => x.core.faceAs.getD (k + 1) 0)
        x.core.side x.core.otn (x.core.embV.getD · 0) (x.core.embE.getD · 0)
      let ops := O.map Cell.ports
      let ovs := O.map Cell.verts
      let oes := O.map Cell.edges
      ⌜args = [nc, pFA, pSide, pOtn, pEmbV, pEmbE, pPF, pPO, pVF, pVO, pEF, pEO,
          pLbR, x.M_rect.F, x.nG, x.mG, pNdsR, x.ndsR.length, pNdsL, x.ndsL.length,
          qFace, qNp, qPF, qPO, qVF, qVO, qEF, qEO, pRVMask, pREMask, pInR, pInL] ∧
        ret = O.length⌝ *
      Assn.list pFA x.core.faceAs * Assn.list pSide x.core.side * Assn.list pOtn x.core.otn *
      Assn.list pEmbV x.core.embV * Assn.list pEmbE x.core.embE *
      Assn.list pPF (ps.flatten ++ List.replicate (x.core.cap - ps.flatten.length) 0) *
      Assn.list pPO (csrListOffs ps) *
      Assn.list pVF (vs.flatten ++ List.replicate (x.core.cap - vs.flatten.length) 0) *
      Assn.list pVO (csrListOffs vs) *
      Assn.list pEF (es.flatten ++ List.replicate (x.core.cap - es.flatten.length) 0) *
      Assn.list pEO (csrListOffs es) *
      Assn.list pLbR (tab x.capM x.M_rect.labN) *
      Assn.list pNdsR x.ndsR * Assn.list pNdsL x.ndsL *
      Assn.list qFace (O.map Cell.face ++ List.replicate (nc - O.length) 0) *
      Assn.list qNp (O.map (fun c => c.ports.length) ++ List.replicate (nc - O.length) 0) *
      Assn.list qPF (ops.flatten ++ List.replicate (x.core.cap - ops.flatten.length) 0) *
      Assn.list qPO (csrListOffs ops ++ List.replicate (nc - O.length) 0) *
      Assn.list qVF (ovs.flatten ++ List.replicate (x.core.cap - ovs.flatten.length) 0) *
      Assn.list qVO (csrListOffs ovs ++ List.replicate (nc - O.length) 0) *
      Assn.list qEF (oes.flatten ++ List.replicate (x.core.cap - oes.flatten.length) 0) *
      Assn.list qEO (csrListOffs oes ++ List.replicate (nc - O.length) 0) *
      Assn.list pRVMask (markListMask x.nG (lcNodeList x.M_rect ++ O.flatMap Cell.verts)) *
      Assn.list pREMask (markListMask x.mG (O.flatMap Cell.edges)) *
      Assn.list pInR (x.ndsR.tail.dropLast.map (x.core.embV.getD · 0)) *
      Assn.list pInL (x.ndsL.tail.dropLast.map (x.core.embV.getD · 0))

/-- Cost of `lcFilterRectCells`: linear in `M_rect.F`, `|cells|`, cell items, and path lengths. -/
def lcFilterRectCellsCost (x : FilterRectInput) : ℕ :=
  lcFilterRectCellsCoreCost x.core + lcNodeMaskCost x.M_rect.F +
    55 * (x.core.cells.map Cell.verts).flatten.length +
    55 * (x.core.cells.map Cell.edges).flatten.length +
    100 * x.ndsR.length + 100 * x.ndsL.length + 340

end

set_option maxHeartbeats 4000000 in
public theorem lcFilterRectCells_meets {w : ℕ} {p : Program} {fn filterCore masksAndIn : ℕ}
    (hp : p.procs[fn]? = some (lcFilterRectCells filterCore masksAndIn))
    (hfc : Meets w p filterCore ((lcFilterRectCellsCoreSpec w).withCost fun x _ =>
      lcFilterRectCellsCoreCost x))
    (hma : Meets w p masksAndIn ((lcRectMasksAndInSpec w).withCost fun x _ =>
      lcRectMasksAndInCost x)) :
    Meets w p fn ((lcFilterRectCellsSpec w).withCost fun x _ => lcFilterRectCellsCost x) := by
  sep_enter x with hfaL hfaB hcellsB hcP hcV hcE hMFcap hnR hnL hRlt hLlt
    hpFA hpSd hpOt hpEV hpEE hpPF hpVF hpEF hpPO hpVO hpEO hpLb hpNR hpNL
    hqFa hqNp hqPF hqVF hqEF hqPO hqVO hqEO hpVM hpEM hpIR hpIL hw
  rcases x with ⟨⟨cells, faceAs, side, otn, embV, embE, cap⟩, M_rect, capM, nG, mG, ndsR, ndsL⟩
  dsimp only [lcFilterRectCellsCost] at *
  wr_set O := rectKeptCellsDet cells (fun k => faceAs.getD (k + 1) 0) side otn
    (embV.getD · 0) (embE.getD · 0) with hOdef
  have hOeq : O = lcRectPref cells faceAs side otn embV embE cells.length :=
    (lcRectPref_full cells faceAs side otn embV embE).symm
  have hOL : O.length ≤ cells.length := by
    rw [hOeq]; exact lcRectPref_length_le cells faceAs side otn embV embE cells.length
  have hOv : (O.map Cell.verts).flatten.length ≤ (cells.map Cell.verts).flatten.length := by
    rw [hOeq]
    have h := lcRectPref_flat_le cells faceAs side otn embV embE Cell.verts
      (fun k c h => by unfold lcRectCell at h; split_ifs at h; cases h; simp) cells.length le_rfl
    rwa [List.take_of_length_le (by simp)] at h
  have hOe : (O.map Cell.edges).flatten.length ≤ (cells.map Cell.edges).flatten.length := by
    rw [hOeq]
    have h := lcRectPref_flat_le cells faceAs side otn embV embE Cell.edges
      (fun k c h => by unfold lcRectCell at h; split_ifs at h; cases h; simp) cells.length le_rfl
    rwa [List.take_of_length_le (by simp)] at h
  sep_step from (⟨cells, faceAs, side, otn, embV, embE, cap⟩ : FilterRectCoreInput)
  rw [← hOdef]
  have hkc' : kc = O.length := by assumption
  subst hkc'
  have hvOffL : (csrListOffs (O.map Cell.verts) ++ List.replicate (cells.length - O.length) 0).length =
      cells.length + 1 := by simp [csrListOffs]; wr_omega
  have heOffL : (csrListOffs (O.map Cell.edges) ++ List.replicate (cells.length - O.length) 0).length =
      cells.length + 1 := by simp [csrListOffs]; wr_omega
  have htv_eq : (csrListOffs (O.map Cell.verts) ++ List.replicate (cells.length - O.length) 0)[O.length]'(by wr_omega) =
      (O.map Cell.verts).flatten.length := by
    rw [List.getElem_append_left (by simp [csrListOffs])]
    simp only [csrListOffs, List.getElem_ofFn, List.take_of_length_le (by simp : (O.map Cell.verts).length ≤ O.length)]
  have hte_eq : (csrListOffs (O.map Cell.edges) ++ List.replicate (cells.length - O.length) 0)[O.length]'(by wr_omega) =
      (O.map Cell.edges).flatten.length := by
    rw [List.getElem_append_left (by simp [csrListOffs])]
    simp only [csrListOffs, List.getElem_ofFn, List.take_of_length_le (by simp : (O.map Cell.edges).length ≤ O.length)]
  sep_step
  have htv' : tv = (O.map Cell.verts).flatten.length := htv.trans htv_eq
  subst htv'
  sep_step
  have hte' : te = (O.map Cell.edges).flatten.length := hte.trans hte_eq
  subst hte'
  sep_step from (⟨M_rect, capM, nG, mG, O, cap, embV, ndsR, ndsL⟩ : RectMasksInput)
  dsimp only [lcRectMasksAndInCost]
  sep_run

end MinorDecomp
