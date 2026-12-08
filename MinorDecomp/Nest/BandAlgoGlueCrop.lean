/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoGlueAlign
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Glue procedures of the band programs: the masks of the restriction

The restriction of a band program (`letterCrossCropDet`) marks the vertices and edges inside the
restriction cycle: the vertices of the cycle, the vertices and edges of each cell whose shrunk face
lies on the inner side, and the vertex of each flag on the inner side (`innerSideVertMask`,
`innerSideEdgeMask`). For cycle `c + 1` it also adds the vertices of the cycle
(`closedInnerVertMask`).

The layer module has a procedure for each of these marks (`"bl.markSlice"`, `"bl.markSideCells"`,
`"bl.markFlagLabs"`). Each writes `1` at the entries of a list in a mask. Marking the entries of
a list in the mask of a list gives the mask of both lists (`lcSetFold_markListMask_append`). So
the marks in turn give the mask of all the lists, which is the restriction mask
(`innerSideVertMask_eq`, `markSideCellsFold_innerSideEdgeMask`).

`lcInnerVertMask` makes the four marks. The edge mask is a single call of `"bl.markSideCells"`.

The restriction also cuts the paths of the linkage at their last contacts with the cycle and pulls
them back into the inner society (`cropLinkagePathDet`). `lcPackCropTx` does this for `r` paths in a
row and writes the words of the new transaction (`lcCropTxDet`). It reads the words of the linkage
in one pass, and writes each cut path with `lcMapSliceOff`, which pulls a slice of a list through a
table and writes it inside another list. The list `r0Verts = C_{c+1}.verts.map vInv` is one call of
`"bc.mapIdxSlice"`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall

public section

/-! ## The marks as masks of lists -/

private theorem flatMap_range_congr {n : ℕ} {f g : ℕ → List ℕ} (h : ∀ i < n, f i = g i) :
    (List.range n).flatMap f = (List.range n).flatMap g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_append,
      ih (fun i hi => h i (by wr_omega))]
    simp [h n (by wr_omega)]

theorem lcSetFold_append (xs ys : List ℕ) (val : ℕ) (m : List ℕ) :
    lcSetFold (xs ++ ys) val m = lcSetFold ys val (lcSetFold xs val m) := by
  simp [lcSetFold, List.foldl_append]

/-- Marking the entries of `xs` in the mask of `A` gives the mask of `A ++ xs`. -/
theorem lcSetFold_markListMask_append (N : ℕ) (xs A : List ℕ) :
    lcSetFold xs 1 (markListMask N A) = markListMask N (A ++ xs) := by
  rw [← lcSetFold_markListMask, ← lcSetFold_markListMask, lcSetFold_append]

theorem replicate_eq_markListMask_nil (N : ℕ) : List.replicate N 0 = markListMask N [] := by
  rw [← lcSetFold_markListMask]; rfl

/-- The items of the cells whose face (`faceAs`) lies on `side`, among the first `k` cells. -/
@[expose] def sideCellsList (xss : List (List ℕ)) (side faceAs : List ℕ) (k : ℕ) : List ℕ :=
  (List.range k).flatMap fun j => if side.getD (faceAs.getD j 0) 0 = 1 then xss.getD j [] else []

/-- The vertices of the first `k` flags on `side`. -/
@[expose] def flagLabsList (M : NodeMap) (side : List ℕ) (k : ℕ) : List ℕ :=
  (List.range k).flatMap fun z =>
    if side.getD z 0 = 1 then (if M.labN z = 0 then [] else [M.labN z - 1]) else []

theorem markSideCellsFold_eq (xss : List (List ℕ)) (side faceAs : List ℕ) (k : ℕ)
    (m : List ℕ) :
    markSideCellsFold xss side faceAs k m = lcSetFold (sideCellsList xss side faceAs k) 1 m := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [sideCellsList, List.range_succ, List.flatMap_append, lcSetFold_append, ← sideCellsList,
      ← ih, markSideCellsFold, List.range_succ, List.foldl_append, ← markSideCellsFold]
    simp only [List.foldl_cons, List.foldl_nil, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    split_ifs <;> rfl

theorem markFlagLabsFold_eq (M : NodeMap) (side onC : List ℕ) (k : ℕ) (m : List ℕ) :
    markFlagLabsFold M side onC 0 k m = lcSetFold (flagLabsList M side k) 1 m := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [flagLabsList, List.range_succ, List.flatMap_append, lcSetFold_append, ← flagLabsList,
      ← ih, markFlagLabsFold, List.range_succ, List.foldl_append, ← markFlagLabsFold]
    simp only [List.foldl_cons, List.foldl_nil, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, Nat.zero_ne_one, false_and, or_false]
    split_ifs <;> simp_all [lcSetFold]

/-- The label codes of the flags of `M`, the table `labCodes` of `letterCrossCropDet`. -/
@[expose] def lcLabCodes (M : NodeMap) : List ℕ := List.ofFn fun z : Fin M.F => labCode (M.lab z)

/-- **The vertex mask of the restricted graph is the mask of three lists**: the vertices `Ω` of the
cycle, the vertices of the cells whose shrunk face is on the side, and the vertices of the flags on
the side. -/
theorem innerSideVertMask_eq (n : ℕ) (M : NodeMap) (cells : List Cell) (shrunk Ω side : List ℕ) :
    innerSideVertMask n cells shrunk (lcLabCodes M) Ω side =
      markListMask n (Ω ++ sideCellsList (cells.map Cell.verts) side shrunk cells.length ++
        flagLabsList M side M.F) := by
  unfold innerSideVertMask sideCellsList flagLabsList
  dsimp only
  have hL : (lcLabCodes M).length = M.F := by simp [lcLabCodes]
  rw [hL]
  congr 2
  · congr 1
    apply flatMap_range_congr
    intro i hi
    have : (cells.map Cell.verts).getD i [] = (cells.getD i emptyCell).verts := by
      rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ hi,
        List.getElem_map]
    simp only [beq_iff_eq, this]
  · apply flatMap_range_congr
    intro z hz
    have : (lcLabCodes M).getD z 0 = M.labN z := by
      rw [List.getD_eq_getElem _ _ (by rw [hL]; exact hz)]
      simp [lcLabCodes, NodeMap.labN, hz]
    simp only [beq_iff_eq, this]

theorem markSideCellsFold_innerSideEdgeMask (m : ℕ) (cells : List Cell) (shrunk side : List ℕ) :
    markSideCellsFold (cells.map Cell.edges) side shrunk cells.length (List.replicate m 0) =
      innerSideEdgeMask m cells shrunk side := by
  rw [markSideCellsFold_eq, replicate_eq_markListMask_nil, lcSetFold_markListMask_append,
    List.nil_append]
  unfold innerSideEdgeMask sideCellsList
  congr 1
  apply flatMap_range_congr
  intro i hi
  have : (cells.map Cell.edges).getD i [] = (cells.getD i emptyCell).edges := by
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ hi,
      List.getElem_map]
  simp only [beq_iff_eq, this]

theorem orMasks_markListMask (N : ℕ) (A B : List ℕ) :
    orMasks N (markListMask N A) (markListMask N B) = markListMask N (A ++ B) := by
  apply List.ext_getElem (by simp [orMasks, markListMask])
  intro i h1 h2
  have hi : i < N := by simpa [orMasks] using h1
  simp only [orMasks, markListMask, List.getElem_map, List.getElem_range, List.mem_append]
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ (by simpa using hi)]
  simp only [List.getElem_map, List.getElem_range]
  by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> simp [ha, hb]

theorem closedInnerVertMask_markListMask (N : ℕ) (A Cv : List ℕ) :
    closedInnerVertMask N (markListMask N A) Cv = markListMask N (A ++ Cv) :=
  orMasks_markListMask N A Cv

/-- With no cycle vertices, the closed mask is the vertex mask. -/
theorem closedInnerVertMask_nil (n : ℕ) (M : NodeMap) (cells : List Cell) (shrunk Ω side : List ℕ) :
    closedInnerVertMask n (innerSideVertMask n cells shrunk (lcLabCodes M) Ω side) [] =
      innerSideVertMask n cells shrunk (lcLabCodes M) Ω side := by
  rw [innerSideVertMask_eq, closedInnerVertMask_markListMask, List.append_nil]

end

/-! ## `lcInnerVertMask`: the vertex mask of the restriction -/

@[expose] public section

/-- Mark in the zero list at `pOut` the `nOm` vertices at `pOm`, the vertices of the cells whose
shrunk face is on the side, the vertices of the flags on the side, and the `nCv` vertices at
`pCv`. -/
wram_def lcInnerVertMask (markSlice markSideCells markFlagLabs : ℕ)
    (vFlat, vOffs, nc, pShr, pLb, F, pSide, pOnC, pOm, nOm, pCv, nCv, pOut, n) {
  r := markSlice(pOm, 0, nOm, pOut, n)
  r := markSideCells(vFlat, vOffs, nc, pSide, pShr, pOut, n)
  r := markFlagLabs(pLb, pSide, pOnC, 0, F, pOut, n)
  r := markSlice(pCv, 0, nCv, pOut, n)
  return 0
}

/-- Input of `lcInnerVertMask`: the map, the cells with their shrunk faces, the sides, a list
`onC` of length `M.F` that the marks do not read, the vertices `Ω` of the cycle, the vertices
`Cv` of the cycle, and the number `n` of vertices. -/
structure InnerVertMaskInput where
  M : NodeMap
  cells : List Cell
  shrunk : List ℕ
  side : List ℕ
  onC : List ℕ
  Ω : List ℕ
  Cv : List ℕ
  n : ℕ

/-- The post owns `closedInnerVertMask n (innerSideVertMask …) Cv`. -/
def lcInnerVertMaskSpec (w : ℕ) : Spec InnerVertMaskInput where
  pre := fun x args =>
    let vss := x.cells.map Cell.verts
    ⨆ (vFlat : ℕ) (vOffs : ℕ) (pShr : ℕ) (pLb : ℕ) (pSide : ℕ) (pOnC : ℕ) (pOm : ℕ) (pCv : ℕ)
      (pOut : ℕ),
      ⌜args = [vFlat, vOffs, x.cells.length, pShr, pLb, x.M.F, pSide, pOnC, pOm, x.Ω.length, pCv,
          x.Cv.length, pOut, x.n] ∧
        x.shrunk.length = x.cells.length ∧ (∀ u ∈ x.shrunk, u < x.M.F) ∧
        x.side.length = x.M.F ∧ x.onC.length = x.M.F ∧
        vFlat + vss.flatten.length < 2 ^ w ∧ vOffs + x.cells.length + 1 < 2 ^ w ∧
        pShr + x.cells.length < 2 ^ w ∧ pLb + x.M.F < 2 ^ w ∧ pSide + x.M.F < 2 ^ w ∧
        pOnC + x.M.F < 2 ^ w ∧ pOm + x.Ω.length < 2 ^ w ∧ pCv + x.Cv.length < 2 ^ w ∧
        pOut + x.n < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list vFlat vss.flatten * Assn.list vOffs (csrListOffs vss) *
      Assn.list pShr x.shrunk * Assn.list pLb (tab x.M.F x.M.labN) * Assn.list pSide x.side *
      Assn.list pOnC x.onC * Assn.list pOm x.Ω * Assn.list pCv x.Cv * Assn.free pOut x.n
  post := fun x args ret =>
    let vss := x.cells.map Cell.verts
    ⨆ (vFlat : ℕ) (vOffs : ℕ) (pShr : ℕ) (pLb : ℕ) (pSide : ℕ) (pOnC : ℕ) (pOm : ℕ) (pCv : ℕ)
      (pOut : ℕ),
      ⌜args = [vFlat, vOffs, x.cells.length, pShr, pLb, x.M.F, pSide, pOnC, pOm, x.Ω.length, pCv,
          x.Cv.length, pOut, x.n] ∧ ret = 0⌝ *
      Assn.list vFlat vss.flatten * Assn.list vOffs (csrListOffs vss) *
      Assn.list pShr x.shrunk * Assn.list pLb (tab x.M.F x.M.labN) * Assn.list pSide x.side *
      Assn.list pOnC x.onC * Assn.list pOm x.Ω * Assn.list pCv x.Cv *
      Assn.list pOut (closedInnerVertMask x.n
        (innerSideVertMask x.n x.cells x.shrunk (lcLabCodes x.M) x.Ω x.side) x.Cv)

/-- Cost of `lcInnerVertMask`: `O(|Ω| + |Cv| + M.F + |cells| + |vertices of the cells| + 1)`. -/
def lcInnerVertMaskCost (x : InnerVertMaskInput) : ℕ :=
  55 * x.Ω.length + 55 * x.Cv.length + 120 * x.M.F + 70 * (x.cells.map Cell.verts).flatten.length +
    120 * x.cells.length + 200

end

attribute [local sep_len] markListMask_length

public theorem lcInnerVertMask_meets {w : ℕ} {p : Program}
    {fn markSlice markSideCells markFlagLabs : ℕ}
    (hp : p.procs[fn]? = some (lcInnerVertMask markSlice markSideCells markFlagLabs))
    (hms : Meets w p markSlice ((layerMarkSliceSpec w).withCost fun x _ => 55 * x.2.2.1 + 30))
    (hsc : Meets w p markSideCells ((layerMarkSideCellsSpec w).withCost fun x _ =>
      70 * x.1.flatten.length + 120 * x.1.length + 50))
    (hfl : Meets w p markFlagLabs ((layerMarkFlagLabsSpec w).withCost fun x _ =>
      120 * x.1.F + 40)) :
    Meets w p fn ((lcInnerVertMaskSpec w).withCost fun x _ => lcInnerVertMaskCost x) := by
  sep_enter x with hshL hshF hsL hoL hpV hpVO hpS hpL hpSd hpO hpOm hpCv hpOut hw
  rcases x with ⟨M, cells, shrunk, side, onC, Ω, Cv, n⟩
  dsimp only at *
  dsimp only [lcInnerVertMaskCost]
  sep_apply (show Assn.free pOut n = Assn.list pOut (markListMask n []) by
    rw [← replicate_eq_markListMask_nil]; rfl)
  sep_step from (Ω, 0, Ω.length, markListMask n [])
  rw [List.drop_zero, List.take_length,
    show ∀ (xs A : List ℕ), xs.foldl (fun a v => if v < a.length then a.set v 1 else a)
      (markListMask n A) = markListMask n (A ++ xs) from fun xs A =>
      lcSetFold_markListMask_append n xs A, List.nil_append]
  have hvL : shrunk.length = (cells.map Cell.verts).length := by rw [List.length_map]; exact hshL
  have hsh : ∀ u ∈ shrunk, u < side.length := fun u hu => hsL ▸ hshF u hu
  sep_step from (cells.map Cell.verts, side, shrunk, markListMask n Ω)
  rw [markSideCellsFold_eq, lcSetFold_markListMask_append, List.length_map]
  sep_step from (M, side, onC, 0,
    markListMask n (Ω ++ sideCellsList (cells.map Cell.verts) side shrunk cells.length))
  rw [markFlagLabsFold_eq, lcSetFold_markListMask_append]
  sep_step from (Cv, 0, Cv.length, markListMask n (Ω ++ sideCellsList (cells.map Cell.verts) side
    shrunk cells.length ++ flagLabsList M side M.F))
  rw [List.drop_zero, List.take_length,
    show ∀ (xs A : List ℕ), xs.foldl (fun a v => if v < a.length then a.set v 1 else a)
      (markListMask n A) = markListMask n (A ++ xs) from fun xs A =>
      lcSetFold_markListMask_append n xs A,
    ← closedInnerVertMask_markListMask, ← innerSideVertMask_eq]
  sep_run

/-! ## `lcMapSliceOff`: a slice pulled through a table, written inside a list -/

public section

/-- Writing the next word of `X` in the window after `D.take o`. -/
theorem glue_window_set (D X : List ℕ) {o i : ℕ} (hi : i < X.length) (hD : o + i < D.length) :
    (D.take o ++ X.take i ++ D.drop (o + i)).set (o + i) X[i] =
      D.take o ++ X.take (i + 1) ++ D.drop (o + i + 1) := by
  have hL : (D.take o ++ X.take i).length = o + i := by simp; wr_omega
  rw [List.drop_eq_getElem_cons hD, List.set_append_right _ _ (by wr_omega), hL, Nat.sub_self,
    List.set_cons_zero, List.take_succ_eq_append_getElem hi]
  simp only [List.append_assoc, List.singleton_append]

end

@[expose] public section

/-- Write `tbl[src[off + i]]` at `dst + dOff + i`, for each `i < len`. -/
wram_def lcMapSliceOff (pSrc, off, len, pTbl, pDst, dOff) {
  for i in 0 .. len {
    v := mem[pSrc + off + i]
    nv := mem[pTbl + v]
    mem[pDst + dOff + i] := nv
  }
  return 0
}

/-- Input of `lcMapSliceOff`: the list `src` with the slice `off, len`, the table, and the list
`dst` with the place `dOff`. -/
structure MapSliceOffInput where
  src : List ℕ
  off : ℕ
  len : ℕ
  tbl : List ℕ
  dst : List ℕ
  dOff : ℕ

/-- The post owns `dst` with the pulled slice written at `dOff`. -/
def lcMapSliceOffSpec (w : ℕ) : Spec MapSliceOffInput where
  pre := fun x args =>
    ⨆ (pSrc : ℕ) (pTbl : ℕ) (pDst : ℕ),
      ⌜args = [pSrc, x.off, x.len, pTbl, pDst, x.dOff] ∧
        x.off + x.len ≤ x.src.length ∧ x.dOff + x.len ≤ x.dst.length ∧
        (∀ v ∈ (x.src.drop x.off).take x.len, v < x.tbl.length) ∧
        pSrc + x.src.length < 2 ^ w ∧ pTbl + x.tbl.length < 2 ^ w ∧
        pDst + x.dst.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pSrc x.src * Assn.list pTbl x.tbl * Assn.list pDst x.dst
  post := fun x args ret =>
    ⨆ (pSrc : ℕ) (pTbl : ℕ) (pDst : ℕ),
      ⌜args = [pSrc, x.off, x.len, pTbl, pDst, x.dOff] ∧ ret = 0⌝ *
      Assn.list pSrc x.src * Assn.list pTbl x.tbl *
      Assn.list pDst (x.dst.take x.dOff ++ ((x.src.drop x.off).take x.len).map (x.tbl.getD · 0) ++
        x.dst.drop (x.dOff + x.len))

end

public theorem lcMapSliceOff_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some lcMapSliceOff) :
    Meets w p fn ((lcMapSliceOffSpec w).withCost fun x _ => 50 * x.len + 20) := by
  sep_enter x with hsL hdL hv hpS hpT hpD hw
  rcases x with ⟨S, off, len, T, D, dOff⟩
  dsimp only at *
  have hXe : ((S.drop off).take len).map (T.getD · 0) =
      ((S.drop off).map (T.getD · 0)).take len := by rw [List.map_take]
  wr_set X := (S.drop off).map (T.getD · 0) with hX
  have hXL : X.length = S.length - off := by simp [X]
  sep_apply (show Assn.list pDst D = Assn.list pDst (D.take dOff ++ X.take 0 ++ D.drop (dOff + 0))
    by simp)
  sep_for (fun i (st : ℕ × ℕ) =>
    ⟨[pSrc, off, len, pTbl, pDst, dOff, i, st.1, st.2], i ≤ len, 40 * (len - i) + 4,
     [Assn.list pSrc S, Assn.list pTbl T,
      Assn.list pDst (D.take dOff ++ X.take i ++ D.drop (dOff + i))]⟩) with ⟨v0, nv0⟩
  · have hi : i < len := by wr_omega
    have hvi : S[off + i] < T.length := hv _ (by
      rw [List.mem_iff_getElem]
      exact ⟨i, by simp; wr_omega, by simp [List.getElem_take, List.getElem_drop]⟩)
    have hXi : X[i]'(by wr_omega) = T[S[off + i]] := by
      simp [X, List.getElem?_eq_getElem hvi]
    have hset := glue_window_set D X (o := dOff) (i := i) (by wr_omega) (by wr_omega)
    rw [hXi] at hset
    sep_step
    sep_step
    sep_step
  · rw [← hXe]
    sep_run

/-! ## `lcPackCropTx`: the words of the restricted transaction -/

public section

/-- The vertices of a cut path: a slice of the vertices, pulled through `vInv`. -/
theorem lcCropPath_verts (bA bB : ℕ) (vInv eInv : List ℕ) (Q : Path)
    (h : bA + bB < Q.verts.length) :
    (cropLinkagePathDet bA bB vInv eInv Q).verts =
      ((Q.verts.drop bA).take (Q.verts.length - bB - bA)).map (vInv.getD · 0) := by
  apply List.ext_getElem
  · simp [cropLinkagePathDet, pullPath, Path.subpath]; wr_omega
  · intro k hk1 hk2
    have hk : k < Q.verts.length - bB - bA := by
      simp [cropLinkagePathDet, pullPath, Path.subpath] at hk1; wr_omega
    simp only [cropLinkagePathDet, pullPath, Path.subpath, List.getElem_map, List.getElem_range,
      List.getElem_take, List.getElem_drop]
    rw [List.getD_eq_getElem Q.verts 0 (by wr_omega)]

/-- The edges of a cut path: a slice of the edges, pulled through `eInv`. -/
theorem lcCropPath_edges (bA bB : ℕ) (vInv eInv : List ℕ) (Q : Path)
    (hE : Q.edges.length + 1 = Q.verts.length) (h : bA + bB < Q.verts.length) :
    (cropLinkagePathDet bA bB vInv eInv Q).edges =
      ((Q.edges.drop bA).take (Q.verts.length - bB - bA - 1)).map (eInv.getD · 0) := by
  apply List.ext_getElem
  · simp [cropLinkagePathDet, pullPath, Path.subpath]; wr_omega
  · intro k hk1 hk2
    have hk : k < Q.verts.length - bB - bA - 1 := by
      simp [cropLinkagePathDet, pullPath, Path.subpath] at hk1; wr_omega
    simp only [cropLinkagePathDet, pullPath, Path.subpath, List.getElem_map, List.getElem_range,
      List.getElem_take, List.getElem_drop]
    rw [List.getD_eq_getElem Q.edges 0 (by wr_omega)]

theorem lcCropPath_verts_length (bA bB : ℕ) (vInv eInv : List ℕ) (Q : Path)
    (h : bA + bB < Q.verts.length) :
    (cropLinkagePathDet bA bB vInv eInv Q).verts.length = Q.verts.length - bB - bA := by
  rw [lcCropPath_verts bA bB vInv eInv Q h]; simp; wr_omega

theorem lcCropPath_edges_length (bA bB : ℕ) (vInv eInv : List ℕ) (Q : Path)
    (hE : Q.edges.length + 1 = Q.verts.length) (h : bA + bB < Q.verts.length) :
    (cropLinkagePathDet bA bB vInv eInv Q).edges.length = Q.verts.length - bB - bA - 1 := by
  rw [lcCropPath_edges bA bB vInv eInv Q hE h]; simp; wr_omega

/-- The words of a path, field by field. -/
theorem glue_path_encode_fields (P : Path) :
    P.encode.getD 0 0 = P.verts.length ∧
      P.encode.getD (1 + P.verts.length) 0 = P.edges.length ∧
      P.encode.length = 2 + P.verts.length + P.edges.length ∧
      (∀ i n, i + n ≤ P.verts.length → (P.encode.drop (1 + i)).take n = (P.verts.drop i).take n) ∧
      (∀ i n, i + n ≤ P.edges.length →
        (P.encode.drop (2 + P.verts.length + i)).take n = (P.edges.drop i).take n) := by
  have hE : P.encode = (P.verts.length :: P.verts) ++ (P.edges.length :: P.edges) := by
    simp [Path.encode, encList]
  have l1 : (P.verts.length :: P.verts).length = 1 + P.verts.length := by simp; wr_omega
  refine ⟨by rw [hE]; rfl, ?_, by rw [hE]; simp; wr_omega, ?_, ?_⟩
  · rw [hE, List.getD_eq_getElem?_getD, ← l1, List.getElem?_append_right (le_refl _),
      Nat.sub_self]; rfl
  · intro i n hin
    rw [hE, List.drop_append_of_le_length (by simp; wr_omega),
      List.take_append_of_le_length (by simp; wr_omega)]
    rw [show 1 + i = i + 1 by wr_omega, List.drop_succ_cons]
  · intro i n hin
    rw [hE, show 2 + P.verts.length + i = (P.verts.length :: P.verts).length + (i + 1) by
      simp; wr_omega, glue_append_drop, List.drop_succ_cons]

/-- The words of path `k` start after the words of the paths before it. -/
theorem glue_path_prefix {Ps : List Path} {k : ℕ} (hk : k < Ps.length) :
    Ps[k].encode <+:
      (Transaction.mk Ps).encode.drop (1 + ((Ps.take k).flatMap Path.encode).length) := by
  have hsplit : Ps.flatMap Path.encode = (Ps.take k).flatMap Path.encode ++
      (Ps[k].encode ++ (Ps.drop (k + 1)).flatMap Path.encode) := by
    rw [← List.flatMap_cons, ← List.drop_eq_getElem_cons hk, ← List.flatMap_append,
      List.take_append_drop]
  rw [Transaction.encode, show 1 + ((Ps.take k).flatMap Path.encode).length =
    ((Ps.take k).flatMap Path.encode).length + 1 by wr_omega, List.drop_succ_cons]
  dsimp only
  rw [hsplit, List.drop_left]
  exact List.prefix_append _ _

theorem glue_path_flatMap_take_succ (Ps : List Path) {k : ℕ} (hk : k < Ps.length) :
    ((Ps.take (k + 1)).flatMap Path.encode).length =
      ((Ps.take k).flatMap Path.encode).length + Ps[k].encode.length := by
  rw [List.take_succ_eq_append_getElem hk, List.flatMap_append]
  simp

theorem glue_path_flatMap_take_le (Ps : List Path) (k : ℕ) :
    ((Ps.take k).flatMap Path.encode).length ≤ (Ps.flatMap Path.encode).length := by
  conv_rhs => rw [← List.take_append_drop k Ps, List.flatMap_append, List.length_append]
  wr_omega

/-- A word written after `A` in `A` followed by zeros. -/
theorem glue_set_after (A : List ℕ) (x : ℕ) {m o : ℕ} (hm : 0 < m) (ho : o = A.length) :
    (A ++ List.replicate m 0).set o x = (A ++ [x]) ++ List.replicate (m - 1) 0 := by
  subst ho
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by wr_omega⟩
  rw [List.replicate_succ, List.set_append_right _ _ (le_refl _), Nat.sub_self,
    List.set_cons_zero]
  simp

/-- A list copied after `A` in `A` followed by zeros. -/
theorem glue_copy_after_of (A X : List ℕ) {r t n : ℕ} (ht : t = A.length) (hn : n = X.length) :
    (A ++ List.replicate r 0).take t ++ X ++ (A ++ List.replicate r 0).drop (t + n) =
      (A ++ X) ++ List.replicate (r - X.length) 0 := by
  subst ht hn; exact glue_copy_after A X

end

@[expose] public section

/-- The words of a path written field by field after `A`. -/
theorem glue_out_path_step (A : List ℕ) (P : Path) {x y m m' : ℕ} (hx : x = P.verts.length)
    (hy : y = P.edges.length) (hm : m = m') :
    ((((A ++ [x]) ++ P.verts) ++ [y]) ++ P.edges) ++ List.replicate m 0 =
      (A ++ P.encode) ++ List.replicate m' 0 := by
  subst hx hy hm; simp [Path.encode, encList]

theorem glue_path_flatMap_take_succ_eq (Ps : List Path) {k : ℕ} (hk : k < Ps.length) :
    (Ps.take (k + 1)).flatMap Path.encode = (Ps.take k).flatMap Path.encode ++ Ps[k].encode := by
  rw [List.take_succ_eq_append_getElem hk, List.flatMap_append]; simp

/-- The path `Q` can be cut at `bA` and `bB` and pulled back through `(vInv, eInv)`: one more
vertex than edges, more than `bA + bB + 1` vertices, and all items in the tables. -/
def CropPathOk (bA bB : ℕ) (vInv eInv : List ℕ) (Q : Path) : Prop :=
  Q.edges.length + 1 = Q.verts.length ∧ bA + bB + 1 < Q.verts.length ∧
    (∀ v ∈ Q.verts, v < vInv.length) ∧ ∀ e ∈ Q.edges, e < eInv.length

/-- **The restricted transaction**: path `s + j` of `Ps` cut at `bA[j]` and `bB[j]` and pulled
back through `(vInv, eInv)`, for `j < r`. With `s = 0` it is `P_crop` of `letterCrossCropDet`.
For family `φ` of the handle, `s = φ r`. -/
def lcCropTxDet (Ps : List Path) (s r : ℕ) (bA bB vInv eInv : List ℕ) : Transaction :=
  ⟨(List.range r).map fun j =>
    cropLinkagePathDet (bA.getD j 0) (bB.getD j 0) vInv eInv (Ps.getD (s + j) ⟨[], []⟩)⟩

theorem lcCropTxDet_zero (Ps : List Path) (r : ℕ) (bA bB vInv eInv : List ℕ) :
    lcCropTxDet Ps 0 r bA bB vInv eInv = ⟨(List.range r).map fun j =>
      cropLinkagePathDet (bA.getD j 0) (bB.getD j 0) vInv eInv (Ps.getD j ⟨[], []⟩)⟩ := by
  simp [lcCropTxDet]

/-- Skip the first `s` paths of the transaction at `pL`, then cut the next `r` paths at the
bounds at `pBA` and `pBB`, pull them back through the tables at `pVInv` and `pEInv`, and write
the words of the new transaction at `pOut`. Return the number of words written. -/
wram_def lcPackCropTx (mapSliceOff : ℕ) (pL, s, r, pBA, pBB, pVInv, pEInv, pOut) {
  q := 1
  for k in 0 .. s {
    n1 := mem[pL + q]
    n2 := mem[pL + q + 1 + n1]
    q := q + 2 + n1 + n2
  }
  mem[pOut] := r
  o := 1
  for j in 0 .. r {
    nv := mem[pL + q]
    ne := mem[pL + q + 1 + nv]
    ba := mem[pBA + j]
    bb := mem[pBB + j]
    vLen := nv - bb - ba
    mem[pOut + o] := vLen
    t := mapSliceOff(pL, q + 1 + ba, vLen, pVInv, pOut, o + 1)
    mem[pOut + o + 1 + vLen] := vLen - 1
    t := mapSliceOff(pL, q + 2 + nv + ba, vLen - 1, pEInv, pOut, o + 2 + vLen)
    o := o + 1 + vLen + vLen
    q := q + 2 + nv + ne
  }
  return o
}

/-- Input of `lcPackCropTx`: the paths, the number `s` of paths to skip, the number `r` of
paths to cut, the bounds, and the two tables. -/
structure PackCropTxInput where
  Ps : List Path
  s : ℕ
  r : ℕ
  bA : List ℕ
  bB : List ℕ
  vInv : List ℕ
  eInv : List ℕ

/-- The post owns the words of `lcCropTxDet`. -/
def lcPackCropTxSpec (w : ℕ) : Spec PackCropTxInput where
  pre := fun x args =>
    let C := lcCropTxDet x.Ps x.s x.r x.bA x.bB x.vInv x.eInv
    ⨆ (pL : ℕ) (pBA : ℕ) (pBB : ℕ) (pVInv : ℕ) (pEInv : ℕ) (pOut : ℕ),
      ⌜args = [pL, x.s, x.r, pBA, pBB, pVInv, pEInv, pOut] ∧
        x.s + x.r ≤ x.Ps.length ∧ x.r ≤ x.bA.length ∧ x.r ≤ x.bB.length ∧
        (∀ j < x.r, CropPathOk (x.bA.getD j 0) (x.bB.getD j 0) x.vInv x.eInv
          (x.Ps.getD (x.s + j) ⟨[], []⟩)) ∧
        pL + (Transaction.mk x.Ps).encode.length < 2 ^ w ∧ pBA + x.bA.length < 2 ^ w ∧
        pBB + x.bB.length < 2 ^ w ∧ pVInv + x.vInv.length < 2 ^ w ∧
        pEInv + x.eInv.length < 2 ^ w ∧ pOut + C.encode.length < 2 ^ w⌝ *
      Assn.list pL (Transaction.mk x.Ps).encode * Assn.list pBA x.bA * Assn.list pBB x.bB *
      Assn.list pVInv x.vInv * Assn.list pEInv x.eInv * Assn.free pOut C.encode.length
  post := fun x args ret =>
    let C := lcCropTxDet x.Ps x.s x.r x.bA x.bB x.vInv x.eInv
    ⨆ (pL : ℕ) (pBA : ℕ) (pBB : ℕ) (pVInv : ℕ) (pEInv : ℕ) (pOut : ℕ),
      ⌜args = [pL, x.s, x.r, pBA, pBB, pVInv, pEInv, pOut] ∧ ret = C.encode.length⌝ *
      Assn.list pL (Transaction.mk x.Ps).encode * Assn.list pBA x.bA * Assn.list pBB x.bB *
      Assn.list pVInv x.vInv * Assn.list pEInv x.eInv * Assn.list pOut C.encode

/-- Cost of `lcPackCropTx`: `O(s + r + |words of the transaction|)`. -/
def lcPackCropTxCost (x : PackCropTxInput) : ℕ :=
  50 * x.s + 150 * x.r + 110 * (Transaction.mk x.Ps).encode.length + 50

end

set_option maxHeartbeats 4000000 in
public theorem lcPackCropTx_meets {w : ℕ} {p : Program} {fn mapSliceOff : ℕ}
    (hp : p.procs[fn]? = some (lcPackCropTx mapSliceOff))
    (hms : Meets w p mapSliceOff ((lcMapSliceOffSpec w).withCost fun x _ => 50 * x.len + 20)) :
    Meets w p fn ((lcPackCropTxSpec w).withCost fun x _ => lcPackCropTxCost x) := by
  sep_enter x with hsr hrA hrB hok hpL hpBA hpBB hpV hpE hpO
  rcases x with ⟨Ps, s, r, bA, bB, vInv, eInv⟩
  dsimp only at *
  dsimp only [lcPackCropTxCost]
  wr_set E := (Transaction.mk Ps).encode with hE
  have hEL : E.length = 1 + (Ps.flatMap Path.encode).length := by
    simp only [hE, Transaction.encode, List.length_cons]; wr_omega
  sep_step
  sep_for (fun k (st : ℕ × ℕ) =>
    ⟨[pL, s, r, pBA, pBB, pVInv, pEInv, pOut, 1 + ((Ps.take k).flatMap Path.encode).length, k,
      st.1, st.2, 0, 0, 0, 0, 0, 0, 0, 0], k ≤ s, 30 * (s - k) + 150 * r + 110 * E.length + 30,
     [Assn.list pL E, Assn.list pBA bA, Assn.list pBB bB, Assn.list pVInv vInv,
      Assn.list pEInv eInv, Assn.free pOut (lcCropTxDet Ps s r bA bB vInv eInv).encode.length]⟩)
    with ⟨n10, n20⟩
  · have hk : k < Ps.length := by wr_omega
    have hpre := glue_path_prefix hk
    obtain ⟨e0, e1, eL, -, -⟩ := glue_path_encode_fields Ps[k]
    have h1 := glue_path_flatMap_take_succ Ps hk
    have h2 := glue_path_flatMap_take_le Ps (k + 1)
    have rd : ∀ (i j : ℕ) (hi : i < E.length), j < Ps[k].encode.length →
        i = 1 + ((Ps.take k).flatMap Path.encode).length + j → E[i] = Ps[k].encode.getD j 0 := by
      rintro i j hi hj rfl; rw [← List.getD_eq_getElem _ 0 hi]; exact glue_prefix_getD hpre hj
    sep_step
    have hn1 : n1 = Ps[k].verts.length := hn1.trans ((rd _ 0 _ (by wr_omega) (by wr_omega)).trans e0)
    subst hn1
    sep_step
    have hn2' : n2 = Ps[k].edges.length :=
      hn2.trans ((rd _ (1 + Ps[k].verts.length) _ (by wr_omega) (by wr_omega)).trans e1)
    subst hn2'
    sep_step
  · wr_set C := lcCropTxDet Ps s r bA bB vInv eInv with hC
    wr_set Cs := C.paths with hCs
    have hCsL : Cs.length = r := by simp [Cs, C, lcCropTxDet]
    have hNL : C.encode.length = 1 + (Cs.flatMap Path.encode).length := by
      simp only [Transaction.encode, List.length_cons, Cs]; wr_omega
    have hCj : ∀ j (hj : j < Cs.length), Cs[j] =
        cropLinkagePathDet (bA.getD j 0) (bB.getD j 0) vInv eInv Ps[s + j] := by
      intro j hj
      simp [Cs, C, lcCropTxDet, List.getElem?_eq_getElem (show s + j < Ps.length by wr_omega)]
    have hN0 : (List.replicate C.encode.length 0).set 0 r =
        (r :: (Cs.take 0).flatMap Path.encode) ++
          List.replicate (C.encode.length - (1 + ((Cs.take 0).flatMap Path.encode).length)) 0 := by
      obtain ⟨n, hn⟩ : ∃ n, C.encode.length = n + 1 := ⟨C.encode.length - 1, by wr_omega⟩
      rw [hn, List.replicate_succ]; simp
    sep_step
    rw [hN0]
    sep_step
    sep_for (fun j (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
      ⟨[pL, s, r, pBA, pBB, pVInv, pEInv, pOut,
        1 + ((Ps.take (s + j)).flatMap Path.encode).length, s, n10, n20,
        1 + ((Cs.take j).flatMap Path.encode).length, j,
        st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2],
       j ≤ r, 110 * (E.length - (1 + ((Ps.take (s + j)).flatMap Path.encode).length)) +
         130 * (r - j) + 5,
       [Assn.list pL E, Assn.list pBA bA, Assn.list pBB bB, Assn.list pVInv vInv,
        Assn.list pEInv eInv,
        Assn.list pOut ((r :: (Cs.take j).flatMap Path.encode) ++
          List.replicate (C.encode.length - (1 + ((Cs.take j).flatMap Path.encode).length)) 0)]⟩)
      with ⟨nv0, ne0, ba0, bb0, vl0, t0⟩
    · have hj : j < r := by wr_omega
      have hjP : s + j < Ps.length := by wr_omega
      have hjC : j < Cs.length := by wr_omega
      obtain ⟨hQE, hQb, hQv, hQe⟩ : CropPathOk (bA.getD j 0) (bB.getD j 0) vInv eInv Ps[s + j] := by
        have := hok j hj; rwa [List.getD_eq_getElem _ _ hjP] at this
      have hpre := glue_path_prefix hjP
      obtain ⟨e0, e1, eL, sV, sE⟩ := glue_path_encode_fields Ps[s + j]
      have h1 := glue_path_flatMap_take_succ Ps hjP
      have h2 := glue_path_flatMap_take_le Ps (s + j + 1)
      have hc1 := glue_path_flatMap_take_succ Cs hjC
      have hc2 := glue_path_flatMap_take_le Cs (j + 1)
      have hCv := lcCropPath_verts (bA.getD j 0) (bB.getD j 0) vInv eInv Ps[s + j] (by wr_omega)
      have hCe := lcCropPath_edges (bA.getD j 0) (bB.getD j 0) vInv eInv Ps[s + j] hQE (by wr_omega)
      have hCvL := lcCropPath_verts_length (bA.getD j 0) (bB.getD j 0) vInv eInv Ps[s + j] (by wr_omega)
      have hCeL := lcCropPath_edges_length (bA.getD j 0) (bB.getD j 0) vInv eInv Ps[s + j] hQE
        (by wr_omega)
      obtain ⟨-, -, cL, -, -⟩ := glue_path_encode_fields Cs[j]
      have hCjv : Cs[j].verts.length = Ps[s + j].verts.length - bB.getD j 0 - bA.getD j 0 := by
        rw [hCj j hjC]; exact hCvL
      have hCje : Cs[j].edges.length = Ps[s + j].verts.length - bB.getD j 0 - bA.getD j 0 - 1 := by
        rw [hCj j hjC]; exact hCeL
      have rd : ∀ (i i' : ℕ) (hi : i < E.length), i' < Ps[s + j].encode.length →
          i = 1 + ((Ps.take (s + j)).flatMap Path.encode).length + i' →
          E[i] = Ps[s + j].encode.getD i' 0 := by
        rintro i i' hi hi' rfl; rw [← List.getD_eq_getElem _ 0 hi]; exact glue_prefix_getD hpre hi'
      have sl : ∀ (i i' n : ℕ), i' + n ≤ Ps[s + j].encode.length →
          i = 1 + ((Ps.take (s + j)).flatMap Path.encode).length + i' →
          (E.drop i).take n = (Ps[s + j].encode.drop i').take n := by
        rintro i i' n h rfl; exact glue_prefix_slice hpre h
      have haj : bA[j]'(by wr_omega) = bA.getD j 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
      have hbj : bB[j]'(by wr_omega) = bB.getD j 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
      sep_step
      have hnv' : nv = Ps[s + j].verts.length :=
        hnv.trans ((rd _ 0 _ (by wr_omega) (by wr_omega)).trans e0)
      subst hnv'
      sep_step
      have hne' : ne = Ps[s + j].edges.length :=
        hne.trans ((rd _ (1 + Ps[s + j].verts.length) _ (by wr_omega) (by wr_omega)).trans e1)
      subst hne'
      sep_step
      sep_step
      sep_step
      rw [haj, hbj] at hvLen
      subst hvLen
      simp only [haj, hbj]
      wr_set a := bA.getD j 0 with ha
      wr_set b := bB.getD j 0 with hb
      wr_set X := (Cs.take j).flatMap Path.encode with hX
      wr_set P0 := (Ps.take (s + j)).flatMap Path.encode with hP0
      wr_set Q := Ps[s + j] with hQ
      wr_set Cj := cropLinkagePathDet a b vInv eInv Q with hCjd
      have hCjeq : Cs[j] = Cj := hCj j hjC
      have hCjL : Cj.encode.length = 1 + 2 * (Q.verts.length - b - a) := by
        rw [← hCjeq]; wr_omega
      have hOL : C.encode.length ≥ 1 + X.length + Cj.encode.length := by
        rw [← hCjeq]; wr_omega
      sep_step
      rw [glue_set_after (m := C.encode.length - (1 + X.length)) (o := 1 + X.length) (r :: X)
        (Q.verts.length - b - a) (by wr_omega) (by simp; wr_omega)]
      have hsv : (E.drop (1 + P0.length + 1 + a)).take (Q.verts.length - b - a) =
          (Q.verts.drop a).take (Q.verts.length - b - a) := by
        rw [sl _ (1 + a) _ (by wr_omega) (by wr_omega)]; exact sV a _ (by wr_omega)
      have hvm : ∀ v ∈ (E.drop (1 + P0.length + 1 + a)).take (Q.verts.length - b - a),
          v < vInv.length := by
        rw [hsv]; intro v hv; exact hQv v (List.mem_of_mem_drop (List.mem_of_mem_take hv))
      sep_step from (⟨E, 1 + P0.length + 1 + a, Q.verts.length - b - a, vInv,
        ((r :: X) ++ [Q.verts.length - b - a]) ++
          List.replicate (C.encode.length - (1 + X.length) - 1) 0, 1 + X.length + 1⟩ :
          MapSliceOffInput)
      rw [hsv, ← hCv, glue_copy_after_of ((r :: X) ++ [Q.verts.length - b - a]) Cj.verts
        (t := 1 + X.length + 1) (n := Q.verts.length - b - a) (by simp; wr_omega) (by wr_omega)]
      sep_step
      rw [glue_set_after (m := C.encode.length - (1 + X.length) - 1 - Cj.verts.length)
        (o := X.length + (Q.verts.length - b - a) + 2)
        ((r :: X) ++ [Q.verts.length - b - a] ++ Cj.verts) (Q.verts.length - b - a - 1)
        (by wr_omega) (by simp; wr_omega)]
      have hse : (E.drop (1 + P0.length + 2 + Q.verts.length + a)).take
          (Q.verts.length - b - a - 1) = (Q.edges.drop a).take (Q.verts.length - b - a - 1) := by
        rw [sl _ (2 + Q.verts.length + a) _ (by wr_omega) (by wr_omega)]; exact sE a _ (by wr_omega)
      have hem : ∀ e ∈ (E.drop (1 + P0.length + 2 + Q.verts.length + a)).take
          (Q.verts.length - b - a - 1), e < eInv.length := by
        rw [hse]; intro e he; exact hQe e (List.mem_of_mem_drop (List.mem_of_mem_take he))
      sep_step from (⟨E, 1 + P0.length + 2 + Q.verts.length + a, Q.verts.length - b - a - 1, eInv,
        ((r :: X) ++ [Q.verts.length - b - a] ++ Cj.verts ++ [Q.verts.length - b - a - 1]) ++
          List.replicate (C.encode.length - (1 + X.length) - 1 - Cj.verts.length - 1) 0,
        1 + X.length + 2 + (Q.verts.length - b - a)⟩ : MapSliceOffInput)
      rw [hse, ← hCe, glue_copy_after_of
        ((r :: X) ++ [Q.verts.length - b - a] ++ Cj.verts ++ [Q.verts.length - b - a - 1]) Cj.edges
        (t := 1 + X.length + 2 + (Q.verts.length - b - a)) (n := Q.verts.length - b - a - 1)
        (by simp; wr_omega) (by wr_omega),
        glue_out_path_step (r :: X) Cj (m' := C.encode.length -
          (1 + ((Cs.take (j + 1)).flatMap Path.encode).length)) (by wr_omega) (by wr_omega) (by wr_omega),
        show (r :: X) ++ Cj.encode = r :: (Cs.take (j + 1)).flatMap Path.encode by
          rw [glue_path_flatMap_take_succ_eq Cs hjC, hCjeq]; rfl]
      have h1' : ((Ps.take (s + (j + 1))).flatMap Path.encode).length =
          P0.length + Q.encode.length := by
        rw [show s + (j + 1) = s + j + 1 by wr_omega]; exact h1
      have h2' : ((Ps.take (s + (j + 1))).flatMap Path.encode).length ≤
          (Ps.flatMap Path.encode).length := by
        rw [show s + (j + 1) = s + j + 1 by wr_omega]; exact h2
      sep_step
      sep_step
    · have hfin : (r :: (Cs.take r).flatMap Path.encode) ++ List.replicate (C.encode.length -
          (1 + ((Cs.take r).flatMap Path.encode).length)) 0 = C.encode := by
        rw [List.take_of_length_le (by wr_omega),
          show C.encode.length - (1 + (Cs.flatMap Path.encode).length) = 0 by wr_omega,
          List.replicate_zero, List.append_nil]
        show r :: Cs.flatMap Path.encode = C.paths.length :: C.paths.flatMap Path.encode
        rw [← hCs, hCsL]
      have ho : 1 + ((Cs.take r).flatMap Path.encode).length = C.encode.length := by
        rw [List.take_of_length_le (by wr_omega)]; wr_omega
      have hle := glue_path_flatMap_take_le Ps (s + r)
      rw [hfin]
      sep_run

end MinorDecomp
