/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLayersCycleProcs
public import MinorDecomp.Nest.BandAlgoLayersOutProcs
public import MinorDecomp.Wall.Lemma131PeelHelpers
public import MinorDecomp.Nest.ScanAlgo
public import WordRAM.Module
import WordRAM.Sep.Tactic

/-!
# Self-Contained Deterministic Word-RAM Module for Level Cycles, Side Masks & Band Outputs (P3)

Completes the band-layers step of the Word-RAM program for **Lemma 10.7** (`lem:band-step` of M.
Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of
November 27, 2026)):

1. `layerMarkSlice`, `layerMarkFlagLabs`, `layerMarkSideCells`: verified linear-time mask-marking
   primitives matching the exact `foldl` loops of `BandAlgoLayersMaskMath.lean`.
2. `layerSideMasks` / `layerSideMasks_meets`: composes `Wall.markCycleFlags`
   (`Wall/Lemma131PeelHelpers.lean`), `traceSideScan` (`Nest/ScanAlgo.lean`), and the three marking
   primitives to emit `bandInsideVertMaskDet`, `bandInsideEdgeMaskDet`, `bandCoreVertMaskDet`, and
   `bandCoreEdgeMaskDet` (connected to `BandSphere.insideV/E`, `coreV/E` via
   `isFaceSideArray_iff_sameFaceSide`, `cycleMarkArray_spec`, `band*_spec`, and Row 4 uniqueness
   `bandSphere_masks_unique`) in `O(M.F + |Γ| + cells.length + ∑(|c.verts| + |c.edges|) + |D|)` time.
3. `bandLayersMod : Module String`: self-contained deterministic Word-RAM module with public entries
   `"bandSpliceArc"`, `"bandGlueCycle"`, `"bandTraceCycle"`, `"bandSideMasks"`, `"bandOutMasks"`,
   `"bandOpening"`, `"bandCut"`, `"bandJoin"`, `"bandSel"`, and verified `Meets` theorems.
-/

namespace MinorDecomp
open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wall

/-! ## 1. Mask-Marking Primitives (`layerMarkSlice`, `layerMarkFlagLabs`, `layerMarkSideCells`) -/

@[expose] public section

/-- Mark every entry `x < maskLen` of `arr[off .. off + len)` as `1` in `mask`. -/
wram_def layerMarkSlice (arrPtr, off, len, maskPtr, maskLen) {
  for i in 0 .. len {
    x := mem[arrPtr + off + i]
    if x < maskLen {
      mem[maskPtr + x] := 1
    }
  }
  return 0
}

def layerMarkSliceSpec (w : ℕ) : Spec (List ℕ × ℕ × ℕ × List ℕ) where
  pre := fun (arr, off, len, mask0) args =>
    ⨆ (arrPtr : ℕ) (maskPtr : ℕ),
      ⌜args = [arrPtr, off, len, maskPtr, mask0.length] ∧
        off + len ≤ arr.length ∧
        arrPtr + arr.length < 2 ^ w ∧ maskPtr + mask0.length < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list arrPtr arr * Assn.list maskPtr mask0
  post := fun (arr, off, len, mask0) args ret =>
    ⨆ (arrPtr : ℕ) (maskPtr : ℕ),
      ⌜args = [arrPtr, off, len, maskPtr, mask0.length] ∧ ret = 0⌝ *
      Assn.list arrPtr arr *
      Assn.list maskPtr
        (((arr.drop off).take len).foldl (fun a v => if v < a.length then a.set v 1 else a) mask0)

/-- Fold over `0 .. F` marking vertex labels of flags on `side` (or `side ∪ onC` when `useOnC = 1`). -/
def markFlagLabsFold (M : NodeMap) (side onC : List ℕ) (useOnC k : ℕ) (mask0 : List ℕ) : List ℕ :=
  (List.range k).foldl (fun a z =>
    if side.getD z 0 = 1 ∨ (useOnC = 1 ∧ onC.getD z 0 = 1) then
      let c := M.labN z
      if c = 0 then a else if c - 1 < a.length then a.set (c - 1) 1 else a
    else a) mask0

/-- Mark labels of flags `z < F` on `side` (and also `onC` when `useOnC = 1`) into `mask`. -/
wram_def layerMarkFlagLabs (labPtr, sidePtr, onCPtr, useOnC, F, maskPtr, maskLen) {
  for z in 0 .. F {
    s := mem[sidePtr + z]
    oc := mem[onCPtr + z]
    take := 0
    if s == 1 {
      take := 1
    }
    if useOnC == 1 {
      if oc == 1 {
        take := 1
      }
    }
    if take == 1 {
      c := mem[labPtr + z]
      if 0 < c {
        v := c - 1
        if v < maskLen {
          mem[maskPtr + v] := 1
        }
      }
    }
  }
  return 0
}

def layerMarkFlagLabsSpec (w : ℕ) : Spec (NodeMap × List ℕ × List ℕ × ℕ × List ℕ) where
  pre := fun (M, side, onC, useOnC, mask0) args =>
    ⨆ (labPtr : ℕ) (sidePtr : ℕ) (onCPtr : ℕ) (maskPtr : ℕ),
      ⌜args = [labPtr, sidePtr, onCPtr, useOnC, M.F, maskPtr, mask0.length] ∧
        side.length = M.F ∧ onC.length = M.F ∧ useOnC < 2 ^ w ∧
        labPtr + M.F < 2 ^ w ∧ sidePtr + M.F < 2 ^ w ∧ onCPtr + M.F < 2 ^ w ∧
        maskPtr + mask0.length < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list labPtr (tab M.F M.labN) * Assn.list sidePtr side *
      Assn.list onCPtr onC * Assn.list maskPtr mask0
  post := fun (M, side, onC, useOnC, mask0) args ret =>
    ⨆ (labPtr : ℕ) (sidePtr : ℕ) (onCPtr : ℕ) (maskPtr : ℕ),
      ⌜args = [labPtr, sidePtr, onCPtr, useOnC, M.F, maskPtr, mask0.length] ∧ ret = 0⌝ *
      Assn.list labPtr (tab M.F M.labN) * Assn.list sidePtr side *
      Assn.list onCPtr onC * Assn.list maskPtr (markFlagLabsFold M side onC useOnC M.F mask0)

/-- CSR offsets of a list of lists `xss`. -/
def csrListOffs (xss : List (List ℕ)) : List ℕ :=
  List.ofFn fun k : Fin (xss.length + 1) => ((xss.take k.1).flatten).length

/-- Fold over `0 .. nCells` marking items of every cell whose `faceA` lies on `side`. -/
def markSideCellsFold (xss : List (List ℕ)) (side faceAs : List ℕ) (k : ℕ) (mask0 : List ℕ) : List ℕ :=
  (List.range k).foldl (fun a j =>
    if side.getD (faceAs.getD j 0) 0 = 1 then
      (xss.getD j []).foldl (fun b u => if u < b.length then b.set u 1 else b) a
    else a) mask0

/-- Mark all items of CSR-packed lists `xss[k]` whose `faceAs[k]` has `side[faceAs[k]] = 1`. -/
wram_def layerMarkSideCells (markSlice : ℕ)
    (flatPtr, offsPtr, nCells, sidePtr, faceAsPtr, maskPtr, maskLen) {
  for k in 0 .. nCells {
    fa := mem[faceAsPtr + k]
    s := mem[sidePtr + fa]
    if s == 1 {
      lo := mem[offsPtr + k]
      hi := mem[offsPtr + k + 1]
      r := markSlice(flatPtr, lo, hi - lo, maskPtr, maskLen)
    }
  }
  return 0
}

def layerMarkSideCellsSpec (w : ℕ) : Spec (List (List ℕ) × List ℕ × List ℕ × List ℕ) where
  pre := fun (xss, side, faceAs, mask0) args =>
    ⨆ (flatPtr : ℕ) (offsPtr : ℕ) (sidePtr : ℕ) (faceAsPtr : ℕ) (maskPtr : ℕ),
      ⌜args = [flatPtr, offsPtr, xss.length, sidePtr, faceAsPtr, maskPtr, mask0.length] ∧
        faceAs.length = xss.length ∧ (∀ u ∈ faceAs, u < side.length) ∧
        flatPtr + xss.flatten.length < 2 ^ w ∧ offsPtr + xss.length + 1 < 2 ^ w ∧
        sidePtr + side.length < 2 ^ w ∧ faceAsPtr + faceAs.length < 2 ^ w ∧
        maskPtr + mask0.length < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list flatPtr xss.flatten * Assn.list offsPtr (csrListOffs xss) *
      Assn.list sidePtr side * Assn.list faceAsPtr faceAs * Assn.list maskPtr mask0
  post := fun (xss, side, faceAs, mask0) args ret =>
    ⨆ (flatPtr : ℕ) (offsPtr : ℕ) (sidePtr : ℕ) (faceAsPtr : ℕ) (maskPtr : ℕ),
      ⌜args = [flatPtr, offsPtr, xss.length, sidePtr, faceAsPtr, maskPtr, mask0.length] ∧ ret = 0⌝ *
      Assn.list flatPtr xss.flatten * Assn.list offsPtr (csrListOffs xss) *
      Assn.list sidePtr side * Assn.list faceAsPtr faceAs *
      Assn.list maskPtr (markSideCellsFold xss side faceAs xss.length mask0)

end

private lemma foldl_set1_len (xs mask : List ℕ) :
    (xs.foldl (fun a v => if v < a.length then a.set v 1 else a) mask).length = mask.length := by
  induction xs generalizing mask with
  | nil => rfl
  | cons x rest ih => simp only [List.foldl_cons, ih]; split_ifs <;> simp

private lemma markFlagLabsFold_len (M : NodeMap) (side onC : List ℕ) (useOnC k : ℕ) (mask : List ℕ) :
    (markFlagLabsFold M side onC useOnC k mask).length = mask.length := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold markFlagLabsFold
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only
    split_ifs <;> first | exact ih | (rw [List.length_set]; exact ih)

private lemma markSideCellsFold_len (xss : List (List ℕ)) (side faceAs : List ℕ) (k : ℕ) (mask : List ℕ) :
    (markSideCellsFold xss side faceAs k mask).length = mask.length := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [markSideCellsFold, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    split_ifs
    · rw [foldl_set1_len]; exact ih
    · exact ih

public theorem layerMarkSlice_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some layerMarkSlice) :
    Meets w p fn ((layerMarkSliceSpec w).withCost fun x _ => 55 * x.2.2.1 + 30) := by
  sep_enter ⟨arr, off, len, mask0⟩ with hlen haW hmW hw2
  let stepF : List ℕ → ℕ → List ℕ := fun a v => if v < a.length then a.set v 1 else a
  let acc (i : ℕ) : List ℕ := ((arr.drop off).take i).foldl stepF mask0
  have hacc0 : acc 0 = mask0 := rfl
  sep_apply (show Assn.list maskPtr mask0 = Assn.list maskPtr (acc 0) by rfl)
  sep_for (fun i (st : ℕ) =>
    ⟨[arrPtr, off, len, maskPtr, mask0.length, i, st], i ≤ len, 40 * (len - i) + 10,
     [Assn.list arrPtr arr, Assn.list maskPtr (acc i)]⟩) with x0
  · have hi : i < len := by wr_omega
    have haccL : (acc i).length = mask0.length := foldl_set1_len _ _
    have hstep : acc (i + 1) = stepF (acc i) (arr[off + i]'(by wr_omega)) := by
      dsimp only [acc]
      have htk : (arr.drop off).take (i + 1) = (arr.drop off).take i ++ [arr[off + i]'(by wr_omega)] := by
        rw [List.take_succ_eq_append_getElem (by simp; wr_omega), List.getElem_drop]
      rw [htk, List.foldl_append, List.foldl_cons, List.foldl_nil]
    sep_step
    by_cases hlt : arr[off + i]'(by wr_omega) < mask0.length
    · have hstep' : acc (i + 1) = (acc i).set (arr[off + i]'(by wr_omega)) 1 := by
        rw [hstep]; dsimp only [stepF]; rw [haccL, ite_eq_left hlt]
      sep_run; rw [hx]; exact hstep'.symm
    · have hstep' : acc (i + 1) = acc i := by
        rw [hstep]; dsimp only [stepF]; rw [haccL, ite_eq_right hlt]
      sep_run; exact hstep'.symm
  · sep_run

set_option maxHeartbeats 800000 in
public theorem layerMarkFlagLabs_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some layerMarkFlagLabs) :
    Meets w p fn ((layerMarkFlagLabsSpec w).withCost fun x _ => 120 * x.1.F + 40) := by
  sep_enter ⟨M, side, onC, useOnC, mask0⟩ with hsL hoL huW hlW hsdW hocW hmW hw2
  sep_apply (show Assn.list maskPtr mask0 = Assn.list maskPtr (markFlagLabsFold M side onC useOnC 0 mask0) by rfl)
  sep_for (fun z (st : ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[labPtr, sidePtr, onCPtr, useOnC, M.F, maskPtr, mask0.length,
      z, st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2],
     z ≤ M.F, 100 * (M.F - z) + 12,
     [Assn.list labPtr (tab M.F M.labN), Assn.list sidePtr side,
      Assn.list onCPtr onC, Assn.list maskPtr (markFlagLabsFold M side onC useOnC z mask0)]⟩)
    with ⟨s0, oc0, take0, c0, v0⟩
  · have hz : z < M.F := by wr_omega
    have hlabL : (tab M.F M.labN).length = M.F := surf_length_tab M.F M.labN
    have hmaskL : (markFlagLabsFold M side onC useOnC z mask0).length = mask0.length :=
      markFlagLabsFold_len M side onC useOnC z mask0
    have hgs : side[z]'(by wr_omega) = side.getD z 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hgoc : onC[z]'(by wr_omega) = onC.getD z 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hglab : (tab M.F M.labN)[z]'(by wr_omega) = M.labN z := by simp
    have hstep : markFlagLabsFold M side onC useOnC (z + 1) mask0 =
        if side.getD z 0 = 1 ∨ (useOnC = 1 ∧ onC.getD z 0 = 1) then
          let c := M.labN z
          if c = 0 then markFlagLabsFold M side onC useOnC z mask0
          else if c - 1 < mask0.length then (markFlagLabsFold M side onC useOnC z mask0).set (c - 1) 1
          else markFlagLabsFold M side onC useOnC z mask0
        else markFlagLabsFold M side onC useOnC z mask0 := by
      conv_lhs => unfold markFlagLabsFold
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only
      change (if side.getD z 0 = 1 ∨ (useOnC = 1 ∧ onC.getD z 0 = 1) then
          if M.labN z = 0 then markFlagLabsFold M side onC useOnC z mask0
          else if M.labN z - 1 < (markFlagLabsFold M side onC useOnC z mask0).length then
            (markFlagLabsFold M side onC useOnC z mask0).set (M.labN z - 1) 1
          else markFlagLabsFold M side onC useOnC z mask0
        else markFlagLabsFold M side onC useOnC z mask0) = _
      rw [hmaskL]
    sep_step
    sep_step
    sep_step
    by_cases hcond : side.getD z 0 = 1 ∨ (useOnC = 1 ∧ onC.getD z 0 = 1)
    · rw [hstep, ite_eq_left hcond]
      by_cases hc0 : M.labN z = 0
      · rw [ite_eq_left hc0]
        sep_run
      · rw [ite_eq_right hc0]
        by_cases hlt : M.labN z - 1 < mask0.length
        · rw [ite_eq_left hlt]
          sep_run
        · rw [ite_eq_right hlt]
          sep_run
    · rw [hstep, ite_eq_right hcond]
      sep_run
  · sep_run

set_option maxHeartbeats 800000 in
public theorem layerMarkSideCells_meets {w : ℕ} {p : Program} {fn markSlice : ℕ}
    (hp : p.procs[fn]? = some (layerMarkSideCells markSlice))
    (hms : Meets w p markSlice ((layerMarkSliceSpec w).withCost fun x _ => 55 * x.2.2.1 + 30)) :
    Meets w p fn ((layerMarkSideCellsSpec w).withCost fun x _ =>
      70 * x.1.flatten.length + 120 * x.1.length + 50) := by
  sep_enter ⟨xss, side, faceAs, mask0⟩ with hfaL hfaLt hflW hofW hsdW hfaW hmW hw2
  let tot := xss.flatten.length
  let prefLen (k : ℕ) : ℕ := (xss.take k).flatten.length
  have hprefLe : ∀ k, prefLen k ≤ tot := fun k => by
    have hsp : xss.flatten = (xss.take k).flatten ++ (xss.drop k).flatten := by
      rw [← List.flatten_append, List.take_append_drop]
    have := congrArg List.length hsp; simp only [List.length_append] at this; dsimp [prefLen, tot]; wr_omega
  sep_apply (show Assn.list maskPtr mask0 = Assn.list maskPtr (markSideCellsFold xss side faceAs 0 mask0) by rfl)
  sep_for (fun k (st : ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[flatPtr, offsPtr, xss.length, sidePtr, faceAsPtr, maskPtr, mask0.length,
      k, st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2],
     k ≤ xss.length,
     70 * (tot - prefLen k) + 100 * (xss.length - k) + 12,
     [Assn.list flatPtr xss.flatten, Assn.list offsPtr (csrListOffs xss),
      Assn.list sidePtr side, Assn.list faceAsPtr faceAs,
      Assn.list maskPtr (markSideCellsFold xss side faceAs k mask0)]⟩)
    with ⟨fa0, s0, lo0, hi0, r0⟩
  · have hk : k < xss.length := by wr_omega
    have hofLen : (csrListOffs xss).length = xss.length + 1 := by simp [csrListOffs]
    have hfa_lt : faceAs[k]'(by wr_omega) < side.length := hfaLt _ (List.getElem_mem (by wr_omega))
    have hfa_g : faceAs[k]'(by wr_omega) = faceAs.getD k 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hs_g : side[faceAs.getD k 0]'(hfa_g ▸ hfa_lt) = side.getD (faceAs.getD k 0) 0 :=
      (List.getD_eq_getElem _ _ (hfa_g ▸ hfa_lt)).symm
    have hmaskL : (markSideCellsFold xss side faceAs k mask0).length = mask0.length :=
      markSideCellsFold_len xss side faceAs k mask0
    have hpref_next : prefLen (k + 1) = prefLen k + (xss[k]'hk).length := by
      dsimp only [prefLen]
      rw [List.take_succ_eq_append_getElem hk, List.flatten_append, List.flatten_cons,
        List.flatten_nil, List.append_nil, List.length_append]
    have hpref_le1 : prefLen (k + 1) ≤ tot := hprefLe (k + 1)
    have hstep : markSideCellsFold xss side faceAs (k + 1) mask0 =
        if side.getD (faceAs.getD k 0) 0 = 1 then
          (xss[k]'hk).foldl (fun b u => if u < b.length then b.set u 1 else b)
            (markSideCellsFold xss side faceAs k mask0)
        else markSideCellsFold xss side faceAs k mask0 := by
      simp only [markSideCellsFold, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.getD_eq_getElem xss [] hk]
    sep_step
    sep_step
    have hs_eq : side[faceAs[k]'(by wr_omega)]'hfa_lt = side.getD (faceAs.getD k 0) 0 := by
      rw [← hs_g]; congr 1
    by_cases hs1 : side.getD (faceAs.getD k 0) 0 = 1
    · rw [hstep, ite_eq_left hs1]
      have hlo_g : (csrListOffs xss)[k]'(by wr_omega) = prefLen k := by
        simp only [csrListOffs, List.getElem_ofFn]; rfl
      have hhi_g : (csrListOffs xss)[k + 1]'(by wr_omega) = prefLen (k + 1) := by
        simp only [csrListOffs, List.getElem_ofFn]; rfl
      have hslice : (xss.flatten.drop (prefLen k)).take (xss[k]'hk).length = xss[k]'hk := by
        have hsp : xss.flatten = (xss.take k).flatten ++ ((xss[k]'hk) ++ (xss.drop (k + 1)).flatten) := by
          rw [← List.flatten_cons, ← List.drop_eq_getElem_cons hk, ← List.flatten_append, List.take_append_drop]
        rw [hsp]; dsimp only [prefLen]
        rw [List.drop_left, List.take_append_of_le_length le_rfl, List.take_length]
      sep_step
      sep_step; obtain rfl : lo = prefLen k := hlo_1.trans hlo_g
      sep_step; obtain rfl : hi = prefLen (k + 1) := hhi_1.trans hhi_g
      have hdiff : prefLen (k + 1) - prefLen k = (xss[k]'hk).length := by wr_omega
      sep_step from (xss.flatten, prefLen k, (xss[k]'hk).length, markSideCellsFold xss side faceAs k mask0)
      rw [hslice]
    · rw [hstep, ite_eq_right hs1]
      sep_run
  · have hprefFin : prefLen xss.length ≤ tot := hprefLe xss.length
    sep_run

/-! ## 2. Side-Mask Driver (`layerSideMasks`) -/

@[expose] public section

/-- Input bundle for `layerSideMasks`. -/
structure SideMasksInput where
  M : NodeMap
  Γ : List (Fin M.F)
  fOpen : Fin M.F
  cells : List Cell
  faceAs : List ℕ
  D : Cycle
  n : ℕ
  m : ℕ
  tankExtra : ℕ

/-- Top-level side-mask driver: runs `markCycleFlags` + `traceSideScan` from `fOpen`, then computes
all four 0/1 masks `bandInsideVertMaskDet`, `bandInsideEdgeMaskDet`, `bandCoreVertMaskDet`, and
`bandCoreEdgeMaskDet` in linear time. -/
wram_def layerSideMasks (markCyc sideScan markFlagLabs markSideCells markSlice : ℕ)
    (t0Ptr, t1Ptr, t2Ptr, labPtr, F, cycPtr, cycLen, fOpen,
      cVFlat, cVOffs, cEFlat, cEOffs, faceAsPtr, nCells,
      dVerts, dEdges, dLen, n, m, onCPtr, scanTank,
      outInV, outInE, outCoreV, outCoreE) {
  r := markCyc(t0Ptr, t2Ptr, cycPtr, cycLen, onCPtr)
  r := sideScan(t0Ptr, t1Ptr, t2Ptr, onCPtr, F, fOpen, scanTank)
  r := markFlagLabs(labPtr, scanTank, onCPtr, 0, F, outInV, n)
  r := markSideCells(cVFlat, cVOffs, nCells, scanTank, faceAsPtr, outInV, n)
  r := markSlice(dVerts, 0, dLen, outInV, n)
  r := markSideCells(cEFlat, cEOffs, nCells, scanTank, faceAsPtr, outInE, m)
  r := markSlice(dEdges, 0, dLen, outInE, m)
  r := markFlagLabs(labPtr, scanTank, onCPtr, 1, F, outCoreV, n)
  r := markSideCells(cVFlat, cVOffs, nCells, scanTank, faceAsPtr, outCoreV, n)
  r := markSideCells(cEFlat, cEOffs, nCells, scanTank, faceAsPtr, outCoreE, m)
  return 0
}

def layerSideMasksSpec (w : ℕ) : Spec SideMasksInput where
  pre := fun x args =>
    let cvL := x.cells.map Cell.verts
    let ceL := x.cells.map Cell.edges
    ⨆ (t0Ptr : ℕ) (t1Ptr : ℕ) (t2Ptr : ℕ) (labPtr : ℕ) (cycPtr : ℕ)
      (cVFlat : ℕ) (cVOffs : ℕ) (cEFlat : ℕ) (cEOffs : ℕ) (faceAsPtr : ℕ)
      (dVerts : ℕ) (dEdges : ℕ) (onCPtr : ℕ) (scanTank : ℕ)
      (outInV : ℕ) (outInE : ℕ) (outCoreV : ℕ) (outCoreE : ℕ),
      ⌜args = [t0Ptr, t1Ptr, t2Ptr, labPtr, x.M.F, cycPtr, x.Γ.length, x.fOpen.1,
          cVFlat, cVOffs, cEFlat, cEOffs, faceAsPtr, x.cells.length,
          dVerts, dEdges, x.D.verts.length, x.n, x.m, onCPtr, scanTank,
          outInV, outInE, outCoreV, outCoreE] ∧
        x.D.edges.length = x.D.verts.length ∧
        x.faceAs.length = x.cells.length ∧ (∀ u ∈ x.faceAs, u < x.M.F) ∧
        t0Ptr + x.M.F < 2 ^ w ∧ t1Ptr + x.M.F < 2 ^ w ∧ t2Ptr + x.M.F < 2 ^ w ∧
        labPtr + x.M.F < 2 ^ w ∧ cycPtr + x.Γ.length < 2 ^ w ∧
        cVFlat + cvL.flatten.length < 2 ^ w ∧ cVOffs + x.cells.length + 1 < 2 ^ w ∧
        cEFlat + ceL.flatten.length < 2 ^ w ∧ cEOffs + x.cells.length + 1 < 2 ^ w ∧
        faceAsPtr + x.faceAs.length < 2 ^ w ∧
        dVerts + x.D.verts.length < 2 ^ w ∧ dEdges + x.D.edges.length < 2 ^ w ∧
        onCPtr + x.M.F < 2 ^ w ∧ scanTank + x.M.F + x.M.F < 2 ^ w ∧
        outInV + x.n < 2 ^ w ∧ outInE + x.m < 2 ^ w ∧
        outCoreV + x.n < 2 ^ w ∧ outCoreE + x.m < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list t0Ptr (mapT0Table x.M.toMap) * Assn.list t1Ptr (mapT1Table x.M.toMap) *
      Assn.list t2Ptr (mapT2Table x.M.toMap) * Assn.list labPtr (tab x.M.F x.M.labN) *
      Assn.list cycPtr (x.Γ.map Fin.val) *
      Assn.list cVFlat cvL.flatten * Assn.list cVOffs (csrListOffs cvL) *
      Assn.list cEFlat ceL.flatten * Assn.list cEOffs (csrListOffs ceL) *
      Assn.list faceAsPtr x.faceAs *
      Assn.list dVerts x.D.verts * Assn.list dEdges x.D.edges *
      Assn.free onCPtr x.M.F * Assn.tank scanTank (x.M.F + x.M.F + x.tankExtra) *
      Assn.free outInV x.n * Assn.free outInE x.m *
      Assn.free outCoreV x.n * Assn.free outCoreE x.m
  post := fun x args ret =>
    let cvL := x.cells.map Cell.verts
    let ceL := x.cells.map Cell.edges
    let onC := cycleMarkArray x.M.toMap x.Γ
    ⨆ (t0Ptr : ℕ) (t1Ptr : ℕ) (t2Ptr : ℕ) (labPtr : ℕ) (cycPtr : ℕ)
      (cVFlat : ℕ) (cVOffs : ℕ) (cEFlat : ℕ) (cEOffs : ℕ) (faceAsPtr : ℕ)
      (dVerts : ℕ) (dEdges : ℕ) (onCPtr : ℕ) (scanTank : ℕ)
      (outInV : ℕ) (outInE : ℕ) (outCoreV : ℕ) (outCoreE : ℕ) (side : List ℕ),
      ⌜args = [t0Ptr, t1Ptr, t2Ptr, labPtr, x.M.F, cycPtr, x.Γ.length, x.fOpen.1,
          cVFlat, cVOffs, cEFlat, cEOffs, faceAsPtr, x.cells.length,
          dVerts, dEdges, x.D.verts.length, x.n, x.m, onCPtr, scanTank,
          outInV, outInE, outCoreV, outCoreE] ∧
        ret = 0 ∧
        IsFaceSideArray x.M.F (mapT0Table x.M.toMap) (mapT1Table x.M.toMap)
          (mapT2Table x.M.toMap) onC x.fOpen.1 side⌝ *
      Assn.list t0Ptr (mapT0Table x.M.toMap) * Assn.list t1Ptr (mapT1Table x.M.toMap) *
      Assn.list t2Ptr (mapT2Table x.M.toMap) * Assn.list labPtr (tab x.M.F x.M.labN) *
      Assn.list cycPtr (x.Γ.map Fin.val) *
      Assn.list cVFlat cvL.flatten * Assn.list cVOffs (csrListOffs cvL) *
      Assn.list cEFlat ceL.flatten * Assn.list cEOffs (csrListOffs ceL) *
      Assn.list faceAsPtr x.faceAs *
      Assn.list dVerts x.D.verts * Assn.list dEdges x.D.edges *
      Assn.list onCPtr onC *
      Assn.list scanTank side * Assn.block (scanTank + x.M.F) x.M.F *
      Assn.tank (scanTank + (x.M.F + x.M.F)) x.tankExtra *
      Assn.list outInV (bandInsideVertMaskDet x.n x.M side x.cells x.faceAs x.D) *
      Assn.list outInE (bandInsideEdgeMaskDet x.m side x.cells x.faceAs x.D) *
      Assn.list outCoreV (bandCoreVertMaskDet x.n x.M side onC x.cells x.faceAs) *
      Assn.list outCoreE (bandCoreEdgeMaskDet x.m side x.cells x.faceAs)

def layerSideMasksCost (x : SideMasksInput) : ℕ :=
  550 * x.M.F + 100 * x.Γ.length +
  150 * (x.cells.map Cell.verts).flatten.length +
  150 * (x.cells.map Cell.edges).flatten.length +
  500 * x.cells.length + 120 * x.D.verts.length + 900

end

private lemma markFlagLabsFold_use0 (M : NodeMap) (side onC : List ℕ) (n : ℕ) :
    markFlagLabsFold M side onC 0 M.F (List.replicate n 0) =
      (List.range M.F).foldl (fun acc z =>
        if side.getD z 0 = 1 then
          let c := M.labN z
          if c = 0 then acc else if c - 1 < acc.length then acc.set (c - 1) 1 else acc
        else acc) (List.replicate n 0) := by
  unfold markFlagLabsFold
  congr 1; funext a z
  have : (side.getD z 0 = 1 ∨ (0 = 1 ∧ onC.getD z 0 = 1)) ↔ side.getD z 0 = 1 := by simp
  by_cases h : side.getD z 0 = 1
  · rw [ite_eq_left (this.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt this.mp h), ite_eq_right h]

private lemma markFlagLabsFold_use1 (M : NodeMap) (side onC : List ℕ) (n : ℕ) :
    markFlagLabsFold M side onC 1 M.F (List.replicate n 0) =
      (List.range M.F).foldl (fun acc z =>
        if side.getD z 0 = 1 ∨ onC.getD z 0 = 1 then
          let c := M.labN z
          if c = 0 then acc else if c - 1 < acc.length then acc.set (c - 1) 1 else acc
        else acc) (List.replicate n 0) := by
  unfold markFlagLabsFold
  congr 1; funext a z
  have : (side.getD z 0 = 1 ∨ (1 = 1 ∧ onC.getD z 0 = 1)) ↔
      (side.getD z 0 = 1 ∨ onC.getD z 0 = 1) := by simp
  by_cases h : side.getD z 0 = 1 ∨ onC.getD z 0 = 1
  · rw [ite_eq_left (this.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt this.mp h), ite_eq_right h]

private lemma markSideCellsFold_eq_cells (cells : List Cell) (getL : Cell → List ℕ)
    (side faceAs mask0 : List ℕ) :
    markSideCellsFold (cells.map getL) side faceAs (cells.map getL).length mask0 =
      (List.range cells.length).foldl (fun acc k =>
        if side.getD (faceAs.getD k 0) 0 = 1 then
          (getL (cells.getD k ⟨[], [], [], 0⟩)).foldl
            (fun a v => if v < a.length then a.set v 1 else a) acc
        else acc) mask0 := by
  unfold markSideCellsFold
  rw [List.length_map]
  suffices ∀ r ≤ cells.length,
      (List.range r).foldl (fun a j =>
        if side.getD (faceAs.getD j 0) 0 = 1 then
          ((cells.map getL).getD j []).foldl (fun b u => if u < b.length then b.set u 1 else b) a
        else a) mask0 =
      (List.range r).foldl (fun acc k =>
        if side.getD (faceAs.getD k 0) 0 = 1 then
          (getL (cells.getD k ⟨[], [], [], 0⟩)).foldl
            (fun a v => if v < a.length then a.set v 1 else a) acc
        else acc) mask0 from this cells.length le_rfl
  intro r hr
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [ih (by wr_omega)]
    have hget : (cells.map getL).getD r [] = getL (cells.getD r ⟨[], [], [], 0⟩) := by
      rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_map,
        List.getD_eq_getElem _ _ (by wr_omega)]
    rw [hget]

set_option maxHeartbeats 1200000 in
public theorem layerSideMasks_meets {w : ℕ} {p : Program}
    {fn markCyc sideScan markFlagLabs markSideCells markSlice : ℕ}
    (hp : p.procs[fn]? = some (layerSideMasks markCyc sideScan markFlagLabs markSideCells markSlice))
    (hmc : Meets w p markCyc ((markCycleFlagsSpec w).withCost fun x _ => markCycleFlagsCost x.2.length))
    (hss : Meets w p sideScan ((traceSideScanSpec w).withCost fun x _ => traceSideScanCost x.1))
    (hfl : Meets w p markFlagLabs ((layerMarkFlagLabsSpec w).withCost fun x _ => 120 * x.1.F + 40))
    (hsc : Meets w p markSideCells ((layerMarkSideCellsSpec w).withCost fun x _ =>
      70 * x.1.flatten.length + 120 * x.1.length + 50))
    (hms : Meets w p markSlice ((layerMarkSliceSpec w).withCost fun x _ => 55 * x.2.2.1 + 30)) :
    Meets w p fn ((layerSideMasksSpec w).withCost fun x _ => layerSideMasksCost x) := by
  sep_enter x with hDEL hfaL hfaLt ht0 ht1 ht2 hlb hcy hcvF hcvO hceF hceO hfaW hdV hdE
    honC htk hoIV hoIE hoCV hoCE hw2
  dsimp only [layerSideMasksCost]
  let cvL := x.cells.map Cell.verts
  let ceL := x.cells.map Cell.edges
  let onC := cycleMarkArray x.M.toMap x.Γ
  have hcvL : cvL.length = x.cells.length := by simp [cvL]
  have hceL : ceL.length = x.cells.length := by simp [ceL]
  have ht0L : (mapT0Table x.M.toMap).length = x.M.F := mapT0Table_length x.M.toMap
  have ht1L : (mapT1Table x.M.toMap).length = x.M.F := by simp [mapT1Table]
  have ht2L : (mapT2Table x.M.toMap).length = x.M.F := mapT2Table_length x.M.toMap
  have honCL : onC.length = x.M.F := by simp [onC, cycleMarkArray]
  have htabLt : ∀ u < x.M.F,
      (mapT0Table x.M.toMap).getD u 0 < x.M.F ∧
      (mapT1Table x.M.toMap).getD u 0 < x.M.F ∧
      (mapT2Table x.M.toMap).getD u 0 < x.M.F := fun u hu => by
    rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega),
      List.getD_eq_getElem _ _ (by wr_omega)]
    simp [mapT0Table, mapT1Table, mapT2Table]
  sep_step from ⟨x.M.toMap, x.Γ⟩
  sep_step from (x.M.F, mapT0Table x.M.toMap, mapT1Table x.M.toMap, mapT2Table x.M.toMap,
    onC, x.fOpen.1, x.tankExtra)
  have hsideL : side.length = x.M.F := ‹IsFaceSideArray _ _ _ _ _ _ side›.1
  have hfreeIV : Assn.free outInV x.n = Assn.list outInV (List.replicate x.n 0) := rfl
  have hfreeIE : Assn.free outInE x.m = Assn.list outInE (List.replicate x.m 0) := rfl
  have hfreeCV : Assn.free outCoreV x.n = Assn.list outCoreV (List.replicate x.n 0) := rfl
  have hfreeCE : Assn.free outCoreE x.m = Assn.list outCoreE (List.replicate x.m 0) := rfl
  sep_apply hfreeIV; sep_apply hfreeIE; sep_apply hfreeCV; sep_apply hfreeCE
  sep_step from (x.M, side, onC, 0, List.replicate x.n 0)
  have hlenIV1 : (markFlagLabsFold x.M side onC 0 x.M.F (List.replicate x.n 0)).length = x.n := by
    rw [markFlagLabsFold_len, List.length_replicate]
  sep_step from (cvL, side, x.faceAs, markFlagLabsFold x.M side onC 0 x.M.F (List.replicate x.n 0))
  have hlenIV2 : (markSideCellsFold cvL side x.faceAs cvL.length
      (markFlagLabsFold x.M side onC 0 x.M.F (List.replicate x.n 0))).length = x.n := by
    rw [markSideCellsFold_len, hlenIV1]
  sep_step from (x.D.verts, 0, x.D.verts.length,
    markSideCellsFold cvL side x.faceAs cvL.length
      (markFlagLabsFold x.M side onC 0 x.M.F (List.replicate x.n 0)))
  sep_step from (ceL, side, x.faceAs, List.replicate x.m 0)
  have hlenIE1 : (markSideCellsFold ceL side x.faceAs ceL.length (List.replicate x.m 0)).length = x.m := by
    rw [markSideCellsFold_len, List.length_replicate]
  sep_step from (x.D.edges, 0, x.D.verts.length,
    markSideCellsFold ceL side x.faceAs ceL.length (List.replicate x.m 0))
  sep_step from (x.M, side, onC, 1, List.replicate x.n 0)
  have hlenCV1 : (markFlagLabsFold x.M side onC 1 x.M.F (List.replicate x.n 0)).length = x.n := by
    rw [markFlagLabsFold_len, List.length_replicate]
  sep_step from (cvL, side, x.faceAs, markFlagLabsFold x.M side onC 1 x.M.F (List.replicate x.n 0))
  sep_step from (ceL, side, x.faceAs, List.replicate x.m 0)
  have hIV_eq : ((x.D.verts.drop 0).take x.D.verts.length).foldl
      (fun a v => if v < a.length then a.set v 1 else a)
      (markSideCellsFold cvL side x.faceAs cvL.length
        (markFlagLabsFold x.M side onC 0 x.M.F (List.replicate x.n 0))) =
      bandInsideVertMaskDet x.n x.M side x.cells x.faceAs x.D := by
    rw [List.drop_zero, List.take_length, markFlagLabsFold_use0,
      markSideCellsFold_eq_cells x.cells Cell.verts]; rfl
  have hIE_eq : ((x.D.edges.drop 0).take x.D.verts.length).foldl
      (fun a v => if v < a.length then a.set v 1 else a)
      (markSideCellsFold ceL side x.faceAs ceL.length (List.replicate x.m 0)) =
      bandInsideEdgeMaskDet x.m side x.cells x.faceAs x.D := by
    rw [List.drop_zero, ← hDEL, List.take_length,
      markSideCellsFold_eq_cells x.cells Cell.edges]; rfl
  have hCV_eq : markSideCellsFold cvL side x.faceAs cvL.length
      (markFlagLabsFold x.M side onC 1 x.M.F (List.replicate x.n 0)) =
      bandCoreVertMaskDet x.n x.M side onC x.cells x.faceAs := by
    rw [markFlagLabsFold_use1, markSideCellsFold_eq_cells x.cells Cell.verts]; rfl
  have hCE_eq : markSideCellsFold ceL side x.faceAs ceL.length (List.replicate x.m 0) =
      bandCoreEdgeMaskDet x.m side x.cells x.faceAs := by
    rw [markSideCellsFold_eq_cells x.cells Cell.edges]; rfl
  rw [hIV_eq, hIE_eq, hCV_eq, hCE_eq]
  dsimp only [cvL, ceL, markCycleFlagsCost, traceSideScanCost]
  sep_run

/-! ## 3. Self-Contained Deterministic Word-RAM Module (`bandLayersMod`) -/

@[expose] public section

/-- Self-contained deterministic Word-RAM module for P3 level-cycle splicing, chord-cycle tracing,
side masks (`insideV/E`, `coreV/E`), and band outputs (`Vout`, `Eout`, `opening`, `cut`, `join`,
`sel`). -/
def bandLayersMod : Module String :=
  ⟨[("bl.lookupChord", fun _ => rectLookupChord),
    ("bl.copyOff", fun _ => layerCopyOff),
    ("bl.markCyc", fun _ => markCycleFlags),
    ("bl.relaxFlag", fun _ => traceRelaxFlag),
    ("bl.sideScan", fun idx => traceSideScan (idx "bl.relaxFlag")),
    ("bl.markSlice", fun _ => layerMarkSlice),
    ("bl.markFlagLabs", fun _ => layerMarkFlagLabs),
    ("bl.markSideCells", fun idx => layerMarkSideCells (idx "bl.markSlice")),
    ("bandSpliceArc", fun _ => layerSpliceArc),
    ("bandGlueCycle", fun idx => layerGlueCycle (idx "bl.copyOff")),
    ("bandTraceCycle", fun idx => layerTraceCycle (idx "bl.lookupChord")),
    ("bandSideMasks", fun idx => layerSideMasks
      (idx "bl.markCyc") (idx "bl.sideScan") (idx "bl.markFlagLabs")
      (idx "bl.markSideCells") (idx "bl.markSlice")),
    ("bandOutMasks", fun _ => layerOutMasks),
    ("bandOpening", fun _ => layerBuildOpening),
    ("bandCut", fun _ => layerFindCut),
    ("bandJoin", fun _ => layerFindJoin),
    ("bandSel", fun _ => layerSliceSel)]⟩

end

public theorem bandLayersMod_noRand : bandLayersMod.NoRand :=
  Module.noRand_of_check fun _ => rfl

public theorem bandLayersMod_glueCycle_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : bandLayersMod.Placed p idx) :
    Meets w p (idx "bandGlueCycle") ((layerGlueCycleSpec w).withCost fun segs _ =>
      110 * (gluePathsToCycle segs).edges.length + 140 * segs.length + 50) := by
  have hcp := layerCopyOff_meets (w := w) (hpl.get (n := "bl.copyOff") (by simp [bandLayersMod]; rfl))
  exact layerGlueCycle_meets (hpl.get (n := "bandGlueCycle") (by simp [bandLayersMod]; rfl)) hcp

public theorem bandLayersMod_traceCycle_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : bandLayersMod.Placed p idx) :
    Meets w p (idx "bandTraceCycle") ((layerTraceCycleSpec w).withCost fun x _ => 320 * x.D.verts.length + 80) := by
  have hlk := rectLookupChord_meets (w := w) (hpl.get (n := "bl.lookupChord") (by simp [bandLayersMod]; rfl))
  exact layerTraceCycle_meets (hpl.get (n := "bandTraceCycle") (by simp [bandLayersMod]; rfl)) hlk

public theorem bandLayersMod_sideMasks_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw : 2 < 2 ^ w) (hpl : bandLayersMod.Placed p idx) :
    Meets w p (idx "bandSideMasks") ((layerSideMasksSpec w).withCost fun x _ => layerSideMasksCost x) := by
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hmc := markCycleFlags_meets hw (hpl.get (n := "bl.markCyc") (by simp [bandLayersMod]; rfl))
  have hrel := traceRelaxFlag_meets hw1 (hpl.get (n := "bl.relaxFlag") (by simp [bandLayersMod]; rfl))
  have hss := traceSideScan_meets hw1 (hpl.get (n := "bl.sideScan") (by simp [bandLayersMod]; rfl)) hrel
  have hms := layerMarkSlice_meets (w := w) (hpl.get (n := "bl.markSlice") (by simp [bandLayersMod]; rfl))
  have hfl := layerMarkFlagLabs_meets (w := w) (hpl.get (n := "bl.markFlagLabs") (by simp [bandLayersMod]; rfl))
  have hsc := layerMarkSideCells_meets (w := w) (hpl.get (n := "bl.markSideCells") (by simp [bandLayersMod]; rfl)) hms
  exact layerSideMasks_meets (hpl.get (n := "bandSideMasks") (by simp [bandLayersMod]; rfl)) hmc hss hfl hsc hms

public theorem bandLayersMod_outMasks_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : bandLayersMod.Placed p idx) :
    Meets w p (idx "bandOutMasks") ((layerOutMasksSpec w).withCost fun x _ => 110 * x.G.n + 130 * x.G.m + 60) :=
  layerOutMasks_meets (hpl.get (n := "bandOutMasks") (by simp [bandLayersMod]; rfl))

public theorem bandLayersMod_opening_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : bandLayersMod.Placed p idx) :
    Meets w p (idx "bandOpening") ((layerBuildOpeningSpec w).withCost fun x _ =>
      55 * (x.2.2.1.length + x.2.2.2.length) + 70) :=
  layerBuildOpening_meets (hpl.get (n := "bandOpening") (by simp [bandLayersMod]; rfl))

public theorem bandLayersMod_cut_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : bandLayersMod.Placed p idx) :
    Meets w p (idx "bandCut") ((layerFindCutSpec w).withCost fun x _ => 80 * x.1.verts.length + 50) :=
  layerFindCut_meets (hpl.get (n := "bandCut") (by simp [bandLayersMod]; rfl))

public theorem bandLayersMod_join_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : bandLayersMod.Placed p idx) :
    Meets w p (idx "bandJoin") ((layerFindJoinSpec w).withCost fun x _ => 80 * x.2.1 + 50) :=
  layerFindJoin_meets (hpl.get (n := "bandJoin") (by simp [bandLayersMod]; rfl))

public theorem bandLayersMod_sel_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : bandLayersMod.Placed p idx) :
    Meets w p (idx "bandSel") ((layerSliceSelSpec w).withCost fun x _ => 50 * x.2 + 40) :=
  layerSliceSel_meets (hpl.get (n := "bandSel") (by simp [bandLayersMod]; rfl))

end MinorDecomp
