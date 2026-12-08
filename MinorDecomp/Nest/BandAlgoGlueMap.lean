/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossDet
public import MinorDecomp.Nest.BandAlgoLayersMain
public import MinorDecomp.Nest.L107ChildPeelLabN
public import WordRAM.Sep.Spec
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Glue procedures of the band programs: the tables of a map

The band programs (`bandLetterCrossRun`, `bandLetterHandleRun`, `bandPlanarPictureRun`) keep a map
as tables in memory. The modules of the pieces read these tables in two forms: with labels as
codes (`tab cap M.labN`, `0` for no label and `v + 1` for the label `v`), or with labels as
numbers (`nodeMapLabTable M`). This file gives the procedures that build the tables that no module
builds. Each one writes the value of a function of `BandAlgoLetterCrossDet.lean` on its inputs, in
time linear in its inputs.

1. `lcUnpackMap`: the tables of `M` with room `cap`, read from `M.encode`.
2. `lcNodeMask`: the mask of the nodes of `M` that `lcIsNodeFn M n` reads (`lcNodeMaskDet`).
3. `lcEdgeCellTab`: the table that `lcEdgeCellFn cells m` reads (`lcEdgeCellTabDet`), from the
   flat list of the edges of the cells. It calls `lcSetSlice`.
4. `lcRelabelLabN`: the label codes of `relabelNodeMap M f`, from those of `M`. The cut of the
   rectangle (`"bandCutRect"`) writes the labels of the rectangle as numbers, which lose the flags
   with no label, so the codes are rebuilt from the codes of the map before the relabelling.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall

/-! ## The functions that the procedures compute -/

@[expose] public section

/-- The mask of the nodes of `M` among `0, …, n - 1`: the list that `lcIsNodeFn M n` reads. -/
def lcNodeMaskDet (M : NodeMap) (n : ℕ) : List ℕ :=
  (List.range M.F).foldl (fun acc z =>
    let c := M.labN z
    if c = 0 then acc else if c - 1 < acc.length then acc.set (c - 1) 1 else acc)
    (List.replicate n 0)

/-- The table of length `m` that `lcEdgeCellFn cells m` reads: entry `e` is the last cell that has
the edge `e`, or `0`. -/
def lcEdgeCellTabDet (cells : List Cell) (m : ℕ) : List ℕ :=
  (List.range cells.length).foldl (fun acc k =>
    (cells.getD k emptyCell).edges.foldl
      (fun a e => if e < a.length then a.set e k else a) acc)
    (List.replicate m 0)

end

public section

theorem lcIsNodeFn_eq_maskDet (M : NodeMap) (n : ℕ) :
    lcIsNodeFn M n = fun v => (lcNodeMaskDet M n).getD v 0 == 1 := rfl

theorem lcEdgeCellFn_eq_tabDet (cells : List Cell) (m : ℕ) :
    lcEdgeCellFn cells m = fun e => (lcEdgeCellTabDet cells m).getD e 0 := rfl

/-- The words of `M.encode`: the number of flags, then `τ₀`, `τ₁`, `τ₂` and the label codes. -/
theorem glueNodeMap_encode_getD (M : NodeMap) {z : ℕ} (hz : z < M.F) :
    M.encode.getD (1 + z) 0 = M.t0N z ∧ M.encode.getD (1 + M.F + z) 0 = M.t1N z ∧
      M.encode.getD (1 + 2 * M.F + z) 0 = M.t2N z ∧
      M.encode.getD (1 + 3 * M.F + z) 0 = M.labN z := by
  have hA : ∀ (f : ℕ → ℕ) (i : ℕ), i < M.F → (tab M.F f)[i]? = some (f i) := by
    intro f i hi; simp [tab, hi]
  rw [nodeMap_encode_eq_tables, mapT0Table_eq_tab, mapT1Table_eq_tab, mapT2Table_eq_tab]
  simp only [nodeMapLabEnc, List.getD_eq_getElem?_getD]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show 1 + z = z + 1 by wr_omega, List.getElem?_cons_succ,
      List.getElem?_append_left (by simp; wr_omega), List.getElem?_append_left (by simp; wr_omega),
      List.getElem?_append_left (by simp; wr_omega), hA _ _ hz]
    rfl
  · rw [show 1 + M.F + z = (M.F + z) + 1 by wr_omega, List.getElem?_cons_succ,
      List.getElem?_append_left (by simp; wr_omega), List.getElem?_append_left (by simp; wr_omega),
      List.getElem?_append_right (by simp), surf_length_tab, show M.F + z - M.F = z by wr_omega,
      hA _ _ hz]
    rfl
  · rw [show 1 + 2 * M.F + z = (M.F + M.F + z) + 1 by wr_omega, List.getElem?_cons_succ,
      List.getElem?_append_left (by simp; wr_omega), List.getElem?_append_right (by simp)]
    simp only [List.length_append, surf_length_tab]
    rw [show M.F + M.F + z - (M.F + M.F) = z by wr_omega, hA _ _ hz]
    rfl
  · rw [show 1 + 3 * M.F + z = (M.F + M.F + M.F + z) + 1 by wr_omega, List.getElem?_cons_succ,
      List.getElem?_append_right (by simp; wr_omega)]
    simp only [List.length_append, surf_length_tab]
    rw [show M.F + M.F + M.F + z - (M.F + M.F + M.F) = z by wr_omega, hA _ _ hz]
    rfl

theorem glueNodeMap_encode_length (M : NodeMap) : M.encode.length = 1 + 4 * M.F := by
  rw [nodeMap_encode_eq_tables]
  simp [mapT0Table, mapT1Table, mapT2Table, nodeMapLabEnc]
  wr_omega

theorem glueNodeMap_encode_getD_zero (M : NodeMap) : M.encode.getD 0 0 = M.F := by
  rw [nodeMap_encode_eq_tables]; rfl

/-- A table of length `cap` whose first `k` words are `f` and whose other words are zero. -/
@[expose] def glueTabPref (cap k : ℕ) (f : ℕ → ℕ) : List ℕ := tab k f ++ List.replicate (cap - k) 0

theorem glueTabPref_length {cap k : ℕ} (f : ℕ → ℕ) (hk : k ≤ cap) :
    (glueTabPref cap k f).length = cap := by
  simp [glueTabPref]; wr_omega

theorem glueTabPref_zero (cap : ℕ) (f : ℕ → ℕ) : glueTabPref cap 0 f = List.replicate cap 0 := by
  simp [glueTabPref, tab]

theorem glueTabPref_set {cap k : ℕ} (f : ℕ → ℕ) (hk : k < cap) :
    (glueTabPref cap k f).set k (f k) = glueTabPref cap (k + 1) f := by
  have h := surf_set_acc (tab k f) (r := cap - k) (by wr_omega) (f k)
  rw [surf_length_tab] at h
  simp only [glueTabPref]
  rw [h, show cap - k - 1 = cap - (k + 1) by wr_omega]
  congr 1
  simp [tab, List.range_succ]

theorem glueTabPref_full {cap F : ℕ} {f : ℕ → ℕ} (hF : F ≤ cap)
    (hzero : ∀ z, F ≤ z → f z = 0) : glueTabPref cap F f = tab cap f :=
  (tab_eq_append_replicate hF hzero).symm

end

/-! ## 1. `lcUnpackMap`: the tables of a map, from its words -/

@[expose] public section

/-- Copy the tables `τ₀`, `τ₁`, `τ₂` and the label codes of the map written at `pEnc`
(`NodeMap.encode`) to `pT0`, `pT1`, `pT2`, `pLb`, and return the number of flags. -/
wram_def lcUnpackMap (pEnc, pT0, pT1, pT2, pLb) {
  F := mem[pEnc + 0]
  for z in 0 .. F {
    a := mem[pEnc + 1 + z]
    mem[pT0 + z] := a
    b := mem[pEnc + 1 + F + z]
    mem[pT1 + z] := b
    c := mem[pEnc + 1 + 2 * F + z]
    mem[pT2 + z] := c
    d := mem[pEnc + 1 + 3 * F + z]
    mem[pLb + z] := d
  }
  return F
}

/-- The input is the map `M` and the room `cap` of the tables, at least `M.F`. The post owns the
tables of `M` with room `cap`. -/
def lcUnpackMapSpec (w : ℕ) : Spec (NodeMap × ℕ) where
  pre := fun (M, cap) args =>
    ⨆ (pEnc : ℕ) (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLb : ℕ),
      ⌜args = [pEnc, pT0, pT1, pT2, pLb] ∧ M.F ≤ cap ∧
        pEnc + M.encode.length < 2 ^ w ∧ pT0 + cap < 2 ^ w ∧ pT1 + cap < 2 ^ w ∧
        pT2 + cap < 2 ^ w ∧ pLb + cap < 2 ^ w ∧ 3 < 2 ^ w⌝ *
      Assn.list pEnc M.encode *
      Assn.free pT0 cap * Assn.free pT1 cap * Assn.free pT2 cap * Assn.free pLb cap
  post := fun (M, cap) args ret =>
    ⨆ (pEnc : ℕ) (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLb : ℕ),
      ⌜args = [pEnc, pT0, pT1, pT2, pLb] ∧ ret = M.F⌝ *
      Assn.list pEnc M.encode *
      Assn.list pT0 (tab cap M.t0N) * Assn.list pT1 (tab cap M.t1N) *
      Assn.list pT2 (tab cap M.t2N) * Assn.list pLb (tab cap M.labN)

/-- Cost of `lcUnpackMap`: `O(M.F + 1)`. -/
def lcUnpackMapCost (F : ℕ) : ℕ := 150 * F + 40

end

set_option maxHeartbeats 800000 in
public theorem lcUnpackMap_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some lcUnpackMap) :
    Meets w p fn ((lcUnpackMapSpec w).withCost fun x _ => lcUnpackMapCost x.1.F) := by
  sep_enter ⟨M, cap⟩ with hcap hpE hp0 hp1 hp2 hpL hw3
  have hlen := glueNodeMap_encode_length M
  have hF0 : M.encode[0]'(by wr_omega) = M.F := by
    rw [← List.getD_eq_getElem _ 0]; exact glueNodeMap_encode_getD_zero M
  sep_apply (show Assn.free pT0 cap = Assn.list pT0 (glueTabPref cap 0 M.t0N) by
    rw [glueTabPref_zero]; rfl)
  sep_apply (show Assn.free pT1 cap = Assn.list pT1 (glueTabPref cap 0 M.t1N) by
    rw [glueTabPref_zero]; rfl)
  sep_apply (show Assn.free pT2 cap = Assn.list pT2 (glueTabPref cap 0 M.t2N) by
    rw [glueTabPref_zero]; rfl)
  sep_apply (show Assn.free pLb cap = Assn.list pLb (glueTabPref cap 0 M.labN) by
    rw [glueTabPref_zero]; rfl)
  sep_step; rw [hF0] at hF; subst hF
  sep_for (fun z (st : ℕ × ℕ × ℕ × ℕ) =>
    ⟨[pEnc, pT0, pT1, pT2, pLb, M.F, z, st.1, st.2.1, st.2.2.1, st.2.2.2],
     z ≤ M.F, 120 * (M.F - z) + 4,
     [Assn.list pEnc M.encode,
      Assn.list pT0 (glueTabPref cap z M.t0N), Assn.list pT1 (glueTabPref cap z M.t1N),
      Assn.list pT2 (glueTabPref cap z M.t2N), Assn.list pLb (glueTabPref cap z M.labN)]⟩)
    with ⟨a0, b0, c0, d0⟩
  · have hz : z < M.F := by wr_omega
    have hzc : z < cap := by wr_omega
    obtain ⟨g0, g1, g2, g3⟩ := glueNodeMap_encode_getD M hz
    have hl0 := glueTabPref_length M.t0N (le_of_lt hzc)
    have hl1 := glueTabPref_length M.t1N (le_of_lt hzc)
    have hl2 := glueTabPref_length M.t2N (le_of_lt hzc)
    have hl3 := glueTabPref_length M.labN (le_of_lt hzc)
    sep_step
    have ha' : a = M.t0N z := by
      rw [ha, ← g0]; exact (List.getD_eq_getElem _ _ (by wr_omega)).symm.trans (by congr 1; wr_omega)
    subst ha'
    sep_step; rw [glueTabPref_set M.t0N hzc]
    sep_step
    have hb' : b = M.t1N z := by
      rw [hb, ← g1]; exact (List.getD_eq_getElem _ _ (by wr_omega)).symm.trans (by congr 1; wr_omega)
    subst hb'
    sep_step; rw [glueTabPref_set M.t1N hzc]
    sep_step
    have hc' : c = M.t2N z := by
      rw [hc, ← g2]; exact (List.getD_eq_getElem _ _ (by wr_omega)).symm.trans (by congr 1; wr_omega)
    subst hc'
    sep_step; rw [glueTabPref_set M.t2N hzc]
    sep_step
    have hd' : d = M.labN z := by
      rw [hd, ← g3]; exact (List.getD_eq_getElem _ _ (by wr_omega)).symm.trans (by congr 1; wr_omega)
    subst hd'
    sep_step; rw [glueTabPref_set M.labN hzc]
  · rw [glueTabPref_full hcap (fun _ hz => surf_t0N_of_le M.toMap hz),
      glueTabPref_full hcap (fun _ hz => surf_t1N_of_le M.toMap hz),
      glueTabPref_full hcap (fun _ hz => surf_t2N_of_le M.toMap hz),
      glueTabPref_full hcap (fun _ hz => surf_labN_of_le M hz)]
    sep_run
  · dsimp only [lcUnpackMapCost]; wr_omega

/-! ## 2. `lcNodeMask`: the mask of the nodes of a map -/

@[expose] public section

/-- Mark with `1` each node `c - 1 < n` whose code `c` is the label code of one of the `F` flags
at `pLb`, in the zero list at `pNode`. -/
wram_def lcNodeMask (pLb, F, n, pNode) {
  for z in 0 .. F {
    c := mem[pLb + z]
    if c == 0 {
      nop := 0
    } else {
      u := c - 1
      if u < n {
        mem[pNode + u] := 1
      }
    }
  }
  return 0
}

/-- The input is the map `M`, the room `cap` of its label table, and the number `n` of vertices.
The post owns `lcNodeMaskDet M n`. -/
def lcNodeMaskSpec (w : ℕ) : Spec (NodeMap × ℕ × ℕ) where
  pre := fun (M, cap, n) args =>
    ⨆ (pLb : ℕ) (pNode : ℕ),
      ⌜args = [pLb, M.F, n, pNode] ∧ M.F ≤ cap ∧
        pLb + cap < 2 ^ w ∧ pNode + n < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list pLb (tab cap M.labN) * Assn.free pNode n
  post := fun (M, cap, n) args ret =>
    ⨆ (pLb : ℕ) (pNode : ℕ),
      ⌜args = [pLb, M.F, n, pNode] ∧ ret = 0⌝ *
      Assn.list pLb (tab cap M.labN) * Assn.list pNode (lcNodeMaskDet M n)

/-- Cost of `lcNodeMask`: `O(M.F + 1)`. -/
def lcNodeMaskCost (F : ℕ) : ℕ := 60 * F + 20

end

/-- The mask after the first `k` flags. -/
private def nodeMaskPref (M : NodeMap) (n k : ℕ) : List ℕ :=
  (List.range k).foldl (fun acc z =>
    let c := M.labN z
    if c = 0 then acc else if c - 1 < acc.length then acc.set (c - 1) 1 else acc)
    (List.replicate n 0)

private theorem nodeMaskPref_length (M : NodeMap) (n k : ℕ) :
    (nodeMaskPref M n k).length = n := by
  induction k with
  | zero => simp [nodeMaskPref]
  | succ k ih =>
    simp only [nodeMaskPref, List.range_succ, List.foldl_append, List.foldl_cons,
      List.foldl_nil] at ih ⊢
    split_ifs <;> simp [ih]

private theorem nodeMaskPref_succ (M : NodeMap) (n k : ℕ) :
    nodeMaskPref M n (k + 1) =
      if M.labN k = 0 then nodeMaskPref M n k
      else if M.labN k - 1 < n then (nodeMaskPref M n k).set (M.labN k - 1) 1
      else nodeMaskPref M n k := by
  conv_lhs => simp only [nodeMaskPref, List.range_succ, List.foldl_append, List.foldl_cons,
    List.foldl_nil]
  change (if M.labN k = 0 then nodeMaskPref M n k
      else if M.labN k - 1 < (nodeMaskPref M n k).length then
        (nodeMaskPref M n k).set (M.labN k - 1) 1
      else nodeMaskPref M n k) = _
  rw [nodeMaskPref_length]

set_option maxHeartbeats 400000 in
public theorem lcNodeMask_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some lcNodeMask) :
    Meets w p fn ((lcNodeMaskSpec w).withCost fun x _ => lcNodeMaskCost x.1.F) := by
  sep_enter ⟨M, cap, n⟩ with hcap hpL hpN hw2
  sep_apply (show Assn.free pNode n = Assn.list pNode (nodeMaskPref M n 0) by rfl)
  sep_for (fun z (st : ℕ × ℕ × ℕ) =>
    ⟨[pLb, M.F, n, pNode, z, st.1, st.2.1, st.2.2],
     z ≤ M.F, 50 * (M.F - z) + 2,
     [Assn.list pLb (tab cap M.labN), Assn.list pNode (nodeMaskPref M n z)]⟩)
    with ⟨c0, nop0, u0⟩
  · have hz : z < M.F := by wr_omega
    have hmL := nodeMaskPref_length M n z
    have hg : (tab cap M.labN)[z]'(by simp; wr_omega) = M.labN z := by simp
    sep_step; rw [hg] at hc; subst hc
    sep_step
    · rw [nodeMaskPref_succ, ite_eq_left hcond]
      sep_run
    · sep_step
      subst hu
      sep_step
      · rw [nodeMaskPref_succ, ite_eq_right hcond, ite_eq_left hcond_1]
        sep_run
      · rw [nodeMaskPref_succ, ite_eq_right hcond, ite_eq_right (by wr_omega)]
        sep_run
  · sep_run
  · dsimp only [lcNodeMaskCost]; wr_omega

/-! ## 3. `lcEdgeCellTab`: the cell of each edge -/

@[expose] public section

/-- Write `val` at each entry `x < maskLen` of `arr[off .. off + len)` in `mask`. -/
wram_def lcSetSlice (arrPtr, off, len, maskPtr, maskLen, val) {
  for i in 0 .. len {
    x := mem[arrPtr + off + i]
    if x < maskLen {
      mem[maskPtr + x] := val
    }
  }
  return 0
}

/-- The fold of `lcSetSlice`: set the entries of `xs` that are below the length to `val`. -/
def lcSetFold (xs : List ℕ) (val : ℕ) (mask0 : List ℕ) : List ℕ :=
  xs.foldl (fun a v => if v < a.length then a.set v val else a) mask0

def lcSetSliceSpec (w : ℕ) : Spec (List ℕ × ℕ × ℕ × List ℕ × ℕ) where
  pre := fun (arr, off, len, mask0, val) args =>
    ⨆ (arrPtr : ℕ) (maskPtr : ℕ),
      ⌜args = [arrPtr, off, len, maskPtr, mask0.length, val] ∧
        off + len ≤ arr.length ∧
        arrPtr + arr.length < 2 ^ w ∧ maskPtr + mask0.length < 2 ^ w ∧ val < 2 ^ w ∧
        2 < 2 ^ w⌝ *
      Assn.list arrPtr arr * Assn.list maskPtr mask0
  post := fun (arr, off, len, mask0, val) args ret =>
    ⨆ (arrPtr : ℕ) (maskPtr : ℕ),
      ⌜args = [arrPtr, off, len, maskPtr, mask0.length, val] ∧ ret = 0⌝ *
      Assn.list arrPtr arr *
      Assn.list maskPtr (lcSetFold ((arr.drop off).take len) val mask0)

/-- Write, for each cell `k` in turn, `k` at each edge of cell `k` (given by the flat list of the
edges of the cells and its offsets) in the zero list of length `maskLen` at `maskPtr`. -/
wram_def lcEdgeCellTab (setSlice : ℕ) (flatPtr, offsPtr, nCells, maskPtr, maskLen) {
  for k in 0 .. nCells {
    lo := mem[offsPtr + k]
    hi := mem[offsPtr + k + 1]
    r := setSlice(flatPtr, lo, hi - lo, maskPtr, maskLen, k)
  }
  return 0
}

/-- The input is the list of cells and the number `m` of edges. The post owns
`lcEdgeCellTabDet cells m`. -/
def lcEdgeCellTabSpec (w : ℕ) : Spec (List Cell × ℕ) where
  pre := fun (cells, m) args =>
    let xss := cells.map Cell.edges
    ⨆ (flatPtr : ℕ) (offsPtr : ℕ) (maskPtr : ℕ),
      ⌜args = [flatPtr, offsPtr, cells.length, maskPtr, m] ∧
        flatPtr + xss.flatten.length < 2 ^ w ∧ offsPtr + cells.length + 1 < 2 ^ w ∧
        maskPtr + m < 2 ^ w ∧ cells.length < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list flatPtr xss.flatten * Assn.list offsPtr (csrListOffs xss) * Assn.free maskPtr m
  post := fun (cells, m) args ret =>
    let xss := cells.map Cell.edges
    ⨆ (flatPtr : ℕ) (offsPtr : ℕ) (maskPtr : ℕ),
      ⌜args = [flatPtr, offsPtr, cells.length, maskPtr, m] ∧ ret = 0⌝ *
      Assn.list flatPtr xss.flatten * Assn.list offsPtr (csrListOffs xss) *
      Assn.list maskPtr (lcEdgeCellTabDet cells m)

/-- Cost of `lcEdgeCellTab`: `O(Σ |edges| + |cells| + 1)`. -/
def lcEdgeCellTabCost (tot nCells : ℕ) : ℕ := 70 * tot + 130 * nCells + 30

end

public theorem lcSetFold_length (xs : List ℕ) (val : ℕ) (mask0 : List ℕ) :
    (lcSetFold xs val mask0).length = mask0.length := by
  induction xs generalizing mask0 with
  | nil => rfl
  | cons x rest ih =>
    simp only [lcSetFold, List.foldl_cons] at ih ⊢
    rw [ih]; split_ifs <;> simp

public theorem lcSetSlice_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some lcSetSlice) :
    Meets w p fn ((lcSetSliceSpec w).withCost fun x _ => 55 * x.2.2.1 + 30) := by
  sep_enter ⟨arr, off, len, mask0, val⟩ with hlen haW hmW hvW hw2
  let acc (i : ℕ) : List ℕ := lcSetFold ((arr.drop off).take i) val mask0
  sep_apply (show Assn.list maskPtr mask0 = Assn.list maskPtr (acc 0) by rfl)
  sep_for (fun i (st : ℕ) =>
    ⟨[arrPtr, off, len, maskPtr, mask0.length, val, i, st], i ≤ len, 40 * (len - i) + 10,
     [Assn.list arrPtr arr, Assn.list maskPtr (acc i)]⟩) with x0
  · have hi : i < len := by wr_omega
    have haccL : (acc i).length = mask0.length := lcSetFold_length _ _ _
    have hstep : acc (i + 1) =
        if arr[off + i]'(by wr_omega) < (acc i).length then
          (acc i).set (arr[off + i]'(by wr_omega)) val else acc i := by
      dsimp only [acc, lcSetFold]
      have htk : (arr.drop off).take (i + 1) = (arr.drop off).take i ++ [arr[off + i]'(by wr_omega)] := by
        rw [List.take_succ_eq_append_getElem (by simp; wr_omega), List.getElem_drop]
      rw [htk, List.foldl_append, List.foldl_cons, List.foldl_nil]; rfl
    sep_step
    by_cases hlt : arr[off + i]'(by wr_omega) < mask0.length
    · have hstep' : acc (i + 1) = (acc i).set (arr[off + i]'(by wr_omega)) val := by
        rw [hstep, haccL, ite_eq_left hlt]
      sep_run
    · have hstep' : acc (i + 1) = acc i := by
        rw [hstep, haccL, ite_eq_right hlt]
      sep_run
  · sep_run

/-- The table after the first `k` cells. -/
private def edgeCellPref (cells : List Cell) (m k : ℕ) : List ℕ :=
  (List.range k).foldl (fun acc j =>
    (cells.getD j emptyCell).edges.foldl
      (fun a e => if e < a.length then a.set e j else a) acc)
    (List.replicate m 0)

private theorem edgeCellPref_succ (cells : List Cell) (m k : ℕ) :
    edgeCellPref cells m (k + 1) =
      lcSetFold (cells.getD k emptyCell).edges k (edgeCellPref cells m k) := by
  simp only [edgeCellPref, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl

private theorem edgeCellPref_length (cells : List Cell) (m k : ℕ) :
    (edgeCellPref cells m k).length = m := by
  induction k with
  | zero => simp [edgeCellPref]
  | succ k ih => rw [edgeCellPref_succ, lcSetFold_length, ih]

set_option maxHeartbeats 800000 in
public theorem lcEdgeCellTab_meets {w : ℕ} {p : Program} {fn setSlice : ℕ}
    (hp : p.procs[fn]? = some (lcEdgeCellTab setSlice))
    (hss : Meets w p setSlice ((lcSetSliceSpec w).withCost fun x _ => 55 * x.2.2.1 + 30)) :
    Meets w p fn ((lcEdgeCellTabSpec w).withCost fun x _ =>
      lcEdgeCellTabCost (x.1.map Cell.edges).flatten.length x.1.length) := by
  sep_enter ⟨cells, m⟩ with hflW hofW hmW hnW hw2
  dsimp only [lcEdgeCellTabCost]
  wr_set xss := cells.map Cell.edges with hxss
  have hxL : xss.length = cells.length := by simp [xss]
  let tot := xss.flatten.length
  let prefLen (k : ℕ) : ℕ := (xss.take k).flatten.length
  have hprefLe : ∀ k, prefLen k ≤ tot := fun k => by
    have hsp : xss.flatten = (xss.take k).flatten ++ (xss.drop k).flatten := by
      rw [← List.flatten_append, List.take_append_drop]
    have := congrArg List.length hsp; simp only [List.length_append] at this; dsimp [prefLen, tot]; wr_omega
  sep_apply (show Assn.free maskPtr m = Assn.list maskPtr (edgeCellPref cells m 0) by rfl)
  sep_for (fun k (st : ℕ × ℕ × ℕ) =>
    ⟨[flatPtr, offsPtr, cells.length, maskPtr, m, k, st.1, st.2.1, st.2.2],
     k ≤ cells.length,
     70 * (tot - prefLen k) + 120 * (cells.length - k) + 12,
     [Assn.list flatPtr xss.flatten, Assn.list offsPtr (csrListOffs xss),
      Assn.list maskPtr (edgeCellPref cells m k)]⟩)
    with ⟨lo0, hi0, r0⟩
  · have hk : k < cells.length := by wr_omega
    have hkx : k < xss.length := by wr_omega
    have hofLen : (csrListOffs xss).length = cells.length + 1 := by simp [csrListOffs, hxL]
    have hmaskL := edgeCellPref_length cells m k
    have hpref_next : prefLen (k + 1) = prefLen k + (xss[k]'hkx).length := by
      dsimp only [prefLen]
      rw [List.take_succ_eq_append_getElem hkx, List.flatten_append, List.flatten_cons,
        List.flatten_nil, List.append_nil, List.length_append]
    have hpref_le1 : prefLen (k + 1) ≤ tot := hprefLe (k + 1)
    have hxk : xss[k]'hkx = (cells.getD k emptyCell).edges := by
      simp [xss, List.getElem?_eq_getElem hk]
    have hlo_g : (csrListOffs xss)[k]'(by wr_omega) = prefLen k := by
      simp only [csrListOffs, List.getElem_ofFn]; rfl
    have hhi_g : (csrListOffs xss)[k + 1]'(by wr_omega) = prefLen (k + 1) := by
      simp only [csrListOffs, List.getElem_ofFn]; rfl
    have hslice : (xss.flatten.drop (prefLen k)).take (xss[k]'hkx).length = xss[k]'hkx := by
      have hsp : xss.flatten = (xss.take k).flatten ++ ((xss[k]'hkx) ++ (xss.drop (k + 1)).flatten) := by
        rw [← List.flatten_cons, ← List.drop_eq_getElem_cons hkx, ← List.flatten_append,
          List.take_append_drop]
      rw [hsp]; dsimp only [prefLen]
      rw [List.drop_left, List.take_append_of_le_length le_rfl, List.take_length]
    sep_step; obtain rfl : lo = prefLen k := hlo_1.trans hlo_g
    sep_step; obtain rfl : hi = prefLen (k + 1) := hhi_1.trans hhi_g
    have hdiff : prefLen (k + 1) - prefLen k = (xss[k]'hkx).length := by wr_omega
    sep_step from (xss.flatten, prefLen k, (xss[k]'hkx).length, edgeCellPref cells m k, k)
    rw [hslice, hxk, ← edgeCellPref_succ]
  · have hprefFin : prefLen cells.length ≤ tot := hprefLe cells.length
    sep_run

/-! ## 4. `lcRelabelLabN`: the label codes of a relabelled map -/

@[expose] public section

/-- Write the label codes of `relabelNodeMap M f` from the label codes of `M` at `pLb` and the
table `f` at `pEmbV`: the code `0` stays `0`, and the code `c + 1` becomes `f c + 1`. -/
wram_def lcRelabelLabN (pLb, F, pEmbV, pOut) {
  for z in 0 .. F {
    c := mem[pLb + z]
    if c == 0 {
      mem[pOut + z] := 0
    } else {
      u := c - 1
      v := mem[pEmbV + u]
      mem[pOut + z] := v + 1
    }
  }
  return 0
}

/-- The input is the map `M`, the room `cap` of its label table and the table `embV`. The post
owns the label codes of `relabelNodeMap M fun u => embV.getD u 0`, with room `cap`. -/
def lcRelabelLabNSpec (w : ℕ) : Spec (NodeMap × ℕ × List ℕ) where
  pre := fun (M, cap, embV) args =>
    ⨆ (pLb : ℕ) (pEmbV : ℕ) (pOut : ℕ),
      ⌜args = [pLb, M.F, pEmbV, pOut] ∧ M.F ≤ cap ∧
        (∀ z : Fin M.F, ∀ u, M.lab z = some u → u < embV.length ∧ embV.getD u 0 + 1 < 2 ^ w) ∧
        pLb + cap < 2 ^ w ∧ pEmbV + embV.length < 2 ^ w ∧ pOut + cap < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list pLb (tab cap M.labN) * Assn.list pEmbV embV * Assn.free pOut cap
  post := fun (M, cap, embV) args ret =>
    ⨆ (pLb : ℕ) (pEmbV : ℕ) (pOut : ℕ),
      ⌜args = [pLb, M.F, pEmbV, pOut] ∧ ret = 0⌝ *
      Assn.list pLb (tab cap M.labN) * Assn.list pEmbV embV *
      Assn.list pOut (tab cap (relabelNodeMap M fun u => embV.getD u 0).labN)

/-- Cost of `lcRelabelLabN`: `O(M.F + 1)`. -/
def lcRelabelLabNCost (F : ℕ) : ℕ := 70 * F + 20

end

set_option maxHeartbeats 400000 in
public theorem lcRelabelLabN_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some lcRelabelLabN) :
    Meets w p fn ((lcRelabelLabNSpec w).withCost fun x _ => lcRelabelLabNCost x.1.F) := by
  sep_enter ⟨M, cap, embV⟩ with hcap hemb hpL hpE hpO hw2
  wr_set M' := relabelNodeMap M fun u => embV.getD u 0 with hM'
  have hF' : M'.F = M.F := rfl
  sep_apply (show Assn.free pOut cap = Assn.list pOut (glueTabPref cap 0 M'.labN) by
    rw [glueTabPref_zero]; rfl)
  sep_for (fun z (st : ℕ × ℕ × ℕ) =>
    ⟨[pLb, M.F, pEmbV, pOut, z, st.1, st.2.1, st.2.2],
     z ≤ M.F, 60 * (M.F - z) + 2,
     [Assn.list pLb (tab cap M.labN), Assn.list pEmbV embV,
      Assn.list pOut (glueTabPref cap z M'.labN)]⟩)
    with ⟨c0, u0, v0⟩
  · have hz : z < M.F := by wr_omega
    have hzc : z < cap := by wr_omega
    have hoL := glueTabPref_length M'.labN (le_of_lt hzc)
    have hg : (tab cap M.labN)[z]'(by simp; wr_omega) = M.labN z := by simp
    have hlab' : M'.labN z = labCode ((M.lab ⟨z, hz⟩).map fun u => embV.getD u 0) := by
      rw [hM']; simp [relabelNodeMap, NodeMap.labN, hz]
    have hl : labCode (M.lab ⟨z, hz⟩) = M.labN z := by simp [NodeMap.labN, hz]
    sep_step; rw [hg] at hc; subst hc
    sep_step
    · have h0 : M'.labN z = 0 := by
        rw [hlab']; rw [← hl] at hcond
        cases h : M.lab ⟨z, hz⟩ with
        | none => rfl
        | some a => rw [h] at hcond; exact absurd hcond (by simp [labCode])
      have hset0 : (glueTabPref cap z M'.labN).set z 0 = glueTabPref cap (z + 1) M'.labN := by
        rw [← glueTabPref_set M'.labN hzc, h0]
      sep_step
    · obtain ⟨a, ha1⟩ : ∃ a, M.lab ⟨z, hz⟩ = some a := by
        rw [← hl] at hcond
        cases h : M.lab ⟨z, hz⟩ with
        | none => rw [h] at hcond; exact absurd rfl hcond
        | some a => exact ⟨a, rfl⟩
      have hcu : M.labN z = a + 1 := by rw [← hl, ha1]; rfl
      obtain ⟨hal, haw⟩ := hemb ⟨z, hz⟩ a ha1
      have h1 : M'.labN z = embV.getD a 0 + 1 := by rw [hlab', ha1]; rfl
      sep_step
      subst hu
      sep_step
      have hv' : v = embV.getD a 0 := by
        rw [hv]
        exact (List.getD_eq_getElem _ _ (by wr_omega)).symm.trans (by congr 1; wr_omega)
      subst hv'
      have hset1 : (glueTabPref cap z M'.labN).set z (embV.getD a 0 + 1) =
          glueTabPref cap (z + 1) M'.labN := by
        rw [← glueTabPref_set M'.labN hzc, h1]
      sep_step
  · rw [glueTabPref_full hcap (fun _ hz => surf_labN_of_le M' hz)]
    sep_run
  · dsimp only [lcRelabelLabNCost]; wr_omega

end MinorDecomp
