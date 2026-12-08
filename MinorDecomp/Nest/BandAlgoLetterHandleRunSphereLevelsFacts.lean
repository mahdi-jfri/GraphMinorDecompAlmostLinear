/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereLevelSpecs
public import MinorDecomp.Nest.BandAlgoPlanarRunSpheresDefs
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d): facts for the level loop (`lhRunSphereLevels`)

The loop of `lhRunSphereLevels` writes, at level `i`, the cycle `D_i`, the trace `Γ_i` and four
masks into tables that grow by one entry per level. This file gives the words these tables hold
after the first `i` levels, and the list and block lemmas the proof of `lhRunSphereLevels_meets`
uses to grow them by one level.

At the end of the loop the tables are the kept output of the spec. The words that are not kept
(the unused tails, the offset tables of the paths and the scratch) form `lhRunSphLvPadAssn`, and
`lhRunSphLv_keep_pad_le` shows that the kept tables and these words fill the space of the
procedure.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-! ## The tables after `i` levels -/

/-- Number of vertices of the first `i` level cycles. -/
def lhRunSphLvSD (x : LhRunSphLevelsInput) (i : ℕ) : ℕ :=
  ((List.range i).map fun j => (lhRunSphLevelsDAt x j).verts.length).sum

/-- Number of entries of the first `i` traces. -/
def lhRunSphLvSG (x : LhRunSphLevelsInput) (i : ℕ) : ℕ :=
  ((List.range i).map fun j => (lhRunSphTraceRaw (lhRunSphLevelsTrIn x j)).length).sum

/-- The trace `Γ_j` of level `j`. -/
def lhRunSphLvGam (x : LhRunSphLevelsInput) (j : ℕ) : List ℕ :=
  lhRunSphTraceRaw (lhRunSphLevelsTrIn x j)

/-- The flat table of the vertices of the first `i` level cycles. -/
def lhRunSphLvDV (x : LhRunSphLevelsInput) (i : ℕ) : List ℕ :=
  ((List.range i).map fun j => (lhRunSphLevelsDAt x j).verts).flatten

/-- The flat table of the edges of the first `i` level cycles. -/
def lhRunSphLvDE (x : LhRunSphLevelsInput) (i : ℕ) : List ℕ :=
  ((List.range i).map fun j => (lhRunSphLevelsDAt x j).edges).flatten

/-- The flat table of the first `i` traces. -/
def lhRunSphLvGF (x : LhRunSphLevelsInput) (i : ℕ) : List ℕ :=
  ((List.range i).map (lhRunSphLvGam x)).flatten

/-- The words at the slot of the top core-vertex mask: zero until the top level is done. -/
noncomputable def lhRunSphLvCVT (x : LhRunSphLevelsInput) (i : ℕ) : List ℕ :=
  if i = 3 * x.n + 2 then lhRunSphLevelsCoreVTop x else List.replicate x.N 0

/-- The flat table of the inside-vertex masks of the first `i` levels. -/
noncomputable def lhRunSphLvInVT (x : LhRunSphLevelsInput) (i : ℕ) : List ℕ :=
  ((List.range i).map fun j => (lhRunSphLevelsMasksAt x j).1).flatten

/-- The flat table of the inside-edge masks of the first `i` levels. -/
noncomputable def lhRunSphLvInET (x : LhRunSphLevelsInput) (i : ℕ) : List ℕ :=
  ((List.range i).map fun j => (lhRunSphLevelsMasksAt x j).2.1).flatten

/-- The flat table of the core-edge masks of the first `i` levels. -/
noncomputable def lhRunSphLvCET (x : LhRunSphLevelsInput) (i : ℕ) : List ℕ :=
  ((List.range i).map fun j => (lhRunSphLevelsMasksAt x j).2.2.2).flatten

/-- The input tables of `lhRunSphereLevels` other than the two path lists. -/
def lhRunSphLvInRest (x : LhRunSphLevelsInput) : Assn :=
  Assn.list x.pt.pCyl (encParts x.cylPs) *
  Assn.list x.pt.pSel0 x.sel0 * Assn.list x.pt.pSel1 x.sel1 * Assn.list x.pt.pB0 x.b0 *
  Assn.list x.pt.pSphT0 (mapT0Table x.A_sph.toMap) *
  Assn.list x.pt.pSphT1 (mapT1Table x.A_sph.toMap) *
  Assn.list x.pt.pSphT2 (mapT2Table x.A_sph.toMap) *
  Assn.list x.pt.pSphLb (nodeMapLabEnc x.A_sph) *
  Assn.list x.pt.pSphIsNode (lcNodeMaskDet x.A_sph x.N) *
  Assn.list x.pt.pSphEdgeCell (lcEdgeCellTabDet x.cells x.M) *
  Assn.list x.pt.pSCVF (x.cells.map Cell.verts).flatten *
  Assn.list x.pt.pSCVO (csrListOffs (x.cells.map Cell.verts)) *
  Assn.list x.pt.pSCEF (x.cells.map Cell.edges).flatten *
  Assn.list x.pt.pSCEO (csrListOffs (x.cells.map Cell.edges)) *
  Assn.list x.pt.pSCFA x.faceAs * Assn.list x.pt.pSCCh x.chordTab

/-- The words not kept by `lhRunSphereLevels`: the unused tails of the flat tables of the cycles
and traces and of the two top copies, the offset tables of the paths, the core-vertex masks of
the lower levels, the two step words and the scratch of all levels. -/
def lhRunSphLvPadAssn (x : LhRunSphLevelsInput) (hp : ℕ) : Assn :=
  let nLv := 3 * x.n + 2
  let capDFlat := nLv * x.capD
  let top := 3 * x.n + 1
  let pt := lhRunSphLevelsOutPtrs x hp
  let sD := lhRunSphLvSD x nLv
  let sG := lhRunSphLvSG x nLv
  let lDT := (lhRunSphLevelsDAt x top).verts.length
  let lGT := (lhRunSphLvGam x top).length
  let pTx0 := pt.pDTopV + x.capD
  let perScr := lhRunSphLevelStepScratch x.capRayBuf x.capRailBuf x.capMid
    x.capD x.capCi x.N x.A_sph.F
  Assn.free (pt.pDVFlat + sD) (capDFlat - sD) * Assn.free (pt.pDEFlat + sD) (capDFlat - sD) *
  Assn.free (pt.pGamFlat + sG) (capDFlat - sG) *
  Assn.free (pt.pGamTop + lGT) (x.capD - lGT) * Assn.free (pt.pDTopV + lDT) (x.capD - lDT) *
  Assn.list pTx0 (lhRunTxOffsList x.rails0) *
  Assn.list (pTx0 + 8 * x.n) (lhRunTxOffsList x.rails1) *
  Assn.block (pTx0 + 8 * x.n + 8 * x.n) (nLv * x.N) *
  Assn.block (pTx0 + 8 * x.n + 8 * x.n + nLv * x.N) 2 *
  Assn.block (pTx0 + 8 * x.n + 8 * x.n + nLv * x.N + 2) (nLv * perScr)

/-! ## Lists -/

/-- Writing entry `i` of a table whose first `i` entries are filled fills `i + 1` entries. -/
theorem lhRunSphLv_set_prefix (g : ℕ → ℕ) {i n : ℕ} (hi : i < n) :
    ((List.range i).map g ++ List.replicate (n - i) 0).set i (g i) =
    (List.range (i + 1)).map g ++ List.replicate (n - (i + 1)) 0 := by
  apply List.ext_getElem (by simp; wr_omega)
  intro k h1 h2
  by_cases hki : k = i
  · subst hki
    rw [List.getElem_set_self, List.getElem_append_left (by simp), List.getElem_map,
      List.getElem_range]
  · rw [List.getElem_set_ne (Ne.symm hki)]
    by_cases hlt : k < i
    · rw [List.getElem_append_left (by simp; wr_omega), List.getElem_append_left (by simp; wr_omega)]
      simp
    · rw [List.getElem_append_right (by simp; wr_omega), List.getElem_append_right (by simp; wr_omega)]
      simp

/-- A table of `i` entries of length `c` each has `i * c` words. -/
theorem lhRunSphLv_flatten_len (f : ℕ → List ℕ) (c : ℕ) (h : ∀ j, (f j).length = c) (i : ℕ) :
    ((List.range i).map f).flatten.length = i * c := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, List.length_append, ih]
    simp [h, Nat.succ_mul]

/-- One more entry of a flat table. -/
theorem lhRunSphLv_flatten_succ {α : Type} (f : ℕ → List α) (i : ℕ) :
    ((List.range (i + 1)).map f).flatten = ((List.range i).map f).flatten ++ f i := by
  simp [List.range_succ]

/-- One more summand. -/
theorem lhRunSphLv_sum_succ (f : ℕ → ℕ) (i : ℕ) :
    ((List.range (i + 1)).map f).sum = ((List.range i).map f).sum + f i := by
  simp [List.range_succ]

/-- A sum of `i` terms, each at most `c`, is at most `i * c`. -/
theorem lhRunSphLv_sum_le (f : ℕ → ℕ) (c : ℕ) {i : ℕ} (h : ∀ j < i, f j ≤ c) :
    ((List.range i).map f).sum ≤ i * c := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [lhRunSphLv_sum_succ, Nat.succ_mul]
    have := ih fun j hj => h j (by wr_omega)
    have := h i (by wr_omega)
    wr_omega

/-- The offsets table of a flat table, written as a map over `range`. -/
theorem lhRunSphLv_csr_eq (xss : List (List ℕ)) :
    csrListOffs xss = (List.range (xss.length + 1)).map fun k => (xss.take k).flatten.length := by
  apply List.ext_getElem (by simp [csrListOffs])
  intro k h1 h2
  simp only [csrListOffs, List.getElem_ofFn, List.getElem_map, List.getElem_range]

/-- The level cycles, as a map over `range`, taken up to level `i`. -/
theorem lhRunSphLv_Ds_take (x : LhRunSphLevelsInput) {i : ℕ} (hi : i ≤ 3 * x.n + 2) :
    (lhRunSphLevelsDs x).take i = (List.range i).map (lhRunSphLevelsDAt x) := by
  rw [lhRunSphLevelsDs, ← List.map_take, List.take_range, Nat.min_eq_left hi]

/-- The traces, as a map over `range`, taken up to level `i`. -/
theorem lhRunSphLv_Gams_take (x : LhRunSphLevelsInput) {i : ℕ} (hi : i ≤ 3 * x.n + 2) :
    (lhRunSphLevelsGams x).take i = (List.range i).map (lhRunSphLvGam x) := by
  rw [lhRunSphLevelsGams, ← List.map_take, List.take_range, Nat.min_eq_left hi]; rfl

/-- The offset of level `i` in the flat table of the cycles, as the spec writes it. -/
theorem lhRunSphLv_offD_eq (x : LhRunSphLevelsInput) {i : ℕ} (hi : i ≤ 3 * x.n + 2) :
    (((lhRunSphLevelsDs x).take i).map fun D => D.verts.length).sum = lhRunSphLvSD x i := by
  rw [lhRunSphLv_Ds_take x hi, List.map_map]; rfl

/-- The offset of level `i` in the flat table of the traces, as the spec writes it. -/
theorem lhRunSphLv_offG_eq (x : LhRunSphLevelsInput) {i : ℕ} (hi : i ≤ 3 * x.n + 2) :
    (((lhRunSphLevelsGams x).take i).map List.length).sum = lhRunSphLvSG x i := by
  rw [lhRunSphLv_Gams_take x hi, List.map_map]
  simp only [lhRunSphLvSG, lhRunSphLvGam, Function.comp_def]

/-- The four masks of a level have lengths `N`, `M`, `N`, `M`. -/
theorem lhRunSphLv_masks_len (x : LhRunSphLevelsInput) (j : ℕ) :
    (lhRunSphLevelsMasksAt x j).1.length = x.N ∧ (lhRunSphLevelsMasksAt x j).2.1.length = x.M ∧
    (lhRunSphLevelsMasksAt x j).2.2.1.length = x.N ∧
    (lhRunSphLevelsMasksAt x j).2.2.2.length = x.M := by
  unfold lhRunSphLevelsMasksAt
  exact ⟨bandInsideVertMaskDet_length _ _ _ _ _ _, bandInsideEdgeMaskDet_length _ _ _ _ _,
    bandCoreVertMaskDet_length _ _ _ _ _ _, bandCoreEdgeMaskDet_length _ _ _ _⟩

/-- The slice of a flat table at the offset of entry `k` is entry `k`. -/
theorem lhRunSphLv_slice {α : Type} (f : ℕ → List α) (k : ℕ) :
    ((((List.range (k + 1)).map f).flatten.drop ((List.range k).map f).flatten.length).take
      (f k).length) = f k := by
  rw [lhRunSphLv_flatten_succ, List.drop_left, List.take_length]

/-! ## Assertions -/

/-- Two lists side by side form one list. -/
theorem lhRunSphLv_list_glue (a k : ℕ) (A B : List ℕ) (hk : A.length = k) :
    Assn.list a A * Assn.list (a + k) B = Assn.list a (A ++ B) := by
  subst hk; rw [Assn.list_append]

/-- Two free regions side by side form one free region. -/
theorem lhRunSphLv_free_glue (a m b n : ℕ) (h : b = a + m) :
    Assn.free a m * Assn.free b n = Assn.free a (m + n) := by
  subst h; rw [Assn.free_add']

/-- Two blocks side by side form one block. -/
theorem lhRunSphLv_block_glue (a m b n : ℕ) (h : b = a + m) :
    Assn.block a m * Assn.block b n = Assn.block a (m + n) := by
  subst h; rw [Assn.block_add]

/-- Cut `k ≤ m` words off the front of a free region. -/
theorem lhRunSphLv_free_cut (a k m : ℕ) (h : k ≤ m) :
    Assn.free a m = Assn.free a k * Assn.free (a + k) (m - k) := by
  rw [← Assn.free_add']; congr 1; wr_omega

/-- The level cycle at the top level, read from the list of all level cycles. -/
theorem lhRunSphLv_Ds_getD (x : LhRunSphLevelsInput) {j : ℕ} (hj : j < 3 * x.n + 2) :
    (lhRunSphLevelsDs x).getD j ⟨[], []⟩ = lhRunSphLevelsDAt x j := by
  rw [List.getD_eq_getElem _ _ (by simp [lhRunSphLevelsDs]; wr_omega)]
  simp [lhRunSphLevelsDs]

/-- The trace at the top level, read from the list of all traces. -/
theorem lhRunSphLv_Gams_getD (x : LhRunSphLevelsInput) {j : ℕ} (hj : j < 3 * x.n + 2) :
    (lhRunSphLevelsGams x).getD j [] = lhRunSphLvGam x j := by
  rw [List.getD_eq_getElem _ _ (by simp [lhRunSphLevelsGams]; wr_omega)]
  simp [lhRunSphLevelsGams, lhRunSphLvGam]

/-! ## Growing the tables by one level -/

/-- One more level cycle in the vertex table. -/
theorem lhRunSphLv_SD_succ (x : LhRunSphLevelsInput) (i : ℕ) :
    lhRunSphLvSD x (i + 1) = lhRunSphLvSD x i + (lhRunSphLevelsDAt x i).verts.length :=
  lhRunSphLv_sum_succ _ i

/-- One more trace in the trace table. -/
theorem lhRunSphLv_SG_succ (x : LhRunSphLevelsInput) (i : ℕ) :
    lhRunSphLvSG x (i + 1) = lhRunSphLvSG x i + (lhRunSphLvGam x i).length :=
  lhRunSphLv_sum_succ _ i

/-- The flat vertex table of the first `i` levels has `lhRunSphLvSD x i` words. -/
theorem lhRunSphLv_DV_length (x : LhRunSphLevelsInput) (i : ℕ) :
    (lhRunSphLvDV x i).length = lhRunSphLvSD x i := by
  simp [lhRunSphLvDV, lhRunSphLvSD, List.length_flatten, List.map_map, Function.comp_def]

/-- The flat trace table of the first `i` levels has `lhRunSphLvSG x i` words. -/
theorem lhRunSphLv_GF_length (x : LhRunSphLevelsInput) (i : ℕ) :
    (lhRunSphLvGF x i).length = lhRunSphLvSG x i := by
  simp [lhRunSphLvGF, lhRunSphLvSG, lhRunSphLvGam, List.length_flatten, List.map_map,
    Function.comp_def]

/-- The edge table has as many words as the vertex table, since each level cycle has as many
edges as vertices. -/
theorem lhRunSphLv_DE_length (x : LhRunSphLevelsInput) {i : ℕ}
    (hEV : ∀ j < i,
      (lhRunSphLevelsDAt x j).edges.length = (lhRunSphLevelsDAt x j).verts.length) :
    (lhRunSphLvDE x i).length = lhRunSphLvSD x i := by
  simp only [lhRunSphLvDE, lhRunSphLvSD, List.length_flatten, List.map_map]
  congr 1
  apply List.map_congr_left
  intro j hj
  exact hEV j (List.mem_range.mp hj)

/-- The vertex table has room for one more level cycle. -/
theorem lhRunSphLv_SD_room (x : LhRunSphLevelsInput) {i : ℕ} (hi : i < 3 * x.n + 2)
    (hD : ∀ j < i, (lhRunSphLevelsDAt x j).verts.length ≤ x.capD) :
    lhRunSphLvSD x i + x.capD ≤ (3 * x.n + 2) * x.capD := by
  have h1 : lhRunSphLvSD x i ≤ i * x.capD := lhRunSphLv_sum_le _ _ hD
  have h2 : (i + 1) * x.capD ≤ (3 * x.n + 2) * x.capD := Nat.mul_le_mul_right _ (by wr_omega)
  rw [Nat.succ_mul] at h2
  wr_omega

/-- The trace table has room for one more trace. -/
theorem lhRunSphLv_SG_room (x : LhRunSphLevelsInput) {i : ℕ} (hi : i < 3 * x.n + 2)
    (hG : ∀ j < i, (lhRunSphLvGam x j).length ≤ x.capD) :
    lhRunSphLvSG x i + x.capD ≤ (3 * x.n + 2) * x.capD := by
  have h1 : lhRunSphLvSG x i ≤ i * x.capD := lhRunSphLv_sum_le _ _ hG
  have h2 : (i + 1) * x.capD ≤ (3 * x.n + 2) * x.capD := Nat.mul_le_mul_right _ (by wr_omega)
  rw [Nat.succ_mul] at h2
  wr_omega

/-- Put one more list into a flat table whose free tail has room `cap` for it. -/
theorem lhRunSphLv_flat_put (a s l cap tot : ℕ) (A B : List ℕ) (hA : A.length = s)
    (hl : l ≤ cap) (hs : s + cap ≤ tot) :
    Assn.list a A * Assn.list (a + s) B * Assn.free (a + s + l) (cap - l) *
      Assn.free (a + s + cap) (tot - s - cap) =
    Assn.list a (A ++ B) * Assn.free (a + (s + l)) (tot - (s + l)) := by
  rw [lhRunSphLv_list_glue a s A B hA, mul_assoc,
    lhRunSphLv_free_glue (a + s + l) (cap - l) (a + s + cap) (tot - s - cap) (by wr_omega)]
  congr 2
  · wr_omega
  · wr_omega

/-- One more level cycle in the vertex table. -/
theorem lhRunSphLv_DV_put (x : LhRunSphLevelsInput) (a i : ℕ)
    (hl : (lhRunSphLevelsDAt x i).verts.length ≤ x.capD)
    (hs : lhRunSphLvSD x i + x.capD ≤ (3 * x.n + 2) * x.capD) :
    Assn.list a (lhRunSphLvDV x i) *
      Assn.list (a + lhRunSphLvSD x i) (lhRunSphLevelsDAt x i).verts *
      Assn.free (a + lhRunSphLvSD x i + (lhRunSphLevelsDAt x i).verts.length)
        (x.capD - (lhRunSphLevelsDAt x i).verts.length) *
      Assn.free (a + lhRunSphLvSD x i + x.capD)
        ((3 * x.n + 2) * x.capD - lhRunSphLvSD x i - x.capD) =
    Assn.list a (lhRunSphLvDV x (i + 1)) *
      Assn.free (a + lhRunSphLvSD x (i + 1))
        ((3 * x.n + 2) * x.capD - lhRunSphLvSD x (i + 1)) := by
  rw [lhRunSphLv_flat_put a _ _ _ _ _ _ (lhRunSphLv_DV_length x i) hl hs,
    lhRunSphLv_SD_succ]
  congr 2
  simp [lhRunSphLvDV, List.range_succ]

/-- One more level cycle in the edge table. -/
theorem lhRunSphLv_DE_put (x : LhRunSphLevelsInput) (a i : ℕ)
    (hEV : ∀ j < i + 1,
      (lhRunSphLevelsDAt x j).edges.length = (lhRunSphLevelsDAt x j).verts.length)
    (hl : (lhRunSphLevelsDAt x i).verts.length ≤ x.capD)
    (hs : lhRunSphLvSD x i + x.capD ≤ (3 * x.n + 2) * x.capD) :
    Assn.list a (lhRunSphLvDE x i) *
      Assn.list (a + lhRunSphLvSD x i) (lhRunSphLevelsDAt x i).edges *
      Assn.free (a + lhRunSphLvSD x i + (lhRunSphLevelsDAt x i).edges.length)
        (x.capD - (lhRunSphLevelsDAt x i).edges.length) *
      Assn.free (a + lhRunSphLvSD x i + x.capD)
        ((3 * x.n + 2) * x.capD - lhRunSphLvSD x i - x.capD) =
    Assn.list a (lhRunSphLvDE x (i + 1)) *
      Assn.free (a + lhRunSphLvSD x (i + 1))
        ((3 * x.n + 2) * x.capD - lhRunSphLvSD x (i + 1)) := by
  have hE := hEV i (by wr_omega)
  rw [lhRunSphLv_flat_put a _ _ _ _ _ _
    (lhRunSphLv_DE_length x fun j hj => hEV j (by wr_omega)) (by wr_omega) hs,
    lhRunSphLv_SD_succ, hE]
  congr 2
  simp [lhRunSphLvDE, List.range_succ]

/-- One more trace in the trace table. -/
theorem lhRunSphLv_GF_put (x : LhRunSphLevelsInput) (a i : ℕ)
    (hl : (lhRunSphLvGam x i).length ≤ x.capD)
    (hs : lhRunSphLvSG x i + x.capD ≤ (3 * x.n + 2) * x.capD) :
    Assn.list a (lhRunSphLvGF x i) * Assn.list (a + lhRunSphLvSG x i) (lhRunSphLvGam x i) *
      Assn.free (a + lhRunSphLvSG x i + (lhRunSphLvGam x i).length)
        (x.capD - (lhRunSphLvGam x i).length) *
      Assn.free (a + lhRunSphLvSG x i + x.capD)
        ((3 * x.n + 2) * x.capD - lhRunSphLvSG x i - x.capD) =
    Assn.list a (lhRunSphLvGF x (i + 1)) *
      Assn.free (a + lhRunSphLvSG x (i + 1))
        ((3 * x.n + 2) * x.capD - lhRunSphLvSG x (i + 1)) := by
  rw [lhRunSphLv_flat_put a _ _ _ _ _ _ (lhRunSphLv_GF_length x i) hl hs,
    lhRunSphLv_SG_succ]
  congr 2
  simp [lhRunSphLvGF, List.range_succ]

/-- Cut the next slot of `N` words off a table of `n` slots, `i` of which are used. -/
theorem lhRunSphLv_slot_take (a N n i : ℕ) (hi : i < n) :
    Assn.free (a + i * N) ((n - i) * N) =
    Assn.free (a + i * N) N * Assn.free (a + (i + 1) * N) ((n - (i + 1)) * N) := by
  rw [show (n - i) * N = N + (n - (i + 1)) * N by
    rw [show n - i = (n - (i + 1)) + 1 by wr_omega, Nat.succ_mul]; wr_omega,
    Assn.free_add', Nat.succ_mul, Nat.add_assoc]

/-- One more mask in a table of masks of `N` words each. -/
theorem lhRunSphLv_slot_put (a N i : ℕ) (f : ℕ → List ℕ) (hf : ∀ j, (f j).length = N) :
    Assn.list a ((List.range i).map f).flatten * Assn.list (a + i * N) (f i) =
    Assn.list a ((List.range (i + 1)).map f).flatten := by
  rw [lhRunSphLv_list_glue a (i * N) _ _ (lhRunSphLv_flatten_len f N hf i),
    lhRunSphLv_flatten_succ]

/-- One more used slot of `N` words. -/
theorem lhRunSphLv_slot_block (a N i : ℕ) :
    Assn.block a (i * N) * Assn.block (a + i * N) N = Assn.block a ((i + 1) * N) := by
  rw [lhRunSphLv_block_glue a (i * N) (a + i * N) N rfl, Nat.succ_mul]

/-- One more inside-vertex mask. -/
theorem lhRunSphLv_InV_put (x : LhRunSphLevelsInput) (a i : ℕ) :
    Assn.list a (lhRunSphLvInVT x i) * Assn.list (a + i * x.N) (lhRunSphLevelsMasksAt x i).1 =
    Assn.list a (lhRunSphLvInVT x (i + 1)) :=
  lhRunSphLv_slot_put a x.N i _ fun j => (lhRunSphLv_masks_len x j).1

/-- One more inside-edge mask. -/
theorem lhRunSphLv_InE_put (x : LhRunSphLevelsInput) (a i : ℕ) :
    Assn.list a (lhRunSphLvInET x i) * Assn.list (a + i * x.M) (lhRunSphLevelsMasksAt x i).2.1 =
    Assn.list a (lhRunSphLvInET x (i + 1)) :=
  lhRunSphLv_slot_put a x.M i _ fun j => (lhRunSphLv_masks_len x j).2.1

/-- One more core-edge mask. -/
theorem lhRunSphLv_CE_put (x : LhRunSphLevelsInput) (a i : ℕ) :
    Assn.list a (lhRunSphLvCET x i) *
      Assn.list (a + i * x.M) (lhRunSphLevelsMasksAt x i).2.2.2 =
    Assn.list a (lhRunSphLvCET x (i + 1)) :=
  lhRunSphLv_slot_put a x.M i _ fun j => (lhRunSphLv_masks_len x j).2.2.2

/-- A core-vertex mask fills its slot. -/
theorem lhRunSphLv_CV_block (x : LhRunSphLevelsInput) (a i : ℕ) :
    Assn.list a (lhRunSphLevelsMasksAt x i).2.2.1 ≤ Assn.block a x.N :=
  Assn.list_le_block (lhRunSphLv_masks_len x i).2.2.1

/-- The trace of level `j`, as the spec of `lhRunSphLevelStep` writes it. -/
theorem lhRunSphLv_gam_eq (x : LhRunSphLevelsInput) (j : ℕ) :
    lhRunSphTraceRaw (lhRunSphLevelsTrIn x j) = lhRunSphLvGam x j := rfl

/-- Two words fill a block of two words. -/
theorem lhRunSphLv_two_block (a u v : ℕ) : Assn.list a [u, v] ≤ Assn.block a 2 :=
  Assn.list_le_block rfl

/-- The parameter block, written out word by word. -/
theorem lhRunSphLv_words_fold (x : LhRunSphLevelsInput) (a : ℕ) :
    Assn.list a [x.n, x.g, x.s, x.K, x.r, x.N, x.M, x.A_sph.F, x.fOpen.1, x.cells.length,
      x.capRayBuf, x.capRailBuf, x.capMid, x.capD, x.capCi,
      x.pt.pCyl, x.pt.pSel0, x.pt.pSel1, x.pt.pB0, x.pt.pRails0, x.pt.pRails1,
      x.pt.pSphT0, x.pt.pSphT1, x.pt.pSphT2, x.pt.pSphLb, x.pt.pSphIsNode, x.pt.pSphEdgeCell,
      x.pt.pSCVF, x.pt.pSCVO, x.pt.pSCEF, x.pt.pSCEO, x.pt.pSCFA, x.pt.pSCCh] =
    Assn.list a x.words := rfl

/-- The input tables, with the two path lists split off. -/
theorem lhRunSphLv_inAssn_split (x : LhRunSphLevelsInput) :
    lhRunSphLevelsInAssn x =
    Assn.list x.pt.pRails0 (Transaction.mk x.rails0).encode *
      Assn.list x.pt.pRails1 (Transaction.mk x.rails1).encode * lhRunSphLvInRest x := by
  unfold lhRunSphLevelsInAssn lhRunSphLvInRest
  ac_rfl

/-! ## The tables before the first level -/

/-- An empty flat table with its free tail. -/
theorem lhRunSphLv_flat_zero (a m s : ℕ) (A : List ℕ) (hA : A = []) (hs : s = 0) :
    Assn.free a m = Assn.list a A * Assn.free (a + s) (m - s) := by
  subst hA hs; rw [Assn.list_nil, one_mul, Nat.add_zero, Nat.sub_zero]

/-- An offset table with no entry written yet. -/
theorem lhRunSphLv_offs_zero (a n : ℕ) (g : ℕ → ℕ) :
    Assn.free a (n + 1) = Assn.list a ((List.range 0).map g ++ List.replicate (n + 1 - 0) 0) := by
  simp [Assn.free]

/-- A table of slots with no slot used yet. -/
theorem lhRunSphLv_slot_zero (a n N : ℕ) (A : List ℕ) (hA : A = []) :
    Assn.free a (n * N) = Assn.list a A * Assn.free (a + 0 * N) ((n - 0) * N) := by
  subst hA; rw [Assn.list_nil, one_mul, Nat.zero_mul, Nat.add_zero, Nat.sub_zero]

/-- A table of scratch slots with no slot used yet. -/
theorem lhRunSphLv_block_zero (a n N : ℕ) :
    Assn.free a (n * N) = Assn.block a (0 * N) * Assn.free (a + 0 * N) ((n - 0) * N) := by
  rw [Nat.zero_mul, Assn.block_zero, one_mul, Nat.add_zero, Nat.sub_zero]

/-- The slot of the top core-vertex mask before the first level. -/
theorem lhRunSphLv_CVT_zero (x : LhRunSphLevelsInput) (a : ℕ) :
    Assn.free a x.N = Assn.list a (lhRunSphLvCVT x 0) := by
  rw [lhRunSphLvCVT, ite_eq_right (by wr_omega)]; rfl

/-- Below the top level, the slot of the top core-vertex mask is free. -/
theorem lhRunSphLv_CVT_free (x : LhRunSphLevelsInput) (a i : ℕ) (hi : i < 3 * x.n + 2) :
    Assn.list a (lhRunSphLvCVT x i) = Assn.free a x.N := by
  rw [lhRunSphLvCVT, ite_eq_right (by wr_omega)]; rfl

/-- Below the top level, a level leaves the slot of the top core-vertex mask free. -/
theorem lhRunSphLv_CVT_low (x : LhRunSphLevelsInput) (a i : ℕ) (hi : i + 1 < 3 * x.n + 2) :
    Assn.list a (lhRunSphLvCVT x i) = Assn.list a (lhRunSphLvCVT x (i + 1)) := by
  rw [lhRunSphLvCVT, lhRunSphLvCVT, ite_eq_right (by wr_omega), ite_eq_right (by wr_omega)]

/-- The top level writes the top core-vertex mask. -/
theorem lhRunSphLv_CVT_top (x : LhRunSphLevelsInput) (a : ℕ) :
    Assn.list a (lhRunSphLevelsMasksAt x (3 * x.n + 1)).2.2.1 =
    Assn.list a (lhRunSphLvCVT x (3 * x.n + 1 + 1)) := by
  rw [lhRunSphLvCVT, ite_eq_left (by wr_omega)]; rfl

/-! ## The copies after the loop -/

/-- The top trace, cut from the flat trace table. -/
theorem lhRunSphLv_GF_slice (x : LhRunSphLevelsInput) (k : ℕ) :
    ((lhRunSphLvGF x (k + 1)).drop (lhRunSphLvSG x k)).take (lhRunSphLvGam x k).length =
    lhRunSphLvGam x k := by
  rw [← lhRunSphLv_GF_length]; exact lhRunSphLv_slice _ k

/-- The top cycle, cut from the flat vertex table. -/
theorem lhRunSphLv_DV_slice (x : LhRunSphLevelsInput) (k : ℕ) :
    ((lhRunSphLvDV x (k + 1)).drop (lhRunSphLvSD x k)).take (lhRunSphLevelsDAt x k).verts.length =
    (lhRunSphLevelsDAt x k).verts := by
  rw [← lhRunSphLv_DV_length]; exact lhRunSphLv_slice (fun j => (lhRunSphLevelsDAt x j).verts) k

/-- The top core-edge mask, cut from the flat core-edge table. -/
theorem lhRunSphLv_CE_slice (x : LhRunSphLevelsInput) (k : ℕ) :
    ((lhRunSphLvCET x (k + 1)).drop (k * x.M)).take x.M = (lhRunSphLevelsMasksAt x k).2.2.2 := by
  have h := lhRunSphLv_slice (fun j => (lhRunSphLevelsMasksAt x j).2.2.2) k
  rw [lhRunSphLv_flatten_len _ x.M (fun j => (lhRunSphLv_masks_len x j).2.2.2),
    (lhRunSphLv_masks_len x k).2.2.2] at h
  exact h

/-- A copy into the front of a free region leaves the copy and a free tail. -/
theorem lhRunSphLv_copy_out (a cap : ℕ) (X : List ℕ) :
    Assn.list a (X ++ (List.replicate cap 0).drop X.length) =
    Assn.list a X * Assn.free (a + X.length) (cap - X.length) := by
  rw [List.drop_replicate, Assn.list_append]; rfl

/-- Cut the space of `lhRunSphereLevels` and the rest of the heap into the regions of its
tables, in the order of their addresses. -/
theorem lhRunSphLv_space_split (x : LhRunSphLevelsInput) (hp : ℕ) :
    Assn.free hp (lhRunSphLevelsSpace x + x.rem) =
    Assn.free hp ((3 * x.n + 2) * x.capD) *
    Assn.free (lhRunSphLevelsOutPtrs x hp).pDVOffs (3 * x.n + 2 + 1) *
    Assn.free (lhRunSphLevelsOutPtrs x hp).pDEFlat ((3 * x.n + 2) * x.capD) *
    Assn.free (lhRunSphLevelsOutPtrs x hp).pDEOffs (3 * x.n + 2 + 1) *
    Assn.free (lhRunSphLevelsOutPtrs x hp).pGamFlat
      ((3 * x.n + 2) * x.capD) *
    Assn.free (lhRunSphLevelsOutPtrs x hp).pGamOffs (3 * x.n + 2 + 1) *
    Assn.free (lhRunSphLevelsOutPtrs x hp).pInV ((3 * x.n + 2) * x.N) *
    Assn.free (lhRunSphLevelsOutPtrs x hp).pInE ((3 * x.n + 2) * x.M) *
    Assn.free (lhRunSphLevelsOutPtrs x hp).pCoreE ((3 * x.n + 2) * x.M) *
    Assn.free (lhRunSphLevelsOutPtrs x hp).pCoreVTop x.N *
    Assn.free (lhRunSphLevelsOutPtrs x hp).pCoreETop x.M *
    Assn.free (lhRunSphLevelsOutPtrs x hp).pGamTop x.capD *
    Assn.free (lhRunSphLevelsOutPtrs x hp).pDTopV x.capD *
    Assn.free ((lhRunSphLevelsOutPtrs x hp).pDTopV + x.capD) (8 * x.n) *
    Assn.free ((lhRunSphLevelsOutPtrs x hp).pDTopV + x.capD + 8 * x.n) (8 * x.n) *
    Assn.free ((lhRunSphLevelsOutPtrs x hp).pDTopV + x.capD + 8 * x.n + 8 * x.n)
      ((3 * x.n + 2) * x.N) *
    Assn.free ((lhRunSphLevelsOutPtrs x hp).pDTopV + x.capD + 8 * x.n + 8 * x.n +
      (3 * x.n + 2) * x.N) 2 *
    Assn.free ((lhRunSphLevelsOutPtrs x hp).pDTopV + x.capD + 8 * x.n + 8 * x.n +
      (3 * x.n + 2) * x.N + 2)
      ((3 * x.n + 2) *
        lhRunSphLevelStepScratch x.capRayBuf x.capRailBuf x.capMid x.capD x.capCi x.N x.A_sph.F) *
    Assn.free ((lhRunSphLevelsOutPtrs x hp).pDTopV + x.capD + 8 * x.n + 8 * x.n +
      (3 * x.n + 2) * x.N + 2 + (3 * x.n + 2) *
      lhRunSphLevelStepScratch x.capRayBuf x.capRailBuf x.capMid x.capD x.capCi x.N x.A_sph.F)
      x.rem := by
  wr_set pt := lhRunSphLevelsOutPtrs x hp with hpt
  have a2 : pt.pDVOffs = hp + (3 * x.n + 2) * x.capD := rfl
  have a3 : pt.pDEFlat = pt.pDVOffs + (3 * x.n + 2 + 1) := rfl
  have a4 : pt.pDEOffs = pt.pDEFlat + (3 * x.n + 2) * x.capD := rfl
  have a5 : pt.pGamFlat = pt.pDEOffs + (3 * x.n + 2 + 1) := rfl
  have a6 : pt.pGamOffs = pt.pGamFlat + (3 * x.n + 2) * x.capD := rfl
  have a7 : pt.pInV = pt.pGamOffs + (3 * x.n + 2 + 1) := rfl
  have a8 : pt.pInE = pt.pInV + (3 * x.n + 2) * x.N := rfl
  have a9 : pt.pCoreE = pt.pInE + (3 * x.n + 2) * x.M := rfl
  have a10 : pt.pCoreVTop = pt.pCoreE + (3 * x.n + 2) * x.M := rfl
  have a11 : pt.pCoreETop = pt.pCoreVTop + x.N := rfl
  have a12 : pt.pGamTop = pt.pCoreETop + x.M := rfl
  have a13 : pt.pDTopV = pt.pGamTop + x.capD := rfl
  have hspace : lhRunSphLevelsSpace x = 3 * ((3 * x.n + 2) * x.capD) + 3 * (3 * x.n + 2 + 1) +
      (3 * x.n + 2) * x.N + 2 * ((3 * x.n + 2) * x.M) + x.N + x.M + 2 * x.capD + 16 * x.n +
      (3 * x.n + 2) * x.N + 2 + (3 * x.n + 2) *
      lhRunSphLevelStepScratch x.capRayBuf x.capRailBuf x.capMid x.capD x.capCi x.N x.A_sph.F := rfl
  symm
  simp (disch := wr_omega) only [lhRunSphLv_free_glue]
  congr 1
  rw [hspace]
  wr_omega

/-- A free region of no words is empty. -/
theorem lhRunSphLv_free_nil (a n N : ℕ) : Assn.free a ((n - n) * N) = 1 := by
  rw [Nat.sub_self, Nat.zero_mul, Assn.free_zero]

/-! ## The tables after the last level -/

/-- The offset table of a flat table, as the loop writes it. -/
theorem lhRunSphLv_offs_final (n : ℕ) (f : ℕ → List ℕ) :
    (List.range (n + 1)).map (fun k => ((List.range k).map fun j => (f j).length).sum) ++
      List.replicate (n + 1 - (n + 1)) 0 =
    csrListOffs ((List.range n).map f) := by
  rw [Nat.sub_self, List.replicate_zero, List.append_nil, lhRunSphLv_csr_eq, List.length_map,
    List.length_range]
  apply List.map_congr_left
  intro k hk
  have hk' : k ≤ n := by simp only [List.mem_range] at hk; wr_omega
  rw [← List.map_take, List.take_range, Nat.min_eq_left hk', List.length_flatten, List.map_map]
  rfl

/-- The offset table of the level cycles. -/
theorem lhRunSphLv_offsD_final (x : LhRunSphLevelsInput) :
    (List.range (3 * x.n + 2 + 1)).map (lhRunSphLvSD x) ++
      List.replicate (3 * x.n + 2 + 1 - (3 * x.n + 2 + 1)) 0 =
    csrListOffs ((lhRunSphLevelsDs x).map Cycle.verts) := by
  rw [lhRunSphLevelsDs, List.map_map]
  exact lhRunSphLv_offs_final _ (fun j => (lhRunSphLevelsDAt x j).verts)

/-- The offset table of the edges of the level cycles. -/
theorem lhRunSphLv_offsE_final (x : LhRunSphLevelsInput)
    (hEV : ∀ j < 3 * x.n + 2,
      (lhRunSphLevelsDAt x j).edges.length = (lhRunSphLevelsDAt x j).verts.length) :
    (List.range (3 * x.n + 2 + 1)).map (lhRunSphLvSD x) ++
      List.replicate (3 * x.n + 2 + 1 - (3 * x.n + 2 + 1)) 0 =
    csrListOffs ((lhRunSphLevelsDs x).map Cycle.edges) := by
  rw [lhRunSphLevelsDs, List.map_map, ← lhRunSphLv_offs_final _
    (Cycle.edges ∘ lhRunSphLevelsDAt x)]
  congr 1
  apply List.map_congr_left
  intro k hk
  simp only [lhRunSphLvSD]
  congr 1
  apply List.map_congr_left
  intro j hj
  simp only [List.mem_range] at hj hk
  exact (hEV j (by wr_omega)).symm

/-- The offset table of the traces. -/
theorem lhRunSphLv_offsG_final (x : LhRunSphLevelsInput) :
    (List.range (3 * x.n + 2 + 1)).map (lhRunSphLvSG x) ++
      List.replicate (3 * x.n + 2 + 1 - (3 * x.n + 2 + 1)) 0 =
    csrListOffs (lhRunSphLevelsGams x) :=
  lhRunSphLv_offs_final _ (lhRunSphLvGam x)

/-- The order of the regions in `lhRunSphLv_final_fold`: the kept tables first. -/
private theorem lhRunSphLv_perm (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18
    a19 a20 a21 a22 a23 : Assn) :
    a1 * a2 * a3 * a4 * a5 * a6 * a7 * a8 * a9 * a10 * a11 * a12 * a13 * a14 * a15 * a16 * a17 *
      a18 * a19 * a20 * a21 * a22 * a23 =
    a1 * a3 * a4 * a6 * a7 * a9 * a10 * a11 * a12 * a13 * a14 * a15 * a17 *
      (a2 * a5 * a8 * a16 * a18 * a19 * a20 * a21 * a22 * a23) := by
  ac_rfl

/-- After the last level, the tables, the top copies and the other words of the space are the
kept output and the pad. -/
theorem lhRunSphLv_final_fold (x : LhRunSphLevelsInput) (hp : ℕ)
    (hEV : ∀ j < 3 * x.n + 2,
      (lhRunSphLevelsDAt x j).edges.length = (lhRunSphLevelsDAt x j).verts.length) :
    Assn.list hp (lhRunSphLvDV x (3 * x.n + 2)) *
    Assn.free (hp + lhRunSphLvSD x (3 * x.n + 2))
      ((3 * x.n + 2) * x.capD - lhRunSphLvSD x (3 * x.n + 2)) *
    Assn.list (lhRunSphLevelsOutPtrs x hp).pDVOffs
      ((List.range (3 * x.n + 2 + 1)).map (lhRunSphLvSD x) ++
        List.replicate (3 * x.n + 2 + 1 - (3 * x.n + 2 + 1)) 0) *
    Assn.list (lhRunSphLevelsOutPtrs x hp).pDEFlat (lhRunSphLvDE x (3 * x.n + 2)) *
    Assn.free ((lhRunSphLevelsOutPtrs x hp).pDEFlat + lhRunSphLvSD x (3 * x.n + 2))
      ((3 * x.n + 2) * x.capD - lhRunSphLvSD x (3 * x.n + 2)) *
    Assn.list (lhRunSphLevelsOutPtrs x hp).pDEOffs
      ((List.range (3 * x.n + 2 + 1)).map (lhRunSphLvSD x) ++
        List.replicate (3 * x.n + 2 + 1 - (3 * x.n + 2 + 1)) 0) *
    Assn.list (lhRunSphLevelsOutPtrs x hp).pGamFlat (lhRunSphLvGF x (3 * x.n + 2)) *
    Assn.free ((lhRunSphLevelsOutPtrs x hp).pGamFlat + lhRunSphLvSG x (3 * x.n + 2))
      ((3 * x.n + 2) * x.capD - lhRunSphLvSG x (3 * x.n + 2)) *
    Assn.list (lhRunSphLevelsOutPtrs x hp).pGamOffs
      ((List.range (3 * x.n + 2 + 1)).map (lhRunSphLvSG x) ++
        List.replicate (3 * x.n + 2 + 1 - (3 * x.n + 2 + 1)) 0) *
    Assn.list (lhRunSphLevelsOutPtrs x hp).pInV (lhRunSphLvInVT x (3 * x.n + 2)) *
    Assn.list (lhRunSphLevelsOutPtrs x hp).pInE (lhRunSphLvInET x (3 * x.n + 2)) *
    Assn.list (lhRunSphLevelsOutPtrs x hp).pCoreE (lhRunSphLvCET x (3 * x.n + 2)) *
    Assn.list (lhRunSphLevelsOutPtrs x hp).pCoreVTop (lhRunSphLvCVT x (3 * x.n + 2)) *
    Assn.list (lhRunSphLevelsOutPtrs x hp).pCoreETop
      (lhRunSphLevelsMasksAt x (3 * x.n + 1)).2.2.2 *
    Assn.list (lhRunSphLevelsOutPtrs x hp).pGamTop (lhRunSphLvGam x (3 * x.n + 1)) *
    Assn.free ((lhRunSphLevelsOutPtrs x hp).pGamTop + (lhRunSphLvGam x (3 * x.n + 1)).length)
      (x.capD - (lhRunSphLvGam x (3 * x.n + 1)).length) *
    Assn.list (lhRunSphLevelsOutPtrs x hp).pDTopV (lhRunSphLevelsDAt x (3 * x.n + 1)).verts *
    Assn.free ((lhRunSphLevelsOutPtrs x hp).pDTopV +
        (lhRunSphLevelsDAt x (3 * x.n + 1)).verts.length)
      (x.capD - (lhRunSphLevelsDAt x (3 * x.n + 1)).verts.length) *
    Assn.list ((lhRunSphLevelsOutPtrs x hp).pDTopV + x.capD) (lhRunTxOffsList x.rails0) *
    Assn.list ((lhRunSphLevelsOutPtrs x hp).pDTopV + x.capD + 8 * x.n)
      (lhRunTxOffsList x.rails1) *
    Assn.block ((lhRunSphLevelsOutPtrs x hp).pDTopV + x.capD + 8 * x.n + 8 * x.n)
      ((3 * x.n + 2) * x.N) *
    Assn.block ((lhRunSphLevelsOutPtrs x hp).pDTopV + x.capD + 8 * x.n + 8 * x.n +
      (3 * x.n + 2) * x.N) 2 *
    Assn.block ((lhRunSphLevelsOutPtrs x hp).pDTopV + x.capD + 8 * x.n + 8 * x.n +
      (3 * x.n + 2) * x.N + 2)
      ((3 * x.n + 2) *
        lhRunSphLevelStepScratch x.capRayBuf x.capRailBuf x.capMid x.capD x.capCi x.N
          x.A_sph.F) =
    lhRunSphLevelsKeepAssn x hp * lhRunSphLvPadAssn x hp := by
  have hTop : 3 * x.n + 1 < 3 * x.n + 2 := by wr_omega
  have hDV : lhRunSphLvDV x (3 * x.n + 2) = ((lhRunSphLevelsDs x).map Cycle.verts).flatten := by
    simp only [lhRunSphLvDV, lhRunSphLevelsDs, List.map_map]; rfl
  have hDE : lhRunSphLvDE x (3 * x.n + 2) = ((lhRunSphLevelsDs x).map Cycle.edges).flatten := by
    simp only [lhRunSphLvDE, lhRunSphLevelsDs, List.map_map]; rfl
  have hGF : lhRunSphLvGF x (3 * x.n + 2) = (lhRunSphLevelsGams x).flatten := rfl
  have hCVT : lhRunSphLvCVT x (3 * x.n + 2) = lhRunSphLevelsCoreVTop x := by
    rw [lhRunSphLvCVT, ite_eq_left rfl]
  unfold lhRunSphLevelsKeepAssn lhRunSphLvPadAssn
  dsimp only
  have hcsr : csrListOffs ((lhRunSphLevelsDs x).map Cycle.verts) =
      csrListOffs ((lhRunSphLevelsDs x).map Cycle.edges) :=
    (lhRunSphLv_offsD_final x).symm.trans (lhRunSphLv_offsE_final x hEV)
  rw [lhRunSphLv_Ds_getD x hTop, lhRunSphLv_Gams_getD x hTop, hDV, hDE, hGF, hCVT,
    lhRunSphLv_offsD_final, lhRunSphLv_offsG_final, ← hcsr]
  have e1 : (lhRunSphLevelsOutPtrs x hp).pDVFlat = hp := rfl
  have e2 : lhRunSphLvInVT x (3 * x.n + 2) = (lhRunSphLevelsInV x).flatten := rfl
  have e3 : lhRunSphLvInET x (3 * x.n + 2) = (lhRunSphLevelsInE x).flatten := rfl
  have e4 : lhRunSphLvCET x (3 * x.n + 2) = (lhRunSphLevelsCoreE x).flatten := rfl
  have e5 : (lhRunSphLevelsMasksAt x (3 * x.n + 1)).2.2.2 = lhRunSphLevelsCoreETop x := rfl
  rw [e1, e2, e3, e4, e5]
  exact lhRunSphLv_perm _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- The summary words of `lhRunSphereLevels`, in the terms of the loop. -/
theorem lhRunSphLv_outWords (x : LhRunSphLevelsInput) (hp : ℕ) :
    lhRunSphLevelsOutWords x hp =
    [(lhRunSphLvGam x (3 * x.n + 1)).length, (lhRunSphLevelsDAt x (3 * x.n + 1)).verts.length,
      lhRunSphLvSD x (3 * x.n + 2), lhRunSphLvSG x (3 * x.n + 2), hp,
      (lhRunSphLevelsOutPtrs x hp).pDVOffs, (lhRunSphLevelsOutPtrs x hp).pDEFlat,
      (lhRunSphLevelsOutPtrs x hp).pDEOffs, (lhRunSphLevelsOutPtrs x hp).pGamFlat,
      (lhRunSphLevelsOutPtrs x hp).pGamOffs, (lhRunSphLevelsOutPtrs x hp).pInV,
      (lhRunSphLevelsOutPtrs x hp).pInE, (lhRunSphLevelsOutPtrs x hp).pCoreE,
      (lhRunSphLevelsOutPtrs x hp).pCoreVTop, (lhRunSphLevelsOutPtrs x hp).pCoreETop,
      (lhRunSphLevelsOutPtrs x hp).pGamTop, (lhRunSphLevelsOutPtrs x hp).pDTopV] := by
  have hTop : 3 * x.n + 1 < 3 * x.n + 2 := by wr_omega
  have h1 : ((lhRunSphLevelsDs x).map Cycle.verts).flatten.length =
      lhRunSphLvSD x (3 * x.n + 2) := by
    rw [lhRunSphLevelsDs, List.length_flatten, List.map_map, List.map_map]
    simp only [lhRunSphLvSD, Function.comp_def]
  have h2 : (lhRunSphLevelsGams x).flatten.length = lhRunSphLvSG x (3 * x.n + 2) := by
    rw [lhRunSphLevelsGams, List.length_flatten, List.map_map]
    simp only [lhRunSphLvSG, Function.comp_def]
  have e1 : (lhRunSphLevelsOutPtrs x hp).pDVFlat = hp := rfl
  unfold lhRunSphLevelsOutWords
  dsimp only
  rw [lhRunSphLv_Ds_getD x hTop, lhRunSphLv_Gams_getD x hTop, h1, h2, e1]

/-- The pad of `lhRunSphereLevels` owes no credits. -/
theorem lhRunSphLvPadAssn_noDebt (x : LhRunSphLevelsInput) (hp : ℕ) :
    Assn.NoDebt (lhRunSphLvPadAssn x hp) := by
  unfold lhRunSphLvPadAssn
  dsimp only
  refine Assn.NoDebt.mul (Assn.NoDebt.mul (Assn.NoDebt.mul (Assn.NoDebt.mul (Assn.NoDebt.mul
    (Assn.NoDebt.mul (Assn.NoDebt.mul (Assn.NoDebt.mul (Assn.NoDebt.mul ?_ ?_) ?_) ?_) ?_) ?_)
    ?_) ?_) ?_) ?_
  exacts [Assn.noDebt_free _ _, Assn.noDebt_free _ _, Assn.noDebt_free _ _,
    Assn.noDebt_free _ _, Assn.noDebt_free _ _, Assn.noDebt_list _ _, Assn.noDebt_list _ _,
    Assn.noDebt_block _ _, Assn.noDebt_block _ _, Assn.noDebt_block _ _]

set_option maxHeartbeats 1000000 in
/-- The kept tables of `lhRunSphereLevels` and its pad fill the space of the procedure. The
hypotheses give the lengths of the path lists, and bound the size of each level cycle and trace
by `capD`. -/
theorem lhRunSphLv_keep_pad_le (x : LhRunSphLevelsInput) (hp : ℕ)
    (hR0 : x.rails0.length = 8 * x.n) (hR1 : x.rails1.length = 8 * x.n)
    (hEV : ∀ j < 3 * x.n + 2,
      (lhRunSphLevelsDAt x j).edges.length = (lhRunSphLevelsDAt x j).verts.length)
    (hDcap : ∀ j < 3 * x.n + 2, (lhRunSphLevelsDAt x j).verts.length ≤ x.capD)
    (hGcap : ∀ j < 3 * x.n + 2, (lhRunSphLvGam x j).length ≤ x.capD) :
    lhRunSphLevelsKeepAssn x hp * lhRunSphLvPadAssn x hp ≤
    Assn.block hp (lhRunSphLevelsSpace x) := by
  have hTop : 3 * x.n + 1 < 3 * x.n + 2 := by wr_omega
  have hSD : lhRunSphLvSD x (3 * x.n + 2) ≤ (3 * x.n + 2) * x.capD :=
    lhRunSphLv_sum_le _ _ hDcap
  have hSG : lhRunSphLvSG x (3 * x.n + 2) ≤ (3 * x.n + 2) * x.capD :=
    lhRunSphLv_sum_le _ _ hGcap
  have hDT := hDcap _ hTop
  have hGT := hGcap _ hTop
  have l1 := lhRunSphLv_DV_length x (3 * x.n + 2)
  have l2 := lhRunSphLv_DE_length x hEV
  have l3 := lhRunSphLv_GF_length x (3 * x.n + 2)
  have l4 : ((List.range (3 * x.n + 2 + 1)).map (lhRunSphLvSD x) ++
      List.replicate (3 * x.n + 2 + 1 - (3 * x.n + 2 + 1)) 0).length = 3 * x.n + 2 + 1 := by
    simp
  have l5 : ((List.range (3 * x.n + 2 + 1)).map (lhRunSphLvSG x) ++
      List.replicate (3 * x.n + 2 + 1 - (3 * x.n + 2 + 1)) 0).length = 3 * x.n + 2 + 1 := by
    simp
  have l6 : (lhRunSphLvInVT x (3 * x.n + 2)).length = (3 * x.n + 2) * x.N :=
    lhRunSphLv_flatten_len _ _ (fun j => (lhRunSphLv_masks_len x j).1) _
  have l7 : (lhRunSphLvInET x (3 * x.n + 2)).length = (3 * x.n + 2) * x.M :=
    lhRunSphLv_flatten_len _ _ (fun j => (lhRunSphLv_masks_len x j).2.1) _
  have l8 : (lhRunSphLvCET x (3 * x.n + 2)).length = (3 * x.n + 2) * x.M :=
    lhRunSphLv_flatten_len _ _ (fun j => (lhRunSphLv_masks_len x j).2.2.2) _
  have l9 : (lhRunSphLvCVT x (3 * x.n + 2)).length = x.N := by
    rw [lhRunSphLvCVT, ite_eq_left rfl]; exact (lhRunSphLv_masks_len x _).2.2.1
  have l10 : (lhRunSphLevelsMasksAt x (3 * x.n + 1)).2.2.2.length = x.M :=
    (lhRunSphLv_masks_len x _).2.2.2
  have l11 : (lhRunTxOffsList x.rails0).length = 8 * x.n := by simp [lhRunTxOffsList, hR0]
  have l12 : (lhRunTxOffsList x.rails1).length = 8 * x.n := by simp [lhRunTxOffsList, hR1]
  rw [← lhRunSphLv_final_fold x hp hEV]
  wr_set pt := lhRunSphLevelsOutPtrs x hp with hpt
  wr_set nLv := 3 * x.n + 2 with hnLv
  wr_set sD := lhRunSphLvSD x nLv
  wr_set sG := lhRunSphLvSG x nLv
  wr_set lDT := (lhRunSphLevelsDAt x (3 * x.n + 1)).verts.length
  wr_set lGT := (lhRunSphLvGam x (3 * x.n + 1)).length
  wr_set perScr := lhRunSphLevelStepScratch x.capRayBuf x.capRailBuf x.capMid
    x.capD x.capCi x.N x.A_sph.F
  have a2 : pt.pDVOffs = hp + nLv * x.capD := rfl
  have a3 : pt.pDEFlat = pt.pDVOffs + (nLv + 1) := rfl
  have a4 : pt.pDEOffs = pt.pDEFlat + nLv * x.capD := rfl
  have a5 : pt.pGamFlat = pt.pDEOffs + (nLv + 1) := rfl
  have a6 : pt.pGamOffs = pt.pGamFlat + nLv * x.capD := rfl
  have a7 : pt.pInV = pt.pGamOffs + (nLv + 1) := rfl
  have a8 : pt.pInE = pt.pInV + nLv * x.N := rfl
  have a9 : pt.pCoreE = pt.pInE + nLv * x.M := rfl
  have a10 : pt.pCoreVTop = pt.pCoreE + nLv * x.M := rfl
  have a11 : pt.pCoreETop = pt.pCoreVTop + x.N := rfl
  have a12 : pt.pGamTop = pt.pCoreETop + x.M := rfl
  have a13 : pt.pDTopV = pt.pGamTop + x.capD := rfl
  have hspace : lhRunSphLevelsSpace x = 3 * (nLv * x.capD) + 3 * (nLv + 1) + nLv * x.N +
      2 * (nLv * x.M) + x.N + x.M + 2 * x.capD + 16 * x.n + nLv * x.N + 2 + nLv * perScr := rfl
  calc _ ≤ Assn.block hp sD *
        Assn.block (hp + sD) (nLv * x.capD - sD) *
        Assn.block pt.pDVOffs (nLv + 1) *
        Assn.block pt.pDEFlat sD *
        Assn.block (pt.pDEFlat + sD) (nLv * x.capD - sD) *
        Assn.block pt.pDEOffs (nLv + 1) *
        Assn.block pt.pGamFlat sG *
        Assn.block (pt.pGamFlat + sG) (nLv * x.capD - sG) *
        Assn.block pt.pGamOffs (nLv + 1) *
        Assn.block pt.pInV (nLv * x.N) *
        Assn.block pt.pInE (nLv * x.M) *
        Assn.block pt.pCoreE (nLv * x.M) *
        Assn.block pt.pCoreVTop x.N *
        Assn.block pt.pCoreETop x.M *
        Assn.block pt.pGamTop lGT *
        Assn.block (pt.pGamTop + lGT) (x.capD - lGT) *
        Assn.block pt.pDTopV lDT *
        Assn.block (pt.pDTopV + lDT) (x.capD - lDT) *
        Assn.block (pt.pDTopV + x.capD) (8 * x.n) *
        Assn.block (pt.pDTopV + x.capD + 8 * x.n) (8 * x.n) *
        Assn.block (pt.pDTopV + x.capD + 8 * x.n + 8 * x.n) (nLv * x.N) *
        Assn.block (pt.pDTopV + x.capD + 8 * x.n + 8 * x.n + nLv * x.N) 2 *
        Assn.block (pt.pDTopV + x.capD + 8 * x.n + 8 * x.n + nLv * x.N + 2) (nLv * perScr) := by
        gcongr
        exacts [Assn.list_le_block l1, Assn.free_le_block _ _, Assn.list_le_block l4,
          Assn.list_le_block l2, Assn.free_le_block _ _, Assn.list_le_block l4,
          Assn.list_le_block l3, Assn.free_le_block _ _, Assn.list_le_block l5,
          Assn.list_le_block l6, Assn.list_le_block l7, Assn.list_le_block l8,
          Assn.list_le_block l9, Assn.list_le_block l10, Assn.list_le_block rfl,
          Assn.free_le_block _ _, Assn.list_le_block rfl, Assn.free_le_block _ _,
          Assn.list_le_block l11, Assn.list_le_block l12]
    _ = Assn.block hp (lhRunSphLevelsSpace x) := by
        simp (disch := wr_omega) only [lhRunSphLv_block_glue]
        refine congrArg (Assn.block hp) ?_
        rw [hspace]
        wr_omega

end

end MinorDecomp
