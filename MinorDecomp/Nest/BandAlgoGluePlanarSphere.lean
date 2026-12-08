/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoGlueHostRend
public import MinorDecomp.Nest.BandAlgoGluePlanarRef
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Glue procedures of the band programs: sphere word packing (`lpPackSphereWords`)

Packs a `PlanarSphereDet` into `lpSphereWords sp = encParts (lpSphereParts sp)` in time linear in
`(lpSphereWords sp).length`:

1. `lpEmitEnc3`: emits a 3-word literal part `[v0, v1, v2]` into `encParts ps` in `O(1)`.
2. `lpEmitSphereCells`: emits `sp.cells.map Cell.encode` as parts `j0 .. j0 + nc - 1` of
   `encParts ps` using `lcEmitCell`, in `O(|(cells.map Cell.encode).flatten| + 1)`.
3. `lpEmitSphereRefs`: emits `(List.range nc).map (lpRefWords sp)` as parts `j0 .. j0 + nc - 1` of
   `encParts ps` using `lpEmitRefWords`, in `O(|refs.flatten| + 1)`.
4. `lpPackSphereWords`: assembles `lpSphereWords sp = encParts (lpSphereParts sp)` at `pOut` and
   returns `(lpSphereWords sp).length`, in `O((lpSphereWords sp).length + 1)` time.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall

public section

/-! ## Pure indexing helpers for `lpSphereParts` -/

theorem lpSphereParts_length (sp : PlanarSphereDet) :
    (lpSphereParts sp).length = 3 + 2 * sp.cells.length + 2 * sp.D.length + sp.Γ.length := by
  simp only [lpSphereParts, List.length_append, List.length_cons, List.length_nil,
    List.length_map, List.length_range]
  wr_omega

theorem lpSphereParts_getD_0 (sp : PlanarSphereDet) :
    (lpSphereParts sp).getD 0 [] = sp.M.encode := rfl

theorem lpSphereParts_getD_1 (sp : PlanarSphereDet) :
    (lpSphereParts sp).getD 1 [] = [sp.fOpen, sp.fOut, sp.cells.length] := rfl

theorem lpSphereParts_getD_2 (sp : PlanarSphereDet) :
    (lpSphereParts sp).getD 2 [] = sp.ports := rfl

theorem lpSphereParts_getD_cell (sp : PlanarSphereDet) {k : ℕ} (hk : k < sp.cells.length) :
    (lpSphereParts sp).getD (3 + k) [] = (sp.cells[k]'hk).encode := by
  unfold lpSphereParts
  simp only [List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp only [List.length_cons, List.length_nil, show 3 + k - 3 = k by wr_omega]
  rw [List.getD_append _ _ _ _ (by simp; exact hk), List.getD_eq_getElem _ _ (by simp; exact hk),
    List.getElem_map]

theorem lpSphereParts_getD_ref (sp : PlanarSphereDet) {k : ℕ} (hk : k < sp.cells.length) :
    (lpSphereParts sp).getD (3 + sp.cells.length + k) [] = lpRefWords sp k := by
  unfold lpSphereParts
  simp only [List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (by simp; wr_omega)]
  simp only [List.length_cons, List.length_nil]
  rw [List.getD_append_right _ _ _ _ (by simp; wr_omega)]
  simp only [List.length_map, show 3 + sp.cells.length + k - 3 - sp.cells.length = k by wr_omega]
  rw [List.getD_append _ _ _ _ (by simp; exact hk), List.getD_eq_getElem _ _ (by simp; exact hk),
    List.getElem_map, List.getElem_range]

theorem lpSphereParts_getD_dVerts (sp : PlanarSphereDet) {i : ℕ} (hi : i < sp.D.length) :
    (lpSphereParts sp).getD (3 + 2 * sp.cells.length + i) [] = (sp.D[i]'hi).verts := by
  unfold lpSphereParts
  simp only [List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (by simp; wr_omega)]
  simp only [List.length_cons, List.length_nil]
  rw [List.getD_append_right _ _ _ _ (by simp; wr_omega)]
  simp only [List.length_map]
  rw [List.getD_append_right _ _ _ _ (by simp; wr_omega)]
  simp only [List.length_map, List.length_range,
    show 3 + 2 * sp.cells.length + i - 3 - sp.cells.length - sp.cells.length = i by wr_omega]
  rw [List.getD_append _ _ _ _ (by simp; exact hi), List.getD_eq_getElem _ _ (by simp; exact hi),
    List.getElem_map]

theorem lpSphereParts_getD_dEdges (sp : PlanarSphereDet) {i : ℕ} (hi : i < sp.D.length) :
    (lpSphereParts sp).getD (3 + 2 * sp.cells.length + sp.D.length + i) [] = (sp.D[i]'hi).edges := by
  unfold lpSphereParts
  simp only [List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (by simp; wr_omega)]
  simp only [List.length_cons, List.length_nil]
  rw [List.getD_append_right _ _ _ _ (by simp; wr_omega)]
  simp only [List.length_map]
  rw [List.getD_append_right _ _ _ _ (by simp; wr_omega)]
  simp only [List.length_map, List.length_range]
  rw [List.getD_append_right _ _ _ _ (by simp; wr_omega)]
  simp only [List.length_map,
    show 3 + 2 * sp.cells.length + sp.D.length + i - 3 - sp.cells.length - sp.cells.length -
      sp.D.length = i by wr_omega]
  rw [List.getD_append _ _ _ _ (by simp; exact hi), List.getD_eq_getElem _ _ (by simp; exact hi),
    List.getElem_map]

theorem lpSphereParts_getD_gamma (sp : PlanarSphereDet) {i : ℕ} (hi : i < sp.Γ.length) :
    (lpSphereParts sp).getD (3 + 2 * sp.cells.length + 2 * sp.D.length + i) [] = sp.Γ[i]'hi := by
  unfold lpSphereParts
  simp only [List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (by simp; wr_omega)]
  simp only [List.length_cons, List.length_nil]
  rw [List.getD_append_right _ _ _ _ (by simp; wr_omega)]
  simp only [List.length_map]
  rw [List.getD_append_right _ _ _ _ (by simp; wr_omega)]
  simp only [List.length_map, List.length_range]
  rw [List.getD_append_right _ _ _ _ (by simp; wr_omega)]
  simp only [List.length_map]
  rw [List.getD_append_right _ _ _ _ (by simp; wr_omega)]
  simp only [List.length_map,
    show 3 + 2 * sp.cells.length + 2 * sp.D.length + i - 3 - sp.cells.length - sp.cells.length -
      sp.D.length - sp.D.length = i by wr_omega]
  rw [List.getD_eq_getElem _ _ hi]

theorem lpSphereWords_length_decomp (sp : PlanarSphereDet) :
    (lpSphereWords sp).length =
      (lpSphereParts sp).length + 2 + sp.M.encode.length + 3 + sp.ports.length +
      (sp.cells.map Cell.encode).flatten.length +
      ((List.range sp.cells.length).map (lpRefWords sp)).flatten.length +
      (sp.D.map Cycle.verts).flatten.length +
      (sp.D.map Cycle.edges).flatten.length +
      sp.Γ.flatten.length := by
  unfold lpSphereWords
  rw [encParts_length, ← List.length_flatten]
  unfold lpSphereParts
  simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.length_append,
    List.length_cons, List.length_nil]
  wr_omega

end

/-! ## 1. `lpEmitEnc3`: emit a 3-word literal part -/

@[expose] public section

/-- Write `[v0, v1, v2]` as part `j` of `encParts ps` and return `cur + 3`. -/
wram_def lpEmitEnc3 (pOut, j, cur, v0, v1, v2) {
  mem[pOut + (j + 1)] := cur
  mem[pOut + cur] := v0
  mem[pOut + (cur + 1)] := v1
  mem[pOut + (cur + 2)] := v2
  return cur + 3
}

/-- Specification of `lpEmitEnc3`. -/
def lpEmitEnc3Spec (w : ℕ) : Spec (List (List ℕ) × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (ps, j, v0, v1, v2) args =>
    ⨆ (pOut : ℕ),
      ⌜args = [pOut, j, partStart ps j, v0, v1, v2] ∧
        j < ps.length ∧ ps.getD j [] = [v0, v1, v2] ∧
        pOut + (encParts ps).length < 2 ^ w ∧ v0 < 2 ^ w ∧ v1 < 2 ^ w ∧ v2 < 2 ^ w ∧ 3 < 2 ^ w⌝ *
      Assn.list pOut (l131EncHdrPref ps j) *
      Assn.list (pOut + (ps.length + 2)) (ps.take j).flatten *
      Assn.free (pOut + partStart ps j) ((encParts ps).length - partStart ps j)
  post := fun (ps, j, v0, v1, v2) args ret =>
    ⨆ (pOut : ℕ),
      ⌜args = [pOut, j, partStart ps j, v0, v1, v2] ∧ ret = partStart ps (j + 1)⌝ *
      Assn.list pOut (l131EncHdrPref ps (j + 1)) *
      Assn.list (pOut + (ps.length + 2)) (ps.take (j + 1)).flatten *
      Assn.free (pOut + partStart ps (j + 1)) ((encParts ps).length - partStart ps (j + 1))

/-- Cost of `lpEmitEnc3`: constant `60`. -/
def lpEmitEnc3Cost : ℕ := 60

end

set_option maxHeartbeats 4000000 in
public theorem lpEmitEnc3_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some lpEmitEnc3) :
    Meets w p fn ((lpEmitEnc3Spec w).withCost fun _ _ => lpEmitEnc3Cost) := by
  sep_enter x with hj heq hpOut hv0 hv1 hv2 hw3
  rcases x with ⟨ps, j, v0, v1, v2⟩
  dsimp only [lpEmitEnc3Cost] at *
  have hpsj : ps[j]'hj = [v0, v1, v2] := by rw [← List.getD_eq_getElem _ _ hj]; exact heq
  have hlen : (ps[j]'hj).length = 3 := by rw [hpsj]; rfl
  have hhdrL : (l131EncHdrPref ps j).length = ps.length + 2 := l131EncHdrPref_length ps (by wr_omega)
  have hps_succ : partStart ps (j + 1) = partStart ps j + 3 := by
    rw [partStart_succ ps hj, List.getD_eq_getElem _ _ hj, hlen]
  have hps_le : partStart ps (j + 1) ≤ (encParts ps).length := partStart_le_encParts ps (j + 1)
  have hps0_le : partStart ps j ≤ (encParts ps).length := partStart_le_encParts ps j
  sep_words
  sep_step
  rw [l131EncHdrPref_set_step ps (by wr_omega)]
  sep_apply (show Assn.free (pOut + partStart ps j) ((encParts ps).length - partStart ps j) =
      Assn.list (pOut + partStart ps j) (List.replicate 3 0) *
      Assn.free (pOut + partStart ps (j + 1)) ((encParts ps).length - partStart ps (j + 1)) by
    rw [← hlen]; exact assn_encParts_step pOut ps hj)
  sep_step
  sep_step
  sep_step
  sep_apply (show Assn.list (pOut + partStart ps j)
      ((((List.replicate 3 0).set 0 v0).set 1 v1).set 2 v2) =
      Assn.list (pOut + partStart ps j) (ps[j]'hj) by
    rw [hpsj]; rfl)
  sep_apply (assn_encParts_append_part pOut ps hj)
  sep_run

/-! ## 2. `lpEmitSphereCells`: emit `cells.map Cell.encode` into `encParts ps` -/

@[expose] public section

/-- Emit `cells.map Cell.encode` as parts `j0 .. j0 + nc - 1` of `encParts ps`, calling `lcEmitCell`,
and return `partStart ps (j0 + nc)`. -/
wram_def lpEmitSphereCells (emitCell : ℕ)
    (pOut, j0, cur0, nc, pFace, pPF, pPO, pVF, pVO, pEF, pEO) {
  cur := cur0
  for k in 0 .. nc {
    mem[pOut + (j0 + k + 1)] := cur
    fc := mem[pFace + k]
    d := emitCell(pPF, pPO, pVF, pVO, pEF, pEO, k, fc, pOut + cur, 0)
    cur := cur + d
  }
  return cur
}

/-- Input of `lpEmitSphereCells`. -/
structure EmitSphereCellsInput where
  ps : List (List ℕ)
  j0 : ℕ
  cells : List Cell

/-- Specification of `lpEmitSphereCells`. -/
def lpEmitSphereCellsSpec (w : ℕ) : Spec EmitSphereCellsInput where
  pre := fun x args =>
    let pL := x.cells.map Cell.ports
    let vL := x.cells.map Cell.verts
    let eL := x.cells.map Cell.edges
    ⨆ (pOut : ℕ) (pFace : ℕ) (pPF : ℕ) (pPO : ℕ) (pVF : ℕ) (pVO : ℕ) (pEF : ℕ) (pEO : ℕ),
      ⌜args = [pOut, x.j0, partStart x.ps x.j0, x.cells.length, pFace, pPF, pPO, pVF, pVO, pEF, pEO] ∧
        x.j0 + x.cells.length ≤ x.ps.length ∧
        (∀ k (hk : k < x.cells.length), x.ps.getD (x.j0 + k) [] = (x.cells[k]'hk).encode) ∧
        pOut + (encParts x.ps).length < 2 ^ w ∧ pFace + x.cells.length < 2 ^ w ∧
        pPF + pL.flatten.length < 2 ^ w ∧ pPO + x.cells.length + 1 < 2 ^ w ∧
        pVF + vL.flatten.length < 2 ^ w ∧ pVO + x.cells.length + 1 < 2 ^ w ∧
        pEF + eL.flatten.length < 2 ^ w ∧ pEO + x.cells.length + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pFace (x.cells.map Cell.face) *
      Assn.list pPF pL.flatten * Assn.list pPO (csrListOffs pL) *
      Assn.list pVF vL.flatten * Assn.list pVO (csrListOffs vL) *
      Assn.list pEF eL.flatten * Assn.list pEO (csrListOffs eL) *
      Assn.list pOut (l131EncHdrPref x.ps x.j0) *
      Assn.list (pOut + (x.ps.length + 2)) (x.ps.take x.j0).flatten *
      Assn.free (pOut + partStart x.ps x.j0) ((encParts x.ps).length - partStart x.ps x.j0)
  post := fun x args ret =>
    let pL := x.cells.map Cell.ports
    let vL := x.cells.map Cell.verts
    let eL := x.cells.map Cell.edges
    ⨆ (pOut : ℕ) (pFace : ℕ) (pPF : ℕ) (pPO : ℕ) (pVF : ℕ) (pVO : ℕ) (pEF : ℕ) (pEO : ℕ),
      ⌜args = [pOut, x.j0, partStart x.ps x.j0, x.cells.length, pFace, pPF, pPO, pVF, pVO, pEF, pEO] ∧
        ret = partStart x.ps (x.j0 + x.cells.length)⌝ *
      Assn.list pFace (x.cells.map Cell.face) *
      Assn.list pPF pL.flatten * Assn.list pPO (csrListOffs pL) *
      Assn.list pVF vL.flatten * Assn.list pVO (csrListOffs vL) *
      Assn.list pEF eL.flatten * Assn.list pEO (csrListOffs eL) *
      Assn.list pOut (l131EncHdrPref x.ps (x.j0 + x.cells.length)) *
      Assn.list (pOut + (x.ps.length + 2)) (x.ps.take (x.j0 + x.cells.length)).flatten *
      Assn.free (pOut + partStart x.ps (x.j0 + x.cells.length))
        ((encParts x.ps).length - partStart x.ps (x.j0 + x.cells.length))

/-- Cost of `lpEmitSphereCells`: linear in `(cells.map Cell.encode).flatten.length + 1`. -/
def lpEmitSphereCellsCost (cells : List Cell) : ℕ :=
  140 * (cells.map Cell.encode).flatten.length + 60

end

private lemma cell_encode_len_ge4 (c : Cell) :
    c.encode.length = c.ports.length + c.verts.length + c.edges.length + 4 := by
  simp [Cell.encode, encList]; wr_omega

private lemma cell_encode_step_cost (c : Cell) :
    lcEmitCellCost c + 50 ≤ 135 * c.encode.length := by
  unfold lcEmitCellCost
  have h := cell_encode_len_ge4 c
  wr_omega

private lemma cells_encode_ge4 (cells : List Cell) :
    4 * cells.length ≤ (cells.map Cell.encode).flatten.length := by
  induction cells with
  | nil => simp
  | cons a as ih =>
    have ha := cell_encode_len_ge4 a
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
    wr_omega

set_option maxHeartbeats 4000000 in
public theorem lpEmitSphereCells_meets {w : ℕ} {p : Program} {fn emitCell : ℕ}
    (hp : p.procs[fn]? = some (lpEmitSphereCells emitCell))
    (hemit : Meets w p emitCell ((lcEmitCellSpec w).withCost fun x _ =>
      lcEmitCellCost (x.cells.getD x.k emptyCell))) :
    Meets w p fn ((lpEmitSphereCellsSpec w).withCost fun x _ => lpEmitSphereCellsCost x.cells) := by
  sep_enter x with hlen hget hpOut hpFace hpPF hpPO hpVF hpVO hpEF hpEO hw1
  rcases x with ⟨ps, j0, cells⟩
  dsimp only [lpEmitSphereCellsCost] at *
  wr_set pL := cells.map Cell.ports
  wr_set vL := cells.map Cell.verts
  wr_set eL := cells.map Cell.edges
  have hpsL : ps.length + 2 ≤ (encParts ps).length := by rw [encParts_length]; wr_omega
  have h0 : ((cells.drop 0).map Cell.encode).flatten.length =
      (cells.map Cell.encode).flatten.length := by simp
  have h4le : 4 * cells.length ≤ (cells.map Cell.encode).flatten.length := cells_encode_ge4 cells
  sep_words
  sep_step
  sep_apply (show Assn.list pOut (l131EncHdrPref ps j0) *
      Assn.list (pOut + (ps.length + 2)) (ps.take j0).flatten *
      Assn.free (pOut + partStart ps j0) ((encParts ps).length - partStart ps j0) =
      Assn.list pOut (l131EncHdrPref ps (j0 + 0)) *
      Assn.list (pOut + (ps.length + 2)) (ps.take (j0 + 0)).flatten *
      Assn.free (pOut + partStart ps (j0 + 0)) ((encParts ps).length - partStart ps (j0 + 0)) by
    simp)
  sep_for (fun k (st : ℕ × ℕ) =>
    ⟨[pOut, j0, partStart ps j0, cells.length, pFace, pPF, pPO, pVF, pVO, pEF, pEO,
      partStart ps (j0 + k), k, st.1, st.2],
     k ≤ cells.length,
     135 * ((cells.drop k).map Cell.encode).flatten.length + 25,
     [Assn.list pFace (cells.map Cell.face),
      Assn.list pPF pL.flatten, Assn.list pPO (csrListOffs pL),
      Assn.list pVF vL.flatten, Assn.list pVO (csrListOffs vL),
      Assn.list pEF eL.flatten, Assn.list pEO (csrListOffs eL),
      Assn.list pOut (l131EncHdrPref ps (j0 + k)),
      Assn.list (pOut + (ps.length + 2)) (ps.take (j0 + k)).flatten,
      Assn.free (pOut + partStart ps (j0 + k)) ((encParts ps).length - partStart ps (j0 + k))]⟩)
    with ⟨fc0, d0⟩
  · have hk : k < cells.length := by wr_omega
    have hj : j0 + k < ps.length := by wr_omega
    have hps_k : ps[j0 + k]'hj = (cells[k]'hk).encode := by
      rw [← List.getD_eq_getElem _ _ hj]; exact hget k hk
    have hc_get : cells.getD k emptyCell = cells[k]'hk := List.getD_eq_getElem _ _ hk
    have hcL := cell_encode_len_ge4 (cells[k]'hk)
    have hhdrL : (l131EncHdrPref ps (j0 + k)).length = ps.length + 2 := l131EncHdrPref_length ps (by wr_omega)
    have hcur_eq : j0 + k + 1 = j0 + (k + 1) := by wr_omega
    have hps_succ : partStart ps (j0 + k + 1) = partStart ps (j0 + k) + (cells[k]'hk).encode.length := by
      rw [partStart_succ ps hj, List.getD_eq_getElem _ _ hj, hps_k]
    have hps_le : partStart ps (j0 + k + 1) ≤ (encParts ps).length := partStart_le_encParts ps _
    have hdrop : ((cells.drop k).map Cell.encode).flatten.length =
        (cells[k]'hk).encode.length + ((cells.drop (k + 1)).map Cell.encode).flatten.length := by
      rw [← List.cons_getElem_drop_succ (h := hk), List.map_cons, List.flatten_cons, List.length_append]
    have hstepC := cell_encode_step_cost (cells[k]'hk)
    sep_step
    rw [l131EncHdrPref_set_step ps (by wr_omega)]
    sep_step
    rw [List.getElem_map] at hfc; subst fc
    have hfcW : (cells[k]'hk).face < 2 ^ w := by
      have hm : (cells[k]'hk).face ∈ cells.map Cell.face :=
        List.mem_map.mpr ⟨cells[k]'hk, List.getElem_mem hk, rfl⟩
      exact (by assumption : ∀ v ∈ cells.map Cell.face, v < 2 ^ w) (cells[k]'hk).face hm
    sep_apply (show Assn.free (pOut + partStart ps (j0 + k)) ((encParts ps).length - partStart ps (j0 + k)) =
        Assn.list (pOut + partStart ps (j0 + k)) (([] : List ℕ) ++ List.replicate (cells[k]'hk).encode.length 0) *
        Assn.free (pOut + partStart ps (j0 + k + 1)) ((encParts ps).length - partStart ps (j0 + k + 1)) by
      simp only [List.nil_append]
      rw [← hps_k]; exact assn_encParts_step pOut ps hj)
    sep_apply (show Assn.list pPF pL.flatten = Assn.list pPF (pL.flatten ++ ([] : List ℕ)) by simp)
    sep_apply (show Assn.list pVF vL.flatten = Assn.list pVF (vL.flatten ++ ([] : List ℕ)) by simp)
    sep_apply (show Assn.list pEF eL.flatten = Assn.list pEF (eL.flatten ++ ([] : List ℕ)) by simp)
    have hpPF' : pPF + ((cells.map Cell.ports).flatten ++ []).length < 2 ^ w := by simpa [pL] using hpPF
    have hpVF' : pVF + ((cells.map Cell.verts).flatten ++ []).length < 2 ^ w := by simpa [vL] using hpVF
    have hpEF' : pEF + ((cells.map Cell.edges).flatten ++ []).length < 2 ^ w := by simpa [eL] using hpEF
    sep_step from (⟨cells, [], [], [], k, (cells[k]'hk).face, [], (cells[k]'hk).encode.length⟩ : LcEmitCellInput)
    sep_apply (show Assn.list pPF (pL.flatten ++ ([] : List ℕ)) = Assn.list pPF pL.flatten by simp)
    sep_apply (show Assn.list pVF (vL.flatten ++ ([] : List ℕ)) = Assn.list pVF vL.flatten by simp)
    sep_apply (show Assn.list pEF (eL.flatten ++ ([] : List ℕ)) = Assn.list pEF eL.flatten by simp)
    have hcellOut : Assn.list (pOut + partStart ps (j0 + k))
        ((([] : List ℕ) ++ (Cell.mk (cells.getD k emptyCell).ports (cells.getD k emptyCell).verts
          (cells.getD k emptyCell).edges (cells[k]'hk).face).encode) ++
          List.replicate ((cells[k]'hk).encode.length -
            (Cell.mk (cells.getD k emptyCell).ports (cells.getD k emptyCell).verts
              (cells.getD k emptyCell).edges (cells[k]'hk).face).encode.length) 0) =
        Assn.list (pOut + partStart ps (j0 + k)) (ps[j0 + k]'hj) := by
      rw [hc_get, show Cell.mk (cells[k]'hk).ports (cells[k]'hk).verts (cells[k]'hk).edges (cells[k]'hk).face =
        cells[k]'hk from rfl, Nat.sub_self, List.replicate_zero, List.nil_append, List.append_nil, hps_k]
    sep_apply hcellOut
    sep_apply (assn_encParts_append_part pOut ps hj)
    rw [hc_get]
    have hd_eq : d = (cells[k]'hk).encode.length := by
      rw [hd, hc_get]; simp only [List.length_nil, Nat.zero_add]
    have hps_succ' : partStart ps (j0 + k) + (cells[k]'hk).encode.length = partStart ps (j0 + (k + 1)) := by
      rw [← hcur_eq, hps_succ]
    subst hd_eq
    sep_step
  · sep_run

/-! ## 3. `lpEmitSphereRefs`: emit `(List.range nc).map (lpRefWords sp)` into `encParts ps` -/

@[expose] public section

/-- Emit `(List.range nc).map (lpRefWords sp)` as parts `j0 .. j0 + nc - 1` of `encParts ps`,
calling `lpEmitRefWords`, and return `partStart ps (j0 + nc)`. -/
wram_def lpEmitSphereRefs (emitRef : ℕ)
    (pOut, j0, cur0, nc, pPF, pPO, pFA, pFB, pChTab) {
  cur := cur0
  for k in 0 .. nc {
    mem[pOut + (j0 + k + 1)] := cur
    d := emitRef(pPF, pPO, pFA, pFB, pChTab, k, pOut + cur)
    cur := cur + d
  }
  return cur
}

/-- Input of `lpEmitSphereRefs`. -/
structure EmitSphereRefsInput where
  ps : List (List ℕ)
  j0 : ℕ
  sp : PlanarSphereDet
  chTab : List ℕ

/-- Specification of `lpEmitSphereRefs`. -/
def lpEmitSphereRefsSpec (w : ℕ) : Spec EmitSphereRefsInput where
  pre := fun x args =>
    let pL := x.sp.cells.map Cell.ports
    ⨆ (pOut : ℕ) (pPF : ℕ) (pPO : ℕ) (pFA : ℕ) (pFB : ℕ) (pChTab : ℕ),
      ⌜args = [pOut, x.j0, partStart x.ps x.j0, x.sp.cells.length, pPF, pPO, pFA, pFB, pChTab] ∧
        x.j0 + x.sp.cells.length ≤ x.ps.length ∧
        x.sp.faceAs.length = x.sp.cells.length ∧
        x.sp.faceBs.length = x.sp.cells.length ∧
        10 * x.sp.cells.length ≤ x.chTab.length ∧
        (∀ k < x.sp.cells.length, x.ps.getD (x.j0 + k) [] = lpRefWords x.sp k) ∧
        (∀ k < x.sp.cells.length, ∀ a ∈ (x.sp.cells.getD k emptyCell).ports,
          ∀ b ∈ (x.sp.cells.getD k emptyCell).ports,
            lpChordLookup10 x.chTab k a b = x.sp.chord k a b) ∧
        pOut + (encParts x.ps).length < 2 ^ w ∧
        pPF + pL.flatten.length < 2 ^ w ∧ pPO + (csrListOffs pL).length < 2 ^ w ∧
        pFA + x.sp.faceAs.length < 2 ^ w ∧ pFB + x.sp.faceBs.length < 2 ^ w ∧
        pChTab + x.chTab.length < 2 ^ w ∧ 10 < 2 ^ w⌝ *
      Assn.list pPF pL.flatten * Assn.list pPO (csrListOffs pL) *
      Assn.list pFA x.sp.faceAs * Assn.list pFB x.sp.faceBs * Assn.list pChTab x.chTab *
      Assn.list pOut (l131EncHdrPref x.ps x.j0) *
      Assn.list (pOut + (x.ps.length + 2)) (x.ps.take x.j0).flatten *
      Assn.free (pOut + partStart x.ps x.j0) ((encParts x.ps).length - partStart x.ps x.j0)
  post := fun x args ret =>
    let pL := x.sp.cells.map Cell.ports
    ⨆ (pOut : ℕ) (pPF : ℕ) (pPO : ℕ) (pFA : ℕ) (pFB : ℕ) (pChTab : ℕ),
      ⌜args = [pOut, x.j0, partStart x.ps x.j0, x.sp.cells.length, pPF, pPO, pFA, pFB, pChTab] ∧
        ret = partStart x.ps (x.j0 + x.sp.cells.length)⌝ *
      Assn.list pPF pL.flatten * Assn.list pPO (csrListOffs pL) *
      Assn.list pFA x.sp.faceAs * Assn.list pFB x.sp.faceBs * Assn.list pChTab x.chTab *
      Assn.list pOut (l131EncHdrPref x.ps (x.j0 + x.sp.cells.length)) *
      Assn.list (pOut + (x.ps.length + 2)) (x.ps.take (x.j0 + x.sp.cells.length)).flatten *
      Assn.free (pOut + partStart x.ps (x.j0 + x.sp.cells.length))
        ((encParts x.ps).length - partStart x.ps (x.j0 + x.sp.cells.length))

/-- Cost of `lpEmitSphereRefs`: linear in `((List.range nc).map (lpRefWords sp)).flatten.length + 1`. -/
def lpEmitSphereRefsCost (sp : PlanarSphereDet) : ℕ :=
  350 * ((List.range sp.cells.length).map (lpRefWords sp)).flatten.length + 60

end

private lemma refWords_len_ge2 (sp : PlanarSphereDet) (k : ℕ) : 2 ≤ (lpRefWords sp k).length := by
  rw [lpRefWords_length]; wr_omega

private lemma refWords_list_ge2 (sp : PlanarSphereDet) (m : ℕ) :
    2 * m ≤ ((List.range m).map (lpRefWords sp)).flatten.length := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := refWords_len_ge2 sp m
    rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
      List.flatten_singleton, List.length_append]
    wr_omega

set_option maxHeartbeats 4000000 in
public theorem lpEmitSphereRefs_meets {w : ℕ} {p : Program} {fn emitRef : ℕ}
    (hp : p.procs[fn]? = some (lpEmitSphereRefs emitRef))
    (href : Meets w p emitRef ((lpEmitRefWordsSpec w).withCost fun x _ => lpEmitRefWordsCost x.sp x.k)) :
    Meets w p fn ((lpEmitSphereRefsSpec w).withCost fun x _ => lpEmitSphereRefsCost x.sp) := by
  sep_enter x with hlen hFA hFB hch hget hagree hpOut hpPF hpPO hpFA hpFB hpCh h10
  rcases x with ⟨ps, j0, sp, chTab⟩
  dsimp only [lpEmitSphereRefsCost] at *
  wr_set pL := sp.cells.map Cell.ports
  wr_set refs := (List.range sp.cells.length).map (lpRefWords sp)
  have hrefsL : refs.length = sp.cells.length := by simp [refs]
  have hpsL : ps.length + 2 ≤ (encParts ps).length := by rw [encParts_length]; wr_omega
  have h0 : (refs.drop 0).flatten.length = refs.flatten.length := by simp
  have h2le : 2 * sp.cells.length ≤ refs.flatten.length := refWords_list_ge2 sp sp.cells.length
  sep_words
  sep_step
  sep_apply (show Assn.list pOut (l131EncHdrPref ps j0) *
      Assn.list (pOut + (ps.length + 2)) (ps.take j0).flatten *
      Assn.free (pOut + partStart ps j0) ((encParts ps).length - partStart ps j0) =
      Assn.list pOut (l131EncHdrPref ps (j0 + 0)) *
      Assn.list (pOut + (ps.length + 2)) (ps.take (j0 + 0)).flatten *
      Assn.free (pOut + partStart ps (j0 + 0)) ((encParts ps).length - partStart ps (j0 + 0)) by
    simp)
  sep_for (fun k (d0 : ℕ) =>
    ⟨[pOut, j0, partStart ps j0, sp.cells.length, pPF, pPO, pFA, pFB, pChTab,
      partStart ps (j0 + k), k, d0],
     k ≤ sp.cells.length,
     340 * (refs.drop k).flatten.length + 25,
     [Assn.list pPF pL.flatten, Assn.list pPO (csrListOffs pL),
      Assn.list pFA sp.faceAs, Assn.list pFB sp.faceBs, Assn.list pChTab chTab,
      Assn.list pOut (l131EncHdrPref ps (j0 + k)),
      Assn.list (pOut + (ps.length + 2)) (ps.take (j0 + k)).flatten,
      Assn.free (pOut + partStart ps (j0 + k)) ((encParts ps).length - partStart ps (j0 + k))]⟩)
    with d0
  · have hk : k < sp.cells.length := by wr_omega
    have hj : j0 + k < ps.length := by wr_omega
    have hps_k : ps[j0 + k]'hj = lpRefWords sp k := by
      rw [← List.getD_eq_getElem _ _ hj]; exact hget k hk
    have hhdrL : (l131EncHdrPref ps (j0 + k)).length = ps.length + 2 := l131EncHdrPref_length ps (by wr_omega)
    have hcur_eq : j0 + k + 1 = j0 + (k + 1) := by wr_omega
    have hps_succ : partStart ps (j0 + k + 1) = partStart ps (j0 + k) + (lpRefWords sp k).length := by
      rw [partStart_succ ps hj, List.getD_eq_getElem _ _ hj, hps_k]
    have hps_le : partStart ps (j0 + k + 1) ≤ (encParts ps).length := partStart_le_encParts ps _
    have hdrop : (refs.drop k).flatten.length =
        (lpRefWords sp k).length + (refs.drop (k + 1)).flatten.length := by
      have hrk : refs[k]'(by wr_omega) = lpRefWords sp k := by simp [refs]
      rw [← List.cons_getElem_drop_succ (h := by wr_omega), List.flatten_cons, List.length_append, hrk]
    have hge2 := refWords_len_ge2 sp k
    sep_step
    rw [l131EncHdrPref_set_step ps (by wr_omega)]
    sep_apply (show Assn.free (pOut + partStart ps (j0 + k)) ((encParts ps).length - partStart ps (j0 + k)) =
        Assn.free (pOut + partStart ps (j0 + k)) (lpRefWords sp k).length *
        Assn.free (pOut + partStart ps (j0 + k + 1)) ((encParts ps).length - partStart ps (j0 + k + 1)) by
      rw [← hps_k]; exact assn_encParts_step pOut ps hj)
    sep_step from (⟨sp, chTab, k⟩ : EmitRefWordsInput)
    sep_apply (show Assn.list (pOut + partStart ps (j0 + k)) (lpRefWords sp k) =
        Assn.list (pOut + partStart ps (j0 + k)) (ps[j0 + k]'hj) by rw [hps_k])
    sep_apply (assn_encParts_append_part pOut ps hj)
    subst d
    have hps_succ' : partStart ps (j0 + k) + (lpRefWords sp k).length = partStart ps (j0 + (k + 1)) := by
      rw [← hcur_eq, hps_succ]
    dsimp only [lpEmitRefWordsCost]
    sep_step
  · sep_run

/-! ## 4. `lpPackSphereWords`: encode a `PlanarSphereDet` into `lpSphereWords sp` -/

@[expose] public section

/-- Pack a `PlanarSphereDet` into `lpSphereWords sp = encParts (lpSphereParts sp)` at `pOut` and
return `(lpSphereWords sp).length`. -/
wram_def lpPackSphereWords (emitPart emitEnc3 emitCells emitRefs emitCsr : ℕ)
    (pSPtrs, pSMeta, pOut) {
  mLen := mem[pSMeta + 0]
  fOpen := mem[pSMeta + 1]
  fOut := mem[pSMeta + 2]
  portsLen := mem[pSMeta + 3]
  nc := mem[pSMeta + 4]
  nD := mem[pSMeta + 5]
  nG := mem[pSMeta + 6]
  nParts := 3 + 2 * nc + 2 * nD + nG
  mem[pOut + 0] := nParts
  cur := nParts + 2
  pMEnc := mem[pSPtrs + 0]
  cur := emitPart(pOut, 0, cur, pMEnc, 0, mLen)
  cur := emitEnc3(pOut, 1, cur, fOpen, fOut, nc)
  pPorts := mem[pSPtrs + 1]
  cur := emitPart(pOut, 2, cur, pPorts, 0, portsLen)
  pFace := mem[pSPtrs + 2]
  pPF := mem[pSPtrs + 3]
  pPO := mem[pSPtrs + 4]
  pVF := mem[pSPtrs + 5]
  pVO := mem[pSPtrs + 6]
  pEF := mem[pSPtrs + 7]
  pEO := mem[pSPtrs + 8]
  cur := emitCells(pOut, 3, cur, nc, pFace, pPF, pPO, pVF, pVO, pEF, pEO)
  pFA := mem[pSPtrs + 9]
  pFB := mem[pSPtrs + 10]
  pChTab := mem[pSPtrs + 11]
  cur := emitRefs(pOut, 3 + nc, cur, nc, pPF, pPO, pFA, pFB, pChTab)
  jD := 3 + 2 * nc
  pDvF := mem[pSPtrs + 12]
  pDvO := mem[pSPtrs + 13]
  cur := emitCsr(pOut, jD, cur, pDvF, pDvO, nD)
  pDeF := mem[pSPtrs + 14]
  pDeO := mem[pSPtrs + 15]
  cur := emitCsr(pOut, jD + nD, cur, pDeF, pDeO, nD)
  pGfF := mem[pSPtrs + 16]
  pGfO := mem[pSPtrs + 17]
  cur := emitCsr(pOut, jD + 2 * nD, cur, pGfF, pGfO, nG)
  mem[pOut + (nParts + 1)] := cur
  return cur
}

/-- Input of `lpPackSphereWords`: the sphere, its chord table, and the pointers to its tables
(the entries of the table at `pSPtrs`), so that the post speaks of the same tables as the pre. -/
structure PackSphereWordsInput where
  sp : PlanarSphereDet
  chTab : List ℕ
  pMEnc : ℕ
  pPorts : ℕ
  pFace : ℕ
  pPF : ℕ
  pPO : ℕ
  pVF : ℕ
  pVO : ℕ
  pEF : ℕ
  pEO : ℕ
  pFA : ℕ
  pFB : ℕ
  pChTab : ℕ
  pDvF : ℕ
  pDvO : ℕ
  pDeF : ℕ
  pDeO : ℕ
  pGfF : ℕ
  pGfO : ℕ

/-- Specification of `lpPackSphereWords`: writes `lpSphereWords x.sp = encParts (lpSphereParts x.sp)`
at `pOut` and returns its length. The tables stay where they are: their pointers are part of the
input `x`. -/
def lpPackSphereWordsSpec (w : ℕ) : Spec PackSphereWordsInput where
  pre := fun x args =>
    let sp := x.sp
    let pL := sp.cells.map Cell.ports
    let vL := sp.cells.map Cell.verts
    let eL := sp.cells.map Cell.edges
    let dvL := sp.D.map Cycle.verts
    let deL := sp.D.map Cycle.edges
    let pMEnc := x.pMEnc
    let pPorts := x.pPorts
    let pFace := x.pFace
    let pPF := x.pPF
    let pPO := x.pPO
    let pVF := x.pVF
    let pVO := x.pVO
    let pEF := x.pEF
    let pEO := x.pEO
    let pFA := x.pFA
    let pFB := x.pFB
    let pChTab := x.pChTab
    let pDvF := x.pDvF
    let pDvO := x.pDvO
    let pDeF := x.pDeF
    let pDeO := x.pDeO
    let pGfF := x.pGfF
    let pGfO := x.pGfO
    ⨆ (pSPtrs : ℕ) (pSMeta : ℕ) (pOut : ℕ),
      ⌜args = [pSPtrs, pSMeta, pOut] ∧
        sp.faceAs.length = sp.cells.length ∧
        sp.faceBs.length = sp.cells.length ∧
        10 * sp.cells.length ≤ x.chTab.length ∧
        (∀ k < sp.cells.length, ∀ a ∈ (sp.cells.getD k emptyCell).ports,
          ∀ b ∈ (sp.cells.getD k emptyCell).ports,
            lpChordLookup10 x.chTab k a b = sp.chord k a b) ∧
        pSPtrs + 18 < 2 ^ w ∧ pSMeta + 7 < 2 ^ w ∧
        pOut + (lpSphereWords sp).length < 2 ^ w ∧
        pMEnc + sp.M.encode.length < 2 ^ w ∧ pPorts + sp.ports.length < 2 ^ w ∧
        pFace + sp.cells.length < 2 ^ w ∧
        pPF + pL.flatten.length < 2 ^ w ∧ pPO + sp.cells.length + 1 < 2 ^ w ∧
        pVF + vL.flatten.length < 2 ^ w ∧ pVO + sp.cells.length + 1 < 2 ^ w ∧
        pEF + eL.flatten.length < 2 ^ w ∧ pEO + sp.cells.length + 1 < 2 ^ w ∧
        pFA + sp.faceAs.length < 2 ^ w ∧ pFB + sp.faceBs.length < 2 ^ w ∧
        pChTab + x.chTab.length < 2 ^ w ∧
        pDvF + dvL.flatten.length < 2 ^ w ∧ pDvO + (csrListOffs dvL).length < 2 ^ w ∧
        pDeF + deL.flatten.length < 2 ^ w ∧ pDeO + (csrListOffs deL).length < 2 ^ w ∧
        pGfF + sp.Γ.flatten.length < 2 ^ w ∧ pGfO + (csrListOffs sp.Γ).length < 2 ^ w ∧
        sp.fOpen < 2 ^ w ∧ sp.fOut < 2 ^ w ∧ 18 < 2 ^ w⌝ *
      Assn.list pSPtrs [pMEnc, pPorts, pFace, pPF, pPO, pVF, pVO, pEF, pEO,
        pFA, pFB, pChTab, pDvF, pDvO, pDeF, pDeO, pGfF, pGfO] *
      Assn.list pSMeta [sp.M.encode.length, sp.fOpen, sp.fOut, sp.ports.length,
        sp.cells.length, sp.D.length, sp.Γ.length] *
      Assn.list pMEnc sp.M.encode * Assn.list pPorts sp.ports *
      Assn.list pFace (sp.cells.map Cell.face) *
      Assn.list pPF pL.flatten * Assn.list pPO (csrListOffs pL) *
      Assn.list pVF vL.flatten * Assn.list pVO (csrListOffs vL) *
      Assn.list pEF eL.flatten * Assn.list pEO (csrListOffs eL) *
      Assn.list pFA sp.faceAs * Assn.list pFB sp.faceBs * Assn.list pChTab x.chTab *
      Assn.list pDvF dvL.flatten * Assn.list pDvO (csrListOffs dvL) *
      Assn.list pDeF deL.flatten * Assn.list pDeO (csrListOffs deL) *
      Assn.list pGfF sp.Γ.flatten * Assn.list pGfO (csrListOffs sp.Γ) *
      Assn.free pOut (lpSphereWords sp).length
  post := fun x args ret =>
    let sp := x.sp
    let pL := sp.cells.map Cell.ports
    let vL := sp.cells.map Cell.verts
    let eL := sp.cells.map Cell.edges
    let dvL := sp.D.map Cycle.verts
    let deL := sp.D.map Cycle.edges
    let pMEnc := x.pMEnc
    let pPorts := x.pPorts
    let pFace := x.pFace
    let pPF := x.pPF
    let pPO := x.pPO
    let pVF := x.pVF
    let pVO := x.pVO
    let pEF := x.pEF
    let pEO := x.pEO
    let pFA := x.pFA
    let pFB := x.pFB
    let pChTab := x.pChTab
    let pDvF := x.pDvF
    let pDvO := x.pDvO
    let pDeF := x.pDeF
    let pDeO := x.pDeO
    let pGfF := x.pGfF
    let pGfO := x.pGfO
    ⨆ (pSPtrs : ℕ) (pSMeta : ℕ) (pOut : ℕ),
      ⌜args = [pSPtrs, pSMeta, pOut] ∧ ret = (lpSphereWords sp).length⌝ *
      Assn.list pSPtrs [pMEnc, pPorts, pFace, pPF, pPO, pVF, pVO, pEF, pEO,
        pFA, pFB, pChTab, pDvF, pDvO, pDeF, pDeO, pGfF, pGfO] *
      Assn.list pSMeta [sp.M.encode.length, sp.fOpen, sp.fOut, sp.ports.length,
        sp.cells.length, sp.D.length, sp.Γ.length] *
      Assn.list pMEnc sp.M.encode * Assn.list pPorts sp.ports *
      Assn.list pFace (sp.cells.map Cell.face) *
      Assn.list pPF pL.flatten * Assn.list pPO (csrListOffs pL) *
      Assn.list pVF vL.flatten * Assn.list pVO (csrListOffs vL) *
      Assn.list pEF eL.flatten * Assn.list pEO (csrListOffs eL) *
      Assn.list pFA sp.faceAs * Assn.list pFB sp.faceBs * Assn.list pChTab x.chTab *
      Assn.list pDvF dvL.flatten * Assn.list pDvO (csrListOffs dvL) *
      Assn.list pDeF deL.flatten * Assn.list pDeO (csrListOffs deL) *
      Assn.list pGfF sp.Γ.flatten * Assn.list pGfO (csrListOffs sp.Γ) *
      Assn.list pOut (lpSphereWords sp)

/-- Cost of `lpPackSphereWords`: strictly linear in `(lpSphereWords sp).length + 1`. -/
def lpPackSphereWordsCost (sp : PlanarSphereDet) : ℕ :=
  420 * (lpSphereWords sp).length + 800

end

private lemma lpPackSphereWords_cost_le (nP mL pL cL rL nD dvL deL nG gL W : ℕ)
    (hW : W = nP + 2 + mL + 3 + pL + cL + rL + dvL + deL + gL)
    (hnP : 2 * nD + nG ≤ nP) :
    (45 * mL + 60) + 60 + (45 * pL + 60) + (140 * cL + 60) + (350 * rL + 60) +
    (45 * dvL + 120 * nD + 40) + (45 * deL + 120 * nD + 40) +
    (45 * gL + 120 * nG + 40) + 320 ≤ 420 * W + 800 := by
  wr_omega

set_option maxHeartbeats 8000000 in
public theorem lpPackSphereWords_meets {w : ℕ} {p : Program}
    {fn emitPart emitEnc3 emitCells emitRefs emitCsr : ℕ}
    (hp : p.procs[fn]? = some (lpPackSphereWords emitPart emitEnc3 emitCells emitRefs emitCsr))
    (hpart : Meets w p emitPart ((lpEmitEncPartSpec w).withCost fun x _ => lpEmitEncPartCost x.len))
    (henc3 : Meets w p emitEnc3 ((lpEmitEnc3Spec w).withCost fun _ _ => lpEmitEnc3Cost))
    (hcells : Meets w p emitCells ((lpEmitSphereCellsSpec w).withCost fun x _ => lpEmitSphereCellsCost x.cells))
    (hrefs : Meets w p emitRefs ((lpEmitSphereRefsSpec w).withCost fun x _ => lpEmitSphereRefsCost x.sp))
    (hcsr : Meets w p emitCsr ((lpEmitEncCsrSpec w).withCost fun x _ => lpEmitEncCsrCost x.ls)) :
    Meets w p fn ((lpPackSphereWordsSpec w).withCost fun x _ => lpPackSphereWordsCost x.sp) := by
  sep_enter x with hFA hFB hch hagree hpSP hpSM hpOut hpME hpPo hpFc hpPF hpPO hpVF hpVO
    hpEF hpEO hpFA hpFB hpCh hpDvF hpDvO hpDeF hpDeO hpGfF hpGfO hfo hft h18
  rcases x with ⟨sp, chTab, pMEnc, pPorts, pFace, pPF, pPO, pVF, pVO, pEF, pEO, pFA, pFB, pChTab,
    pDvF, pDvO, pDeF, pDeO, pGfF, pGfO⟩
  dsimp only [lpPackSphereWordsCost] at *
  wr_set ps := lpSphereParts sp with hpsdef
  wr_set pL := sp.cells.map Cell.ports
  wr_set vL := sp.cells.map Cell.verts
  wr_set eL := sp.cells.map Cell.edges
  wr_set dvL := sp.D.map Cycle.verts
  wr_set deL := sp.D.map Cycle.edges
  have hpsL : ps.length = 3 + 2 * sp.cells.length + 2 * sp.D.length + sp.Γ.length :=
    lpSphereParts_length sp
  have hW_eq : (lpSphereWords sp).length = (encParts ps).length := rfl
  have hW_decomp := lpSphereWords_length_decomp sp
  rw [← hpsdef] at hW_decomp
  have hps0 : partStart ps 0 = ps.length + 2 := partStart_zero ps
  have hpsFull : partStart ps ps.length = (encParts ps).length := partStart_full ps
  have hpPO_len : (csrListOffs (sp.cells.map Cell.ports)).length = sp.cells.length + 1 := by
    simp [csrListOffs]
  have hpPO' : pPO + (csrListOffs (sp.cells.map Cell.ports)).length < 2 ^ w := by wr_omega
  have hdvLen : dvL.length = sp.D.length := by simp [dvL]
  have hdeLen : deL.length = sp.D.length := by simp [deL]
  have hget0 : sp.M.encode = ps.getD 0 [] := (lpSphereParts_getD_0 sp).symm
  have hget1 : ps.getD 1 [] = [sp.fOpen, sp.fOut, sp.cells.length] := lpSphereParts_getD_1 sp
  have hget2 : sp.ports = ps.getD 2 [] := (lpSphereParts_getD_2 sp).symm
  have hgetC : ∀ k (hk : k < sp.cells.length), ps.getD (3 + k) [] = (sp.cells[k]'hk).encode :=
    fun k hk => lpSphereParts_getD_cell sp hk
  have hgetR : ∀ k (hk : k < sp.cells.length), ps.getD (3 + sp.cells.length + k) [] = lpRefWords sp k :=
    fun k hk => lpSphereParts_getD_ref sp hk
  have hgetDv : ∀ i (hi : i < dvL.length), ps.getD (3 + 2 * sp.cells.length + i) [] = dvL[i]'hi :=
    fun i hi => by
      have hiD : i < sp.D.length := by wr_omega
      simpa [dvL] using lpSphereParts_getD_dVerts sp hiD
  have hgetDe : ∀ i (hi : i < deL.length), ps.getD (3 + 2 * sp.cells.length + sp.D.length + i) [] = deL[i]'hi :=
    fun i hi => by
      have hiD : i < sp.D.length := by wr_omega
      simpa [deL] using lpSphereParts_getD_dEdges sp hiD
  have hgetG : ∀ i (hi : i < sp.Γ.length),
      ps.getD (3 + 2 * sp.cells.length + 2 * sp.D.length + i) [] = sp.Γ[i]'hi :=
    fun i hi => lpSphereParts_getD_gamma sp hi
  have hcost := lpPackSphereWords_cost_le ps.length sp.M.encode.length sp.ports.length
    (sp.cells.map Cell.encode).flatten.length
    ((List.range sp.cells.length).map (lpRefWords sp)).flatten.length
    sp.D.length dvL.flatten.length deL.flatten.length sp.Γ.length sp.Γ.flatten.length
    (lpSphereWords sp).length hW_decomp (by wr_omega)
  clear_value ps
  sep_words
  sep_step; subst mLen
  sep_step; subst fOpen
  sep_step; subst fOut
  sep_step; subst portsLen
  sep_step; subst nc
  sep_step; subst nD
  sep_step; subst nG
  sep_step; rw [← hpsL] at hnParts; subst nParts
  sep_apply (show Assn.free pOut (lpSphereWords sp).length =
      Assn.list pOut (List.replicate (ps.length + 2) 0) *
      Assn.free (pOut + partStart ps 0) ((encParts ps).length - partStart ps 0) by
    have h := assn_encParts_init pOut ps 0
    simpa [hW_eq] using h)
  sep_step
  rw [l131EncHdrPref_set_zero ps]
  sep_apply (show Assn.list pOut (l131EncHdrPref ps 0) =
      Assn.list pOut (l131EncHdrPref ps 0) *
      Assn.list (pOut + (ps.length + 2)) (ps.take 0).flatten by simp)
  sep_step; rw [← hps0] at hcur; subst cur
  sep_step; subst pMEnc_1
  sep_step from (⟨ps, 0, sp.M.encode, 0, sp.M.encode.length⟩ : EmitEncPartInput)
  sep_step from (ps, 1, sp.fOpen, sp.fOut, sp.cells.length)
  sep_step; subst pPorts_1
  sep_step from (⟨ps, 2, sp.ports, 0, sp.ports.length⟩ : EmitEncPartInput)
  sep_step; subst pFace_1
  sep_step; subst pPF_1
  sep_step; subst pPO_1
  sep_step; subst pVF_1
  sep_step; subst pVO_1
  sep_step; subst pEF_1
  sep_step; subst pEO_1
  sep_step from (⟨ps, 3, sp.cells⟩ : EmitSphereCellsInput)
  sep_step; subst pFA_1
  sep_step; subst pFB_1
  sep_step; subst pChTab_1
  sep_step from (⟨ps, 3 + sp.cells.length, sp, chTab⟩ : EmitSphereRefsInput)
  sep_step; subst jD
  have hjD_eq : 3 + sp.cells.length + sp.cells.length = 3 + 2 * sp.cells.length := by wr_omega
  rw [hjD_eq] at *
  subst cur_1
  sep_step; subst pDvF_1
  sep_step; subst pDvO_1
  sep_step from (⟨ps, 3 + 2 * sp.cells.length, dvL⟩ : EmitEncCsrInput)
  rw [hdvLen] at *
  subst cur_1
  sep_step; subst pDeF_1
  sep_step; subst pDeO_1
  sep_step from (⟨ps, 3 + 2 * sp.cells.length + sp.D.length, deL⟩ : EmitEncCsrInput)
  sep_step; subst pGfF_1
  sep_step; subst pGfO_1
  have hjG_eq : 3 + 2 * sp.cells.length + sp.D.length + sp.D.length =
      3 + 2 * sp.cells.length + 2 * sp.D.length := by wr_omega
  rw [hdeLen, hjG_eq] at *
  subst cur_1
  sep_step from (⟨ps, 3 + 2 * sp.cells.length + 2 * sp.D.length, sp.Γ⟩ : EmitEncCsrInput)
  have hfin_idx : 3 + 2 * sp.cells.length + 2 * sp.D.length + sp.Γ.length = ps.length := hpsL.symm
  rw [hfin_idx] at *
  subst cur_1
  have hhdrL : (l131EncHdrPref ps ps.length).length = ps.length + 2 := l131EncHdrPref_length ps (by wr_omega)
  sep_step
  rw [← hpsL, l131EncHdrPref_set_step ps le_rfl]
  sep_apply (assn_encParts_finish pOut ps)
  have hlpEq : encParts ps = lpSphereWords sp := by rw [hpsdef]; rfl
  rw [hlpEq]
  dsimp only [lpEmitEncPartCost, lpEmitEnc3Cost, lpEmitSphereCellsCost, lpEmitSphereRefsCost,
    lpEmitEncCsrCost]
  sep_run
  have hdvL' : dvL.length = sp.D.length := List.length_map ..
  have hdeL' : deL.length = sp.D.length := List.length_map ..
  wr_omega

end MinorDecomp
