/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLayersMain
public import MinorDecomp.Nest.BandAlgoPlanarRunTabs
public import MinorDecomp.Nest.BandAlgoPlanarRunSpheresFetch
import MinorDecomp.Nest.BandAlgoLetterCrossRunSphereFacts4
import MinorDecomp.Wram.FastArithHook

/-!
# The Masks of One Level of an Opening Sphere (`BandAlgoPlanarRunSpheresDefs`)

Stage (e) of the planar picture program peels two opening spheres off the refined band map. For
each sphere and each level `i < 3n + 2`, it then computes four masks of the vertices and edges of
the graph: those inside the level (`insideV`, `insideE`) and those of the core (`coreV`,
`coreE`). Only the core masks of the top level are kept. One call of `layerSideMasks` computes
the four masks of a level.

This file defines, on plain data, what such a call computes:

- `lpRunSphSide`: the side mask of a trace from the opening flag;
- `LpRunSphLvIn`: the data of the masks (the sphere map, its cells and their faces, the traces
  and the cycles of the levels), with the four masks `inV`, `inE`, `cV`, `cE` of a level;
- `LpRunSphLvIn.Ok i`: the facts that a call for level `i` needs;
- the lengths of the masks, and the fact that the two cycle masks agree
  (`lpRunSph_cycleMark_eq`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- The side mask of the trace `γ` of `M`, seen from the flag `fOpen` (empty if `fOpen` is not a
flag). -/
noncomputable def lpRunSphSide (M : NodeMap) (fOpen : ℕ) (γ : List ℕ) : List ℕ :=
  if h : fOpen < M.F then lcSideMaskDet M.toMap (lcFlagsFin M γ) ⟨fOpen, h⟩ else []

/-- The data of the level masks of an opening sphere: its map `M` with the opening flag `fOpen`,
its cells with their faces `faceAs`, the traces `Γs` and the cycles `Ds` of the levels, the
numbers `n`, `m` of vertices and edges of the graph, and the slot size `S`. -/
structure LpRunSphLvIn where
  M : NodeMap
  fOpen : ℕ
  cells : List Cell
  faceAs : List ℕ
  Γs : List (List ℕ)
  Ds : List Cycle
  n : ℕ
  m : ℕ
  S : ℕ

namespace LpRunSphLvIn

variable (y : LpRunSphLvIn)

/-- The side mask of level `j`. -/
noncomputable def side (j : ℕ) : List ℕ := lpRunSphSide y.M y.fOpen (y.Γs.getD j [])

/-- The vertices inside level `j`. -/
noncomputable def inV (j : ℕ) : List ℕ :=
  bandInsideVertMaskDet y.n y.M (y.side j) y.cells y.faceAs (y.Ds.getD j ⟨[], []⟩)

/-- The edges inside level `j`. -/
noncomputable def inE (j : ℕ) : List ℕ :=
  bandInsideEdgeMaskDet y.m (y.side j) y.cells y.faceAs (y.Ds.getD j ⟨[], []⟩)

/-- The core vertices of level `j`. -/
noncomputable def cV (j : ℕ) : List ℕ :=
  bandCoreVertMaskDet y.n y.M (y.side j)
    (cycleMarkArray y.M.toMap (lcFlagsFin y.M (y.Γs.getD j [])))
    y.cells y.faceAs

/-- The core edges of level `j`. -/
noncomputable def cE (j : ℕ) : List ℕ := bandCoreEdgeMaskDet y.m (y.side j) y.cells y.faceAs

/-- The facts that the call for level `i` needs. -/
structure Ok (i : ℕ) : Prop where
  hM : y.M.IsValid
  hfo : y.fOpen < y.M.F
  hiG : i < y.Γs.length
  hiD : i < y.Ds.length
  hG : ∀ z ∈ y.Γs.getD i [], z < y.M.F
  hD : (y.Ds.getD i ⟨[], []⟩).edges.length = (y.Ds.getD i ⟨[], []⟩).verts.length
  hfaL : y.faceAs.length = y.cells.length
  hfaF : ∀ u ∈ y.faceAs, u < y.M.F
  hSF : 2 * y.M.F ≤ y.S
  hSG : (y.Γs.getD i []).length ≤ y.S
  hSD : (y.Ds.getD i ⟨[], []⟩).verts.length ≤ y.S
  hSV : ((y.cells.map Cell.verts).flatten).length ≤ y.S
  hSE : ((y.cells.map Cell.edges).flatten).length ≤ y.S
  hSC : y.cells.length + 1 ≤ y.S

/-- The masks `f 0, …, f (k - 1)`, one after the other. -/
def flat (f : ℕ → List ℕ) (k : ℕ) : List ℕ := ((List.range k).map f).flatten

end LpRunSphLvIn

end

public section

theorem LpRunSphLvIn.flat_length {f : ℕ → List ℕ} {c : ℕ} (hf : ∀ j, (f j).length = c)
    (k : ℕ) : (LpRunSphLvIn.flat f k).length = k * c := by
  induction k with
  | zero => simp [LpRunSphLvIn.flat]
  | succ k ih =>
    simp only [LpRunSphLvIn.flat, List.range_succ, List.map_append, List.flatten_append,
      List.length_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil, hf] at ih ⊢
    rw [ih]; ring

/-- One more level of masks, at the end. -/
theorem LpRunSphLvIn.flat_snoc {f : ℕ → List ℕ} {c : ℕ} (hf : ∀ j, (f j).length = c)
    (p k : ℕ) :
    Assn.list p (LpRunSphLvIn.flat f k) * Assn.list (p + k * c) (f k) =
      Assn.list p (LpRunSphLvIn.flat f (k + 1)) := by
  have h : LpRunSphLvIn.flat f (k + 1) = LpRunSphLvIn.flat f k ++ f k := by
    simp [LpRunSphLvIn.flat, List.range_succ]
  rw [h, Assn.list_append, LpRunSphLvIn.flat_length hf]

/-- A fold that writes into a list keeps its length. -/
theorem lpRunSph_foldl_set_length {α : Type*} (xs : List α) (f : List ℕ → α → List ℕ)
    (hf : ∀ a x, (f a x).length = a.length) (acc : List ℕ) :
    (xs.foldl f acc).length = acc.length := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons, ih, hf]

private theorem mark_len (xs : List ℕ) (acc : List ℕ) :
    (xs.foldl (fun a v => if v < a.length then a.set v 1 else a) acc).length = acc.length :=
  lpRunSph_foldl_set_length xs _ (fun a v => by split_ifs <;> simp) acc

theorem bandInsideVertMaskDet_length (n : ℕ) (M : NodeMap) (side : List ℕ) (cells : List Cell)
    (faceAs : List ℕ) (D : Cycle) :
    (bandInsideVertMaskDet n M side cells faceAs D).length = n := by
  unfold bandInsideVertMaskDet
  dsimp only
  rw [mark_len, lpRunSph_foldl_set_length _ _ (fun a k => by split_ifs <;> simp [mark_len]),
    lpRunSph_foldl_set_length _ _ (fun a z => by split_ifs <;> simp), List.length_replicate]

theorem bandInsideEdgeMaskDet_length (m : ℕ) (side : List ℕ) (cells : List Cell)
    (faceAs : List ℕ) (D : Cycle) :
    (bandInsideEdgeMaskDet m side cells faceAs D).length = m := by
  unfold bandInsideEdgeMaskDet
  dsimp only
  rw [mark_len, lpRunSph_foldl_set_length _ _ (fun a k => by split_ifs <;> simp [mark_len]),
    List.length_replicate]

theorem bandCoreVertMaskDet_length (n : ℕ) (M : NodeMap) (side onC : List ℕ) (cells : List Cell)
    (faceAs : List ℕ) :
    (bandCoreVertMaskDet n M side onC cells faceAs).length = n := by
  unfold bandCoreVertMaskDet
  dsimp only
  rw [lpRunSph_foldl_set_length _ _ (fun a k => by split_ifs <;> simp [mark_len]),
    lpRunSph_foldl_set_length _ _ (fun a z => by split_ifs <;> simp), List.length_replicate]

theorem bandCoreEdgeMaskDet_length (m : ℕ) (side : List ℕ) (cells : List Cell)
    (faceAs : List ℕ) :
    (bandCoreEdgeMaskDet m side cells faceAs).length = m := by
  unfold bandCoreEdgeMaskDet
  dsimp only
  rw [lpRunSph_foldl_set_length _ _ (fun a k => by split_ifs <;> simp [mark_len]),
    List.length_replicate]

namespace LpRunSphLvIn

variable (y : LpRunSphLvIn)

theorem inV_length (j : ℕ) : (y.inV j).length = y.n := bandInsideVertMaskDet_length ..
theorem inE_length (j : ℕ) : (y.inE j).length = y.m := bandInsideEdgeMaskDet_length ..
theorem cV_length (j : ℕ) : (y.cV j).length = y.n := bandCoreVertMaskDet_length ..
theorem cE_length (j : ℕ) : (y.cE j).length = y.m := bandCoreEdgeMaskDet_length ..

end LpRunSphLvIn

theorem lpRunSph_getD_map_verts (Ds : List Cycle) (i : ℕ) :
    (Ds.map Cycle.verts).getD i [] = (Ds.getD i ⟨[], []⟩).verts := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
  cases Ds[i]? <;> rfl

theorem lpRunSph_getD_map_edges (Ds : List Cycle) (i : ℕ) :
    (Ds.map Cycle.edges).getD i [] = (Ds.getD i ⟨[], []⟩).edges := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
  cases Ds[i]? <;> rfl

/-- The cycle mark array of `layerSideMasks` is the on-cycle mask of the sphere. -/
theorem lpRunSph_cycleMark_eq {M : Map} (hM : M.IsClosed) (C : List (Fin M.F)) :
    cycleMarkArray M C = lcOnCycleMaskDet M C := by
  obtain ⟨hL, hz⟩ := cycleMarkArray_spec hM C
  apply List.ext_getElem (by rw [hL]; simp [lcOnCycleMaskDet])
  intro k h1 h2
  have hk : k < M.F := by rw [hL] at h1; exact h1
  have h3 := hz ⟨k, hk⟩
  rw [List.getD_eq_getElem _ _ h1] at h3
  classical
  have hO : (lcOnCycleMaskDet M C)[k]'h2 = if M.OnCycle C ⟨k, hk⟩ then 1 else 0 := by
    simp only [lcOnCycleMaskDet, List.getElem_ofFn]
  rw [hO]
  split_ifs with hc
  · rcases h3.2 with h0 | h1'
    · exact absurd (h3.1.mpr hc) (by rw [h0]; simp)
    · exact h1'
  · rcases h3.2 with h0 | h1'
    · exact h0
    · exact absurd (h3.1.mp (by rw [h1']; simp)) hc

end

end MinorDecomp
