module

public import MinorDecomp.Society.Frame
import MinorDecomp.Society.Stars
import MinorDecomp.Torso.AddChords
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import MinorDecomp.Wram.FastArithHook

/-!
# The annulus split of Lemma 8.7, Step 7

Step 7 of the proof of **Lemma 8.7 (Lifting through terminal partitions)** (Section 8) of M.
Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of
November 27, 2026) splits the frame along a frontier `D` into an outer rendition `R_new` and an
inner annulus `M_ann`:

* Peel `M.D_ext.map` on both sides of `FC.C_D` via `NodeMap.peel_to_side_of_cycle` to produce:
  - the **inner annulus map** `M_ann` between outer face `f_D_ann` (carrying `D`) and inner face
    `f_C_ann` (carrying `C`), together with the graph `P_ann` drawn in it;
  - the **outer disk map** `M_out` between `f_out_M` (carrying `Ω`) and `f_D_out` (carrying `D`).
* Partition the non-vortex cells of `M.R_M` into outer (`Side_out`) cells `ExtCells` (which contain
  no marks, no remaining-piece vertices or edges, and no dummy vertices) and inner cells absorbed
  into the new vortex cell `c_new` (whose terminals are `D` and whose absorbed non-vortex cells have
  all terminal pairs realized as edges of `P_ann`).
* Place the merged `ExtCells` into `M_out` (untouched `Side_out` triangles via
  `claim_8_A_triple_faces`, peeled bigons via `NodeMap.addEdge_bigon_and_shrunk`, and monogons via
  `NodeMap.addLoop`) together with `c_new` in `f_D_out`, giving a valid rendition `R_new` of
  `(I.M_graph, I.Ω)`.
* Deduce `4 ≤ D.length` (otherwise `R_new` would be an ordinary rendition of `(I.M_graph, I.Ω)`,
  contradicting `I.M_graph_hasProperCross`), so `R_new` is a cylindrical rendition of
  `(I.M_graph, I.Ω)` with vortex `c_new` on `D`.

This file records the outcome of this step as the structure `AnnulusSplit`, together with the
predicate `isDummyM` for the dummy vertices of `I.M_graph`.
-/

namespace MinorDecomp

@[expose] public section

/-- Helper predicate for the dummy vertices of `I.M_graph` (`I.C'` and old private vertices of
exterior `P_J` pieces). -/
def isDummyM (I : LiftInput) (v : ℕ) : Prop :=
  v ∈ I.C' ∨ (v < I.J.n ∧ ∃ j : Fin I.kExt, ∃ x < (I.PJext j).graph.n,
    I.A_J.emb I.extList[j] x = v ∧ v ∉ I.R)

/-- The outcome of Step 7, used by Step 8 (`LiftDepth.lean`) and Step 9 (`Lift.lean`): the
frontier vertex list `D`, the inner annulus `(M_ann, P_ann)`, and `R_new`. -/
structure AnnulusSplit (I : LiftInput) (M : MixedCylinder I) where
  D : List ℕ
  hD_nodup : D.Nodup
  hD_sub : ∀ v ∈ D, v ∈ M.V_ext
  hD_no_rem_priv : ∀ v ∈ D, ∀ i : Fin I.k, ¬ I.IsExteriorPiece i →
    v ∈ remVerts I i → v ∈ I.ports i
  hD4 : 4 ≤ D.length
  V_out : Finset ℕ
  V_in : Finset ℕ
  hV_out_sub : V_out ⊆ M.V_ext
  hV_in_sub : V_in ⊆ M.V_ext
  hV_inter : ∀ v, v ∈ V_out ∧ v ∈ V_in ↔ v ∈ D
  M_ann : NodeMap
  hMann_v : M_ann.IsValid
  hMann_χ : M_ann.eulerChar = 2
  hMann_nodes : ∀ v, M_ann.IsNode v ↔ v ∈ V_in
  f_D_ann : Fin M_ann.F
  f_C_ann : Fin M_ann.F
  hf_ann_ne : ¬ M_ann.SameFace f_D_ann f_C_ann
  hf_D_ann_app : M_ann.AppearsAround f_D_ann D
  hf_C_ann_app : M_ann.AppearsAround f_C_ann I.C
  hbreak_mark : ∀ i : Fin D.length, ∃ (z_b z_m : Fin M_ann.F) (m : ℕ),
    M_ann.SameFace z_b z_m ∧ ¬ M_ann.SameFace f_D_ann z_b ∧
    M_ann.lab z_b = some D[i] ∧ M_ann.lab z_m = some m ∧ IsMark I M m
  P_ann : Graph
  hP_ann_n : P_ann.n = I.M_graph.n
  hP_ann_valid : P_ann.IsValid
  hP_ann_drawn : ∀ u v, P_ann.adj.Adj u v →
    ∃ z : Fin M_ann.F, M_ann.lab z = some u ∧ M_ann.lab (M_ann.t0 z) = some v
  hP_ann_verts : ∀ u v, P_ann.adj.Adj u v → u ∈ V_in ∧ v ∈ V_in
  hmark_edge_in_P_ann : ∀ u v, M.E_ext.Adj u v → (IsMark I M u ∨ IsMark I M v) → P_ann.adj.Adj u v
  R_new : Rendition
  hR_new_rend : R_new.IsRendition ⟨I.M_graph, I.Ω⟩
  hR_new_cyl : R_new.IsCylindrical
  hR_new_nodes : ∀ v, R_new.map.IsNode v ↔ v ∈ V_out
  hR_new_vortex_ports : (R_new.cells[R_new.center]'hR_new_cyl.1).ports = D
  hR_new_ord_clean : ∀ idx : Fin R_new.cells.length, idx.1 ≠ R_new.center →
    (∀ v ∈ R_new.cells[idx].verts, ∀ i : Fin I.k, ¬ I.IsExteriorPiece i → v ∉ remVerts I i) ∧
    (∀ j ∈ R_new.cells[idx].edges, ∀ i : Fin I.k, ¬ I.IsExteriorPiece i → ¬ isRemEdgeM I i j) ∧
    (∀ j ∈ R_new.cells[idx].edges, j ∉ I.cE_M) ∧
    (∀ v ∈ R_new.cells[idx].verts, ¬ isDummyM I v)
  hR_new_vortex_edges : ∀ j ∈ (R_new.cells[R_new.center]'hR_new_cyl.1).edges,
    j ∈ I.cE_M ∨
    ∃ idx : Fin M.R_M.cells.length, idx.1 ≠ M.R_M.center ∧ j ∈ M.R_M.cells[idx].edges ∧
      (∀ u ∈ M.R_M.cells[idx].ports, u ∈ V_in) ∧
      (∀ u ∈ M.R_M.cells[idx].ports, ∀ v ∈ M.R_M.cells[idx].ports, u ≠ v → P_ann.adj.Adj u v)
  hrem_edges_in_vortex : ∀ i : Fin I.k, ¬ I.IsExteriorPiece i →
    ∀ j < I.M_graph.m, isRemEdgeM I i j → j ∈ (R_new.cells[R_new.center]'hR_new_cyl.1).edges
  hrem_verts_in_vortex : ∀ i : Fin I.k, ¬ I.IsExteriorPiece i →
    ∀ v, v ∈ remVerts I i → v ∈ (R_new.cells[R_new.center]'hR_new_cyl.1).verts
  hdummy_isolated_new : ∀ v, isDummyM I v →
    v ∉ D ∧ v ∉ V_out ∧
    ∀ j ∈ (R_new.cells[R_new.center]'hR_new_cyl.1).edges,
      ∀ h : j < I.M_graph.m, (I.M_graph.edge ⟨j, h⟩).1 ≠ v ∧ (I.M_graph.edge ⟨j, h⟩).2 ≠ v

end

public section

end

end MinorDecomp
