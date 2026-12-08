module

public import MinorDecomp.Nest.TracedMap
public import MinorDecomp.Plane.CycleSides
public import MinorDecomp.Plane.NonAlternating
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Claim 10.A: Tracing grounded cycles, nests, inner/outer graphs, and orthogonal radial paths

This file formalizes the definitions and claims of the paragraph *"Trace a cycle through ordinary
cells"* (Section 10) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026), together with the definitions
from `[TW24, Definition 23]` and `[KTW, v2, Definitions 2.14, 2.16–2.17]`:

## Definitions
* `TracedMap.fullTrace`: the trace of a grounded cycle `C` through its actual nodes in order
  (splitting passages at all visited boundary nodes and taking the boundary arc avoiding the third
  terminal in each non-vortex cell).
* `TracedMap.stdTrack`: the standard nest track of `[KTW, Definition 2.14]`, using a single chord
  per maximal passage (bypassing any internal third terminal visited in a 3-terminal cell).
* `TracedMap.onDiskSide`, `TracedMap.onOuterSide`, `TracedMap.SeparatesCenter`: the two sides of a
  separating curve in the sphere map relative to `centerFlag` and `outerFlag`.
* `TracedMap.innerSubgraph` (`I_i`), `TracedMap.outerSubgraph` (`O_i`), and
  `TracedMap.closedInnerSubgraph` (`I_i ∪ C_i`).
* `TracedMap.IsNest`: a nest `C_1, …, C_s` of pairwise disjoint grounded cycles whose traces bound
  nested disks around `R.center` (`[TW24, Definition 23]`).
* `TracedMap.IsRadial`, `IsOrthogonalToCycle`, `TracedMap.IsOrthogonal`: radial paths from society
  vertices to `I_1` with no internal society vertex, and orthogonality to the nest
  (`[KTW, Definition 2.16]`).

## Main results (Claim 10.A)
* `TracedMap.fullTrace_isCycle`, `TracedMap.fullTrace_labs`, `TracedMap.stdTrack_isCycle`,
  `TracedMap.stdTrack_labs`: a grounded cycle yields a simple closed curve (`Map.IsCycle`) through
  its actual nodes (resp. transition nodes) in order.
* `TracedMap.fullTrace_disjoint`: disjoint grounded cycles yield
  vertex- and edge-disjoint curves.
* `TracedMap.inner_outer_partition`: each cell lies on one side; `(I, O)` partitions all edges and
  shares exactly the track nodes, with `S.sites ⊆ V(O)` and `R.center ⊆ I`.
* `TracedMap.stdTrack_sameFaceSide_iff`: changing from `fullTrace` to `stdTrack` preserves the
  side of every face outside bypassed 3-terminal triangles, in particular `outerFlag`, `centerFlag`,
  and every disjoint grounded cycle / layer.
* `TracedMap.orthogonal_prefix_in_outer`, `TracedMap.orthogonal_suffix_in_inner`,
  `TracedMap.coterminal_includes_prefix`: for an orthogonal radial path, its prefix through its
  first contact with `C_i` in the original graph lies in `O_i`, its contact is a subpath of `C_i`,
  after its contact it stays in `I_i`, and coterminality on `O_i` includes each such prefix in full
  and accounts for every vertex and edge outside `I_i ∪ C_i`.
-/

namespace MinorDecomp

/-! ## Helpers on cyclic positions of a grounded cycle -/

@[expose] public section

/-- The list of positions `k : Fin C.verts.length` where `C.verts[k]` is a node of `R.map`. -/
noncomputable def nodePositions (R : Rendition) (C : Cycle) : List (Fin C.verts.length) := by
  classical
  exact (List.finRange C.verts.length).filter (fun k => decide (R.map.IsNode (C.verts[k.1]'k.2)))

/-- The list of transition positions `k : Fin C.verts.length` of a cycle `C`. -/
noncomputable def transPositions {S : Society} {R : Rendition} (hR : R.IsRendition S)
    {C : Cycle} (hC : C.IsCycleIn S.graph) : List (Fin C.verts.length) := by
  classical
  exact (List.finRange C.verts.length).filter (fun k => decide (Rendition.IsTransitionPos hR hC k))

/-- A grounded cycle `C` has a *bypassed 3-terminal passage* in cell `i` when `C` visits a boundary
node internally during its maximal passage through cell `i` (i.e. a node of `C` whose incoming and
outgoing edges both lie in cell `i`, Section 10). -/
def IsBypassedCell {S : Society} {R : Rendition} (hR : R.IsRendition S)
    {C : Cycle} (hG : Rendition.IsGrounded S R C) (i : Fin R.cells.length) : Prop :=
  ∃ k : Fin C.verts.length, ¬ Rendition.IsTransitionPos hR hG.1 k ∧
    R.map.IsNode (C.verts[k.1]'k.2) ∧
    Rendition.cycleCellAt hR hG.1 k.1 = i

end

private theorem mem_nodePositions_iff (R : Rendition) (C : Cycle) (k : Fin C.verts.length) :
    k ∈ nodePositions R C ↔ R.map.IsNode (C.verts[k.1]'k.2) := by
  classical
  unfold nodePositions
  simp

private theorem mem_transPositions_iff {S : Society} {R : Rendition} (hR : R.IsRendition S)
    {C : Cycle} (hC : C.IsCycleIn S.graph) (k : Fin C.verts.length) :
    k ∈ transPositions hR hC ↔ Rendition.IsTransitionPos hR hC k := by
  classical
  unfold transPositions
  simp

private theorem nodePositions_map_verts (R : Rendition) (C : Cycle) :
    (nodePositions R C).map (fun k => C.verts[k.1]'k.2) = Rendition.cycleNodes R C := by
  classical
  unfold nodePositions Rendition.cycleNodes
  have hmap : C.verts = (List.finRange C.verts.length).map (fun k => C.verts[k.1]'k.2) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2; simp
  conv_rhs => rw [hmap, List.filter_map]
  rfl

private theorem transPositions_map_verts {S : Society} {R : Rendition} (hR : R.IsRendition S)
    {C : Cycle} (hC : C.IsCycleIn S.graph) :
    (transPositions hR hC).map (fun k => C.verts[k.1]'k.2) = Rendition.transitionNodes hR hC := by
  classical
  unfold transPositions Rendition.transitionNodes
  rfl

private theorem nodePositions_strictMono (R : Rendition) (C : Cycle) :
    (nodePositions R C).Pairwise (· < ·) := by
  classical
  unfold nodePositions
  exact List.Pairwise.filter _ (List.pairwise_lt_finRange C.verts.length)

private theorem transPositions_strictMono {S : Society} {R : Rendition} (hR : R.IsRendition S)
    {C : Cycle} (hC : C.IsCycleIn S.graph) :
    (transPositions hR hC).Pairwise (· < ·) := by
  classical
  unfold transPositions
  exact List.Pairwise.filter _ (List.pairwise_lt_finRange C.verts.length)

/-- Cyclic forward distance from `a` to `b` modulo `L`. -/
private def cycDist (L a b : ℕ) : ℕ :=
  if a < b then b - a else b + L - a

private theorem cycDist_pos {L a b : ℕ} (ha : a < L) (hb : b < L) (hne : a ≠ b) :
    0 < cycDist L a b := by
  unfold cycDist; split_ifs <;> omega

private theorem cycDist_lt {L a b : ℕ} (ha : a < L) (hb : b < L) (hne : a ≠ b) :
    cycDist L a b < L := by
  unfold cycDist; split_ifs <;> omega

private theorem add_cycDist_mod {L a b : ℕ} (ha : a < L) (hb : b < L) :
    (a + cycDist L a b) % L = b := by
  unfold cycDist
  split_ifs with h
  · have : a + (b - a) = b := by omega
    rw [this, Nat.mod_eq_of_lt hb]
  · have : a + (b + L - a) = b + L := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hb]

/-- For a strictly increasing list `ps` of positions in `Fin L` containing every position
satisfying `P`, no position strictly cyclically between `ps[r]` and `ps[(r + 1) % ps.length]`
satisfies `P`. -/
private theorem no_pred_between_consecutive {L : ℕ} (hL : 0 < L) (P : Fin L → Prop)
    (ps : List (Fin L)) (hpw : ps.Pairwise (· < ·)) (hmem : ∀ k : Fin L, P k → k ∈ ps)
    (r : ℕ) (hr : r < ps.length) (h2 : 2 ≤ ps.length) :
    let a := ps[r]'hr
    let b := ps[(r + 1) % ps.length]'(Nat.mod_lt _ (by omega))
    a ≠ b ∧ ∀ d, 0 < d → d < cycDist L a.1 b.1 →
      ¬ P ⟨(a.1 + d) % L, Nat.mod_lt _ hL⟩ := by
  intro a b
  have hnd : ps.Nodup := hpw.imp (fun h => ne_of_lt h)
  have hr_ne : r ≠ (r + 1) % ps.length := by
    by_cases hlast : r + 1 = ps.length
    · rw [hlast, Nat.mod_self]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hab : a ≠ b := fun h => hr_ne ((List.Nodup.getElem_inj_iff hnd).mp h)
  refine ⟨hab, fun d hd0 hdlt hP => ?_⟩
  let m : Fin L := ⟨(a.1 + d) % L, Nat.mod_lt _ hL⟩
  have hm_mem : m ∈ ps := hmem m hP
  rcases List.mem_iff_getElem.mp hm_mem with ⟨q, hq, hqm⟩
  have hord : ∀ i j (hi : i < ps.length) (hj : j < ps.length), i < j → ps[i]'hi < ps[j]'hj :=
    fun i j hi hj hij => List.pairwise_iff_getElem.mp hpw i j hi hj hij
  by_cases hlast : r + 1 < ps.length
  · have hb_eq : b = ps[r + 1]'hlast := by
      dsimp only [b]; congr 1; exact Nat.mod_eq_of_lt hlast
    have hab_lt : a.1 < b.1 := by
      have := hord r (r + 1) hr hlast (by omega)
      simpa [a, hb_eq] using this
    have hcd : cycDist L a.1 b.1 = b.1 - a.1 := by unfold cycDist; simp [hab_lt]
    have hm_val : m.1 = a.1 + d := by
      dsimp only [m]
      have haL := a.2; have hbL := b.2
      exact Nat.mod_eq_of_lt (by omega)
    have hgt : a < m := show a.1 < m.1 by rw [hm_val]; omega
    have hlt : m < b := show m.1 < b.1 by rw [hm_val]; omega
    have hq_gt : r < q := by
      by_contra hle
      rcases eq_or_lt_of_le (Nat.le_of_not_lt hle) with rfl | hlt'
      · exact ne_of_lt hgt hqm
      · exact lt_asymm hgt (hqm ▸ hord q r hq hr hlt')
    have hq_lt : q < r + 1 := by
      by_contra hle
      rcases eq_or_lt_of_le (Nat.le_of_not_lt hle) with rfl | hlt'
      · exact ne_of_lt hlt (hqm.symm.trans hb_eq.symm)
      · exact lt_asymm hlt (by rw [← hqm, hb_eq]; exact hord (r + 1) q hlast hq hlt')
    omega
  · -- `r = ps.length - 1`, so `b = ps[0] < ps[r] = a`.
    have hr_end : r = ps.length - 1 := by omega
    have hb_eq : b = ps[0]'(by omega) := by
      dsimp only [b]; congr 1
      have : r + 1 = ps.length := by omega
      rw [this, Nat.mod_self]
    have hba_lt : b.1 < a.1 := by
      have := hord 0 r (by omega) hr (by omega)
      simpa [a, hb_eq] using this
    have hcd : cycDist L a.1 b.1 = b.1 + L - a.1 := by
      unfold cycDist; simp [show ¬ a.1 < b.1 by omega]
    by_cases hwrap : a.1 + d < L
    · have hm_val : m.1 = a.1 + d := Nat.mod_eq_of_lt hwrap
      have hgt : a < m := show a.1 < m.1 by rw [hm_val]; omega
      have hq_le : q ≤ r := by omega
      rcases eq_or_lt_of_le hq_le with rfl | hlt'
      · exact ne_of_lt hgt hqm
      · exact lt_asymm hgt (hqm ▸ hord q r hq hr hlt')
    · have hm_val : m.1 = a.1 + d - L := by
        dsimp only [m]
        have hs : a.1 + d = (a.1 + d - L) + L := by omega
        conv_lhs => rw [hs]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by have := a.2; have := b.2; omega)]
      have hlt : m < b := show m.1 < b.1 by rw [hm_val]; have := a.2; have := b.2; omega
      rcases Nat.eq_zero_or_pos q with rfl | hpos
      · exact ne_of_lt hlt (hqm.symm.trans hb_eq.symm)
      · exact lt_asymm hlt (by rw [← hqm, hb_eq]; exact hord 0 q (by omega) hq hpos)

/-- For a consecutive pair of node (or transition) positions `a, b` of a grounded cycle `C`
avoiding `R.center`, all edges strictly from `a` to `b` lie in the same non-vortex cell
`i ≠ R.center`, and both `C.verts[a]` and `C.verts[b]` are distinct terminals of cell `i`. -/
private theorem segment_cell_ports {S : Society} {R : Rendition} (hR : R.IsRendition S)
    {C : Cycle} (hG : Rendition.IsGrounded S R C) (hAv : Rendition.AvoidsCenter R C)
    {a b : Fin C.verts.length} (hab : a ≠ b)
    (ha_node : R.map.IsNode (C.verts[a.1]'a.2)) (hb_node : R.map.IsNode (C.verts[b.1]'b.2))
    (hno : ∀ d, 0 < d → d < cycDist C.verts.length a.1 b.1 →
      ¬ Rendition.IsTransitionPos hR hG.1 ⟨(a.1 + d) % C.verts.length, Nat.mod_lt _ hG.1.1⟩) :
    let i := Rendition.cycleCellAt hR hG.1 a.1
    i.1 ≠ R.center ∧
    C.verts[a.1]'a.2 ≠ C.verts[b.1]'b.2 ∧
    C.verts[a.1]'a.2 ∈ R.cells[i].ports ∧
    C.verts[b.1]'b.2 ∈ R.cells[i].ports ∧
    ∀ d, d < cycDist C.verts.length a.1 b.1 → Rendition.cycleCellAt hR hG.1 (a.1 + d) = i := by
  intro i
  have hC := hG.1
  have hL : 0 < C.verts.length := hC.1
  have hsame : ∀ d, d < cycDist C.verts.length a.1 b.1 →
      Rendition.cycleCellAt hR hC (a.1 + d) = i :=
    Rendition.same_cell_between_transitions hR hC a.1 (cycDist C.verts.length a.1 b.1) hno
  have hi_ne : i.1 ≠ R.center := by
    intro hctr
    have hlt : R.center < R.cells.length := hctr ▸ i.2
    have hm := Rendition.cellOfEdge_mem hR (hC.edge_lt ⟨a.1, hC.2.1.symm ▸ a.2⟩)
    have hce : Rendition.cellOfEdge hR (hC.edge_lt ⟨a.1, hC.2.1.symm ▸ a.2⟩) = i :=
      (Rendition.cycleCellAt_eq_of_lt hR hC a.2).symm
    have hfin : i = ⟨R.center, hlt⟩ := Fin.ext hctr
    simp only [hce, hfin] at hm
    exact hAv hlt _ (List.getElem_mem _) hm
  have hv_ne : C.verts[a.1]'a.2 ≠ C.verts[b.1]'b.2 :=
    fun h => hab (Fin.ext ((List.Nodup.getElem_inj_iff hC.2.2.1).mp h))
  have ha_cell : C.verts[a.1]'a.2 ∈ R.cells[i].verts := by
    have hm := (Rendition.cycleCellAt_ends_mem hR hC a.1).1
    have hmod : a.1 % C.verts.length = a.1 := Nat.mod_eq_of_lt a.2
    simp only [hmod] at hm
    exact hm
  have hcd_pos : 0 < cycDist C.verts.length a.1 b.1 := cycDist_pos a.2 b.2 (fun h => hab (Fin.ext h))
  have hb_cell : C.verts[b.1]'b.2 ∈ R.cells[i].verts := by
    have hprev_same : Rendition.cycleCellAt hR hC (a.1 + (cycDist C.verts.length a.1 b.1 - 1)) = i :=
      hsame (cycDist C.verts.length a.1 b.1 - 1) (by omega)
    have hm := (Rendition.cycleCellAt_ends_mem hR hC (a.1 + (cycDist C.verts.length a.1 b.1 - 1))).2
    have hmod : (a.1 + (cycDist C.verts.length a.1 b.1 - 1) + 1) % C.verts.length = b.1 := by
      have : a.1 + (cycDist C.verts.length a.1 b.1 - 1) + 1 = a.1 + cycDist C.verts.length a.1 b.1 := by omega
      rw [this, add_cycDist_mod a.2 b.2]
    simp only [hprev_same, hmod] at hm
    exact hm
  exact ⟨hi_ne, hv_ne,
    hR.node_in_cell_is_port (List.getElem_mem i.2) ha_cell ha_node,
    hR.node_in_cell_is_port (List.getElem_mem i.2) hb_cell hb_node,
    hsame⟩

/-! ## Public definitions: traces, sides, inner/outer graphs, nests, radial paths, orthogonality -/

@[expose] public section

namespace TracedMap

/-- The trace of a grounded cycle `C` (avoiding `R.center`) through its actual nodes in order
(Section 10): each segment between consecutive visited nodes in cell `i` is
replaced by the boundary-arc chord `(T.cellData i hi).chord x y`. -/
noncomputable def fullTrace {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) {C : Cycle} (hG : Rendition.IsGrounded S R C)
    (hAv : Rendition.AvoidsCenter R C) : List (Fin T.map.F) :=
  let ps := nodePositions R C
  List.ofFn fun idx : Fin ps.length =>
    let a := ps[idx]
    let b := ps[(idx.1 + 1) % ps.length]'(Nat.mod_lt _ (Fin.pos idx))
    let i := Rendition.cycleCellAt hR hG.1 a.1
    have hi : i.1 ≠ R.center := by
      intro hctr
      have hlt : R.center < R.cells.length := hctr ▸ i.2
      have hm := Rendition.cellOfEdge_mem hR (hG.1.edge_lt ⟨a.1, hG.1.2.1.symm ▸ a.2⟩)
      have hce : Rendition.cellOfEdge hR (hG.1.edge_lt ⟨a.1, hG.1.2.1.symm ▸ a.2⟩) = i :=
        (Rendition.cycleCellAt_eq_of_lt hR hG.1 a.2).symm
      have hfin : i = ⟨R.center, hlt⟩ := Fin.ext hctr
      simp only [hce, hfin] at hm
      exact hAv hlt _ (List.getElem_mem _) hm
    (T.cellData i hi).chord (C.verts[a.1]'a.2) (C.verts[b.1]'b.2)

/-- The standard nest track of a grounded cycle `C` (avoiding `R.center`), bypassing internal
third terminals of maximal passages (`[KTW, Definition 2.14]`). -/
noncomputable def stdTrack {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) {C : Cycle} (hG : Rendition.IsGrounded S R C)
    (hAv : Rendition.AvoidsCenter R C) : List (Fin T.map.F) :=
  let ps := transPositions hR hG.1
  List.ofFn fun idx : Fin ps.length =>
    let a := ps[idx]
    let b := ps[(idx.1 + 1) % ps.length]'(Nat.mod_lt _ (Fin.pos idx))
    let i := Rendition.cycleCellAt hR hG.1 a.1
    have hi : i.1 ≠ R.center := by
      intro hctr
      have hlt : R.center < R.cells.length := hctr ▸ i.2
      have hm := Rendition.cellOfEdge_mem hR (hG.1.edge_lt ⟨a.1, hG.1.2.1.symm ▸ a.2⟩)
      have hce : Rendition.cellOfEdge hR (hG.1.edge_lt ⟨a.1, hG.1.2.1.symm ▸ a.2⟩) = i :=
        (Rendition.cycleCellAt_eq_of_lt hR hG.1 a.2).symm
      have hfin : i = ⟨R.center, hlt⟩ := Fin.ext hctr
      simp only [hce, hfin] at hm
      exact hAv hlt _ (List.getElem_mem _) hm
    (T.cellData i hi).chord (C.verts[a.1]'a.2) (C.verts[b.1]'b.2)

/-- The set of graph vertices labeling the flags of a cycle `Γ` in `T.map`. -/
def trackNodes {S : Society} {R : Rendition} (T : TracedMap S R) (Γ : List (Fin T.map.F)) :
    Set ℕ :=
  {v | ∃ c ∈ Γ, T.map.lab c = some v}

/-- Flag `z` lies on the disk (`centerFlag`) side of curve `Γ`. -/
def onDiskSide {S : Society} {R : Rendition} (T : TracedMap S R) (Γ : List (Fin T.map.F))
    (z : Fin T.map.F) : Prop :=
  T.map.SameFaceSide Γ z T.centerFlag

/-- Flag `z` lies on the outer (`outerFlag`) side of curve `Γ`. -/
def onOuterSide {S : Society} {R : Rendition} (T : TracedMap S R) (Γ : List (Fin T.map.F))
    (z : Fin T.map.F) : Prop :=
  T.map.SameFaceSide Γ z T.outerFlag

/-- Curve `Γ` separates `centerFlag` from `outerFlag`. -/
def SeparatesCenter {S : Society} {R : Rendition} (T : TracedMap S R) (Γ : List (Fin T.map.F)) :
    Prop :=
  ¬ T.map.SameFaceSide Γ T.centerFlag T.outerFlag

/-- The inner graph `I` of a separating curve `Γ`: the track nodes, all vertices
and edges of cells whose shrunk disk lies on the disk side of `Γ`, and any isolated node lying on
the disk side of `Γ`. -/
def innerSubgraph {S : Society} {R : Rendition} (T : TracedMap S R)
    (arcChoice : Fin R.cells.length → Bool) (Γ : List (Fin T.map.F)) : Subgraph where
  verts :=
    T.trackNodes Γ ∪
    {v | ∃ i : Fin R.cells.length, T.onDiskSide Γ (T.shrunkFace arcChoice i) ∧ v ∈ R.cells[i].verts} ∪
    {v | ∃ z : Fin T.map.F, T.map.lab z = some v ∧ T.onDiskSide Γ z}
  edges :=
    {e | ∃ i : Fin R.cells.length, T.onDiskSide Γ (T.shrunkFace arcChoice i) ∧ e ∈ R.cells[i].edges}

/-- The outer graph `O` of a separating curve `Γ`: the track nodes, all vertices
and edges of cells whose shrunk disk lies on the outer side of `Γ`, and any isolated node lying on
the outer side of `Γ`. -/
def outerSubgraph {S : Society} {R : Rendition} (T : TracedMap S R)
    (arcChoice : Fin R.cells.length → Bool) (Γ : List (Fin T.map.F)) : Subgraph where
  verts :=
    T.trackNodes Γ ∪
    {v | ∃ i : Fin R.cells.length, T.onOuterSide Γ (T.shrunkFace arcChoice i) ∧ v ∈ R.cells[i].verts} ∪
    {v | ∃ z : Fin T.map.F, T.map.lab z = some v ∧ T.onOuterSide Γ z}
  edges :=
    {e | ∃ i : Fin R.cells.length, T.onOuterSide Γ (T.shrunkFace arcChoice i) ∧ e ∈ R.cells[i].edges}

/-- The closed inner graph `I ∪ C` at a cycle `C`, adding the cycle of the original graph with its
own edge copies. -/
def closedInnerSubgraph {S : Society} {R : Rendition} (T : TracedMap S R)
    (arcChoice : Fin R.cells.length → Bool) (Γ : List (Fin T.map.F)) (C : Cycle) : Subgraph :=
  (T.innerSubgraph arcChoice Γ).union C.toSubgraph

/-- A nest of `s` disjoint grounded cycles `C_0, …, C_{s-1}` around `R.center` (`[TW24, Definition
23]`): each cycle is grounded and avoids `R.center`, they are pairwise
vertex-disjoint, each trace separates `R.center` from `R.outer`, and for `i < j` the trace of
`C_i` lies on the disk side of the trace of `C_j`. -/
structure IsNest {S : Society} {R : Rendition} (T : TracedMap S R) (hR : R.IsRendition S)
    {s : ℕ} (C : Fin s → Cycle) : Prop where
  grounded : ∀ i : Fin s, Rendition.IsGrounded S R (C i)
  avoids_center : ∀ i : Fin s, Rendition.AvoidsCenter R (C i)
  disjoint : ∀ i j : Fin s, i ≠ j → Disjoint {v | v ∈ (C i).verts} {v | v ∈ (C j).verts}
  separates : ∀ i : Fin s, T.SeparatesCenter (T.fullTrace hR (grounded i) (avoids_center i))
  nested : ∀ i j : Fin s, i < j →
    ∀ c ∈ T.fullTrace hR (grounded i) (avoids_center i),
      T.onDiskSide (T.fullTrace hR (grounded j) (avoids_center j)) c

/-- A path `P` is a *radial path* with respect to a cycle track `Γ₀` (typically the first cycle
`C_1`; `[KTW, Definition 2.16]`): a simple path in `S.graph` from a society vertex to `I_1` with no
internal society vertex. -/
def IsRadial {S : Society} {R : Rendition} (T : TracedMap S R)
    (arcChoice : Fin R.cells.length → Bool) (Γ₀ : List (Fin T.map.F)) (P : Path) : Prop :=
  P.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧
  P.first ∈ S.sites ∧
  P.last ∈ (T.innerSubgraph arcChoice Γ₀).verts ∧
  ∀ v ∈ P.inner, v ∉ S.sites

end TracedMap

/-- A path `P` is *orthogonal* to a cycle `C` when `P ∩ C` is a nonempty connected subpath (of both
`P` and `C`): the vertices and edges of `P` in `C` form a single nonempty contiguous sub-interval
`[a₀, a₁]` of `P` (`[KTW, Definition 2.16]`). -/
def IsOrthogonalToCycle (P : Path) (C : Cycle) : Prop :=
  ∃ a₀ a₁ : ℕ, a₀ ≤ a₁ ∧ a₁ < P.verts.length ∧
    (∀ k : Fin P.verts.length, P.verts[k] ∈ C.verts ↔ a₀ ≤ k.1 ∧ k.1 ≤ a₁) ∧
    (∀ k : Fin P.edges.length, P.edges[k] ∈ C.edges ↔ a₀ ≤ k.1 ∧ k.1 < a₁)

/-- A radial path `P` is *orthogonal to the nest* `C` when it is a radial path to `I_1` and
orthogonal to every cycle `C i` (`[KTW, Definition 2.16]`). -/
def TracedMap.IsOrthogonal {S : Society} {R : Rendition} (T : TracedMap S R)
    (arcChoice : Fin R.cells.length → Bool) {s : ℕ} (hs : 0 < s)
    (Γ : Fin s → List (Fin T.map.F)) (C : Fin s → Cycle) (P : Path) : Prop :=
  T.IsRadial arcChoice (Γ ⟨0, hs⟩) P ∧ ∀ i : Fin s, IsOrthogonalToCycle P (C i)

end

/-! ## Part 1 of Claim 10.A: Traces are simple cycles, and disjoint cycles give disjoint traces -/

public section

namespace TracedMap

theorem fullTrace_length {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) {C : Cycle} (hG : Rendition.IsGrounded S R C)
    (hAv : Rendition.AvoidsCenter R C) :
    (T.fullTrace hR hG hAv).length = (Rendition.cycleNodes R C).length := by
  unfold fullTrace
  rw [List.length_ofFn, ← nodePositions_map_verts R C, List.length_map]

theorem stdTrack_length {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) {C : Cycle} (hG : Rendition.IsGrounded S R C)
    (hAv : Rendition.AvoidsCenter R C) :
    (T.stdTrack hR hG hAv).length = (Rendition.transitionNodes hR hG.1).length := by
  unfold stdTrack
  rw [List.length_ofFn, ← transPositions_map_verts hR hG.1, List.length_map]

private theorem cellData_chord_congr {S : Society} {R : Rendition} (T : TracedMap S R)
    {i j : Fin R.cells.length} (hi : i.1 ≠ R.center) (hj : j.1 ≠ R.center) (hij : i = j)
    (a b : ℕ) :
    (T.cellData i hi).chord a b = (T.cellData j hj).chord a b := by
  subst hij; rfl

private theorem fullTrace_getElem {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) {C : Cycle} (hG : Rendition.IsGrounded S R C)
    (hAv : Rendition.AvoidsCenter R C) (r : ℕ) (hr : r < (T.fullTrace hR hG hAv).length)
    (hr' : r < (nodePositions R C).length)
    (hi : (Rendition.cycleCellAt hR hG.1 ((nodePositions R C)[r]'hr').1).1 ≠ R.center) :
    (T.fullTrace hR hG hAv)[r]'hr =
      (T.cellData (Rendition.cycleCellAt hR hG.1 ((nodePositions R C)[r]'hr').1) hi).chord
        (C.verts[((nodePositions R C)[r]'hr').1]'((nodePositions R C)[r]'hr').2)
        (C.verts[((nodePositions R C)[(r + 1) % (nodePositions R C).length]'(Nat.mod_lt _ (by omega))).1]'
          ((nodePositions R C)[(r + 1) % (nodePositions R C).length]'(Nat.mod_lt _ (by omega))).2) := by
  unfold fullTrace at hr ⊢
  simp only [List.getElem_ofFn]
  rfl

private theorem stdTrack_getElem {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) {C : Cycle} (hG : Rendition.IsGrounded S R C)
    (hAv : Rendition.AvoidsCenter R C) (r : ℕ) (hr : r < (T.stdTrack hR hG hAv).length)
    (hr' : r < (transPositions hR hG.1).length)
    (hi : (Rendition.cycleCellAt hR hG.1 ((transPositions hR hG.1)[r]'hr').1).1 ≠ R.center) :
    (T.stdTrack hR hG hAv)[r]'hr =
      (T.cellData (Rendition.cycleCellAt hR hG.1 ((transPositions hR hG.1)[r]'hr').1) hi).chord
        (C.verts[((transPositions hR hG.1)[r]'hr').1]'((transPositions hR hG.1)[r]'hr').2)
        (C.verts[((transPositions hR hG.1)[(r + 1) % (transPositions hR hG.1).length]'(Nat.mod_lt _ (by omega))).1]'
          ((transPositions hR hG.1)[(r + 1) % (transPositions hR hG.1).length]'(Nat.mod_lt _ (by omega))).2) := by
  unfold stdTrack at hr ⊢
  simp only [List.getElem_ofFn]
  rfl

/-- Every flag of `fullTrace` carries the corresponding label of `cycleNodes R C`, and its `t0`-end
carries the next label in cyclic order. -/
theorem fullTrace_labs {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) {C : Cycle} (hG : Rendition.IsGrounded S R C)
    (hAv : Rendition.AvoidsCenter R C) :
    (T.fullTrace hR hG hAv).map T.map.lab = (Rendition.cycleNodes R C).map some ∧
    ∀ idx : Fin (T.fullTrace hR hG hAv).length,
      T.map.lab (T.map.t0 (T.fullTrace hR hG hAv)[idx]) =
      T.map.lab ((T.fullTrace hR hG hAv)[(idx.1 + 1) % (T.fullTrace hR hG hAv).length]'(Nat.mod_lt _ (Fin.pos idx))) := by
  classical
  let ps := nodePositions R C
  have hps2 : 2 ≤ ps.length := by
    have := hG.cycleNodes_length_ge_two hR
    rwa [← nodePositions_map_verts R C, List.length_map] at this
  have hlen : (T.fullTrace hR hG hAv).length = ps.length := by
    rw [fullTrace_length, ← nodePositions_map_verts R C, List.length_map]
  have hget : ∀ idx : Fin ps.length,
      T.map.lab ((T.fullTrace hR hG hAv)[idx.1]'(by omega)) = some (C.verts[ps[idx].1]'ps[idx].2) ∧
      T.map.lab (T.map.t0 ((T.fullTrace hR hG hAv)[idx.1]'(by omega))) =
        some (C.verts[(ps[(idx.1 + 1) % ps.length]'(Nat.mod_lt _ (Fin.pos idx))).1]'
          (ps[(idx.1 + 1) % ps.length]'(Nat.mod_lt _ (Fin.pos idx))).2) := by
    intro idx
    have hnb := no_pred_between_consecutive hG.1.1 (fun k : Fin C.verts.length => R.map.IsNode (C.verts[k.1]'k.2))
      ps (nodePositions_strictMono R C) (fun k hk => (mem_nodePositions_iff R C k).mpr hk)
      idx.1 idx.2 hps2
    have ha_node : R.map.IsNode (C.verts[ps[idx].1]'ps[idx].2) :=
      (mem_nodePositions_iff R C _).mp (List.getElem_mem idx.2)
    have hb_node : R.map.IsNode (C.verts[(ps[(idx.1 + 1) % ps.length]'(Nat.mod_lt _ (Fin.pos idx))).1]'
        (ps[(idx.1 + 1) % ps.length]'(Nat.mod_lt _ (Fin.pos idx))).2) :=
      (mem_nodePositions_iff R C _).mp (List.getElem_mem (Nat.mod_lt _ (Fin.pos idx)))
    have hseg := segment_cell_ports hR hG hAv hnb.1 ha_node hb_node
      (fun d hd0 hdlt ht => hnb.2 d hd0 hdlt (Rendition.isTransitionPos_isNode hR hG.1 ht))
    rcases hseg with ⟨hi, hvne, hap, hbp, _⟩
    rw [T.fullTrace_getElem hR hG hAv idx.1 (by omega) idx.2 hi]
    exact (T.cellData _ hi).chord_lab _ hap _ hbp hvne
  constructor
  · apply List.ext_getElem
    · simp [fullTrace_length]
    · intro r h1 h2
      have hr : r < ps.length := by simpa [hlen] using h1
      simp only [List.getElem_map]
      rw [(hget ⟨r, hr⟩).1]
      congr 1
      have hmap := nodePositions_map_verts R C
      simp only [← hmap, List.getElem_map, ps]
      rfl
  · intro idx
    have h1 := (hget ⟨idx.1, by omega⟩).2
    have h2 := (hget ⟨(idx.1 + 1) % ps.length, Nat.mod_lt _ (by omega)⟩).1
    have hmod : (idx.1 + 1) % (T.fullTrace hR hG hAv).length = (idx.1 + 1) % ps.length :=
      congrArg (fun n => (idx.1 + 1) % n) hlen
    simpa only [Fin.getElem_fin, hmod] using h1.trans h2.symm

/-- **Claim 10.A (full trace is a simple closed curve)**: tracing a grounded cycle `C` (avoiding
`R.center`) through its actual nodes yields a simple cycle (`Map.IsCycle`) of `T.map`. -/
theorem fullTrace_isCycle {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) {C : Cycle} (hG : Rendition.IsGrounded S R C)
    (hAv : Rendition.AvoidsCenter R C) :
    T.map.IsCycle (T.fullTrace hR hG hAv) := by
  classical
  let Γ := T.fullTrace hR hG hAv
  let ps := nodePositions R C
  have hps2 : 2 ≤ ps.length := by
    have := hG.cycleNodes_length_ge_two hR
    rwa [← nodePositions_map_verts R C, List.length_map] at this
  have hlen : Γ.length = ps.length := by
    dsimp only [Γ]; rw [fullTrace_length, ← nodePositions_map_verts R C, List.length_map]
  obtain ⟨hlabs, hnext⟩ := T.fullTrace_labs hR hG hAv
  have hlab_at : ∀ r : Fin Γ.length,
      T.map.lab Γ[r] = some (C.verts[(ps[r.1]'(hlen ▸ r.2)).1]'(ps[r.1]'(hlen ▸ r.2)).2) := by
    intro r
    have hr_lt : r.1 < (Rendition.cycleNodes R C).length := by
      have h1 : (Γ.map T.map.lab).length = ((Rendition.cycleNodes R C).map some).length :=
        congrArg List.length hlabs
      simp only [List.length_map] at h1
      exact h1 ▸ r.2
    have h1 : (Γ.map T.map.lab)[r.1]'(by simp) = ((Rendition.cycleNodes R C).map some)[r.1]'(by simp [hr_lt]) := by
      have h := congrArg (fun l => l[r.1]?) hlabs
      change (Γ.map T.map.lab)[r.1]? = ((Rendition.cycleNodes R C).map some)[r.1]? at h
      rw [List.getElem?_eq_getElem (by simp : r.1 < (Γ.map T.map.lab).length),
        List.getElem?_eq_getElem (by simp [hr_lt] : r.1 < ((Rendition.cycleNodes R C).map some).length)] at h
      exact Option.some.inj h
    simp only [List.getElem_map] at h1
    change T.map.lab Γ[r.1] = _
    rw [h1]; congr 1
    have hget : (Rendition.cycleNodes R C)[r.1]'hr_lt =
        ((nodePositions R C).map (fun k => C.verts[k.1]'k.2))[r.1]'(by rw [nodePositions_map_verts]; exact hr_lt) := by
      congr 1; exact (nodePositions_map_verts R C).symm
    rw [hget, List.getElem_map]
  refine ⟨show 0 < Γ.length by rw [hlen]; omega, ?_, ?_, ?_⟩
  · -- Distinct starting vertices.
    intro i j hij hsv
    have heq := (hlab_at i).symm.trans ((T.valid.lab_eq_of_sameVertex hsv).trans (hlab_at j))
    have hv : C.verts[(ps[i.1]'(hlen ▸ i.2)).1]'(ps[i.1]'(hlen ▸ i.2)).2 =
        C.verts[(ps[j.1]'(hlen ▸ j.2)).1]'(ps[j.1]'(hlen ▸ j.2)).2 := Option.some.inj heq
    have hpeq : ps[i.1]'(hlen ▸ i.2) = ps[j.1]'(hlen ▸ j.2) :=
      Fin.ext ((List.Nodup.getElem_inj_iff hG.1.2.2.1).mp hv)
    have hnd : ps.Nodup := (nodePositions_strictMono R C).imp (fun h => ne_of_lt h)
    exact hij (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hpeq))
  · -- Distinct edges.
    intro i j hij hse
    let a_i := ps[i.1]'(hlen ▸ i.2)
    let b_i := ps[(i.1 + 1) % ps.length]'(Nat.mod_lt _ (by omega : 0 < ps.length))
    let a_j := ps[j.1]'(hlen ▸ j.2)
    let b_j := ps[(j.1 + 1) % ps.length]'(Nat.mod_lt _ (by omega : 0 < ps.length))
    let c_i := Rendition.cycleCellAt hR hG.1 a_i.1
    let c_j := Rendition.cycleCellAt hR hG.1 a_j.1
    have hnb_i := no_pred_between_consecutive hG.1.1 (fun k : Fin C.verts.length => R.map.IsNode (C.verts[k.1]'k.2))
      ps (nodePositions_strictMono R C) (fun k hk => (mem_nodePositions_iff R C k).mpr hk)
      i.1 (hlen ▸ i.2) hps2
    have hnb_j := no_pred_between_consecutive hG.1.1 (fun k : Fin C.verts.length => R.map.IsNode (C.verts[k.1]'k.2))
      ps (nodePositions_strictMono R C) (fun k hk => (mem_nodePositions_iff R C k).mpr hk)
      j.1 (hlen ▸ j.2) hps2
    have hseg_i := segment_cell_ports hR hG hAv hnb_i.1
      ((mem_nodePositions_iff R C _).mp (List.getElem_mem (hlen ▸ i.2)))
      ((mem_nodePositions_iff R C _).mp (List.getElem_mem (Nat.mod_lt _ (by omega : 0 < ps.length))))
      (fun d hd0 hdlt ht => hnb_i.2 d hd0 hdlt (Rendition.isTransitionPos_isNode hR hG.1 ht))
    have hseg_j := segment_cell_ports hR hG hAv hnb_j.1
      ((mem_nodePositions_iff R C _).mp (List.getElem_mem (hlen ▸ j.2)))
      ((mem_nodePositions_iff R C _).mp (List.getElem_mem (Nat.mod_lt _ (by omega : 0 < ps.length))))
      (fun d hd0 hdlt ht => hnb_j.2 d hd0 hdlt (Rendition.isTransitionPos_isNode hR hG.1 ht))
    have hGi : Γ[i] = (T.cellData c_i hseg_i.1).chord (C.verts[a_i.1]'a_i.2) (C.verts[b_i.1]'b_i.2) :=
      T.fullTrace_getElem hR hG hAv i.1 i.2 (hlen ▸ i.2) hseg_i.1
    have hGj : Γ[j] = (T.cellData c_j hseg_j.1).chord (C.verts[a_j.1]'a_j.2) (C.verts[b_j.1]'b_j.2) :=
      T.fullTrace_getElem hR hG hAv j.1 j.2 (hlen ▸ j.2) hseg_j.1
    rw [show (T.fullTrace hR hG hAv)[i] = Γ[i] from rfl,
        show (T.fullTrace hR hG hAv)[j] = Γ[j] from rfl, hGi, hGj] at hse
    by_cases hcij : c_i = c_j
    · have hGj' : (T.cellData c_j hseg_j.1).chord (C.verts[a_j.1]'a_j.2) (C.verts[b_j.1]'b_j.2) =
          (T.cellData c_i hseg_i.1).chord (C.verts[a_j.1]'a_j.2) (C.verts[b_j.1]'b_j.2) :=
        T.cellData_chord_congr hseg_j.1 hseg_i.1 hcij.symm _ _
      rw [hGj'] at hse
      have hpair := ((T.cellData c_i hseg_i.1).chord_sameEdge_iff
        _ hseg_i.2.2.1 _ hseg_i.2.2.2.1 hseg_i.2.1
        _ (hcij ▸ hseg_j.2.2.1) _ (hcij ▸ hseg_j.2.2.2.1) hseg_j.2.1).mp hse
      have hnd : ps.Nodup := (nodePositions_strictMono R C).imp (fun h => ne_of_lt h)
      rcases hpair with ⟨ha, _⟩ | ⟨hab1, hab2⟩
      · have hpeq : a_i = a_j := Fin.ext ((List.Nodup.getElem_inj_iff hG.1.2.2.1).mp ha)
        exact hij (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hpeq))
      · -- `a_i = b_j` and `b_i = a_j`: then `ps` has length 2 (`i` and `j` are the two segments of `C`),
        -- so ALL edges of `C` lie in cell `c_i`, contradicting that `C` uses at least 2 cells!
        have hai_bj : a_i = b_j := Fin.ext ((List.Nodup.getElem_inj_iff hG.1.2.2.1).mp hab1)
        have hbi_aj : b_i = a_j := Fin.ext ((List.Nodup.getElem_inj_iff hG.1.2.2.1).mp hab2)
        have hcd_sum : cycDist C.verts.length a_i.1 b_i.1 + cycDist C.verts.length a_j.1 b_j.1 =
            C.verts.length := by
          rw [← hbi_aj, ← hai_bj]
          unfold cycDist
          have hne_ab : a_i.1 ≠ b_i.1 := fun h => hnb_i.1 (Fin.ext h)
          split_ifs <;> omega
        -- Every edge of `C` has cell owner `c_i`!
        have hall_ci : ∀ e ∈ C.edges, e ∈ R.cells[c_i].edges := by
          intro e he
          rcases List.mem_iff_getElem.mp he with ⟨k, hk, rfl⟩
          have hkL : k < C.verts.length := hG.1.2.1 ▸ hk
          let d := (k + C.verts.length - a_i.1) % C.verts.length
          have hd_lt : d < C.verts.length := Nat.mod_lt _ hG.1.1
          have hmod_k : (a_i.1 + d) % C.verts.length = k := by
            dsimp only [d]; rw [Nat.add_mod_mod]
            have : a_i.1 + (k + C.verts.length - a_i.1) = k + C.verts.length := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hkL]
          have hcell_k : Rendition.cycleCellAt hR hG.1 k = c_i := by
            rw [← Rendition.cycleCellAt_congr hR hG.1 (by rw [hmod_k, Nat.mod_eq_of_lt hkL])]
            by_cases hlt1 : d < cycDist C.verts.length a_i.1 b_i.1
            · exact hseg_i.2.2.2.2 d hlt1
            · have hlt2 : d - cycDist C.verts.length a_i.1 b_i.1 < cycDist C.verts.length a_j.1 b_j.1 := by omega
              have hmod2 : (a_i.1 + d) % C.verts.length =
                  (a_j.1 + (d - cycDist C.verts.length a_i.1 b_i.1)) % C.verts.length := by
                have h1 : a_i.1 + d = (a_i.1 + cycDist C.verts.length a_i.1 b_i.1) +
                    (d - cycDist C.verts.length a_i.1 b_i.1) := by omega
                rw [h1, ← Nat.mod_add_mod, add_cycDist_mod a_i.2 b_i.2]
                have : b_i.1 = a_j.1 := congrArg Fin.val hbi_aj
                rw [this]
              rw [Rendition.cycleCellAt_congr hR hG.1 hmod2]
              exact (hseg_j.2.2.2.2 _ hlt2).trans hcij.symm
          rw [Rendition.cycleCellAt_eq_of_lt hR hG.1 hkL, Rendition.cellOfEdge_eq_iff] at hcell_k
          exact hcell_k
        obtain ⟨i₁, i₂, hi12, ⟨e₁, he₁, hc₁⟩, ⟨e₂, he₂, hc₂⟩⟩ := hG.2.2
        have h1 : i₁ = c_i :=
          (Rendition.cellOfEdge_unique hR (hG.1.mem_edges_lt he₁) hc₁).trans
            (Rendition.cellOfEdge_unique hR (hG.1.mem_edges_lt he₁) (hall_ci e₁ he₁)).symm
        have h2 : i₂ = c_i :=
          (Rendition.cellOfEdge_unique hR (hG.1.mem_edges_lt he₂) hc₂).trans
            (Rendition.cellOfEdge_unique hR (hG.1.mem_edges_lt he₂) (hall_ci e₂ he₂)).symm
        exact hi12 (h1.trans h2.symm)
    · exact T.chords_disjoint_cells c_i c_j hseg_i.1 hseg_j.1 hcij
        _ hseg_i.2.2.1 _ hseg_i.2.2.2.1 hseg_i.2.1
        _ hseg_j.2.2.1 _ hseg_j.2.2.2.1 hseg_j.2.1 hse
  · -- Matching endpoints.
    intro i
    have hlab_eq := hnext i
    have hsome := hlab_at ⟨(i.1 + 1) % Γ.length, Nat.mod_lt _ (Fin.pos i)⟩
    exact T.valid.2.2 _ _ _ (hlab_eq.trans hsome) hsome

/-- Every flag of `stdTrack` carries the corresponding label of `transitionNodes`, and its `t0`-end
carries the next label in cyclic order. -/
theorem stdTrack_labs {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) {C : Cycle} (hG : Rendition.IsGrounded S R C)
    (hAv : Rendition.AvoidsCenter R C) :
    (T.stdTrack hR hG hAv).map T.map.lab = (Rendition.transitionNodes hR hG.1).map some ∧
    ∀ idx : Fin (T.stdTrack hR hG hAv).length,
      T.map.lab (T.map.t0 (T.stdTrack hR hG hAv)[idx]) =
      T.map.lab ((T.stdTrack hR hG hAv)[(idx.1 + 1) % (T.stdTrack hR hG hAv).length]'(Nat.mod_lt _ (Fin.pos idx))) := by
  classical
  let ps := transPositions hR hG.1
  have hps2 : 2 ≤ ps.length := by
    have := hG.transitionNodes_length_ge_two hR
    rwa [← transPositions_map_verts hR hG.1, List.length_map] at this
  have hlen : (T.stdTrack hR hG hAv).length = ps.length := by
    rw [stdTrack_length, ← transPositions_map_verts hR hG.1, List.length_map]
  have hget : ∀ idx : Fin ps.length,
      T.map.lab ((T.stdTrack hR hG hAv)[idx.1]'(by omega)) = some (C.verts[ps[idx].1]'ps[idx].2) ∧
      T.map.lab (T.map.t0 ((T.stdTrack hR hG hAv)[idx.1]'(by omega))) =
        some (C.verts[(ps[(idx.1 + 1) % ps.length]'(Nat.mod_lt _ (Fin.pos idx))).1]'
          (ps[(idx.1 + 1) % ps.length]'(Nat.mod_lt _ (Fin.pos idx))).2) := by
    intro idx
    have hnb := no_pred_between_consecutive hG.1.1 (Rendition.IsTransitionPos hR hG.1)
      ps (transPositions_strictMono hR hG.1) (fun k hk => (mem_transPositions_iff hR hG.1 k).mpr hk)
      idx.1 idx.2 hps2
    have ha_t : Rendition.IsTransitionPos hR hG.1 ps[idx] :=
      (mem_transPositions_iff hR hG.1 _).mp (List.getElem_mem idx.2)
    have hb_t : Rendition.IsTransitionPos hR hG.1 (ps[(idx.1 + 1) % ps.length]'(Nat.mod_lt _ (Fin.pos idx))) :=
      (mem_transPositions_iff hR hG.1 _).mp (List.getElem_mem (Nat.mod_lt _ (Fin.pos idx)))
    have hseg := segment_cell_ports hR hG hAv hnb.1
      (Rendition.isTransitionPos_isNode hR hG.1 ha_t)
      (Rendition.isTransitionPos_isNode hR hG.1 hb_t) hnb.2
    rcases hseg with ⟨hi, hvne, hap, hbp, _⟩
    rw [T.stdTrack_getElem hR hG hAv idx.1 (by omega) idx.2 hi]
    exact (T.cellData _ hi).chord_lab _ hap _ hbp hvne
  constructor
  · apply List.ext_getElem
    · simp [stdTrack_length]
    · intro r h1 h2
      have hr : r < ps.length := by simpa [hlen] using h1
      simp only [List.getElem_map]
      rw [(hget ⟨r, hr⟩).1]
      congr 1
      simp only [← transPositions_map_verts hR hG.1, List.getElem_map, ps]
      rfl
  · intro idx
    have h1 := (hget ⟨idx.1, by omega⟩).2
    have h2 := (hget ⟨(idx.1 + 1) % ps.length, Nat.mod_lt _ (by omega)⟩).1
    have hmod : (idx.1 + 1) % (T.stdTrack hR hG hAv).length = (idx.1 + 1) % ps.length :=
      congrArg (fun n => (idx.1 + 1) % n) hlen
    simpa only [Fin.getElem_fin, hmod] using h1.trans h2.symm

/-- **Claim 10.A (standard nest track is a simple closed curve)**: the standard nest track of a
grounded cycle `C` (`[KTW, Definition 2.14]`) is a simple cycle (`Map.IsCycle`) of `T.map`. -/
theorem stdTrack_isCycle {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) {C : Cycle} (hG : Rendition.IsGrounded S R C)
    (hAv : Rendition.AvoidsCenter R C) :
    T.map.IsCycle (T.stdTrack hR hG hAv) := by
  classical
  let Γ := T.stdTrack hR hG hAv
  let ps := transPositions hR hG.1
  have hps2 : 2 ≤ ps.length := by
    have := hG.transitionNodes_length_ge_two hR
    rwa [← transPositions_map_verts hR hG.1, List.length_map] at this
  have hlen : Γ.length = ps.length := by
    dsimp only [Γ]; rw [stdTrack_length, ← transPositions_map_verts hR hG.1, List.length_map]
  obtain ⟨hlabs, hnext⟩ := T.stdTrack_labs hR hG hAv
  have hlab_at : ∀ r : Fin Γ.length,
      T.map.lab Γ[r] = some (C.verts[(ps[r.1]'(hlen ▸ r.2)).1]'(ps[r.1]'(hlen ▸ r.2)).2) := by
    intro r
    have hr_lt : r.1 < (Rendition.transitionNodes hR hG.1).length := by
      have h1 : (Γ.map T.map.lab).length = ((Rendition.transitionNodes hR hG.1).map some).length :=
        congrArg List.length hlabs
      simp only [List.length_map] at h1
      exact h1 ▸ r.2
    have h1 : (Γ.map T.map.lab)[r.1]'(by simp) =
        ((Rendition.transitionNodes hR hG.1).map some)[r.1]'(by simp [hr_lt]) := by
      have h := congrArg (fun l => l[r.1]?) hlabs
      change (Γ.map T.map.lab)[r.1]? = ((Rendition.transitionNodes hR hG.1).map some)[r.1]? at h
      rw [List.getElem?_eq_getElem (by simp : r.1 < (Γ.map T.map.lab).length),
        List.getElem?_eq_getElem (by simp [hr_lt] : r.1 < ((Rendition.transitionNodes hR hG.1).map some).length)] at h
      exact Option.some.inj h
    simp only [List.getElem_map] at h1
    change T.map.lab Γ[r.1] = _
    rw [h1]; congr 1
    have hget : (Rendition.transitionNodes hR hG.1)[r.1]'hr_lt =
        ((transPositions hR hG.1).map (fun k => C.verts[k.1]'k.2))[r.1]'(by rw [transPositions_map_verts]; exact hr_lt) := rfl
    rw [hget, List.getElem_map]
  refine ⟨show 0 < Γ.length by rw [hlen]; omega, ?_, ?_, ?_⟩
  · intro i j hij hsv
    have heq := (hlab_at i).symm.trans ((T.valid.lab_eq_of_sameVertex hsv).trans (hlab_at j))
    have hv : C.verts[(ps[i.1]'(hlen ▸ i.2)).1]'(ps[i.1]'(hlen ▸ i.2)).2 =
        C.verts[(ps[j.1]'(hlen ▸ j.2)).1]'(ps[j.1]'(hlen ▸ j.2)).2 := Option.some.inj heq
    have hpeq : ps[i.1]'(hlen ▸ i.2) = ps[j.1]'(hlen ▸ j.2) :=
      Fin.ext ((List.Nodup.getElem_inj_iff hG.1.2.2.1).mp hv)
    have hnd : ps.Nodup := (transPositions_strictMono hR hG.1).imp (fun h => ne_of_lt h)
    exact hij (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hpeq))
  · -- Each maximal passage enters a DIFFERENT non-vortex cell (by
    -- `IsGrounded.unique_passage_in_cell`)!
    intro i j hij hse
    let a_i := ps[i.1]'(hlen ▸ i.2)
    let b_i := ps[(i.1 + 1) % ps.length]'(Nat.mod_lt _ (by omega : 0 < ps.length))
    let a_j := ps[j.1]'(hlen ▸ j.2)
    let b_j := ps[(j.1 + 1) % ps.length]'(Nat.mod_lt _ (by omega : 0 < ps.length))
    let c_i := Rendition.cycleCellAt hR hG.1 a_i.1
    let c_j := Rendition.cycleCellAt hR hG.1 a_j.1
    have ha_ti : Rendition.IsTransitionPos hR hG.1 a_i :=
      (mem_transPositions_iff hR hG.1 _).mp (List.getElem_mem (hlen ▸ i.2))
    have ha_tj : Rendition.IsTransitionPos hR hG.1 a_j :=
      (mem_transPositions_iff hR hG.1 _).mp (List.getElem_mem (hlen ▸ j.2))
    have hnb_i := no_pred_between_consecutive hG.1.1 (Rendition.IsTransitionPos hR hG.1)
      ps (transPositions_strictMono hR hG.1) (fun k hk => (mem_transPositions_iff hR hG.1 k).mpr hk)
      i.1 (hlen ▸ i.2) hps2
    have hnb_j := no_pred_between_consecutive hG.1.1 (Rendition.IsTransitionPos hR hG.1)
      ps (transPositions_strictMono hR hG.1) (fun k hk => (mem_transPositions_iff hR hG.1 k).mpr hk)
      j.1 (hlen ▸ j.2) hps2
    have hseg_i := segment_cell_ports hR hG hAv hnb_i.1
      (Rendition.isTransitionPos_isNode hR hG.1 ha_ti)
      (Rendition.isTransitionPos_isNode hR hG.1 ((mem_transPositions_iff hR hG.1 _).mp (List.getElem_mem (Nat.mod_lt _ (by omega : 0 < ps.length)))))
      hnb_i.2
    have hseg_j := segment_cell_ports hR hG hAv hnb_j.1
      (Rendition.isTransitionPos_isNode hR hG.1 ha_tj)
      (Rendition.isTransitionPos_isNode hR hG.1 ((mem_transPositions_iff hR hG.1 _).mp (List.getElem_mem (Nat.mod_lt _ (by omega : 0 < ps.length)))))
      hnb_j.2
    have hcij : c_i ≠ c_j := by
      intro hEq
      have hpeq := hG.unique_passage_in_cell hR ha_ti ha_tj rfl hEq.symm
      have hnd : ps.Nodup := (transPositions_strictMono hR hG.1).imp (fun h => ne_of_lt h)
      exact hij (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hpeq))
    have hGi : Γ[i] = (T.cellData c_i hseg_i.1).chord (C.verts[a_i.1]'a_i.2) (C.verts[b_i.1]'b_i.2) :=
      T.stdTrack_getElem hR hG hAv i.1 i.2 (hlen ▸ i.2) hseg_i.1
    have hGj : Γ[j] = (T.cellData c_j hseg_j.1).chord (C.verts[a_j.1]'a_j.2) (C.verts[b_j.1]'b_j.2) :=
      T.stdTrack_getElem hR hG hAv j.1 j.2 (hlen ▸ j.2) hseg_j.1
    rw [show (T.stdTrack hR hG hAv)[i] = Γ[i] from rfl,
        show (T.stdTrack hR hG hAv)[j] = Γ[j] from rfl, hGi, hGj] at hse
    exact T.chords_disjoint_cells c_i c_j hseg_i.1 hseg_j.1 hcij
      _ hseg_i.2.2.1 _ hseg_i.2.2.2.1 hseg_i.2.1
      _ hseg_j.2.2.1 _ hseg_j.2.2.2.1 hseg_j.2.1 hse
  · intro i
    have hlab_eq := hnext i
    have hsome := hlab_at ⟨(i.1 + 1) % Γ.length, Nat.mod_lt _ (Fin.pos i)⟩
    exact T.valid.2.2 _ _ _ (hlab_eq.trans hsome) hsome

theorem trackNodes_fullTrace {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) {C : Cycle} (hG : Rendition.IsGrounded S R C)
    (hAv : Rendition.AvoidsCenter R C) :
    T.trackNodes (T.fullTrace hR hG hAv) = {v | v ∈ Rendition.cycleNodes R C} := by
  ext v
  simp only [trackNodes, Set.mem_ofPred_eq]
  have hmap := (T.fullTrace_labs hR hG hAv).1
  constructor
  · rintro ⟨c, hc, hlab⟩
    have hmem : some v ∈ (T.fullTrace hR hG hAv).map T.map.lab :=
      List.mem_map.mpr ⟨c, hc, hlab⟩
    rw [hmap, List.mem_map] at hmem
    rcases hmem with ⟨w, hw, hEq⟩
    exact Option.some.inj hEq ▸ hw
  · intro hv
    have hmem : some v ∈ (Rendition.cycleNodes R C).map some := List.mem_map.mpr ⟨v, hv, rfl⟩
    rw [← hmap, List.mem_map] at hmem
    exact hmem

theorem trackNodes_fullTrace_subset {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) {C : Cycle} (hG : Rendition.IsGrounded S R C)
    (hAv : Rendition.AvoidsCenter R C) :
    T.trackNodes (T.fullTrace hR hG hAv) ⊆ {v | v ∈ C.verts} := by
  rw [T.trackNodes_fullTrace hR hG hAv]
  intro v hv
  exact (Rendition.cycleNodes_sublist_verts R C).subset hv

/-- **Claim 10.A (disjoint grounded cycles give disjoint curves)**: vertex-disjoint grounded cycles
yield vertex-disjoint (hence edge-disjoint) traces in `T.map`. -/
theorem fullTrace_disjoint {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) {C₁ C₂ : Cycle}
    (hG₁ : Rendition.IsGrounded S R C₁) (hAv₁ : Rendition.AvoidsCenter R C₁)
    (hG₂ : Rendition.IsGrounded S R C₂) (hAv₂ : Rendition.AvoidsCenter R C₂)
    (hdisj : Disjoint {v | v ∈ C₁.verts} {v | v ∈ C₂.verts}) :
    (∀ c₁ ∈ T.fullTrace hR hG₁ hAv₁, ∀ c₂ ∈ T.fullTrace hR hG₂ hAv₂, ¬ T.map.SameVertex c₁ c₂) ∧
    (∀ c₁ ∈ T.fullTrace hR hG₁ hAv₁, ∀ c₂ ∈ T.fullTrace hR hG₂ hAv₂, ¬ T.map.SameEdge c₁ c₂) := by
  have hV : ∀ c₁ ∈ T.fullTrace hR hG₁ hAv₁, ∀ c₂ ∈ T.fullTrace hR hG₂ hAv₂, ¬ T.map.SameVertex c₁ c₂ := by
    intro c₁ hc₁ c₂ hc₂ hsv
    have hlab1 : ∃ v ∈ C₁.verts, T.map.lab c₁ = some v := by
      have hm : T.map.lab c₁ ∈ (T.fullTrace hR hG₁ hAv₁).map T.map.lab := List.mem_map.mpr ⟨c₁, hc₁, rfl⟩
      rw [(T.fullTrace_labs hR hG₁ hAv₁).1, List.mem_map] at hm
      rcases hm with ⟨v, hv, hEq⟩
      exact ⟨v, (Rendition.cycleNodes_sublist_verts R C₁).subset hv, hEq.symm⟩
    have hlab2 : ∃ v ∈ C₂.verts, T.map.lab c₂ = some v := by
      have hm : T.map.lab c₂ ∈ (T.fullTrace hR hG₂ hAv₂).map T.map.lab := List.mem_map.mpr ⟨c₂, hc₂, rfl⟩
      rw [(T.fullTrace_labs hR hG₂ hAv₂).1, List.mem_map] at hm
      rcases hm with ⟨v, hv, hEq⟩
      exact ⟨v, (Rendition.cycleNodes_sublist_verts R C₂).subset hv, hEq.symm⟩
    rcases hlab1 with ⟨v₁, hv₁, hl₁⟩
    rcases hlab2 with ⟨v₂, hv₂, hl₂⟩
    have hEq : v₁ = v₂ := Option.some.inj (hl₁.symm.trans ((T.valid.lab_eq_of_sameVertex hsv).trans hl₂))
    exact Set.disjoint_left.mp hdisj hv₁ (hEq ▸ hv₂)
  refine ⟨hV, fun c₁ hc₁ c₂ hc₂ hse => ?_⟩
  rcases (T.map.toMap.sameEdge_iff T.valid.1).mp hse with h | h | h | h
  · exact hV c₁ hc₁ c₂ hc₂ (h ▸ T.map.toMap.sameVertex_refl c₁)
  · rcases List.mem_iff_getElem.mp hc₁ with ⟨i, hi, rfl⟩
    have hnext := (T.fullTrace_isCycle hR hG₁ hAv₁).2.2.2 ⟨i, hi⟩
    exact hV _ (List.getElem_mem _) c₂ hc₂ (h ▸ hnext.symm)
  · exact hV c₁ hc₁ c₂ hc₂ (h ▸ T.map.toMap.sameVertex_t2 c₁)
  · rcases List.mem_iff_getElem.mp hc₁ with ⟨i, hi, rfl⟩
    have hnext := (T.fullTrace_isCycle hR hG₁ hAv₁).2.2.2 ⟨i, hi⟩
    have ht02 : T.map.SameVertex (T.map.t0 (T.fullTrace hR hG₁ hAv₁)[i])
        (T.map.t0 (T.map.t2 (T.fullTrace hR hG₁ hAv₁)[i])) := by
      rw [T.valid.1.t0_t2]; exact T.map.toMap.sameVertex_t2 _
    exact hV _ (List.getElem_mem _) c₂ hc₂ (h ▸ hnext.symm.trans ht02)

/-! ## Part 2 of Claim 10.A: Two sides of a separating curve and inner/outer graph partition -/

/-- By `Map.cycle_two_sides`, every flag lies on either the disk side or the outer side of a
separating cycle `Γ`, and never both. -/
theorem two_sides_dichotomy {S : Society} {R : Rendition} (T : TracedMap S R)
    {Γ : List (Fin T.map.F)} (hΓ : T.map.IsCycle Γ) (hsep : T.SeparatesCenter Γ)
    (z : Fin T.map.F) :
    (T.onDiskSide Γ z ∨ T.onOuterSide Γ z) ∧ ¬ (T.onDiskSide Γ z ∧ T.onOuterSide Γ z) := by
  obtain ⟨_, hne_c, hcov⟩ := Map.cycle_two_sides T.valid.1 T.sphere hΓ
  have hc0 : Γ[0]'hΓ.1 ∈ Γ := List.getElem_mem hΓ.1
  refine ⟨?_, fun ⟨hd, ho⟩ => hsep (Relation.EqvGen.trans _ _ _ hd.symm ho)⟩
  rcases hcov _ hc0 T.centerFlag with hc1 | hc2 <;> rcases hcov _ hc0 T.outerFlag with ho1 | ho2
  · exact (hsep (Relation.EqvGen.trans _ _ _ hc1 ho1.symm)).elim
  · rcases hcov _ hc0 z with hz1 | hz2
    · exact Or.inl (Relation.EqvGen.trans _ _ _ hz1 hc1.symm)
    · exact Or.inr (Relation.EqvGen.trans _ _ _ hz2 ho2.symm)
  · rcases hcov _ hc0 z with hz1 | hz2
    · exact Or.inr (Relation.EqvGen.trans _ _ _ hz1 ho1.symm)
    · exact Or.inl (Relation.EqvGen.trans _ _ _ hz2 hc2.symm)
  · exact (hsep (Relation.EqvGen.trans _ _ _ hc2 ho2.symm)).elim

theorem onDiskSide_iff_not_onOuterSide {S : Society} {R : Rendition} (T : TracedMap S R)
    {Γ : List (Fin T.map.F)} (hΓ : T.map.IsCycle Γ) (hsep : T.SeparatesCenter Γ)
    (z : Fin T.map.F) :
    T.onDiskSide Γ z ↔ ¬ T.onOuterSide Γ z :=
  let ⟨hor, hnot⟩ := T.two_sides_dichotomy hΓ hsep z
  ⟨fun hd ho => hnot ⟨hd, ho⟩, fun hno => hor.resolve_right hno⟩

/-- For any non-track node `v`, all flags labeled `v` lie on the same side of `Γ`, and every cell
containing `v` has its shrunk face on that exact same side. -/
theorem non_track_node_same_side {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    {Γ : List (Fin T.map.F)} (hΓ : T.map.IsCycle Γ)
    {v : ℕ} (hv : v ∉ T.trackNodes Γ)
    {z₁ z₂ : Fin T.map.F} (hl₁ : T.map.lab z₁ = some v) (hl₂ : T.map.lab z₂ = some v) :
    T.map.SameFaceSide Γ z₁ z₂ := by
  have hav : ∀ c ∈ Γ, ¬ T.map.SameVertex c z₁ := by
    intro c hc hsv
    exact hv ⟨c, hc, (T.valid.lab_eq_of_sameVertex hsv).trans hl₁⟩
  exact Map.sameFaceSide_of_sameVertex_not_on_cycle T.valid.1 hΓ hav (T.valid.2.2 z₁ z₂ v hl₁ hl₂)

theorem cell_same_side_as_non_track_port {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    {Γ : List (Fin T.map.F)} (hΓ : T.map.IsCycle Γ)
    {i : Fin R.cells.length} {v : ℕ} (hvp : v ∈ R.cells[i].ports)
    (hv : v ∉ T.trackNodes Γ) {z : Fin T.map.F} (hlz : T.map.lab z = some v) :
    T.map.SameFaceSide Γ (T.shrunkFace arcChoice i) z := by
  obtain ⟨w, hwf, hwl⟩ := T.port_in_shrunkFace hCyl arcChoice i hvp
  have h1 : T.map.SameFaceSide Γ (T.shrunkFace arcChoice i) w :=
    (Map.sameFace_iff_eqvGen.mp hwf.symm).mono fun _ _ h => Or.inl h
  have h2 : T.map.SameFaceSide Γ w z := T.non_track_node_same_side hR hCyl arcChoice hΓ hv hwl hlz
  exact Relation.EqvGen.trans _ w _ h1 h2

/-- **Claim 10.A (inner and outer graph partition)**: each cell lies on one side; `I` and `O` are
valid subgraphs partitioning all edges and covering all vertices, sharing precisely `trackNodes Γ`,
with `S.sites ⊆ V(O)` and `R.center ⊆ I`. -/
theorem inner_outer_partition {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    {Γ : List (Fin T.map.F)} (hΓ : T.map.IsCycle Γ) (hsep : T.SeparatesCenter Γ) :
    let I := T.innerSubgraph arcChoice Γ
    let O := T.outerSubgraph arcChoice Γ
    I.IsSubgraphOf S.graph ∧
    O.IsSubgraphOf S.graph ∧
    I.verts ∩ O.verts = T.trackNodes Γ ∧
    I.verts ∪ O.verts = {v | v < S.graph.n} ∧
    Disjoint I.edges O.edges ∧
    I.edges ∪ O.edges = {e | e < S.graph.m} ∧
    (∀ v ∈ S.sites, v ∈ O.verts) ∧
    (∀ v ∈ R.cells[R.center]'hCyl.1 |>.verts, v ∈ I.verts) ∧
    (∀ e ∈ R.cells[R.center]'hCyl.1 |>.edges, e ∈ I.edges) := by
  intro I O
  have hnode_lt : ∀ {v : ℕ}, T.map.IsNode v → v < S.graph.n := fun hn =>
    hR.node_lt ((T.isNode_iff _).mp hn)
  have hI_sub : I.IsSubgraphOf S.graph := by
    refine ⟨?_, ?_⟩
    · rintro v ((⟨c, _, hlc⟩ | ⟨i, _, hvi⟩) | ⟨z, hlz, _⟩)
      · exact hnode_lt ⟨c, hlc⟩
      · exact (hR.cell_props (List.getElem_mem i.2)).2.2.1 v hvi
      · exact hnode_lt ⟨z, hlz⟩
    · rintro e ⟨i, hi_side, hei⟩
      obtain ⟨hlt, h1, h2⟩ := hR.edge_ends_in_cell (List.getElem_mem i.2) hei
      exact ⟨hlt, Or.inl (Or.inr ⟨i, hi_side, h1⟩), Or.inl (Or.inr ⟨i, hi_side, h2⟩)⟩
  have hO_sub : O.IsSubgraphOf S.graph := by
    refine ⟨?_, ?_⟩
    · rintro v ((⟨c, _, hlc⟩ | ⟨i, _, hvi⟩) | ⟨z, hlz, _⟩)
      · exact hnode_lt ⟨c, hlc⟩
      · exact (hR.cell_props (List.getElem_mem i.2)).2.2.1 v hvi
      · exact hnode_lt ⟨z, hlz⟩
    · rintro e ⟨i, hi_side, hei⟩
      obtain ⟨hlt, h1, h2⟩ := hR.edge_ends_in_cell (List.getElem_mem i.2) hei
      exact ⟨hlt, Or.inl (Or.inr ⟨i, hi_side, h1⟩), Or.inl (Or.inr ⟨i, hi_side, h2⟩)⟩
  have hIO_inter : I.verts ∩ O.verts = T.trackNodes Γ := by
    ext v
    constructor
    · rintro ⟨hvI, hvO⟩
      by_contra hnt
      -- Extract a flag labeled `v` if `v` is a node, or derive cell uniqueness if not!
      have hv_disk : (∃ z, T.map.lab z = some v ∧ T.onDiskSide Γ z) ∨
          (¬ R.map.IsNode v ∧ ∃ i : Fin R.cells.length, T.onDiskSide Γ (T.shrunkFace arcChoice i) ∧ v ∈ R.cells[i].verts) := by
        rcases hvI with (h | ⟨i, hi, hvi⟩) | ⟨z, hlz, hzd⟩
        · exact (hnt h).elim
        · by_cases hn : R.map.IsNode v
          · obtain ⟨z, hlz⟩ := (T.isNode_iff v).mpr hn
            have hvp := hR.node_in_cell_is_port (List.getElem_mem i.2) hvi hn
            have hsame := T.cell_same_side_as_non_track_port hR hCyl arcChoice hΓ hvp hnt hlz
            exact Or.inl ⟨z, hlz, Relation.EqvGen.trans _ _ _ hsame.symm hi⟩
          · exact Or.inr ⟨hn, i, hi, hvi⟩
        · exact Or.inl ⟨z, hlz, hzd⟩
      have hv_outer : (∃ z, T.map.lab z = some v ∧ T.onOuterSide Γ z) ∨
          (¬ R.map.IsNode v ∧ ∃ i : Fin R.cells.length, T.onOuterSide Γ (T.shrunkFace arcChoice i) ∧ v ∈ R.cells[i].verts) := by
        rcases hvO with (h | ⟨i, hi, hvi⟩) | ⟨z, hlz, hzo⟩
        · exact (hnt h).elim
        · by_cases hn : R.map.IsNode v
          · obtain ⟨z, hlz⟩ := (T.isNode_iff v).mpr hn
            have hvp := hR.node_in_cell_is_port (List.getElem_mem i.2) hvi hn
            have hsame := T.cell_same_side_as_non_track_port hR hCyl arcChoice hΓ hvp hnt hlz
            exact Or.inl ⟨z, hlz, Relation.EqvGen.trans _ _ _ hsame.symm hi⟩
          · exact Or.inr ⟨hn, i, hi, hvi⟩
        · exact Or.inl ⟨z, hlz, hzo⟩
      rcases hv_disk with ⟨z₁, hl₁, hd⟩ | ⟨hnn, i₁, hi₁, hv₁⟩
      · rcases hv_outer with ⟨z₂, hl₂, ho⟩ | ⟨hnn, _, _, _⟩
        · have hsame := T.non_track_node_same_side hR hCyl arcChoice hΓ hnt hl₁ hl₂
          exact (T.two_sides_dichotomy hΓ hsep z₁).2 ⟨hd, Relation.EqvGen.trans _ _ _ hsame ho⟩
        · exact hnn ((T.isNode_iff v).mp ⟨z₁, hl₁⟩)
      · rcases hv_outer with ⟨z₂, hl₂, _⟩ | ⟨_, i₂, hi₂, hv₂⟩
        · exact hnn ((T.isNode_iff v).mp ⟨z₂, hl₂⟩)
        · have heq : i₁ = i₂ := by
            by_contra hne
            exact hnn (hR.shared_vert_is_node hne hv₁ hv₂)
          subst heq
          exact (T.two_sides_dichotomy hΓ hsep (T.shrunkFace arcChoice i₁)).2 ⟨hi₁, hi₂⟩
    · intro hv
      exact ⟨Or.inl (Or.inl hv), Or.inl (Or.inl hv)⟩
  have hIO_union : I.verts ∪ O.verts = {v | v < S.graph.n} := by
    ext v
    constructor
    · rintro (hv | hv)
      · exact hI_sub.1 v hv
      · exact hO_sub.1 v hv
    · intro hv
      rcases hR.2.2.2.2.2.2.2.2.2.1 v hv with hn | ⟨c, hc, hvc⟩
      · obtain ⟨z, hlz⟩ := (T.isNode_iff v).mpr hn
        rcases (T.two_sides_dichotomy hΓ hsep z).1 with hd | ho
        · exact Or.inl (Or.inr ⟨z, hlz, hd⟩)
        · exact Or.inr (Or.inr ⟨z, hlz, ho⟩)
      · rcases List.mem_iff_getElem.mp hc with ⟨i, hi, rfl⟩
        rcases (T.two_sides_dichotomy hΓ hsep (T.shrunkFace arcChoice ⟨i, hi⟩)).1 with hd | ho
        · exact Or.inl (Or.inl (Or.inr ⟨⟨i, hi⟩, hd, hvc⟩))
        · exact Or.inr (Or.inl (Or.inr ⟨⟨i, hi⟩, ho, hvc⟩))
  have hE_disj : Disjoint I.edges O.edges := by
    rw [Set.disjoint_left]
    rintro e ⟨i₁, hd₁, he₁⟩ ⟨i₂, ho₂, he₂⟩
    have hlt := (hR.edge_ends_in_cell (List.getElem_mem i₁.2) he₁).1
    have heq : i₁ = i₂ := (Rendition.cellOfEdge_unique hR hlt he₁).trans
      (Rendition.cellOfEdge_unique hR hlt he₂).symm
    subst heq
    exact (T.two_sides_dichotomy hΓ hsep (T.shrunkFace arcChoice i₁)).2 ⟨hd₁, ho₂⟩
  have hE_union : I.edges ∪ O.edges = {e | e < S.graph.m} := by
    ext e
    constructor
    · rintro (he | he)
      · exact (hI_sub.2 e he).1
      · exact (hO_sub.2 e he).1
    · intro he
      let i := Rendition.cellOfEdge hR he
      have hm := Rendition.cellOfEdge_mem hR he
      rcases (T.two_sides_dichotomy hΓ hsep (T.shrunkFace arcChoice i)).1 with hd | ho
      · exact Or.inl ⟨i, hd, hm⟩
      · exact Or.inr ⟨i, ho, hm⟩
  have hsites : ∀ v ∈ S.sites, v ∈ O.verts := by
    intro v hv
    obtain ⟨x, hfx, pos, _, _, hlab⟩ := T.outer_appears
    rcases List.mem_iff_getElem.mp hv with ⟨k, hk, rfl⟩
    let z := T.map.faceStep^[pos ⟨k, hk⟩] x
    have hzf : T.map.SameFace z T.outerFlag :=
      (hfx.trans (T.map.toMap.sameFace_faceStep_iterate x _)).symm
    have hzo : T.onOuterSide Γ z :=
      (Map.sameFace_iff_eqvGen.mp hzf).mono fun _ _ h => Or.inl h
    exact Or.inr ⟨z, hlab ⟨k, hk⟩, hzo⟩
  have hctr_side : T.onDiskSide Γ (T.shrunkFace arcChoice ⟨R.center, hCyl.1⟩) := by
    unfold shrunkFace onDiskSide
    simp only [↓reduceDIte]
    exact Relation.EqvGen.refl _
  exact ⟨hI_sub, hO_sub, hIO_inter, hIO_union, hE_disj, hE_union, hsites,
    fun v hv => Or.inl (Or.inr ⟨⟨R.center, hCyl.1⟩, hctr_side, hv⟩),
    fun e he => ⟨⟨R.center, hCyl.1⟩, hctr_side, he⟩⟩

/-! ## Part 3 of Claim 10.A: Switching between `fullTrace` and `stdTrack` preserves disjoint sides
-/

/-- Every bypassed cell `i` has `3` terminals, all belonging to `C.verts`. -/
private theorem isBypassedCell_ports {S : Society} {R : Rendition} (hR : R.IsRendition S)
    {C : Cycle} (hG : Rendition.IsGrounded S R C) {i : Fin R.cells.length}
    (hb : IsBypassedCell hR hG i) :
    R.cells[i].ports.length = 3 ∧ ∀ p ∈ R.cells[i].ports, p ∈ C.verts := by
  obtain ⟨k, hnt, hkn, hki⟩ := hb
  have hm := Rendition.cellOfEdge_mem hR (hG.1.edge_lt ⟨k.1, hG.1.2.1.symm ▸ k.2⟩)
  have hce : Rendition.cellOfEdge hR (hG.1.edge_lt ⟨k.1, hG.1.2.1.symm ▸ k.2⟩) = i :=
    (Rendition.cycleCellAt_eq_of_lt hR hG.1 k.2).symm.trans hki
  simp only [hce] at hm
  have hord : R.cells[i].ports.length ≤ 3 :=
    hG.2.1 _ (List.getElem_mem _) R.cells[i] (List.getElem_mem i.2) hm
  -- `k` is a terminal of `i` and NOT a transition pos; `C` also has two distinct transition
  -- terminals in `i`!
  have hkp : C.verts[k.1]'k.2 ∈ R.cells[i].ports := by
    have hv := (Rendition.cycleCellAt_ends_mem hR hG.1 k.1).1
    have hmod : k.1 % C.verts.length = k.1 := Nat.mod_eq_of_lt k.2
    simp only [hki, hmod] at hv
    exact hR.node_in_cell_is_port (List.getElem_mem i.2) hv hkn
  -- Find the entry and exit transition positions of `C`'s passage through `i`:
  -- walk backward/forward from `k` (just like `two_ports_of_mem_cell`).
  obtain ⟨u, v, huv, huC, hvC, hup, hvp⟩ := hG.two_ports_of_mem_cell hR (List.getElem_mem _) hm
  classical
  let tps := transPositions hR hG.1
  have htps2 : 2 ≤ tps.length := by
    have := hG.transitionNodes_length_ge_two hR
    rwa [← transPositions_map_verts hR hG.1, List.length_map] at this
  -- Find a transition position `p_start` entering `i` by walking backward from `k`.
  obtain ⟨i₁, i₂, hi12, ⟨e₁, he₁, hc₁⟩, ⟨e₂, he₂, hc₂⟩⟩ := hG.2.2
  have hex_other : ∃ b : ℕ, b < C.verts.length ∧ Rendition.cycleCellAt hR hG.1 b ≠ i := by
    by_cases h1 : i₁ = i
    · rcases List.mem_iff_getElem.mp he₂ with ⟨b, hb, rfl⟩
      have hbL : b < C.verts.length := hG.1.2.1 ▸ hb
      exact ⟨b, hbL, by rw [Rendition.cycleCellAt_eq_of_lt hR hG.1 hbL, (Rendition.cellOfEdge_eq_iff hR _).mpr hc₂]
                        exact fun h => hi12 (h1.trans h.symm)⟩
    · rcases List.mem_iff_getElem.mp he₁ with ⟨b, hb, rfl⟩
      have hbL : b < C.verts.length := hG.1.2.1 ▸ hb
      exact ⟨b, hbL, by rw [Rendition.cycleCellAt_eq_of_lt hR hG.1 hbL, (Rendition.cellOfEdge_eq_iff hR _).mpr hc₁]
                        exact h1⟩
  obtain ⟨b, hbL, hfb⟩ := hex_other
  let f := Rendition.cycleCellAt hR hG.1
  have hex_fwd : ∃ d < C.verts.length, f (k.1 + d) ≠ i := by
    refine ⟨(b + C.verts.length - k.1) % C.verts.length, Nat.mod_lt _ hG.1.1, ?_⟩
    have hmod : (k.1 + (b + C.verts.length - k.1) % C.verts.length) % C.verts.length = b % C.verts.length := by
      rw [Nat.add_mod_mod]
      have : k.1 + (b + C.verts.length - k.1) = b + C.verts.length := by omega
      rw [this, Nat.add_mod_right]
    dsimp only [f]; rw [Rendition.cycleCellAt_congr hR hG.1 hmod]; exact hfb
  have hex_bwd : ∃ d < C.verts.length, f (k.1 + C.verts.length - d) ≠ i := by
    refine ⟨(k.1 + C.verts.length - b) % C.verts.length, Nat.mod_lt _ hG.1.1, ?_⟩
    have hmod : (k.1 + C.verts.length - (k.1 + C.verts.length - b) % C.verts.length) % C.verts.length =
        b % C.verts.length := by
      have h1 : (k.1 + C.verts.length - b) % C.verts.length =
          if b ≤ k.1 then k.1 - b else k.1 + C.verts.length - b := by
        split_ifs with hle
        · have : k.1 + C.verts.length - b = (k.1 - b) + C.verts.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · exact Nat.mod_eq_of_lt (by omega)
      rw [h1]; split_ifs with hle
      · have : k.1 + C.verts.length - (k.1 - b) = b + C.verts.length := by omega
        rw [this, Nat.add_mod_right]
      · have : k.1 + C.verts.length - (k.1 + C.verts.length - b) = b := by omega
        rw [this]
    dsimp only [f]; rw [Rendition.cycleCellAt_congr hR hG.1 hmod]; exact hfb
  let df := Nat.find hex_fwd
  let db := Nat.find hex_bwd
  have hdf := Nat.find_spec hex_fwd
  have hdb := Nat.find_spec hex_bwd
  have hdf_pos : 0 < df := by
    by_contra h0; have h0' : df = 0 := by omega
    have hne : f (k.1 + df) ≠ i := hdf.2; rw [h0', Nat.add_zero] at hne; exact hne hki
  have hdb_pos : 0 < db := by
    by_contra h0; have h0' : db = 0 := by omega
    have hne : f (k.1 + C.verts.length - db) ≠ i := hdb.2; rw [h0', Nat.sub_zero] at hne
    exact hne ((Rendition.cycleCellAt_add_length hR hG.1 k.1).trans hki)
  have hdf_prev : f (k.1 + df - 1) = i := by
    have hnot := Nat.find_min hex_fwd (show df - 1 < df by omega)
    push Not at hnot
    have heq : k.1 + (df - 1) = k.1 + df - 1 := by omega
    exact heq ▸ hnot (by omega)
  have hdb_prev : f (k.1 + C.verts.length - (db - 1)) = i := by
    have hnot := Nat.find_min hex_bwd (show db - 1 < db by omega)
    push Not at hnot; exact hnot (by omega)
  let k₁ : Fin C.verts.length := ⟨(k.1 + C.verts.length - (db - 1)) % C.verts.length, Nat.mod_lt _ hG.1.1⟩
  let k₂ : Fin C.verts.length := ⟨(k.1 + df) % C.verts.length, Nat.mod_lt _ hG.1.1⟩
  have hk₁_t : Rendition.IsTransitionPos hR hG.1 k₁ := by
    have hne : f (k.1 + C.verts.length - db) ≠ f (k.1 + C.verts.length - db + 1) := by
      have hs : k.1 + C.verts.length - db + 1 = k.1 + C.verts.length - (db - 1) := by omega
      rw [hs, hdb_prev]; exact hdb.2
    have h := Rendition.isTransitionPos_of_ne hR hG.1 hne
    have hfin : (⟨(k.1 + C.verts.length - db + 1) % C.verts.length, Nat.mod_lt _ hG.1.1⟩ : Fin C.verts.length) = k₁ :=
      Fin.ext (by dsimp only [k₁]; congr 1; omega)
    rwa [hfin] at h
  have hk₂_t : Rendition.IsTransitionPos hR hG.1 k₂ := by
    have hne : f (k.1 + df - 1) ≠ f (k.1 + df - 1 + 1) := by
      rw [Nat.sub_add_cancel (by omega), hdf_prev]; exact hdf.2.symm
    have h := Rendition.isTransitionPos_of_ne hR hG.1 hne
    have hfin : (⟨(k.1 + df - 1 + 1) % C.verts.length, Nat.mod_lt _ hG.1.1⟩ : Fin C.verts.length) = k₂ :=
      Fin.ext (by dsimp only [k₂]; rw [Nat.sub_add_cancel (by omega)])
    rwa [hfin] at h
  have hk₁_ne_k : k₁ ≠ k := fun h => hnt (h ▸ hk₁_t)
  have hk₂_ne_k : k₂ ≠ k := fun h => hnt (h ▸ hk₂_t)
  have hsum_le : df + db ≤ C.verts.length := by
    by_contra hgt
    have hnot := Nat.find_min hex_fwd (show C.verts.length - db < df by omega)
    push Not at hnot
    have heq_idx : k.1 + (C.verts.length - db) = k.1 + C.verts.length - db := by omega
    exact hdb.2 (heq_idx ▸ hnot (by omega))
  have hk₁_ne_k₂ : k₁ ≠ k₂ := by
    intro heq
    have hmod := congrArg Fin.val heq; dsimp only [k₁, k₂] at hmod
    have hadd : (k.1 + C.verts.length - (db - 1) + (df + db - 1)) % C.verts.length =
        (k.1 + df) % C.verts.length := by
      have : k.1 + C.verts.length - (db - 1) + (df + db - 1) = (k.1 + df) + C.verts.length := by omega
      rw [this, Nat.add_mod_right]
    have hadd' : ((k.1 + C.verts.length - (db - 1)) % C.verts.length + (df + db - 1)) % C.verts.length =
        (k.1 + df) % C.verts.length := by rwa [Nat.mod_add_mod]
    rw [hmod] at hadd'
    set r := (k.1 + df) % C.verts.length
    have hr : r < C.verts.length := Nat.mod_lt _ hG.1.1
    by_cases hs : r + (df + db - 1) < C.verts.length
    · rw [Nat.mod_eq_of_lt hs] at hadd'; omega
    · have hsub : (r + (df + db - 1)) % C.verts.length = r + (df + db - 1) - C.verts.length := by
        have hx : r + (df + db - 1) = (r + (df + db - 1) - C.verts.length) + C.verts.length := by omega
        conv_lhs => rw [hx]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hsub] at hadd'; omega
  have hp1 : C.verts[k₁.1]'k₁.2 ∈ R.cells[i].ports := by
    have hv := (Rendition.cycleCellAt_ends_mem hR hG.1 (k.1 + C.verts.length - (db - 1))).1
    have hce' : Rendition.cycleCellAt hR hG.1 (k.1 + C.verts.length - (db - 1)) = i := hdb_prev
    simp only [hce'] at hv
    exact hR.node_in_cell_is_port (List.getElem_mem i.2) hv (Rendition.isTransitionPos_isNode hR hG.1 hk₁_t)
  have hp2 : C.verts[k₂.1]'k₂.2 ∈ R.cells[i].ports := by
    have hv := (Rendition.cycleCellAt_ends_mem hR hG.1 (k.1 + df - 1)).2
    have hce' : Rendition.cycleCellAt hR hG.1 (k.1 + df - 1) = i := hdf_prev
    simp only [hce', Nat.sub_add_cancel (by omega : 1 ≤ k.1 + df)] at hv
    exact hR.node_in_cell_is_port (List.getElem_mem i.2) hv (Rendition.isTransitionPos_isNode hR hG.1 hk₂_t)
  let v1 := C.verts[k₁.1]'k₁.2
  let v2 := C.verts[k.1]'k.2
  let v3 := C.verts[k₂.1]'k₂.2
  have hinj : ∀ p q : Fin C.verts.length, p ≠ q → C.verts[p.1]'p.2 ≠ C.verts[q.1]'q.2 :=
    fun p q hpq h => hpq (Fin.ext ((List.Nodup.getElem_inj_iff hG.1.2.2.1).mp h))
  have hsub : ({v1, v2, v3} : Finset ℕ) ⊆ R.cells[i].ports.toFinset := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [List.mem_toFinset]
    rcases hx with rfl | rfl | rfl
    · exact hp1
    · exact hkp
    · exact hp2
  have hcard3 : ({v1, v2, v3} : Finset ℕ).card = 3 := by
    have h1 : v1 ∉ ({v2, v3} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hinj _ _ hk₁_ne_k, hinj _ _ hk₁_ne_k₂⟩
    have h2 : v2 ∉ ({v3} : Finset ℕ) := by
      simp only [Finset.mem_singleton]; exact hinj _ _ hk₂_ne_k.symm
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_singleton]
  have hnd_ports := (hR.cell_props (List.getElem_mem i.2)).1
  have hcard_ports : R.cells[i].ports.toFinset.card = R.cells[i].ports.length :=
    List.toFinset_card_of_nodup hnd_ports
  have hlen3 : R.cells[i].ports.length = 3 := by
    have := Finset.card_le_card hsub; omega
  have hset_eq : ({v1, v2, v3} : Finset ℕ) = R.cells[i].ports.toFinset :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  refine ⟨hlen3, fun p hp => ?_⟩
  have hp' : p ∈ ({v1, v2, v3} : Finset ℕ) := hset_eq.symm ▸ List.mem_toFinset.mpr hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  rcases hp' with rfl | rfl | rfl <;> exact List.getElem_mem _

/-- Comparing `OnCycle (fullTrace C)` and `OnCycle (stdTrack C)` on every chord of an non-vortex
cell. -/
private theorem fullTrace_vs_stdTrack_chord {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) {C : Cycle}
    (hG : Rendition.IsGrounded S R C) (hAv : Rendition.AvoidsCenter R C)
    (i : Fin R.cells.length) (hi : i.1 ≠ R.center)
    {a b : ℕ} (ha : a ∈ R.cells[i].ports) (hb : b ∈ R.cells[i].ports) (hab : a ≠ b) :
    let F := T.fullTrace hR hG hAv
    let K := T.stdTrack hR hG hAv
    let ch := (T.cellData i hi).chord a b
    (IsBypassedCell hR hG i → (T.map.OnCycle K ch ↔ ¬ T.map.OnCycle F ch)) ∧
    (¬ IsBypassedCell hR hG i → (T.map.OnCycle K ch ↔ T.map.OnCycle F ch)) := by
  classical
  intro F K ch
  let nps := nodePositions R C
  let tps := transPositions hR hG.1
  have hnps2 : 2 ≤ nps.length := by
    have := hG.cycleNodes_length_ge_two hR
    rwa [← nodePositions_map_verts R C, List.length_map] at this
  have htps2 : 2 ≤ tps.length := by
    have := hG.transitionNodes_length_ge_two hR
    rwa [← transPositions_map_verts hR hG.1, List.length_map] at this
  have hF_len : F.length = nps.length := by
    dsimp only [F]; rw [fullTrace_length, ← nodePositions_map_verts R C, List.length_map]
  have hK_len : K.length = tps.length := by
    dsimp only [K]; rw [stdTrack_length, ← transPositions_map_verts hR hG.1, List.length_map]
  have hK_iff : T.map.OnCycle K ch ↔
      ∃ r : Fin tps.length,
        Rendition.cycleCellAt hR hG.1 (tps[r]).1 = i ∧
        let u := C.verts[(tps[r]).1]'(tps[r]).2
        let v := C.verts[(tps[(r.1 + 1) % tps.length]'(Nat.mod_lt _ (Fin.pos r))).1]'
          (tps[(r.1 + 1) % tps.length]'(Nat.mod_lt _ (Fin.pos r))).2
        (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
    constructor
    · rintro ⟨c, hc, hse⟩
      rcases List.mem_iff_getElem.mp hc with ⟨r, hr, rfl⟩
      have hr' : r < tps.length := hK_len ▸ hr
      let a_r := tps[r]'hr'
      let b_r := tps[(r + 1) % tps.length]'(Nat.mod_lt _ (by omega))
      let c_r := Rendition.cycleCellAt hR hG.1 a_r.1
      have hnb := no_pred_between_consecutive hG.1.1 (Rendition.IsTransitionPos hR hG.1)
        tps (transPositions_strictMono hR hG.1) (fun k hk => (mem_transPositions_iff hR hG.1 k).mpr hk)
        r hr' htps2
      have hseg := segment_cell_ports hR hG hAv hnb.1
        (Rendition.isTransitionPos_isNode hR hG.1 ((mem_transPositions_iff hR hG.1 _).mp (List.getElem_mem hr')))
        (Rendition.isTransitionPos_isNode hR hG.1 ((mem_transPositions_iff hR hG.1 _).mp (List.getElem_mem (Nat.mod_lt _ (by omega : 0 < tps.length)))))
        hnb.2
      have hKr : K[r]'hr = (T.cellData c_r hseg.1).chord (C.verts[a_r.1]'a_r.2) (C.verts[b_r.1]'b_r.2) :=
        T.stdTrack_getElem hR hG hAv r hr hr' hseg.1
      rw [hKr] at hse
      have hci : c_r = i := by
        by_contra hne
        exact T.chords_disjoint_cells c_r i hseg.1 hi hne
          _ hseg.2.2.1 _ hseg.2.2.2.1 hseg.2.1 a ha b hb hab hse
      refine ⟨⟨r, hr'⟩, hci, ?_⟩
      have hse' : T.map.SameEdge ((T.cellData i hi).chord (C.verts[a_r.1]'a_r.2) (C.verts[b_r.1]'b_r.2)) ch := by
        rwa [T.cellData_chord_congr hseg.1 hi hci] at hse
      exact ((T.cellData i hi).chord_sameEdge_iff
        _ (hci ▸ hseg.2.2.1) _ (hci ▸ hseg.2.2.2.1) hseg.2.1 a ha b hb hab).mp hse'
    · rintro ⟨r, hcr, hpair⟩
      have hr : r.1 < K.length := hK_len.symm ▸ r.2
      refine ⟨K[r.1]'hr, List.getElem_mem hr, ?_⟩
      let a_r := tps[r]
      let b_r := tps[(r.1 + 1) % tps.length]'(Nat.mod_lt _ (Fin.pos r))
      have hnb := no_pred_between_consecutive hG.1.1 (Rendition.IsTransitionPos hR hG.1)
        tps (transPositions_strictMono hR hG.1) (fun k hk => (mem_transPositions_iff hR hG.1 k).mpr hk)
        r.1 r.2 htps2
      have hseg := segment_cell_ports hR hG hAv hnb.1
        (Rendition.isTransitionPos_isNode hR hG.1 ((mem_transPositions_iff hR hG.1 _).mp (List.getElem_mem r.2)))
        (Rendition.isTransitionPos_isNode hR hG.1 ((mem_transPositions_iff hR hG.1 _).mp (List.getElem_mem (Nat.mod_lt _ (Fin.pos r)))))
        hnb.2
      have hKr : K[r.1]'hr = (T.cellData i hi).chord (C.verts[a_r.1]'a_r.2) (C.verts[b_r.1]'b_r.2) :=
        (T.stdTrack_getElem hR hG hAv r.1 hr r.2 hseg.1).trans (T.cellData_chord_congr hseg.1 hi hcr _ _)
      rw [hKr]
      exact ((T.cellData i hi).chord_sameEdge_iff
        _ (hcr ▸ hseg.2.2.1) _ (hcr ▸ hseg.2.2.2.1) hseg.2.1 a ha b hb hab).mpr hpair
  have hF_iff : T.map.OnCycle F ch ↔
      ∃ q : Fin nps.length,
        Rendition.cycleCellAt hR hG.1 (nps[q]).1 = i ∧
        let u := C.verts[(nps[q]).1]'(nps[q]).2
        let v := C.verts[(nps[(q.1 + 1) % nps.length]'(Nat.mod_lt _ (Fin.pos q))).1]'
          (nps[(q.1 + 1) % nps.length]'(Nat.mod_lt _ (Fin.pos q))).2
        (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
    constructor
    · rintro ⟨c, hc, hse⟩
      rcases List.mem_iff_getElem.mp hc with ⟨q, hq, rfl⟩
      have hq' : q < nps.length := hF_len ▸ hq
      let a_q := nps[q]'hq'
      let b_q := nps[(q + 1) % nps.length]'(Nat.mod_lt _ (by omega : 0 < nps.length))
      let c_q := Rendition.cycleCellAt hR hG.1 a_q.1
      have hnb := no_pred_between_consecutive hG.1.1
        (fun k : Fin C.verts.length => R.map.IsNode (C.verts[k.1]'k.2))
        nps (nodePositions_strictMono R C) (fun k hk => (mem_nodePositions_iff R C k).mpr hk)
        q hq' hnps2
      have hseg := segment_cell_ports hR hG hAv hnb.1
        ((mem_nodePositions_iff R C _).mp (List.getElem_mem hq'))
        ((mem_nodePositions_iff R C _).mp (List.getElem_mem (Nat.mod_lt _ (by omega : 0 < nps.length))))
        (fun d hd0 hdlt ht => hnb.2 d hd0 hdlt (Rendition.isTransitionPos_isNode hR hG.1 ht))
      have hFq : F[q]'hq = (T.cellData c_q hseg.1).chord (C.verts[a_q.1]'a_q.2) (C.verts[b_q.1]'b_q.2) :=
        T.fullTrace_getElem hR hG hAv q hq hq' hseg.1
      rw [hFq] at hse
      have hci : c_q = i := by
        by_contra hne
        exact T.chords_disjoint_cells c_q i hseg.1 hi hne
          _ hseg.2.2.1 _ hseg.2.2.2.1 hseg.2.1 a ha b hb hab hse
      refine ⟨⟨q, hq'⟩, hci, ?_⟩
      have hse' : T.map.SameEdge ((T.cellData i hi).chord (C.verts[a_q.1]'a_q.2) (C.verts[b_q.1]'b_q.2)) ch := by
        rwa [T.cellData_chord_congr hseg.1 hi hci] at hse
      exact ((T.cellData i hi).chord_sameEdge_iff
        _ (hci ▸ hseg.2.2.1) _ (hci ▸ hseg.2.2.2.1) hseg.2.1 a ha b hb hab).mp hse'
    · rintro ⟨q, hcq, hpair⟩
      have hq : q.1 < F.length := hF_len.symm ▸ q.2
      refine ⟨F[q.1]'hq, List.getElem_mem hq, ?_⟩
      let a_q := nps[q]
      let b_q := nps[(q.1 + 1) % nps.length]'(Nat.mod_lt _ (Fin.pos q))
      have hnb := no_pred_between_consecutive hG.1.1
        (fun k : Fin C.verts.length => R.map.IsNode (C.verts[k.1]'k.2))
        nps (nodePositions_strictMono R C) (fun k hk => (mem_nodePositions_iff R C k).mpr hk)
        q.1 q.2 hnps2
      have hseg := segment_cell_ports hR hG hAv hnb.1
        ((mem_nodePositions_iff R C _).mp (List.getElem_mem q.2))
        ((mem_nodePositions_iff R C _).mp (List.getElem_mem (Nat.mod_lt _ (Fin.pos q))))
        (fun d hd0 hdlt ht => hnb.2 d hd0 hdlt (Rendition.isTransitionPos_isNode hR hG.1 ht))
      have hFq : F[q.1]'hq = (T.cellData i hi).chord (C.verts[a_q.1]'a_q.2) (C.verts[b_q.1]'b_q.2) :=
        (T.fullTrace_getElem hR hG hAv q.1 hq q.2 hseg.1).trans (T.cellData_chord_congr hseg.1 hi hcq _ _)
      rw [hFq]
      exact ((T.cellData i hi).chord_sameEdge_iff
        _ (hcq ▸ hseg.2.2.1) _ (hcq ▸ hseg.2.2.2.1) hseg.2.1 a ha b hb hab).mpr hpair
  -- Helper: any `k` with `cycleCellAt k = i` forces an entry transition `r₀` into `i`.
  have hentry_of_mem : ∀ k : Fin C.verts.length, Rendition.cycleCellAt hR hG.1 k.1 = i →
      ∃ r : Fin tps.length, Rendition.cycleCellAt hR hG.1 (tps[r]).1 = i := by
    intro k hk
    obtain ⟨i₁, i₂, hi12, ⟨e₁, he₁, hc₁⟩, ⟨e₂, he₂, hc₂⟩⟩ := hG.2.2
    have hex_other : ∃ b : ℕ, b < C.verts.length ∧ Rendition.cycleCellAt hR hG.1 b ≠ i := by
      by_cases h1 : i₁ = i
      · rcases List.mem_iff_getElem.mp he₂ with ⟨b, hb, rfl⟩
        have hbL : b < C.verts.length := hG.1.2.1 ▸ hb
        exact ⟨b, hbL, by rw [Rendition.cycleCellAt_eq_of_lt hR hG.1 hbL, (Rendition.cellOfEdge_eq_iff hR _).mpr hc₂]
                          exact fun h => hi12 (h1.trans h.symm)⟩
      · rcases List.mem_iff_getElem.mp he₁ with ⟨b, hb, rfl⟩
        have hbL : b < C.verts.length := hG.1.2.1 ▸ hb
        exact ⟨b, hbL, by rw [Rendition.cycleCellAt_eq_of_lt hR hG.1 hbL, (Rendition.cellOfEdge_eq_iff hR _).mpr hc₁]
                          exact h1⟩
    obtain ⟨b, hbL, hfb⟩ := hex_other
    let f := Rendition.cycleCellAt hR hG.1
    have hex_bwd : ∃ d < C.verts.length, f (k.1 + C.verts.length - d) ≠ i := by
      refine ⟨(k.1 + C.verts.length - b) % C.verts.length, Nat.mod_lt _ hG.1.1, ?_⟩
      have hmod : (k.1 + C.verts.length - (k.1 + C.verts.length - b) % C.verts.length) % C.verts.length =
          b % C.verts.length := by
        have h1 : (k.1 + C.verts.length - b) % C.verts.length =
            if b ≤ k.1 then k.1 - b else k.1 + C.verts.length - b := by
          split_ifs with hle
          · have : k.1 + C.verts.length - b = (k.1 - b) + C.verts.length := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          · exact Nat.mod_eq_of_lt (by omega)
        rw [h1]; split_ifs with hle
        · have : k.1 + C.verts.length - (k.1 - b) = b + C.verts.length := by omega
          rw [this, Nat.add_mod_right]
        · have : k.1 + C.verts.length - (k.1 + C.verts.length - b) = b := by omega
          rw [this]
      dsimp only [f]; rw [Rendition.cycleCellAt_congr hR hG.1 hmod]; exact hfb
    let db := Nat.find hex_bwd
    have hdb := Nat.find_spec hex_bwd
    have hdb_pos : 0 < db := by
      by_contra h0; have h0' : db = 0 := by omega
      have hne : f (k.1 + C.verts.length - db) ≠ i := hdb.2; rw [h0', Nat.sub_zero] at hne
      exact hne ((Rendition.cycleCellAt_add_length hR hG.1 k.1).trans hk)
    have hdb_prev : f (k.1 + C.verts.length - (db - 1)) = i := by
      have hnot := Nat.find_min hex_bwd (show db - 1 < db by omega)
      push Not at hnot; exact hnot (by omega)
    let entry : Fin C.verts.length := ⟨(k.1 + C.verts.length - (db - 1)) % C.verts.length, Nat.mod_lt _ hG.1.1⟩
    have hentry_t : Rendition.IsTransitionPos hR hG.1 entry := by
      have hne : f (k.1 + C.verts.length - db) ≠ f (k.1 + C.verts.length - db + 1) := by
        have hs : k.1 + C.verts.length - db + 1 = k.1 + C.verts.length - (db - 1) := by omega
        rw [hs, hdb_prev]; exact hdb.2
      have h := Rendition.isTransitionPos_of_ne hR hG.1 hne
      have hfin : (⟨(k.1 + C.verts.length - db + 1) % C.verts.length, Nat.mod_lt _ hG.1.1⟩ : Fin C.verts.length) = entry :=
        Fin.ext (by dsimp only [entry]; congr 1; omega)
      rwa [hfin] at h
    have hm_tps : entry ∈ tps := (mem_transPositions_iff hR hG.1 entry).mpr hentry_t
    rcases List.mem_iff_getElem.mp hm_tps with ⟨r, hr, hget⟩
    refine ⟨⟨r, hr⟩, ?_⟩
    change Rendition.cycleCellAt hR hG.1 (tps[r]'hr).1 = i
    rw [hget]
    dsimp only [entry]
    rw [Rendition.cycleCellAt_congr hR hG.1 (Nat.mod_mod _ _)]
    exact hdb_prev
  by_cases hex_r : ∃ r : Fin tps.length, Rendition.cycleCellAt hR hG.1 (tps[r]).1 = i
  · obtain ⟨r₀, hr₀⟩ := hex_r
    have hr₀_uniq : ∀ r : Fin tps.length, Rendition.cycleCellAt hR hG.1 (tps[r]).1 = i → r = r₀ := by
      intro r hr
      have htr : Rendition.IsTransitionPos hR hG.1 tps[r] :=
        (mem_transPositions_iff hR hG.1 _).mp (List.getElem_mem r.2)
      have htr0 : Rendition.IsTransitionPos hR hG.1 tps[r₀] :=
        (mem_transPositions_iff hR hG.1 _).mp (List.getElem_mem r₀.2)
      have hpeq := hG.unique_passage_in_cell hR htr htr0 hr hr₀
      exact Fin.ext ((List.Nodup.getElem_inj_iff ((transPositions_strictMono hR hG.1).imp (fun h => ne_of_lt h))).mp hpeq)
    let p_start := tps[r₀]
    let p_end := tps[(r₀.1 + 1) % tps.length]'(Nat.mod_lt _ (Fin.pos r₀))
    have hnb0 := no_pred_between_consecutive hG.1.1 (Rendition.IsTransitionPos hR hG.1)
      tps (transPositions_strictMono hR hG.1) (fun k hk => (mem_transPositions_iff hR hG.1 k).mpr hk)
      r₀.1 r₀.2 htps2
    have ht_start : Rendition.IsTransitionPos hR hG.1 p_start :=
      (mem_transPositions_iff hR hG.1 _).mp (List.getElem_mem r₀.2)
    have ht_end : Rendition.IsTransitionPos hR hG.1 p_end :=
      (mem_transPositions_iff hR hG.1 _).mp (List.getElem_mem (Nat.mod_lt _ (Fin.pos r₀)))
    have hseg0 := segment_cell_ports hR hG hAv hnb0.1
      (Rendition.isTransitionPos_isNode hR hG.1 ht_start)
      (Rendition.isTransitionPos_isNode hR hG.1 ht_end) hnb0.2
    -- Every edge of `C` in cell `i` lies strictly in `[p_start, p_end)`!
    have hedge_in_passage : ∀ k : Fin C.verts.length, Rendition.cycleCellAt hR hG.1 k.1 = i →
        ∃ d < cycDist C.verts.length p_start.1 p_end.1,
          k.1 = (p_start.1 + d) % C.verts.length := by
      intro k hk
      let f := Rendition.cycleCellAt hR hG.1
      have hprev_end : f (p_start.1 + C.verts.length - 1) ≠ i := by rw [← hr₀]; exact ht_start
      have hex_b : ∃ d < C.verts.length, f (k.1 + C.verts.length - d) ≠ i := by
        set s := (p_start.1 + C.verts.length - 1) % C.verts.length
        have hsL : s < C.verts.length := Nat.mod_lt _ hG.1.1
        refine ⟨(k.1 + C.verts.length - s) % C.verts.length, Nat.mod_lt _ hG.1.1, ?_⟩
        have hmod : (k.1 + C.verts.length - (k.1 + C.verts.length - s) % C.verts.length) % C.verts.length = s := by
          have h1 : (k.1 + C.verts.length - s) % C.verts.length =
              if s ≤ k.1 then k.1 - s else k.1 + C.verts.length - s := by
            split_ifs with hle
            · have : k.1 + C.verts.length - s = (k.1 - s) + C.verts.length := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            · exact Nat.mod_eq_of_lt (by omega)
          rw [h1]; split_ifs with hle
          · have : k.1 + C.verts.length - (k.1 - s) = s + C.verts.length := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hsL]
          · have : k.1 + C.verts.length - (k.1 + C.verts.length - s) = s := by omega
            rw [this, Nat.mod_eq_of_lt hsL]
        dsimp only [f]
        have h1 : Rendition.cycleCellAt hR hG.1 (k.1 + C.verts.length - (k.1 + C.verts.length - s) % C.verts.length) =
            Rendition.cycleCellAt hR hG.1 s :=
          Rendition.cycleCellAt_congr hR hG.1 (by rw [hmod, Nat.mod_eq_of_lt hsL])
        rw [h1]
        have h2 : Rendition.cycleCellAt hR hG.1 s = Rendition.cycleCellAt hR hG.1 (p_start.1 + C.verts.length - 1) :=
          Rendition.cycleCellAt_congr hR hG.1 (Nat.mod_mod _ _)
        rw [h2]
        exact hprev_end
      let db := Nat.find hex_b
      have hdb := Nat.find_spec hex_b
      have hdb_pos : 0 < db := by
        by_contra h0; have h0' : db = 0 := by omega
        have hne : f (k.1 + C.verts.length - db) ≠ i := hdb.2; rw [h0', Nat.sub_zero] at hne
        exact hne ((Rendition.cycleCellAt_add_length hR hG.1 k.1).trans hk)
      have hdb_prev : f (k.1 + C.verts.length - (db - 1)) = i := by
        have hnot := Nat.find_min hex_b (show db - 1 < db by omega)
        push Not at hnot; exact hnot (by omega)
      let entry : Fin C.verts.length := ⟨(k.1 + C.verts.length - (db - 1)) % C.verts.length, Nat.mod_lt _ hG.1.1⟩
      have hentry_t : Rendition.IsTransitionPos hR hG.1 entry := by
        have hne : f (k.1 + C.verts.length - db) ≠ f (k.1 + C.verts.length - db + 1) := by
          have hs : k.1 + C.verts.length - db + 1 = k.1 + C.verts.length - (db - 1) := by omega
          rw [hs, hdb_prev]; exact hdb.2
        have h := Rendition.isTransitionPos_of_ne hR hG.1 hne
        have hfin : (⟨(k.1 + C.verts.length - db + 1) % C.verts.length, Nat.mod_lt _ hG.1.1⟩ : Fin C.verts.length) = entry :=
          Fin.ext (by dsimp only [entry]; congr 1; omega)
        rwa [hfin] at h
      have hentry_c : f entry.1 = i := by
        dsimp only [f, entry]; rw [Rendition.cycleCellAt_congr hR hG.1 (Nat.mod_mod _ _)]; exact hdb_prev
      have hentry_eq : entry = p_start := hG.unique_passage_in_cell hR hentry_t ht_start hentry_c hr₀
      have hk_eq : k.1 = (p_start.1 + (db - 1)) % C.verts.length := by
        rw [← hentry_eq]; dsimp only [entry]; rw [Nat.mod_add_mod]
        have : k.1 + C.verts.length - (db - 1) + (db - 1) = k.1 + C.verts.length := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt k.2]
      refine ⟨db - 1, ?_, hk_eq⟩
      by_contra hge
      have hcd_p := cycDist_pos p_start.2 p_end.2 (fun h => hnb0.1 (Fin.ext h))
      have hf_end_ne : f p_end.1 ≠ i := by
        have hpe_prev : f (p_start.1 + (cycDist C.verts.length p_start.1 p_end.1 - 1)) = i := by
          have h := hseg0.2.2.2.2 (cycDist C.verts.length p_start.1 p_end.1 - 1) (by
            change cycDist C.verts.length p_start.1 p_end.1 - 1 < cycDist C.verts.length p_start.1 p_end.1
            omega)
          exact h.trans hr₀
        have hmod_pr : (p_end.1 + C.verts.length - 1) % C.verts.length =
            (p_start.1 + (cycDist C.verts.length p_start.1 p_end.1 - 1)) % C.verts.length := by
          have hadd := add_cycDist_mod p_start.2 p_end.2
          have h1 : (p_end.1 + C.verts.length - 1) % C.verts.length =
              ((p_start.1 + cycDist C.verts.length p_start.1 p_end.1) % C.verts.length + (C.verts.length - 1)) % C.verts.length := by
            rw [hadd]; congr 1; omega
          rw [h1, Nat.mod_add_mod]
          have h2 : p_start.1 + cycDist C.verts.length p_start.1 p_end.1 + (C.verts.length - 1) =
              (p_start.1 + (cycDist C.verts.length p_start.1 p_end.1 - 1)) + C.verts.length := by omega
          rw [h2, Nat.add_mod_right]
        have hprev_eq : f (p_end.1 + C.verts.length - 1) = i :=
          (Rendition.cycleCellAt_congr hR hG.1 hmod_pr).trans hpe_prev
        exact fun heq => ht_end (hprev_eq.trans heq.symm)
      have hstep_d : f (p_start.1 + cycDist C.verts.length p_start.1 p_end.1) = i := by
        have hnot := Nat.find_min hex_b (show db - 1 - cycDist C.verts.length p_start.1 p_end.1 < db by omega)
        push Not at hnot
        have hval := hnot (by omega)
        have hmod : (p_start.1 + cycDist C.verts.length p_start.1 p_end.1) % C.verts.length =
            (k.1 + C.verts.length - (db - 1 - cycDist C.verts.length p_start.1 p_end.1)) % C.verts.length := by
          have hle_c : db - 1 - cycDist C.verts.length p_start.1 p_end.1 ≤ C.verts.length := by omega
          have hsub_add : k.1 + C.verts.length - (db - 1 - cycDist C.verts.length p_start.1 p_end.1) =
              k.1 + (C.verts.length - (db - 1 - cycDist C.verts.length p_start.1 p_end.1)) := by omega
          rw [hsub_add, hk_eq, Nat.mod_add_mod]
          have h1 : p_start.1 + (db - 1) + (C.verts.length - (db - 1 - cycDist C.verts.length p_start.1 p_end.1)) =
              (p_start.1 + cycDist C.verts.length p_start.1 p_end.1) + C.verts.length := by omega
          rw [h1, Nat.add_mod_right]
        exact (Rendition.cycleCellAt_congr hR hG.1 hmod).trans hval
      have hcongr_end : f (p_start.1 + cycDist C.verts.length p_start.1 p_end.1) = f p_end.1 :=
        Rendition.cycleCellAt_congr hR hG.1 (by rw [add_cycDist_mod p_start.2 p_end.2, Nat.mod_eq_of_lt p_end.2])
      exact hf_end_ne (hcongr_end.symm.trans hstep_d)
    -- Locate `p_start` in `nps` at index `qs`.
    have hps_mem : p_start ∈ nps :=
      (mem_nodePositions_iff R C p_start).mpr (Rendition.isTransitionPos_isNode hR hG.1 ht_start)
    rcases List.mem_iff_getElem.mp hps_mem with ⟨qs, hqs, hps_eq⟩
    let q1 := (qs + 1) % nps.length
    have hq1 : q1 < nps.length := Nat.mod_lt _ (by omega)
    let p_mid := nps[q1]'hq1
    have hnb_qs := no_pred_between_consecutive hG.1.1
      (fun k : Fin C.verts.length => R.map.IsNode (C.verts[k.1]'k.2))
      nps (nodePositions_strictMono R C) (fun k hk => (mem_nodePositions_iff R C k).mpr hk)
      qs hqs hnps2
    have hcd_le : cycDist C.verts.length p_start.1 p_mid.1 ≤ cycDist C.verts.length p_start.1 p_end.1 := by
      by_contra hgt
      have hcd_pos := cycDist_pos p_start.2 p_end.2 (fun h => hnb0.1 (Fin.ext h))
      have hbad := hnb_qs.2 (cycDist C.verts.length p_start.1 p_end.1) hcd_pos (by
        change cycDist C.verts.length p_start.1 p_end.1 < cycDist C.verts.length (nps[qs]'hqs).1 p_mid.1
        rw [hps_eq]; omega)
      have hmod : (⟨((nps[qs]'hqs).1 + cycDist C.verts.length p_start.1 p_end.1) % C.verts.length, Nat.mod_lt _ hG.1.1⟩ : Fin C.verts.length) = p_end :=
        Fin.ext (by dsimp only; rw [hps_eq, add_cycDist_mod p_start.2 p_end.2])
      rw [hmod] at hbad
      exact hbad (Rendition.isTransitionPos_isNode hR hG.1 ht_end)
    let u₀ := C.verts[p_start.1]'p_start.2
    let v₀ := C.verts[p_end.1]'p_end.2
    have hK_simp : T.map.OnCycle K ch ↔ (u₀ = a ∧ v₀ = b) ∨ (u₀ = b ∧ v₀ = a) := by
      rw [hK_iff]
      constructor
      · rintro ⟨r, hr, hp⟩; rw [hr₀_uniq r hr] at hp; exact hp
      · intro hp; exact ⟨r₀, hr₀, hp⟩
    by_cases hmid : p_mid = p_end
    · -- No internal node between `p_start` and `p_end`!
      have hnot_byp : ¬ IsBypassedCell hR hG i := by
        rintro ⟨k, hnt, hkn, hki⟩
        obtain ⟨d, hdlt, hkd⟩ := hedge_in_passage k hki
        rcases Nat.eq_zero_or_pos d with rfl | hdpos
        · have hkeq : k = p_start := Fin.ext (by simpa [Nat.mod_eq_of_lt p_start.2] using hkd)
          exact hnt (hkeq ▸ ht_start)
        · have hbad := hnb_qs.2 d hdpos (by
            change d < cycDist C.verts.length (nps[qs]'hqs).1 p_mid.1
            rw [hps_eq, hmid]; exact hdlt)
          have hfin : (⟨((nps[qs]'hqs).1 + d) % C.verts.length, Nat.mod_lt _ hG.1.1⟩ : Fin C.verts.length) = k :=
            Fin.ext (by dsimp only; rw [hps_eq, hkd])
          rw [hfin] at hbad; exact hbad hkn
      have hq_uniq : ∀ q : Fin nps.length, Rendition.cycleCellAt hR hG.1 (nps[q]).1 = i → q.1 = qs := by
        intro q hq_cell
        obtain ⟨d, hdlt, hkd⟩ := hedge_in_passage nps[q] hq_cell
        rcases Nat.eq_zero_or_pos d with rfl | hdpos
        · have hpeq : nps[q] = nps[qs]'hqs := by
            rw [hps_eq]; exact Fin.ext (by simpa [Nat.mod_eq_of_lt p_start.2] using hkd)
          exact (List.Nodup.getElem_inj_iff ((nodePositions_strictMono R C).imp (fun h => ne_of_lt h))).mp hpeq
        · have hbad := hnb_qs.2 d hdpos (by
            change d < cycDist C.verts.length (nps[qs]'hqs).1 p_mid.1
            rw [hps_eq, hmid]; exact hdlt)
          have hfin : (⟨((nps[qs]'hqs).1 + d) % C.verts.length, Nat.mod_lt _ hG.1.1⟩ : Fin C.verts.length) = nps[q] :=
            Fin.ext (by dsimp only; rw [hps_eq, hkd])
          rw [hfin] at hbad
          exact (hbad ((mem_nodePositions_iff R C _).mp (List.getElem_mem q.2))).elim
      refine ⟨fun hb => (hnot_byp hb).elim, fun _ => ?_⟩
      rw [hK_simp, hF_iff]
      constructor
      · intro hp
        refine ⟨⟨qs, hqs⟩, ?_, ?_⟩
        · change Rendition.cycleCellAt hR hG.1 (nps[qs]'hqs).1 = i
          rw [hps_eq]; exact hr₀
        · simpa only [Fin.getElem_fin, hps_eq, show nps[(qs + 1) % nps.length] = p_end from hmid] using hp
      · rintro ⟨q, hqc, hp⟩
        have hqeq : q = ⟨qs, hqs⟩ := Fin.ext (hq_uniq q hqc)
        subst hqeq
        simpa only [Fin.getElem_fin, hps_eq, show nps[(qs + 1) % nps.length] = p_end from hmid] using hp
    · -- There IS an internal node `p_mid = nps[q1]` strictly between `p_start` and `p_end`!
      have hd1_pos : 0 < cycDist C.verts.length p_start.1 p_mid.1 :=
        cycDist_pos p_start.2 p_mid.2 (fun h => hnb_qs.1 (hps_eq ▸ Fin.ext h))
      have hd1_lt : cycDist C.verts.length p_start.1 p_mid.1 < cycDist C.verts.length p_start.1 p_end.1 := by
        have hne : cycDist C.verts.length p_start.1 p_mid.1 ≠ cycDist C.verts.length p_start.1 p_end.1 := by
          intro heq
          apply hmid; apply Fin.ext
          rw [← add_cycDist_mod p_start.2 p_mid.2, heq, add_cycDist_mod p_start.2 p_end.2]
        omega
      have hmid_cell : Rendition.cycleCellAt hR hG.1 p_mid.1 = i := by
        have hmod : (p_start.1 + cycDist C.verts.length p_start.1 p_mid.1) % C.verts.length =
            p_mid.1 % C.verts.length :=
          (add_cycDist_mod p_start.2 p_mid.2).trans (Nat.mod_eq_of_lt p_mid.2).symm
        exact (Rendition.cycleCellAt_congr hR hG.1 hmod).symm.trans ((hseg0.2.2.2.2 _ hd1_lt).trans hr₀)
      have hmid_nt : ¬ Rendition.IsTransitionPos hR hG.1 p_mid := by
        have h := hnb0.2 (cycDist C.verts.length p_start.1 p_mid.1) hd1_pos hd1_lt
        change ¬ Rendition.IsTransitionPos hR hG.1
          ⟨(p_start.1 + cycDist C.verts.length p_start.1 p_mid.1) % C.verts.length, Nat.mod_lt _ hG.1.1⟩ at h
        have hfin : (⟨(p_start.1 + cycDist C.verts.length p_start.1 p_mid.1) % C.verts.length, Nat.mod_lt _ hG.1.1⟩ : Fin C.verts.length) = p_mid :=
          Fin.ext (add_cycDist_mod p_start.2 p_mid.2)
        rwa [hfin] at h
      have hmid_node : R.map.IsNode (C.verts[p_mid.1]'p_mid.2) :=
        (mem_nodePositions_iff R C _).mp (List.getElem_mem hq1)
      have hbyp : IsBypassedCell hR hG i := ⟨p_mid, hmid_nt, hmid_node, hmid_cell⟩
      -- Furthermore, `nps[(q1 + 1) % nps.length] = p_end` (cannot be a 4th terminal in cell `i`!)
      let q2 := (q1 + 1) % nps.length
      have hq2 : q2 < nps.length := Nat.mod_lt _ (by omega)
      have hmid_port : C.verts[p_mid.1]'p_mid.2 ∈ R.cells[i].ports := by
        have hv := (Rendition.cycleCellAt_ends_mem hR hG.1 p_mid.1).1
        have hmod : p_mid.1 % C.verts.length = p_mid.1 := Nat.mod_eq_of_lt p_mid.2
        simp only [hmid_cell, hmod] at hv
        exact hR.node_in_cell_is_port (List.getElem_mem i.2) hv hmid_node
      have hnb_q1 := no_pred_between_consecutive hG.1.1
        (fun k : Fin C.verts.length => R.map.IsNode (C.verts[k.1]'k.2))
        nps (nodePositions_strictMono R C) (fun k hk => (mem_nodePositions_iff R C k).mpr hk)
        q1 hq1 hnps2
      have hcd_mid_end : cycDist C.verts.length p_start.1 p_mid.1 + cycDist C.verts.length p_mid.1 p_end.1 =
          cycDist C.verts.length p_start.1 p_end.1 := by
        have hsum_mod : (p_start.1 + (cycDist C.verts.length p_start.1 p_mid.1 + cycDist C.verts.length p_mid.1 p_end.1)) % C.verts.length = p_end.1 := by
          rw [← Nat.add_assoc, ← Nat.mod_add_mod, add_cycDist_mod p_start.2 p_mid.2, add_cycDist_mod p_mid.2 p_end.2]
        have hcd1 := cycDist_lt p_start.2 p_mid.2 (fun h => hnb_qs.1 (hps_eq ▸ Fin.ext h))
        have hcd2 := cycDist_lt p_mid.2 p_end.2 (fun h => hmid (Fin.ext h))
        have hcd0 := cycDist_lt p_start.2 p_end.2 (fun h => hnb0.1 (Fin.ext h))
        unfold cycDist at hd1_lt ⊢
        split_ifs at hd1_lt ⊢ <;> omega
      have hq2_eq : nps[q2]'hq2 = p_end := by
        by_contra hne2
        -- Then `nps[q2]` would lie strictly between `p_mid` and `p_end` (so in cell `i`), giving 4
        -- distinct terminals of `i`!
        have hle2 : cycDist C.verts.length p_mid.1 (nps[q2]'hq2).1 ≤ cycDist C.verts.length p_mid.1 p_end.1 := by
          by_contra hgt2
          have hcd_pos := cycDist_pos p_mid.2 p_end.2 (fun h => hmid (Fin.ext h))
          have hbad := hnb_q1.2 (cycDist C.verts.length p_mid.1 p_end.1) hcd_pos (by simpa [p_mid, q2] using hgt2)
          have hfin : (⟨(p_mid.1 + cycDist C.verts.length p_mid.1 p_end.1) % C.verts.length, Nat.mod_lt _ hG.1.1⟩ : Fin C.verts.length) = p_end :=
            Fin.ext (add_cycDist_mod p_mid.2 p_end.2)
          rw [hfin] at hbad; exact hbad (Rendition.isTransitionPos_isNode hR hG.1 ht_end)
        have hlt2 : cycDist C.verts.length p_mid.1 (nps[q2]'hq2).1 < cycDist C.verts.length p_mid.1 p_end.1 := by
          have hne_d : cycDist C.verts.length p_mid.1 (nps[q2]'hq2).1 ≠ cycDist C.verts.length p_mid.1 p_end.1 := by
            intro heq; apply hne2; apply Fin.ext
            rw [← add_cycDist_mod p_mid.2 (nps[q2]'hq2).2, heq, add_cycDist_mod p_mid.2 p_end.2]
          omega
        have hq2_cell : Rendition.cycleCellAt hR hG.1 (nps[q2]'hq2).1 = i := by
          have hmod : (p_start.1 + (cycDist C.verts.length p_start.1 p_mid.1 +
              cycDist C.verts.length p_mid.1 (nps[q2]'hq2).1)) % C.verts.length =
              (nps[q2]'hq2).1 % C.verts.length := by
            rw [← Nat.add_assoc, ← Nat.mod_add_mod, add_cycDist_mod p_start.2 p_mid.2,
              add_cycDist_mod p_mid.2 (nps[q2]'hq2).2, Nat.mod_eq_of_lt (nps[q2]'hq2).2]
          exact (Rendition.cycleCellAt_congr hR hG.1 hmod).symm.trans
            ((hseg0.2.2.2.2 _ (by change _ < cycDist C.verts.length p_start.1 p_end.1; omega)).trans hr₀)
        have hq2_port : C.verts[(nps[q2]'hq2).1]'(nps[q2]'hq2).2 ∈ R.cells[i].ports := by
          have hv := (Rendition.cycleCellAt_ends_mem hR hG.1 (nps[q2]'hq2).1).1
          have hmod : (nps[q2]'hq2).1 % C.verts.length = (nps[q2]'hq2).1 := Nat.mod_eq_of_lt (nps[q2]'hq2).2
          simp only [hq2_cell, hmod] at hv
          exact hR.node_in_cell_is_port (List.getElem_mem i.2) hv
            ((mem_nodePositions_iff R C _).mp (List.getElem_mem hq2))
        have hq2_ne_s : nps[q2]'hq2 ≠ p_start := by
          intro heq
          have hpos2 := cycDist_pos p_mid.2 (nps[q2]'hq2).2 (fun h => hnb_q1.1 (Fin.ext h))
          have hmod : (p_start.1 + (cycDist C.verts.length p_start.1 p_mid.1 +
              cycDist C.verts.length p_mid.1 (nps[q2]'hq2).1)) % C.verts.length = p_start.1 := by
            rw [← Nat.add_assoc, ← Nat.mod_add_mod, add_cycDist_mod p_start.2 p_mid.2,
              add_cycDist_mod p_mid.2 (nps[q2]'hq2).2, heq]
          have hltL : cycDist C.verts.length p_start.1 p_mid.1 + cycDist C.verts.length p_mid.1 (nps[q2]'hq2).1 < C.verts.length :=
            lt_trans (by omega) (cycDist_lt p_start.2 p_end.2 (fun h => hnb0.1 (Fin.ext h)))
          have hposS : 0 < cycDist C.verts.length p_start.1 p_mid.1 + cycDist C.verts.length p_mid.1 (nps[q2]'hq2).1 := by omega
          set dS := cycDist C.verts.length p_start.1 p_mid.1 + cycDist C.verts.length p_mid.1 (nps[q2]'hq2).1
          by_cases hwrap : p_start.1 + dS < C.verts.length
          · rw [Nat.mod_eq_of_lt hwrap] at hmod; omega
          · have hs : p_start.1 + dS = (p_start.1 + dS - C.verts.length) + C.verts.length := by omega
            rw [hs, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod; omega
        have hinj : ∀ p q : Fin C.verts.length, p ≠ q → C.verts[p.1]'p.2 ≠ C.verts[q.1]'q.2 :=
          fun p q hpq h => hpq (Fin.ext ((List.Nodup.getElem_inj_iff hG.1.2.2.1).mp h))
        let w₀ := C.verts[p_mid.1]'p_mid.2
        let w₁ := C.verts[(nps[q2]'hq2).1]'(nps[q2]'hq2).2
        have hsub : ({u₀, w₀, w₁, v₀} : Finset ℕ) ⊆ R.cells[i].ports.toFinset := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rw [List.mem_toFinset]
          rcases hx with rfl | rfl | rfl | rfl
          · exact hr₀ ▸ hseg0.2.2.1
          · exact hmid_port
          · exact hq2_port
          · exact hr₀ ▸ hseg0.2.2.2.1
        have hcard4 : ({u₀, w₀, w₁, v₀} : Finset ℕ).card = 4 := by
          have h1 : u₀ ∉ ({w₀, w₁, v₀} : Finset ℕ) := by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨hinj _ _ (fun h => hnb_qs.1 (hps_eq ▸ h)), hinj _ _ hq2_ne_s.symm, hinj _ _ hnb0.1⟩
          have h2 : w₀ ∉ ({w₁, v₀} : Finset ℕ) := by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨hinj _ _ hnb_q1.1, hinj _ _ hmid⟩
          have h3 : w₁ ∉ ({v₀} : Finset ℕ) := by
            simp only [Finset.mem_singleton]; exact hinj _ _ hne2
          rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
            Finset.card_insert_of_notMem h3, Finset.card_singleton]
        have hlen3 := (isBypassedCell_ports hR hG hbyp).1
        have hle := calc
          4 = ({u₀, w₀, w₁, v₀} : Finset ℕ).card := hcard4.symm
          _ ≤ R.cells[i].ports.toFinset.card := Finset.card_le_card hsub
          _ ≤ R.cells[i].ports.length := List.toFinset_card_le _
        omega
      -- So the ONLY `q` in `nps` with `cycleCellAt nps[q] = i` are `qs` (`u₀ → w₀`) and `q1` (`w₀ → v₀`)!
      let w₀ := C.verts[p_mid.1]'p_mid.2
      have hq_only : ∀ q : Fin nps.length, Rendition.cycleCellAt hR hG.1 (nps[q]).1 = i →
          q.1 = qs ∨ q.1 = q1 := by
        intro q hq_cell
        obtain ⟨d, hdlt, hkd⟩ := hedge_in_passage nps[q] hq_cell
        have hnd := (nodePositions_strictMono R C).imp (fun h => ne_of_lt h)
        by_cases hd0 : d = 0
        · left
          have hpeq : nps[q] = nps[qs]'hqs := by
            rw [hps_eq]; exact Fin.ext (by simpa [hd0, Nat.mod_eq_of_lt p_start.2] using hkd)
          exact (List.Nodup.getElem_inj_iff hnd).mp hpeq
        · by_cases hdm : d = cycDist C.verts.length p_start.1 p_mid.1
          · right
            have hpeq : nps[q] = nps[q1]'hq1 := by
              exact Fin.ext (by rw [hkd, hdm, add_cycDist_mod p_start.2 p_mid.2])
            exact (List.Nodup.getElem_inj_iff hnd).mp hpeq
          · exfalso
            by_cases hd_lt_m : d < cycDist C.verts.length p_start.1 p_mid.1
            · have hbad := hnb_qs.2 d (by omega) (by simpa [hps_eq] using hd_lt_m)
              have hfin : (⟨((nps[qs]'hqs).1 + d) % C.verts.length, Nat.mod_lt _ hG.1.1⟩ : Fin C.verts.length) = nps[q] :=
                Fin.ext (by rw [hps_eq, hkd])
              rw [hfin] at hbad
              exact hbad ((mem_nodePositions_iff R C _).mp (List.getElem_mem q.2))
            · have hd_gt_m : cycDist C.verts.length p_start.1 p_mid.1 < d := by omega
              have hd2 : d - cycDist C.verts.length p_start.1 p_mid.1 < cycDist C.verts.length p_mid.1 p_end.1 := by omega
              have hbad := hnb_q1.2 (d - cycDist C.verts.length p_start.1 p_mid.1) (by omega)
                (by simpa [p_mid, q2, hq2_eq] using hd2)
              have hfin : (⟨(p_mid.1 + (d - cycDist C.verts.length p_start.1 p_mid.1)) % C.verts.length,
                  Nat.mod_lt _ hG.1.1⟩ : Fin C.verts.length) = nps[q] := by
                apply Fin.ext; dsimp only
                set d1 := cycDist C.verts.length p_start.1 p_mid.1
                have hp_eq : p_mid.1 = (p_start.1 + d1) % C.verts.length :=
                  (add_cycDist_mod p_start.2 p_mid.2).symm
                rw [hp_eq, Nat.mod_add_mod, Nat.add_assoc, Nat.add_sub_of_le (le_of_lt hd_gt_m), ← hkd]
              rw [hfin] at hbad
              exact hbad ((mem_nodePositions_iff R C _).mp (List.getElem_mem q.2))
      have hF_simp : T.map.OnCycle F ch ↔
          ((u₀ = a ∧ w₀ = b) ∨ (u₀ = b ∧ w₀ = a)) ∨ ((w₀ = a ∧ v₀ = b) ∨ (w₀ = b ∧ v₀ = a)) := by
        rw [hF_iff]
        constructor
        · rintro ⟨q, hqc, hp⟩
          rcases hq_only q hqc with hq | hq
          · have hqeq : q = ⟨qs, hqs⟩ := Fin.ext hq; subst hqeq
            exact Or.inl (by simpa only [Fin.getElem_fin, hps_eq] using hp)
          · have hqeq : q = ⟨q1, hq1⟩ := Fin.ext hq; subst hqeq
            exact Or.inr (by simpa only [Fin.getElem_fin, show nps[(q1 + 1) % nps.length] = p_end from hq2_eq] using hp)
        · rintro (hp | hp)
          · refine ⟨⟨qs, hqs⟩, ?_, ?_⟩
            · change Rendition.cycleCellAt hR hG.1 (nps[qs]'hqs).1 = i
              rw [hps_eq]; exact hr₀
            · simpa only [Fin.getElem_fin, hps_eq] using hp
          · refine ⟨⟨q1, hq1⟩, hmid_cell, ?_⟩
            simpa only [Fin.getElem_fin, show nps[(q1 + 1) % nps.length] = p_end from hq2_eq] using hp
      -- Since `R.cells[i].ports` consists of the 3 distinct vertices `{u₀, w₀, v₀}`, ANY distinct pair
      -- `{a, b} ⊆ {u₀, w₀, v₀}` is EITHER `{u₀, v₀}` (in `K`, not `F`) OR `{u₀, w₀}` / `{w₀, v₀}` (in `F`, not `K`)!
      have hinj : ∀ p q : Fin C.verts.length, p ≠ q → C.verts[p.1]'p.2 ≠ C.verts[q.1]'q.2 :=
        fun p q hpq h => hpq (Fin.ext ((List.Nodup.getElem_inj_iff hG.1.2.2.1).mp h))
      have huw : u₀ ≠ w₀ := hinj _ _ (fun h => hnb_qs.1 (hps_eq ▸ h))
      have hwv : w₀ ≠ v₀ := hinj _ _ hmid
      have huv : u₀ ≠ v₀ := hinj _ _ hnb0.1
      have hmem_tri : ∀ x ∈ R.cells[i].ports, x = u₀ ∨ x = w₀ ∨ x = v₀ := by
        have hsub : ({u₀, w₀, v₀} : Finset ℕ) ⊆ R.cells[i].ports.toFinset := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rw [List.mem_toFinset]
          rcases hx with rfl | rfl | rfl
          · exact hr₀ ▸ hseg0.2.2.1
          · exact hmid_port
          · exact hr₀ ▸ hseg0.2.2.2.1
        have hcard3 : ({u₀, w₀, v₀} : Finset ℕ).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [huw, huv]),
            Finset.card_insert_of_notMem (by simp [hwv]), Finset.card_singleton]
        have hlen3 := (isBypassedCell_ports hR hG hbyp).1
        have hnd : R.cells[i].ports.Nodup := (hR.cell_props (List.getElem_mem i.2)).1
        have hcard_p : R.cells[i].ports.toFinset.card = 3 := by
          rw [List.toFinset_card_of_nodup hnd]; exact hlen3
        have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
        intro x hx
        have hx' : x ∈ ({u₀, w₀, v₀} : Finset ℕ) := heq.symm ▸ List.mem_toFinset.mpr hx
        simpa using hx'
      refine ⟨fun _ => ?_, fun hnb => (hnb hbyp).elim⟩
      rw [hK_simp, hF_simp]
      rcases hmem_tri a ha with rfl | rfl | rfl <;> rcases hmem_tri b hb with rfl | rfl | rfl
      all_goals try exact (hab rfl).elim
      all_goals simp [huw, huw.symm, hwv, hwv.symm, huv, huv.symm]
  · -- `C` does NOT traverse cell `i` at all!
    have hnot_byp : ¬ IsBypassedCell hR hG i := fun ⟨k, _, _, hki⟩ => hex_r (hentry_of_mem k hki)
    refine ⟨fun hb => (hnot_byp hb).elim, fun _ => ?_⟩
    rw [hK_iff, hF_iff]
    constructor
    · rintro ⟨r, hr, _⟩; exact (hex_r ⟨r, hr⟩).elim
    · rintro ⟨q, hq, _⟩; exact (hex_r (hentry_of_mem nps[q] hq)).elim

/-- **Claim 10.A (changing to the standard nest track preserves the side of every disjoint layer)**:
switching from `fullTrace C` to `stdTrack C` flips `SameFaceSide` ONLY on the central triangle
faces `faceA` of bypassed 3-terminal cells of `C`. Every other flag (including `centerFlag`,
`outerFlag`, every cell without a bypassed 3-terminal passage, and every flag of any vertex-disjoint
grounded cycle) stays on the exact same side. -/
theorem stdTrack_sameFaceSide_iff {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) {C : Cycle}
    (hG : Rendition.IsGrounded S R C) (hAv : Rendition.AvoidsCenter R C)
    (hsep : T.SeparatesCenter (T.fullTrace hR hG hAv)) :
    let F := T.fullTrace hR hG hAv
    let K := T.stdTrack hR hG hAv
    T.SeparatesCenter K ∧
    ∀ z : Fin T.map.F,
      (∀ (i : Fin R.cells.length) (hi : i.1 ≠ R.center), IsBypassedCell hR hG i →
        ¬ T.map.SameFace z (T.cellData i hi).faceA) →
      (T.onDiskSide K z ↔ T.onDiskSide F z) ∧ (T.onOuterSide K z ↔ T.onOuterSide F z) := by
  classical
  intro F K
  have hF_cyc : T.map.IsCycle F := T.fullTrace_isCycle hR hG hAv
  have hK_cyc : T.map.IsCycle K := T.stdTrack_isCycle hR hG hAv
  let inByp (z : Fin T.map.F) : Prop :=
    ∃ (i : Fin R.cells.length) (hi : i.1 ≠ R.center), IsBypassedCell hR hG i ∧
      T.map.SameFace z (T.cellData i hi).faceA
  let col : Fin T.map.F → Bool := fun z => decide (T.onDiskSide F z)
  let col' : Fin T.map.F → Bool := fun z => if inByp z then !(col z) else col z
  have hcol_fStep : ∀ a b, T.map.fStep a b → col a = col b := by
    intro a b hab
    have hsf : T.map.SameFaceSide F a b := Relation.EqvGen.rel _ _ (Or.inl hab)
    simp only [col, onDiskSide]
    exact decide_eq_decide.mpr ⟨fun h => Relation.EqvGen.trans _ _ _ hsf.symm h,
      fun h => Relation.EqvGen.trans _ _ _ hsf h⟩
  have hinByp_fStep : ∀ a b, T.map.fStep a b → (inByp a ↔ inByp b) := by
    intro a b hab
    have hsf : T.map.SameFace a b := Quot.sound hab
    constructor <;> rintro ⟨i, hi, hb, h⟩
    · exact ⟨i, hi, hb, hsf.symm.trans h⟩
    · exact ⟨i, hi, hb, hsf.trans h⟩
  -- For any flag `z`, `col z ≠ col (t2 z)` iff `OnCycle F z`!
  have hcol_t2_iff : ∀ z : Fin T.map.F, (col z ≠ col (T.map.t2 z)) ↔ T.map.OnCycle F z := by
    intro z
    constructor
    · intro hne
      by_contra hnot
      have hsf : T.map.SameFaceSide F z (T.map.t2 z) := Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot⟩)
      apply hne
      simp only [col, onDiskSide]
      exact decide_eq_decide.mpr ⟨fun h => Relation.EqvGen.trans _ _ _ hsf.symm h,
        fun h => Relation.EqvGen.trans _ _ _ hsf h⟩
    · rintro ⟨c, hc, hse⟩
      obtain ⟨_, hsep_c, _⟩ := Map.cycle_two_sides T.valid.1 T.sphere hF_cyc
      have hnot_side : ¬ T.map.SameFaceSide F z (T.map.t2 z) := by
        intro hside
        apply hsep_c c hc
        rcases (T.map.toMap.sameEdge_iff T.valid.1).mp hse with h | h | h | h
        · rw [h] at hside; exact hside
        · have h1 : T.map.SameFaceSide F c (T.map.t0 c) := Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))
          have h2 : T.map.SameFaceSide F (T.map.t2 (T.map.t0 c)) (T.map.t2 c) := by
            rw [← T.valid.1.t0_t2]; exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl)))
          rw [h] at hside
          exact Relation.EqvGen.trans _ (T.map.t0 c) _ h1 (Relation.EqvGen.trans _ _ _ hside h2)
        · rw [h, T.valid.1.t2_t2] at hside; exact hside.symm
        · have h1 : T.map.SameFaceSide F c (T.map.t0 c) := Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))
          have h2 : T.map.SameFaceSide F (T.map.t0 (T.map.t2 c)) (T.map.t2 c) :=
            Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl)))
          have h3 : T.map.t2 (T.map.t0 (T.map.t2 c)) = T.map.t0 c := by
            rw [T.valid.1.t0_t2, T.valid.1.t2_t2]
          rw [h, h3] at hside
          exact Relation.EqvGen.trans _ (T.map.t0 c) _ h1
            (Relation.EqvGen.trans _ (T.map.t0 (T.map.t2 c)) _ hside.symm h2)
      intro heq
      have hiff : T.onDiskSide F z ↔ T.onDiskSide F (T.map.t2 z) := by
        simpa [col, decide_eq_decide] using heq
      rcases (T.two_sides_dichotomy hF_cyc hsep z).1 with hd | ho
      · exact hnot_side (Relation.EqvGen.trans _ _ _ hd (hiff.mp hd).symm)
      · have ho2 : T.onOuterSide F (T.map.t2 z) :=
          (T.two_sides_dichotomy hF_cyc hsep (T.map.t2 z)).1.resolve_left
            (fun hd2 => (T.two_sides_dichotomy hF_cyc hsep z).2 ⟨hiff.mpr hd2, ho⟩)
        exact hnot_side (Relation.EqvGen.trans _ _ _ ho ho2.symm)
  -- `z` and `t2 z` cannot BOTH satisfy `inByp`!
  have hnot_both_byp : ∀ z : Fin T.map.F, ¬ (inByp z ∧ inByp (T.map.t2 z)) := by
    rintro z ⟨⟨i, hi, hbi, hzi⟩, ⟨j, hj, hbj, hzj⟩⟩
    have hli : R.cells[i].ports.length = 3 := (isBypassedCell_ports hR hG hbi).1
    have hlj : R.cells[j].ports.length = 3 := (isBypassedCell_ports hR hG hbj).1
    obtain ⟨a, ha, b, hb, hab, hsei⟩ := (T.cellData i hi).tri_boundary hli z hzi
    obtain ⟨a', ha', b', hb', hab', hsej⟩ := (T.cellData j hj).tri_boundary hlj (T.map.t2 z) hzj
    have hse_ij : T.map.SameEdge ((T.cellData i hi).chord a b) ((T.cellData j hj).chord a' b') :=
      hsei.symm.trans ((T.map.toMap.sameEdge_t2 z).trans hsej)
    by_cases hij : i = j
    · subst hij
      have hpair := ((T.cellData i hi).chord_sameEdge_iff a ha b hb hab a' ha' b' hb' hab').mp hse_ij
      -- `z` and `t2 z` are on the same chord edge `c = chord i a b`, so one of them is `SameFace` to `t2 c`!
      have ht2_ne := (T.cellData i hi).tri_t2_ne hli a ha b hb hab
      have hc_f : T.map.SameFace ((T.cellData i hi).chord a b) (T.cellData i hi).faceA :=
        (T.cellData i hi).chord_sameFace_faceA a ha b hb hab
      rcases (T.map.toMap.sameEdge_iff T.valid.1).mp hsei.symm with h | h | h | h
      · rw [h] at hzj; exact ht2_ne hzj
      · rw [h, ← T.valid.1.t0_t2] at hzj
        exact ht2_ne ((T.map.toMap.sameFace_t0 _).trans hzj)
      · rw [h] at hzi; exact ht2_ne hzi
      · rw [h] at hzi
        exact ht2_ne ((T.map.toMap.sameFace_t0 _).trans hzi)
    · exact T.chords_disjoint_cells i j hi hj hij a ha b hb hab a' ha' b' hb' hab' hse_ij
  -- Any flag `z` with `OnCycle K z` or `OnCycle F z` is `SameEdge` to some chord of some non-vortex
  -- cell `i`!
  have hon_eq_of_not_byp : ∀ z : Fin T.map.F, ¬ inByp z → ¬ inByp (T.map.t2 z) →
      (T.map.OnCycle K z ↔ T.map.OnCycle F z) := by
    intro z hnb1 hnb2
    have hch_of_mem : ∀ (Γ : List (Fin T.map.F)), (Γ = K ∨ Γ = F) → T.map.OnCycle Γ z →
        ∃ (i : Fin R.cells.length) (hi : i.1 ≠ R.center) (a b : ℕ),
          a ∈ R.cells[i].ports ∧ b ∈ R.cells[i].ports ∧ a ≠ b ∧
          T.map.SameEdge z ((T.cellData i hi).chord a b) := by
      intro Γ hΓ ⟨c, hc, hse⟩
      rcases hΓ with rfl | rfl
      · rcases List.mem_iff_getElem.mp hc with ⟨r, hr, rfl⟩
        let tps := transPositions hR hG.1
        have htps2 : 2 ≤ tps.length := by
          have := hG.transitionNodes_length_ge_two hR
          rwa [← transPositions_map_verts hR hG.1, List.length_map] at this
        have hlen : K.length = tps.length := by
          dsimp only [K]; rw [stdTrack_length, ← transPositions_map_verts hR hG.1, List.length_map]
        have hr' : r < tps.length := hlen ▸ hr
        have hnb := no_pred_between_consecutive hG.1.1 (Rendition.IsTransitionPos hR hG.1)
          tps (transPositions_strictMono hR hG.1) (fun k hk => (mem_transPositions_iff hR hG.1 k).mpr hk)
          r hr' htps2
        have hseg := segment_cell_ports hR hG hAv hnb.1
          (Rendition.isTransitionPos_isNode hR hG.1 ((mem_transPositions_iff hR hG.1 _).mp (List.getElem_mem hr')))
          (Rendition.isTransitionPos_isNode hR hG.1 ((mem_transPositions_iff hR hG.1 _).mp (List.getElem_mem (Nat.mod_lt _ (by omega : 0 < tps.length)))))
          hnb.2
        refine ⟨_, hseg.1, _, _, hseg.2.2.1, hseg.2.2.2.1, hseg.2.1, ?_⟩
        rw [← T.stdTrack_getElem hR hG hAv r hr hr' hseg.1]; exact hse.symm
      · rcases List.mem_iff_getElem.mp hc with ⟨q, hq, rfl⟩
        let nps := nodePositions R C
        have hnps2 : 2 ≤ nps.length := by
          have := hG.cycleNodes_length_ge_two hR
          rwa [← nodePositions_map_verts R C, List.length_map] at this
        have hlen : F.length = nps.length := by
          dsimp only [F]; rw [fullTrace_length, ← nodePositions_map_verts R C, List.length_map]
        have hq' : q < nps.length := hlen ▸ hq
        have hnb := no_pred_between_consecutive hG.1.1
          (fun k : Fin C.verts.length => R.map.IsNode (C.verts[k.1]'k.2))
          nps (nodePositions_strictMono R C) (fun k hk => (mem_nodePositions_iff R C k).mpr hk)
          q hq' hnps2
        have hseg := segment_cell_ports hR hG hAv hnb.1
          ((mem_nodePositions_iff R C _).mp (List.getElem_mem hq'))
          ((mem_nodePositions_iff R C _).mp (List.getElem_mem (Nat.mod_lt _ (by omega : 0 < nps.length))))
          (fun d hd0 hdlt ht => hnb.2 d hd0 hdlt (Rendition.isTransitionPos_isNode hR hG.1 ht))
        refine ⟨_, hseg.1, _, _, hseg.2.2.1, hseg.2.2.2.1, hseg.2.1, ?_⟩
        rw [← T.fullTrace_getElem hR hG hAv q hq hq' hseg.1]; exact hse.symm
    have hsame_on : ∀ (Γ : List (Fin T.map.F)) (u v : Fin T.map.F), T.map.SameEdge u v →
        (T.map.OnCycle Γ u ↔ T.map.OnCycle Γ v) := fun Γ u v huv =>
      ⟨fun ⟨c, hc, h⟩ => ⟨c, hc, h.trans huv⟩, fun ⟨c, hc, h⟩ => ⟨c, hc, h.trans huv.symm⟩⟩
    have hnot_byp_of_chord : ∀ (i : Fin R.cells.length) (hi : i.1 ≠ R.center) (a b : ℕ)
        (ha : a ∈ R.cells[i].ports) (hb : b ∈ R.cells[i].ports) (hab : a ≠ b),
        T.map.SameEdge z ((T.cellData i hi).chord a b) → ¬ IsBypassedCell hR hG i := by
      intro i hi a b ha hb hab hse hbi
      have hc_f := (T.cellData i hi).chord_sameFace_faceA a ha b hb hab
      rcases (T.map.toMap.sameEdge_iff T.valid.1).mp hse.symm with h | h | h | h
      · exact hnb1 ⟨i, hi, hbi, h ▸ hc_f⟩
      · exact hnb1 ⟨i, hi, hbi, h ▸ (T.map.toMap.sameFace_t0 _).symm.trans hc_f⟩
      · exact hnb2 ⟨i, hi, hbi, by rw [h, T.valid.1.t2_t2]; exact hc_f⟩
      · exact hnb2 ⟨i, hi, hbi, by rw [h, T.valid.1.t0_t2, T.valid.1.t2_t2]; exact (T.map.toMap.sameFace_t0 _).symm.trans hc_f⟩
    constructor
    · intro hK
      obtain ⟨i, hi, a, b, ha, hb, hab, hse⟩ := hch_of_mem K (Or.inl rfl) hK
      have hnbi := hnot_byp_of_chord i hi a b ha hb hab hse
      rw [hsame_on F z _ hse, ← (T.fullTrace_vs_stdTrack_chord hR hG hAv i hi ha hb hab).2 hnbi]
      rwa [← hsame_on K z _ hse]
    · intro hF
      obtain ⟨i, hi, a, b, ha, hb, hab, hse⟩ := hch_of_mem F (Or.inr rfl) hF
      have hnbi := hnot_byp_of_chord i hi a b ha hb hab hse
      rw [hsame_on K z _ hse, (T.fullTrace_vs_stdTrack_chord hR hG hAv i hi ha hb hab).2 hnbi]
      rwa [← hsame_on F z _ hse]
  -- Prove `col'` is invariant under `faceStepOff (OnCycle K)`!
  have hcol'_inv : ∀ a b : Fin T.map.F, T.map.faceStepOff (T.map.OnCycle K) a b → col' a = col' b := by
    intro a b hab
    rcases hab with hf | ⟨rfl, hnotK⟩
    · dsimp only [col']
      rw [hcol_fStep a b hf]
      by_cases ha : inByp a
      · have hb : inByp b := (hinByp_fStep a b hf).mp ha
        simp only [ha, hb, ↓reduceIte]
      · have hb : ¬ inByp b := fun h => ha ((hinByp_fStep a b hf).mpr h)
        simp only [ha, hb, ↓reduceIte]
    · dsimp only [col']
      by_cases ha : inByp a
      · have ha2 : ¬ inByp (T.map.t2 a) := fun h => hnot_both_byp a ⟨ha, h⟩
        simp only [ha, ha2, ↓reduceIte]
        obtain ⟨i, hi, hbi, hai⟩ := ha
        obtain ⟨x, hx, y, hy, hxy, hse⟩ := (T.cellData i hi).tri_boundary (isBypassedCell_ports hR hG hbi).1 a hai
        have hnotK_ch : ¬ T.map.OnCycle K ((T.cellData i hi).chord x y) := fun ⟨c, hc, h⟩ =>
          hnotK ⟨c, hc, h.trans hse.symm⟩
        have hF_ch : T.map.OnCycle F ((T.cellData i hi).chord x y) := by
          by_contra hnotF
          exact hnotK_ch ((T.fullTrace_vs_stdTrack_chord hR hG hAv i hi hx hy hxy).1 hbi |>.mpr hnotF)
        have hF_a : T.map.OnCycle F a := by
          rcases hF_ch with ⟨c, hc, h⟩; exact ⟨c, hc, h.trans hse.symm⟩
        have hne_col : col a ≠ col (T.map.t2 a) := (hcol_t2_iff a).mpr hF_a
        cases h1 : col a <;> cases h2 : col (T.map.t2 a) <;> simp_all
      · by_cases ha2 : inByp (T.map.t2 a)
        · simp only [ha, ha2, ↓reduceIte]
          obtain ⟨i, hi, hbi, hai⟩ := ha2
          obtain ⟨x, hx, y, hy, hxy, hse⟩ := (T.cellData i hi).tri_boundary (isBypassedCell_ports hR hG hbi).1 (T.map.t2 a) hai
          have hse' : T.map.SameEdge a ((T.cellData i hi).chord x y) := (T.map.toMap.sameEdge_t2 a).trans hse
          have hnotK_ch : ¬ T.map.OnCycle K ((T.cellData i hi).chord x y) := fun ⟨c, hc, h⟩ =>
            hnotK ⟨c, hc, h.trans hse'.symm⟩
          have hF_ch : T.map.OnCycle F ((T.cellData i hi).chord x y) := by
            by_contra hnotF
            exact hnotK_ch ((T.fullTrace_vs_stdTrack_chord hR hG hAv i hi hx hy hxy).1 hbi |>.mpr hnotF)
          have hF_a : T.map.OnCycle F a := by
            rcases hF_ch with ⟨c, hc, h⟩; exact ⟨c, hc, h.trans hse'.symm⟩
          have hne_col : col a ≠ col (T.map.t2 a) := (hcol_t2_iff a).mpr hF_a
          cases h1 : col a <;> cases h2 : col (T.map.t2 a) <;> simp_all
        · simp only [ha, ha2, ↓reduceIte]
          have hnotF : ¬ T.map.OnCycle F a := fun hF => hnotK ((hon_eq_of_not_byp a ha ha2).mpr hF)
          by_contra hne_col
          exact hnotF ((hcol_t2_iff a).mp hne_col)
  have hctr_nb : ¬ inByp T.centerFlag := by
    rintro ⟨i, hi, _, h⟩; exact (T.cell_ne_center i hi).1 h.symm
  have hout_nb : ¬ inByp T.outerFlag := by
    rintro ⟨i, hi, _, h⟩; exact (T.cell_ne_outer i hi).1 h.symm
  have hcol'_ctr : col' T.centerFlag = true := by
    simp only [col', hctr_nb, ↓reduceIte, col, onDiskSide]
    exact decide_eq_true (Relation.EqvGen.refl _)
  have hcol'_out : col' T.outerFlag = false := by
    have hno : ¬ T.onDiskSide F T.outerFlag := fun h => hsep h.symm
    simp [col', hout_nb, col, hno]
  have hsepK : T.SeparatesCenter K := by
    intro hside
    have heq := eqvGen_cls_eq col' hcol'_inv hside
    rw [hcol'_ctr, hcol'_out] at heq
    exact Bool.noConfusion heq
  refine ⟨hsepK, fun z hz_nb => ?_⟩
  have hcol'_z : col' z = col z := by
    have hnb : ¬ inByp z := fun ⟨i, hi, hbi, hzi⟩ => hz_nb i hi hbi hzi
    simp [col', hnb]
  have hdisk_iff : T.onDiskSide K z ↔ T.onDiskSide F z := by
    constructor
    · intro hK
      have heq := eqvGen_cls_eq col' hcol'_inv hK
      rw [hcol'_z, hcol'_ctr] at heq
      exact of_decide_eq_true heq
    · intro hF
      rcases (T.two_sides_dichotomy hK_cyc hsepK z).1 with hd | ho
      · exact hd
      · exfalso
        have heq := eqvGen_cls_eq col' hcol'_inv ho
        rw [hcol'_z, hcol'_out] at heq
        have ht : col z = true := decide_eq_true hF
        rw [ht] at heq
        exact Bool.noConfusion heq
  refine ⟨hdisk_iff, ?_⟩
  rw [← not_iff_not, ← T.onDiskSide_iff_not_onOuterSide hK_cyc hsepK z,
      ← T.onDiskSide_iff_not_onOuterSide hF_cyc hsep z]
  exact hdisk_iff

/-- Every flag of a vertex-disjoint grounded cycle `C'` avoids all bypassed triangles of `C`, so
switching `C` to its standard track preserves the side of `C'` verbatim. -/
theorem stdTrack_preserves_disjoint_cycle {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) {C C' : Cycle}
    (hG : Rendition.IsGrounded S R C) (hAv : Rendition.AvoidsCenter R C)
    (hG' : Rendition.IsGrounded S R C') (hAv' : Rendition.AvoidsCenter R C')
    (hdisj : Disjoint {v | v ∈ C.verts} {v | v ∈ C'.verts})
    (hsep : T.SeparatesCenter (T.fullTrace hR hG hAv))
    {c' : Fin T.map.F} (hc' : c' ∈ T.fullTrace hR hG' hAv' ∨ c' ∈ T.stdTrack hR hG' hAv') :
    (T.onDiskSide (T.stdTrack hR hG hAv) c' ↔ T.onDiskSide (T.fullTrace hR hG hAv) c') ∧
    (T.onOuterSide (T.stdTrack hR hG hAv) c' ↔ T.onOuterSide (T.fullTrace hR hG hAv) c') := by
  apply (T.stdTrack_sameFaceSide_iff hR hG hAv hsep).2
  intro i hi hbi hsf
  -- Every flag on `triFace i` has label in `R.cells[i].ports ⊆ C.verts`, whereas `c'` has label in `C'.verts`!
  obtain ⟨hl3, hports_C⟩ := isBypassedCell_ports hR hG hbi
  obtain ⟨a, ha, b, hb, hab, hse⟩ := (T.cellData i hi).tri_boundary hl3 c' hsf
  have hlab_c' : ∃ v ∈ C'.verts, T.map.lab c' = some v := by
    rcases hc' with h1 | h2
    · have hm : T.map.lab c' ∈ (T.fullTrace hR hG' hAv').map T.map.lab := List.mem_map.mpr ⟨c', h1, rfl⟩
      rw [(T.fullTrace_labs hR hG' hAv').1, List.mem_map] at hm
      rcases hm with ⟨v, hv, hEq⟩
      exact ⟨v, (Rendition.cycleNodes_sublist_verts R C').subset hv, hEq.symm⟩
    · have hm : T.map.lab c' ∈ (T.stdTrack hR hG' hAv').map T.map.lab := List.mem_map.mpr ⟨c', h2, rfl⟩
      rw [(T.stdTrack_labs hR hG' hAv').1, List.mem_map] at hm
      rcases hm with ⟨v, hv, hEq⟩
      exact ⟨v, (Rendition.cycleNodes_sublist_verts R C').subset
        ((Rendition.transitionNodes_sublist_cycleNodes hR hG'.1).subset hv), hEq.symm⟩
  obtain ⟨v, hvC', hlv⟩ := hlab_c'
  have hlab_ch := (T.cellData i hi).chord_lab a ha b hb hab
  have hv_ab : v = a ∨ v = b := by
    rcases (T.map.toMap.sameEdge_iff T.valid.1).mp hse.symm with h | h | h | h
    · left; exact Option.some.inj (hlv.symm.trans (h ▸ hlab_ch.1))
    · right; exact Option.some.inj (hlv.symm.trans (h ▸ hlab_ch.2))
    · left
      rw [h] at hlv
      exact Option.some.inj (hlv.symm.trans ((T.valid.2.1 ((T.cellData i hi).chord a b)).2.trans hlab_ch.1))
    · right
      have hl2 := (T.valid.2.1 (T.map.t0 ((T.cellData i hi).chord a b))).2
      rw [← T.valid.1.t0_t2] at hl2
      rw [h] at hlv
      exact Option.some.inj (hlv.symm.trans (hl2.trans hlab_ch.2))
  rcases hv_ab with rfl | rfl
  · exact Set.disjoint_left.mp hdisj (hports_C v ha) hvC'
  · exact Set.disjoint_left.mp hdisj (hports_C v hb) hvC'

/-- Switching every layer of a nest from `fullTrace` to `stdTrack` keeps separation from `R.center`
and keeps the nesting order `i < j`. -/
theorem IsNest.stdTrack_nested {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {s : ℕ} {C : Fin s → Cycle} (hN : T.IsNest hR C) :
    (∀ i : Fin s, T.SeparatesCenter (T.stdTrack hR (hN.grounded i) (hN.avoids_center i))) ∧
    (∀ i j : Fin s, i < j →
      ∀ c ∈ T.stdTrack hR (hN.grounded i) (hN.avoids_center i),
        T.onDiskSide (T.stdTrack hR (hN.grounded j) (hN.avoids_center j)) c) := by
  refine ⟨fun i => (T.stdTrack_sameFaceSide_iff hR (hN.grounded i) (hN.avoids_center i)
      (hN.separates i)).1, fun i j hij c hc => ?_⟩
  have hne : i ≠ j := ne_of_lt hij
  rw [(T.stdTrack_preserves_disjoint_cycle hR (hN.grounded j) (hN.avoids_center j)
      (hN.grounded i) (hN.avoids_center i) (hN.disjoint j i hne.symm)
      (hN.separates j) (Or.inr hc)).1]
  have hlab : ∃ v ∈ Rendition.cycleNodes R (C i), T.map.lab c = some v := by
    have hm : T.map.lab c ∈ (T.stdTrack hR (hN.grounded i) (hN.avoids_center i)).map T.map.lab :=
      List.mem_map.mpr ⟨c, hc, rfl⟩
    rw [(T.stdTrack_labs hR (hN.grounded i) (hN.avoids_center i)).1, List.mem_map] at hm
    rcases hm with ⟨v, hv, hEq⟩
    exact ⟨v, (Rendition.transitionNodes_sublist_cycleNodes hR (hN.grounded i).1).subset hv, hEq.symm⟩
  obtain ⟨v, hv_cn, hlv⟩ := hlab
  have hm_f : some v ∈ (T.fullTrace hR (hN.grounded i) (hN.avoids_center i)).map T.map.lab := by
    rw [(T.fullTrace_labs hR (hN.grounded i) (hN.avoids_center i)).1]
    exact List.mem_map.mpr ⟨v, hv_cn, rfl⟩
  rcases List.mem_map.mp hm_f with ⟨c', hc', hlc'⟩
  have hv_not_j : ∀ d ∈ T.fullTrace hR (hN.grounded j) (hN.avoids_center j), ¬ T.map.SameVertex d c := by
    intro d hd hsv
    have hmd : T.map.lab d ∈ (T.fullTrace hR (hN.grounded j) (hN.avoids_center j)).map T.map.lab :=
      List.mem_map.mpr ⟨d, hd, rfl⟩
    rw [(T.fullTrace_labs hR (hN.grounded j) (hN.avoids_center j)).1, List.mem_map] at hmd
    rcases hmd with ⟨w, hw, hlw⟩
    have hvw : w = v := Option.some.inj (hlw.trans ((T.valid.lab_eq_of_sameVertex hsv).trans hlv))
    exact Set.disjoint_left.mp (hN.disjoint i j hne)
      ((Rendition.cycleNodes_sublist_verts R (C i)).subset hv_cn)
      (hvw ▸ (Rendition.cycleNodes_sublist_verts R (C j)).subset hw)
  have hsame := Map.sameFaceSide_of_sameVertex_not_on_cycle T.valid.1
    (T.fullTrace_isCycle hR (hN.grounded j) (hN.avoids_center j))
    hv_not_j (T.valid.2.2 c c' v hlv hlc')
  exact Relation.EqvGen.trans _ _ _ hsame (hN.nested i j hij c' hc')

/-! ## Part 4 of Claim 10.A: Orthogonal radial path prefixes, contacts, and suffixes -/

/-- Any path `P` starting in `O \ I` (or `O`) and staying disjoint from `trackNodes Γ` stays in `O`
in both vertices and edges. -/
theorem path_prefix_in_outer {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    {Γ : List (Fin T.map.F)} (hΓ : T.map.IsCycle Γ) (hsep : T.SeparatesCenter Γ)
    {P : Path} (hP : P.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hfirst : P.first ∈ (T.outerSubgraph arcChoice Γ).verts)
    {m : ℕ} (hm : m < P.verts.length)
    (havoid : ∀ k (hk : k < m), P.verts[k]'(by omega) ∉ T.trackNodes Γ) :
    (∀ k (hk : k ≤ m), P.verts[k]'(by omega) ∈ (T.outerSubgraph arcChoice Γ).verts) ∧
    (∀ k (hk : k < m), P.edges[k]'(by have := hP.2.2.1; omega) ∈ (T.outerSubgraph arcChoice Γ).edges) ∧
    (∀ k (hk : k < m), P.verts[k]'(by omega) ∉ (T.innerSubgraph arcChoice Γ).verts) := by
  obtain ⟨hI_sub, hO_sub, hIO_inter, hIO_union, hE_disj, hE_union, _, _, _⟩ :=
    T.inner_outer_partition hR hCyl arcChoice hΓ hsep
  have hI_vert_of_edge : ∀ k (hk : k < P.edges.length),
      P.edges[k]'hk ∈ (T.innerSubgraph arcChoice Γ).edges →
      P.verts[k]'(by have := hP.2.2.1; omega) ∈ (T.innerSubgraph arcChoice Γ).verts ∧
      P.verts[k + 1]'(by have := hP.2.2.1; omega) ∈ (T.innerSubgraph arcChoice Γ).verts := by
    intro k hk heI
    obtain ⟨hlt, h1, h2⟩ := hI_sub.2 _ heI
    obtain ⟨hlt', _, hJ⟩ := hP.2.2.2.2 ⟨k, hk⟩
    have hEL := hP.2.2.1
    rw [List.getD_eq_getElem _ _ (by omega : k < P.verts.length),
        List.getD_eq_getElem _ _ (by omega : k + 1 < P.verts.length)] at hJ
    simp only [Fin.getElem_fin] at hJ
    have heq : S.graph.edge ⟨P.edges[k]'hk, hlt'⟩ = S.graph.edge ⟨P.edges[k]'hk, hlt⟩ := rfl
    rw [heq] at hJ
    rcases hJ with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨ha ▸ h1, hb ▸ h2⟩
    · exact ⟨hb ▸ h2, ha ▸ h1⟩
  have hO_vert_of_edge : ∀ k (hk : k < P.edges.length),
      P.edges[k]'hk ∈ (T.outerSubgraph arcChoice Γ).edges →
      P.verts[k]'(by have := hP.2.2.1; omega) ∈ (T.outerSubgraph arcChoice Γ).verts ∧
      P.verts[k + 1]'(by have := hP.2.2.1; omega) ∈ (T.outerSubgraph arcChoice Γ).verts := by
    intro k hk heO
    obtain ⟨hlt, h1, h2⟩ := hO_sub.2 _ heO
    obtain ⟨hlt', _, hJ⟩ := hP.2.2.2.2 ⟨k, hk⟩
    have hEL := hP.2.2.1
    rw [List.getD_eq_getElem _ _ (by omega : k < P.verts.length),
        List.getD_eq_getElem _ _ (by omega : k + 1 < P.verts.length)] at hJ
    simp only [Fin.getElem_fin] at hJ
    have heq : S.graph.edge ⟨P.edges[k]'hk, hlt'⟩ = S.graph.edge ⟨P.edges[k]'hk, hlt⟩ := rfl
    rw [heq] at hJ
    rcases hJ with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨ha ▸ h1, hb ▸ h2⟩
    · exact ⟨hb ▸ h2, ha ▸ h1⟩
  have hstep : ∀ k (hk : k ≤ m), P.verts[k]'(by omega) ∈ (T.outerSubgraph arcChoice Γ).verts := by
    intro k hk
    induction k with
    | zero =>
      have h0 : P.first = P.verts[0]'(by omega) := by
        have hne := hP.1
        rcases List.exists_cons_of_ne_nil hne with ⟨v, vs, hvs⟩
        simp only [Path.first, hvs, List.headD_cons, List.getElem_cons_zero]
      rwa [← h0]
    | succ k ih =>
      have hvk_O := ih (by omega)
      have hk_el : k < P.edges.length := by have := hP.2.2.1; omega
      have he_lt : P.edges[k]'hk_el < S.graph.m := (hP.2.2.2.2 ⟨k, hk_el⟩).1
      have he_mem : P.edges[k]'hk_el ∈ (T.innerSubgraph arcChoice Γ).edges ∪ (T.outerSubgraph arcChoice Γ).edges := by
        rw [hE_union]; exact he_lt
      rcases he_mem with heI | heO
      · exfalso
        have hvk_I := (hI_vert_of_edge k hk_el heI).1
        have htr : P.verts[k]'(by omega) ∈ T.trackNodes Γ := by
          rw [← hIO_inter]; exact ⟨hvk_I, hvk_O⟩
        exact havoid k (by omega) htr
      · exact (hO_vert_of_edge k hk_el heO).2
  refine ⟨hstep, ?_, ?_⟩
  · intro k hk
    have hk_el : k < P.edges.length := by have := hP.2.2.1; omega
    have he_lt : P.edges[k]'hk_el < S.graph.m := (hP.2.2.2.2 ⟨k, hk_el⟩).1
    have he_mem : P.edges[k]'hk_el ∈ (T.innerSubgraph arcChoice Γ).edges ∪ (T.outerSubgraph arcChoice Γ).edges := by
      rw [hE_union]; exact he_lt
    rcases he_mem with heI | heO
    · exfalso
      have hvk_I := (hI_vert_of_edge k hk_el heI).1
      have hvk_O := hstep k (by omega)
      have htr : P.verts[k]'(by omega) ∈ T.trackNodes Γ := by rw [← hIO_inter]; exact ⟨hvk_I, hvk_O⟩
      exact havoid k hk htr
    · exact heO
  · intro k hk hvk_I
    have hvk_O := hstep k (by omega)
    have htr : P.verts[k]'(by omega) ∈ T.trackNodes Γ := by rw [← hIO_inter]; exact ⟨hvk_I, hvk_O⟩
    exact havoid k hk htr

/-- Symmetrically, any suffix of a path `P` ending in `I` whose vertices strictly after `m` avoid
`trackNodes Γ` stays in `I` from `m` onwards in both vertices and edges. -/
theorem path_suffix_in_inner {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    {Γ : List (Fin T.map.F)} (hΓ : T.map.IsCycle Γ) (hsep : T.SeparatesCenter Γ)
    {P : Path} (hP : P.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hlast : P.last ∈ (T.innerSubgraph arcChoice Γ).verts)
    {m : ℕ} (hm : m < P.verts.length)
    (havoid : ∀ k (hk : k < P.verts.length), m < k → P.verts[k]'hk ∉ T.trackNodes Γ) :
    (∀ k (hk : k < P.verts.length), m ≤ k → P.verts[k]'hk ∈ (T.innerSubgraph arcChoice Γ).verts) ∧
    (∀ k (hk : k < P.edges.length), m ≤ k → P.edges[k]'hk ∈ (T.innerSubgraph arcChoice Γ).edges) ∧
    (∀ k (hk : k < P.verts.length), m < k → P.verts[k]'hk ∉ (T.outerSubgraph arcChoice Γ).verts) := by
  obtain ⟨hI_sub, hO_sub, hIO_inter, _, _, hE_union, _, _, _⟩ :=
    T.inner_outer_partition hR hCyl arcChoice hΓ hsep
  have hI_vert_of_edge : ∀ k (hk : k < P.edges.length),
      P.edges[k]'hk ∈ (T.innerSubgraph arcChoice Γ).edges →
      P.verts[k]'(by have := hP.2.2.1; omega) ∈ (T.innerSubgraph arcChoice Γ).verts ∧
      P.verts[k + 1]'(by have := hP.2.2.1; omega) ∈ (T.innerSubgraph arcChoice Γ).verts := by
    intro k hk heI
    obtain ⟨hlt, h1, h2⟩ := hI_sub.2 _ heI
    obtain ⟨hlt', _, hJ⟩ := hP.2.2.2.2 ⟨k, hk⟩
    have hEL := hP.2.2.1
    rw [List.getD_eq_getElem _ _ (by omega : k < P.verts.length),
        List.getD_eq_getElem _ _ (by omega : k + 1 < P.verts.length)] at hJ
    simp only [Fin.getElem_fin] at hJ
    have heq : S.graph.edge ⟨P.edges[k]'hk, hlt'⟩ = S.graph.edge ⟨P.edges[k]'hk, hlt⟩ := rfl
    rw [heq] at hJ
    rcases hJ with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨ha ▸ h1, hb ▸ h2⟩
    · exact ⟨hb ▸ h2, ha ▸ h1⟩
  have hO_vert_of_edge : ∀ k (hk : k < P.edges.length),
      P.edges[k]'hk ∈ (T.outerSubgraph arcChoice Γ).edges →
      P.verts[k]'(by have := hP.2.2.1; omega) ∈ (T.outerSubgraph arcChoice Γ).verts ∧
      P.verts[k + 1]'(by have := hP.2.2.1; omega) ∈ (T.outerSubgraph arcChoice Γ).verts := by
    intro k hk heO
    obtain ⟨hlt, h1, h2⟩ := hO_sub.2 _ heO
    obtain ⟨hlt', _, hJ⟩ := hP.2.2.2.2 ⟨k, hk⟩
    have hEL := hP.2.2.1
    rw [List.getD_eq_getElem _ _ (by omega : k < P.verts.length),
        List.getD_eq_getElem _ _ (by omega : k + 1 < P.verts.length)] at hJ
    simp only [Fin.getElem_fin] at hJ
    have heq : S.graph.edge ⟨P.edges[k]'hk, hlt'⟩ = S.graph.edge ⟨P.edges[k]'hk, hlt⟩ := rfl
    rw [heq] at hJ
    rcases hJ with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨ha ▸ h1, hb ▸ h2⟩
    · exact ⟨hb ▸ h2, ha ▸ h1⟩
  have hstep : ∀ d (hd : d ≤ P.verts.length - 1 - m),
      P.verts[P.verts.length - 1 - d]'(by omega) ∈ (T.innerSubgraph arcChoice Γ).verts := by
    intro d hd
    induction d with
    | zero =>
      have hlast_eq : P.last = P.verts[P.verts.length - 1]'(by omega) := by
        unfold Path.last
        rw [List.getLastD_eq_getLast? , List.getLast?_eq_getElem?]
        simp [show P.verts.length - 1 < P.verts.length by omega]
      simpa [← hlast_eq] using hlast
    | succ d ih =>
      have hnext_I := ih (by omega)
      set k := P.verts.length - 1 - (d + 1)
      have hk1 : k + 1 = P.verts.length - 1 - d := by omega
      have hk_el : k < P.edges.length := by have := hP.2.2.1; omega
      have he_lt : P.edges[k]'hk_el < S.graph.m := (hP.2.2.2.2 ⟨k, hk_el⟩).1
      have he_mem : P.edges[k]'hk_el ∈ (T.innerSubgraph arcChoice Γ).edges ∪ (T.outerSubgraph arcChoice Γ).edges := by
        rw [hE_union]; exact he_lt
      rcases he_mem with heI | heO
      · exact (hI_vert_of_edge k hk_el heI).1
      · exfalso
        have hnext_O := (hO_vert_of_edge k hk_el heO).2
        have htr : P.verts[k + 1]'(by omega) ∈ T.trackNodes Γ := by
          rw [← hIO_inter]
          exact ⟨by simpa only [hk1] using hnext_I, hnext_O⟩
        exact havoid (k + 1) (by omega) (by omega) htr
  have hverts : ∀ k (hk : k < P.verts.length), m ≤ k →
      P.verts[k]'hk ∈ (T.innerSubgraph arcChoice Γ).verts := by
    intro k hk hmk
    have h := hstep (P.verts.length - 1 - k) (by omega)
    have heq : P.verts.length - 1 - (P.verts.length - 1 - k) = k := by omega
    simpa only [heq] using h
  refine ⟨hverts, ?_, ?_⟩
  · intro k hk hmk
    have he_lt : P.edges[k]'hk < S.graph.m := (hP.2.2.2.2 ⟨k, hk⟩).1
    have he_mem : P.edges[k]'hk ∈ (T.innerSubgraph arcChoice Γ).edges ∪ (T.outerSubgraph arcChoice Γ).edges := by
      rw [hE_union]; exact he_lt
    rcases he_mem with heI | heO
    · exact heI
    · exfalso
      have hEL := hP.2.2.1
      have hnext_O := (hO_vert_of_edge k hk heO).2
      have hnext_I := hverts (k + 1) (by omega) (by omega)
      have htr : P.verts[k + 1]'(by omega) ∈ T.trackNodes Γ := by
        rw [← hIO_inter]; exact ⟨hnext_I, hnext_O⟩
      exact havoid (k + 1) (by omega) (by omega) htr
  · intro k hk hmk hvk_O
    have hvk_I := hverts k hk (by omega)
    have htr : P.verts[k]'hk ∈ T.trackNodes Γ := by rw [← hIO_inter]; exact ⟨hvk_I, hvk_O⟩
    exact havoid k hk hmk htr

/-- **Claim 10.A (orthogonal radial path prefix, contact, and suffix)**: for an orthogonal radial
path `P` and any separating track `Γ` of `C` with `trackNodes Γ ⊆ V(C)` (so both `fullTrace C` and
`stdTrack C` apply!), if `P.last ∈ I(Γ)` (which holds for every cycle of a nest since `I_1 ⊆ I_i`),
then:
1. The prefix of `P` from `P.first` through its first contact `P.verts[a₀]` with `C` in the original
   graph lies entirely in `O(Γ)`, with all vertices strictly before `a₀` outside `I(Γ)`.
2. The contact from `a₀` to `a₁` lies in `C`.
3. The suffix of `P` from its last contact `P.verts[a₁]` with `C` in the original graph to `P.last`
   lies entirely in `I(Γ)`, with all vertices strictly after `a₁` outside `O(Γ)`.
4. Consequently, every vertex and edge of `P` outside the closed inner graph `I(Γ) ∪ C` lies on the
   prefix before `a₀`, hence in `O(Γ)`. -/
theorem orthogonal_ray_decomp {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    {C : Cycle} {Γ : List (Fin T.map.F)} (hΓ : T.map.IsCycle Γ) (hsep : T.SeparatesCenter Γ)
    (htrack_sub : T.trackNodes Γ ⊆ {v | v ∈ C.verts})
    {P : Path} (hP : P.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hfirst : P.first ∈ S.sites) (hlast : P.last ∈ (T.innerSubgraph arcChoice Γ).verts)
    (horth : IsOrthogonalToCycle P C) :
    ∃ a₀ a₁ : ℕ, ∃ ha01 : a₀ ≤ a₁, ∃ ha1lt : a₁ < P.verts.length,
      (∀ k : Fin P.verts.length, P.verts[k] ∈ C.verts ↔ a₀ ≤ k.1 ∧ k.1 ≤ a₁) ∧
      (∀ k : Fin P.edges.length, P.edges[k] ∈ C.edges ↔ a₀ ≤ k.1 ∧ k.1 < a₁) ∧
      (∀ k (hk : k ≤ a₀), P.verts[k]'(by omega) ∈ (T.outerSubgraph arcChoice Γ).verts) ∧
      (∀ k (hk : k < a₀), P.edges[k]'(by have := hP.2.2.1; omega) ∈ (T.outerSubgraph arcChoice Γ).edges) ∧
      (∀ k (hk : k < a₀), P.verts[k]'(by omega) ∉ (T.innerSubgraph arcChoice Γ).verts) ∧
      (∀ k (hk : k < P.verts.length), a₁ ≤ k → P.verts[k]'hk ∈ (T.innerSubgraph arcChoice Γ).verts) ∧
      (∀ k (hk : k < P.edges.length), a₁ ≤ k → P.edges[k]'hk ∈ (T.innerSubgraph arcChoice Γ).edges) ∧
      (∀ k (hk : k < P.verts.length), a₁ < k → P.verts[k]'hk ∉ (T.outerSubgraph arcChoice Γ).verts) ∧
      (∀ v ∈ P.verts, v ∉ (T.closedInnerSubgraph arcChoice Γ C).verts → v ∈ (T.outerSubgraph arcChoice Γ).verts) ∧
      (∀ e ∈ P.edges, e ∉ (T.closedInnerSubgraph arcChoice Γ C).edges → e ∈ (T.outerSubgraph arcChoice Γ).edges) := by
  obtain ⟨a₀, a₁, ha01, ha1lt, hV_iff, hE_iff⟩ := horth
  obtain ⟨_, _, _, _, _, _, hsites, _, _⟩ := T.inner_outer_partition hR hCyl arcChoice hΓ hsep
  have hpref := T.path_prefix_in_outer hR hCyl arcChoice hΓ hsep hP (hsites _ hfirst) (by omega : a₀ < P.verts.length)
    (fun k hk htr => by
      have hmemC : P.verts[k]'(by omega) ∈ C.verts := htrack_sub htr
      have hle := (hV_iff ⟨k, by omega⟩).mp hmemC
      dsimp only at hle; omega)
  have hsuff := T.path_suffix_in_inner hR hCyl arcChoice hΓ hsep hP hlast ha1lt
    (fun k hk hgt htr => by
      have hmemC : P.verts[k]'hk ∈ C.verts := htrack_sub htr
      have hle := (hV_iff ⟨k, hk⟩).mp hmemC
      dsimp only at hle; omega)
  refine ⟨a₀, a₁, ha01, ha1lt, hV_iff, hE_iff, hpref.1, hpref.2.1, hpref.2.2,
    hsuff.1, hsuff.2.1, hsuff.2.2, ?_, ?_⟩
  · intro v hv hnot
    rcases List.mem_iff_getElem.mp hv with ⟨k, hk, rfl⟩
    by_cases hlt : k ≤ a₀
    · exact hpref.1 k hlt
    · exfalso
      apply hnot
      by_cases hle : k ≤ a₁
      · exact Or.inr ((hV_iff ⟨k, hk⟩).mpr ⟨by dsimp only; omega, hle⟩)
      · exact Or.inl (hsuff.1 k hk (by omega))
  · intro e he hnot
    rcases List.mem_iff_getElem.mp he with ⟨k, hk, rfl⟩
    by_cases hlt : k < a₀
    · exact hpref.2.1 k hlt
    · exfalso
      apply hnot
      by_cases hlt1 : k < a₁
      · exact Or.inr ((hE_iff ⟨k, hk⟩).mpr ⟨by dsimp only; omega, hlt1⟩)
      · exact Or.inl (hsuff.2.1 k hk (by omega))

/-- **Claim 10.A (coterminality includes prefixes and accounts for everything outside `I ∪ C`)**:
if a linkage `L` is coterminal with selected orthogonal radial paths `Rs` on `O(Γ)`, then
`unionPaths L` contains the full prefix of each `P ∈ Rs` through its first contact with `C` in the
original graph, and `unionPaths L` and `unionPaths Rs` have the exact same vertices and edges
outside `I(Γ) ∪ C`. -/
theorem coterminal_includes_prefix {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    {C : Cycle} {Γ : List (Fin T.map.F)} (hΓ : T.map.IsCycle Γ) (hsep : T.SeparatesCenter Γ)
    (htrack_sub : T.trackNodes Γ ⊆ {v | v ∈ C.verts})
    {L Rs : List Path} (hcot : IsCoterminal L Rs (T.outerSubgraph arcChoice Γ))
    (hL : ∀ Q ∈ L, Q.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hRs : ∀ P ∈ Rs, P.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧
      P.first ∈ S.sites ∧ P.last ∈ (T.innerSubgraph arcChoice Γ).verts ∧ IsOrthogonalToCycle P C) :
    (∀ P (hPR : P ∈ Rs), ∃ a₀ : ℕ, ∃ ha0 : a₀ < P.verts.length,
      (∀ k : Fin P.verts.length, P.verts[k] ∈ C.verts → a₀ ≤ k.1) ∧
      P.verts[a₀]'ha0 ∈ C.verts ∧
      (∀ k (hk : k ≤ a₀), P.verts[k]'(by omega) ∈ (unionPaths L).verts) ∧
      (∀ k (hk : k < a₀), P.edges[k]'(by have := (hRs P hPR).1.2.2.1; omega) ∈ (unionPaths L).edges)) ∧
    ((unionPaths L).verts \ (T.closedInnerSubgraph arcChoice Γ C).verts =
      (unionPaths Rs).verts \ (T.closedInnerSubgraph arcChoice Γ C).verts) ∧
    ((unionPaths L).edges \ (T.closedInnerSubgraph arcChoice Γ C).edges =
      (unionPaths Rs).edges \ (T.closedInnerSubgraph arcChoice Γ C).edges) := by
  obtain ⟨_, _, _, hIO_union, _, hE_union, _, _, _⟩ :=
    T.inner_outer_partition hR hCyl arcChoice hΓ hsep
  refine ⟨?_, ?_, ?_⟩
  · intro P hPR
    obtain ⟨hP, hf, hl, horth⟩ := hRs P hPR
    rcases T.orthogonal_ray_decomp hR hCyl arcChoice hΓ hsep htrack_sub hP hf hl horth with
      ⟨a₀, a₁, ha01, ha1lt, hV_iff, _, hprefV, hprefE, _, _, _, _, _, _⟩
    refine ⟨a₀, by omega, fun k hk => ((hV_iff k).mp hk).1,
      (hV_iff ⟨a₀, by omega⟩).mpr ⟨le_refl _, ha01⟩, ?_, ?_⟩
    · intro k hk
      have hmem : P.verts[k]'(by omega) ∈ (unionPaths Rs).verts ∩ (T.outerSubgraph arcChoice Γ).verts :=
        ⟨⟨P, hPR, List.getElem_mem _⟩, hprefV k hk⟩
      rw [← hcot.1] at hmem
      exact hmem.1
    · intro k hk
      have hmem : P.edges[k]'(by have := hP.2.2.1; omega) ∈
          (unionPaths Rs).edges ∩ (T.outerSubgraph arcChoice Γ).edges :=
        ⟨⟨P, hPR, List.getElem_mem _⟩, hprefE k hk⟩
      rw [← hcot.2] at hmem
      exact hmem.1
  · ext v
    constructor
    · rintro ⟨hvL, hnot⟩
      rcases hvL with ⟨Q, hQL, hvQ⟩
      have hv_lt : v < S.graph.n := (hL Q hQL).2.2.2.1 v hvQ
      have hv_io : v ∈ (T.innerSubgraph arcChoice Γ).verts ∪ (T.outerSubgraph arcChoice Γ).verts := by
        rw [hIO_union]; exact hv_lt
      have hvO : v ∈ (T.outerSubgraph arcChoice Γ).verts :=
        hv_io.resolve_left (fun hvI => hnot (Or.inl hvI))
      have hmem : v ∈ (unionPaths L).verts ∩ (T.outerSubgraph arcChoice Γ).verts :=
        ⟨⟨Q, hQL, hvQ⟩, hvO⟩
      rw [hcot.1] at hmem
      exact ⟨hmem.1, hnot⟩
    · rintro ⟨⟨P, hPR, hvP⟩, hnot⟩
      obtain ⟨hP, hf, hl, horth⟩ := hRs P hPR
      rcases T.orthogonal_ray_decomp hR hCyl arcChoice hΓ hsep htrack_sub hP hf hl horth with
        ⟨_, _, _, _, _, _, _, _, _, _, _, _, houtV, _⟩
      have hvO := houtV v hvP hnot
      have hmem : v ∈ (unionPaths Rs).verts ∩ (T.outerSubgraph arcChoice Γ).verts :=
        ⟨⟨P, hPR, hvP⟩, hvO⟩
      rw [← hcot.1] at hmem
      exact ⟨hmem.1, hnot⟩
  · ext e
    constructor
    · rintro ⟨heL, hnot⟩
      rcases heL with ⟨Q, hQL, heQ⟩
      have he_lt : e < S.graph.m := by
        rcases List.mem_iff_getElem.mp heQ with ⟨k, hk, rfl⟩
        exact ((hL Q hQL).2.2.2.2 ⟨k, hk⟩).1
      have he_io : e ∈ (T.innerSubgraph arcChoice Γ).edges ∪ (T.outerSubgraph arcChoice Γ).edges := by
        rw [hE_union]; exact he_lt
      have heO : e ∈ (T.outerSubgraph arcChoice Γ).edges :=
        he_io.resolve_left (fun heI => hnot (Or.inl heI))
      have hmem : e ∈ (unionPaths L).edges ∩ (T.outerSubgraph arcChoice Γ).edges :=
        ⟨⟨Q, hQL, heQ⟩, heO⟩
      rw [hcot.2] at hmem
      exact ⟨hmem.1, hnot⟩
    · rintro ⟨⟨P, hPR, heP⟩, hnot⟩
      obtain ⟨hP, hf, hl, horth⟩ := hRs P hPR
      rcases T.orthogonal_ray_decomp hR hCyl arcChoice hΓ hsep htrack_sub hP hf hl horth with
        ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, houtE⟩
      have heO := houtE e heP hnot
      have hmem : e ∈ (unionPaths Rs).edges ∩ (T.outerSubgraph arcChoice Γ).edges :=
        ⟨⟨P, hPR, heP⟩, heO⟩
      rw [← hcot.2] at hmem
      exact ⟨hmem.1, hnot⟩

end TracedMap

end

end MinorDecomp
