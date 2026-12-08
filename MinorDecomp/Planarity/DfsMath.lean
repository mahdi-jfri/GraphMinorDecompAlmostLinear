module

public import MinorDecomp.Planarity.Spec
public import Mathlib.Data.Finset.Max
import MinorDecomp.Wram.FastArithHook

/-!
# DFS orientation, lowpoints, and nesting depth

This file formalizes the mathematical objects of Phase 1 of Brandes, *The Left-Right Planarity
Test* (2009, Section 2):

* `DfsForest G`: a depth-first search orientation of a simple graph `G` with heights, parent
  edges, tree/back edge classification, no cross edges (every back edge goes to an ancestor), and
  a postorder listing of the vertices.
* `DfsForest.Anc`: the ancestor partial order on vertices and its tree-order property.
* `DfsForest.returnEdges`, `lowpt`, `lowpt2`, and `nestingDepth`: the return edges of an edge,
  its lowest and second-lowest return heights, and Brandes' nesting depth
  `2 * lowpt e + (if lowpt2 e < height (src e) then 1 else 0)`.
* `mergeLowpt` and `lowpt_tree_foldl`: Brandes' bottom-up recurrence for `(lowpt, lowpt2)` of a
  tree edge from the `(lowpt, lowpt2)` values of its child's outgoing edges, independent of scan
  order.
-/

@[expose] public section

namespace MinorDecomp.Planarity

/-! ## Ancestor relation for a parent-edge map -/

/-- Direct parent step: `u` is the parent of `v` via `parentEdge v = some e` with `edgeSrc e = u`. -/
def IsParent (parentEdge : ℕ → Option ℕ) (edgeSrc : ℕ → ℕ) (u v : ℕ) : Prop :=
  ∃ e, parentEdge v = some e ∧ edgeSrc e = u

/-- `u` is an ancestor of `v` (reflexive-transitive closure of `IsParent`). -/
def IsAnc (parentEdge : ℕ → Option ℕ) (edgeSrc : ℕ → ℕ) (u v : ℕ) : Prop :=
  Relation.ReflTransGen (IsParent parentEdge edgeSrc) u v

theorem isParent_unique {pe : ℕ → Option ℕ} {src : ℕ → ℕ} {u₁ u₂ v : ℕ}
    (h1 : IsParent pe src u₁ v) (h2 : IsParent pe src u₂ v) : u₁ = u₂ := by
  obtain ⟨e₁, hp₁, hs₁⟩ := h1
  obtain ⟨e₂, hp₂, hs₂⟩ := h2
  rw [hp₁] at hp₂
  injection hp₂ with he
  rw [← hs₁, he, hs₂]

/-! ## DFS forest -/

/-- A depth-first search orientation (forest) of a simple graph `G` (Brandes 2009, Section 2). -/
structure DfsForest (G : Graph) where
  /-- Height (depth from its component root) of each vertex `v < G.n`. -/
  height : ℕ → ℕ
  /-- Incoming tree edge of `v < G.n`, or `none` if `v` is a root. -/
  parentEdge : ℕ → Option ℕ
  /-- Tail (source) of oriented edge `e < G.m`. -/
  edgeSrc : ℕ → ℕ
  /-- Head (target) of oriented edge `e < G.m`. -/
  edgeDst : ℕ → ℕ
  /-- `true` for tree edges, `false` for back edges. -/
  isTree : ℕ → Bool
  /-- Postorder permutation of `0, …, G.n - 1` (children appear before parents). -/
  postOrder : List ℕ
  /-- Each oriented edge `e` matches the ends of `G.edge e`. -/
  edge_joins : ∀ e (he : e < G.m), Joins (G.edge ⟨e, he⟩) (edgeSrc e) (edgeDst e)
  /-- Consistency of `parentEdge` and `height`. -/
  parentEdge_spec : ∀ v < G.n, match parentEdge v with
    | none => height v = 0
    | some e => e < G.m ∧ isTree e = true ∧ edgeDst e = v ∧ height v = height (edgeSrc e) + 1
  /-- Every tree edge is the parent edge of its target. -/
  tree_parent : ∀ e < G.m, isTree e = true → parentEdge (edgeDst e) = some e
  /-- Every back edge targets an ancestor of its source (DFS has no cross edges). -/
  back_anc : ∀ e < G.m, isTree e = false → IsAnc parentEdge edgeSrc (edgeDst e) (edgeSrc e)
  /-- `postOrder` is a permutation of `0, …, G.n - 1`. -/
  postOrder_perm : postOrder.Perm (List.range G.n)
  /-- Every child appears strictly before its parent in `postOrder`. -/
  postOrder_child_lt : ∀ e < G.m, isTree e = true →
    postOrder.idxOf (edgeDst e) < postOrder.idxOf (edgeSrc e)

namespace DfsForest

variable {G : Graph}

/-- Ancestor relation in the DFS forest `D`. -/
def Anc (D : DfsForest G) (u v : ℕ) : Prop :=
  IsAnc D.parentEdge D.edgeSrc u v

theorem edge_lt (D : DfsForest G) (hG : G.IsSimple) {e : ℕ} (he : e < G.m) :
    D.edgeSrc e < G.n ∧ D.edgeDst e < G.n ∧ D.edgeSrc e ≠ D.edgeDst e := by
  have hj := D.edge_joins e he
  have hmem : G.edge ⟨e, he⟩ ∈ G.edges := List.getElem_mem he
  have hv := hG.1 _ hmem
  have hne := hG.2.1 _ hmem
  rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨h1 ▸ hv.1, h2 ▸ hv.2, by wr_omega⟩
  · exact ⟨h2 ▸ hv.2, h1 ▸ hv.1, by wr_omega⟩

theorem parent_height (D : DfsForest G) (hG : G.IsSimple) {u v : ℕ} (hv : v < G.n)
    (hp : IsParent D.parentEdge D.edgeSrc u v) :
    u < G.n ∧ D.height v = D.height u + 1 := by
  obtain ⟨e, hpe, rfl⟩ := hp
  have hs := D.parentEdge_spec v hv
  rw [hpe] at hs
  exact ⟨(D.edge_lt hG hs.1).1, hs.2.2.2⟩

theorem anc_lt_and_height (D : DfsForest G) (hG : G.IsSimple) {u v : ℕ} (hv : v < G.n)
    (h : D.Anc u v) : u < G.n ∧ D.height u ≤ D.height v ∧ (D.height u = D.height v → u = v) := by
  induction h with
  | refl => exact ⟨hv, le_rfl, fun _ => rfl⟩
  | @tail b c _ hbc ih =>
    have ⟨hb_lt, hbh⟩ := D.parent_height hG hv hbc
    obtain ⟨hu_lt, huh, _⟩ := ih hb_lt
    exact ⟨hu_lt, by wr_omega, by wr_omega⟩

theorem anc_height_le (D : DfsForest G) (hG : G.IsSimple) {u v : ℕ} (hv : v < G.n)
    (h : D.Anc u v) : D.height u ≤ D.height v :=
  (D.anc_lt_and_height hG hv h).2.1

theorem anc_antisymm (D : DfsForest G) (hG : G.IsSimple) {u v : ℕ} (hu : u < G.n) (hv : v < G.n)
    (h1 : D.Anc u v) (h2 : D.Anc v u) : u = v := by
  have hle1 := D.anc_height_le hG hv h1
  have hle2 := D.anc_height_le hG hu h2
  exact (D.anc_lt_and_height hG hv h1).2.2 (by wr_omega)

theorem anc_height_lt (D : DfsForest G) (hG : G.IsSimple) {u v : ℕ} (hv : v < G.n)
    (h : D.Anc u v) (hne : u ≠ v) : D.height u < D.height v := by
  have ⟨_, hle, heq⟩ := D.anc_lt_and_height hG hv h
  wr_omega

/-- Tree-order property: any two ancestors of `w` are comparable. -/
theorem anc_total_of_common_desc (D : DfsForest G) (hG : G.IsSimple) {u v w : ℕ} (hw : w < G.n)
    (hu : D.Anc u w) (hv : D.Anc v w) : D.Anc u v ∨ D.Anc v u := by
  induction hu with
  | refl => exact Or.inr hv
  | @tail b c _ hbc ih =>
    rcases Relation.ReflTransGen.cases_tail hv with rfl | ⟨b', hvb', hb'c⟩
    · exact Or.inl (Relation.ReflTransGen.tail ‹_› hbc)
    · have hbb' : b = b' := isParent_unique hbc hb'c
      subst hbb'
      exact ih (D.parent_height hG hw hbc).1 hvb'

/-- If `v` is an ancestor of `w` and `v ≠ w`, then `w` lies in the subtree of some child of `v`. -/
theorem exists_child_anc (D : DfsForest G) (hG : G.IsSimple) {v w : ℕ} (hw : w < G.n)
    (hvw : D.Anc v w) (hne : v ≠ w) :
    ∃ e < G.m, D.isTree e = true ∧ D.edgeSrc e = v ∧ D.Anc (D.edgeDst e) w := by
  induction hvw with
  | refl => exact absurd rfl hne
  | @tail b c hvb hbc ih =>
    have ⟨hb_lt, _⟩ := D.parent_height hG hw hbc
    by_cases hvb_eq : v = b
    · subst hvb_eq
      obtain ⟨e, hpe, hs⟩ := hbc
      have hspec := D.parentEdge_spec c hw
      rw [hpe] at hspec
      exact ⟨e, hspec.1, hspec.2.1, hs, by rw [hspec.2.2.1]; exact Relation.ReflTransGen.refl⟩
    · obtain ⟨e, he, ht, hsrc, hanc⟩ := ih hb_lt hvb_eq
      exact ⟨e, he, ht, hsrc, Relation.ReflTransGen.tail hanc hbc⟩

/-- For a back edge `e`, `height (edgeDst e) < height (edgeSrc e)`. -/
theorem back_height_lt (D : DfsForest G) (hG : G.IsSimple) {e : ℕ} (he : e < G.m)
    (hback : D.isTree e = false) : D.height (D.edgeDst e) < D.height (D.edgeSrc e) := by
  have ⟨hs_lt, _, hne⟩ := D.edge_lt hG he
  exact D.anc_height_lt hG hs_lt (D.back_anc e he hback) (Ne.symm hne)

/-- For a tree edge `e`, `height (edgeDst e) = height (edgeSrc e) + 1`. -/
theorem tree_height_succ (D : DfsForest G) (hG : G.IsSimple) {e : ℕ} (he : e < G.m)
    (htree : D.isTree e = true) : D.height (D.edgeDst e) = D.height (D.edgeSrc e) + 1 := by
  have hpe := D.tree_parent e he htree
  have hd_lt := (D.edge_lt hG he).2.1
  have hspec := D.parentEdge_spec (D.edgeDst e) hd_lt
  rw [hpe] at hspec
  exact hspec.2.2.2

/-- Every vertex `v < G.n` has `height v < G.n`. -/
theorem height_lt_n (D : DfsForest G) (hG : G.IsSimple) {v : ℕ} (hv : v < G.n) :
    D.height v < G.n := by
  -- Collect the ancestor chain of `v` of length `height v + 1`; all heights are distinct and
  -- all vertices lie in `Finset.range G.n`.
  suffices ∀ k : ℕ, ∀ u < G.n, D.height u = k →
      ∃ S : Finset ℕ, S.card = k + 1 ∧ ∀ x ∈ S, x < G.n ∧ D.height x ≤ k by
    obtain ⟨S, hcard, hS⟩ := this (D.height v) v hv rfl
    have hsub : S ⊆ Finset.range G.n := fun x hx => Finset.mem_range.mpr (hS x hx).1
    have := Finset.card_le_card hsub
    rw [hcard, Finset.card_range] at this
    wr_omega
  intro k
  induction k with
  | zero =>
    intro u hu h0
    exact ⟨{u}, by simp, fun x hx => by simp at hx; subst hx; exact ⟨hu, by wr_omega⟩⟩
  | succ k ih =>
    intro u hu hk
    have hspec := D.parentEdge_spec u hu
    cases hpe : D.parentEdge u with
    | none => rw [hpe] at hspec; wr_omega
    | some e =>
      rw [hpe] at hspec
      have hp_lt := (D.edge_lt hG hspec.1).1
      have hp_h : D.height (D.edgeSrc e) = k := by wr_omega
      obtain ⟨S, hcard, hS⟩ := ih (D.edgeSrc e) hp_lt hp_h
      have hu_not : u ∉ S := fun hm => by have := (hS u hm).2; wr_omega
      refine ⟨insert u S, by rw [Finset.card_insert_of_notMem hu_not, hcard], fun x hx => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ⟨hu, le_of_eq hk⟩
      · exact ⟨(hS x hx).1, by have := (hS x hx).2; wr_omega⟩

/-- The root of `v`'s DFS tree, computed by walking `height v` parent steps. -/
def rootAux (D : DfsForest G) : ℕ → ℕ → ℕ
  | 0, v => v
  | k + 1, v =>
    match D.parentEdge v with
    | none => v
    | some e => D.rootAux k (D.edgeSrc e)

/-- The root of the DFS tree containing `v`. -/
def root (D : DfsForest G) (v : ℕ) : ℕ :=
  D.rootAux (D.height v) v

theorem rootAux_spec (D : DfsForest G) (hG : G.IsSimple) :
    ∀ k v, v < G.n → D.height v ≤ k →
      D.rootAux k v < G.n ∧ D.parentEdge (D.rootAux k v) = none ∧ D.Anc (D.rootAux k v) v
  | 0, v, hv, hk => by
    have hspec := D.parentEdge_spec v hv
    cases hpe : D.parentEdge v with
    | none => exact ⟨hv, hpe, Relation.ReflTransGen.refl⟩
    | some e => rw [hpe] at hspec; wr_omega
  | k + 1, v, hv, hk => by
    simp only [rootAux]
    have hspec := D.parentEdge_spec v hv
    cases hpe : D.parentEdge v with
    | none => exact ⟨hv, hpe, Relation.ReflTransGen.refl⟩
    | some e =>
      rw [hpe] at hspec
      have hs_lt := (D.edge_lt hG hspec.1).1
      obtain ⟨hr_lt, hr_none, hr_anc⟩ := D.rootAux_spec hG k (D.edgeSrc e) hs_lt (by wr_omega)
      exact ⟨hr_lt, hr_none, Relation.ReflTransGen.tail hr_anc ⟨e, hpe, rfl⟩⟩

theorem root_spec (D : DfsForest G) (hG : G.IsSimple) {v : ℕ} (hv : v < G.n) :
    D.root v < G.n ∧ D.parentEdge (D.root v) = none ∧ D.Anc (D.root v) v :=
  D.rootAux_spec hG (D.height v) v hv le_rfl

theorem root_eq_of_anc (D : DfsForest G) (hG : G.IsSimple) {u v : ℕ} (hv : v < G.n)
    (h : D.Anc u v) : D.root u = D.root v := by
  have hu : u < G.n := (D.anc_lt_and_height hG hv h).1
  obtain ⟨hru_lt, hru_none, hru_anc⟩ := D.root_spec hG hu
  obtain ⟨hrv_lt, hrv_none, hrv_anc⟩ := D.root_spec hG hv
  have hru_v : D.Anc (D.root u) v := Relation.ReflTransGen.trans hru_anc h
  rcases D.anc_total_of_common_desc hG hv hru_v hrv_anc with h1 | h2
  · rcases Relation.ReflTransGen.cases_tail h1 with heq | ⟨p, _, hp⟩
    · exact heq.symm
    · obtain ⟨e, hpe, _⟩ := hp; rw [hrv_none] at hpe; cases hpe
  · rcases Relation.ReflTransGen.cases_tail h2 with heq | ⟨p, _, hp⟩
    · exact heq
    · obtain ⟨e, hpe, _⟩ := hp; rw [hru_none] at hpe; cases hpe

/-! ## Return edges, lowpoint, lowpoint2, and nesting depth -/

/-- Return edges of `e`:
- for a back edge `e < G.m`, `{e}`;
- for a tree edge `e = (u, v)`, all back edges `b < G.m` whose source is in the subtree of `v`
  and whose target has height strictly below `height u`. -/
noncomputable def returnEdges (D : DfsForest G) (e : ℕ) : Finset ℕ :=
  open Classical in
  if e < G.m then
    if D.isTree e then
      (Finset.range G.m).filter fun b =>
        D.isTree b = false ∧ D.Anc (D.edgeDst e) (D.edgeSrc b) ∧
          D.height (D.edgeDst b) < D.height (D.edgeSrc e)
    else {e}
  else ∅

/-- Set of target heights of return edges of `e`. -/
noncomputable def returnHeights (D : DfsForest G) (e : ℕ) : Finset ℕ :=
  (D.returnEdges e).image fun b => D.height (D.edgeDst b)

/-- Minimum of `S ∪ {H}`. -/
def min1 (H : ℕ) (S : Finset ℕ) : ℕ :=
  (insert H S).min' (Finset.insert_nonempty H S)

/-- Second smallest distinct element of `S ∪ {H}` (clamped at `H`). -/
def min2 (H : ℕ) (S : Finset ℕ) : ℕ :=
  (insert H (S.erase (min1 H S))).min' (Finset.insert_nonempty H _)

/-- Lowest return point of edge `e` (Brandes 2009, Section 2), clamped at `height (src e)`. -/
noncomputable def lowpt (D : DfsForest G) (e : ℕ) : ℕ :=
  min1 (D.height (D.edgeSrc e)) (D.returnHeights e)

/-- Second-lowest return point of edge `e` (Brandes 2009, Section 2), clamped at `height (src e)`. -/
noncomputable def lowpt2 (D : DfsForest G) (e : ℕ) : ℕ :=
  min2 (D.height (D.edgeSrc e)) (D.returnHeights e)

/-- Brandes' nesting depth: `2 * lowpt e + (if lowpt2 e < height (src e) then 1 else 0)`. -/
noncomputable def nestingDepth (D : DfsForest G) (e : ℕ) : ℕ :=
  2 * D.lowpt e + if D.lowpt2 e < D.height (D.edgeSrc e) then 1 else 0

/-- Brandes' bottom-up combine operation for `(lowpt, lowpt2)`. -/
def mergeLowpt (lp1 lp2 lp1' lp2' : ℕ) : ℕ × ℕ :=
  if lp1' < lp1 then (lp1', min lp1 lp2')
  else if lp1 < lp1' then (lp1, min lp2 lp1')
  else (lp1, min lp2 lp2')

/-! ### Algebraic properties of `min1`, `min2`, and `mergeLowpt` -/

theorem min1_le_H (H : ℕ) (S : Finset ℕ) : min1 H S ≤ H :=
  Finset.min'_le _ H (Finset.mem_insert_self H S)

theorem min2_le_H (H : ℕ) (S : Finset ℕ) : min2 H S ≤ H :=
  Finset.min'_le _ H (Finset.mem_insert_self H _)

theorem min1_le_mem {H : ℕ} {S : Finset ℕ} {x : ℕ} (hx : x ∈ S) : min1 H S ≤ x :=
  Finset.min'_le _ x (Finset.mem_insert_of_mem hx)

theorem min1_le_min2 (H : ℕ) (S : Finset ℕ) : min1 H S ≤ min2 H S := by
  have hmem : min2 H S ∈ insert H (S.erase (min1 H S)) := Finset.min'_mem _ _
  rcases Finset.mem_insert.mp hmem with h | h
  · rw [h]; exact min1_le_H H S
  · exact min1_le_mem (Finset.mem_of_mem_erase h)

theorem min2_le_of_mem_ne {H : ℕ} {S : Finset ℕ} {x : ℕ} (hx : x ∈ S) (hne : x ≠ min1 H S) :
    min2 H S ≤ x :=
  Finset.min'_le _ x (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, hx⟩))

theorem min1_mem_or_eq (H : ℕ) (S : Finset ℕ) : min1 H S = H ∨ min1 H S ∈ S :=
  Finset.mem_insert.mp (Finset.min'_mem _ _)

theorem min2_mem_or_eq (H : ℕ) (S : Finset ℕ) :
    min2 H S = H ∨ (min2 H S ∈ S ∧ min2 H S ≠ min1 H S) := by
  have hmem : min2 H S ∈ insert H (S.erase (min1 H S)) := Finset.min'_mem _ _
  rcases Finset.mem_insert.mp hmem with h | h
  · exact Or.inl h
  · exact Or.inr ⟨Finset.mem_of_mem_erase h, (Finset.mem_erase.mp h).1⟩

theorem min1_eq_iff {H : ℕ} {S : Finset ℕ} {m : ℕ} :
    min1 H S = m ↔ (m = H ∨ m ∈ S) ∧ m ≤ H ∧ ∀ x ∈ S, m ≤ x := by
  constructor
  · rintro rfl
    exact ⟨min1_mem_or_eq H S, min1_le_H H S, fun x hx => min1_le_mem hx⟩
  · rintro ⟨hm, hmH, hmall⟩
    apply le_antisymm
    · rcases hm with heq | hm
      · rw [heq]; exact min1_le_H H S
      · exact min1_le_mem hm
    · rcases min1_mem_or_eq H S with h | h
      · wr_omega
      · exact hmall _ h

theorem min2_eq_iff {H : ℕ} {S : Finset ℕ} {m : ℕ} :
    min2 H S = m ↔
      (m = H ∨ (m ∈ S ∧ m ≠ min1 H S)) ∧ m ≤ H ∧ ∀ x ∈ S, x ≠ min1 H S → m ≤ x := by
  constructor
  · rintro rfl
    exact ⟨min2_mem_or_eq H S, min2_le_H H S, fun x hx hne => min2_le_of_mem_ne hx hne⟩
  · rintro ⟨hm, hmH, hmall⟩
    apply le_antisymm
    · rcases hm with heq | ⟨hm, hne⟩
      · rw [heq]; exact min2_le_H H S
      · exact min2_le_of_mem_ne hm hne
    · rcases min2_mem_or_eq H S with h | ⟨h, hne⟩
      · wr_omega
      · exact hmall _ h hne

@[simp] theorem min1_empty (H : ℕ) : min1 H ∅ = H := by
  simp [min1]

@[simp] theorem min2_empty (H : ℕ) : min2 H ∅ = H := by
  simp [min2]

/-- Clamping a set to elements `< H` preserves `min1 H` and `min2 H`. -/
theorem min1_filter_lt (H : ℕ) (S : Finset ℕ) :
    min1 H (S.filter (· < H)) = min1 H S := by
  apply (min1_eq_iff).mpr
  refine ⟨?_, min1_le_H H S, fun x hx => min1_le_mem (Finset.mem_filter.mp hx).1⟩
  rcases min1_mem_or_eq H S with h | h
  · exact Or.inl h
  · by_cases hlt : min1 H S < H
    · exact Or.inr (Finset.mem_filter.mpr ⟨h, hlt⟩)
    · have := min1_le_H H S; exact Or.inl (by wr_omega)

theorem min2_filter_lt (H : ℕ) (S : Finset ℕ) :
    min2 H (S.filter (· < H)) = min2 H S := by
  rw [min2_eq_iff, min1_filter_lt]
  refine ⟨?_, min2_le_H H S, fun x hx hne => min2_le_of_mem_ne (Finset.mem_filter.mp hx).1 hne⟩
  rcases min2_mem_or_eq H S with h | ⟨h, hne⟩
  · exact Or.inl h
  · by_cases hlt : min2 H S < H
    · exact Or.inr ⟨Finset.mem_filter.mpr ⟨h, hlt⟩, hne⟩
    · have := min2_le_H H S; exact Or.inl (by wr_omega)

/-- Lowering the cap from `H'` to `H ≤ H'` clamps `min1` and `min2` with `min H`. -/
theorem min_H_min1 {H H' : ℕ} (hHH' : H ≤ H') (S : Finset ℕ) :
    min H (min1 H' S) = min1 H S := by
  symm; apply min1_eq_iff.mpr
  refine ⟨?_, Nat.min_le_left _ _, fun x hx => le_trans (Nat.min_le_right _ _) (min1_le_mem hx)⟩
  rcases le_total H (min1 H' S) with h | h
  · rw [Nat.min_eq_left h]; exact Or.inl rfl
  · rw [Nat.min_eq_right h]
    rcases min1_mem_or_eq H' S with heq | hmem
    · exact Or.inl (by wr_omega)
    · exact Or.inr hmem

theorem min_H_min2 {H H' : ℕ} (hHH' : H ≤ H') (S : Finset ℕ) :
    min H (min2 H' S) = min2 H S := by
  symm; apply min2_eq_iff.mpr
  have hm1 := min_H_min1 hHH' S
  refine ⟨?_, Nat.min_le_left _ _, fun x hx hne => ?_⟩
  · rcases le_total H (min2 H' S) with h | h
    · rw [Nat.min_eq_left h]; exact Or.inl rfl
    · rw [Nat.min_eq_right h]
      rcases min2_mem_or_eq H' S with heq | ⟨hmem, hne'⟩
      · exact Or.inl (by wr_omega)
      · have hm1_lt : min1 H' S < H := by
          have := min1_le_min2 H' S; wr_omega
        have hm1_eq : min1 H S = min1 H' S := by rw [← hm1]; wr_omega
        exact Or.inr ⟨hmem, by rw [hm1_eq]; exact hne'⟩
  · by_cases hxH : H ≤ x
    · exact le_trans (Nat.min_le_left _ _) hxH
    · have hlt : x < H := by wr_omega
      have hne' : x ≠ min1 H' S := by
        intro heq; apply hne; rw [← hm1, ← heq]; wr_omega
      exact le_trans (Nat.min_le_right _ _) (min2_le_of_mem_ne hx hne')

/-- Core algebraic identity: `mergeLowpt` computes `(min1 H, min2 H)` of a union of return sets,
even when the child's cap `H'` satisfies `H ≤ H'`. -/
theorem mergeLowpt_min1_min2 {H H' : ℕ} (hHH' : H ≤ H') (S₁ S₂ : Finset ℕ) :
    mergeLowpt (min1 H S₁) (min2 H S₁) (min1 H' S₂) (min2 H' S₂) =
      (min1 H (S₁ ∪ S₂.filter (· < H)), min2 H (S₁ ∪ S₂.filter (· < H))) := by
  have h1_le : min1 H S₁ ≤ H := min1_le_H H S₁
  have h2_le : min2 H S₁ ≤ H := min2_le_H H S₁
  have hm1_S2 : min H (min1 H' S₂) = min1 H S₂ := min_H_min1 hHH' S₂
  have hm2_S2 : min H (min2 H' S₂) = min2 H S₂ := min_H_min2 hHH' S₂
  -- Replace `S₂.filter (· < H)` by `S₂` via `min1_filter_lt` / `min2_filter_lt`?
  -- First note `(S₁ ∪ S₂.filter (· < H)).filter (· < H) = (S₁ ∪ S₂).filter (· < H)`.
  have hfilt : (S₁ ∪ S₂.filter (· < H)).filter (· < H) = (S₁ ∪ S₂).filter (· < H) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_union]; tauto
  rw [← min1_filter_lt H (S₁ ∪ S₂.filter (· < H)), ← min2_filter_lt H (S₁ ∪ S₂.filter (· < H)),
    hfilt, min1_filter_lt, min2_filter_lt]
  -- Now reduce to `(min1 H (S₁ ∪ S₂), min2 H (S₁ ∪ S₂))` using `min H (min1 H' S₂) = min1 H S₂`.
  have h1_12 : min1 H S₁ ≤ min2 H S₁ := min1_le_min2 H S₁
  have h2_12 : min1 H' S₂ ≤ min2 H' S₂ := min1_le_min2 H' S₂
  unfold mergeLowpt
  ext
  · dsimp only
    symm; apply min1_eq_iff.mpr
    split_ifs with hlt hgt
    · refine ⟨?_, by wr_omega, fun x hx => ?_⟩
      · rcases min1_mem_or_eq H' S₂ with heq | hmem
        · exact Or.inl (by wr_omega)
        · exact Or.inr (Finset.mem_union_right _ hmem)
      · rcases Finset.mem_union.mp hx with h1 | h2
        · exact le_trans (le_of_lt hlt) (min1_le_mem h1)
        · exact min1_le_mem h2
    · refine ⟨?_, h1_le, fun x hx => ?_⟩
      · rcases min1_mem_or_eq H S₁ with heq | hmem
        · exact Or.inl heq
        · exact Or.inr (Finset.mem_union_left _ hmem)
      · rcases Finset.mem_union.mp hx with h1 | h2
        · exact min1_le_mem h1
        · exact le_trans (le_of_lt hgt) (min1_le_mem h2)
    · have heq : min1 H S₁ = min1 H' S₂ := by wr_omega
      refine ⟨?_, h1_le, fun x hx => ?_⟩
      · rcases min1_mem_or_eq H S₁ with h | hmem
        · exact Or.inl h
        · exact Or.inr (Finset.mem_union_left _ hmem)
      · rcases Finset.mem_union.mp hx with h1 | h2
        · exact min1_le_mem h1
        · rw [heq]; exact min1_le_mem h2
  · dsimp only
    -- Compute `min1 H (S₁ ∪ S₂)` first for each branch.
    have hmin1_union : min1 H (S₁ ∪ S₂) = min (min1 H S₁) (min1 H' S₂) := by
      apply min1_eq_iff.mpr
      refine ⟨?_, le_trans (Nat.min_le_left _ _) h1_le, fun x hx => ?_⟩
      · rcases le_total (min1 H S₁) (min1 H' S₂) with h | h
        · rw [Nat.min_eq_left h]
          rcases min1_mem_or_eq H S₁ with heq | hmem
          · exact Or.inl heq
          · exact Or.inr (Finset.mem_union_left _ hmem)
        · rw [Nat.min_eq_right h]
          rcases min1_mem_or_eq H' S₂ with heq | hmem
          · exact Or.inl (by wr_omega)
          · exact Or.inr (Finset.mem_union_right _ hmem)
      · rcases Finset.mem_union.mp hx with h1 | h2
        · exact le_trans (Nat.min_le_left _ _) (min1_le_mem h1)
        · exact le_trans (Nat.min_le_right _ _) (min1_le_mem h2)
    symm; apply min2_eq_iff.mpr
    rw [hmin1_union]
    split_ifs with hlt hgt
    · rw [Nat.min_eq_right (le_of_lt hlt)]
      refine ⟨?_, le_trans (Nat.min_le_left _ _) h1_le, fun x hx hne => ?_⟩
      · rcases le_total (min1 H S₁) (min2 H' S₂) with h | h
        · rw [Nat.min_eq_left h]
          rcases min1_mem_or_eq H S₁ with heq | hmem
          · exact Or.inl heq
          · exact Or.inr ⟨Finset.mem_union_left _ hmem, by wr_omega⟩
        · rw [Nat.min_eq_right h]
          rcases min2_mem_or_eq H' S₂ with heq | ⟨hmem, hne'⟩
          · exact Or.inl (by wr_omega)
          · exact Or.inr ⟨Finset.mem_union_right _ hmem, hne'⟩
      · rcases Finset.mem_union.mp hx with h1 | h2
        · exact le_trans (Nat.min_le_left _ _) (min1_le_mem h1)
        · exact le_trans (Nat.min_le_right _ _) (min2_le_of_mem_ne h2 hne)
    · rw [Nat.min_eq_left (le_of_lt hgt)]
      refine ⟨?_, le_trans (Nat.min_le_left _ _) h2_le, fun x hx hne => ?_⟩
      · rcases le_total (min2 H S₁) (min1 H' S₂) with h | h
        · rw [Nat.min_eq_left h]
          rcases min2_mem_or_eq H S₁ with heq | ⟨hmem, hne'⟩
          · exact Or.inl heq
          · exact Or.inr ⟨Finset.mem_union_left _ hmem, hne'⟩
        · rw [Nat.min_eq_right h]
          rcases min1_mem_or_eq H' S₂ with heq | hmem
          · exact Or.inl (by wr_omega)
          · exact Or.inr ⟨Finset.mem_union_right _ hmem, by wr_omega⟩
      · rcases Finset.mem_union.mp hx with h1 | h2
        · exact le_trans (Nat.min_le_left _ _) (min2_le_of_mem_ne h1 hne)
        · exact le_trans (Nat.min_le_right _ _) (min1_le_mem h2)
    · have heq : min1 H S₁ = min1 H' S₂ := by wr_omega
      rw [Nat.min_eq_left (by wr_omega : min1 H S₁ ≤ min1 H' S₂)]
      refine ⟨?_, le_trans (Nat.min_le_left _ _) h2_le, fun x hx hne => ?_⟩
      · rcases le_total (min2 H S₁) (min2 H' S₂) with h | h
        · rw [Nat.min_eq_left h]
          rcases min2_mem_or_eq H S₁ with h' | ⟨hmem, hne'⟩
          · exact Or.inl h'
          · exact Or.inr ⟨Finset.mem_union_left _ hmem, hne'⟩
        · rw [Nat.min_eq_right h]
          rcases min2_mem_or_eq H' S₂ with h' | ⟨hmem, hne'⟩
          · exact Or.inl (by wr_omega)
          · exact Or.inr ⟨Finset.mem_union_right _ hmem, by rw [heq]; exact hne'⟩
      · rcases Finset.mem_union.mp hx with h1 | h2
        · exact le_trans (Nat.min_le_left _ _) (min2_le_of_mem_ne h1 hne)
        · exact le_trans (Nat.min_le_right _ _) (min2_le_of_mem_ne h2 (by rw [← heq]; exact hne))

/-! ### Lowpoints of back edges and tree edges -/

/-- For a back edge `e`, `lowpt e = height (dst e)` and `lowpt2 e = height (src e)`. -/
theorem lowpt_back (D : DfsForest G) (hG : G.IsSimple) {e : ℕ} (he : e < G.m)
    (hback : D.isTree e = false) :
    D.lowpt e = D.height (D.edgeDst e) ∧ D.lowpt2 e = D.height (D.edgeSrc e) := by
  have hlt := D.back_height_lt hG he hback
  have hret : D.returnHeights e = {D.height (D.edgeDst e)} := by
    simp [returnHeights, returnEdges, he, hback]
  have h1 : D.lowpt e = D.height (D.edgeDst e) := by
    simp only [lowpt, hret]
    apply min1_eq_iff.mpr
    exact ⟨Or.inr (Finset.mem_singleton_self _), le_of_lt hlt, fun x hx => by
      simp only [Finset.mem_singleton] at hx; wr_omega⟩
  have h2 : D.lowpt2 e = D.height (D.edgeSrc e) := by
    apply min2_eq_iff.mpr
    refine ⟨Or.inl rfl, le_rfl, fun x hx hne => ?_⟩
    rw [hret, Finset.mem_singleton] at hx
    exact absurd (hx.trans h1.symm) hne
  exact ⟨h1, h2⟩

theorem lowpt_le_lowpt2 (D : DfsForest G) (e : ℕ) : D.lowpt e ≤ D.lowpt2 e :=
  min1_le_min2 _ _

theorem lowpt_le_height (D : DfsForest G) (e : ℕ) : D.lowpt e ≤ D.height (D.edgeSrc e) :=
  min1_le_H _ _

theorem nestingDepth_lt (D : DfsForest G) (hG : G.IsSimple) {e : ℕ} (he : e < G.m) :
    D.nestingDepth e < 2 * G.n := by
  have hs_lt := (D.edge_lt hG he).1
  have hh_lt := D.height_lt_n hG hs_lt
  have hlp := D.lowpt_le_height e
  unfold nestingDepth
  split_ifs <;> wr_omega

/-- Return heights of a tree edge `e = (u, v)` equal the union of the `< height u`-filtered
return heights of all outgoing edges from `v`. -/
theorem returnHeights_tree_eq (D : DfsForest G) (hG : G.IsSimple) {e : ℕ} (he : e < G.m)
    (htree : D.isTree e = true) {es : List ℕ}
    (hes : ∀ e', e' ∈ es ↔ e' < G.m ∧ D.edgeSrc e' = D.edgeDst e) :
    D.returnHeights e =
      es.foldl (fun acc e' => acc ∪ (D.returnHeights e').filter (· < D.height (D.edgeSrc e))) ∅ := by
  have hfold : ∀ (l : List ℕ) (init : Finset ℕ) (h : ℕ),
      h ∈ l.foldl (fun acc e' => acc ∪ (D.returnHeights e').filter (· < D.height (D.edgeSrc e))) init ↔
      h ∈ init ∨ ∃ e' ∈ l, h ∈ D.returnHeights e' ∧ h < D.height (D.edgeSrc e) := by
    intro l
    induction l with
    | nil => intro init h; simp
    | cons a as ih =>
      intro init h
      simp only [List.foldl_cons, ih, Finset.mem_union, Finset.mem_filter, List.mem_cons]
      constructor
      · rintro ((hi | ⟨ha, hlt⟩) | ⟨e', he', hr, hlt⟩)
        · exact Or.inl hi
        · exact Or.inr ⟨a, Or.inl rfl, ha, hlt⟩
        · exact Or.inr ⟨e', Or.inr he', hr, hlt⟩
      · rintro (hi | ⟨e', rfl | he', hr, hlt⟩)
        · exact Or.inl (Or.inl hi)
        · exact Or.inl (Or.inr ⟨hr, hlt⟩)
        · exact Or.inr ⟨e', he', hr, hlt⟩
  ext h
  rw [hfold]
  simp only [Finset.notMem_empty, false_or]
  have hhv : D.height (D.edgeDst e) = D.height (D.edgeSrc e) + 1 := D.tree_height_succ hG he htree
  constructor
  · intro hh
    simp only [returnHeights, Finset.mem_image, returnEdges, he, htree, ↓reduceIte,
      Finset.mem_filter, Finset.mem_range] at hh
    obtain ⟨b, ⟨hb_lt, hb_back, hanc, hbh⟩, rfl⟩ := hh
    by_cases heq : D.edgeDst e = D.edgeSrc b
    · refine ⟨b, (hes b).mpr ⟨hb_lt, heq.symm⟩, ?_, hbh⟩
      simp [returnHeights, returnEdges, hb_lt, hb_back]
    · obtain ⟨e', he'_lt, he'_tree, he'_src, he'_anc⟩ :=
        D.exists_child_anc hG (D.edge_lt hG hb_lt).1 hanc heq
      refine ⟨e', (hes e').mpr ⟨he'_lt, he'_src⟩, ?_, hbh⟩
      simp only [returnHeights, Finset.mem_image, returnEdges, he'_lt, he'_tree, ↓reduceIte,
        Finset.mem_filter, Finset.mem_range]
      refine ⟨b, ⟨hb_lt, hb_back, he'_anc, ?_⟩, rfl⟩
      rw [he'_src, hhv]; wr_omega
  · rintro ⟨e', he'_mem, hr, hlt⟩
    obtain ⟨he'_lt, he'_src⟩ := (hes e').mp he'_mem
    simp only [returnHeights, Finset.mem_image] at hr
    obtain ⟨b, hb_mem, rfl⟩ := hr
    simp only [returnHeights, Finset.mem_image, returnEdges, he, htree, ↓reduceIte,
      Finset.mem_filter, Finset.mem_range]
    simp only [returnEdges, he'_lt, ↓reduceIte] at hb_mem
    cases ht' : D.isTree e'
    · rw [ht'] at hb_mem
      simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_singleton] at hb_mem
      subst hb_mem
      exact ⟨b, ⟨he'_lt, ht', by rw [he'_src]; exact Relation.ReflTransGen.refl, hlt⟩, rfl⟩
    · rw [ht'] at hb_mem
      simp only [↓reduceIte, Finset.mem_filter, Finset.mem_range] at hb_mem
      obtain ⟨hb_lt, hb_back, hanc', _⟩ := hb_mem
      have hpe' := D.tree_parent e' he'_lt ht'
      have hstep : IsParent D.parentEdge D.edgeSrc (D.edgeDst e) (D.edgeDst e') :=
        ⟨e', hpe', he'_src⟩
      exact ⟨b, ⟨hb_lt, hb_back, Relation.ReflTransGen.head hstep hanc', hlt⟩, rfl⟩

/-- **Brandes' lowpoint recurrence**: folding `mergeLowpt` over any listing `es` of the outgoing
edges of `v = edgeDst e` (starting from `(height u, height u)`) yields `(D.lowpt e, D.lowpt2 e)`. -/
theorem lowpt_tree_foldl (D : DfsForest G) (hG : G.IsSimple) {e : ℕ} (he : e < G.m)
    (htree : D.isTree e = true) {es : List ℕ}
    (hes : ∀ e', e' ∈ es ↔ e' < G.m ∧ D.edgeSrc e' = D.edgeDst e) :
    es.foldl (fun p e' => mergeLowpt p.1 p.2 (D.lowpt e') (D.lowpt2 e'))
      (D.height (D.edgeSrc e), D.height (D.edgeSrc e)) = (D.lowpt e, D.lowpt2 e) := by
  have hhv : D.height (D.edgeDst e) = D.height (D.edgeSrc e) + 1 := D.tree_height_succ hG he htree
  have hgen : ∀ (l : List ℕ) (S : Finset ℕ),
      (∀ e' ∈ l, D.edgeSrc e' = D.edgeDst e) →
      l.foldl (fun p e' => mergeLowpt p.1 p.2 (D.lowpt e') (D.lowpt2 e'))
        (min1 (D.height (D.edgeSrc e)) S, min2 (D.height (D.edgeSrc e)) S) =
      (min1 (D.height (D.edgeSrc e))
        (l.foldl (fun acc e' => acc ∪ (D.returnHeights e').filter (· < D.height (D.edgeSrc e))) S),
       min2 (D.height (D.edgeSrc e))
        (l.foldl (fun acc e' => acc ∪ (D.returnHeights e').filter (· < D.height (D.edgeSrc e))) S)) := by
    intro l
    induction l with
    | nil => intro S _; rfl
    | cons a as ih =>
      intro S hsrc
      have ha_src : D.edgeSrc a = D.edgeDst e := hsrc a (List.mem_cons_self ..)
      have hHH' : D.height (D.edgeSrc e) ≤ D.height (D.edgeSrc a) := by rw [ha_src, hhv]; wr_omega
      simp only [List.foldl_cons, lowpt, lowpt2]
      rw [mergeLowpt_min1_min2 hHH' S (D.returnHeights a)]
      exact ih _ (fun e' he' => hsrc e' (List.mem_cons_of_mem _ he'))
  have hstart : (D.height (D.edgeSrc e), D.height (D.edgeSrc e)) =
      (min1 (D.height (D.edgeSrc e)) ∅, min2 (D.height (D.edgeSrc e)) ∅) := by
    simp
  rw [hstart, hgen es ∅ (fun e' he' => ((hes e').mp he').2),
    ← D.returnHeights_tree_eq hG he htree hes]
  rfl

end DfsForest

end MinorDecomp.Planarity
