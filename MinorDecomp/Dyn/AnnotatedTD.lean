module

public import MinorDecomp.Dyn.Tree
public import MinorDecomp.Statement.Graph
import MinorDecomp.Wram.FastArithHook

/-!
# Rooted and annotated binary tree decompositions (`[Dyn2023, Section 3]`)

This file formalizes rooted tree decompositions, adhesions, components, top bags, annotated tree
decompositions, and prefix-rebuilding updates from Korhonen, Majewski, Nadara, Pilipczuk, and
Sokołowski, *Dynamic Treewidth* (`arXiv:2304.01744v1`, Section 3, "Tree decompositions" and
"Dynamic tree decompositions"):

* `RootedTD V`: a rooted tree decomposition `(T, bag)` on node set `V`, with `IsRootedTD G VG`,
  `WidthAtMost k`, `bags`, `adhesion`, and `component`.
* `topNode` and `depthFun` (`d_T`): the unique shallowest node whose bag contains a vertex `v`,
  and the subtree-containment / path-interpolation properties.
* `component_separation`: `(cmp(t), adh(t), VG \ (cmp(t) ∪ adh(t)))` is a separation of `G`, and
  components of distinct appendices of a prefix are pairwise disjoint and disjoint from `bags(W)`.
* **Fact 3.4** (`clique_subset_bag`): every clique of `G` lies in some bag of `D`.
* `AnnotatedTD`: `(T, bag, edges)` storing each edge at its unique topmost bag, with
  `topEdgeNode_unique` (the deeper of `topNode u` and `topNode v`) and the mathematical core of
  **Lemma 3.7** (`topEdgeNode_mem_of_changed`): a graph-preserving prefix-rebuilding update on
  prefix `W` can change the topmost bag of an edge `uv` only if `u, v ∈ bags(W ∪ App(W))` and
  the old topmost bag lies in `W ∪ App(W)`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

/-- A rooted tree decomposition `(T, bag)` on node type `V` (`[Dyn2023, §3]`). -/
structure RootedTD (V : Type*) where
  tree : RootedTree V
  bag : V → Finset ℕ

namespace RootedTD

variable {V : Type*}

/-- `D` has width at most `k`: every bag has cardinality at most `k + 1`. -/
def WidthAtMost (D : RootedTD V) (k : ℕ) : Prop :=
  ∀ t : V, (D.bag t).card ≤ k + 1

/-- `D` is a valid rooted tree decomposition of the simple graph `G` on vertex set `VG`. -/
def IsRootedTD (G : SimpleGraph ℕ) (VG : Finset ℕ) (D : RootedTD V) : Prop :=
  (∀ t : V, D.bag t ⊆ VG) ∧
  (∀ v ∈ VG, ∃ t : V, v ∈ D.bag t) ∧
  (∀ u ∈ VG, ∀ v ∈ VG, G.Adj u v → ∃ t : V, u ∈ D.bag t ∧ v ∈ D.bag t) ∧
  (∀ v ∈ VG, (D.tree.toSimpleGraph.induce {t : V | v ∈ D.bag t}).Connected)

/-- `bags(W) = ⋃_{t ∈ W} bag(t)` (`[Dyn2023, §3]`). -/
def bags (D : RootedTD V) (W : Finset V) : Finset ℕ :=
  W.biUnion D.bag

lemma mem_bags_iff (D : RootedTD V) {W : Finset V} {v : ℕ} :
    v ∈ D.bags W ↔ ∃ t ∈ W, v ∈ D.bag t :=
  Finset.mem_biUnion

/-- The adhesion `adh(t)` of a node `t`: `bag(t) ∩ bag(parent(t))` for non-root `t`, and `∅` for
the root (`[Dyn2023, §3]`). -/
def adhesion (D : RootedTD V) (t : V) : Finset ℕ :=
  match D.tree.parent t with
  | none => ∅
  | some p => D.bag t ∩ D.bag p

lemma adhesion_root (D : RootedTD V) : D.adhesion D.tree.root = ∅ := by
  simp [adhesion, D.tree.parent_root]

lemma adhesion_subset_bag (D : RootedTD V) (t : V) : D.adhesion t ⊆ D.bag t := by
  unfold adhesion
  cases D.tree.parent t with
  | none => exact Finset.empty_subset _
  | some p => exact Finset.inter_subset_left

lemma adhesion_subset_parent_bag (D : RootedTD V) {t p : V} (hp : D.tree.parent t = some p) :
    D.adhesion t ⊆ D.bag p := by
  simp [adhesion, hp, Finset.inter_subset_right]

section Finite

variable [Fintype V] [DecidableEq V]

/-- The component `cmp(t) = bags(subtree(t)) \ adh(t)` (`[Dyn2023, §3]`). -/
noncomputable def component (D : RootedTD V) (t : V) : Finset ℕ :=
  D.bags (D.tree.subtree t) \ D.adhesion t

omit [DecidableEq V] in
lemma mem_component_iff (D : RootedTD V) {t : V} {v : ℕ} :
    v ∈ D.component t ↔ (∃ s, D.tree.Ancestor t s ∧ v ∈ D.bag s) ∧ v ∉ D.adhesion t := by
  simp [component, mem_bags_iff, RootedTree.mem_subtree_iff]

omit [DecidableEq V] in
lemma disjoint_component_adhesion (D : RootedTD V) (t : V) :
    Disjoint (D.component t) (D.adhesion t) :=
  Finset.sdiff_disjoint

omit [Fintype V] [DecidableEq V] in
/-- Any vertex appearing in the support of a walk lifted from an induced subgraph satisfies the
inducing predicate. -/
lemma mem_pred_of_mem_support_induce {G : SimpleGraph V} {P : V → Prop}
    {s t : {x : V // P x}} (p : (G.induce {x | P x}).Walk s t)
    {u : V} (hu : u ∈ (p.map (SimpleGraph.Embedding.induce {x | P x}).toHom).support) : P u := by
  induction p with
  | @nil a =>
    simp only [SimpleGraph.Walk.map_nil, SimpleGraph.Walk.support_nil, List.mem_singleton] at hu
    exact hu ▸ a.2
  | @cons a b c hab q ih =>
    simp only [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.support_cons, List.mem_cons] at hu
    rcases hu with rfl | hu'
    · exact a.2
    · exact ih hu'

omit [DecidableEq V] in
lemma component_subset_of_isRootedTD {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) (t : V) : D.component t ⊆ VG := by
  intro v hv
  obtain ⟨⟨s, _, hvs⟩, _⟩ := (D.mem_component_iff).mp hv
  exact hD.1 s hvs

/-! ## Connectivity interpolation, top bags, and depth function `d_T` -/

omit [Fintype V] in
/-- Any walk in `D.tree.toSimpleGraph` from `s` to `t` passes through every ancestor `a` of `s`
that is not an ancestor of `t` (equivalently: crossing the edge `(a, parent a)`). -/
lemma walk_meets_of_ancestor_not_ancestor (T : RootedTree V) {s t a : V}
    (has : T.Ancestor a s) (hat : ¬ T.Ancestor a t) (p : T.toSimpleGraph.Walk s t) :
    a ∈ p.support := by
  induction p with
  | nil => exact absurd has hat
  | @cons u w t huw q ih =>
    by_cases hau : u = a
    · subst hau; exact SimpleGraph.Walk.start_mem_support _
    · have haw : T.Ancestor a w := by
        rcases huw with hup | hwp
        · exact T.ancestor_parent_of_ne has (Ne.symm hau) hup
        · exact T.ancestor_trans has (T.ancestor_of_parent hwp)
      exact List.mem_cons_of_mem u (ih haw hat)

omit [Fintype V] in
/-- Tree-decomposition connectivity along ancestors: if `v ∈ bag(s)` and `v ∈ bag(t)`, then
`v ∈ bag(u)` for every `u` on the path from `s` up to `lca(s, t)` (and in particular for
`lca(s, t)` itself). -/
lemma mem_bag_of_ancestor_between {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) {v : ℕ} {s t u : V}
    (hs : v ∈ D.bag s) (ht : v ∈ D.bag t)
    (hus : D.tree.Ancestor u s) (hut : ¬ D.tree.Ancestor u t) :
    v ∈ D.bag u := by
  have hv : v ∈ VG := hD.1 s hs
  obtain ⟨p⟩ := (hD.2.2.2 v hv).preconnected ⟨s, hs⟩ ⟨t, ht⟩
  have huq := walk_meets_of_ancestor_not_ancestor D.tree hus hut
    (p.map (SimpleGraph.Embedding.induce _).toHom)
  exact mem_pred_of_mem_support_induce p huq

/-- If `v ∈ bag(s)` and `v ∈ bag(t)`, then `v ∈ bag(lca(s, t))`. -/
lemma mem_bag_lca {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) {v : ℕ} {s t : V}
    (hs : v ∈ D.bag s) (ht : v ∈ D.bag t) :
    v ∈ D.bag (D.tree.lca s t) := by
  set c := D.tree.lca s t with hc_def
  by_cases hcs : c = s
  · exact hcs ▸ hs
  · -- Consider the child `a` of `c` on the path to `s`? Even simpler: walk directly from `s` to `t`
    have hcs_anc : D.tree.Ancestor c s := D.tree.lca_ancestor_left s t
    rcases hcs_anc with ⟨k, hk⟩
    cases k with
    | zero => exact absurd (Option.some.inj hk).symm hcs
    | succ m =>
      cases ha : D.tree.step^[m] (some s) with
      | none => rw [Function.iterate_succ_apply', ha, RootedTree.step_none] at hk; cases hk
      | some a =>
        rw [Function.iterate_succ_apply', ha] at hk
        have hac : D.tree.parent a = some c := hk
        have has : D.tree.Ancestor a s := ⟨m, ha⟩
        have hat : ¬ D.tree.Ancestor a t := by
          intro hat
          have ha_lca : D.tree.Ancestor a c := (D.tree.ancestor_lca_iff).mpr ⟨has, hat⟩
          have hd1 := D.tree.depth_le_of_ancestor ha_lca
          have hd2 := D.tree.depth_eq_succ_of_parent hac
          omega
        -- Any walk from `s` to `t` must cross from `subtree a` to outside `subtree a`, which can
        -- only happen via the edge `a — c`, so `c` lies in its support!
        have hv : v ∈ VG := hD.1 s hs
        obtain ⟨p⟩ := (hD.2.2.2 v hv).preconnected ⟨s, hs⟩ ⟨t, ht⟩
        let q : D.tree.toSimpleGraph.Walk s t := p.map (SimpleGraph.Embedding.induce _).toHom
        have hcross : ∀ {x y : V} (w : D.tree.toSimpleGraph.Walk x y),
            D.tree.Ancestor a x → ¬ D.tree.Ancestor a y → c ∈ w.support := by
          intro x y w
          induction w with
          | nil => intro hx hy; exact absurd hx hy
          | @cons u z y huz w' ih =>
            intro hau hay
            by_cases haz : D.tree.Ancestor a z
            · exact List.mem_cons_of_mem u (ih haz hay)
            · -- `u ∈ subtree a`, `z ∉ subtree a`, `Adj u z` ⇒ `u = a` and `z = c`!
              have hzc : z = c := by
                rcases huz with hup | hzp
                · by_cases hua : u = a
                  · subst hua; exact Option.some.inj (hup.symm.trans hac)
                  · exact absurd (D.tree.ancestor_parent_of_ne hau (Ne.symm hua) hup) haz
                · exact absurd (D.tree.ancestor_trans hau (D.tree.ancestor_of_parent hzp)) haz
              subst hzc
              exact List.mem_cons_of_mem u (SimpleGraph.Walk.start_mem_support _)
        have hcq := hcross (p.map (SimpleGraph.Embedding.induce _).toHom) has hat
        exact mem_pred_of_mem_support_induce p hcq

omit [Fintype V] in
/-- If `v` lies in a bag in `subtree t` and also in a bag outside `subtree t`, then
`v ∈ adhesion t`. -/
lemma mem_adhesion_of_in_and_out {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) {v : ℕ} {t s u : V}
    (hts : D.tree.Ancestor t s) (hvs : v ∈ D.bag s)
    (htu : ¬ D.tree.Ancestor t u) (hvu : v ∈ D.bag u) :
    v ∈ D.adhesion t := by
  have ht_ne : t ≠ D.tree.root := fun h => htu (h ▸ D.tree.root_ancestor u)
  cases hp : D.tree.parent t with
  | none => exact absurd (D.tree.parent_eq_none_iff.mp hp) ht_ne
  | some p =>
    have hvt : v ∈ D.bag t := mem_bag_of_ancestor_between hD hvs hvu hts htu
    -- Also `v ∈ bag p`: the walk from `s` to `u` crosses `(t, p)`.
    have hv : v ∈ VG := hD.1 s hvs
    obtain ⟨w⟩ := (hD.2.2.2 v hv).preconnected ⟨s, hvs⟩ ⟨u, hvu⟩
    let q : D.tree.toSimpleGraph.Walk s u := w.map (SimpleGraph.Embedding.induce _).toHom
    have hcross : ∀ {x y : V} (q' : D.tree.toSimpleGraph.Walk x y),
        D.tree.Ancestor t x → ¬ D.tree.Ancestor t y → p ∈ q'.support := by
      intro x y q'
      induction q' with
      | nil => intro hx hy; exact absurd hx hy
      | @cons a b y hab q'' ih =>
        intro hta hty
        by_cases htb : D.tree.Ancestor t b
        · exact List.mem_cons_of_mem a (ih htb hty)
        · have hbp : b = p := by
            rcases hab with hap | hbp'
            · by_cases hat : a = t
              · subst hat; exact Option.some.inj (hap.symm.trans hp)
              · exact absurd (D.tree.ancestor_parent_of_ne hta (Ne.symm hat) hap) htb
            · exact absurd (D.tree.ancestor_trans hta (D.tree.ancestor_of_parent hbp')) htb
          subst hbp
          exact List.mem_cons_of_mem a (SimpleGraph.Walk.start_mem_support _)
    have hpq := hcross (w.map (SimpleGraph.Embedding.induce _).toHom) hts htu
    have hvp : v ∈ D.bag p := mem_pred_of_mem_support_induce w hpq
    simp [adhesion, hp, hvt, hvp]

/-- The set of nodes whose bag contains `v`. -/
def nodesOf (D : RootedTD V) (v : ℕ) : Finset V :=
  Finset.univ.filter fun t => v ∈ D.bag t

omit [DecidableEq V] in
lemma nodesOf_nonempty {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) {v : ℕ} (hv : v ∈ VG) : (D.nodesOf v).Nonempty := by
  obtain ⟨t, ht⟩ := hD.2.1 v hv
  exact ⟨t, by simp [nodesOf, ht]⟩

/-- The unique shallowest node `top(v)` whose bag contains `v` (`[Dyn2023, §3]`). -/
noncomputable def topNode {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) {v : ℕ} (hv : v ∈ VG) : V :=
  Classical.choose (Finset.exists_min_image (D.nodesOf v) D.tree.depth (D.nodesOf_nonempty hD hv))

omit [DecidableEq V] in
lemma topNode_mem_bag {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) {v : ℕ} (hv : v ∈ VG) :
    v ∈ D.bag (D.topNode hD hv) := by
  have hspec := Classical.choose_spec
    (Finset.exists_min_image (D.nodesOf v) D.tree.depth (D.nodesOf_nonempty hD hv))
  exact (Finset.mem_filter.mp hspec.1).2

omit [DecidableEq V] in
lemma topNode_depth_le {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) {v : ℕ} (hv : v ∈ VG) {t : V} (ht : v ∈ D.bag t) :
    D.tree.depth (D.topNode hD hv) ≤ D.tree.depth t := by
  have hspec := Classical.choose_spec
    (Finset.exists_min_image (D.nodesOf v) D.tree.depth (D.nodesOf_nonempty hD hv))
  exact hspec.2 t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)

/-- Every bag containing `v` is a descendant of `topNode v`. -/
lemma topNode_ancestor_of_mem_bag {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) {v : ℕ} (hv : v ∈ VG) {t : V} (ht : v ∈ D.bag t) :
    D.tree.Ancestor (D.topNode hD hv) t := by
  set r := D.topNode hD hv with hr_def
  have hr : v ∈ D.bag r := D.topNode_mem_bag hD hv
  have hlca : v ∈ D.bag (D.tree.lca r t) := mem_bag_lca hD hr ht
  have hd1 : D.tree.depth r ≤ D.tree.depth (D.tree.lca r t) := D.topNode_depth_le hD hv hlca
  have hd2 : D.tree.depth (D.tree.lca r t) ≤ D.tree.depth r :=
    D.tree.depth_le_of_ancestor (D.tree.lca_ancestor_left r t)
  have heq : D.tree.lca r t = r :=
    D.tree.eq_of_ancestor_of_depth_eq (D.tree.lca_ancestor_left r t) (by omega)
  exact heq ▸ D.tree.lca_ancestor_right r t

/-- Every node on the vertical path between `topNode v` and any `t` with `v ∈ bag t` also contains
`v` in its bag. -/
lemma mem_bag_of_ancestor_of_mem_bag {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) {v : ℕ} (hv : v ∈ VG) {s t : V}
    (hs : D.tree.Ancestor (D.topNode hD hv) s) (hst : D.tree.Ancestor s t) (ht : v ∈ D.bag t) :
    v ∈ D.bag s := by
  by_cases hsr : s = D.topNode hD hv
  · exact hsr ▸ D.topNode_mem_bag hD hv
  · have hnot : ¬ D.tree.Ancestor s (D.topNode hD hv) := fun h =>
      hsr (D.tree.ancestor_antisymm h hs)
    exact mem_bag_of_ancestor_between hD ht (D.topNode_mem_bag hD hv) hst hnot

/-- The depth function `d_T(v) = depth(top(v))` (`[Dyn2023, §3]`). -/
noncomputable def depthFun {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) (v : ℕ) : ℕ :=
  if hv : v ∈ VG then D.tree.depth (D.topNode hD hv) else 0

omit [DecidableEq V] in
lemma depthFun_eq {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) {v : ℕ} (hv : v ∈ VG) :
    D.depthFun hD v = D.tree.depth (D.topNode hD hv) := by
  simp [depthFun, hv]

/-! ## Component separation and disjointness across appendices -/

/-- If `v ∈ cmp(t)`, then every bag containing `v` lies inside `subtree(t)`. -/
lemma ancestor_of_mem_component {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) {t u : V} {v : ℕ}
    (hv : v ∈ D.component t) (hu : v ∈ D.bag u) :
    D.tree.Ancestor t u := by
  obtain ⟨⟨s, hts, hvs⟩, hnot⟩ := (D.mem_component_iff).mp hv
  by_contra htu
  exact hnot (mem_adhesion_of_in_and_out hD hts hvs htu hu)

/-- Fundamental separation property (`[Dyn2023, §3]`): `(cmp(t), adh(t), VG \ (cmp(t) ∪ adh(t)))`
is a separation of `G` — there is no edge between `cmp(t)` and `VG \ (cmp(t) ∪ adh(t))`. -/
theorem component_separation {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) (t : V) :
    ∀ u ∈ D.component t, ∀ w ∈ VG \ (D.component t ∪ D.adhesion t), ¬ G.Adj u w := by
  intro u hu w hw hadj
  have huV : u ∈ VG := D.component_subset_of_isRootedTD hD t hu
  have hwV : w ∈ VG := (Finset.mem_sdiff.mp hw).1
  have hwnot : w ∉ D.component t ∪ D.adhesion t := (Finset.mem_sdiff.mp hw).2
  obtain ⟨s, hus, hws⟩ := hD.2.2.1 u huV w hwV hadj
  have hts : D.tree.Ancestor t s := D.ancestor_of_mem_component hD hu hus
  have hw_sub : w ∈ D.bags (D.tree.subtree t) :=
    (D.mem_bags_iff).mpr ⟨s, (D.tree.mem_subtree_iff).mpr hts, hws⟩
  by_cases hwadh : w ∈ D.adhesion t
  · exact hwnot (Finset.mem_union_right _ hwadh)
  · exact hwnot (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hw_sub, hwadh⟩))

/-- For a prefix `W` and any appendix `t ∈ App(W)`, `cmp(t)` is disjoint from `bags(W)`. -/
theorem disjoint_component_bags_prefix {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) {W : Finset V} (hpref : D.tree.IsPrefix W)
    {t : V} (ht : t ∈ D.tree.appendices W) :
    Disjoint (D.component t) (D.bags W) := by
  rw [Finset.disjoint_left]
  intro v hvc hvw
  obtain ⟨s, hsW, hvs⟩ := (D.mem_bags_iff).mp hvw
  have hts : D.tree.Ancestor t s := D.ancestor_of_mem_component hD hvc hvs
  have htW : t ∈ W := D.tree.ancestor_mem_of_isPrefix hpref hsW hts
  exact ((D.tree.mem_appendices_iff).mp ht).1 htW

/-- Components of distinct appendices of a prefix `W` are disjoint. -/
theorem disjoint_component_appendices {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) {W : Finset V} (hpref : D.tree.IsPrefix W)
    {t₁ t₂ : V} (h₁ : t₁ ∈ D.tree.appendices W) (h₂ : t₂ ∈ D.tree.appendices W) (hne : t₁ ≠ t₂) :
    Disjoint (D.component t₁) (D.component t₂) := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  obtain ⟨⟨s, ht₂s, hvs⟩, _⟩ := (D.mem_component_iff).mp hv₂
  have ht₁s : D.tree.Ancestor t₁ s := D.ancestor_of_mem_component hD hv₁ hvs
  rcases D.tree.ancestor_total ht₁s ht₂s with h12 | h21
  · -- `t₁` is a strict ancestor of `t₂`, so `t₁` is an ancestor of `parent t₂ ∈ W`, hence `t₁ ∈ W`.
    obtain ⟨_, p₂, hp₂W, hp₂⟩ := (D.tree.mem_appendices_iff).mp h₂
    have ht₁p₂ : D.tree.Ancestor t₁ p₂ := D.tree.ancestor_parent_of_ne h12 hne hp₂
    exact ((D.tree.mem_appendices_iff).mp h₁).1 (D.tree.ancestor_mem_of_isPrefix hpref hp₂W ht₁p₂)
  · obtain ⟨_, p₁, hp₁W, hp₁⟩ := (D.tree.mem_appendices_iff).mp h₁
    have ht₂p₁ : D.tree.Ancestor t₂ p₁ := D.tree.ancestor_parent_of_ne h21 hne.symm hp₁
    exact ((D.tree.mem_appendices_iff).mp h₂).1 (D.tree.ancestor_mem_of_isPrefix hpref hp₁W ht₂p₁)

/-! ## Fact 3.4: Cliques lie in a bag -/

/-- **Fact 3.4** (`[Dyn2023, §3]`): if `A ⊆ VG` is a clique in `G`, then some bag of `D` contains
`A` (namely `topNode v` for a vertex `v ∈ A` of maximum `depthFun`). -/
theorem clique_subset_bag {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) {A : Finset ℕ} (hAVG : A ⊆ VG)
    (hclique : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → G.Adj u v) :
    ∃ t : V, A ⊆ D.bag t := by
  by_cases hne : A.Nonempty
  · obtain ⟨v, hvA, hvmax⟩ := Finset.exists_max_image A (D.depthFun hD) hne
    have hvV : v ∈ VG := hAVG hvA
    refine ⟨D.topNode hD hvV, fun u huA => ?_⟩
    by_cases huv : u = v
    · exact huv ▸ D.topNode_mem_bag hD hvV
    · have huV : u ∈ VG := hAVG huA
      obtain ⟨s, hus, hvs⟩ := hD.2.2.1 u huV v hvV (hclique u huA v hvA huv)
      have htu_s : D.tree.Ancestor (D.topNode hD huV) s := D.topNode_ancestor_of_mem_bag hD huV hus
      have htv_s : D.tree.Ancestor (D.topNode hD hvV) s := D.topNode_ancestor_of_mem_bag hD hvV hvs
      have hle : D.tree.depth (D.topNode hD huV) ≤ D.tree.depth (D.topNode hD hvV) := by
        simpa [D.depthFun_eq hD huV, D.depthFun_eq hD hvV] using hvmax u huA
      have htu_tv : D.tree.Ancestor (D.topNode hD huV) (D.topNode hD hvV) := by
        rcases D.tree.ancestor_total htu_s htv_s with h | h
        · exact h
        · have hle' := D.tree.depth_le_of_ancestor h
          have heq := D.tree.eq_of_ancestor_of_depth_eq h (by omega)
          rw [heq]
          exact D.tree.ancestor_refl _
      exact D.mem_bag_of_ancestor_of_mem_bag hD huV htu_tv htv_s hus
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    exact ⟨D.tree.root, Finset.empty_subset _⟩

/-! ## Annotated tree decompositions and Lemma 3.7 (mathematical core) -/

/-- The unique topmost node of `D` containing both endpoints of an edge `uv`: whichever of
`topNode u` and `topNode v` has greater depth (`[Dyn2023, §3 and §7]`). -/
noncomputable def topEdgeNode {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) {u v : ℕ} (hu : u ∈ VG) (hv : v ∈ VG) : V :=
  if D.tree.depth (D.topNode hD hu) ≤ D.tree.depth (D.topNode hD hv)
  then D.topNode hD hv
  else D.topNode hD hu

/-- For any edge `G.Adj u v`, `topEdgeNode u v` is the unique shallowest node whose bag contains
both `u` and `v`, and is an ancestor of every node whose bag contains both `u` and `v`. -/
theorem topEdgeNode_spec {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) {u v : ℕ} (hu : u ∈ VG) (hv : v ∈ VG) (hadj : G.Adj u v) :
    (u ∈ D.bag (D.topEdgeNode hD hu hv) ∧ v ∈ D.bag (D.topEdgeNode hD hu hv)) ∧
    ∀ t : V, u ∈ D.bag t → v ∈ D.bag t → D.tree.Ancestor (D.topEdgeNode hD hu hv) t := by
  obtain ⟨s, hus, hvs⟩ := hD.2.2.1 u hu v hv hadj
  have htu_s := D.topNode_ancestor_of_mem_bag hD hu hus
  have htv_s := D.topNode_ancestor_of_mem_bag hD hv hvs
  unfold topEdgeNode
  split_ifs with hle
  · have htu_tv : D.tree.Ancestor (D.topNode hD hu) (D.topNode hD hv) := by
      rcases D.tree.ancestor_total htu_s htv_s with h | h
      · exact h
      · have hle' := D.tree.depth_le_of_ancestor h
        rw [D.tree.eq_of_ancestor_of_depth_eq h (by omega)]
        exact D.tree.ancestor_refl _
    exact ⟨⟨D.mem_bag_of_ancestor_of_mem_bag hD hu htu_tv htv_s hus, D.topNode_mem_bag hD hv⟩,
      fun t _ hvt => D.topNode_ancestor_of_mem_bag hD hv hvt⟩
  · have htv_tu : D.tree.Ancestor (D.topNode hD hv) (D.topNode hD hu) := by
      rcases D.tree.ancestor_total htu_s htv_s with h | h
      · have hle' := D.tree.depth_le_of_ancestor h
        omega
      · exact h
    exact ⟨⟨D.topNode_mem_bag hD hu, D.mem_bag_of_ancestor_of_mem_bag hD hv htv_tu htu_s hvs⟩,
      fun t hut _ => D.topNode_ancestor_of_mem_bag hD hu hut⟩

/-- An annotated tree decomposition `(T, bag, edges)` (`[Dyn2023, §3]`): extends `RootedTD` with
an edge-annotation map `edges : V → Finset (Sym2 ℕ)`. -/
structure AnnotatedTD (V : Type*) extends RootedTD V where
  edges : V → Finset (Sym2 ℕ)

/-- `A` is a valid annotated tree decomposition of `(G, VG)` (`[Dyn2023, §3]`): the underlying
`RootedTD` is valid, and `A.edges t` consists of exactly those edges `s(u, v)` of `G` on `VG`
whose topmost bag is `t`. -/
def AnnotatedTD.IsAnnotatedTD (G : SimpleGraph ℕ) (VG : Finset ℕ) (A : AnnotatedTD V) : Prop :=
  ∃ hD : A.toRootedTD.IsRootedTD G VG,
    ∀ t : V, ∀ e : Sym2 ℕ, e ∈ A.edges t ↔
      ∃ u ∈ VG, ∃ v ∈ VG, ∃ (hu : u ∈ VG) (hv : v ∈ VG),
        G.Adj u v ∧ e = s(u, v) ∧ A.toRootedTD.topEdgeNode hD hu hv = t

end Finite

end RootedTD

end MinorDecomp.Dyn
