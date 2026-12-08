module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Max
import MinorDecomp.Wram.FastArithHook

/-!
# Rooted binary trees, prefixes, appendices, and LCA-closures (`[Dyn2023, Section 3]`)

This file formalizes the rooted-tree preliminaries of Korhonen, Majewski, Nadara, Pilipczuk, and
Sokołowski, *Dynamic Treewidth* (`arXiv:2304.01744v1`, Section 3, "Trees"):

* `RootedTree V`: a rooted tree on `V` given by `root : V` and `parent : V → Option V` such that
  `parent root = none` and every node reaches `root` by iterating `parent`.
* `depth`, `ancestor` (reflexive), `subtree`, `size`, `height` (leaves have height `1`),
  `children`, `IsBinary` (each node has at most two children), and the underlying simple graph
  `toSimpleGraph` (proved to satisfy `SimpleGraph.IsTree`).
* `IsPrefix`, `appendices`, and **Fact 3.1** (`card_appendices_le`): in a binary tree, a prefix
  `W` has at most `|W| + 1` appendices.
* `lca`, `IsLcaClosed`, `lcaClosure`, and **Fact 3.2** (`card_lcaClosure_le`:
  `|lcaClosure A| ≤ 2|A| - 1` for nonempty `A`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

/-- One upward step along `parent` lifted to `Option V`. -/
def parentStep {V : Type*} (parent : V → Option V) (o : Option V) : Option V :=
  o.bind parent

/-- A rooted tree on `V`: a distinguished `root` with `parent root = none`, such that iterating
`parent` from every node reaches `root`. -/
structure RootedTree (V : Type*) where
  root : V
  parent : V → Option V
  parent_root : parent root = none
  reaches_root : ∀ v : V, ∃ k : ℕ, (parentStep parent)^[k] (some v) = some root

namespace RootedTree

variable {V : Type*}

/-- Upward step in `T`. -/
def step (T : RootedTree V) : Option V → Option V :=
  parentStep T.parent

lemma step_none (T : RootedTree V) : T.step none = none := rfl

lemma step_root (T : RootedTree V) : T.step (some T.root) = none := T.parent_root

lemma step_iterate_none (T : RootedTree V) : ∀ k : ℕ, T.step^[k] none = none
  | 0 => rfl
  | k + 1 => by rw [Function.iterate_succ_apply, step_none, step_iterate_none T k]

lemma step_iterate_root_of_pos (T : RootedTree V) {k : ℕ} (hk : 0 < k) :
    T.step^[k] (some T.root) = none := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
  rw [Function.iterate_succ_apply, step_root, step_iterate_none]

/-- The number of parent steps from `v` to `T.root` is unique. -/
lemma reaches_root_unique (T : RootedTree V) {v : V} {k₁ k₂ : ℕ}
    (h₁ : T.step^[k₁] (some v) = some T.root) (h₂ : T.step^[k₂] (some v) = some T.root) :
    k₁ = k₂ := by
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · have hstep : T.step^[k₂] (some v) = T.step^[k₂ - k₁] (T.step^[k₁] (some v)) := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]
    rw [h₁, T.step_iterate_root_of_pos (by omega)] at hstep
    rw [h₂] at hstep
    cases hstep
  · rfl
  · have hstep : T.step^[k₁] (some v) = T.step^[k₁ - k₂] (T.step^[k₂] (some v)) := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hgt.le]
    rw [h₂, T.step_iterate_root_of_pos (by omega)] at hstep
    rw [h₁] at hstep
    cases hstep

/-- The depth of a node `v` in `T`: distance from `v` to `T.root` (`depth root = 0`). -/
noncomputable def depth (T : RootedTree V) (v : V) : ℕ :=
  Classical.choose (T.reaches_root v)

lemma step_depth (T : RootedTree V) (v : V) :
    T.step^[T.depth v] (some v) = some T.root :=
  Classical.choose_spec (T.reaches_root v)

lemma depth_eq_of_reaches (T : RootedTree V) {v : V} {k : ℕ}
    (hk : T.step^[k] (some v) = some T.root) : T.depth v = k :=
  T.reaches_root_unique (T.step_depth v) hk

@[simp]
lemma depth_root (T : RootedTree V) : T.depth T.root = 0 :=
  T.depth_eq_of_reaches rfl

lemma parent_eq_none_iff (T : RootedTree V) {v : V} :
    T.parent v = none ↔ v = T.root := by
  constructor
  · intro hp
    have hspec := T.step_depth v
    cases hd : T.depth v with
    | zero =>
      rw [hd] at hspec
      exact Option.some.inj hspec
    | succ m =>
      rw [hd, Function.iterate_succ_apply] at hspec
      change T.step^[m] (T.parent v) = some T.root at hspec
      rw [hp, T.step_iterate_none] at hspec
      cases hspec
  · rintro rfl; exact T.parent_root

lemma depth_eq_zero_iff (T : RootedTree V) {v : V} :
    T.depth v = 0 ↔ v = T.root := by
  constructor
  · intro h
    have hspec := T.step_depth v
    rw [h] at hspec
    exact Option.some.inj hspec
  · rintro rfl; exact T.depth_root

lemma depth_eq_succ_of_parent (T : RootedTree V) {v p : V} (hp : T.parent v = some p) :
    T.depth v = T.depth p + 1 := by
  apply T.depth_eq_of_reaches
  rw [Function.iterate_succ_apply]
  change T.step^[T.depth p] (T.parent v) = some T.root
  rw [hp]
  exact T.step_depth p

lemma parent_ne_self (T : RootedTree V) (v : V) : T.parent v ≠ some v := by
  intro h
  have := T.depth_eq_succ_of_parent h
  omega

/-- `a` is an ancestor of `v` in `T` (reflexive, as in `[Dyn2023, §3]`). -/
def Ancestor (T : RootedTree V) (a v : V) : Prop :=
  ∃ k : ℕ, T.step^[k] (some v) = some a

lemma ancestor_refl (T : RootedTree V) (v : V) : T.Ancestor v v :=
  ⟨0, rfl⟩

lemma ancestor_trans (T : RootedTree V) {a b c : V}
    (hab : T.Ancestor a b) (hbc : T.Ancestor b c) : T.Ancestor a c := by
  rcases hab with ⟨k₁, h₁⟩
  rcases hbc with ⟨k₂, h₂⟩
  exact ⟨k₁ + k₂, by rw [Function.iterate_add_apply, h₂, h₁]⟩

lemma ancestor_of_parent (T : RootedTree V) {v p : V} (hp : T.parent v = some p) :
    T.Ancestor p v :=
  ⟨1, hp⟩

lemma root_ancestor (T : RootedTree V) (v : V) : T.Ancestor T.root v :=
  ⟨T.depth v, T.step_depth v⟩

lemma depth_add_of_step (T : RootedTree V) {v a : V} {k : ℕ}
    (hk : T.step^[k] (some v) = some a) : T.depth v = T.depth a + k := by
  apply T.depth_eq_of_reaches
  rw [Function.iterate_add_apply, hk]
  exact T.step_depth a

lemma depth_le_of_ancestor (T : RootedTree V) {a v : V} (h : T.Ancestor a v) :
    T.depth a ≤ T.depth v := by
  rcases h with ⟨k, hk⟩
  have := T.depth_add_of_step hk
  omega

lemma ancestor_antisymm (T : RootedTree V) {a b : V}
    (hab : T.Ancestor a b) (hba : T.Ancestor b a) : a = b := by
  rcases hab with ⟨k₁, h₁⟩
  have hd₁ := T.depth_add_of_step h₁
  have hd₂ := T.depth_le_of_ancestor hba
  have hk₁ : k₁ = 0 := by omega
  subst hk₁
  exact (Option.some.inj h₁).symm

lemma eq_of_ancestor_of_depth_eq (T : RootedTree V) {a v : V}
    (h : T.Ancestor a v) (hd : T.depth a = T.depth v) : a = v := by
  rcases h with ⟨k, hk⟩
  have hdk := T.depth_add_of_step hk
  have hk0 : k = 0 := by omega
  subst hk0
  exact (Option.some.inj hk).symm

/-- Two ancestors of the same node `v` are comparable. -/
lemma ancestor_total (T : RootedTree V) {a b v : V}
    (ha : T.Ancestor a v) (hb : T.Ancestor b v) :
    T.Ancestor a b ∨ T.Ancestor b a := by
  rcases ha with ⟨k₁, h₁⟩
  rcases hb with ⟨k₂, h₂⟩
  rcases le_total k₁ k₂ with hle | hle
  · right
    refine ⟨k₂ - k₁, ?_⟩
    rw [← h₁, ← Function.iterate_add_apply, Nat.sub_add_cancel hle, h₂]
  · left
    refine ⟨k₁ - k₂, ?_⟩
    rw [← h₂, ← Function.iterate_add_apply, Nat.sub_add_cancel hle, h₁]

/-- If `a` is an ancestor of `v` and `a ≠ v`, then `a` is an ancestor of `parent v`. -/
lemma ancestor_parent_of_ne (T : RootedTree V) {a v p : V}
    (ha : T.Ancestor a v) (hne : a ≠ v) (hp : T.parent v = some p) :
    T.Ancestor a p := by
  rcases ha with ⟨k, hk⟩
  cases k with
  | zero => exact absurd (Option.some.inj hk).symm hne
  | succ m =>
    rw [Function.iterate_succ_apply] at hk
    change T.step^[m] (T.parent v) = some a at hk
    rw [hp] at hk
    exact ⟨m, hk⟩

/-! ## Finite tree operations: children, binary trees, subtrees, size, height -/

section Finite

variable [Fintype V] [DecidableEq V]

/-- The children of `p` in `T`. -/
def children (T : RootedTree V) (p : V) : Finset V :=
  Finset.univ.filter fun c => T.parent c = some p

lemma mem_children_iff (T : RootedTree V) {c p : V} :
    c ∈ T.children p ↔ T.parent c = some p := by
  simp [children]

/-- `T` is a binary tree: every node has at most two children (`[Dyn2023, §3]`). -/
def IsBinary (T : RootedTree V) : Prop :=
  ∀ p : V, (T.children p).card ≤ 2

/-- The subtree rooted at `v` (all descendants of `v`, including `v`). -/
noncomputable def subtree (T : RootedTree V) (v : V) : Finset V :=
  letI := Classical.decPred (T.Ancestor v)
  Finset.univ.filter fun u => T.Ancestor v u

omit [DecidableEq V] in
lemma mem_subtree_iff (T : RootedTree V) {v u : V} :
    u ∈ T.subtree v ↔ T.Ancestor v u := by
  classical
  simp [subtree]

omit [DecidableEq V] in
lemma self_mem_subtree (T : RootedTree V) (v : V) : v ∈ T.subtree v :=
  (T.mem_subtree_iff).mpr (T.ancestor_refl v)

omit [DecidableEq V] in
lemma subtree_nonempty (T : RootedTree V) (v : V) : (T.subtree v).Nonempty :=
  ⟨v, T.self_mem_subtree v⟩

/-- Subtrees of distinct children of `p` are disjoint, and together with `{p}` partition
`subtree T p`. -/
lemma subtree_eq_insert_biUnion_children (T : RootedTree V) (p : V) :
    T.subtree p = insert p ((T.children p).biUnion T.subtree) := by
  ext u
  simp only [mem_subtree_iff, Finset.mem_insert, Finset.mem_biUnion, mem_children_iff]
  constructor
  · intro hpu
    by_cases h : u = p
    · exact Or.inl h
    · right
      -- Walk up from `u` to the step right below `p`.
      rcases hpu with ⟨k, hk⟩
      cases k with
      | zero => exact absurd (Option.some.inj hk) h
      | succ m =>
        -- Let `c` be `T.step^[m] (some u)`.
        cases hc : T.step^[m] (some u) with
        | none =>
          rw [Function.iterate_succ_apply', hc, step_none] at hk
          cases hk
        | some c =>
          rw [Function.iterate_succ_apply', hc] at hk
          exact ⟨c, hk, ⟨m, hc⟩⟩
  · rintro (rfl | ⟨c, hcp, hcu⟩)
    · exact T.ancestor_refl u
    · exact T.ancestor_trans (T.ancestor_of_parent hcp) hcu

lemma children_subtree_disjoint (T : RootedTree V) {p c₁ c₂ : V}
    (h₁ : c₁ ∈ T.children p) (h₂ : c₂ ∈ T.children p) (hne : c₁ ≠ c₂) :
    Disjoint (T.subtree c₁) (T.subtree c₂) := by
  rw [Finset.disjoint_left]
  intro u hu₁ hu₂
  rw [mem_subtree_iff] at hu₁ hu₂
  rw [mem_children_iff] at h₁ h₂
  have hd₁ : T.depth c₁ = T.depth p + 1 := T.depth_eq_succ_of_parent h₁
  have hd₂ : T.depth c₂ = T.depth p + 1 := T.depth_eq_succ_of_parent h₂
  rcases T.ancestor_total hu₁ hu₂ with h | h
  · exact hne (T.eq_of_ancestor_of_depth_eq h (by omega))
  · exact hne (T.eq_of_ancestor_of_depth_eq h (by omega)).symm

/-- The size of the subtree rooted at `v` (`size(v)` in `[Dyn2023, §3]`). -/
noncomputable def size (T : RootedTree V) (v : V) : ℕ :=
  (T.subtree v).card

omit [DecidableEq V] in
lemma size_pos (T : RootedTree V) (v : V) : 0 < T.size v :=
  Finset.card_pos.mpr (T.subtree_nonempty v)

lemma size_eq_one_add_sum_children (T : RootedTree V) (p : V) :
    T.size p = 1 + ∑ c ∈ T.children p, T.size c := by
  unfold size
  rw [T.subtree_eq_insert_biUnion_children p, Finset.card_insert_of_notMem,
    Finset.card_biUnion]
  · exact Nat.add_comm _ 1
  · intro c₁ hc₁ c₂ hc₂ hne
    exact T.children_subtree_disjoint hc₁ hc₂ hne
  · intro hp
    rw [Finset.mem_biUnion] at hp
    rcases hp with ⟨c, hc, hpc⟩
    rw [mem_children_iff] at hc
    rw [mem_subtree_iff] at hpc
    have h1 := T.depth_eq_succ_of_parent hc
    have h2 := T.depth_le_of_ancestor hpc
    omega

/-- The height of a node `v` in `T`: maximum distance from `v` to a descendant of `v` plus `1`
(`height(leaf) = 1`, `[Dyn2023, §3]`). -/
noncomputable def height (T : RootedTree V) (v : V) : ℕ :=
  (T.subtree v).sup (fun u => T.depth u - T.depth v + 1)

omit [DecidableEq V] in
lemma one_le_height (T : RootedTree V) (v : V) : 1 ≤ T.height v := by
  have h := Finset.le_sup (f := fun u => T.depth u - T.depth v + 1) (T.self_mem_subtree v)
  simp only [Nat.sub_self, zero_add] at h
  exact h

lemma height_leaf (T : RootedTree V) {v : V} (hleaf : T.children v = ∅) :
    T.height v = 1 := by
  have hsub : T.subtree v = {v} := by
    rw [T.subtree_eq_insert_biUnion_children, hleaf, Finset.biUnion_empty]
    rfl
  simp [height, hsub]

lemma height_eq_succ_sup_children (T : RootedTree V) {p : V} (hne : (T.children p).Nonempty) :
    T.height p = 1 + (T.children p).sup T.height := by
  apply le_antisymm
  · change (T.subtree p).sup (fun u => T.depth u - T.depth p + 1) ≤ _
    apply Finset.sup_le
    intro u hu
    rw [T.subtree_eq_insert_biUnion_children, Finset.mem_insert] at hu
    rcases hu with rfl | hu
    · simp only [Nat.sub_self, zero_add]
      omega
    · rw [Finset.mem_biUnion] at hu
      rcases hu with ⟨c, hc, hcu⟩
      have hcp : T.parent c = some p := (T.mem_children_iff).mp hc
      have hdc : T.depth c = T.depth p + 1 := T.depth_eq_succ_of_parent hcp
      have hdu : T.depth c ≤ T.depth u := T.depth_le_of_ancestor ((T.mem_subtree_iff).mp hcu)
      have hle_c : T.depth u - T.depth c + 1 ≤ T.height c :=
        Finset.le_sup (f := fun w => T.depth w - T.depth c + 1) hcu
      have hle_sup : T.height c ≤ (T.children p).sup T.height :=
        Finset.le_sup (f := T.height) hc
      omega
  · have hsup_le : (T.children p).sup T.height + 1 ≤ T.height p := by
      have : (T.children p).sup T.height ≤ T.height p - 1 := by
        apply Finset.sup_le
        intro c hc
        have hcp : T.parent c = some p := (T.mem_children_iff).mp hc
        have hdc : T.depth c = T.depth p + 1 := T.depth_eq_succ_of_parent hcp
        unfold height
        apply Finset.sup_le
        intro u hcu
        have hdu : T.depth c ≤ T.depth u := T.depth_le_of_ancestor ((T.mem_subtree_iff).mp hcu)
        have hpu : u ∈ T.subtree p :=
          (T.mem_subtree_iff).mpr (T.ancestor_trans (T.ancestor_of_parent hcp)
            ((T.mem_subtree_iff).mp hcu))
        have hle := Finset.le_sup (f := fun w => T.depth w - T.depth p + 1) hpu
        omega
      have h1 := T.one_le_height p
      omega
    omega

omit [DecidableEq V] in
lemma height_le_of_ancestor (T : RootedTree V) {a v : V} (h : T.Ancestor a v) :
    T.height v ≤ T.height a := by
  unfold height
  apply Finset.sup_le
  intro u hvu
  have hdu : T.depth v ≤ T.depth u := T.depth_le_of_ancestor ((T.mem_subtree_iff).mp hvu)
  have hda : T.depth a ≤ T.depth v := T.depth_le_of_ancestor h
  have hau : u ∈ T.subtree a :=
    (T.mem_subtree_iff).mpr (T.ancestor_trans h ((T.mem_subtree_iff).mp hvu))
  have hle := Finset.le_sup (f := fun w => T.depth w - T.depth a + 1) hau
  omega

/-- The height of any node never exceeds the size of its subtree (used in `[Dyn2023, §6]`). -/
lemma height_le_size (T : RootedTree V) (v : V) : T.height v ≤ T.size v := by
  -- Strong induction on `T.size v`.
  suffices h : ∀ s : ℕ, ∀ x : V, T.size x ≤ s → T.height x ≤ T.size x from h (T.size v) v le_rfl
  intro s
  induction s with
  | zero => intro x hx; have := T.size_pos x; omega
  | succ s ih =>
    intro x hx
    by_cases hch : (T.children x).Nonempty
    · rw [T.height_eq_succ_sup_children hch, T.size_eq_one_add_sum_children x]
      have hsup : (T.children x).sup T.height ≤ ∑ c ∈ T.children x, T.size c := by
        apply Finset.sup_le
        intro c hc
        have hsz_sum := T.size_eq_one_add_sum_children x
        have hc_le : T.size c ≤ ∑ c' ∈ T.children x, T.size c' :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) hc
        have ihc := ih c (by omega)
        exact le_trans ihc hc_le
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hch
      rw [T.height_leaf hch]
      exact T.size_pos x

/-! ## Underlying simple graph and `IsTree` -/

/-- The undirected simple graph underlying `T`. -/
def toSimpleGraph (T : RootedTree V) : SimpleGraph V where
  Adj u v := T.parent u = some v ∨ T.parent v = some u
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun v h => by rcases h with h | h <;> exact T.parent_ne_self v h⟩

omit [Fintype V] [DecidableEq V] in
lemma reachable_root_toSimpleGraph (T : RootedTree V) (v : V) :
    T.toSimpleGraph.Reachable v T.root := by
  suffices h : ∀ d : ℕ, ∀ x : V, T.depth x = d → T.toSimpleGraph.Reachable x T.root from
    h (T.depth v) v rfl
  intro d
  induction d with
  | zero =>
    intro x hx
    rw [(T.depth_eq_zero_iff).mp hx]
  | succ d ih =>
    intro x hx
    have hne : x ≠ T.root := fun h => by rw [h, T.depth_root] at hx; omega
    cases hp : T.parent x with
    | none => exact absurd (T.parent_eq_none_iff.mp hp) hne
    | some p =>
      have hdp : T.depth p = d := by have := T.depth_eq_succ_of_parent hp; omega
      have hadj : T.toSimpleGraph.Adj x p := Or.inl hp
      exact hadj.reachable.trans (ih p hdp)

omit [Fintype V] in
/-- The undirected graph `T.toSimpleGraph` is a tree in Mathlib's sense. -/
theorem toSimpleGraph_isTree (T : RootedTree V) : T.toSimpleGraph.IsTree := by
  have hconn : T.toSimpleGraph.Connected :=
    { preconnected := fun u v =>
        (T.reachable_root_toSimpleGraph u).trans (T.reachable_root_toSimpleGraph v).symm
      nonempty := ⟨T.root⟩ }
  refine ⟨hconn, ?_⟩
  intro v p hp
  have hlen : 3 ≤ p.length := hp.three_le_length
  have hsupp_ne : p.support.toFinset.Nonempty := ⟨v, by simp⟩
  obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image p.support.toFinset T.depth hsupp_ne
  have hm_supp : m ∈ p.support := List.mem_toFinset.mp hm_mem
  let q := p.rotate m hm_supp
  have hq_cyc : q.IsCycle := hp.rotate hm_supp
  have hq_len : 3 ≤ q.length := hq_cyc.three_le_length
  have hq_supp_sub : ∀ x ∈ q.support, T.depth x ≤ T.depth m := by
    intro x hx
    exact hm_max x (List.mem_toFinset.mpr ((SimpleGraph.Walk.mem_support_rotate_iff _ m hm_supp).mp hx))
  -- The first neighbor `a` and last neighbor `b` of `m` in `q` are distinct (since `q` is a cycle
  -- of length ≥ 3), and both have depth ≤ `depth m`, so both must equal `parent m`!
  cases hq : q with
  | nil => rw [hq] at hq_len; simp at hq_len
  | @cons _ a _ hma q₁ =>
    have ha_supp : a ∈ q.support := by rw [hq]; simp
    have hda : T.depth a ≤ T.depth m := hq_supp_sub a ha_supp
    have hma_par : T.parent m = some a := by
      rcases hma with h | h
      · exact h
      · have := T.depth_eq_succ_of_parent h; omega
    -- Now look at the last edge `(b, m)` of `q₁` (which is nonempty since `q.length ≥ 3`).
    cases hq₁ : q₁.reverse with
    | nil =>
      have : q₁.length = 0 := by
        have := congrArg SimpleGraph.Walk.length hq₁
        simpa using this
      rw [hq] at hq_len
      simp only [SimpleGraph.Walk.length_cons] at hq_len
      omega
    | @cons _ b _ hmb q₂ =>
      have hb_supp : b ∈ q.support := by
        have hb1 : b ∈ q₁.reverse.support := by rw [hq₁]; simp
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hb1
        rw [hq]; exact List.mem_cons_of_mem m hb1
      have hdb : T.depth b ≤ T.depth m := hq_supp_sub b hb_supp
      have hmb_par : T.parent m = some b := by
        rcases hmb with h | h
        · exact h
        · have := T.depth_eq_succ_of_parent h; omega
      have hab : a = b := Option.some.inj (hma_par.symm.trans hmb_par)
      -- Contradiction: `s(m, a)` appears as both the first and last edge of the trail `q`!
      have htr : q.IsTrail := hq_cyc.isTrail
      rw [hq, SimpleGraph.Walk.isTrail_cons] at htr
      have hlast_edge : s(m, b) ∈ q₁.edges := by
        have : s(m, b) ∈ q₁.reverse.edges := by rw [hq₁]; simp
        rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at this
        exact this
      rw [← hab] at hlast_edge
      exact htr.2 hlast_edge

/-! ## Prefixes and Appendices (`[Dyn2023, §3, Fact 3.1]`) -/

/-- `W` is a prefix of `T`: for every non-root `v ∈ W`, its parent also lies in `W`
(`[Dyn2023, §3]`). -/
def IsPrefix (T : RootedTree V) (W : Finset V) : Prop :=
  ∀ v ∈ W, ∀ p, T.parent v = some p → p ∈ W

omit [Fintype V] [DecidableEq V] in
lemma root_mem_of_isPrefix_nonempty (T : RootedTree V) {W : Finset V}
    (hpref : T.IsPrefix W) (hne : W.Nonempty) : T.root ∈ W := by
  obtain ⟨v, hv⟩ := hne
  suffices h : ∀ d : ℕ, ∀ x ∈ W, T.depth x = d → T.root ∈ W from h (T.depth v) v hv rfl
  intro d
  induction d with
  | zero => intro x hx hdx; rwa [(T.depth_eq_zero_iff).mp hdx] at hx
  | succ d ih =>
    intro x hx hdx
    have hne' : x ≠ T.root := fun h => by rw [h, T.depth_root] at hdx; omega
    cases hp : T.parent x with
    | none => exact absurd (T.parent_eq_none_iff.mp hp) hne'
    | some p =>
      exact ih p (hpref x hx p hp) (by have := T.depth_eq_succ_of_parent hp; omega)

omit [Fintype V] [DecidableEq V] in
lemma ancestor_mem_of_isPrefix (T : RootedTree V) {W : Finset V}
    (hpref : T.IsPrefix W) {a v : V} (hv : v ∈ W) (ha : T.Ancestor a v) : a ∈ W := by
  rcases ha with ⟨k, hk⟩
  induction k generalizing v with
  | zero => exact Option.some.inj hk ▸ hv
  | succ m ih =>
    rw [Function.iterate_succ_apply] at hk
    change T.step^[m] (T.parent v) = some a at hk
    cases hp : T.parent v with
    | none => rw [hp, T.step_iterate_none] at hk; cases hk
    | some p =>
      rw [hp] at hk
      exact ih (hpref v hv p hp) hk

/-- The appendices `App(W)` of a prefix `W`: nodes outside `W` whose parent belongs to `W`
(`[Dyn2023, §3]`). -/
def appendices (T : RootedTree V) (W : Finset V) : Finset V :=
  Finset.univ.filter fun t => t ∉ W ∧ ∃ p ∈ W, T.parent t = some p

lemma mem_appendices_iff (T : RootedTree V) {W : Finset V} {t : V} :
    t ∈ T.appendices W ↔ t ∉ W ∧ ∃ p ∈ W, T.parent t = some p := by
  simp [appendices]

/-- **Fact 3.1** (`[Dyn2023, §3]`): if `T` is a binary tree and `W` is a prefix of `T`, then
`|App(W)| ≤ |W| + 1`. -/
theorem card_appendices_le (T : RootedTree V) (hbin : T.IsBinary) {W : Finset V}
    (hpref : T.IsPrefix W) : (T.appendices W).card ≤ W.card + 1 := by
  by_cases hne : W.Nonempty
  · have hroot : T.root ∈ W := T.root_mem_of_isPrefix_nonempty hpref hne
    -- Every child of a node in `W` belongs either to `W \ {root}` or to `appendices W` (disjointly).
    have hdisj_ch : Set.PairwiseDisjoint (W : Set V) T.children := by
      intro p₁ _ p₂ _ hne'
      change Disjoint (T.children p₁) (T.children p₂)
      rw [Finset.disjoint_left]
      intro c hc₁ hc₂
      rw [mem_children_iff] at hc₁ hc₂
      exact hne' (Option.some.inj (hc₁.symm.trans hc₂))
    have hbi : W.biUnion T.children = (W.erase T.root) ∪ T.appendices W := by
      ext c
      simp only [Finset.mem_biUnion, mem_children_iff, Finset.mem_union, Finset.mem_erase,
        mem_appendices_iff]
      constructor
      · rintro ⟨p, hpW, hpc⟩
        by_cases hcW : c ∈ W
        · left
          refine ⟨fun hcr => ?_, hcW⟩
          rw [hcr, T.parent_root] at hpc
          cases hpc
        · exact Or.inr ⟨hcW, p, hpW, hpc⟩
      · rintro (⟨hcr, hcW⟩ | ⟨_, p, hpW, hpc⟩)
        · cases hp : T.parent c with
          | none => exact absurd (T.parent_eq_none_iff.mp hp) hcr
          | some p => exact ⟨p, hpref c hcW p hp, rfl⟩
        · exact ⟨p, hpW, hpc⟩
    have hdisj_u : Disjoint (W.erase T.root) (T.appendices W) := by
      rw [Finset.disjoint_left]
      intro c hc₁ hc₂
      exact ((T.mem_appendices_iff).mp hc₂).1 (Finset.mem_of_mem_erase hc₁)
    have hcard_eq : ∑ p ∈ W, (T.children p).card =
        (W.erase T.root).card + (T.appendices W).card := by
      rw [← Finset.card_biUnion hdisj_ch, hbi, Finset.card_union_of_disjoint hdisj_u]
    have hsum_le : ∑ p ∈ W, (T.children p).card ≤ ∑ _p ∈ W, 2 :=
      Finset.sum_le_sum fun p _ => hbin p
    simp only [Finset.sum_const, smul_eq_mul] at hsum_le
    have herase : (W.erase T.root).card + 1 = W.card :=
      Finset.card_erase_add_one hroot
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    have happ : T.appendices ∅ = ∅ := by
      ext t; simp [appendices]
    simp [happ]

/-! ## Lowest common ancestors and LCA-closures (`[Dyn2023, §3, Facts 3.2–3.3]`) -/

/-- The common ancestors of `u` and `v` in `T`. -/
noncomputable def commonAncestors (T : RootedTree V) (u v : V) : Finset V :=
  letI := Classical.decPred (fun a => T.Ancestor a u ∧ T.Ancestor a v)
  Finset.univ.filter fun a => T.Ancestor a u ∧ T.Ancestor a v

omit [DecidableEq V] in
lemma mem_commonAncestors_iff (T : RootedTree V) {u v a : V} :
    a ∈ T.commonAncestors u v ↔ T.Ancestor a u ∧ T.Ancestor a v := by
  classical
  simp [commonAncestors]

omit [DecidableEq V] in
lemma commonAncestors_nonempty (T : RootedTree V) (u v : V) :
    (T.commonAncestors u v).Nonempty :=
  ⟨T.root, (T.mem_commonAncestors_iff).mpr ⟨T.root_ancestor u, T.root_ancestor v⟩⟩

/-- The lowest common ancestor `lca(u, v)` of `u` and `v` in `T` (the deepest common ancestor). -/
noncomputable def lca (T : RootedTree V) (u v : V) : V :=
  Classical.choose (Finset.exists_max_image (T.commonAncestors u v) T.depth
    (T.commonAncestors_nonempty u v))

omit [DecidableEq V] in
lemma lca_spec (T : RootedTree V) (u v : V) :
    T.lca u v ∈ T.commonAncestors u v ∧
      ∀ a ∈ T.commonAncestors u v, T.depth a ≤ T.depth (T.lca u v) :=
  Classical.choose_spec (Finset.exists_max_image (T.commonAncestors u v) T.depth
    (T.commonAncestors_nonempty u v))

omit [DecidableEq V] in
lemma lca_ancestor_left (T : RootedTree V) (u v : V) : T.Ancestor (T.lca u v) u :=
  ((T.mem_commonAncestors_iff).mp (T.lca_spec u v).1).1

omit [DecidableEq V] in
lemma lca_ancestor_right (T : RootedTree V) (u v : V) : T.Ancestor (T.lca u v) v :=
  ((T.mem_commonAncestors_iff).mp (T.lca_spec u v).1).2

omit [DecidableEq V] in
lemma ancestor_lca_iff (T : RootedTree V) {a u v : V} :
    T.Ancestor a (T.lca u v) ↔ T.Ancestor a u ∧ T.Ancestor a v := by
  constructor
  · intro h
    exact ⟨T.ancestor_trans h (T.lca_ancestor_left u v),
      T.ancestor_trans h (T.lca_ancestor_right u v)⟩
  · rintro ⟨hau, hav⟩
    have hmem : a ∈ T.commonAncestors u v := (T.mem_commonAncestors_iff).mpr ⟨hau, hav⟩
    have hle : T.depth a ≤ T.depth (T.lca u v) := (T.lca_spec u v).2 a hmem
    rcases T.ancestor_total hau (T.lca_ancestor_left u v) with h | h
    · exact h
    · have hle' := T.depth_le_of_ancestor h
      have heq := T.eq_of_ancestor_of_depth_eq h (by omega)
      rw [heq]
      exact T.ancestor_refl _

omit [DecidableEq V] in
lemma lca_eq_iff (T : RootedTree V) {c u v : V} :
    T.lca u v = c ↔ (T.Ancestor c u ∧ T.Ancestor c v) ∧
      ∀ a, T.Ancestor a u → T.Ancestor a v → T.Ancestor a c := by
  constructor
  · rintro rfl
    exact ⟨⟨T.lca_ancestor_left u v, T.lca_ancestor_right u v⟩,
      fun a hau hav => (T.ancestor_lca_iff).mpr ⟨hau, hav⟩⟩
  · rintro ⟨⟨hcu, hcv⟩, hmax⟩
    exact T.ancestor_antisymm
      (hmax (T.lca u v) (T.lca_ancestor_left u v) (T.lca_ancestor_right u v))
      ((T.ancestor_lca_iff).mpr ⟨hcu, hcv⟩)

omit [DecidableEq V] in
lemma lca_comm (T : RootedTree V) (u v : V) : T.lca u v = T.lca v u := by
  rw [T.lca_eq_iff]
  exact ⟨⟨T.lca_ancestor_right v u, T.lca_ancestor_left v u⟩,
    fun a hau hav => (T.ancestor_lca_iff).mpr ⟨hav, hau⟩⟩

omit [DecidableEq V] in
@[simp]
lemma lca_self (T : RootedTree V) (u : V) : T.lca u u = u := by
  rw [T.lca_eq_iff]
  exact ⟨⟨T.ancestor_refl u, T.ancestor_refl u⟩, fun _ hau _ => hau⟩

/-- `X` is lca-closed in `T`: for all `s, t ∈ X`, `lca(s, t) ∈ X` (`[Dyn2023, §3]`). -/
def IsLcaClosed (T : RootedTree V) (X : Finset V) : Prop :=
  ∀ s ∈ X, ∀ t ∈ X, T.lca s t ∈ X

/-- The lca-closure of `A`: `{lca(s, t) | s, t ∈ A}` (`[Dyn2023, §3]`). -/
noncomputable def lcaClosure (T : RootedTree V) (A : Finset V) : Finset V :=
  (A ×ˢ A).image fun p => T.lca p.1 p.2

lemma mem_lcaClosure_iff (T : RootedTree V) {A : Finset V} {x : V} :
    x ∈ T.lcaClosure A ↔ ∃ s ∈ A, ∃ t ∈ A, T.lca s t = x := by
  simp only [lcaClosure, Finset.mem_image, Finset.mem_product, Prod.exists]
  exact ⟨fun ⟨a, b, ⟨ha, hb⟩, h⟩ => ⟨a, ha, b, hb, h⟩,
    fun ⟨a, ha, b, hb, h⟩ => ⟨a, b, ⟨ha, hb⟩, h⟩⟩

/-- **Fact 3.2** (`[Dyn2023, §3]`): for nonempty `A ⊆ V`, `|lcaClosure A| ≤ 2|A| - 1`. -/
theorem card_lcaClosure_le (T : RootedTree V) {A : Finset V} (hne : A.Nonempty) :
    (T.lcaClosure A).card ≤ 2 * A.card - 1 := by
  induction A using Finset.induction_on with
  | empty => exact absurd hne Finset.not_nonempty_empty
  | @insert x B hxB ih =>
    by_cases hB : B.Nonempty
    · -- Pick `a₀ ∈ B` maximizing `depth (lca x a)`.
      obtain ⟨a₀, ha₀, hmax⟩ := Finset.exists_max_image B (fun a => T.depth (T.lca x a)) hB
      let m := T.lca x a₀
      have hsub : T.lcaClosure (insert x B) ⊆ insert x (insert m (T.lcaClosure B)) := by
        intro z hz
        obtain ⟨s, hs, t, ht, rfl⟩ := (T.mem_lcaClosure_iff).mp hz
        -- Helper: for any `a ∈ B`, `lca x a ∈ insert m (lcaClosure B)`.
        have hlca_x : ∀ a ∈ B, T.lca x a ∈ insert m (T.lcaClosure B) := by
          intro a ha
          have hle : T.depth (T.lca x a) ≤ T.depth m := hmax a ha
          -- Both `lca x a` and `m = lca x a₀` are ancestors of `x`.
          rcases T.ancestor_total (T.lca_ancestor_left x a) (T.lca_ancestor_left x a₀) with h | h
          · by_cases heq : T.lca x a = m
            · exact Finset.mem_insert.mpr (Or.inl heq)
            · -- `lca x a` is a strict ancestor of `m`; show `lca x a = lca a₀ a ∈ lcaClosure B`.
              apply Finset.mem_insert_of_mem
              apply (T.mem_lcaClosure_iff).mpr
              refine ⟨a₀, ha₀, a, ha, ?_⟩
              -- Both `m` and `lca a₀ a` are ancestors of `a₀`.
              rcases T.ancestor_total (T.lca_ancestor_right x a₀) (T.lca_ancestor_left a₀ a) with
                hm_anc | ha0a_anc
              · -- `m` is an ancestor of `lca a₀ a`, hence of `a` (and `x`), so `m` is an ancestor
                -- of `lca x a`, forcing `lca x a = m`, contradiction.
                have hm_lca : T.Ancestor m (T.lca x a) :=
                  (T.ancestor_lca_iff).mpr ⟨T.lca_ancestor_left x a₀,
                    T.ancestor_trans hm_anc (T.lca_ancestor_right a₀ a)⟩
                exact absurd (T.ancestor_antisymm h hm_lca) heq
              · -- `lca a₀ a` is an ancestor of `m` (hence of `x`) and of `a`.
                rw [T.lca_eq_iff]
                refine ⟨⟨T.ancestor_trans h (T.lca_ancestor_right x a₀),
                  T.lca_ancestor_right x a⟩, fun w hwa₀ hwa => ?_⟩
                have hw_lca : T.Ancestor w (T.lca a₀ a) :=
                  (T.ancestor_lca_iff).mpr ⟨hwa₀, hwa⟩
                have hwx : T.Ancestor w x :=
                  T.ancestor_trans (T.ancestor_trans hw_lca ha0a_anc) (T.lca_ancestor_left x a₀)
                exact (T.ancestor_lca_iff).mpr ⟨hwx, hwa⟩
          · have hle' := T.depth_le_of_ancestor h
            have hle_m : T.depth (T.lca x a) ≤ T.depth (T.lca x a₀) := hle
            have heq := T.eq_of_ancestor_of_depth_eq h (by omega)
            exact Finset.mem_insert.mpr (Or.inl heq.symm)
        rcases Finset.mem_insert.mp hs with rfl | hsB <;>
          rcases Finset.mem_insert.mp ht with rfl | htB
        · simp
        · exact Finset.mem_insert_of_mem (hlca_x t htB)
        · rw [T.lca_comm]; exact Finset.mem_insert_of_mem (hlca_x s hsB)
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            ((T.mem_lcaClosure_iff).mpr ⟨s, hsB, t, htB, rfl⟩))
      have hcard := Finset.card_le_card hsub
      have h1 := Finset.card_insert_le x (insert m (T.lcaClosure B))
      have h2 := Finset.card_insert_le m (T.lcaClosure B)
      have hih := ih hB
      have hBpos : 1 ≤ B.card := Finset.card_pos.mpr hB
      rw [Finset.card_insert_of_notMem hxB]
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hB
      subst hB
      have hsing : T.lcaClosure {x} = {x} := by
        ext z; simp [mem_lcaClosure_iff, eq_comm]
      simp [hsing]

end Finite

end RootedTree

end MinorDecomp.Dyn
