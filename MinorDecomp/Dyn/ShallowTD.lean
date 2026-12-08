module

public import MinorDecomp.Dyn.AnnotatedTD
import MinorDecomp.Wram.FastArithHook

/-!
# Shallow Binary Tree Decompositions (`[BH98, Lemma 2.2]`)

This file formalizes **Lemma 2.2** of Hans L. Bodlaender and Torben Hagerup,
*"Parallel Algorithms with Optimal Speedup for Bounded Treewidth"*,
*SIAM Journal on Computing*, Vol. 27, No. 6 (1998), pp. 1725–1746 (Lemma 2.2, p. 1728):

> Given any rooted tree decomposition `D` of width `k'` on `m = |V(T)| ≥ 1` nodes for a graph
> `(G, VG)`, there exists a **binary** rooted tree decomposition `D'` of `(G, VG)` of width at
> most `3k' + 2`, height `O(log m)`, and size `O(m)` (specifically height `≤ 24 · log₂ m + 25`
> and size `≤ 14 · m`).

## Structure of the file
1. **Inductive binary bag trees (`BTree`)** and conversion `BTree.toRootedTD` to `RootedTD (Fin t.size)`
   with binary structure, width, height, and validity lemmas. (Also reusable in `[Dyn2023, §5]`.)
2. **Combinatorial 2/3-partition lemma (`partition_two_thirds`)**: splitting pieces of size `≤ M/2`
   into two parts each of size `≤ 2M/3`.
3. **Tree components, tree centroid (`exists_tree_centroid`), and tree median (`treeMedian`)**
   on a finite `RootedTree V`.
4. **Recursive 2-portal balanced decomposition (`buildShallow`)** and the main theorem
   `bh98_lemma_2_2`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open Classical
open RootedTD

/-! ## Section 1: Inductive Binary Bag Trees (`BTree`) and `toRootedTD` -/

section BTreeSection

/-- An explicit inductive binary tree whose nodes carry bags (`Finset ℕ`). -/
inductive BTree : Type
  | leaf (bag : Finset ℕ) : BTree
  | unary (bag : Finset ℕ) (c : BTree) : BTree
  | binary (bag : Finset ℕ) (l r : BTree) : BTree

namespace BTree

/-- Number of nodes in a `BTree`. -/
def size : BTree → ℕ
  | leaf _ => 1
  | unary _ c => 1 + c.size
  | binary _ l r => 1 + l.size + r.size

lemma size_pos : ∀ t : BTree, 0 < t.size
  | leaf _ => Nat.zero_lt_one
  | unary _ _ => by simp [size]
  | binary _ _ _ => by simp [size]

/-- Height of a `BTree` (counting nodes on the longest root-to-leaf path, matching `RootedTree.height`). -/
def height : BTree → ℕ
  | leaf _ => 1
  | unary _ c => 1 + c.height
  | binary _ l r => 1 + max l.height r.height

/-- Root bag of a `BTree`. -/
def rootBag : BTree → Finset ℕ
  | leaf B => B
  | unary B _ => B
  | binary B _ _ => B

/-- Union of all bags in a `BTree`. -/
def allVerts : BTree → Finset ℕ
  | leaf B => B
  | unary B c => B ∪ c.allVerts
  | binary B l r => B ∪ l.allVerts ∪ r.allVerts

lemma rootBag_subset_allVerts : ∀ t : BTree, t.rootBag ⊆ t.allVerts
  | leaf _ => Finset.Subset.refl _
  | unary _ _ => Finset.subset_union_left
  | binary _ _ _ => Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left

/-- Every bag of `t` satisfies predicate `P`. -/
def AllBags (P : Finset ℕ → Prop) : BTree → Prop
  | leaf B => P B
  | unary B c => P B ∧ c.AllBags P
  | binary B l r => P B ∧ l.AllBags P ∧ r.AllBags P

/-- Some bag of `t` satisfies predicate `P`. -/
def ExistsBag (P : Finset ℕ → Prop) : BTree → Prop
  | leaf B => P B
  | unary B c => P B ∨ c.ExistsBag P
  | binary B l r => P B ∨ l.ExistsBag P ∨ r.ExistsBag P

/-- Inductive running-intersection property for a `BTree`:
every vertex appearing in two subtrees or in a parent bag and a child subtree appears in the
intervening root bag(s). -/
def ConnectedBags : BTree → Prop
  | leaf _ => True
  | unary B c =>
      c.ConnectedBags ∧ (∀ v, v ∈ B → v ∈ c.allVerts → v ∈ c.rootBag)
  | binary B l r =>
      l.ConnectedBags ∧ r.ConnectedBags ∧
      (∀ v, v ∈ B → v ∈ l.allVerts → v ∈ l.rootBag) ∧
      (∀ v, v ∈ B → v ∈ r.allVerts → v ∈ r.rootBag) ∧
      (∀ v, v ∈ l.allVerts → v ∈ r.allVerts → v ∈ B)

/-- Bag at index `i : Fin t.size` (preorder indexing: `0` is the root). -/
def bagAt : (t : BTree) → Fin t.size → Finset ℕ
  | leaf B, _ => B
  | unary B c, i =>
      if h0 : i.1 = 0 then B
      else c.bagAt ⟨i.1 - 1, by have := i.2; simp only [size] at this; omega⟩
  | binary B l r, i =>
      if h0 : i.1 = 0 then B
      else if hl : i.1 - 1 < l.size then l.bagAt ⟨i.1 - 1, hl⟩
      else r.bagAt ⟨i.1 - 1 - l.size, by have := i.2; simp only [size] at this; omega⟩

/-- Parent map on `Fin t.size` (`0` is the root with parent `none`). -/
def parentAt : (t : BTree) → Fin t.size → Option (Fin t.size)
  | leaf _, _ => none
  | unary _ c, i =>
      if h0 : i.1 = 0 then none
      else match c.parentAt ⟨i.1 - 1, by have := i.2; simp only [size] at this; omega⟩ with
      | none => some ⟨0, by simp [size]⟩
      | some p => some ⟨p.1 + 1, by have := p.2; simp only [size]; omega⟩
  | binary _ l r, i =>
      if h0 : i.1 = 0 then none
      else if hl : i.1 - 1 < l.size then
        match l.parentAt ⟨i.1 - 1, hl⟩ with
        | none => some ⟨0, by simp only [size]; omega⟩
        | some p => some ⟨p.1 + 1, by have := p.2; simp only [size]; omega⟩
      else
        match r.parentAt ⟨i.1 - 1 - l.size, by have := i.2; simp only [size] at this; omega⟩ with
        | none => some ⟨0, by simp only [size]; omega⟩
        | some p => some ⟨p.1 + 1 + l.size, by have := p.2; simp only [size]; omega⟩

lemma bagAt_zero : ∀ t : BTree, t.bagAt ⟨0, t.size_pos⟩ = t.rootBag
  | leaf _ => rfl
  | unary _ _ => rfl
  | binary _ _ _ => rfl

lemma parentAt_zero : ∀ t : BTree, t.parentAt ⟨0, t.size_pos⟩ = none
  | leaf _ => rfl
  | unary _ _ => rfl
  | binary _ _ _ => rfl

lemma parentAt_lt : ∀ (t : BTree) (i p : Fin t.size), t.parentAt i = some p → p.1 < i.1
  | leaf _, _, _, h => by simp [parentAt] at h
  | unary _ c, i, p, h => by
      simp only [parentAt] at h
      by_cases h0 : i.1 = 0
      · simp [h0] at h
      · simp only [h0, ↓reduceDIte] at h
        cases hp : c.parentAt ⟨i.1 - 1, by have := i.2; simp only [size] at this; omega⟩ with
        | none => rw [hp] at h; have := Option.some.inj h; subst this; dsimp only; omega
        | some q =>
          rw [hp] at h; have := Option.some.inj h; subst this
          have hlt := parentAt_lt c ⟨i.1 - 1, by have := i.2; simp only [size] at this; omega⟩ q hp
          dsimp only at hlt ⊢; omega
  | binary _ l r, i, p, h => by
      simp only [parentAt] at h
      by_cases h0 : i.1 = 0
      · simp [h0] at h
      · simp only [h0, ↓reduceDIte] at h
        by_cases hl : i.1 - 1 < l.size
        · simp only [hl, ↓reduceDIte] at h
          cases hp : l.parentAt ⟨i.1 - 1, hl⟩ with
          | none => rw [hp] at h; have := Option.some.inj h; subst this; dsimp only; omega
          | some q =>
            rw [hp] at h; have := Option.some.inj h; subst this
            have hlt := parentAt_lt l ⟨i.1 - 1, hl⟩ q hp
            dsimp only at hlt ⊢; omega
        · simp only [hl, ↓reduceDIte] at h
          cases hp : r.parentAt ⟨i.1 - 1 - l.size, by have := i.2; simp only [size] at this; omega⟩ with
          | none => rw [hp] at h; have := Option.some.inj h; subst this; dsimp only; omega
          | some q =>
            rw [hp] at h; have := Option.some.inj h; subst this
            have hlt := parentAt_lt r ⟨i.1 - 1 - l.size, by have := i.2; simp only [size] at this; omega⟩ q hp
            dsimp only at hlt ⊢; omega

lemma parentAt_eq_none_iff : ∀ (t : BTree) (i : Fin t.size), t.parentAt i = none ↔ i.1 = 0
  | leaf _, i => by have := i.2; simp only [size] at this; simp [parentAt]; omega
  | unary _ c, i => by
      simp only [parentAt]
      split_ifs with h0
      · simp [h0]
      · cases c.parentAt ⟨i.1 - 1, _⟩ <;> simp [h0]
  | binary _ l r, i => by
      simp only [parentAt]
      split_ifs with h0 hl
      · simp [h0]
      · cases l.parentAt ⟨i.1 - 1, hl⟩ <;> simp [h0]
      · cases r.parentAt ⟨i.1 - 1 - l.size, _⟩ <;> simp [h0]

/-- Rooted tree associated with `t : BTree`. -/
def toRootedTree (t : BTree) : RootedTree (Fin t.size) where
  root := ⟨0, t.size_pos⟩
  parent := t.parentAt
  parent_root := t.parentAt_zero
  reaches_root := by
    intro i
    suffices h : ∀ n : ℕ, ∀ j : Fin t.size, j.1 ≤ n →
        ∃ k, (parentStep t.parentAt)^[k] (some j) = some ⟨0, t.size_pos⟩ from
      h i.1 i le_rfl
    intro n
    induction n with
    | zero =>
      intro j hj
      exact ⟨0, congrArg some (Fin.ext (Nat.le_zero.mp hj))⟩
    | succ n ih =>
      intro j hj
      by_cases h0 : j.1 = 0
      · exact ⟨0, congrArg some (Fin.ext h0)⟩
      · cases hp : t.parentAt j with
        | none => exact absurd ((t.parentAt_eq_none_iff j).mp hp) h0
        | some p =>
          have hlt := t.parentAt_lt j p hp
          obtain ⟨k, hk⟩ := ih p (by omega)
          refine ⟨k + 1, ?_⟩
          rw [Function.iterate_succ_apply]
          change (parentStep t.parentAt)^[k] (t.parentAt j) = _
          rw [hp]; exact hk

/-- Rooted tree decomposition associated with `t : BTree`. -/
def toRootedTD (t : BTree) : RootedTD (Fin t.size) where
  tree := t.toRootedTree
  bag := t.bagAt

lemma toRootedTree_isBinary : ∀ t : BTree, t.toRootedTree.IsBinary
  | leaf _ => by
      intro u
      have h0 : (leaf _).toRootedTree.children u = ∅ := by
        ext v; simp [RootedTree.mem_children_iff, toRootedTree, parentAt]
      rw [h0]; simp
  | unary B c => by
      intro u
      by_cases hu0 : u.1 = 0
      · have hsub : (unary B c).toRootedTree.children u ⊆ {⟨1, by have := c.size_pos; simp [size]; omega⟩} := by
          intro v hv
          have hp := ((unary B c).toRootedTree.mem_children_iff).mp hv
          dsimp only [toRootedTree, parentAt] at hp
          by_cases hv0 : v.1 = 0
          · simp [hv0] at hp
          · simp only [hv0, ↓reduceDIte] at hp
            cases hpc : c.parentAt ⟨v.1 - 1, by have := v.2; simp only [size] at this; omega⟩ with
            | none =>
              have hv1 : v.1 - 1 = 0 := (c.parentAt_eq_none_iff _).mp hpc
              exact Finset.mem_singleton.mpr (Fin.ext (by dsimp only; omega))
            | some q =>
              rw [hpc] at hp; have := congrArg Fin.val (Option.some.inj hp); dsimp only at this; omega
        exact le_trans (Finset.card_le_card hsub) (by simp)
      · let u' : Fin c.size := ⟨u.1 - 1, by have := u.2; simp only [size] at this; omega⟩
        have hinj : ∀ v ∈ (unary B c).toRootedTree.children u,
            ∃ w ∈ c.toRootedTree.children u', v.1 = w.1 + 1 := by
          intro v hv
          have hp := ((unary B c).toRootedTree.mem_children_iff).mp hv
          dsimp only [toRootedTree, parentAt] at hp
          by_cases hv0 : v.1 = 0
          · simp [hv0] at hp
          · simp only [hv0, ↓reduceDIte] at hp
            cases hpc : c.parentAt ⟨v.1 - 1, by have := v.2; simp only [size] at this; omega⟩ with
            | none => rw [hpc] at hp; have := congrArg Fin.val (Option.some.inj hp); dsimp only at this; omega
            | some q =>
              rw [hpc] at hp; have hqu : q.1 + 1 = u.1 := congrArg Fin.val (Option.some.inj hp)
              have hq_eq : q = u' := Fin.ext (by dsimp only [u']; omega)
              refine ⟨⟨v.1 - 1, by have := v.2; simp only [size] at this; omega⟩, ?_, by dsimp only; omega⟩
              exact (c.toRootedTree.mem_children_iff).mpr (hq_eq ▸ hpc)
        have hsub : (unary B c).toRootedTree.children u ⊆
            (c.toRootedTree.children u').image (fun w => ⟨w.1 + 1, by have := w.2; simp [size]; omega⟩) := by
          intro v hv
          obtain ⟨w, hw, hvw⟩ := hinj v hv
          exact Finset.mem_image.mpr ⟨w, hw, Fin.ext hvw.symm⟩
        exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (toRootedTree_isBinary c u'))
  | binary B l r => by
      intro u
      by_cases hu0 : u.1 = 0
      · have hsub : (binary B l r).toRootedTree.children u ⊆
            {⟨1, by have := l.size_pos; simp [size]; omega⟩,
             ⟨1 + l.size, by have := r.size_pos; simp [size]; omega⟩} := by
          intro v hv
          have hp := ((binary B l r).toRootedTree.mem_children_iff).mp hv
          dsimp only [toRootedTree, parentAt] at hp
          by_cases hv0 : v.1 = 0
          · simp [hv0] at hp
          · simp only [hv0, ↓reduceDIte] at hp
            by_cases hvl : v.1 - 1 < l.size
            · simp only [hvl, ↓reduceDIte] at hp
              cases hpl : l.parentAt ⟨v.1 - 1, hvl⟩ with
              | none =>
                have := (l.parentAt_eq_none_iff _).mp hpl; dsimp only at this
                have hv1 : v = ⟨1, by have := l.size_pos; simp [size]; omega⟩ := Fin.ext (by dsimp only; omega)
                exact hv1 ▸ Finset.mem_insert_self _ _
              | some q => rw [hpl] at hp; have := congrArg Fin.val (Option.some.inj hp); dsimp only at this; omega
            · simp only [hvl, ↓reduceDIte] at hp
              cases hpr : r.parentAt ⟨v.1 - 1 - l.size, by have := v.2; simp only [size] at this; omega⟩ with
              | none =>
                have := (r.parentAt_eq_none_iff _).mp hpr; dsimp only at this
                exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Fin.ext (by dsimp only; omega)))
              | some q => rw [hpr] at hp; have := congrArg Fin.val (Option.some.inj hp); dsimp only at this; omega
        exact le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
      · by_cases hul : u.1 - 1 < l.size
        · let u' : Fin l.size := ⟨u.1 - 1, hul⟩
          have hsub : (binary B l r).toRootedTree.children u ⊆
              (l.toRootedTree.children u').image (fun w => ⟨w.1 + 1, by have := w.2; simp [size]; omega⟩) := by
            intro v hv
            have hp := ((binary B l r).toRootedTree.mem_children_iff).mp hv
            dsimp only [toRootedTree, parentAt] at hp
            by_cases hv0 : v.1 = 0
            · simp [hv0] at hp
            · simp only [hv0, ↓reduceDIte] at hp
              by_cases hvl : v.1 - 1 < l.size
              · simp only [hvl, ↓reduceDIte] at hp
                cases hpl : l.parentAt ⟨v.1 - 1, hvl⟩ with
                | none => rw [hpl] at hp; have := congrArg Fin.val (Option.some.inj hp); dsimp only at this; omega
                | some q =>
                  rw [hpl] at hp; have hqu := congrArg Fin.val (Option.some.inj hp); dsimp only at hqu
                  have hq_eq : q = u' := Fin.ext (by dsimp only [u']; omega)
                  exact Finset.mem_image.mpr ⟨⟨v.1 - 1, hvl⟩,
                    (l.toRootedTree.mem_children_iff).mpr (hq_eq ▸ hpl), Fin.ext (by dsimp only; omega)⟩
              · simp only [hvl, ↓reduceDIte] at hp
                cases hpr : r.parentAt ⟨v.1 - 1 - l.size, by have := v.2; simp only [size] at this; omega⟩ with
                | none => rw [hpr] at hp; have := congrArg Fin.val (Option.some.inj hp); dsimp only at this; omega
                | some q => rw [hpr] at hp; have := congrArg Fin.val (Option.some.inj hp); dsimp only at this; omega
          exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (toRootedTree_isBinary l u'))
        · let u' : Fin r.size := ⟨u.1 - 1 - l.size, by have := u.2; simp only [size] at this; omega⟩
          have hsub : (binary B l r).toRootedTree.children u ⊆
              (r.toRootedTree.children u').image (fun w => ⟨w.1 + 1 + l.size, by have := w.2; simp [size]; omega⟩) := by
            intro v hv
            have hp := ((binary B l r).toRootedTree.mem_children_iff).mp hv
            dsimp only [toRootedTree, parentAt] at hp
            by_cases hv0 : v.1 = 0
            · simp [hv0] at hp
            · simp only [hv0, ↓reduceDIte] at hp
              by_cases hvl : v.1 - 1 < l.size
              · simp only [hvl, ↓reduceDIte] at hp
                cases hpl : l.parentAt ⟨v.1 - 1, hvl⟩ with
                | none => rw [hpl] at hp; have := congrArg Fin.val (Option.some.inj hp); dsimp only at this; omega
                | some q =>
                  rw [hpl] at hp; have hq := congrArg Fin.val (Option.some.inj hp); have hq2 := q.2; dsimp only at hq; omega
              · simp only [hvl, ↓reduceDIte] at hp
                cases hpr : r.parentAt ⟨v.1 - 1 - l.size, by have := v.2; simp only [size] at this; omega⟩ with
                | none => rw [hpr] at hp; have := congrArg Fin.val (Option.some.inj hp); dsimp only at this; omega
                | some q =>
                  rw [hpr] at hp; have hqu := congrArg Fin.val (Option.some.inj hp); dsimp only at hqu
                  have hq_eq : q = u' := Fin.ext (by dsimp only [u']; omega)
                  exact Finset.mem_image.mpr ⟨⟨v.1 - 1 - l.size, by have := v.2; simp only [size] at this; omega⟩,
                    (r.toRootedTree.mem_children_iff).mpr (hq_eq ▸ hpr), Fin.ext (by dsimp only; omega)⟩
          exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (toRootedTree_isBinary r u'))

lemma depth_lt_height : ∀ (t : BTree) (i : Fin t.size), t.toRootedTree.depth i < t.height
  | leaf _, i => by
      have hi : i = (leaf _).toRootedTree.root := Fin.ext (by have := i.2; dsimp only [toRootedTree, size] at *; omega)
      rw [hi, RootedTree.depth_root]; simp [height]
  | unary B c, i => by
      by_cases hi0 : i.1 = 0
      · have hi : i = (unary B c).toRootedTree.root := Fin.ext hi0
        rw [hi, RootedTree.depth_root]; simp [height]
      · -- Climb one step in `c` by induction on `c.toRootedTree.depth`!
        suffices hdep : ∀ (j : Fin c.size),
            (unary B c).toRootedTree.depth ⟨j.1 + 1, by have := j.2; simp [size]; omega⟩ =
              c.toRootedTree.depth j + 1 by
          let j : Fin c.size := ⟨i.1 - 1, by have := i.2; simp [size] at this; omega⟩
          have hij : i = ⟨j.1 + 1, by have := j.2; simp [size]; omega⟩ := Fin.ext (by dsimp only [j]; omega)
          rw [hij, hdep j]
          have := depth_lt_height c j; simp [height]; omega
        intro j
        suffices h : ∀ d : ℕ, ∀ w : Fin c.size, c.toRootedTree.depth w = d →
            (unary B c).toRootedTree.depth ⟨w.1 + 1, by have := w.2; simp [size]; omega⟩ = d + 1 from
          h (c.toRootedTree.depth j) j rfl
        intro d
        induction d with
        | zero =>
          intro w hw
          have hw0 : w.1 = 0 := congrArg Fin.val ((c.toRootedTree.depth_eq_zero_iff).mp hw)
          have hpar : (unary B c).toRootedTree.parent ⟨w.1 + 1, by have := w.2; simp [size]; omega⟩ =
              some (unary B c).toRootedTree.root := by
            dsimp only [toRootedTree, parentAt]
            have : w.1 + 1 ≠ 0 := by omega
            simp only [this, ↓reduceDIte]
            have hpw : c.parentAt ⟨w.1 + 1 - 1, by have := w.2; omega⟩ = none := by
              have : (⟨w.1 + 1 - 1, by have := w.2; omega⟩ : Fin c.size) = ⟨0, c.size_pos⟩ :=
                Fin.ext (by dsimp only; omega)
              rw [this]; exact c.parentAt_zero
            rw [hpw]
          rw [(unary B c).toRootedTree.depth_eq_succ_of_parent hpar, RootedTree.depth_root]
        | succ d ih =>
          intro w hw
          cases hpw : c.parentAt w with
          | none =>
            have hw0 := (c.parentAt_eq_none_iff w).mp hpw
            have : w = c.toRootedTree.root := Fin.ext hw0
            rw [this, RootedTree.depth_root] at hw; omega
          | some q =>
            have hpar : (unary B c).toRootedTree.parent ⟨w.1 + 1, by have := w.2; simp [size]; omega⟩ =
                some ⟨q.1 + 1, by have := q.2; simp [size]; omega⟩ := by
              dsimp only [toRootedTree, parentAt]
              have : w.1 + 1 ≠ 0 := by omega
              simp only [this, ↓reduceDIte]
              have hweq : (⟨w.1 + 1 - 1, by have := w.2; omega⟩ : Fin c.size) = w := Fin.ext (by dsimp only; omega)
              rw [hweq, hpw]
            have hdq := c.toRootedTree.depth_eq_succ_of_parent hpw
            rw [(unary B c).toRootedTree.depth_eq_succ_of_parent hpar, ih q (by omega)]
  | binary B l r, i => by
      by_cases hi0 : i.1 = 0
      · have hi : i = (binary B l r).toRootedTree.root := Fin.ext hi0
        rw [hi, RootedTree.depth_root]; simp [height]
      · by_cases hil : i.1 - 1 < l.size
        · suffices hdep : ∀ d : ℕ, ∀ w : Fin l.size, l.toRootedTree.depth w = d →
              (binary B l r).toRootedTree.depth ⟨w.1 + 1, by have := w.2; simp [size]; omega⟩ = d + 1 by
            let j : Fin l.size := ⟨i.1 - 1, hil⟩
            have hij : i = ⟨j.1 + 1, by have := j.2; simp [size]; omega⟩ := Fin.ext (by dsimp only [j]; omega)
            rw [hij, hdep (l.toRootedTree.depth j) j rfl]
            have := depth_lt_height l j; simp [height]; omega
          intro d
          induction d with
          | zero =>
            intro w hw
            have hw0 : w.1 = 0 := congrArg Fin.val ((l.toRootedTree.depth_eq_zero_iff).mp hw)
            have hpar : (binary B l r).toRootedTree.parent ⟨w.1 + 1, by have := w.2; simp [size]; omega⟩ =
                some (binary B l r).toRootedTree.root := by
              dsimp only [toRootedTree, parentAt]
              have h1 : w.1 + 1 ≠ 0 := by omega
              have h2 : w.1 + 1 - 1 < l.size := by have := w.2; omega
              simp only [h1, h2, ↓reduceDIte]
              have hweq : (⟨w.1 + 1 - 1, h2⟩ : Fin l.size) = ⟨0, l.size_pos⟩ := Fin.ext (by dsimp only; omega)
              rw [hweq, l.parentAt_zero]
            rw [(binary B l r).toRootedTree.depth_eq_succ_of_parent hpar, RootedTree.depth_root]
          | succ d ih =>
            intro w hw
            cases hpw : l.parentAt w with
            | none =>
              have : w = l.toRootedTree.root := Fin.ext ((l.parentAt_eq_none_iff w).mp hpw)
              rw [this, RootedTree.depth_root] at hw; omega
            | some q =>
              have hpar : (binary B l r).toRootedTree.parent ⟨w.1 + 1, by have := w.2; simp [size]; omega⟩ =
                  some ⟨q.1 + 1, by have := q.2; simp [size]; omega⟩ := by
                dsimp only [toRootedTree, parentAt]
                have h1 : w.1 + 1 ≠ 0 := by omega
                have h2 : w.1 + 1 - 1 < l.size := by have := w.2; omega
                simp only [h1, h2, ↓reduceDIte]
                have hweq : (⟨w.1 + 1 - 1, h2⟩ : Fin l.size) = w := Fin.ext (by dsimp only; omega)
                rw [hweq, hpw]
              have hdq := l.toRootedTree.depth_eq_succ_of_parent hpw
              rw [(binary B l r).toRootedTree.depth_eq_succ_of_parent hpar, ih q (by omega)]
        · suffices hdep : ∀ d : ℕ, ∀ w : Fin r.size, r.toRootedTree.depth w = d →
              (binary B l r).toRootedTree.depth ⟨w.1 + 1 + l.size, by have := w.2; simp [size]; omega⟩ = d + 1 by
            let j : Fin r.size := ⟨i.1 - 1 - l.size, by have := i.2; simp [size] at this; omega⟩
            have hij : i = ⟨j.1 + 1 + l.size, by have := j.2; simp [size]; omega⟩ := Fin.ext (by dsimp only [j]; omega)
            rw [hij, hdep (r.toRootedTree.depth j) j rfl]
            have := depth_lt_height r j; simp [height]; omega
          intro d
          induction d with
          | zero =>
            intro w hw
            have hw0 : w.1 = 0 := congrArg Fin.val ((r.toRootedTree.depth_eq_zero_iff).mp hw)
            have hpar : (binary B l r).toRootedTree.parent ⟨w.1 + 1 + l.size, by have := w.2; simp [size]; omega⟩ =
                some (binary B l r).toRootedTree.root := by
              dsimp only [toRootedTree, parentAt]
              have h1 : w.1 + 1 + l.size ≠ 0 := by omega
              have h2 : ¬ (w.1 + 1 + l.size - 1 < l.size) := by omega
              simp only [h1, h2, ↓reduceDIte]
              have hweq : (⟨w.1 + 1 + l.size - 1 - l.size, by have := w.2; omega⟩ : Fin r.size) = ⟨0, r.size_pos⟩ :=
                Fin.ext (by dsimp only; omega)
              rw [hweq, r.parentAt_zero]
            rw [(binary B l r).toRootedTree.depth_eq_succ_of_parent hpar, RootedTree.depth_root]
          | succ d ih =>
            intro w hw
            cases hpw : r.parentAt w with
            | none =>
              have : w = r.toRootedTree.root := Fin.ext ((r.parentAt_eq_none_iff w).mp hpw)
              rw [this, RootedTree.depth_root] at hw; omega
            | some q =>
              have hpar : (binary B l r).toRootedTree.parent ⟨w.1 + 1 + l.size, by have := w.2; simp [size]; omega⟩ =
                  some ⟨q.1 + 1 + l.size, by have := q.2; simp [size]; omega⟩ := by
                dsimp only [toRootedTree, parentAt]
                have h1 : w.1 + 1 + l.size ≠ 0 := by omega
                have h2 : ¬ (w.1 + 1 + l.size - 1 < l.size) := by omega
                simp only [h1, h2, ↓reduceDIte]
                have hweq : (⟨w.1 + 1 + l.size - 1 - l.size, by have := w.2; omega⟩ : Fin r.size) = w := Fin.ext (by dsimp only; omega)
                rw [hweq, hpw]
              have hdq := r.toRootedTree.depth_eq_succ_of_parent hpw
              rw [(binary B l r).toRootedTree.depth_eq_succ_of_parent hpar, ih q (by omega)]

/-- The height of `t.toRootedTree` at its root is at most `t.height`. -/
lemma toRootedTree_height_le (t : BTree) :
    t.toRootedTree.height t.toRootedTree.root ≤ t.height := by
  -- Use `height_eq_succ_max_depth_diff` or induction on `height` via `depth_lt_height`!
  suffices h : ∀ (u : Fin t.size), t.toRootedTree.height u + t.toRootedTree.depth u ≤ t.height by
    have := h t.toRootedTree.root
    rw [RootedTree.depth_root] at this; omega
  intro u
  suffices h2 : ∀ k : ℕ, ∀ w : Fin t.size, t.toRootedTree.height w ≤ k →
      t.toRootedTree.height w + t.toRootedTree.depth w ≤ t.height from
    h2 (t.toRootedTree.height u) u le_rfl
  intro k
  induction k with
  | zero => intro w hw; have := t.toRootedTree.one_le_height w; omega
  | succ k ih =>
    intro w hw
    by_cases hch : (t.toRootedTree.children w).Nonempty
    · rw [t.toRootedTree.height_eq_succ_sup_children hch] at hw ⊢
      have hsup : (t.toRootedTree.children w).sup t.toRootedTree.height + (t.toRootedTree.depth w + 1) ≤ t.height := by
        obtain ⟨c, hc, hmax⟩ := Finset.exists_mem_eq_sup (t.toRootedTree.children w) hch t.toRootedTree.height
        rw [hmax]
        have hpc := (t.toRootedTree.mem_children_iff).mp hc
        have hd := t.toRootedTree.depth_eq_succ_of_parent hpc
        have hcle : t.toRootedTree.height c ≤ k := by
          have : t.toRootedTree.height c ≤ (t.toRootedTree.children w).sup t.toRootedTree.height :=
            Finset.le_sup (f := t.toRootedTree.height) hc
          omega
        have := ih c hcle
        omega
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hch
      rw [t.toRootedTree.height_leaf hch]
      have := depth_lt_height t w; omega

lemma allBags_bagAt {P : Finset ℕ → Prop} : ∀ (t : BTree), t.AllBags P → ∀ i : Fin t.size, P (t.bagAt i)
  | leaf B, h, _ => h
  | unary B c, ⟨hB, hc⟩, i => by
      dsimp only [bagAt]; split_ifs
      · exact hB
      · exact allBags_bagAt c hc _
  | binary B l r, ⟨hB, hl, hr⟩, i => by
      dsimp only [bagAt]; split_ifs
      · exact hB
      · exact allBags_bagAt l hl _
      · exact allBags_bagAt r hr _

lemma existsBag_iff {P : Finset ℕ → Prop} :
    ∀ (t : BTree), t.ExistsBag P ↔ ∃ i : Fin t.size, P (t.bagAt i)
  | leaf B => ⟨fun h => ⟨⟨0, Nat.zero_lt_one⟩, h⟩, fun ⟨_, h⟩ => h⟩
  | unary B c => by
      simp only [ExistsBag, existsBag_iff c]
      constructor
      · rintro (hB | ⟨j, hj⟩)
        · exact ⟨⟨0, by simp [size]⟩, hB⟩
        · refine ⟨⟨j.1 + 1, by have := j.2; simp [size]; omega⟩, ?_⟩
          dsimp only [bagAt]; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte]
          exact hj
      · rintro ⟨i, hi⟩
        dsimp only [bagAt] at hi
        split_ifs at hi with h0
        · exact Or.inl hi
        · exact Or.inr ⟨⟨i.1 - 1, _⟩, hi⟩
  | binary B l r => by
      simp only [ExistsBag, existsBag_iff l, existsBag_iff r]
      constructor
      · rintro (hB | ⟨j, hj⟩ | ⟨j, hj⟩)
        · exact ⟨⟨0, by simp [size]⟩, hB⟩
        · refine ⟨⟨j.1 + 1, by have := j.2; simp [size]; omega⟩, ?_⟩
          dsimp only [bagAt]
          have h1 : j.1 + 1 ≠ 0 := by omega
          have h2 : j.1 + 1 - 1 < l.size := by have := j.2; omega
          simp only [h1, h2, ↓reduceDIte]; exact hj
        · refine ⟨⟨j.1 + 1 + l.size, by have := j.2; simp [size]; omega⟩, ?_⟩
          dsimp only [bagAt]
          have h1 : j.1 + 1 + l.size ≠ 0 := by omega
          have h2 : ¬ (j.1 + 1 + l.size - 1 < l.size) := by omega
          simp only [h1, h2, ↓reduceDIte]
          have hjeq : (⟨j.1 + 1 + l.size - 1 - l.size, by have := j.2; omega⟩ : Fin r.size) = j := Fin.ext (by dsimp only; omega)
          rwa [hjeq]
      · rintro ⟨i, hi⟩
        dsimp only [bagAt] at hi
        split_ifs at hi with h0 hl
        · exact Or.inl hi
        · exact Or.inr (Or.inl ⟨⟨i.1 - 1, hl⟩, hi⟩)
        · exact Or.inr (Or.inr ⟨⟨i.1 - 1 - l.size, _⟩, hi⟩)

lemma mem_allVerts_iff : ∀ (t : BTree) (v : ℕ), v ∈ t.allVerts ↔ ∃ i : Fin t.size, v ∈ t.bagAt i := by
  intro t v
  have h : v ∈ t.allVerts ↔ t.ExistsBag (fun B => v ∈ B) := by
    induction t with
    | leaf B => rfl
    | unary B c ih => simp [allVerts, ExistsBag, ih]
    | binary B l r ihl ihr => simp [allVerts, ExistsBag, ihl, ihr, or_assoc]
  exact h.trans (existsBag_iff t)

/-- Connectedness of bags containing `v` in `t.toRootedTree` from `t.ConnectedBags`. -/
lemma connectedBags_toRootedTree : ∀ (t : BTree), t.ConnectedBags →
    ∀ v ∈ t.allVerts, (t.toRootedTree.toSimpleGraph.induce {i : Fin t.size | v ∈ t.bagAt i}).Connected
  | leaf B, _, v, hv => by
      refine { preconnected := fun ⟨a, ha⟩ ⟨b, hb⟩ => ?_, nonempty := ⟨⟨⟨0, Nat.zero_lt_one⟩, hv⟩⟩ }
      have hab : a = b := Fin.ext (by have := a.2; have := b.2; simp [size] at *; omega)
      subst hab; exact SimpleGraph.Reachable.refl _
  | unary B c, ⟨hc, hBc⟩, v, hv => by
      let emb : Fin c.size → Fin (unary B c).size := fun j => ⟨j.1 + 1, by have := j.2; simp [size]; omega⟩
      have hemb_bag : ∀ j : Fin c.size, (unary B c).bagAt (emb j) = c.bagAt j := fun j => by
        dsimp only [bagAt, emb]; simp
      have hemb_adj : ∀ a b : Fin c.size, c.toRootedTree.toSimpleGraph.Adj a b →
          (unary B c).toRootedTree.toSimpleGraph.Adj (emb a) (emb b) := by
        intro a b hab
        rcases hab with h1 | h2
        · change c.parentAt a = some b at h1
          left; dsimp only [toRootedTree, parentAt, emb]; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte]
          have haeq : (⟨a.1 + 1 - 1, by have := a.2; omega⟩ : Fin c.size) = a := Fin.ext (by dsimp only; omega)
          rw [haeq, h1]
        · change c.parentAt b = some a at h2
          right; dsimp only [toRootedTree, parentAt, emb]; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte]
          have hbeq : (⟨b.1 + 1 - 1, by have := b.2; omega⟩ : Fin c.size) = b := Fin.ext (by dsimp only; omega)
          rw [hbeq, h2]
      have hroot_adj : (unary B c).toRootedTree.toSimpleGraph.Adj ⟨0, by simp [size]⟩ (emb ⟨0, c.size_pos⟩) := by
        right; dsimp only [toRootedTree, parentAt, emb]; simp [c.parentAt_zero]
      have hreach_emb : ∀ (a b : Fin c.size) (ha : v ∈ c.bagAt a) (hb : v ∈ c.bagAt b),
          (c.toRootedTree.toSimpleGraph.induce {j | v ∈ c.bagAt j}).Reachable ⟨a, ha⟩ ⟨b, hb⟩ →
          ((unary B c).toRootedTree.toSimpleGraph.induce {i | v ∈ (unary B c).bagAt i}).Reachable
            ⟨emb a, by show v ∈ (unary B c).bagAt (emb a); rw [hemb_bag]; exact ha⟩
            ⟨emb b, by show v ∈ (unary B c).bagAt (emb b); rw [hemb_bag]; exact hb⟩ := by
        intro a b ha hb ⟨w⟩
        let hom : (c.toRootedTree.toSimpleGraph.induce {j | v ∈ c.bagAt j}) →g
            ((unary B c).toRootedTree.toSimpleGraph.induce {i | v ∈ (unary B c).bagAt i}) :=
          { toFun := fun x => ⟨emb x.1, by show v ∈ (unary B c).bagAt (emb x.1); rw [hemb_bag]; exact x.2⟩,
            map_rel' := @fun x y h => hemb_adj x.1 y.1 h }
        exact ⟨w.map hom⟩
      by_cases hvB : v ∈ B
      · by_cases hvc : v ∈ c.allVerts
        · have hvcr : v ∈ c.bagAt ⟨0, c.size_pos⟩ := by rw [bagAt_zero]; exact hBc v hvB hvc
          have hcc := connectedBags_toRootedTree c hc v hvc
          have hto0 : ∀ i : Fin (unary B c).size, ∀ hi : v ∈ (unary B c).bagAt i,
              ((unary B c).toRootedTree.toSimpleGraph.induce {x | v ∈ (unary B c).bagAt x}).Reachable
                ⟨⟨0, by simp [size]⟩, hvB⟩ ⟨i, hi⟩ := by
            intro i hi
            by_cases hi0 : i.1 = 0
            · have : i = ⟨0, by simp [size]⟩ := Fin.ext hi0; subst this; exact SimpleGraph.Reachable.refl _
            · let j : Fin c.size := ⟨i.1 - 1, by have := i.2; simp [size] at this; omega⟩
              have hij : i = emb j := Fin.ext (show i.1 = (i.1 - 1) + 1 by omega)
              have hjv : v ∈ c.bagAt j := by rw [← hemb_bag j, ← hij]; exact hi
              have hstep : ((unary B c).toRootedTree.toSimpleGraph.induce {x | v ∈ (unary B c).bagAt x}).Adj
                  ⟨⟨0, by simp [size]⟩, hvB⟩
                  ⟨emb ⟨0, c.size_pos⟩, by show v ∈ (unary B c).bagAt (emb ⟨0, c.size_pos⟩); rw [hemb_bag]; exact hvcr⟩ :=
                hroot_adj
              have h2 := hreach_emb ⟨0, c.size_pos⟩ j hvcr hjv (hcc.preconnected ⟨⟨0, c.size_pos⟩, hvcr⟩ ⟨j, hjv⟩)
              have heq : (⟨emb j, by show v ∈ (unary B c).bagAt (emb j); rw [hemb_bag]; exact hjv⟩ :
                  {x : Fin (unary B c).size // v ∈ (unary B c).bagAt x}) = ⟨i, hi⟩ := Subtype.ext hij.symm
              exact hstep.reachable.trans (heq ▸ h2)
          exact { preconnected := fun a b => (hto0 a.1 a.2).symm.trans (hto0 b.1 b.2),
                  nonempty := ⟨⟨⟨0, by simp [size]⟩, hvB⟩⟩ }
        · have honly : ∀ i : Fin (unary B c).size, v ∈ (unary B c).bagAt i → i = ⟨0, by simp [size]⟩ := by
            intro i hi; by_contra hne
            have hi0 : i.1 ≠ 0 := fun h => hne (Fin.ext h)
            dsimp only [bagAt] at hi; simp only [hi0, ↓reduceDIte] at hi
            exact hvc ((mem_allVerts_iff c v).mpr ⟨_, hi⟩)
          exact { preconnected := fun a b => by rw [Subtype.ext ((honly a.1 a.2).trans (honly b.1 b.2).symm)],
                  nonempty := ⟨⟨⟨0, by simp [size]⟩, hvB⟩⟩ }
      · have hvc : v ∈ c.allVerts := (Finset.mem_union.mp hv).resolve_left hvB
        have hcc := connectedBags_toRootedTree c hc v hvc
        obtain ⟨j0, hj0⟩ := (mem_allVerts_iff c v).mp hvc
        refine { preconnected := fun a b => ?_,
                 nonempty := ⟨⟨emb j0, by show v ∈ (unary B c).bagAt (emb j0); rw [hemb_bag]; exact hj0⟩⟩ }
        have ha0 : a.1.1 ≠ 0 := fun h => hvB (by have := a.2; dsimp only [bagAt] at this; simp [h] at this; exact this)
        have hb0 : b.1.1 ≠ 0 := fun h => hvB (by have := b.2; dsimp only [bagAt] at this; simp [h] at this; exact this)
        let ja : Fin c.size := ⟨a.1.1 - 1, by have h := a.1.2; change a.1.1 < 1 + c.size at h; omega⟩
        let jb : Fin c.size := ⟨b.1.1 - 1, by have h := b.1.2; change b.1.1 < 1 + c.size at h; omega⟩
        have hja : a.1 = emb ja := Fin.ext (show a.1.1 = (a.1.1 - 1) + 1 from by have := ha0; omega)
        have hjb : b.1 = emb jb := Fin.ext (show b.1.1 = (b.1.1 - 1) + 1 from by have := hb0; omega)
        have hva : v ∈ c.bagAt ja := by rw [← hemb_bag ja, ← hja]; exact a.2
        have hvb : v ∈ c.bagAt jb := by rw [← hemb_bag jb, ← hjb]; exact b.2
        have hr := hreach_emb ja jb hva hvb (hcc.preconnected ⟨ja, hva⟩ ⟨jb, hvb⟩)
        have hea : (⟨emb ja, by show v ∈ (unary B c).bagAt (emb ja); rw [hemb_bag]; exact hva⟩ :
            {x : Fin (unary B c).size // v ∈ (unary B c).bagAt x}) = a := Subtype.ext hja.symm
        have heb : (⟨emb jb, by show v ∈ (unary B c).bagAt (emb jb); rw [hemb_bag]; exact hvb⟩ :
            {x : Fin (unary B c).size // v ∈ (unary B c).bagAt x}) = b := Subtype.ext hjb.symm
        rw [← hea, ← heb]; exact hr
  | binary B l r, ⟨hl, hr, hBl, hBr, hlr⟩, v, hv => by
      let embL : Fin l.size → Fin (binary B l r).size := fun j => ⟨j.1 + 1, by have := j.2; simp [size]; omega⟩
      let embR : Fin r.size → Fin (binary B l r).size := fun j => ⟨j.1 + 1 + l.size, by have := j.2; simp [size]; omega⟩
      have hembL_bag : ∀ j : Fin l.size, (binary B l r).bagAt (embL j) = l.bagAt j := fun j => by
        dsimp only [bagAt, embL]
        have h1 : j.1 + 1 ≠ 0 := by omega
        have h2 : j.1 + 1 - 1 < l.size := by have := j.2; omega
        simp only [h1, h2, ↓reduceDIte]
        have hjeq : (⟨j.1 + 1 - 1, h2⟩ : Fin l.size) = j := Fin.ext (by dsimp only; omega)
        rw [hjeq]
      have hembR_bag : ∀ j : Fin r.size, (binary B l r).bagAt (embR j) = r.bagAt j := fun j => by
        dsimp only [bagAt, embR]
        have h1 : j.1 + 1 + l.size ≠ 0 := by omega
        have h2 : ¬ (j.1 + 1 + l.size - 1 < l.size) := by omega
        simp only [h1, h2, ↓reduceDIte]
        have hjeq : (⟨j.1 + 1 + l.size - 1 - l.size, by have := j.2; omega⟩ : Fin r.size) = j := Fin.ext (by dsimp only; omega)
        rw [hjeq]
      have hembL_adj : ∀ a b : Fin l.size, l.toRootedTree.toSimpleGraph.Adj a b →
          (binary B l r).toRootedTree.toSimpleGraph.Adj (embL a) (embL b) := by
        intro a b hab
        rcases hab with h1 | h2
        · change l.parentAt a = some b at h1
          left; dsimp only [toRootedTree, parentAt, embL]
          have ha1 : a.1 + 1 ≠ 0 := by omega
          have ha2 : a.1 + 1 - 1 < l.size := by have := a.2; omega
          simp only [ha1, ha2, ↓reduceDIte]
          have haeq : (⟨a.1 + 1 - 1, ha2⟩ : Fin l.size) = a := Fin.ext (by dsimp only; omega)
          rw [haeq, h1]
        · change l.parentAt b = some a at h2
          right; dsimp only [toRootedTree, parentAt, embL]
          have hb1 : b.1 + 1 ≠ 0 := by omega
          have hb2 : b.1 + 1 - 1 < l.size := by have := b.2; omega
          simp only [hb1, hb2, ↓reduceDIte]
          have hbeq : (⟨b.1 + 1 - 1, hb2⟩ : Fin l.size) = b := Fin.ext (by dsimp only; omega)
          rw [hbeq, h2]
      have hembR_adj : ∀ a b : Fin r.size, r.toRootedTree.toSimpleGraph.Adj a b →
          (binary B l r).toRootedTree.toSimpleGraph.Adj (embR a) (embR b) := by
        intro a b hab
        rcases hab with h1 | h2
        · change r.parentAt a = some b at h1
          left; dsimp only [toRootedTree, parentAt, embR]
          have ha1 : a.1 + 1 + l.size ≠ 0 := by omega
          have ha2 : ¬ (a.1 + 1 + l.size - 1 < l.size) := by omega
          simp only [ha1, ha2, ↓reduceDIte]
          have haeq : (⟨a.1 + 1 + l.size - 1 - l.size, by have := a.2; omega⟩ : Fin r.size) = a := Fin.ext (by dsimp only; omega)
          rw [haeq, h1]
        · change r.parentAt b = some a at h2
          right; dsimp only [toRootedTree, parentAt, embR]
          have hb1 : b.1 + 1 + l.size ≠ 0 := by omega
          have hb2 : ¬ (b.1 + 1 + l.size - 1 < l.size) := by omega
          simp only [hb1, hb2, ↓reduceDIte]
          have hbeq : (⟨b.1 + 1 + l.size - 1 - l.size, by have := b.2; omega⟩ : Fin r.size) = b := Fin.ext (by dsimp only; omega)
          rw [hbeq, h2]
      have hroot_L : (binary B l r).toRootedTree.toSimpleGraph.Adj ⟨0, by simp [size]⟩ (embL ⟨0, l.size_pos⟩) := by
        right; dsimp only [toRootedTree, parentAt, embL]
        have h1 : (0 : ℕ) + 1 ≠ 0 := by omega
        have h2 : (0 : ℕ) + 1 - 1 < l.size := l.size_pos
        simp only [h1, h2, ↓reduceDIte]
        have h0eq : (⟨0 + 1 - 1, h2⟩ : Fin l.size) = ⟨0, l.size_pos⟩ := Fin.ext rfl
        have hlp : l.parentAt ⟨0 + 1 - 1, h2⟩ = none := by rw [h0eq]; exact l.parentAt_zero
        rw [hlp]
      have hroot_R : (binary B l r).toRootedTree.toSimpleGraph.Adj ⟨0, by simp [size]⟩ (embR ⟨0, r.size_pos⟩) := by
        right; dsimp only [toRootedTree, parentAt, embR]
        have h1 : (0 : ℕ) + 1 + l.size ≠ 0 := by omega
        have h2 : ¬ ((0 : ℕ) + 1 + l.size - 1 < l.size) := by omega
        simp only [h1, h2, ↓reduceDIte]
        have h0eq : (⟨0 + 1 + l.size - 1 - l.size, by have := r.size_pos; omega⟩ : Fin r.size) = ⟨0, r.size_pos⟩ :=
          Fin.ext (by dsimp only; omega)
        have hrp : r.parentAt ⟨0 + 1 + l.size - 1 - l.size, by have := r.size_pos; omega⟩ = none := by
          rw [h0eq]; exact r.parentAt_zero
        rw [hrp]
      have hreach_L : ∀ (a b : Fin l.size) (ha : v ∈ l.bagAt a) (hb : v ∈ l.bagAt b),
          (l.toRootedTree.toSimpleGraph.induce {j | v ∈ l.bagAt j}).Reachable ⟨a, ha⟩ ⟨b, hb⟩ →
          ((binary B l r).toRootedTree.toSimpleGraph.induce {i | v ∈ (binary B l r).bagAt i}).Reachable
            ⟨embL a, by show v ∈ (binary B l r).bagAt (embL a); rw [hembL_bag]; exact ha⟩
            ⟨embL b, by show v ∈ (binary B l r).bagAt (embL b); rw [hembL_bag]; exact hb⟩ := by
        intro a b ha hb ⟨w⟩
        let hom : (l.toRootedTree.toSimpleGraph.induce {j | v ∈ l.bagAt j}) →g
            ((binary B l r).toRootedTree.toSimpleGraph.induce {i | v ∈ (binary B l r).bagAt i}) :=
          { toFun := fun x => ⟨embL x.1, by show v ∈ (binary B l r).bagAt (embL x.1); rw [hembL_bag]; exact x.2⟩,
            map_rel' := @fun x y h => hembL_adj x.1 y.1 h }
        exact ⟨w.map hom⟩
      have hreach_R : ∀ (a b : Fin r.size) (ha : v ∈ r.bagAt a) (hb : v ∈ r.bagAt b),
          (r.toRootedTree.toSimpleGraph.induce {j | v ∈ r.bagAt j}).Reachable ⟨a, ha⟩ ⟨b, hb⟩ →
          ((binary B l r).toRootedTree.toSimpleGraph.induce {i | v ∈ (binary B l r).bagAt i}).Reachable
            ⟨embR a, by show v ∈ (binary B l r).bagAt (embR a); rw [hembR_bag]; exact ha⟩
            ⟨embR b, by show v ∈ (binary B l r).bagAt (embR b); rw [hembR_bag]; exact hb⟩ := by
        intro a b ha hb ⟨w⟩
        let hom : (r.toRootedTree.toSimpleGraph.induce {j | v ∈ r.bagAt j}) →g
            ((binary B l r).toRootedTree.toSimpleGraph.induce {i | v ∈ (binary B l r).bagAt i}) :=
          { toFun := fun x => ⟨embR x.1, by show v ∈ (binary B l r).bagAt (embR x.1); rw [hembR_bag]; exact x.2⟩,
            map_rel' := @fun x y h => hembR_adj x.1 y.1 h }
        exact ⟨w.map hom⟩
      by_cases hvB : v ∈ B
      · have hto0 : ∀ i : Fin (binary B l r).size, ∀ hi : v ∈ (binary B l r).bagAt i,
            ((binary B l r).toRootedTree.toSimpleGraph.induce {x | v ∈ (binary B l r).bagAt x}).Reachable
              ⟨⟨0, by simp [size]⟩, hvB⟩ ⟨i, hi⟩ := by
          intro i hi
          by_cases hi0 : i.1 = 0
          · have : i = ⟨0, by simp [size]⟩ := Fin.ext hi0; subst this; exact SimpleGraph.Reachable.refl _
          · by_cases hil : i.1 - 1 < l.size
            · let j : Fin l.size := ⟨i.1 - 1, hil⟩
              have hij : i = embL j := Fin.ext (show i.1 = (i.1 - 1) + 1 by omega)
              have hjv : v ∈ l.bagAt j := by rw [← hembL_bag j, ← hij]; exact hi
              have hvl : v ∈ l.allVerts := (mem_allVerts_iff l v).mpr ⟨j, hjv⟩
              have hvlr : v ∈ l.bagAt ⟨0, l.size_pos⟩ := by rw [bagAt_zero]; exact hBl v hvB hvl
              have hcl := connectedBags_toRootedTree l hl v hvl
              have hstep : ((binary B l r).toRootedTree.toSimpleGraph.induce {x | v ∈ (binary B l r).bagAt x}).Adj
                  ⟨⟨0, by simp [size]⟩, hvB⟩
                  ⟨embL ⟨0, l.size_pos⟩, by show v ∈ (binary B l r).bagAt (embL ⟨0, l.size_pos⟩); rw [hembL_bag]; exact hvlr⟩ :=
                hroot_L
              have h2 := hreach_L ⟨0, l.size_pos⟩ j hvlr hjv (hcl.preconnected ⟨⟨0, l.size_pos⟩, hvlr⟩ ⟨j, hjv⟩)
              have heq : (⟨embL j, by show v ∈ (binary B l r).bagAt (embL j); rw [hembL_bag]; exact hjv⟩ :
                  {x : Fin (binary B l r).size // v ∈ (binary B l r).bagAt x}) = ⟨i, hi⟩ := Subtype.ext hij.symm
              exact hstep.reachable.trans (heq ▸ h2)
            · let j : Fin r.size := ⟨i.1 - 1 - l.size, by have := i.2; simp [size] at this; omega⟩
              have hij : i = embR j := Fin.ext (show i.1 = (i.1 - 1 - l.size) + 1 + l.size by omega)
              have hjv : v ∈ r.bagAt j := by rw [← hembR_bag j, ← hij]; exact hi
              have hvr : v ∈ r.allVerts := (mem_allVerts_iff r v).mpr ⟨j, hjv⟩
              have hvrr : v ∈ r.bagAt ⟨0, r.size_pos⟩ := by rw [bagAt_zero]; exact hBr v hvB hvr
              have hcr := connectedBags_toRootedTree r hr v hvr
              have hstep : ((binary B l r).toRootedTree.toSimpleGraph.induce {x | v ∈ (binary B l r).bagAt x}).Adj
                  ⟨⟨0, by simp [size]⟩, hvB⟩
                  ⟨embR ⟨0, r.size_pos⟩, by show v ∈ (binary B l r).bagAt (embR ⟨0, r.size_pos⟩); rw [hembR_bag]; exact hvrr⟩ :=
                hroot_R
              have h2 := hreach_R ⟨0, r.size_pos⟩ j hvrr hjv (hcr.preconnected ⟨⟨0, r.size_pos⟩, hvrr⟩ ⟨j, hjv⟩)
              have heq : (⟨embR j, by show v ∈ (binary B l r).bagAt (embR j); rw [hembR_bag]; exact hjv⟩ :
                  {x : Fin (binary B l r).size // v ∈ (binary B l r).bagAt x}) = ⟨i, hi⟩ := Subtype.ext hij.symm
              exact hstep.reachable.trans (heq ▸ h2)
        exact { preconnected := fun a b => (hto0 a.1 a.2).symm.trans (hto0 b.1 b.2),
                nonempty := ⟨⟨⟨0, by simp [size]⟩, hvB⟩⟩ }
      · -- `v ∉ B` ⇒ `v` appears in AT MOST ONE of `l` and `r` (by `hlr`)!
        have hlor : v ∈ l.allVerts ∨ v ∈ r.allVerts := by
          simp only [allVerts, Finset.mem_union] at hv; tauto
        rcases hlor with hvl | hvr
        · have hvr_not : v ∉ r.allVerts := fun h => hvB (hlr v hvl h)
          have hcl := connectedBags_toRootedTree l hl v hvl
          obtain ⟨j0, hj0⟩ := (mem_allVerts_iff l v).mp hvl
          have hinL : ∀ i : Fin (binary B l r).size, v ∈ (binary B l r).bagAt i →
              i.1 ≠ 0 ∧ i.1 - 1 < l.size := by
            intro i hi; dsimp only [bagAt] at hi
            split_ifs at hi with h0 h1
            · exact absurd hi hvB
            · exact ⟨h0, h1⟩
            · exact absurd ((mem_allVerts_iff r v).mpr ⟨_, hi⟩) hvr_not
          refine { preconnected := fun a b => ?_,
                   nonempty := ⟨⟨embL j0, by show v ∈ (binary B l r).bagAt (embL j0); rw [hembL_bag]; exact hj0⟩⟩ }
          obtain ⟨ha0, hal⟩ := hinL a.1 a.2
          obtain ⟨hb0, hbl⟩ := hinL b.1 b.2
          let ja : Fin l.size := ⟨a.1.1 - 1, hal⟩
          let jb : Fin l.size := ⟨b.1.1 - 1, hbl⟩
          have hja : a.1 = embL ja := Fin.ext (show a.1.1 = (a.1.1 - 1) + 1 by omega)
          have hjb : b.1 = embL jb := Fin.ext (show b.1.1 = (b.1.1 - 1) + 1 by omega)
          have hva : v ∈ l.bagAt ja := by rw [← hembL_bag ja, ← hja]; exact a.2
          have hvb : v ∈ l.bagAt jb := by rw [← hembL_bag jb, ← hjb]; exact b.2
          have hrc := hreach_L ja jb hva hvb (hcl.preconnected ⟨ja, hva⟩ ⟨jb, hvb⟩)
          have hea : (⟨embL ja, by show v ∈ (binary B l r).bagAt (embL ja); rw [hembL_bag]; exact hva⟩ :
              {x : Fin (binary B l r).size // v ∈ (binary B l r).bagAt x}) = a := Subtype.ext hja.symm
          have heb : (⟨embL jb, by show v ∈ (binary B l r).bagAt (embL jb); rw [hembL_bag]; exact hvb⟩ :
              {x : Fin (binary B l r).size // v ∈ (binary B l r).bagAt x}) = b := Subtype.ext hjb.symm
          rw [← hea, ← heb]; exact hrc
        · have hvl_not : v ∉ l.allVerts := fun h => hvB (hlr v h hvr)
          have hcr := connectedBags_toRootedTree r hr v hvr
          obtain ⟨j0, hj0⟩ := (mem_allVerts_iff r v).mp hvr
          have hinR : ∀ i : Fin (binary B l r).size, v ∈ (binary B l r).bagAt i →
              i.1 ≠ 0 ∧ ¬ (i.1 - 1 < l.size) := by
            intro i hi; dsimp only [bagAt] at hi
            split_ifs at hi with h0 h1
            · exact absurd hi hvB
            · exact absurd ((mem_allVerts_iff l v).mpr ⟨_, hi⟩) hvl_not
            · exact ⟨h0, h1⟩
          refine { preconnected := fun a b => ?_,
                   nonempty := ⟨⟨embR j0, by show v ∈ (binary B l r).bagAt (embR j0); rw [hembR_bag]; exact hj0⟩⟩ }
          obtain ⟨ha0, har⟩ := hinR a.1 a.2
          obtain ⟨hb0, hbr⟩ := hinR b.1 b.2
          let ja : Fin r.size := ⟨a.1.1 - 1 - l.size, by have h := a.1.2; change a.1.1 < 1 + l.size + r.size at h; omega⟩
          let jb : Fin r.size := ⟨b.1.1 - 1 - l.size, by have h := b.1.2; change b.1.1 < 1 + l.size + r.size at h; omega⟩
          have hja : a.1 = embR ja := Fin.ext (show a.1.1 = (a.1.1 - 1 - l.size) + 1 + l.size from by have := ha0; have := har; omega)
          have hjb : b.1 = embR jb := Fin.ext (show b.1.1 = (b.1.1 - 1 - l.size) + 1 + l.size from by have := hb0; have := hbr; omega)
          have hva : v ∈ r.bagAt ja := by rw [← hembR_bag ja, ← hja]; exact a.2
          have hvb : v ∈ r.bagAt jb := by rw [← hembR_bag jb, ← hjb]; exact b.2
          have hrc := hreach_R ja jb hva hvb (hcr.preconnected ⟨ja, hva⟩ ⟨jb, hvb⟩)
          have hea : (⟨embR ja, by show v ∈ (binary B l r).bagAt (embR ja); rw [hembR_bag]; exact hva⟩ :
              {x : Fin (binary B l r).size // v ∈ (binary B l r).bagAt x}) = a := Subtype.ext hja.symm
          have heb : (⟨embR jb, by show v ∈ (binary B l r).bagAt (embR jb); rw [hembR_bag]; exact hvb⟩ :
              {x : Fin (binary B l r).size // v ∈ (binary B l r).bagAt x}) = b := Subtype.ext hjb.symm
          rw [← hea, ← heb]; exact hrc

/-- Validity of `t.toRootedTD` as a `RootedTD` of `(G, VG)`. -/
theorem toRootedTD_isRootedTD {G : SimpleGraph ℕ} {VG : Finset ℕ} (t : BTree)
    (hsub : t.AllBags (fun B => B ⊆ VG))
    (hv : ∀ v ∈ VG, v ∈ t.allVerts)
    (he : ∀ u ∈ VG, ∀ v ∈ VG, G.Adj u v → t.ExistsBag (fun B => u ∈ B ∧ v ∈ B))
    (hconn : t.ConnectedBags) :
    t.toRootedTD.IsRootedTD G VG := by
  refine ⟨fun i => allBags_bagAt t hsub i,
    fun v hvg => (mem_allVerts_iff t v).mp (hv v hvg),
    fun u hu v hv' hadj => (existsBag_iff t).mp (he u hu v hv' hadj),
    fun v hvg => connectedBags_toRootedTree t hconn v (hv v hvg)⟩

/-- Combine a root bag `B` with a list of child `BTree`s using a right-leaning binary spine whose
internal bags are all `B`. -/
def attachList (B : Finset ℕ) : List BTree → BTree
  | [] => leaf B
  | [c] => unary B c
  | c :: rest => binary B c (attachList B rest)

lemma attachList_rootBag (B : Finset ℕ) (cs : List BTree) :
    (attachList B cs).rootBag = B := by
  cases cs with
  | nil => rfl
  | cons c rest => cases rest <;> rfl

lemma mem_attachList_allVerts {B : Finset ℕ} {cs : List BTree} {v : ℕ} :
    v ∈ (attachList B cs).allVerts ↔ v ∈ B ∨ ∃ c ∈ cs, v ∈ c.allVerts := by
  induction cs with
  | nil => simp [attachList, allVerts]
  | cons c rest ih =>
    cases rest with
    | nil => simp [attachList, allVerts]
    | cons c₂ rest₂ =>
      simp only [attachList, allVerts, Finset.mem_union, ih, List.mem_cons, exists_eq_or_imp]
      tauto

lemma attachList_allBags {P : Finset ℕ → Prop} {B : Finset ℕ} {cs : List BTree}
    (hB : P B) (hcs : ∀ c ∈ cs, c.AllBags P) : (attachList B cs).AllBags P := by
  induction cs with
  | nil => exact hB
  | cons c rest ih =>
    cases rest with
    | nil => exact ⟨hB, hcs c (by simp)⟩
    | cons c₂ rest₂ =>
      exact ⟨hB, hcs c (by simp), ih (fun x hx => hcs x (List.mem_cons_of_mem _ hx))⟩

lemma attachList_existsBag_of_child {P : Finset ℕ → Prop} {B : Finset ℕ} {cs : List BTree}
    {c : BTree} (hc : c ∈ cs) (hP : c.ExistsBag P) : (attachList B cs).ExistsBag P := by
  induction cs with
  | nil => cases hc
  | cons x rest ih =>
    cases rest with
    | nil =>
      have hEq : c = x := List.mem_singleton.mp hc
      exact Or.inr (hEq ▸ hP)
    | cons y rest₂ =>
      rcases List.mem_cons.mp hc with rfl | hmem
      · exact Or.inr (Or.inl hP)
      · exact Or.inr (Or.inr (ih hmem))

lemma attachList_existsBag_of_root {P : Finset ℕ → Prop} {B : Finset ℕ} {cs : List BTree}
    (hB : P B) : (attachList B cs).ExistsBag P := by
  cases cs with
  | nil => exact hB
  | cons c rest => cases rest <;> exact Or.inl hB

lemma attachList_size (B : Finset ℕ) (cs : List BTree) :
    (attachList B cs).size ≤ max 1 cs.length + (cs.map BTree.size).sum := by
  induction cs with
  | nil => simp [attachList, size]
  | cons c rest ih =>
    cases rest with
    | nil => simp [attachList, size]
    | cons c₂ rest₂ =>
      simp only [attachList, size, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
      omega

lemma attachList_height (B : Finset ℕ) (cs : List BTree) :
    ∀ h : ℕ, (∀ c ∈ cs, c.height ≤ h) → (attachList B cs).height ≤ max 1 cs.length + h := by
  induction cs with
  | nil => intro h _; simp [attachList, height]
  | cons c rest ih =>
    intro h hle
    cases rest with
    | nil =>
      have hc := hle c (by simp)
      simp only [attachList, height, List.length_singleton]; omega
    | cons c₂ rest₂ =>
      have hc := hle c (by simp)
      have hrest := ih h (fun x hx => hle x (List.mem_cons_of_mem _ hx))
      simp only [attachList, height, List.length_cons] at hrest ⊢
      omega

lemma attachList_connectedBags {B : Finset ℕ} {cs : List BTree}
    (hconn : ∀ c ∈ cs, c.ConnectedBags)
    (hB_child : ∀ c ∈ cs, ∀ v, v ∈ B → v ∈ c.allVerts → v ∈ c.rootBag)
    (hpair : ∀ i j (hi : i < cs.length) (hj : j < cs.length), i ≠ j →
      ∀ v, v ∈ cs[i].allVerts → v ∈ cs[j].allVerts → v ∈ B) :
    (attachList B cs).ConnectedBags := by
  induction cs with
  | nil => trivial
  | cons c rest ih =>
    cases rest with
    | nil => exact ⟨hconn c (by simp), hB_child c (by simp)⟩
    | cons c₂ rest₂ =>
      refine ⟨hconn c (by simp),
        ih (fun x hx => hconn x (List.mem_cons_of_mem _ hx))
           (fun x hx => hB_child x (List.mem_cons_of_mem _ hx))
           (fun i j hi hj hne v hv1 hv2 =>
             hpair (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (by omega) v hv1 hv2),
        hB_child c (by simp),
        fun v hvB _ => by rw [attachList_rootBag]; exact hvB,
        fun v hvc hvrest => ?_⟩
      rcases mem_attachList_allVerts.mp hvrest with hvB | ⟨c', hc', hvc'⟩
      · exact hvB
      · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc'
        exact hpair 0 (j + 1) (Nat.succ_pos _) (Nat.succ_lt_succ hj) (by omega) v hvc hvc'

end BTree

end BTreeSection

/-! ## Section 2: Combinatorial 2/3-Partition Lemma -/

section PartitionTwoThirds

variable {V : Type*} [DecidableEq V]

/-- **2/3-partition lemma:** Given pairwise-disjoint nonempty subsets `𝒞` with total size
`M = (𝒞.biUnion id).card ≥ 2` and every piece of size `≤ M / 2`, there is a partition of `𝒞`
into two nonempty subfamilies `𝒞₁, 𝒞₂` each of total size `≤ 2 * M / 3`. -/
lemma partition_two_thirds (𝒞 : Finset (Finset V))
    (hne : ∀ C ∈ 𝒞, C.Nonempty)
    (hdisj : Set.PairwiseDisjoint (𝒞 : Set (Finset V)) id)
    (hM : 2 ≤ (𝒞.biUnion id).card)
    (hmax : ∀ C ∈ 𝒞, C.card ≤ (𝒞.biUnion id).card / 2) :
    ∃ 𝒞₁ 𝒞₂ : Finset (Finset V),
      𝒞₁ ∪ 𝒞₂ = 𝒞 ∧ Disjoint 𝒞₁ 𝒞₂ ∧ 𝒞₁.Nonempty ∧ 𝒞₂.Nonempty ∧
      (𝒞₁.biUnion id).card ≤ 2 * (𝒞.biUnion id).card / 3 ∧
      (𝒞₂.biUnion id).card ≤ 2 * (𝒞.biUnion id).card / 3 := by
  set M := (𝒞.biUnion id).card
  set T := M - 2 * M / 3
  have hcard_sum : ∀ 𝒟 ⊆ 𝒞, (𝒟.biUnion id).card = ∑ C ∈ 𝒟, C.card := fun 𝒟 h𝒟 =>
    Finset.card_biUnion (hdisj.subset h𝒟)
  by_cases hbig : ∃ C ∈ 𝒞, T ≤ C.card
  · obtain ⟨C, hC, hCT⟩ := hbig
    refine ⟨{C}, 𝒞.erase C, Finset.insert_erase hC, Finset.disjoint_singleton_left.mpr (Finset.notMem_erase C 𝒞),
      Finset.singleton_nonempty C, ?_, ?_, ?_⟩
    · by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have h𝒞 : 𝒞 = {C} := by rw [← Finset.insert_erase hC, hemp]; rfl
      have hCM : C.card = M := by simp [M, h𝒞]
      have := hmax C hC; omega
    · simp only [Finset.singleton_biUnion, id]; have := hmax C hC; omega
    · rw [hcard_sum _ (Finset.erase_subset C 𝒞)]
      have hadd := Finset.add_sum_erase 𝒞 Finset.card hC
      have hM : ∑ x ∈ 𝒞, x.card = M := (hcard_sum 𝒞 (Finset.Subset.refl _)).symm
      omega
  · push Not at hbig
    -- Every piece has `C.card < T`. Pick a minimal subfamily `𝒞₁ ⊆ 𝒞` with `T ≤ (𝒞₁.biUnion id).card`!
    let good : Finset (Finset (Finset V)) := 𝒞.powerset.filter fun 𝒟 => T ≤ (𝒟.biUnion id).card
    have hgood_ne : good.Nonempty := ⟨𝒞, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), by omega⟩⟩
    obtain ⟨𝒞₁, h𝒞₁_mem, h𝒞₁_min⟩ := Finset.exists_min_image good Finset.card hgood_ne
    obtain ⟨h𝒞₁_sub, h𝒞₁_T⟩ := Finset.mem_filter.mp h𝒞₁_mem
    have h𝒞₁_sub' : 𝒞₁ ⊆ 𝒞 := Finset.mem_powerset.mp h𝒞₁_sub
    have h𝒞₁_ne : 𝒞₁.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; subst hemp
      simp at h𝒞₁_T; omega
    obtain ⟨C₀, hC₀⟩ := h𝒞₁_ne
    have herase_lt : ((𝒞₁.erase C₀).biUnion id).card < T := by
      by_contra hge; push Not at hge
      have hmem : 𝒞₁.erase C₀ ∈ good := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr ((Finset.erase_subset C₀ 𝒞₁).trans h𝒞₁_sub'), hge⟩
      have hle := h𝒞₁_min _ hmem
      have hlt := Finset.card_erase_lt_of_mem hC₀
      omega
    have h𝒞₁_le : (𝒞₁.biUnion id).card ≤ 2 * M / 3 := by
      rw [hcard_sum 𝒞₁ h𝒞₁_sub']
      rw [hcard_sum (𝒞₁.erase C₀) ((Finset.erase_subset C₀ 𝒞₁).trans h𝒞₁_sub')] at herase_lt
      have hadd := Finset.add_sum_erase 𝒞₁ Finset.card hC₀
      have hC₀_lt := hbig C₀ (h𝒞₁_sub' hC₀)
      omega
    let 𝒞₂ := 𝒞 \ 𝒞₁
    have h𝒞₂_sub : 𝒞₂ ⊆ 𝒞 := Finset.sdiff_subset
    have hdisj12 : Disjoint 𝒞₁ 𝒞₂ := disjoint_sdiff_self_right
    have hunion12 : 𝒞₁ ∪ 𝒞₂ = 𝒞 := Finset.union_sdiff_of_subset h𝒞₁_sub'
    have hsum12 : (𝒞₁.biUnion id).card + (𝒞₂.biUnion id).card = M := by
      rw [hcard_sum 𝒞₁ h𝒞₁_sub', hcard_sum 𝒞₂ h𝒞₂_sub, ← Finset.sum_union hdisj12, hunion12,
          ← hcard_sum 𝒞 (Finset.Subset.refl _)]
    have h𝒞₂_ne : 𝒞₂.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have h0 : (𝒞₂.biUnion id).card = 0 := by simp [hemp]
      omega
    exact ⟨𝒞₁, 𝒞₂, hunion12, hdisj12, ⟨C₀, hC₀⟩, h𝒞₂_ne, h𝒞₁_le, by omega⟩

end PartitionTwoThirds

/-! ## Section 3: Tree Components, Centroid, and Median on `RootedTree V` -/

section TreeTools

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Connected component of `u` inside the induced subgraph `T[S]`. -/
noncomputable def treeComp (T : RootedTree V) (S : Finset V) (u : V) : Finset V :=
  S.filter fun v => ∃ p : T.toSimpleGraph.Walk u v, ∀ w ∈ p.support, w ∈ S

/-- Set of connected components of `T[S]`. -/
noncomputable def treeComps (T : RootedTree V) (S : Finset V) : Finset (Finset V) :=
  S.image (treeComp T S)

lemma mem_treeComp_self {T : RootedTree V} {S : Finset V} {u : V} (hu : u ∈ S) :
    u ∈ treeComp T S u :=
  Finset.mem_filter.mpr ⟨hu, SimpleGraph.Walk.nil, fun w hw => by
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
    exact hw ▸ hu⟩

lemma treeComp_subset {T : RootedTree V} {S : Finset V} {u : V} : treeComp T S u ⊆ S :=
  Finset.filter_subset _ _

lemma treeComp_symm {T : RootedTree V} {S : Finset V} {u v : V} (h : v ∈ treeComp T S u) :
    u ∈ treeComp T S v := by
  obtain ⟨_, p, hp⟩ := Finset.mem_filter.mp h
  exact Finset.mem_filter.mpr ⟨hp u p.start_mem_support, p.reverse,
    fun w hw => hp w (by rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hw)⟩

lemma treeComp_trans {T : RootedTree V} {S : Finset V} {u v w : V}
    (h1 : v ∈ treeComp T S u) (h2 : w ∈ treeComp T S v) : w ∈ treeComp T S u := by
  obtain ⟨_, p1, hp1⟩ := Finset.mem_filter.mp h1
  obtain ⟨hwS, p2, hp2⟩ := Finset.mem_filter.mp h2
  refine Finset.mem_filter.mpr ⟨hwS, p1.append p2, fun z hz => ?_⟩
  rw [SimpleGraph.Walk.support_append, List.mem_append] at hz
  rcases hz with h | h
  · exact hp1 z h
  · exact hp2 z (List.mem_of_mem_tail h)

lemma treeComp_eq_of_mem {T : RootedTree V} {S : Finset V} {u v : V} (h : v ∈ treeComp T S u) :
    treeComp T S v = treeComp T S u := by
  ext w; exact ⟨fun hw => treeComp_trans h hw, fun hw => treeComp_trans (treeComp_symm h) hw⟩

lemma treeComps_pairwiseDisjoint (T : RootedTree V) (S : Finset V) :
    Set.PairwiseDisjoint (treeComps T S : Set (Finset V)) id := by
  intro C₁ hC₁ C₂ hC₂ hne
  obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp hC₁
  obtain ⟨u₂, _, rfl⟩ := Finset.mem_image.mp hC₂
  rw [Function.onFun, id, id, Finset.disjoint_left]
  intro w hw1 hw2
  exact hne ((treeComp_eq_of_mem hw1).symm.trans (treeComp_eq_of_mem hw2))

lemma treeComps_biUnion (T : RootedTree V) (S : Finset V) :
    (treeComps T S).biUnion id = S := by
  ext v
  simp only [Finset.mem_biUnion, treeComps, Finset.mem_image, id]
  constructor
  · rintro ⟨_, ⟨_, _, rfl⟩, hv⟩; exact treeComp_subset hv
  · intro hv; exact ⟨treeComp T S v, ⟨v, hv, rfl⟩, mem_treeComp_self hv⟩

lemma treeComp_adj_closed {T : RootedTree V} {S : Finset V} {u v w : V}
    (hv : v ∈ treeComp T S u) (hwS : w ∈ S) (hadj : T.toSimpleGraph.Adj v w) :
    w ∈ treeComp T S u :=
  treeComp_trans hv (Finset.mem_filter.mpr ⟨hwS, SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil,
    fun z hz => by
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;> [exact treeComp_subset hv; exact hwS]⟩)

/-- A nonempty connected subset `C` of `T` (`C = treeComp T S u`) has a unique shallowest node `r ∈ C`
that is an ancestor of every node in `C`, and `C` is closed under ancestors above `r`! -/
lemma connected_has_shallowest (T : RootedTree V) {C : Finset V} (hCne : C.Nonempty)
    (hCconn : ∀ u ∈ C, ∀ v ∈ C, ∃ p : T.toSimpleGraph.Walk u v, ∀ w ∈ p.support, w ∈ C) :
    ∃ r ∈ C, (∀ u ∈ C, T.Ancestor r u) ∧
      (∀ u ∈ C, ∀ v, T.Ancestor r v → T.Ancestor v u → v ∈ C) := by
  obtain ⟨r, hrC, hrmin⟩ := Finset.exists_min_image C T.depth hCne
  have hanc_all : ∀ u ∈ C, T.Ancestor r u := by
    intro u huC
    by_contra hnot
    obtain ⟨p, hpC⟩ := hCconn u huC r hrC
    -- Since `¬ T.Ancestor r u`, `lca r u` is a strict ancestor of `r` lying on `p`!
    have hlca_ne : T.lca r u ≠ r := fun h => hnot (h ▸ T.lca_ancestor_right r u)
    have hnot_anc_lca : ¬ T.Ancestor r (T.lca r u) := fun h =>
      hlca_ne (T.ancestor_antisymm (T.lca_ancestor_left r u) h)
    -- Every walk from `u` to `r` meets the parent of `r` (since `¬ Ancestor r u`)!
    cases hpr : T.parent r with
    | none => exact hnot (T.parent_eq_none_iff.mp hpr ▸ T.root_ancestor u)
    | some par =>
      -- `r` is not an ancestor of `u`, and `r` IS an ancestor of `r`; walk `p` from `u` to `r` hits `par`!
      have hhit : ∃ w ∈ p.support, w = par := by
        -- Consider the first vertex `w` on `p` with `T.Ancestor r w`; it cannot be `u`, so its predecessor is `par`!
        suffices h : ∀ {a b : V} (q : T.toSimpleGraph.Walk a b), b = r → ¬ T.Ancestor r a → par ∈ q.support from
          ⟨par, h p rfl hnot, rfl⟩
        intro a b q hb ha
        induction q with
        | nil => rw [hb] at ha; exact absurd (T.ancestor_refl r) ha
        | @cons x y _ hxy rest ih =>
          by_cases hy : T.Ancestor r y
          · have hxy_par : y = r ∧ x = par := by
              rcases hxy with hpx | hpy
              · exact absurd (T.ancestor_trans hy (T.ancestor_of_parent hpx)) ha
              · have hyr : y = r := by
                  by_contra hne
                  have hanc_x := T.ancestor_parent_of_ne hy (Ne.symm hne) hpy
                  exact ha hanc_x
                rw [hyr] at hpy; rw [hpr] at hpy; exact ⟨hyr, (Option.some.inj hpy).symm⟩
            exact hxy_par.2 ▸ List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih hb hy)
      obtain ⟨wpar, hpar_mem, hpar_eq⟩ := hhit
      have hparC : par ∈ C := hpar_eq ▸ hpC wpar hpar_mem
      have hle := hrmin par hparC
      have hdep := T.depth_eq_succ_of_parent hpr
      omega
  refine ⟨r, hrC, hanc_all, fun u huC v hrv hvu => ?_⟩
  -- Walk `p` in `C` from `u` to `r` must hit `v` (since `Ancestor v u` and if `v ≠ r` then `¬ Ancestor v r`)!
  by_cases hvr : v = r
  · exact hvr ▸ hrC
  · obtain ⟨p, hpC⟩ := hCconn u huC r hrC
    have hnot_vr : ¬ T.Ancestor v r := fun h => hvr (T.ancestor_antisymm h hrv)
    exact hpC v (walk_meets_of_ancestor_not_ancestor T hvu hnot_vr p)

/-- Local helper: if `a` is a strict ancestor of `u`, some child `c` of `a` is an ancestor of `u`. -/
private lemma exists_child_anc_of_strict (T : RootedTree V) {a u : V}
    (hau : T.Ancestor a u) (hne : a ≠ u) :
    ∃ c ∈ T.children a, T.Ancestor c u := by
  suffices h : ∀ d : ℕ, ∀ v : V, T.depth v = d → T.Ancestor a v → a ≠ v →
      ∃ c ∈ T.children a, T.Ancestor c v from h (T.depth u) u rfl hau hne
  intro d
  induction d with
  | zero =>
    intro v hv hav hnev
    have hv_root := (T.depth_eq_zero_iff).mp hv
    exact absurd (T.ancestor_antisymm hav (hv_root ▸ T.root_ancestor a)) hnev
  | succ d ih =>
    intro v hv hav hnev
    cases hpv : T.parent v with
    | none =>
      have hv_root := T.parent_eq_none_iff.mp hpv
      exact absurd (T.ancestor_antisymm hav (hv_root ▸ T.root_ancestor a)) hnev
    | some p =>
      have hap := T.ancestor_parent_of_ne hav hnev hpv
      by_cases hpa : a = p
      · subst hpa
        exact ⟨v, (T.mem_children_iff).mpr hpv, T.ancestor_refl v⟩
      · have hdp := T.depth_eq_succ_of_parent hpv
        obtain ⟨c, hc, hcp⟩ := ih p (by omega) hap hpa
        exact ⟨c, hc, T.ancestor_trans hcp (T.ancestor_of_parent hpv)⟩

/-- Any walk in `T` between `a` and `b` passes through `T.lca a b`, and through every node `w`
lying on the unique tree path (`Ancestor (lca a b) w ∧ (Ancestor w a ∨ Ancestor w b)`). -/
lemma walk_meets_on_tree_path (T : RootedTree V) {a b w : V} (p : T.toSimpleGraph.Walk a b)
    (h1 : T.Ancestor (T.lca a b) w) (h2 : T.Ancestor w a ∨ T.Ancestor w b) :
    w ∈ p.support := by
  have hlca_mem : T.lca a b ∈ p.support := by
    by_cases haw : a = T.lca a b
    · rw [← haw]; exact p.start_mem_support
    · obtain ⟨c, hc, hca⟩ := exists_child_anc_of_strict T (T.lca_ancestor_left a b) (Ne.symm haw)
      have hcb : ¬ T.Ancestor c b := fun h => by
        have hcl := (T.ancestor_lca_iff).mpr ⟨hca, h⟩
        have hdep1 := T.depth_le_of_ancestor hcl
        have hdep2 := T.depth_eq_succ_of_parent ((T.mem_children_iff).mp hc)
        omega
      have hpc : T.parent c = some (T.lca a b) := (T.mem_children_iff).mp hc
      suffices h : ∀ {x y : V} (q : T.toSimpleGraph.Walk x y), y = b → T.Ancestor c x → T.lca a b ∈ q.support from
        h p rfl hca
      intro x y q hyb hx
      induction q with
      | nil => rw [hyb] at hx; exact absurd hx hcb
      | @cons u v _ huv rest ih =>
        by_cases hv : T.Ancestor c v
        · exact List.mem_cons_of_mem _ (ih hyb hv)
        · have hvl : v = T.lca a b := by
            rcases huv with hpu | hpv
            · have huc : u = c := by
                by_contra hne
                exact hv (T.ancestor_parent_of_ne hx (Ne.symm hne) hpu)
              rw [huc, hpc] at hpu; exact (Option.some.inj hpu).symm
            · exact absurd (T.ancestor_trans hx (T.ancestor_of_parent hpv)) hv
          rw [← hvl]; exact List.mem_cons_of_mem _ rest.start_mem_support
  rcases h2 with hwa | hwb
  · by_cases hwb' : T.Ancestor w b
    · have hw_eq : w = T.lca a b := T.ancestor_antisymm ((T.ancestor_lca_iff).mpr ⟨hwa, hwb'⟩) h1
      exact hw_eq ▸ hlca_mem
    · exact walk_meets_of_ancestor_not_ancestor T hwa hwb' p
  · by_cases hwa' : T.Ancestor w a
    · have hw_eq : w = T.lca a b := T.ancestor_antisymm ((T.ancestor_lca_iff).mpr ⟨hwa', hwb⟩) h1
      exact hw_eq ▸ hlca_mem
    · have hmem := walk_meets_of_ancestor_not_ancestor T hwb hwa' p.reverse
      rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hmem

/-- **Tree centroid lemma (`exists_tree_centroid`):** Every nonempty connected subset `C` of `T`
has a node `c ∈ C` such that every connected component of `T[C.erase c]` has size `≤ C.card / 2`. -/
lemma exists_tree_centroid (T : RootedTree V) {C : Finset V} (hCne : C.Nonempty)
    (hCconn : ∀ u ∈ C, ∀ v ∈ C, ∃ p : T.toSimpleGraph.Walk u v, ∀ w ∈ p.support, w ∈ C) :
    ∃ c ∈ C, ∀ u ∈ C.erase c, (treeComp T (C.erase c) u).card ≤ C.card / 2 := by
  obtain ⟨r, hrC, hr_anc, hr_between⟩ := connected_has_shallowest T hCne hCconn
  let heavy : Finset V := C.filter fun x => C.card / 2 < (C ∩ T.subtree x).card
  have hr_heavy : r ∈ heavy := by
    refine Finset.mem_filter.mpr ⟨hrC, ?_⟩
    have hEq : C ∩ T.subtree r = C := Finset.inter_eq_left.mpr fun u hu => (T.mem_subtree_iff).mpr (hr_anc u hu)
    rw [hEq]; have := hCne.card_pos; omega
  obtain ⟨c, hc_mem, hc_max⟩ := Finset.exists_max_image heavy T.depth ⟨r, hr_heavy⟩
  obtain ⟨hcC, hc_big⟩ := Finset.mem_filter.mp hc_mem
  refine ⟨c, hcC, fun u hu => ?_⟩
  obtain ⟨huc, huC⟩ := Finset.mem_erase.mp hu
  by_cases hcu : T.Ancestor c u
  · -- `u` lies strictly below `c`: pick child `y` of `c` with `Ancestor y u`!
    obtain ⟨y, hy_ch, hy_u⟩ := exists_child_anc_of_strict T hcu (Ne.symm huc)
    have hpy : T.parent y = some c := (T.mem_children_iff).mp hy_ch
    have hyC : y ∈ C := hr_between u huC y (T.ancestor_trans (hr_anc c hcC) (T.ancestor_of_parent hpy)) hy_u
    have hy_not_heavy : y ∉ heavy := fun hyh => by
      have hle := hc_max y hyh; have hd := T.depth_eq_succ_of_parent hpy; omega
    have hy_small : (C ∩ T.subtree y).card ≤ C.card / 2 := by
      by_contra hlt; push Not at hlt; exact hy_not_heavy (Finset.mem_filter.mpr ⟨hyC, hlt⟩)
    -- Every `v ∈ treeComp T (C.erase c) u` lies in `C ∩ T.subtree y`!
    have hsub : treeComp T (C.erase c) u ⊆ C ∩ T.subtree y := by
      intro v hv
      obtain ⟨hvE, p, hp⟩ := Finset.mem_filter.mp hv
      refine Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hvE).2, (T.mem_subtree_iff).mpr ?_⟩
      by_contra hnot_yv
      -- Walk `p` from `u` to `v` leaves `subtree y`, so it hits `parent y = c` — contradicting `c ∉ C.erase c`!
      have hhit : c ∈ p.support := by
        suffices h : ∀ {a b : V} (q : T.toSimpleGraph.Walk a b), b = v → T.Ancestor y a → c ∈ q.support from h p rfl hy_u
        intro a b q hbv ha
        induction q with
        | nil => rw [hbv] at ha; exact absurd ha hnot_yv
        | @cons x₁ x₂ _ h12 rest ih =>
          by_cases hx2 : T.Ancestor y x₂
          · exact List.mem_cons_of_mem _ (ih hbv hx2)
          · have : x₂ = c := by
              rcases h12 with hp1 | hp2
              · have hxy : x₁ = y := by
                  by_contra hne; exact hx2 (T.ancestor_parent_of_ne ha (Ne.symm hne) hp1)
                rw [hxy, hpy] at hp1; exact (Option.some.inj hp1).symm
              · exact absurd (T.ancestor_trans ha (T.ancestor_of_parent hp2)) hx2
            rw [← this]; exact List.mem_cons_of_mem _ rest.start_mem_support
      exact (Finset.mem_erase.mp (hp c hhit)).1 rfl
    exact le_trans (Finset.card_le_card hsub) hy_small
  · -- `u` is NOT in `subtree c`: every `v ∈ treeComp T (C.erase c) u` is also NOT in `subtree c`!
    have hsub : treeComp T (C.erase c) u ⊆ C \ (C ∩ T.subtree c) := by
      intro v hv
      obtain ⟨hvE, p, hp⟩ := Finset.mem_filter.mp hv
      refine Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hvE).2, fun hvc => ?_⟩
      have hcv : T.Ancestor c v := (T.mem_subtree_iff).mp (Finset.mem_inter.mp hvc).2
      have hhit : c ∈ p.support := by
        have hmem := walk_meets_of_ancestor_not_ancestor T hcv hcu p.reverse
        rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hmem
      exact (Finset.mem_erase.mp (hp c hhit)).1 rfl
    have hsdiff : (C \ (C ∩ T.subtree c)).card = C.card - (C ∩ T.subtree c).card :=
      Finset.card_sdiff_of_subset Finset.inter_subset_left
    have := Finset.card_le_card hsub
    omega

/-- **Tree median (`treeMedian`):** the deepest of `T.lca u₁ u₂`, `T.lca c u₁`, `T.lca c u₂`.
It lies simultaneously on the `u₁`–`u₂`, `c`–`u₁`, and `c`–`u₂` paths in `T`! -/
noncomputable def treeMedian (T : RootedTree V) (u₁ u₂ c : V) : V :=
  let a := T.lca u₁ u₂
  let b := T.lca c u₁
  let d := T.lca c u₂
  if T.depth a < T.depth b then b
  else if T.depth a < T.depth d then d
  else a

/-- Key properties of `treeMedian T u₁ u₂ c`: it lies on all three pairwise tree paths
`u₁`–`u₂`, `c`–`u₁`, and `c`–`u₂`! -/
lemma treeMedian_on_paths (T : RootedTree V) (u₁ u₂ c : V) :
    let w := treeMedian T u₁ u₂ c
    (T.Ancestor (T.lca u₁ u₂) w ∧ (T.Ancestor w u₁ ∨ T.Ancestor w u₂)) ∧
    (T.Ancestor (T.lca c u₁) w ∧ (T.Ancestor w c ∨ T.Ancestor w u₁)) ∧
    (T.Ancestor (T.lca c u₂) w ∧ (T.Ancestor w c ∨ T.Ancestor w u₂)) := by
  set a := T.lca u₁ u₂
  set b := T.lca c u₁
  set d := T.lca c u₂
  have hba_comp : T.Ancestor a b ∨ T.Ancestor b a :=
    T.ancestor_total (T.lca_ancestor_left u₁ u₂) (T.lca_ancestor_right c u₁)
  have hda_comp : T.Ancestor a d ∨ T.Ancestor d a :=
    T.ancestor_total (T.lca_ancestor_right u₁ u₂) (T.lca_ancestor_right c u₂)
  unfold treeMedian
  dsimp only
  split_ifs with hab had
  · -- `depth a < depth b` ⇒ `a ≺ b`, `b ⪯ u₁`, `b ⪯ c`, and `d = a`!
    change T.depth a < T.depth b at hab
    have hab_anc : T.Ancestor a b := hba_comp.resolve_right fun h => by
      have := T.depth_le_of_ancestor h; omega
    have hda_eq : d = a := by
      have had1 : T.Ancestor a d :=
        (T.ancestor_lca_iff).mpr ⟨T.ancestor_trans hab_anc (T.lca_ancestor_left c u₁), T.lca_ancestor_right u₁ u₂⟩
      have had2 : T.Ancestor d a := by
        rcases T.ancestor_total (T.lca_ancestor_left c u₁) (T.lca_ancestor_left c u₂) with hbd | hdb
        · have hbu2 : T.Ancestor b u₂ := T.ancestor_trans hbd (T.lca_ancestor_right c u₂)
          have hba := (T.ancestor_lca_iff).mpr ⟨T.lca_ancestor_right c u₁, hbu2⟩
          have hdb_le := T.depth_le_of_ancestor hba
          dsimp only [a, b] at hab; omega
        · exact (T.ancestor_lca_iff).mpr ⟨T.ancestor_trans hdb (T.lca_ancestor_right c u₁), T.lca_ancestor_right c u₂⟩
      exact T.ancestor_antisymm had2 had1
    refine ⟨⟨hab_anc, Or.inl (T.lca_ancestor_right c u₁)⟩,
      ⟨T.ancestor_refl b, Or.inl (T.lca_ancestor_left c u₁)⟩,
      ⟨hda_eq ▸ hab_anc, Or.inl (T.lca_ancestor_left c u₁)⟩⟩
  · -- `depth b ≤ depth a < depth d` ⇒ `a ≺ d`, `d ⪯ u₂`, `d ⪯ c`, and `b = a`!
    change ¬ T.depth a < T.depth b at hab
    change T.depth a < T.depth d at had
    have had_anc : T.Ancestor a d := hda_comp.resolve_right fun h => by
      have := T.depth_le_of_ancestor h; omega
    have hba_eq : b = a := by
      have hab1 : T.Ancestor a b :=
        (T.ancestor_lca_iff).mpr ⟨T.ancestor_trans had_anc (T.lca_ancestor_left c u₂), T.lca_ancestor_left u₁ u₂⟩
      have hab2 : T.Ancestor b a := by
        rcases T.ancestor_total (T.lca_ancestor_left c u₁) (T.lca_ancestor_left c u₂) with hbd | hdb
        · exact (T.ancestor_lca_iff).mpr ⟨T.lca_ancestor_right c u₁, T.ancestor_trans hbd (T.lca_ancestor_right c u₂)⟩
        · have hdu1 : T.Ancestor d u₁ := T.ancestor_trans hdb (T.lca_ancestor_right c u₁)
          have hda := (T.ancestor_lca_iff).mpr ⟨hdu1, T.lca_ancestor_right c u₂⟩
          have hdd_le := T.depth_le_of_ancestor hda
          dsimp only [a, d] at had hdd_le; omega
      exact T.ancestor_antisymm hab2 hab1
    refine ⟨⟨had_anc, Or.inr (T.lca_ancestor_right c u₂)⟩,
      ⟨hba_eq ▸ had_anc, Or.inl (T.lca_ancestor_left c u₂)⟩,
      ⟨T.ancestor_refl d, Or.inl (T.lca_ancestor_left c u₂)⟩⟩
  · -- `depth b ≤ depth a` and `depth d ≤ depth a` ⇒ `b ⪯ a` and `d ⪯ a`!
    change ¬ T.depth a < T.depth b at hab
    change ¬ T.depth a < T.depth d at had
    have hba_anc : T.Ancestor b a := by
      rcases hba_comp with h | h
      · exact (T.eq_of_ancestor_of_depth_eq h (by have := T.depth_le_of_ancestor h; omega)) ▸ T.ancestor_refl a
      · exact h
    have hda_anc : T.Ancestor d a := by
      rcases hda_comp with h | h
      · exact (T.eq_of_ancestor_of_depth_eq h (by have := T.depth_le_of_ancestor h; omega)) ▸ T.ancestor_refl a
      · exact h
    refine ⟨⟨T.ancestor_refl a, Or.inl (T.lca_ancestor_left u₁ u₂)⟩,
      ⟨hba_anc, Or.inr (T.lca_ancestor_left u₁ u₂)⟩,
      ⟨hda_anc, Or.inr (T.lca_ancestor_right u₁ u₂)⟩⟩

/-- In a tree `T`, a vertex `p ∉ C` can have at most ONE neighbor in a connected subset `C`! -/
lemma unique_neighbor_in_connected (T : RootedTree V) {C : Finset V}
    (hCconn : ∀ u ∈ C, ∀ v ∈ C, ∃ p : T.toSimpleGraph.Walk u v, ∀ w ∈ p.support, w ∈ C)
    {p x₁ x₂ : V} (hp : p ∉ C) (hx₁ : x₁ ∈ C) (hx₂ : x₂ ∈ C)
    (h1 : T.toSimpleGraph.Adj x₁ p) (h2 : T.toSimpleGraph.Adj x₂ p) : x₁ = x₂ := by
  by_contra hne
  obtain ⟨q, hqC⟩ := hCconn x₁ hx₁ x₂ hx₂
  -- Analyze the two edges `x₁ ~ p` and `x₂ ~ p`:
  rcases h1 with hpx1 | hpp1 <;> rcases h2 with hpx2 | hpp2
  · -- Both `x₁, x₂` are children of `p` (`x₁ ≠ x₂`), so `p = lca x₁ x₂` lies on `q`!
    have hlca : T.lca x₁ x₂ = p := by
      apply T.ancestor_antisymm
      · by_contra hnot
        have h1' := T.ancestor_parent_of_ne (T.lca_ancestor_left x₁ x₂)
          (fun h => hne (by
            have h2' : T.Ancestor x₁ x₂ := h ▸ T.lca_ancestor_right x₁ x₂
            have hd1 := T.depth_eq_succ_of_parent hpx1; have hd2 := T.depth_eq_succ_of_parent hpx2
            exact T.eq_of_ancestor_of_depth_eq h2' (by omega))) hpx1
        exact hnot h1'
      · exact (T.ancestor_lca_iff).mpr ⟨T.ancestor_of_parent hpx1, T.ancestor_of_parent hpx2⟩
    have hmem := walk_meets_on_tree_path T q (hlca ▸ T.ancestor_refl p) (Or.inl (T.ancestor_of_parent hpx1))
    exact hp (hqC p hmem)
  · -- `parent x₁ = some p` and `parent p = some x₂` ⇒ `p` strictly between `x₂` and `x₁`!
    have hnot : ¬ T.Ancestor p x₂ := fun h => by
      have := T.depth_le_of_ancestor h; have := T.depth_eq_succ_of_parent hpp2; omega
    exact hp (hqC p (walk_meets_of_ancestor_not_ancestor T (T.ancestor_of_parent hpx1) hnot q))
  · -- `parent p = some x₁` and `parent x₂ = some p` ⇒ `p` strictly between `x₁` and `x₂`!
    have hnot : ¬ T.Ancestor p x₁ := fun h => by
      have := T.depth_le_of_ancestor h; have := T.depth_eq_succ_of_parent hpp1; omega
    have hmem := walk_meets_of_ancestor_not_ancestor T (T.ancestor_of_parent hpx2) hnot q.reverse
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hmem
    exact hp (hqC p hmem)
  · -- Both `parent p = some x₁` and `parent p = some x₂` ⇒ `x₁ = x₂`!
    rw [hpp1] at hpp2; exact hne (Option.some.inj hpp2)

/-- At most ONE connected component of `T[S]` can have neighbors to BOTH distinct portals `p₁ ≠ p₂`! -/
lemma unique_comp_touching_both (T : RootedTree V) {S : Finset V} {p₁ p₂ : V}
    (hp₁ : p₁ ∉ S) (hp₂ : p₂ ∉ S) (hne_p : p₁ ≠ p₂)
    {C₁ C₂ : Finset V} (hC₁ : C₁ ∈ treeComps T S) (hC₂ : C₂ ∈ treeComps T S)
    (h11 : ∃ x ∈ C₁, T.toSimpleGraph.Adj x p₁) (h12 : ∃ x ∈ C₁, T.toSimpleGraph.Adj x p₂)
    (h21 : ∃ x ∈ C₂, T.toSimpleGraph.Adj x p₁) (h22 : ∃ x ∈ C₂, T.toSimpleGraph.Adj x p₂) :
    C₁ = C₂ := by
  by_contra hneC
  have hdisj : Disjoint C₁ C₂ := treeComps_pairwiseDisjoint T S hC₁ hC₂ hneC
  obtain ⟨u₁, hu₁S, rfl⟩ := Finset.mem_image.mp hC₁
  obtain ⟨u₂, hu₂S, rfl⟩ := Finset.mem_image.mp hC₂
  obtain ⟨x₁, hx₁, hadj11⟩ := h11
  obtain ⟨y₁, hy₁, hadj12⟩ := h12
  obtain ⟨x₂, hx₂, hadj21⟩ := h21
  obtain ⟨y₂, hy₂, hadj22⟩ := h22
  obtain ⟨_, q₁, hq₁⟩ := Finset.mem_filter.mp (treeComp_trans (treeComp_symm hx₁) hy₁)
  obtain ⟨_, q₂, hq₂⟩ := Finset.mem_filter.mp (treeComp_trans (treeComp_symm hx₂) hy₂)
  let w₁ : T.toSimpleGraph.Walk x₁ p₂ := q₁.concat hadj12
  let w₂ : T.toSimpleGraph.Walk x₂ p₂ := q₂.concat hadj22
  have hw1_np1 : p₁ ∉ w₁.support := by
    intro hmem
    rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hmem
    rcases hmem with h | h
    · exact hp₁ (hq₁ p₁ h)
    · exact hne_p h
  have hw2_np1 : p₁ ∉ w₂.support := by
    intro hmem
    rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hmem
    rcases hmem with h | h
    · exact hp₁ (hq₂ p₁ h)
    · exact hne_p h
  let q12 : T.toSimpleGraph.Walk x₁ x₂ := w₁.append w₂.reverse
  have hq12_np1 : p₁ ∉ q12.support := by
    intro hmem
    rw [SimpleGraph.Walk.support_append, List.mem_append] at hmem
    rcases hmem with h | h
    · exact hw1_np1 h
    · rw [SimpleGraph.Walk.support_reverse] at h
      exact hw2_np1 (List.mem_reverse.mp (List.mem_of_mem_tail h))
  -- Now `x₁ ≠ x₂` (since `C₁, C₂` disjoint), both adjacent to `p₁`, yet connected by `q12` avoiding `p₁`!
  have hx12_ne : x₁ ≠ x₂ := fun h => Finset.disjoint_left.mp hdisj hx₁ (h ▸ hx₂)
  set U := treeComp T (Finset.univ.erase p₁) x₁
  have hx1_er : x₁ ∈ Finset.univ.erase p₁ :=
    Finset.mem_erase.mpr ⟨fun h => hp₁ (h ▸ treeComp_subset hx₁), Finset.mem_univ _⟩
  have hx2_er : x₂ ∈ Finset.univ.erase p₁ :=
    Finset.mem_erase.mpr ⟨fun h => hp₁ (h ▸ treeComp_subset hx₂), Finset.mem_univ _⟩
  have hx1U : x₁ ∈ U := mem_treeComp_self hx1_er
  have hx2U : x₂ ∈ U := Finset.mem_filter.mpr ⟨hx2_er, q12, fun w hw =>
    Finset.mem_erase.mpr ⟨fun h => hq12_np1 (h ▸ hw), Finset.mem_univ _⟩⟩
  have hp1_notU : p₁ ∉ U := fun h => (Finset.mem_erase.mp (treeComp_subset h)).1 rfl
  have hU_conn : ∀ a ∈ U, ∀ b ∈ U, ∃ q : T.toSimpleGraph.Walk a b, ∀ w ∈ q.support, w ∈ U := by
    intro a ha b hb
    obtain ⟨_, q, hq⟩ := Finset.mem_filter.mp (treeComp_trans (treeComp_symm ha) hb)
    refine ⟨q, fun w hw => ?_⟩
    have ha_w : w ∈ treeComp T (Finset.univ.erase p₁) a :=
      Finset.mem_filter.mpr ⟨hq w hw, q.takeUntil w hw, fun z hz => hq z (SimpleGraph.Walk.support_takeUntil_subset_support q hw hz)⟩
    exact treeComp_trans ha ha_w
  exact hx12_ne (unique_neighbor_in_connected T hU_conn hp1_notU hx1U hx2U hadj11 hadj21)

end TreeTools

/-! ## Section 4: 2-Portal Balanced Decomposition and `[BH98, Lemma 2.2]` -/

section BuildShallow

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A 2-portal region `(S, P)` in a rooted tree `T`: `S` is nonempty, disjoint from `P`,
`|P| ≤ 2`, and every edge of `T` leaving `S` goes to `P`. -/
def IsPortalRegion (T : RootedTree V) (S P : Finset V) : Prop :=
  S.Nonempty ∧ Disjoint S P ∧ P.card ≤ 2 ∧
  ∀ u ∈ S, ∀ v : V, T.toSimpleGraph.Adj u v → v ∈ S ∪ P

/-- Height bound function `8 * log₂(m^3) + 1 + (if p = 2 then 6 else 0)` for `buildShallow`. -/
def shallowHeightBound (m p : ℕ) : ℕ :=
  8 * Nat.log 2 (m ^ 3) + 1 + if p = 2 then 6 else 0

/-- Size bound function `14 * m - 13 + (if p = 2 then 6 else 0)` for `buildShallow`. -/
def shallowSizeBound (m p : ℕ) : ℕ :=
  14 * m - 13 + if p = 2 then 6 else 0

lemma log2_cube_step_two_thirds {m m' : ℕ} (hm' : 1 ≤ m') (hle : m' ≤ 2 * m / 3) :
    Nat.log 2 (m' ^ 3) + 1 ≤ Nat.log 2 (m ^ 3) := by
  have h1 : 3 * m' ≤ 2 * m := by omega
  have h2 : 2 * m' ^ 3 ≤ m ^ 3 := by
    have hpow : (3 * m') ^ 3 ≤ (2 * m) ^ 3 := Nat.pow_le_pow_left h1 3
    rw [Nat.mul_pow, Nat.mul_pow] at hpow
    have h3 : 3 ^ 3 = 27 := by decide
    have h2' : 2 ^ 3 = 8 := by decide
    rw [h3, h2'] at hpow; omega
  have hpos : 0 < m' ^ 3 := Nat.pow_pos (by omega)
  calc Nat.log 2 (m' ^ 3) + 1 = Nat.log 2 (m' ^ 3 * 2) := by
        rw [Nat.log_mul_base (by decide) (by omega)]
    _ = Nat.log 2 (2 * m' ^ 3) := by rw [Nat.mul_comm]
    _ ≤ Nat.log 2 (m ^ 3) := Nat.log_mono_right h2

lemma log2_cube_step_half {m m' : ℕ} (hm' : 1 ≤ m') (hle : m' ≤ m / 2) :
    Nat.log 2 (m' ^ 3) + 3 ≤ Nat.log 2 (m ^ 3) := by
  have h1 : 2 * m' ≤ m := by omega
  have h2 : 8 * m' ^ 3 ≤ m ^ 3 := by
    have hpow : (2 * m') ^ 3 ≤ m ^ 3 := Nat.pow_le_pow_left h1 3
    rw [Nat.mul_pow] at hpow
    have h2' : 2 ^ 3 = 8 := by decide
    rw [h2'] at hpow; exact hpow
  have hpos : 0 < m' ^ 3 := Nat.pow_pos (by omega)
  have hmul : m' ^ 3 * 2 * 2 * 2 = 8 * m' ^ 3 := by omega
  calc Nat.log 2 (m' ^ 3) + 3 = Nat.log 2 (m' ^ 3 * 2 * 2 * 2) := by
        rw [Nat.log_mul_base (by decide) (by omega),
            Nat.log_mul_base (by decide) (by omega),
            Nat.log_mul_base (by decide) (by omega)]
    _ = Nat.log 2 (8 * m' ^ 3) := by rw [hmul]
    _ ≤ Nat.log 2 (m ^ 3) := Nat.log_mono_right h2

lemma log2_cube_le (m : ℕ) : Nat.log 2 (m ^ 3) ≤ 3 * Nat.log 2 m + 3 := by
  by_cases hm : m = 0
  · subst hm; simp
  · have hlt : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by decide) m
    have hpow : m ^ 3 < (2 ^ (Nat.log 2 m + 1)) ^ 3 := Nat.pow_lt_pow_left hlt (by decide)
    rw [← pow_mul] at hpow
    have hpos : m ^ 3 ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (Nat.pos_of_ne_zero hm))
    have hle : Nat.log 2 (m ^ 3) < (Nat.log 2 m + 1) * 3 :=
      (Nat.log_lt_iff_lt_pow (by decide) hpos).mpr hpow
    omega

/-- Separation property for a portal region `(S, P)` in a valid `RootedTD`: any vertex appearing
in both `D.bags S` and `D.bags Q` (for `Q` disjoint from `S`) must appear in `D.bags P`! -/
lemma mem_bags_portal_of_in_and_out {G : SimpleGraph ℕ} {VG : Finset ℕ}
    {D : RootedTD V} (hD : D.IsRootedTD G VG) {S P Q : Finset V}
    (hreg : IsPortalRegion D.tree S P) (hdisj : Disjoint S Q)
    {v : ℕ} (hvS : v ∈ D.bags S) (hvQ : v ∈ D.bags Q) : v ∈ D.bags P := by
  obtain ⟨s, hsS, hvs⟩ := (D.mem_bags_iff).mp hvS
  obtain ⟨q, hqQ, hvq⟩ := (D.mem_bags_iff).mp hvQ
  have hvVG : v ∈ VG := hD.1 s hvs
  obtain ⟨w⟩ := (hD.2.2.2 v hvVG).preconnected ⟨s, hvs⟩ ⟨q, hvq⟩
  let p : D.tree.toSimpleGraph.Walk s q := w.map (SimpleGraph.Embedding.induce _).toHom
  have hpv : ∀ z ∈ p.support, v ∈ D.bag z := fun z hz => RootedTD.mem_pred_of_mem_support_induce w hz
  have hq_notS : q ∉ S := Finset.disjoint_right.mp hdisj hqQ
  suffices h : ∀ {a b : V} (r : D.tree.toSimpleGraph.Walk a b), b = q →
      a ∈ S → (∀ z ∈ r.support, v ∈ D.bag z) → ∃ x ∈ P, v ∈ D.bag x by
    obtain ⟨x, hxP, hvx⟩ := h p rfl hsS hpv
    exact (D.mem_bags_iff).mpr ⟨x, hxP, hvx⟩
  intro a b r hbq ha hr
  induction r with
  | nil => rw [hbq] at ha; exact absurd ha hq_notS
  | @cons x y _ hxy rest ih =>
    by_cases hyS : y ∈ S
    · exact ih hbq hyS (fun z hz => hr z (List.mem_cons_of_mem _ hz))
    · have hyP : y ∈ P := (Finset.mem_union.mp (hreg.2.2.2 x ha y hxy)).resolve_left hyS
      exact ⟨y, hyP, hr y (List.mem_cons_of_mem _ rest.start_mem_support)⟩

/-- Helper: building a valid `BTree` by combining a list of recursive sub-results for pairwise-disjoint
portal subregions `(S_i, P_i)` under root bag `B = D.bags R`. -/
private lemma combine_subregions {G : SimpleGraph ℕ} {VG : Finset ℕ} {k' : ℕ}
    {D : RootedTD V} (hD : D.IsRootedTD G VG) (hW : D.WidthAtMost k')
    {S P R : Finset V} (hP_sub_R : P ⊆ R) (hR_sub : R ⊆ S ∪ P) (hR_card : R.card ≤ 3)
    (subs : List (Finset V × Finset V × BTree))
    (hcover : ∀ u ∈ S, u ∈ R ∨ ∃ x ∈ subs, u ∈ x.1)
    (hsub_valid : ∀ x ∈ subs,
      IsPortalRegion D.tree x.1 x.2.1 ∧
      x.1 ⊆ S ∧ x.2.1 ⊆ R ∧ Disjoint x.1 R ∧
      x.2.2.AllBags (fun B => B.card ≤ 3 * k' + 3 ∧ B ⊆ D.bags (x.1 ∪ x.2.1)) ∧
      D.bags x.2.1 ⊆ x.2.2.rootBag ∧
      (∀ u ∈ x.1, x.2.2.ExistsBag (fun B => D.bag u ⊆ B)) ∧
      x.2.2.ConnectedBags)
    (hsub_pw : subs.Pairwise fun x y => Disjoint x.1 y.1) :
    let t := BTree.attachList (D.bags R) (subs.map fun x => x.2.2)
    t.AllBags (fun B => B.card ≤ 3 * k' + 3 ∧ B ⊆ D.bags (S ∪ P)) ∧
    D.bags P ⊆ t.rootBag ∧
    (∀ u ∈ S, t.ExistsBag (fun B => D.bag u ⊆ B)) ∧
    t.ConnectedBags := by
  intro t
  have hB_card : (D.bags R).card ≤ 3 * k' + 3 := by
    have h1 : (D.bags R).card ≤ ∑ u ∈ R, (D.bag u).card := Finset.card_biUnion_le
    have h2 : ∑ u ∈ R, (D.bag u).card ≤ ∑ _u ∈ R, (k' + 1) := Finset.sum_le_sum fun u _ => hW u
    simp only [Finset.sum_const, smul_eq_mul] at h2
    calc (D.bags R).card ≤ R.card * (k' + 1) := le_trans h1 h2
      _ ≤ 3 * (k' + 1) := Nat.mul_le_mul_right _ hR_card
      _ = 3 * k' + 3 := by omega
  have hB_sub : D.bags R ⊆ D.bags (S ∪ P) := fun v hv => by
    obtain ⟨u, huR, hvu⟩ := (D.mem_bags_iff).mp hv
    exact (D.mem_bags_iff).mpr ⟨u, hR_sub huR, hvu⟩
  have hchild_verts : ∀ x ∈ subs, x.2.2.allVerts ⊆ D.bags (x.1 ∪ x.2.1) := by
    intro x hx v hv
    obtain ⟨i, hi⟩ := (BTree.mem_allVerts_iff x.2.2 v).mp hv
    exact (BTree.allBags_bagAt x.2.2 (hsub_valid x hx).2.2.2.2.1 i).2 hi
  have hsub_disj : ∀ i j (hi : i < subs.length) (hj : j < subs.length), i ≠ j →
      Disjoint subs[i].1 subs[j].1 := by
    intro i j hi hj hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact List.pairwise_iff_getElem.mp hsub_pw i j hi hj hlt
    · exact (List.pairwise_iff_getElem.mp hsub_pw j i hj hi hgt).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply BTree.attachList_allBags ⟨hB_card, hB_sub⟩
    intro c hc
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
    have hxv := hsub_valid x hx
    have hsub_u : x.1 ∪ x.2.1 ⊆ S ∪ P :=
      Finset.union_subset (hxv.2.1.trans Finset.subset_union_left) (hxv.2.2.1.trans hR_sub)
    have hmono : ∀ (b : BTree), b.AllBags (fun B => B.card ≤ 3 * k' + 3 ∧ B ⊆ D.bags (x.1 ∪ x.2.1)) →
        b.AllBags (fun B => B.card ≤ 3 * k' + 3 ∧ B ⊆ D.bags (S ∪ P)) := by
      intro b hb
      induction b with
      | leaf B => exact ⟨hb.1, fun v hv => by obtain ⟨u, hu, hvu⟩ := (D.mem_bags_iff).mp (hb.2 hv); exact (D.mem_bags_iff).mpr ⟨u, hsub_u hu, hvu⟩⟩
      | unary B c ih => exact ⟨⟨hb.1.1, fun v hv => by obtain ⟨u, hu, hvu⟩ := (D.mem_bags_iff).mp (hb.1.2 hv); exact (D.mem_bags_iff).mpr ⟨u, hsub_u hu, hvu⟩⟩, ih hb.2⟩
      | binary B l r ihl ihr => exact ⟨⟨hb.1.1, fun v hv => by obtain ⟨u, hu, hvu⟩ := (D.mem_bags_iff).mp (hb.1.2 hv); exact (D.mem_bags_iff).mpr ⟨u, hsub_u hu, hvu⟩⟩, ihl hb.2.1, ihr hb.2.2⟩
    exact hmono x.2.2 hxv.2.2.2.2.1
  · rw [BTree.attachList_rootBag]
    intro v hv
    obtain ⟨u, huP, hvu⟩ := (D.mem_bags_iff).mp hv
    exact (D.mem_bags_iff).mpr ⟨u, hP_sub_R huP, hvu⟩
  · intro u huS
    rcases hcover u huS with huR | ⟨x, hx, hux⟩
    · apply BTree.attachList_existsBag_of_root
      intro v hv; exact (D.mem_bags_iff).mpr ⟨u, huR, hv⟩
    · exact BTree.attachList_existsBag_of_child (List.mem_map.mpr ⟨x, hx, rfl⟩)
        ((hsub_valid x hx).2.2.2.2.2.2.1 u hux)
  · apply BTree.attachList_connectedBags
    · intro c hc; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc; exact (hsub_valid x hx).2.2.2.2.2.2.2
    · intro c hc v hvR hvc
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
      have hxv := hsub_valid x hx
      have hv_x := hchild_verts x hx hvc
      obtain ⟨u, hu, hvu⟩ := (D.mem_bags_iff).mp hv_x
      rcases Finset.mem_union.mp hu with huS | huP
      · exact hxv.2.2.2.2.2.1 (mem_bags_portal_of_in_and_out hD hxv.1 hxv.2.2.2.1 ((D.mem_bags_iff).mpr ⟨u, huS, hvu⟩) hvR)
      · exact hxv.2.2.2.2.2.1 ((D.mem_bags_iff).mpr ⟨u, huP, hvu⟩)
    · intro i j hi hj hne v hvi hvj
      rw [List.length_map] at hi hj
      simp only [List.getElem_map] at hvi hvj
      have hxi := hsub_valid subs[i] (List.getElem_mem hi)
      have hxj := hsub_valid subs[j] (List.getElem_mem hj)
      have hvi' := hchild_verts subs[i] (List.getElem_mem hi) hvi
      have hvj' := hchild_verts subs[j] (List.getElem_mem hj) hvj
      obtain ⟨ui, hui, hvui⟩ := (D.mem_bags_iff).mp hvi'
      obtain ⟨uj, huj, hvuj⟩ := (D.mem_bags_iff).mp hvj'
      rcases Finset.mem_union.mp hui with huiS | huiP
      · have hdisj_i : Disjoint subs[i].1 (subs[j].1 ∪ subs[j].2.1) :=
          Finset.disjoint_union_right.mpr ⟨hsub_disj i j hi hj hne, Disjoint.mono_right hxj.2.2.1 hxi.2.2.2.1⟩
        have hv_Pi := mem_bags_portal_of_in_and_out hD hxi.1 hdisj_i
          ((D.mem_bags_iff).mpr ⟨ui, huiS, hvui⟩) ((D.mem_bags_iff).mpr ⟨uj, huj, hvuj⟩)
        obtain ⟨p, hp, hvp⟩ := (D.mem_bags_iff).mp hv_Pi
        exact (D.mem_bags_iff).mpr ⟨p, hxi.2.2.1 hp, hvp⟩
      · exact (D.mem_bags_iff).mpr ⟨ui, hxi.2.2.1 huiP, hvui⟩

private lemma list_pairwise_of_len_le_one {α : Type*} {R : α → α → Prop} {l : List α}
    (h : l.length ≤ 1) : l.Pairwise R := by
  cases l with
  | nil => exact List.Pairwise.nil
  | cons a t => cases t with | nil => simp | cons b _ => simp at h

set_option maxHeartbeats 800000 in
/-- **Main recursive construction for `[BH98, Lemma 2.2]`:**
For any 2-portal region `(S, P)` in a width-`k'` `RootedTD D` of `(G, VG)`, there exists a
`BTree` `t` with width `≤ 3k' + 2`, `D.bags P ⊆ t.rootBag`, covering every `D.bag u` (`u ∈ S`),
satisfying `t.ConnectedBags`, with `t.height ≤ shallowHeightBound S.card P.card` and
`t.size ≤ shallowSizeBound S.card P.card`. -/
theorem exists_shallow_btree {G : SimpleGraph ℕ} {VG : Finset ℕ} {k' : ℕ}
    (D : RootedTD V) (hD : D.IsRootedTD G VG) (hW : D.WidthAtMost k') :
    ∀ (S P : Finset V), IsPortalRegion D.tree S P →
      ∃ t : BTree,
        t.AllBags (fun B => B.card ≤ 3 * k' + 3 ∧ B ⊆ D.bags (S ∪ P)) ∧
        D.bags P ⊆ t.rootBag ∧
        (∀ u ∈ S, t.ExistsBag (fun B => D.bag u ⊆ B)) ∧
        t.ConnectedBags ∧
        t.height ≤ shallowHeightBound S.card P.card ∧
        t.size ≤ shallowSizeBound S.card P.card := by
  suffices h : ∀ n : ℕ, ∀ S P : Finset V, 3 * S.card + P.card ≤ n → IsPortalRegion D.tree S P →
      ∃ t : BTree,
        t.AllBags (fun B => B.card ≤ 3 * k' + 3 ∧ B ⊆ D.bags (S ∪ P)) ∧
        D.bags P ⊆ t.rootBag ∧
        (∀ u ∈ S, t.ExistsBag (fun B => D.bag u ⊆ B)) ∧
        t.ConnectedBags ∧
        t.height ≤ shallowHeightBound S.card P.card ∧
        t.size ≤ shallowSizeBound S.card P.card from
    fun S P hreg => h (3 * S.card + P.card) S P le_rfl hreg
  intro n
  induction n with
  | zero => intro S P hle hreg; exfalso; have := hreg.1.card_pos; omega
  | succ n ih =>
    intro S P hle hreg
    have hSpos : 1 ≤ S.card := hreg.1.card_pos
    have hPcard : P.card ≤ 2 := hreg.2.2.1
    by_cases hS1 : S.card = 1
    · refine ⟨BTree.leaf (D.bags (S ∪ P)), ?_, ?_, ?_, trivial, ?_, ?_⟩
      · refine ⟨?_, Finset.Subset.refl _⟩
        have h1 : (D.bags (S ∪ P)).card ≤ ∑ u ∈ S ∪ P, (D.bag u).card := Finset.card_biUnion_le
        have h2 : ∑ u ∈ S ∪ P, (D.bag u).card ≤ (S ∪ P).card * (k' + 1) := by
          calc ∑ u ∈ S ∪ P, (D.bag u).card ≤ ∑ _u ∈ S ∪ P, (k' + 1) := Finset.sum_le_sum fun u _ => hW u
            _ = (S ∪ P).card * (k' + 1) := by simp
        have h3 : (S ∪ P).card ≤ 3 := le_trans (Finset.card_union_le S P) (by omega)
        calc (D.bags (S ∪ P)).card ≤ (S ∪ P).card * (k' + 1) := le_trans h1 h2
          _ ≤ 3 * (k' + 1) := Nat.mul_le_mul_right _ h3
          _ = 3 * k' + 3 := by omega
      · intro v hv; obtain ⟨u, huP, hvu⟩ := (D.mem_bags_iff).mp hv
        exact (D.mem_bags_iff).mpr ⟨u, Finset.mem_union_right _ huP, hvu⟩
      · intro u huS v hv; exact (D.mem_bags_iff).mpr ⟨u, Finset.mem_union_left _ huS, hv⟩
      · simp [BTree.height, shallowHeightBound, hS1]
      · simp [BTree.size, shallowSizeBound, hS1]
    · have hS2 : 2 ≤ S.card := by omega
      by_cases hP1 : P.card ≤ 1
      · have hP_ne2 : P.card ≠ 2 := by omega
        by_cases hbig : ∃ C ∈ treeComps D.tree S, S.card / 2 < C.card
        · obtain ⟨C₀, hC₀_mem, hC₀_big⟩ := hbig
          obtain ⟨u₀, hu₀S, rfl⟩ := Finset.mem_image.mp hC₀_mem
          set C₀ := treeComp D.tree S u₀
          have hC₀_ne : C₀.Nonempty := ⟨u₀, mem_treeComp_self hu₀S⟩
          have hC₀_conn : ∀ a ∈ C₀, ∀ b ∈ C₀, ∃ q : D.tree.toSimpleGraph.Walk a b, ∀ z ∈ q.support, z ∈ C₀ := by
            intro a ha b hb
            obtain ⟨_, q, hq⟩ := Finset.mem_filter.mp (treeComp_trans (treeComp_symm ha) hb)
            refine ⟨q, fun z hz => treeComp_trans ha (Finset.mem_filter.mpr ⟨hq z hz,
              q.takeUntil z hz, fun y hy => hq y (SimpleGraph.Walk.support_takeUntil_subset_support q hz hy)⟩)⟩
          obtain ⟨w, hwC₀, hw_cent⟩ := exists_tree_centroid D.tree hC₀_ne hC₀_conn
          have hwS : w ∈ S := treeComp_subset hwC₀
          set S' := S.erase w
          set P' := insert w P
          have hS'_card : S'.card = S.card - 1 := Finset.card_erase_of_mem hwS
          have hP'_card : P'.card ≤ 2 := le_trans (Finset.card_insert_le w P) (by omega)
          have hdisj_S'P' : Disjoint S' P' := by
            rw [Finset.disjoint_insert_right]
            exact ⟨Finset.notMem_erase w S, Disjoint.mono_left (Finset.erase_subset w S) hreg.2.1⟩
          have hreg_S' : IsPortalRegion D.tree S' P' := by
            refine ⟨Finset.card_pos.mp (by omega), hdisj_S'P', hP'_card, fun a ha b hab => ?_⟩
            have haS : a ∈ S := (Finset.mem_erase.mp ha).2
            rcases Finset.mem_union.mp (hreg.2.2.2 a haS b hab) with hbS | hbP
            · by_cases hbw : b = w
              · exact Finset.mem_union_right _ (hbw ▸ Finset.mem_insert_self w P)
              · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hbw, hbS⟩)
            · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem hbP)
          by_cases hS'1 : S'.card = 1
          · obtain ⟨t', ht'_bags, ht'_root, ht'_cov, ht'_conn, ht'_h, ht'_sz⟩ :=
              ih S' P' (by omega) hreg_S'
            have hcomb := combine_subregions hD hW (Finset.subset_insert w P)
              (Finset.insert_subset (Finset.mem_union_left _ hwS) Finset.subset_union_right)
              (le_trans hP'_card (by decide)) [(S', P', t')]
              (fun u huS => by
                by_cases huw : u = w
                · exact Or.inl (huw ▸ Finset.mem_insert_self w P)
                · exact Or.inr ⟨(S', P', t'), by simp, Finset.mem_erase.mpr ⟨huw, huS⟩⟩)
              (fun x hx => by
                simp only [List.mem_singleton] at hx; subst hx
                exact ⟨hreg_S', Finset.erase_subset w S, Finset.Subset.refl _, hdisj_S'P',
                  ht'_bags, ht'_root, ht'_cov, ht'_conn⟩)
              (by simp)
            refine ⟨BTree.attachList (D.bags P') [t'], hcomb.1, hcomb.2.1, hcomb.2.2.1, hcomb.2.2.2, ?_, ?_⟩
            · have hlog := log2_cube_step_two_thirds (m := S.card) (m' := S'.card) (by omega) (by omega)
              have hh := BTree.attachList_height (D.bags P') [t'] t'.height (by simp)
              simp only [List.length_singleton, shallowHeightBound, hP_ne2, ↓reduceIte] at hh ht'_h ⊢
              split_ifs at ht'_h <;> omega
            · have hsz := BTree.attachList_size (D.bags P') [t']
              simp only [List.length_singleton, List.map_singleton, List.sum_singleton,
                shallowSizeBound, hP_ne2, ↓reduceIte] at hsz ht'_sz ⊢
              split_ifs at ht'_sz <;> omega
          · have hcomp_le : ∀ K ∈ treeComps D.tree S', K.card ≤ S.card / 2 := by
              intro K hK
              obtain ⟨u, huS', rfl⟩ := Finset.mem_image.mp hK
              by_cases huC : u ∈ C₀
              · have hsub : treeComp D.tree S' u ⊆ treeComp D.tree (C₀.erase w) u := by
                  intro v hv
                  obtain ⟨hvS', q, hq⟩ := Finset.mem_filter.mp hv
                  have hqC : ∀ z ∈ q.support, z ∈ C₀.erase w := by
                    intro z hz
                    refine Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (hq z hz)).1, ?_⟩
                    exact treeComp_trans huC (Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp (hq z hz)).2,
                      q.takeUntil z hz, fun y hy => (Finset.mem_erase.mp (hq y (SimpleGraph.Walk.support_takeUntil_subset_support q hz hy))).2⟩)
                  exact Finset.mem_filter.mpr ⟨hqC v q.end_mem_support, q, hqC⟩
                exact le_trans (Finset.card_le_card hsub)
                  (le_trans (hw_cent u (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp huS').1, huC⟩))
                    (Nat.div_le_div_right (Finset.card_le_card treeComp_subset)))
              · have hsub : treeComp D.tree S' u ⊆ S \ C₀ := by
                  intro v hv
                  obtain ⟨hvS', q, hq⟩ := Finset.mem_filter.mp hv
                  refine Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hvS').2, fun hvC => huC ?_⟩
                  exact treeComp_trans hvC (Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp huS').2, q.reverse,
                    fun z hz => (Finset.mem_erase.mp (hq z (by rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz))).2⟩)
                have hsdiff : (S \ C₀).card = S.card - C₀.card := Finset.card_sdiff_of_subset treeComp_subset
                have := Finset.card_le_card hsub; omega
            have hsplit : ∃ S₁ S₂ : Finset V,
                S₁ ∪ S₂ = S' ∧ Disjoint S₁ S₂ ∧
                IsPortalRegion D.tree S₁ P' ∧ IsPortalRegion D.tree S₂ P' ∧
                S₁.card ≤ 2 * S.card / 3 ∧ S₂.card ≤ 2 * S.card / 3 := by
              have hreg_of_sub : ∀ 𝒟 ⊆ treeComps D.tree S', 𝒟.Nonempty →
                  IsPortalRegion D.tree (𝒟.biUnion id) P' := by
                intro 𝒟 h𝒟 h𝒟ne
                obtain ⟨K₀, hK₀⟩ := h𝒟ne
                obtain ⟨u₀', hu₀', rfl⟩ := Finset.mem_image.mp (h𝒟 hK₀)
                have hsubS' : 𝒟.biUnion id ⊆ S' := fun z hz => by
                  obtain ⟨K, hK, hzK⟩ := Finset.mem_biUnion.mp hz
                  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (h𝒟 hK); exact treeComp_subset hzK
                refine ⟨⟨u₀', Finset.mem_biUnion.mpr ⟨_, hK₀, mem_treeComp_self hu₀'⟩⟩,
                  Disjoint.mono_left hsubS' hdisj_S'P', hP'_card, fun a ha b hab => ?_⟩
                obtain ⟨K, hK, haK⟩ := Finset.mem_biUnion.mp ha
                obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (h𝒟 hK)
                rcases Finset.mem_union.mp (hreg_S'.2.2.2 a (treeComp_subset haK) b hab) with hbS' | hbP'
                · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨_, hK, treeComp_adj_closed haK hbS' hab⟩)
                · exact Finset.mem_union_right _ hbP'
              by_cases hKbig : ∃ K ∈ treeComps D.tree S', S'.card / 2 < K.card
              · obtain ⟨K, hK, hKgt⟩ := hKbig
                have hKle : K.card ≤ S.card / 2 := hcomp_le K hK
                have h𝒟₂_ne : ((treeComps D.tree S').erase K).Nonempty := by
                  by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
                  have hEq : treeComps D.tree S' = {K} := by rw [← Finset.insert_erase hK, hemp]; rfl
                  have hKS' : K = S' := by have := treeComps_biUnion D.tree S'; rw [hEq] at this; simpa using this
                  rw [hKS'] at hKle; omega
                let 𝒟₁ : Finset (Finset V) := {K}
                let 𝒟₂ := (treeComps D.tree S').erase K
                have hunion : 𝒟₁.biUnion id ∪ 𝒟₂.biUnion id = S' := by
                  rw [← Finset.union_biUnion, Finset.singleton_union, Finset.insert_erase hK, treeComps_biUnion]
                have hdisj12 : Disjoint (𝒟₁.biUnion id) (𝒟₂.biUnion id) := by
                  rw [Finset.disjoint_biUnion_left]
                  intro A hA; rw [Finset.disjoint_biUnion_right]; intro B hB
                  exact treeComps_pairwiseDisjoint D.tree S' (by rwa [Finset.mem_singleton.mp hA])
                    (Finset.mem_of_mem_erase hB) (fun h => (Finset.mem_erase.mp hB).1 (h.symm.trans (Finset.mem_singleton.mp hA)))
                have hsum : (𝒟₁.biUnion id).card + (𝒟₂.biUnion id).card = S'.card := by
                  rw [← Finset.card_union_of_disjoint hdisj12, hunion]
                have h1 : (𝒟₁.biUnion id).card = K.card := by simp [𝒟₁]
                exact ⟨𝒟₁.biUnion id, 𝒟₂.biUnion id, hunion, hdisj12,
                  hreg_of_sub 𝒟₁ (Finset.singleton_subset_iff.mpr hK) (Finset.singleton_nonempty K),
                  hreg_of_sub 𝒟₂ (Finset.erase_subset K _) h𝒟₂_ne, by omega, by omega⟩
              · push Not at hKbig
                have hne_comps : ∀ K ∈ treeComps D.tree S', K.Nonempty := fun K hK => by
                  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hK; exact ⟨u, mem_treeComp_self hu⟩
                obtain ⟨𝒟₁, 𝒟₂, hun, hdj, hne1, hne2, hc1, hc2⟩ :=
                  partition_two_thirds (treeComps D.tree S') hne_comps (treeComps_pairwiseDisjoint D.tree S')
                    (by rw [treeComps_biUnion]; omega) (by rw [treeComps_biUnion]; exact hKbig)
                rw [treeComps_biUnion] at hc1 hc2
                have hunion : 𝒟₁.biUnion id ∪ 𝒟₂.biUnion id = S' := by
                  rw [← Finset.union_biUnion, hun, treeComps_biUnion]
                have hdisj12 : Disjoint (𝒟₁.biUnion id) (𝒟₂.biUnion id) := by
                  rw [Finset.disjoint_biUnion_left]; intro A hA
                  rw [Finset.disjoint_biUnion_right]; intro B hB
                  exact treeComps_pairwiseDisjoint D.tree S' (hun ▸ Finset.mem_union_left _ hA)
                    (hun ▸ Finset.mem_union_right _ hB) (fun h => Finset.disjoint_left.mp hdj hA (h ▸ hB))
                exact ⟨𝒟₁.biUnion id, 𝒟₂.biUnion id, hunion, hdisj12,
                  hreg_of_sub 𝒟₁ (hun ▸ Finset.subset_union_left) hne1,
                  hreg_of_sub 𝒟₂ (hun ▸ Finset.subset_union_right) hne2, by omega, by omega⟩
            obtain ⟨S₁, S₂, hun12, hdj12, hreg1, hreg2, hc1, hc2⟩ := hsplit
            have hsum12 : S₁.card + S₂.card = S'.card := by rw [← Finset.card_union_of_disjoint hdj12, hun12]
            obtain ⟨t₁, ht1_b, ht1_r, ht1_c, ht1_k, ht1_h, ht1_sz⟩ := ih S₁ P' (by have := hreg2.1.card_pos; omega) hreg1
            obtain ⟨t₂, ht2_b, ht2_r, ht2_c, ht2_k, ht2_h, ht2_sz⟩ := ih S₂ P' (by have := hreg1.1.card_pos; omega) hreg2
            have hcomb := combine_subregions hD hW (Finset.subset_insert w P)
              (Finset.insert_subset (Finset.mem_union_left _ hwS) Finset.subset_union_right)
              (le_trans hP'_card (by decide))
              [(S₁, P', t₁), (S₂, P', t₂)]
              (fun u huS => by
                by_cases huw : u = w
                · exact Or.inl (huw ▸ Finset.mem_insert_self w P)
                · have huS' : u ∈ S₁ ∪ S₂ := by rw [hun12]; exact Finset.mem_erase.mpr ⟨huw, huS⟩
                  rcases Finset.mem_union.mp huS' with h1 | h2
                  · exact Or.inr ⟨(S₁, P', t₁), by simp, h1⟩
                  · exact Or.inr ⟨(S₂, P', t₂), by simp, h2⟩)
              (fun x hx => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                rcases hx with rfl | rfl
                · exact ⟨hreg1, (hun12 ▸ Finset.subset_union_left).trans (Finset.erase_subset w S),
                    Finset.Subset.refl _, Disjoint.mono_left (hun12 ▸ Finset.subset_union_left) hdisj_S'P',
                    ht1_b, ht1_r, ht1_c, ht1_k⟩
                · exact ⟨hreg2, (hun12 ▸ Finset.subset_union_right).trans (Finset.erase_subset w S),
                    Finset.Subset.refl _, Disjoint.mono_left (hun12 ▸ Finset.subset_union_right) hdisj_S'P',
                    ht2_b, ht2_r, ht2_c, ht2_k⟩)
              (by simp [hdj12])
            refine ⟨BTree.attachList (D.bags P') [t₁, t₂], hcomb.1, hcomb.2.1, hcomb.2.2.1, hcomb.2.2.2, ?_, ?_⟩
            · have hl1 := log2_cube_step_two_thirds hreg1.1.card_pos hc1
              have hl2 := log2_cube_step_two_thirds hreg2.1.card_pos hc2
              change 1 + max t₁.height (1 + t₂.height) ≤ shallowHeightBound S.card P.card
              simp only [shallowHeightBound, hP_ne2, ↓reduceIte] at ht1_h ht2_h ⊢
              split_ifs at ht1_h ht2_h <;> omega
            · change 1 + t₁.size + (1 + t₂.size) ≤ shallowSizeBound S.card P.card
              simp only [shallowSizeBound, hP_ne2, ↓reduceIte] at ht1_sz ht2_sz ⊢
              have := hreg1.1.card_pos; have := hreg2.1.card_pos
              split_ifs at ht1_sz ht2_sz <;> omega
        · push Not at hbig
          have hne_comps : ∀ K ∈ treeComps D.tree S, K.Nonempty := fun K hK => by
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hK; exact ⟨u, mem_treeComp_self hu⟩
          obtain ⟨𝒟₁, 𝒟₂, hun, hdj, hne1, hne2, hc1, hc2⟩ :=
            partition_two_thirds (treeComps D.tree S) hne_comps (treeComps_pairwiseDisjoint D.tree S)
              (by rw [treeComps_biUnion]; exact hS2) (by rw [treeComps_biUnion]; exact hbig)
          rw [treeComps_biUnion] at hc1 hc2
          have hreg_of_sub : ∀ 𝒟 ⊆ treeComps D.tree S, 𝒟.Nonempty →
              IsPortalRegion D.tree (𝒟.biUnion id) P := by
            intro 𝒟 h𝒟 h𝒟ne
            obtain ⟨K₀, hK₀⟩ := h𝒟ne
            obtain ⟨u₀', hu₀', rfl⟩ := Finset.mem_image.mp (h𝒟 hK₀)
            have hsubS : 𝒟.biUnion id ⊆ S := fun z hz => by
              obtain ⟨K, hK, hzK⟩ := Finset.mem_biUnion.mp hz
              obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (h𝒟 hK); exact treeComp_subset hzK
            refine ⟨⟨u₀', Finset.mem_biUnion.mpr ⟨_, hK₀, mem_treeComp_self hu₀'⟩⟩,
              Disjoint.mono_left hsubS hreg.2.1, hPcard, fun a ha b hab => ?_⟩
            obtain ⟨K, hK, haK⟩ := Finset.mem_biUnion.mp ha
            obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (h𝒟 hK)
            rcases Finset.mem_union.mp (hreg.2.2.2 a (treeComp_subset haK) b hab) with hbS | hbP
            · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨_, hK, treeComp_adj_closed haK hbS hab⟩)
            · exact Finset.mem_union_right _ hbP
          set S₁ := 𝒟₁.biUnion id
          set S₂ := 𝒟₂.biUnion id
          have hun12 : S₁ ∪ S₂ = S := by rw [← Finset.union_biUnion, hun, treeComps_biUnion]
          have hdj12 : Disjoint S₁ S₂ := by
            rw [Finset.disjoint_biUnion_left]; intro A hA
            rw [Finset.disjoint_biUnion_right]; intro B hB
            exact treeComps_pairwiseDisjoint D.tree S (hun ▸ Finset.mem_union_left _ hA)
              (hun ▸ Finset.mem_union_right _ hB) (fun h => Finset.disjoint_left.mp hdj hA (h ▸ hB))
          have hreg1 := hreg_of_sub 𝒟₁ (hun ▸ Finset.subset_union_left) hne1
          have hreg2 := hreg_of_sub 𝒟₂ (hun ▸ Finset.subset_union_right) hne2
          have hsum12 : S₁.card + S₂.card = S.card := by rw [← Finset.card_union_of_disjoint hdj12, hun12]
          obtain ⟨t₁, ht1_b, ht1_r, ht1_c, ht1_k, ht1_h, ht1_sz⟩ := ih S₁ P (by have := hreg2.1.card_pos; omega) hreg1
          obtain ⟨t₂, ht2_b, ht2_r, ht2_c, ht2_k, ht2_h, ht2_sz⟩ := ih S₂ P (by have := hreg1.1.card_pos; omega) hreg2
          have hcomb := combine_subregions hD hW (Finset.Subset.refl P) Finset.subset_union_right (by omega)
            [(S₁, P, t₁), (S₂, P, t₂)]
            (fun u huS => by
              have hu12 : u ∈ S₁ ∪ S₂ := by rw [hun12]; exact huS
              rcases Finset.mem_union.mp hu12 with h1 | h2
              · exact Or.inr ⟨(S₁, P, t₁), by simp, h1⟩
              · exact Or.inr ⟨(S₂, P, t₂), by simp, h2⟩)
            (fun x hx => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl
              · exact ⟨hreg1, hun12 ▸ Finset.subset_union_left, Finset.Subset.refl _,
                  Disjoint.mono_left (hun12 ▸ Finset.subset_union_left) hreg.2.1, ht1_b, ht1_r, ht1_c, ht1_k⟩
              · exact ⟨hreg2, hun12 ▸ Finset.subset_union_right, Finset.Subset.refl _,
                  Disjoint.mono_left (hun12 ▸ Finset.subset_union_right) hreg.2.1, ht2_b, ht2_r, ht2_c, ht2_k⟩)
            (by simp [hdj12])
          refine ⟨BTree.attachList (D.bags P) [t₁, t₂], hcomb.1, hcomb.2.1, hcomb.2.2.1, hcomb.2.2.2, ?_, ?_⟩
          · have hl1 := log2_cube_step_two_thirds hreg1.1.card_pos hc1
            have hl2 := log2_cube_step_two_thirds hreg2.1.card_pos hc2
            change 1 + max t₁.height (1 + t₂.height) ≤ shallowHeightBound S.card P.card
            simp only [shallowHeightBound, hP_ne2, ↓reduceIte] at ht1_h ht2_h ⊢
            dsimp only [S₁, S₂] at ht1_h ht2_h; omega
          · change 1 + t₁.size + (1 + t₂.size) ≤ shallowSizeBound S.card P.card
            simp only [shallowSizeBound, hP_ne2, ↓reduceIte] at ht1_sz ht2_sz ⊢
            have := hreg1.1.card_pos; have := hreg2.1.card_pos; omega
      · -- **Case 2 (`P.card = 2`, say `P = {p₁, p₂}`):**
        have hP2 : P.card = 2 := by omega
        obtain ⟨p₁, p₂, hne_p, rfl⟩ := Finset.card_eq_two.mp hP2
        have hp₁_notS : p₁ ∉ S := Finset.disjoint_right.mp hreg.2.1 (by simp)
        have hp₂_notS : p₂ ∉ S := Finset.disjoint_right.mp hreg.2.1 (by simp)
        by_cases hboth : ∃ C ∈ treeComps D.tree S,
            (∃ x ∈ C, D.tree.toSimpleGraph.Adj x p₁) ∧ (∃ x ∈ C, D.tree.toSimpleGraph.Adj x p₂)
        · -- Subcase 2b: unique component `C₀` touches both `p₁` and `p₂`!
          obtain ⟨C₀, hC₀_mem, ⟨u₁, hu₁C, hadj1⟩, ⟨u₂, hu₂C, hadj2⟩⟩ := hboth
          obtain ⟨u₀, hu₀S, rfl⟩ := Finset.mem_image.mp hC₀_mem
          set C₀ := treeComp D.tree S u₀
          have hC₀_ne : C₀.Nonempty := ⟨u₀, mem_treeComp_self hu₀S⟩
          have hC₀_conn : ∀ a ∈ C₀, ∀ b ∈ C₀, ∃ q : D.tree.toSimpleGraph.Walk a b, ∀ z ∈ q.support, z ∈ C₀ := by
            intro a ha b hb
            obtain ⟨_, q, hq⟩ := Finset.mem_filter.mp (treeComp_trans (treeComp_symm ha) hb)
            refine ⟨q, fun z hz => treeComp_trans ha (Finset.mem_filter.mpr ⟨hq z hz,
              q.takeUntil z hz, fun y hy => hq y (SimpleGraph.Walk.support_takeUntil_subset_support q hz hy)⟩)⟩
          obtain ⟨c, hcC, hc_cent⟩ := exists_tree_centroid D.tree hC₀_ne hC₀_conn
          set w := treeMedian D.tree u₁ u₂ c
          have hpaths := treeMedian_on_paths D.tree u₁ u₂ c
          have hwC : w ∈ C₀ := by
            obtain ⟨q, hqC⟩ := hC₀_conn u₁ hu₁C u₂ hu₂C
            exact hqC w (walk_meets_on_tree_path D.tree q hpaths.1.1 hpaths.1.2)
          have hwS : w ∈ S := treeComp_subset hwC
          let compsOut := (treeComps D.tree S).erase C₀
          let 𝒟_S1 := compsOut.filter fun K => ∃ x ∈ K, D.tree.toSimpleGraph.Adj x p₁
          let 𝒟_S2 := compsOut.filter fun K => ¬ ∃ x ∈ K, D.tree.toSimpleGraph.Adj x p₁
          let S₁ := 𝒟_S1.biUnion id
          let S₂ := 𝒟_S2.biUnion id
          let A₀ : Finset V := if u₁ = w then ∅ else treeComp D.tree (C₀.erase w) u₁
          let B₀ : Finset V := if u₂ = w then ∅ else treeComp D.tree (C₀.erase w) u₂
          let M₀ : Finset V := (C₀.erase w) \ (A₀ ∪ B₀)
          have hAB_disj : Disjoint A₀ B₀ := by
            dsimp only [A₀, B₀]
            split_ifs with h1 h2
            · exact Finset.disjoint_empty_left _
            · exact Finset.disjoint_empty_left _
            · exact Finset.disjoint_empty_right _
            · rw [Finset.disjoint_left]
              intro z hzA hzB
              obtain ⟨_, q, hq⟩ := Finset.mem_filter.mp (treeComp_trans hzA (treeComp_symm hzB))
              have hmem := walk_meets_on_tree_path D.tree q hpaths.1.1 hpaths.1.2
              exact (Finset.mem_erase.mp (hq w hmem)).1 rfl
          have hA_card : A₀.card ≤ S.card / 2 := by
            dsimp only [A₀]; split_ifs with h1
            · simp
            · by_cases hcw : c = w
              · rw [← hcw]
                exact le_trans (hc_cent u₁ (Finset.mem_erase.mpr ⟨hcw ▸ h1, hu₁C⟩))
                  (Nat.div_le_div_right (Finset.card_le_card treeComp_subset))
              · have hc_notA : c ∉ treeComp D.tree (C₀.erase w) u₁ := by
                  intro hcA
                  obtain ⟨_, q, hq⟩ := Finset.mem_filter.mp hcA
                  have hmem := walk_meets_on_tree_path D.tree q.reverse hpaths.2.1.1 hpaths.2.1.2
                  rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hmem
                  exact (Finset.mem_erase.mp (hq w hmem)).1 rfl
                have hsub : treeComp D.tree (C₀.erase w) u₁ ⊆ treeComp D.tree (C₀.erase c) u₁ := by
                  intro z hz
                  obtain ⟨hzE, q, hq⟩ := Finset.mem_filter.mp hz
                  refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun hzc => hc_notA (hzc ▸ hz), (Finset.mem_erase.mp hzE).2⟩,
                    q, fun y hy => Finset.mem_erase.mpr ⟨fun hyc => hc_notA (treeComp_trans (mem_treeComp_self (Finset.mem_erase.mpr ⟨h1, hu₁C⟩))
                      (Finset.mem_filter.mpr ⟨hq y hy, q.takeUntil y hy, fun r hr => hq r (SimpleGraph.Walk.support_takeUntil_subset_support q hy hr)⟩) |> fun h => hyc ▸ h),
                      (Finset.mem_erase.mp (hq y hy)).2⟩⟩
                have hu1_ne_c : u₁ ≠ c := fun h => hc_notA (h ▸ mem_treeComp_self (Finset.mem_erase.mpr ⟨h1, hu₁C⟩))
                exact le_trans (Finset.card_le_card hsub)
                  (le_trans (hc_cent u₁ (Finset.mem_erase.mpr ⟨hu1_ne_c, hu₁C⟩))
                    (Nat.div_le_div_right (Finset.card_le_card treeComp_subset)))
          have hB_card : B₀.card ≤ S.card / 2 := by
            dsimp only [B₀]; split_ifs with h2
            · simp
            · by_cases hcw : c = w
              · rw [← hcw]
                exact le_trans (hc_cent u₂ (Finset.mem_erase.mpr ⟨hcw ▸ h2, hu₂C⟩))
                  (Nat.div_le_div_right (Finset.card_le_card treeComp_subset))
              · have hc_notB : c ∉ treeComp D.tree (C₀.erase w) u₂ := by
                  intro hcB
                  obtain ⟨_, q, hq⟩ := Finset.mem_filter.mp hcB
                  have hmem := walk_meets_on_tree_path D.tree q.reverse hpaths.2.2.1 hpaths.2.2.2
                  rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hmem
                  exact (Finset.mem_erase.mp (hq w hmem)).1 rfl
                have hsub : treeComp D.tree (C₀.erase w) u₂ ⊆ treeComp D.tree (C₀.erase c) u₂ := by
                  intro z hz
                  obtain ⟨hzE, q, hq⟩ := Finset.mem_filter.mp hz
                  refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun hzc => hc_notB (hzc ▸ hz), (Finset.mem_erase.mp hzE).2⟩,
                    q, fun y hy => Finset.mem_erase.mpr ⟨fun hyc => hc_notB (treeComp_trans (mem_treeComp_self (Finset.mem_erase.mpr ⟨h2, hu₂C⟩))
                      (Finset.mem_filter.mpr ⟨hq y hy, q.takeUntil y hy, fun r hr => hq r (SimpleGraph.Walk.support_takeUntil_subset_support q hy hr)⟩) |> fun h => hyc ▸ h),
                      (Finset.mem_erase.mp (hq y hy)).2⟩⟩
                have hu2_ne_c : u₂ ≠ c := fun h => hc_notB (h ▸ mem_treeComp_self (Finset.mem_erase.mpr ⟨h2, hu₂C⟩))
                exact le_trans (Finset.card_le_card hsub)
                  (le_trans (hc_cent u₂ (Finset.mem_erase.mpr ⟨hu2_ne_c, hu₂C⟩))
                    (Nat.div_le_div_right (Finset.card_le_card treeComp_subset)))
          set R : Finset V := {w, p₁, p₂}
          have hR_card : R.card ≤ 3 := le_trans (Finset.card_insert_le _ _) (by have := Finset.card_le_two (a := p₁) (b := p₂); omega)
          have hR_sub : R ⊆ S ∪ {p₁, p₂} := by
            intro x hx; simp only [R, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl
            · exact Finset.mem_union_left _ hwS
            · exact Finset.mem_union_right _ (by simp)
            · exact Finset.mem_union_right _ (by simp)
          have hS1_sub_out : S₁ ⊆ S \ C₀ := fun z hz => by
            obtain ⟨K, hK, hzK⟩ := Finset.mem_biUnion.mp hz
            have hKe := (Finset.mem_filter.mp hK).1
            obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hKe)
            exact Finset.mem_sdiff.mpr ⟨treeComp_subset hzK, fun hzC =>
              (Finset.mem_erase.mp hKe).1 ((treeComp_eq_of_mem hzK).symm.trans (treeComp_eq_of_mem hzC))⟩
          have hS2_sub_out : S₂ ⊆ S \ C₀ := fun z hz => by
            obtain ⟨K, hK, hzK⟩ := Finset.mem_biUnion.mp hz
            have hKe := (Finset.mem_filter.mp hK).1
            obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hKe)
            exact Finset.mem_sdiff.mpr ⟨treeComp_subset hzK, fun hzC =>
              (Finset.mem_erase.mp hKe).1 ((treeComp_eq_of_mem hzK).symm.trans (treeComp_eq_of_mem hzC))⟩
          have hS12_disj : Disjoint S₁ S₂ := by
            rw [Finset.disjoint_biUnion_left]; intro A hA; rw [Finset.disjoint_biUnion_right]; intro B hB
            have hneAB : A ≠ B := fun h => (Finset.mem_filter.mp hB).2 (h ▸ (Finset.mem_filter.mp hA).2)
            exact treeComps_pairwiseDisjoint D.tree S (Finset.mem_of_mem_erase (Finset.mem_filter.mp hA).1)
              (Finset.mem_of_mem_erase (Finset.mem_filter.mp hB).1) hneAB
          have hA_sub : A₀ ⊆ C₀.erase w := by dsimp only [A₀]; split_ifs <;> [exact Finset.empty_subset _; exact treeComp_subset]
          have hB_sub : B₀ ⊆ C₀.erase w := by dsimp only [B₀]; split_ifs <;> [exact Finset.empty_subset _; exact treeComp_subset]
          have hM_sub : M₀ ⊆ C₀.erase w := Finset.sdiff_subset
          have hS1_edges : ∀ a ∈ S₁, ∀ b, D.tree.toSimpleGraph.Adj a b → b ∈ S₁ ∪ {p₁} := by
            intro a ha b hab
            obtain ⟨K, hK, haK⟩ := Finset.mem_biUnion.mp ha
            obtain ⟨hKe, hKp1⟩ := Finset.mem_filter.mp hK
            obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hKe)
            rcases Finset.mem_union.mp (hreg.2.2.2 a (treeComp_subset haK) b hab) with hbS | hbP
            · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨_, hK, treeComp_adj_closed haK hbS hab⟩)
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hbP
              rcases hbP with rfl | rfl
              · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
              · exfalso
                have hEq := unique_comp_touching_both D.tree hp₁_notS hp₂_notS hne_p
                  (Finset.mem_of_mem_erase hKe) hC₀_mem hKp1 ⟨a, haK, hab⟩ ⟨u₁, hu₁C, hadj1⟩ ⟨u₂, hu₂C, hadj2⟩
                exact (Finset.mem_erase.mp hKe).1 hEq
          have hS2_edges : ∀ a ∈ S₂, ∀ b, D.tree.toSimpleGraph.Adj a b → b ∈ S₂ ∪ {p₂} := by
            intro a ha b hab
            obtain ⟨K, hK, haK⟩ := Finset.mem_biUnion.mp ha
            obtain ⟨hKe, hKnp1⟩ := Finset.mem_filter.mp hK
            obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hKe)
            rcases Finset.mem_union.mp (hreg.2.2.2 a (treeComp_subset haK) b hab) with hbS | hbP
            · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨_, hK, treeComp_adj_closed haK hbS hab⟩)
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hbP
              rcases hbP with rfl | rfl
              · exact absurd ⟨a, haK, hab⟩ hKnp1
              · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
          have hA_edges : ∀ a ∈ A₀, ∀ b, D.tree.toSimpleGraph.Adj a b → b ∈ A₀ ∪ {p₁, w} := by
            intro a ha b hab
            have hne1 : u₁ ≠ w := by intro h; simp [A₀, h] at ha
            have haA : a ∈ treeComp D.tree (C₀.erase w) u₁ := by simpa [A₀, hne1] using ha
            have haC : a ∈ C₀ := (Finset.mem_erase.mp (treeComp_subset haA)).2
            rcases Finset.mem_union.mp (hreg.2.2.2 a (treeComp_subset haC) b hab) with hbS | hbP
            · have hbC : b ∈ C₀ := treeComp_adj_closed haC hbS hab
              by_cases hbw : b = w
              · exact Finset.mem_union_right _ (by simp [hbw])
              · exact Finset.mem_union_left _ (by simp only [A₀, hne1, ↓reduceIte]; exact treeComp_adj_closed haA (Finset.mem_erase.mpr ⟨hbw, hbC⟩) hab)
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hbP
              rcases hbP with rfl | rfl
              · exact Finset.mem_union_right _ (by simp)
              · exfalso
                have hau2 : a = u₂ := unique_neighbor_in_connected D.tree hC₀_conn
                  (fun h => hp₂_notS (treeComp_subset h)) haC hu₂C hab hadj2
                rw [hau2] at haA
                obtain ⟨_, q, hq⟩ := Finset.mem_filter.mp haA
                exact (Finset.mem_erase.mp (hq w (walk_meets_on_tree_path D.tree q hpaths.1.1 hpaths.1.2))).1 rfl
          have hB_edges : ∀ a ∈ B₀, ∀ b, D.tree.toSimpleGraph.Adj a b → b ∈ B₀ ∪ {p₂, w} := by
            intro a ha b hab
            have hne2 : u₂ ≠ w := by intro h; simp [B₀, h] at ha
            have haB : a ∈ treeComp D.tree (C₀.erase w) u₂ := by simpa [B₀, hne2] using ha
            have haC : a ∈ C₀ := (Finset.mem_erase.mp (treeComp_subset haB)).2
            rcases Finset.mem_union.mp (hreg.2.2.2 a (treeComp_subset haC) b hab) with hbS | hbP
            · have hbC : b ∈ C₀ := treeComp_adj_closed haC hbS hab
              by_cases hbw : b = w
              · exact Finset.mem_union_right _ (by simp [hbw])
              · exact Finset.mem_union_left _ (by simp only [B₀, hne2, ↓reduceIte]; exact treeComp_adj_closed haB (Finset.mem_erase.mpr ⟨hbw, hbC⟩) hab)
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hbP
              rcases hbP with rfl | rfl
              · exfalso
                have hau1 : a = u₁ := unique_neighbor_in_connected D.tree hC₀_conn
                  (fun h => hp₁_notS (treeComp_subset h)) haC hu₁C hab hadj1
                rw [hau1] at haB
                obtain ⟨_, q, hq⟩ := Finset.mem_filter.mp haB
                have hmem := walk_meets_on_tree_path D.tree q.reverse hpaths.1.1 hpaths.1.2
                rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hmem
                exact (Finset.mem_erase.mp (hq w hmem)).1 rfl
              · exact Finset.mem_union_right _ (by simp)
          have hM_edges : ∀ a ∈ M₀, ∀ b, D.tree.toSimpleGraph.Adj a b → b ∈ M₀ ∪ {w} := by
            intro a ha b hab
            obtain ⟨haE, haNotAB⟩ := Finset.mem_sdiff.mp ha
            have haC : a ∈ C₀ := (Finset.mem_erase.mp haE).2
            rcases Finset.mem_union.mp (hreg.2.2.2 a (treeComp_subset haC) b hab) with hbS | hbP
            · have hbC : b ∈ C₀ := treeComp_adj_closed haC hbS hab
              by_cases hbw : b = w
              · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hbw)
              · apply Finset.mem_union_left
                refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hbw, hbC⟩, fun hbAB => haNotAB ?_⟩
                rcases Finset.mem_union.mp hbAB with hbA | hbB
                · apply Finset.mem_union_left
                  have hne1 : u₁ ≠ w := by intro h; simp [A₀, h] at hbA
                  simp only [A₀, hne1, ↓reduceIte] at hbA ⊢
                  exact treeComp_adj_closed hbA haE hab.symm
                · apply Finset.mem_union_right
                  have hne2 : u₂ ≠ w := by intro h; simp [B₀, h] at hbB
                  simp only [B₀, hne2, ↓reduceIte] at hbB ⊢
                  exact treeComp_adj_closed hbB haE hab.symm
            · exfalso
              simp only [Finset.mem_insert, Finset.mem_singleton] at hbP
              rcases hbP with rfl | rfl
              · have hau1 : a = u₁ := unique_neighbor_in_connected D.tree hC₀_conn
                  (fun h => hp₁_notS (treeComp_subset h)) haC hu₁C hab hadj1
                subst hau1
                have hne1 : a ≠ w := (Finset.mem_erase.mp haE).1
                exact haNotAB (Finset.mem_union_left _ (by simp only [A₀, hne1, ↓reduceIte]; exact mem_treeComp_self haE))
              · have hau2 : a = u₂ := unique_neighbor_in_connected D.tree hC₀_conn
                  (fun h => hp₂_notS (treeComp_subset h)) haC hu₂C hab hadj2
                subst hau2
                have hne2 : a ≠ w := (Finset.mem_erase.mp haE).1
                exact haNotAB (Finset.mem_union_right _ (by simp only [B₀, hne2, ↓reduceIte]; exact mem_treeComp_self haE))
          let mkSub : ∀ (X Q : Finset V), X ⊆ S.erase w → Q ⊆ R → Disjoint X R → Q.card ≤ 2 →
              (∀ a ∈ X, ∀ b, D.tree.toSimpleGraph.Adj a b → b ∈ X ∪ Q) →
              (Q.card ≤ 1 ∨ X.card ≤ S.card / 2) →
              { l : List (Finset V × Finset V × BTree) //
                (∀ x ∈ l, x.1 = X ∧ x.2.1 = Q ∧
                  IsPortalRegion D.tree x.1 x.2.1 ∧ x.1 ⊆ S ∧ x.2.1 ⊆ R ∧ Disjoint x.1 R ∧
                  x.2.2.AllBags (fun B => B.card ≤ 3 * k' + 3 ∧ B ⊆ D.bags (x.1 ∪ x.2.1)) ∧
                  D.bags x.2.1 ⊆ x.2.2.rootBag ∧
                  (∀ u ∈ x.1, x.2.2.ExistsBag (fun B => D.bag u ⊆ B)) ∧
                  x.2.2.ConnectedBags ∧
                  x.2.2.height ≤ 8 * Nat.log 2 (S.card ^ 3) + 1 ∧
                  x.2.2.size ≤ 14 * x.1.card - 7) ∧
                (∀ u ∈ X, ∃ x ∈ l, u ∈ x.1) ∧
                l.length ≤ 1 ∧
                (l.map fun x => x.2.2.size).sum + 7 * l.length ≤ 14 * X.card } :=
            fun X Q hXS hQR hXR hQc hXe hshrink => by
              by_cases hneX : X.Nonempty
              · have hregX : IsPortalRegion D.tree X Q := ⟨hneX, Disjoint.mono_right hQR hXR, hQc, hXe⟩
                have hXlt : X.card < S.card := lt_of_le_of_lt (Finset.card_le_card hXS) (Finset.card_erase_lt_of_mem hwS)
                have hXn : 3 * X.card + Q.card ≤ n := by rw [Finset.card_pair hne_p] at hle; omega
                let res := ih X Q hXn hregX
                let tX := res.choose
                have hsp := res.choose_spec
                have hh_le : tX.height ≤ 8 * Nat.log 2 (S.card ^ 3) + 1 := by
                  rcases hshrink with hQ1 | hXh
                  · have hne2 : Q.card ≠ 2 := by omega
                    have hmono : Nat.log 2 (X.card ^ 3) ≤ Nat.log 2 (S.card ^ 3) :=
                      Nat.log_mono_right (Nat.pow_le_pow_left (le_of_lt hXlt) 3)
                    have hsp_h : tX.height ≤ shallowHeightBound X.card Q.card := hsp.2.2.2.2.1
                    simp only [shallowHeightBound, hne2, ↓reduceIte] at hsp_h
                    omega
                  · have hlog := log2_cube_step_half hneX.card_pos hXh
                    have hsp_h : tX.height ≤ shallowHeightBound X.card Q.card := hsp.2.2.2.2.1
                    simp only [shallowHeightBound] at hsp_h
                    by_cases hQ2 : Q.card = 2
                    · simp only [hQ2, ↓reduceIte] at hsp_h; omega
                    · simp only [hQ2, ↓reduceIte] at hsp_h; omega
                have hsz_le : tX.size ≤ 14 * X.card - 7 := by
                  have hsp_s : tX.size ≤ shallowSizeBound X.card Q.card := hsp.2.2.2.2.2
                  simp only [shallowSizeBound] at hsp_s
                  have := hneX.card_pos
                  by_cases hQ2 : Q.card = 2
                  · simp only [hQ2, ↓reduceIte] at hsp_s; omega
                  · simp only [hQ2, ↓reduceIte] at hsp_s; omega
                exact ⟨[(X, Q, tX)],
                  fun x hx => by
                    simp only [List.mem_singleton] at hx; subst hx
                    exact ⟨rfl, rfl, hregX, hXS.trans (Finset.erase_subset w S), hQR, hXR,
                      hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, hh_le, hsz_le⟩,
                  fun u hu => ⟨(X, Q, tX), List.mem_singleton_self _, hu⟩,
                  by simp, by have := hneX.card_pos; simp; omega⟩
              · exact ⟨[], (fun _ h => by cases h), (fun u hu => absurd ⟨u, hu⟩ hneX), by simp, by simp⟩
          have hS1_er : S₁ ⊆ S.erase w := fun z hz => Finset.mem_erase.mpr
            ⟨fun hzw => (Finset.mem_sdiff.mp (hS1_sub_out hz)).2 (hzw ▸ hwC), (Finset.mem_sdiff.mp (hS1_sub_out hz)).1⟩
          have hS2_er : S₂ ⊆ S.erase w := fun z hz => Finset.mem_erase.mpr
            ⟨fun hzw => (Finset.mem_sdiff.mp (hS2_sub_out hz)).2 (hzw ▸ hwC), (Finset.mem_sdiff.mp (hS2_sub_out hz)).1⟩
          have hA_er : A₀ ⊆ S.erase w := hA_sub.trans (Finset.erase_subset_erase w treeComp_subset)
          have hB_er : B₀ ⊆ S.erase w := hB_sub.trans (Finset.erase_subset_erase w treeComp_subset)
          have hM_er : M₀ ⊆ S.erase w := hM_sub.trans (Finset.erase_subset_erase w treeComp_subset)
          have hdisj_R : ∀ X ⊆ S.erase w, Disjoint X R := fun X hX => by
            rw [Finset.disjoint_right]; intro r hr hrX
            simp only [R, Finset.mem_insert, Finset.mem_singleton] at hr
            rcases hr with rfl | rfl | rfl
            · exact (Finset.mem_erase.mp (hX hrX)).1 rfl
            · exact hp₁_notS (Finset.mem_of_mem_erase (hX hrX))
            · exact hp₂_notS (Finset.mem_of_mem_erase (hX hrX))
          obtain ⟨l1, hp1⟩ := mkSub S₁ {p₁} hS1_er (by intro z hz; simp [R, Finset.mem_singleton.mp hz]) (hdisj_R S₁ hS1_er) (by simp) hS1_edges (Or.inl (by simp))
          obtain ⟨l2, hp2⟩ := mkSub S₂ {p₂} hS2_er (by intro z hz; simp [R, Finset.mem_singleton.mp hz]) (hdisj_R S₂ hS2_er) (by simp) hS2_edges (Or.inl (by simp))
          obtain ⟨l3, hp3⟩ := mkSub M₀ {w} hM_er (by intro z hz; simp [R, Finset.mem_singleton.mp hz]) (hdisj_R M₀ hM_er) (by simp) hM_edges (Or.inl (by simp))
          obtain ⟨l4, hp4⟩ := mkSub A₀ {p₁, w} hA_er (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> simp [R]) (hdisj_R A₀ hA_er) Finset.card_le_two hA_edges (Or.inr hA_card)
          obtain ⟨l5, hp5⟩ := mkSub B₀ {p₂, w} hB_er (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> simp [R]) (hdisj_R B₀ hB_er) Finset.card_le_two hB_edges (Or.inr hB_card)
          let subs := l1 ++ l2 ++ l3 ++ l4 ++ l5
          have hdisj_out_C : Disjoint (S \ C₀) (C₀.erase w) :=
            Disjoint.mono_right (Finset.erase_subset w C₀) disjoint_sdiff_self_left
          have hdisj_M_A : Disjoint M₀ A₀ := Disjoint.mono_right Finset.subset_union_left disjoint_sdiff_self_left
          have hdisj_M_B : Disjoint M₀ B₀ := Disjoint.mono_right Finset.subset_union_right disjoint_sdiff_self_left
          have hOut_un : S₁ ∪ S₂ = S \ C₀ := by
            ext z; constructor
            · intro hz; rcases Finset.mem_union.mp hz with h | h
              · exact hS1_sub_out h
              · exact hS2_sub_out h
            · intro hz; obtain ⟨hzS, hzNotC⟩ := Finset.mem_sdiff.mp hz
              have hKz : treeComp D.tree S z ∈ compsOut :=
                Finset.mem_erase.mpr ⟨fun h => hzNotC (h ▸ mem_treeComp_self hzS), Finset.mem_image_of_mem _ hzS⟩
              by_cases h : ∃ x ∈ treeComp D.tree S z, D.tree.toSimpleGraph.Adj x p₁
              · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨_, Finset.mem_filter.mpr ⟨hKz, h⟩, mem_treeComp_self hzS⟩)
              · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_, Finset.mem_filter.mpr ⟨hKz, h⟩, mem_treeComp_self hzS⟩)
          have hC_un : M₀ ∪ (A₀ ∪ B₀) = C₀.erase w :=
            Finset.sdiff_union_of_subset (Finset.union_subset hA_sub hB_sub)
          have hsum5 : S₁.card + S₂.card + M₀.card + A₀.card + B₀.card = S.card - 1 := by
            have hC_card : M₀.card + A₀.card + B₀.card = (C₀.erase w).card := by
              rw [← hC_un, Finset.card_union_of_disjoint disjoint_sdiff_self_left,
                  Finset.card_union_of_disjoint hAB_disj]; omega
            have hOut_card : S₁.card + S₂.card = (S \ C₀).card := by
              rw [← Finset.card_union_of_disjoint hS12_disj, hOut_un]
            have hC_er_card : (C₀.erase w).card + 1 = C₀.card := Finset.card_erase_add_one hwC
            have hS_split : (S \ C₀).card + C₀.card = S.card :=
              Finset.card_sdiff_add_card_eq_card treeComp_subset
            omega
          have hsub_pw : subs.Pairwise fun x y => Disjoint x.1 y.1 := by
            simp only [subs, List.pairwise_append, List.mem_append, and_assoc]
            refine ⟨list_pairwise_of_len_le_one hp1.2.2.1, list_pairwise_of_len_le_one hp2.2.2.1,
              fun x hx y hy => (hp1.1 x hx).1.symm ▸ (hp2.1 y hy).1.symm ▸ hS12_disj,
              list_pairwise_of_len_le_one hp3.2.2.1,
              fun x hx y hy => by
                rw [(hp3.1 y hy).1]
                rcases hx with hx | hx
                · rw [(hp1.1 x hx).1]; exact Disjoint.mono hS1_sub_out hM_sub hdisj_out_C
                · rw [(hp2.1 x hx).1]; exact Disjoint.mono hS2_sub_out hM_sub hdisj_out_C,
              list_pairwise_of_len_le_one hp4.2.2.1,
              fun x hx y hy => by
                rw [(hp4.1 y hy).1]
                rcases hx with (hx | hx) | hx
                · rw [(hp1.1 x hx).1]; exact Disjoint.mono hS1_sub_out hA_sub hdisj_out_C
                · rw [(hp2.1 x hx).1]; exact Disjoint.mono hS2_sub_out hA_sub hdisj_out_C
                · rw [(hp3.1 x hx).1]; exact hdisj_M_A,
              list_pairwise_of_len_le_one hp5.2.2.1,
              fun x hx y hy => by
                rw [(hp5.1 y hy).1]
                rcases hx with ((hx | hx) | hx) | hx
                · rw [(hp1.1 x hx).1]; exact Disjoint.mono hS1_sub_out hB_sub hdisj_out_C
                · rw [(hp2.1 x hx).1]; exact Disjoint.mono hS2_sub_out hB_sub hdisj_out_C
                · rw [(hp3.1 x hx).1]; exact hdisj_M_B
                · rw [(hp4.1 x hx).1]; exact hAB_disj⟩
          have hP_sub_R : ({p₁, p₂} : Finset V) ⊆ R := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> simp [R]
          have hcomb := combine_subregions hD hW hP_sub_R hR_sub hR_card subs
            (fun u huS => by
              by_cases huw : u = w
              · exact Or.inl (by simp [R, huw])
              · by_cases huC : u ∈ C₀
                · rcases Finset.mem_union.mp (hC_un.symm ▸ Finset.mem_erase.mpr ⟨huw, huC⟩) with huM | huAB
                  · obtain ⟨x, hx, hux⟩ := hp3.2.1 u huM; exact Or.inr ⟨x, by simp [subs, hx], hux⟩
                  · rcases Finset.mem_union.mp huAB with huA | huB
                    · obtain ⟨x, hx, hux⟩ := hp4.2.1 u huA; exact Or.inr ⟨x, by simp [subs, hx], hux⟩
                    · obtain ⟨x, hx, hux⟩ := hp5.2.1 u huB; exact Or.inr ⟨x, by simp [subs, hx], hux⟩
                · rcases Finset.mem_union.mp (hOut_un.symm ▸ Finset.mem_sdiff.mpr ⟨huS, huC⟩) with hu1 | hu2
                  · obtain ⟨x, hx, hux⟩ := hp1.2.1 u hu1; exact Or.inr ⟨x, by simp [subs, hx], hux⟩
                  · obtain ⟨x, hx, hux⟩ := hp2.2.1 u hu2; exact Or.inr ⟨x, by simp [subs, hx], hux⟩)
            (fun x hx => by
              simp only [subs, List.mem_append] at hx
              rcases hx with (((hx | hx) | hx) | hx) | hx
              · exact (hp1.1 x hx).2.2.1 |> fun h1 => ⟨h1, (hp1.1 x hx).2.2.2.1, (hp1.1 x hx).2.2.2.2.1,
                  (hp1.1 x hx).2.2.2.2.2.1, (hp1.1 x hx).2.2.2.2.2.2.1, (hp1.1 x hx).2.2.2.2.2.2.2.1,
                  (hp1.1 x hx).2.2.2.2.2.2.2.2.1, (hp1.1 x hx).2.2.2.2.2.2.2.2.2.1⟩
              · exact ⟨(hp2.1 x hx).2.2.1, (hp2.1 x hx).2.2.2.1, (hp2.1 x hx).2.2.2.2.1,
                  (hp2.1 x hx).2.2.2.2.2.1, (hp2.1 x hx).2.2.2.2.2.2.1, (hp2.1 x hx).2.2.2.2.2.2.2.1,
                  (hp2.1 x hx).2.2.2.2.2.2.2.2.1, (hp2.1 x hx).2.2.2.2.2.2.2.2.2.1⟩
              · exact ⟨(hp3.1 x hx).2.2.1, (hp3.1 x hx).2.2.2.1, (hp3.1 x hx).2.2.2.2.1,
                  (hp3.1 x hx).2.2.2.2.2.1, (hp3.1 x hx).2.2.2.2.2.2.1, (hp3.1 x hx).2.2.2.2.2.2.2.1,
                  (hp3.1 x hx).2.2.2.2.2.2.2.2.1, (hp3.1 x hx).2.2.2.2.2.2.2.2.2.1⟩
              · exact ⟨(hp4.1 x hx).2.2.1, (hp4.1 x hx).2.2.2.1, (hp4.1 x hx).2.2.2.2.1,
                  (hp4.1 x hx).2.2.2.2.2.1, (hp4.1 x hx).2.2.2.2.2.2.1, (hp4.1 x hx).2.2.2.2.2.2.2.1,
                  (hp4.1 x hx).2.2.2.2.2.2.2.2.1, (hp4.1 x hx).2.2.2.2.2.2.2.2.2.1⟩
              · exact ⟨(hp5.1 x hx).2.2.1, (hp5.1 x hx).2.2.2.1, (hp5.1 x hx).2.2.2.2.1,
                  (hp5.1 x hx).2.2.2.2.2.1, (hp5.1 x hx).2.2.2.2.2.2.1, (hp5.1 x hx).2.2.2.2.2.2.2.1,
                  (hp5.1 x hx).2.2.2.2.2.2.2.2.1, (hp5.1 x hx).2.2.2.2.2.2.2.2.2.1⟩)
            hsub_pw
          refine ⟨BTree.attachList (D.bags R) (subs.map fun x => x.2.2),
            hcomb.1, hcomb.2.1, hcomb.2.2.1, hcomb.2.2.2, ?_, ?_⟩
          · have hlen5 : subs.length ≤ 5 := by
              simp only [subs, List.length_append]
              have := hp1.2.2.1; have := hp2.2.2.1; have := hp3.2.2.1; have := hp4.2.2.1; have := hp5.2.2.1; omega
            have hh := BTree.attachList_height (D.bags R) (subs.map fun x => x.2.2) (8 * Nat.log 2 (S.card ^ 3) + 1)
              (fun c hc => by
                obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
                simp only [subs, List.mem_append] at hx
                rcases hx with (((hx | hx) | hx) | hx) | hx
                · exact (hp1.1 x hx).2.2.2.2.2.2.2.2.2.2.1
                · exact (hp2.1 x hx).2.2.2.2.2.2.2.2.2.2.1
                · exact (hp3.1 x hx).2.2.2.2.2.2.2.2.2.2.1
                · exact (hp4.1 x hx).2.2.2.2.2.2.2.2.2.2.1
                · exact (hp5.1 x hx).2.2.2.2.2.2.2.2.2.2.1)
            rw [List.length_map] at hh
            simp only [shallowHeightBound, Finset.card_pair hne_p, ↓reduceIte]; omega
          · have hsz := BTree.attachList_size (D.bags R) (subs.map fun x => x.2.2)
            rw [List.length_map, List.map_map] at hsz
            have hsum_sz : (subs.map (fun x => x.2.2.size)).sum + 7 * subs.length ≤ 14 * (S.card - 1) := by
              simp only [subs, List.map_append, List.sum_append, List.length_append]
              have := hp1.2.2.2; have := hp2.2.2.2; have := hp3.2.2.2; have := hp4.2.2.2; have := hp5.2.2.2; omega
            simp only [shallowSizeBound, Finset.card_pair hne_p, ↓reduceIte]
            have hlen_le : max 1 subs.length ≤ 1 + subs.length := by omega
            have hcomp_eq : (BTree.size ∘ fun x : Finset V × Finset V × BTree => x.2.2) = fun x => x.2.2.size := rfl
            rw [hcomp_eq] at hsz
            omega
        · -- Subcase 2a: NO component of `S` touches both `p₁` and `p₂` → split by portal (`|P|` drops to 1)!
          push Not at hboth
          let 𝒟₁ := (treeComps D.tree S).filter fun K => ∃ x ∈ K, D.tree.toSimpleGraph.Adj x p₁
          let 𝒟₂ := (treeComps D.tree S).filter fun K => ¬ ∃ x ∈ K, D.tree.toSimpleGraph.Adj x p₁
          let S₁ := 𝒟₁.biUnion id
          let S₂ := 𝒟₂.biUnion id
          have hun12 : S₁ ∪ S₂ = S := by
            ext z; constructor
            · intro hz; rcases Finset.mem_union.mp hz with h | h
              · obtain ⟨K, hK, hzK⟩ := Finset.mem_biUnion.mp h
                obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hK).1; exact treeComp_subset hzK
              · obtain ⟨K, hK, hzK⟩ := Finset.mem_biUnion.mp h
                obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hK).1; exact treeComp_subset hzK
            · intro hzS
              have hKz : treeComp D.tree S z ∈ treeComps D.tree S := Finset.mem_image_of_mem _ hzS
              by_cases h : ∃ x ∈ treeComp D.tree S z, D.tree.toSimpleGraph.Adj x p₁
              · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨_, Finset.mem_filter.mpr ⟨hKz, h⟩, mem_treeComp_self hzS⟩)
              · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_, Finset.mem_filter.mpr ⟨hKz, h⟩, mem_treeComp_self hzS⟩)
          have hdj12 : Disjoint S₁ S₂ := by
            rw [Finset.disjoint_biUnion_left]; intro A hA; rw [Finset.disjoint_biUnion_right]; intro B hB
            have hneAB : A ≠ B := fun h => (Finset.mem_filter.mp hB).2 (h ▸ (Finset.mem_filter.mp hA).2)
            exact treeComps_pairwiseDisjoint D.tree S (Finset.mem_filter.mp hA).1 (Finset.mem_filter.mp hB).1 hneAB
          have hS1_sub : S₁ ⊆ S := hun12 ▸ Finset.subset_union_left
          have hS2_sub : S₂ ⊆ S := hun12 ▸ Finset.subset_union_right
          have hS1_edges : ∀ a ∈ S₁, ∀ b, D.tree.toSimpleGraph.Adj a b → b ∈ S₁ ∪ {p₁} := by
            intro a ha b hab
            obtain ⟨K, hK, haK⟩ := Finset.mem_biUnion.mp ha
            obtain ⟨hKc, hKp1⟩ := Finset.mem_filter.mp hK
            obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hKc
            rcases Finset.mem_union.mp (hreg.2.2.2 a (treeComp_subset haK) b hab) with hbS | hbP
            · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨_, hK, treeComp_adj_closed haK hbS hab⟩)
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hbP
              rcases hbP with rfl | rfl
              · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
              · exact False.elim (hboth (treeComp D.tree S x) hKc hKp1 a haK hab)
          have hS2_edges : ∀ a ∈ S₂, ∀ b, D.tree.toSimpleGraph.Adj a b → b ∈ S₂ ∪ {p₂} := by
            intro a ha b hab
            obtain ⟨K, hK, haK⟩ := Finset.mem_biUnion.mp ha
            obtain ⟨hKc, hKnp1⟩ := Finset.mem_filter.mp hK
            obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hKc
            rcases Finset.mem_union.mp (hreg.2.2.2 a (treeComp_subset haK) b hab) with hbS | hbP
            · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨_, hK, treeComp_adj_closed haK hbS hab⟩)
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hbP
              rcases hbP with rfl | rfl
              · exact absurd ⟨a, haK, hab⟩ hKnp1
              · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
          have hsum12 : S₁.card + S₂.card = S.card := by rw [← Finset.card_union_of_disjoint hdj12, hun12]
          by_cases h1ne : S₁.Nonempty
          · have hreg1 : IsPortalRegion D.tree S₁ {p₁} :=
              ⟨h1ne, Disjoint.mono hS1_sub (by simp) hreg.2.1, by simp, hS1_edges⟩
            obtain ⟨t₁, ht1_b, ht1_r, ht1_c, ht1_k, ht1_h, ht1_sz⟩ :=
              ih S₁ {p₁} (by have := Finset.card_le_card hS1_sub; rw [Finset.card_pair hne_p] at hle; simp; omega) hreg1
            by_cases h2ne : S₂.Nonempty
            · have hreg2 : IsPortalRegion D.tree S₂ {p₂} :=
                ⟨h2ne, Disjoint.mono hS2_sub (by simp) hreg.2.1, by simp, hS2_edges⟩
              obtain ⟨t₂, ht2_b, ht2_r, ht2_c, ht2_k, ht2_h, ht2_sz⟩ :=
                ih S₂ {p₂} (by have := Finset.card_le_card hS2_sub; rw [Finset.card_pair hne_p] at hle; simp; omega) hreg2
              have hcomb := combine_subregions hD hW (Finset.Subset.refl _) Finset.subset_union_right (le_trans Finset.card_le_two (by decide))
                [(S₁, {p₁}, t₁), (S₂, {p₂}, t₂)]
                (fun u huS => by
                  have hu12 : u ∈ S₁ ∪ S₂ := by rw [hun12]; exact huS
                  rcases Finset.mem_union.mp hu12 with h1 | h2
                  · exact Or.inr ⟨(S₁, {p₁}, t₁), by simp, h1⟩
                  · exact Or.inr ⟨(S₂, {p₂}, t₂), by simp, h2⟩)
                (fun x hx => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                  rcases hx with rfl | rfl
                  · exact ⟨hreg1, hS1_sub, by simp, Disjoint.mono_left hS1_sub hreg.2.1, ht1_b, ht1_r, ht1_c, ht1_k⟩
                  · exact ⟨hreg2, hS2_sub, by simp, Disjoint.mono_left hS2_sub hreg.2.1, ht2_b, ht2_r, ht2_c, ht2_k⟩)
                (by simp [hdj12])
              refine ⟨BTree.attachList (D.bags {p₁, p₂}) [t₁, t₂], hcomb.1, hcomb.2.1, hcomb.2.2.1, hcomb.2.2.2, ?_, ?_⟩
              · have hm1 : Nat.log 2 (S₁.card ^ 3) ≤ Nat.log 2 (S.card ^ 3) :=
                  Nat.log_mono_right (Nat.pow_le_pow_left (Finset.card_le_card hS1_sub) 3)
                have hm2 : Nat.log 2 (S₂.card ^ 3) ≤ Nat.log 2 (S.card ^ 3) :=
                  Nat.log_mono_right (Nat.pow_le_pow_left (Finset.card_le_card hS2_sub) 3)
                change 1 + max t₁.height (1 + t₂.height) ≤ shallowHeightBound S.card ({p₁, p₂} : Finset V).card
                simp only [shallowHeightBound, Finset.card_singleton, Finset.card_pair hne_p,
                  show (1 : ℕ) ≠ 2 by decide, ↓reduceIte] at ht1_h ht2_h ⊢; omega
              · change 1 + t₁.size + (1 + t₂.size) ≤ shallowSizeBound S.card ({p₁, p₂} : Finset V).card
                simp only [shallowSizeBound, Finset.card_singleton, Finset.card_pair hne_p,
                  show (1 : ℕ) ≠ 2 by decide, ↓reduceIte] at ht1_sz ht2_sz ⊢
                have := h1ne.card_pos; have := h2ne.card_pos; omega
            · rw [Finset.not_nonempty_iff_eq_empty] at h2ne
              have hS1_eq : S₁ = S := by rw [← hun12, h2ne, Finset.union_empty]
              have hcomb := combine_subregions hD hW (Finset.Subset.refl _) Finset.subset_union_right (le_trans Finset.card_le_two (by decide))
                [(S₁, {p₁}, t₁)]
                (fun u huS => Or.inr ⟨(S₁, {p₁}, t₁), by simp, hS1_eq ▸ huS⟩)
                (fun x hx => by
                  simp only [List.mem_singleton] at hx; subst hx
                  exact ⟨hreg1, hS1_sub, by simp, Disjoint.mono_left hS1_sub hreg.2.1, ht1_b, ht1_r, ht1_c, ht1_k⟩)
                (by simp)
              refine ⟨BTree.attachList (D.bags {p₁, p₂}) [t₁], hcomb.1, hcomb.2.1, hcomb.2.2.1, hcomb.2.2.2, ?_, ?_⟩
              · change 1 + t₁.height ≤ shallowHeightBound S.card ({p₁, p₂} : Finset V).card
                simp only [shallowHeightBound, hS1_eq, Finset.card_singleton, Finset.card_pair hne_p,
                  show (1 : ℕ) ≠ 2 by decide, ↓reduceIte] at ht1_h ⊢; omega
              · change 1 + t₁.size ≤ shallowSizeBound S.card ({p₁, p₂} : Finset V).card
                simp only [shallowSizeBound, hS1_eq, Finset.card_singleton, Finset.card_pair hne_p,
                  show (1 : ℕ) ≠ 2 by decide, ↓reduceIte] at ht1_sz ⊢; omega
          · rw [Finset.not_nonempty_iff_eq_empty] at h1ne
            have hS2_eq : S₂ = S := by rw [← hun12, h1ne, Finset.empty_union]
            have h2ne : S₂.Nonempty := hS2_eq ▸ hreg.1
            have hreg2 : IsPortalRegion D.tree S₂ {p₂} :=
              ⟨h2ne, Disjoint.mono hS2_sub (by simp) hreg.2.1, by simp, hS2_edges⟩
            obtain ⟨t₂, ht2_b, ht2_r, ht2_c, ht2_k, ht2_h, ht2_sz⟩ :=
              ih S₂ {p₂} (by rw [Finset.card_pair hne_p] at hle; rw [hS2_eq]; simp; omega) hreg2
            have hcomb := combine_subregions hD hW (Finset.Subset.refl _) Finset.subset_union_right (le_trans Finset.card_le_two (by decide))
              [(S₂, {p₂}, t₂)]
              (fun u huS => Or.inr ⟨(S₂, {p₂}, t₂), by simp, hS2_eq ▸ huS⟩)
              (fun x hx => by
                simp only [List.mem_singleton] at hx; subst hx
                exact ⟨hreg2, hS2_sub, by simp, Disjoint.mono_left hS2_sub hreg.2.1, ht2_b, ht2_r, ht2_c, ht2_k⟩)
              (by simp)
            refine ⟨BTree.attachList (D.bags {p₁, p₂}) [t₂], hcomb.1, hcomb.2.1, hcomb.2.2.1, hcomb.2.2.2, ?_, ?_⟩
            · change 1 + t₂.height ≤ shallowHeightBound S.card ({p₁, p₂} : Finset V).card
              simp only [shallowHeightBound, hS2_eq, Finset.card_singleton, Finset.card_pair hne_p,
                show (1 : ℕ) ≠ 2 by decide, ↓reduceIte] at ht2_h ⊢; omega
            · change 1 + t₂.size ≤ shallowSizeBound S.card ({p₁, p₂} : Finset V).card
              simp only [shallowSizeBound, hS2_eq, Finset.card_singleton, Finset.card_pair hne_p,
                show (1 : ℕ) ≠ 2 by decide, ↓reduceIte] at ht2_sz ⊢; omega

/-- **Bodlaender–Hagerup Lemma 2.2**
(Hans L. Bodlaender and Torben Hagerup, *"Parallel Algorithms with Optimal Speedup for Bounded
Treewidth"*, *SIAM J. Comput.* 27(6), 1998, pp. 1725–1746, **Lemma 2.2 on p. 1728**):
Given any rooted tree decomposition `D` of width `k'` on `m = |V| ≥ 1` nodes for `(G, VG)`,
there exists a **binary** rooted tree decomposition `D'` of `(G, VG)` on `m' ≤ 14 * m` nodes
with width at most `3 * k' + 2` and height at most `24 * Nat.log 2 m + 25`. -/
theorem bh98_lemma_2_2 [Nonempty V] {G : SimpleGraph ℕ} {VG : Finset ℕ} {k' : ℕ}
    (D : RootedTD V) (hD : D.IsRootedTD G VG) (hW : D.WidthAtMost k') :
    ∃ (m' : ℕ) (D' : RootedTD (Fin m')),
      D'.IsRootedTD G VG ∧
      D'.tree.IsBinary ∧
      D'.WidthAtMost (3 * k' + 2) ∧
      D'.tree.height D'.tree.root ≤ 24 * Nat.log 2 (Fintype.card V) + 25 ∧
      m' ≤ 14 * Fintype.card V := by
  have hreg : IsPortalRegion D.tree Finset.univ ∅ :=
    ⟨Finset.univ_nonempty, Finset.disjoint_empty_right _, by simp, fun _ _ v _ => Finset.mem_union_left _ (Finset.mem_univ v)⟩
  obtain ⟨t, ht_bags, _, ht_cov, ht_conn, ht_h, ht_sz⟩ := exists_shallow_btree D hD hW Finset.univ ∅ hreg
  have hsub_VG : t.AllBags (fun B => B ⊆ VG) := by
    have hmono : ∀ (b : BTree), b.AllBags (fun B => B.card ≤ 3 * k' + 3 ∧ B ⊆ D.bags (Finset.univ ∪ ∅)) →
        b.AllBags (fun B => B ⊆ VG) := by
      intro b hb
      induction b with
      | leaf B => exact fun v hv => by obtain ⟨u, _, hvu⟩ := (D.mem_bags_iff).mp (hb.2 hv); exact hD.1 u hvu
      | unary B c ih => exact ⟨fun v hv => by obtain ⟨u, _, hvu⟩ := (D.mem_bags_iff).mp (hb.1.2 hv); exact hD.1 u hvu, ih hb.2⟩
      | binary B l r ihl ihr => exact ⟨fun v hv => by obtain ⟨u, _, hvu⟩ := (D.mem_bags_iff).mp (hb.1.2 hv); exact hD.1 u hvu, ihl hb.2.1, ihr hb.2.2⟩
    exact hmono t ht_bags
  have hv_cov : ∀ v ∈ VG, v ∈ t.allVerts := by
    intro v hvVG
    obtain ⟨u, hvu⟩ := hD.2.1 v hvVG
    obtain ⟨i, hi⟩ := (BTree.existsBag_iff t).mp (ht_cov u (Finset.mem_univ u))
    exact (BTree.mem_allVerts_iff t v).mpr ⟨i, hi hvu⟩
  have he_cov : ∀ u ∈ VG, ∀ v ∈ VG, G.Adj u v → t.ExistsBag (fun B => u ∈ B ∧ v ∈ B) := by
    intro u hu v hv hadj
    obtain ⟨x, hux, hvx⟩ := hD.2.2.1 u hu v hv hadj
    obtain ⟨i, hi⟩ := (BTree.existsBag_iff t).mp (ht_cov x (Finset.mem_univ x))
    exact (BTree.existsBag_iff t).mpr ⟨i, hi hux, hi hvx⟩
  refine ⟨t.size, t.toRootedTD, t.toRootedTD_isRootedTD hsub_VG hv_cov he_cov ht_conn,
    t.toRootedTree_isBinary, fun i => (BTree.allBags_bagAt t ht_bags i).1, ?_, ?_⟩
  · have hlog := log2_cube_le (Fintype.card V)
    have hh_le : t.toRootedTD.tree.height t.toRootedTD.tree.root ≤ t.height := t.toRootedTree_height_le
    simp only [shallowHeightBound, Finset.card_univ, Finset.card_empty,
      show (0 : ℕ) ≠ 2 by decide, ↓reduceIte] at ht_h
    omega
  · simp only [shallowSizeBound, Finset.card_univ, Finset.card_empty,
      show (0 : ℕ) ≠ 2 by decide, ↓reduceIte] at ht_sz
    omega

end BuildShallow

end MinorDecomp.Dyn
