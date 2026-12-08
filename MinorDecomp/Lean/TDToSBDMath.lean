module

public import MinorDecomp.Lean.CliqTDMath
public import MinorDecomp.Lean.SBDMath
import MinorDecomp.Wram.FastArithHook

/-!
# The tree of Main Lemma 4.2 from a rooted tree decomposition

Korhonen, *Linear-Time Algorithms for `k`-Edge-Connected Components, `k`-Lean Tree
Decompositions, and More*, arXiv:2411.02658v1, proof of Main Lemma 4.2
(`the:highlevel:fromgraphstohypergraphs`).

Korhonen attaches to the tree `T` of the tree decomposition one leaf `ℓ_e` for each hyperedge `e`
of `H(G)`, at a node `att(e)` whose bag contains `V(e)`. He then removes, again and again, the
leaves that are not of this form, and contracts the edges at nodes of degree `2`. This file
describes the tree `T'` that results, in the terms the program uses.

Root `T` at node `0` (`RootedOrder`). The leaves below a node `u` are `leafSet u`. At a node `u`
the tree `T*` has one *direction* for each child whose subtree holds a leaf, one for each leaf
attached at `u`, and one for the parent if some leaf lies outside the subtree of `u`; `dirs u`
counts them. After the pruning, `u` survives with degree `dirs u`, so the nodes of `T'` that are
not leaves are the *branching* nodes, those with `3 ≤ dirs u` (`IsBr`). The *top* `Z` is the node
whose subtree holds all `N` leaves and that has at least two directions (`IsZ`); it is unique
(`isZ_unique`) and exists when `2 ≤ N` (`exists_isZ`). We call a node *key* if it is branching or
the top.

An *item* is a leaf `.inl e` or a branching node `.inr b` that is not the top. The parent of an
item in `T'` is the deepest key node above it (`IsNb`, `IsParI`). The main fact is
`unique_item`: below each child `c` of a key node `b` whose subtree holds a leaf there is exactly
one item whose parent is `b`, and its leaves are those of `c`. So the items with parent `b` are
the leaves attached at `b` and one item for each such child (`parI_cases`). Their leaf sets
partition `leafSet b` (`leafSet_eq_biUnion`), and a path of `T` between two of them, or from one
of them to a leaf outside `leafSet b`, passes through `b` (`mem_support_of_parI`).
-/

public section

namespace MinorDecomp

open Finset

/-! ## Children and subtrees in a rooted tree -/

namespace RootedOrder

variable {D : TreeDecomp} {ord par : List ℕ}

/-- `c` is a child of `u`: `c` is not the root and its parent is `u`. -/
@[expose] def IsKid (hR : RootedOrder D ord par) (c u : Fin D.k) : Prop :=
  c.1 ≠ 0 ∧ hR.parFin c = u

lemma IsKid.adj {hR : RootedOrder D ord par} {c u : Fin D.k} (h : hR.IsKid c u) :
    D.tree.Adj u c := by
  have h1 := hR.adj_parFin h.1
  rw [h.2] at h1
  exact h1.symm

lemma IsKid.idxOf_lt {hR : RootedOrder D ord par} {c u : Fin D.k} (h : hR.IsKid c u) :
    ord.idxOf u.1 < ord.idxOf c.1 := by
  have h1 := hR.idxOf_par_lt h.1
  rw [h.2] at h1
  exact h1

/-- The subtree of `u` is `u` together with the subtrees of its children. -/
private lemma inSubtree_iff_kid (hT : D.tree.IsTree) (hR : RootedOrder D ord par) (u x : Fin D.k) :
    hR.InSubtree u x ↔ x = u ∨ ∃ c, hR.IsKid c u ∧ hR.InSubtree c x := by
  have h := hR.mem_subtree_iff hT u x
  change hR.InSubtree u x ↔ _ at h
  rw [h]
  constructor
  · rintro (h | ⟨c, hc0, hpc, hx⟩)
    · exact Or.inl h
    · have hpc' : hR.parFin c = u := Fin.ext hpc
      refine Or.inr ⟨c, ⟨hc0, hpc'⟩, Or.inr ?_⟩
      rw [hpc']
      exact hx
  · rintro (h | ⟨c, ⟨hc0, hpc⟩, hx⟩)
    · exact Or.inl h
    · refine Or.inr ⟨c, hc0, congrArg Fin.val hpc, ?_⟩
      rcases hx with h0 | hx
      · exact absurd h0 hc0
      · rw [hpc] at hx
        exact hx

private lemma IsKid.inSubtree {hT : D.tree.IsTree} {hR : RootedOrder D ord par} {c u x : Fin D.k}
    (h : hR.IsKid c u) (hx : hR.InSubtree c x) : hR.InSubtree u x :=
  (hR.inSubtree_iff_kid hT u x).mpr (Or.inr ⟨c, h, hx⟩)

/-- A node in the subtree of a child of `u` is not `u`. -/
private lemma IsKid.ne_of_inSubtree {hR : RootedOrder D ord par} {c u x : Fin D.k} (h : hR.IsKid c u)
    (hx : hR.InSubtree c x) : x ≠ u := by
  rintro rfl
  rcases hx with h0 | hx
  · exact h.1 h0
  · rw [h.2] at hx
    exact self_notMem_treeBranch _ _ _ hx

/-- The subtrees of two different children are disjoint. -/
private lemma IsKid.not_inSubtree (hT : D.tree.IsTree) {hR : RootedOrder D ord par}
    {c₁ c₂ u x : Fin D.k} (h₁ : hR.IsKid c₁ u) (h₂ : hR.IsKid c₂ u) (hne : c₁ ≠ c₂)
    (hx : hR.InSubtree c₁ x) : ¬ hR.InSubtree c₂ x := by
  intro hx2
  rcases hx with h0 | hx
  · exact h₁.1 h0
  rcases hx2 with h0 | hx2
  · exact h₂.1 h0
  rw [h₁.2] at hx
  rw [h₂.2] at hx2
  exact treeBranch_disjoint_of_ne hT h₁.adj h₂.adj hne hx hx2

/-- A child of a node in the subtree of `x` is in the subtree of `x`. -/
lemma inSubtree_of_kid (hT : D.tree.IsTree) (hR : RootedOrder D ord par) {x y c : Fin D.k}
    (hc : hR.IsKid c y) (hxy : hR.InSubtree x y) : hR.InSubtree x c := by
  rcases hxy with hx0 | hy
  · exact Or.inl hx0
  · right
    by_contra hcn
    have hx0 : x.1 ≠ 0 := hR.ne_zero_of_mem_branch hy
    obtain ⟨hyx, hcp⟩ := treeBranch_adj_eq hT (hR.adj_parFin hx0).symm hy hcn hc.adj
    have h1 := hc.idxOf_lt
    have h2 := hR.idxOf_par_lt hx0
    rw [hyx] at h1
    rw [← hcp] at h2
    wr_omega

/-- The parent of a node strictly inside the subtree of `x` is in the subtree of `x`. -/
lemma inSubtree_parFin (hT : D.tree.IsTree) (hR : RootedOrder D ord par) {x z : Fin D.k}
    (hxz : hR.InSubtree x z) (hne : z ≠ x) : hR.InSubtree x (hR.parFin z) := by
  rcases hxz with hx0 | hz
  · exact Or.inl hx0
  · right
    have hx0 : x.1 ≠ 0 := hR.ne_zero_of_mem_branch hz
    have hz0 : z.1 ≠ 0 := by
      intro hz0
      have h0 := hR.zero_mem_treeBranch_par hT hx0
      have hzz : z = ⟨0, k_pos hT⟩ := Fin.ext hz0
      rw [hzz] at hz
      exact notMem_treeBranch_symm h0 hz
    by_contra hpn
    obtain ⟨hzx, -⟩ := treeBranch_adj_eq hT (hR.adj_parFin hx0).symm hz hpn (hR.adj_parFin hz0)
    exact hne hzx

private lemma inSubtree_trans (hT : D.tree.IsTree) (hR : RootedOrder D ord par) {x y z : Fin D.k}
    (hxy : hR.InSubtree x y) (hyz : hR.InSubtree y z) : hR.InSubtree x z := by
  suffices h : ∀ n, ∀ y z : Fin D.k, ord.idxOf z.1 - ord.idxOf y.1 = n → hR.InSubtree x y →
      hR.InSubtree y z → hR.InSubtree x z from h _ y z rfl hxy hyz
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro y z hn hxy hyz
    rcases (hR.inSubtree_iff_kid hT y z).mp hyz with rfl | ⟨c, hc, hcz⟩
    · exact hxy
    · have h1 := hc.idxOf_lt
      have h2 : ord.idxOf c.1 ≤ ord.idxOf z.1 := by
        by_cases hzc : z = c
        · rw [hzc]
        · exact (hR.idxOf_lt_of_inSubtree hT hcz hzc).le
      exact ih _ (by wr_omega) c z rfl (hR.inSubtree_of_kid hT hc hxy) hcz

lemma inSubtree_antisymm (hT : D.tree.IsTree) (hR : RootedOrder D ord par) {x y : Fin D.k}
    (h₁ : hR.InSubtree x y) (h₂ : hR.InSubtree y x) : x = y := by
  by_contra hne
  have a := hR.idxOf_lt_of_inSubtree hT h₁ (Ne.symm hne)
  have b := hR.idxOf_lt_of_inSubtree hT h₂ hne
  wr_omega

/-- The nodes above a node form a chain. -/
private lemma inSubtree_total (hT : D.tree.IsTree) (hR : RootedOrder D ord par) {x y z : Fin D.k}
    (hx : hR.InSubtree x z) (hy : hR.InSubtree y z) : hR.InSubtree x y ∨ hR.InSubtree y x := by
  suffices h : ∀ n, ∀ z : Fin D.k, ord.idxOf z.1 = n → hR.InSubtree x z → hR.InSubtree y z →
      hR.InSubtree x y ∨ hR.InSubtree y x from h _ z rfl hx hy
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro z hn hx hy
    by_cases hzx : z = x
    · subst hzx
      exact Or.inr hy
    by_cases hzy : z = y
    · subst hzy
      exact Or.inl hx
    have hz0 : z.1 ≠ 0 := by
      intro hz0
      rcases hx with hx0 | hxb
      · exact hzx (Fin.ext (hz0.trans hx0.symm))
      · have hx0 : x.1 ≠ 0 := hR.ne_zero_of_mem_branch hxb
        have h0 := hR.zero_mem_treeBranch_par hT hx0
        have hzz : z = ⟨0, k_pos hT⟩ := Fin.ext hz0
        rw [hzz] at hxb
        exact notMem_treeBranch_symm h0 hxb
    exact ih _ (hn ▸ hR.idxOf_par_lt hz0) _ rfl (hR.inSubtree_parFin hT hx hzx)
      (hR.inSubtree_parFin hT hy hzy)

end RootedOrder

/-! ## Leaves below a node, directions, and key nodes -/

/-- The data of the construction: a rooted tree decomposition and, for each of the `N` leaves,
the node where it is attached. -/
structure LeafCtx where
  D : TreeDecomp
  ord : List ℕ
  par : List ℕ
  hT : D.tree.IsTree
  hR : RootedOrder D ord par
  N : ℕ
  att : ℕ → Fin D.k

namespace LeafCtx

variable (X : LeafCtx)

/-- The root `0`. -/
@[expose] def root : Fin X.D.k := ⟨0, RootedOrder.k_pos X.hT⟩

/-- The leaves attached in the subtree of `u`. -/
@[expose] noncomputable def leafSet (u : Fin X.D.k) : Finset ℕ := by
  classical exact (range X.N).filter (fun e => X.hR.InSubtree u (X.att e))

/-- The leaves attached at `u`. -/
@[expose] noncomputable def attSet (u : Fin X.D.k) : Finset ℕ := by
  classical exact (range X.N).filter (fun e => X.att e = u)

/-- The children of `u` whose subtree holds a leaf. -/
@[expose] noncomputable def posKids (u : Fin X.D.k) : Finset (Fin X.D.k) := by
  classical exact univ.filter (fun c => X.hR.IsKid c u ∧ (X.leafSet c).Nonempty)

/-- The number of directions at `u` that hold a leaf. -/
@[expose] noncomputable def dirs (u : Fin X.D.k) : ℕ :=
  (X.posKids u).card + (X.attSet u).card + if (X.leafSet u).card < X.N then 1 else 0

/-- `u` is branching: it keeps degree at least `3` after the pruning. -/
@[expose] def IsBr (u : Fin X.D.k) : Prop := 3 ≤ X.dirs u

/-- `u` is the top: its subtree holds every leaf and it has at least two directions. -/
@[expose] def IsZ (u : Fin X.D.k) : Prop := (X.leafSet u).card = X.N ∧ 2 ≤ X.dirs u

/-- `u` is a key node: branching or the top. -/
@[expose] def IsKey (u : Fin X.D.k) : Prop := X.IsBr u ∨ X.IsZ u

variable {X}

lemma mem_leafSet {u : Fin X.D.k} {e : ℕ} :
    e ∈ X.leafSet u ↔ e < X.N ∧ X.hR.InSubtree u (X.att e) := by
  classical
  simp only [leafSet, mem_filter, mem_range]

private lemma mem_attSet {u : Fin X.D.k} {e : ℕ} : e ∈ X.attSet u ↔ e < X.N ∧ X.att e = u := by
  classical
  simp only [attSet, mem_filter, mem_range]

private lemma mem_posKids {u c : Fin X.D.k} :
    c ∈ X.posKids u ↔ X.hR.IsKid c u ∧ (X.leafSet c).Nonempty := by
  classical
  simp only [posKids, mem_filter, mem_univ, true_and]

private lemma leafSet_subset_range (u : Fin X.D.k) : X.leafSet u ⊆ range X.N := fun _ he =>
  mem_range.mpr (mem_leafSet.mp he).1

lemma card_leafSet_le (u : Fin X.D.k) : (X.leafSet u).card ≤ X.N := by
  simpa using card_le_card (X.leafSet_subset_range u)

private lemma leafSet_eq_range {u : Fin X.D.k} (h : (X.leafSet u).card = X.N) :
    X.leafSet u = range X.N :=
  eq_of_subset_of_card_le (X.leafSet_subset_range u) (by simp [h])

lemma leafSet_root : X.leafSet X.root = range X.N := by
  ext e
  simp only [mem_leafSet, mem_range]
  exact ⟨fun h => h.1, fun h => ⟨h, Or.inl rfl⟩⟩

lemma attSet_subset (u : Fin X.D.k) : X.attSet u ⊆ X.leafSet u := by
  intro e he
  obtain ⟨heN, rfl⟩ := mem_attSet.mp he
  exact mem_leafSet.mpr ⟨heN, X.hR.inSubtree_self X.hT _⟩

private lemma leafSet_kid_subset {c u : Fin X.D.k} (hc : X.hR.IsKid c u) :
    X.leafSet c ⊆ X.leafSet u := by
  intro e he
  obtain ⟨heN, hs⟩ := mem_leafSet.mp he
  exact mem_leafSet.mpr ⟨heN, hc.inSubtree (hT := X.hT) hs⟩

private lemma leafSet_mono {x y : Fin X.D.k} (h : X.hR.InSubtree x y) : X.leafSet y ⊆ X.leafSet x := by
  intro e he
  obtain ⟨heN, hs⟩ := mem_leafSet.mp he
  exact mem_leafSet.mpr ⟨heN, X.hR.inSubtree_trans X.hT h hs⟩

/-- A leaf below `u` is attached at `u` or lies below a child of `u`. -/
private lemma mem_leafSet_iff {u : Fin X.D.k} {e : ℕ} :
    e ∈ X.leafSet u ↔ e ∈ X.attSet u ∨ ∃ c, X.hR.IsKid c u ∧ e ∈ X.leafSet c := by
  rw [mem_leafSet, mem_attSet, X.hR.inSubtree_iff_kid X.hT]
  constructor
  · rintro ⟨heN, h | ⟨c, hc, hs⟩⟩
    · exact Or.inl ⟨heN, h⟩
    · exact Or.inr ⟨c, hc, mem_leafSet.mpr ⟨heN, hs⟩⟩
  · rintro (⟨heN, h⟩ | ⟨c, hc, he⟩)
    · exact ⟨heN, Or.inl h⟩
    · exact ⟨(mem_leafSet.mp he).1, Or.inr ⟨c, hc, (mem_leafSet.mp he).2⟩⟩

private lemma attSet_disjoint_kid {c u : Fin X.D.k} (hc : X.hR.IsKid c u) :
    Disjoint (X.attSet u) (X.leafSet c) := by
  rw [Finset.disjoint_left]
  intro e he he'
  exact hc.ne_of_inSubtree (mem_leafSet.mp he').2 (mem_attSet.mp he).2

private lemma leafSet_kid_disjoint {c₁ c₂ u : Fin X.D.k} (h₁ : X.hR.IsKid c₁ u) (h₂ : X.hR.IsKid c₂ u)
    (hne : c₁ ≠ c₂) : Disjoint (X.leafSet c₁) (X.leafSet c₂) := by
  rw [Finset.disjoint_left]
  intro e he he'
  exact h₁.not_inSubtree X.hT h₂ hne (mem_leafSet.mp he).2 (mem_leafSet.mp he').2

/-- With at most one direction below `u`, a leaf below `u` is the attached leaf or lies below the
only child that holds leaves. -/
private lemma leafSet_eq_kid {u c : Fin X.D.k} (hpk : X.posKids u = {c}) (hat : X.attSet u = ∅) :
    X.leafSet u = X.leafSet c := by
  have hc : c ∈ X.posKids u := by rw [hpk]; exact mem_singleton_self c
  apply Subset.antisymm _ (X.leafSet_kid_subset (mem_posKids.mp hc).1)
  intro e he
  rcases mem_leafSet_iff.mp he with h | ⟨c', hc', he'⟩
  · rw [hat] at h
    exact absurd h (Finset.notMem_empty e)
  · have hc'p : c' ∈ X.posKids u := mem_posKids.mpr ⟨hc', ⟨e, he'⟩⟩
    rw [hpk, mem_singleton] at hc'p
    rw [← hc'p]
    exact he'

private lemma leafSet_eq_attSet {u : Fin X.D.k} (hpk : X.posKids u = ∅) : X.leafSet u = X.attSet u := by
  apply Subset.antisymm _ (X.attSet_subset u)
  intro e he
  rcases mem_leafSet_iff.mp he with h | ⟨c', hc', he'⟩
  · exact h
  · have hc'p : c' ∈ X.posKids u := mem_posKids.mpr ⟨hc', ⟨e, he'⟩⟩
    rw [hpk] at hc'p
    exact absurd hc'p (Finset.notMem_empty c')

/-- At a key node, no child holds every leaf. -/
private lemma card_leafSet_kid_lt {b c : Fin X.D.k} (hkey : X.IsKey b) (hc : X.hR.IsKid c b) :
    (X.leafSet c).card < X.N := by
  by_contra hge
  have hcN : X.leafSet c = range X.N :=
    X.leafSet_eq_range (le_antisymm (X.card_leafSet_le c) (by wr_omega))
  have hat : X.attSet b = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro e he
    have h1 : e ∈ X.leafSet c := by rw [hcN]; exact mem_range.mpr (mem_attSet.mp he).1
    exact Finset.disjoint_left.mp (X.attSet_disjoint_kid hc) he h1
  have hpk : X.posKids b ⊆ {c} := by
    intro c' hc'
    rw [mem_singleton]
    by_contra hne
    obtain ⟨hk', e, he⟩ := mem_posKids.mp hc'
    have h1 : e ∈ X.leafSet c := by rw [hcN]; exact X.leafSet_subset_range c' he
    exact Finset.disjoint_left.mp (X.leafSet_kid_disjoint hk' hc hne) he h1
  have hbN : (X.leafSet b).card = X.N := by
    have h1 := card_le_card (X.leafSet_kid_subset hc)
    rw [hcN, card_range] at h1
    exact le_antisymm (X.card_leafSet_le b) h1
  have hd : X.dirs b ≤ 1 := by
    have h1 := card_le_card hpk
    rw [card_singleton] at h1
    simp only [dirs, hat, card_empty, hbN, lt_irrefl, ite_false]
    wr_omega
  rcases hkey with h | h
  · exact absurd h (by unfold IsBr; wr_omega)
  · exact absurd h.2 (by wr_omega)

/-- Strictly below a key node, a subtree misses some leaf. -/
private lemma card_leafSet_lt_of_below {b u : Fin X.D.k} (hkey : X.IsKey b)
    (hbu : X.hR.InSubtree b u) (hne : u ≠ b) : (X.leafSet u).card < X.N := by
  rcases (X.hR.inSubtree_iff_kid X.hT b u).mp hbu with h | ⟨c, hc, hcu⟩
  · exact absurd h hne
  · exact lt_of_le_of_lt (card_le_card (X.leafSet_mono hcu)) (X.card_leafSet_kid_lt hkey hc)

/-- A branching node holds a leaf below it. -/
private lemma leafSet_nonempty_of_isBr {b : Fin X.D.k} (hb : X.IsBr b) : (X.leafSet b).Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  have hat : X.attSet b = ∅ := Finset.subset_empty.mp (hne ▸ X.attSet_subset b)
  have hpk : X.posKids b = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro c hc
    obtain ⟨hk, e, he⟩ := mem_posKids.mp hc
    have := X.leafSet_kid_subset hk he
    rw [hne] at this
    exact Finset.notMem_empty e this
  have : X.dirs b ≤ 1 := by
    simp only [dirs, hat, hpk, card_empty]
    split_ifs <;> wr_omega
  unfold IsBr at hb
  wr_omega

lemma isZ_of_isBr_of_card {b : Fin X.D.k} (hb : X.IsBr b) (hN : (X.leafSet b).card = X.N) :
    X.IsZ b :=
  ⟨hN, le_trans (by norm_num) hb⟩

/-! ## The top -/

/-- There is at most one top. -/
lemma isZ_unique {u v : Fin X.D.k} (hu : X.IsZ u) (hv : X.IsZ v) : u = v := by
  have hN : 0 < X.N := by
    by_contra h0
    have h1 : X.leafSet u = ∅ := by
      have := X.leafSet_eq_range hu.1
      rw [this]; simp only [Nat.le_zero.mp (not_lt.mp h0), range_zero]
    have h2 : X.attSet u = ∅ := Finset.subset_empty.mp (h1 ▸ X.attSet_subset u)
    have h3 : X.posKids u = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro c hc
      obtain ⟨hk, e, he⟩ := mem_posKids.mp hc
      have := X.leafSet_kid_subset hk he
      rw [h1] at this
      exact Finset.notMem_empty e this
    have := hu.2
    simp only [dirs, h2, h3, card_empty] at this
    split_ifs at this <;> wr_omega
  have hu0 : 0 ∈ X.leafSet u := by rw [X.leafSet_eq_range hu.1]; exact mem_range.mpr hN
  have hv0 : 0 ∈ X.leafSet v := by rw [X.leafSet_eq_range hv.1]; exact mem_range.mpr hN
  have key : ∀ {x y : Fin X.D.k}, X.IsZ x → X.IsZ y → X.hR.InSubtree x y → x = y := by
    intro x y hx hy hxy
    by_contra hne
    have := X.card_leafSet_lt_of_below (Or.inr hx) hxy (Ne.symm hne)
    rw [hy.1] at this
    exact lt_irrefl _ this
  rcases X.hR.inSubtree_total X.hT (mem_leafSet.mp hu0).2 (mem_leafSet.mp hv0).2 with h | h
  · exact key hu hv h
  · exact (key hv hu h).symm

/-- With at least two leaves there is a top: the deepest node whose subtree holds every leaf. -/
lemma exists_isZ (hN : 2 ≤ X.N) : ∃ z, X.IsZ z := by
  classical
  let S := univ.filter (fun u : Fin X.D.k => (X.leafSet u).card = X.N)
  have hS : S.Nonempty := ⟨X.root, by
    simp only [S, mem_filter, mem_univ, true_and, leafSet_root, card_range]⟩
  obtain ⟨z, hzS, hzmax⟩ := S.exists_max_image (fun u => X.ord.idxOf u.1) hS
  have hzN : (X.leafSet z).card = X.N := (mem_filter.mp hzS).2
  refine ⟨z, hzN, ?_⟩
  by_contra hlt
  have hd : (X.posKids z).card + (X.attSet z).card ≤ 1 := by
    have : X.dirs z < 2 := by wr_omega
    simp only [dirs, hzN, lt_irrefl, ite_false] at this
    wr_omega
  rcases Nat.lt_or_ge 0 (X.posKids z).card with hpk | hpk
  · obtain ⟨c, hc⟩ := Finset.card_pos.mp hpk
    have hat : X.attSet z = ∅ := Finset.card_eq_zero.mp (by wr_omega)
    have hpk1 : X.posKids z = {c} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨hc, fun c' hc' => by
        have h1 : (X.posKids z).card = 1 := by wr_omega
        exact Finset.card_le_one.mp h1.le c' hc' c hc⟩
    have hcN : (X.leafSet c).card = X.N := by rw [← X.leafSet_eq_kid hpk1 hat, hzN]
    have hcS : c ∈ S := by simp only [S, mem_filter, mem_univ, true_and, hcN]
    have := hzmax c hcS
    have := (mem_posKids.mp hc).1.idxOf_lt
    wr_omega
  · have hpk0 : X.posKids z = ∅ := Finset.card_eq_zero.mp (by wr_omega)
    have heq := X.leafSet_eq_attSet hpk0
    have : (X.attSet z).card = X.N := by rw [← heq, hzN]
    wr_omega

/-! ## The deepest key node above a node -/

/-- `x` is the deepest key node above `u` (or equal to `u`). -/
@[expose] def IsNb (u x : Fin X.D.k) : Prop :=
  X.IsKey x ∧ X.hR.InSubtree x u ∧ ∀ y, X.IsKey y → X.hR.InSubtree y u → X.hR.InSubtree y x

lemma isNb_unique {u x x' : Fin X.D.k} (h : X.IsNb u x) (h' : X.IsNb u x') : x = x' :=
  X.hR.inSubtree_antisymm X.hT (h'.2.2 x h.1 h.2.1) (h.2.2 x' h'.1 h'.2.1)

lemma isNb_self {u : Fin X.D.k} (hu : X.IsKey u) : X.IsNb u u :=
  ⟨hu, X.hR.inSubtree_self X.hT u, fun _ _ hy => hy⟩

lemma isNb_of_parFin {u x : Fin X.D.k} (hu : ¬ X.IsKey u) (hu0 : u.1 ≠ 0)
    (h : X.IsNb (X.hR.parFin u) x) : X.IsNb u x := by
  refine ⟨h.1, X.hR.inSubtree_of_kid X.hT ⟨hu0, rfl⟩ h.2.1, fun y hy hyu => ?_⟩
  have hne : u ≠ y := fun h' => hu (h' ▸ hy)
  exact h.2.2 y hy (X.hR.inSubtree_parFin X.hT hyu hne)

/-! ## Items and their parents -/

/-- The leaves of an item: `{e}` for a leaf, the leaves below for a branching node. -/
@[expose] noncomputable def leafSetI : ℕ ⊕ Fin X.D.k → Finset ℕ
  | .inl e => {e}
  | .inr b => X.leafSet b

/-- The node of `T` of an item: where a leaf is attached, or the branching node itself. -/
def nodeI : ℕ ⊕ Fin X.D.k → Fin X.D.k
  | .inl e => X.att e
  | .inr b => b

/-- The parent of item `i` in `T'` is the key node `o`. -/
@[expose] def IsParI (i : ℕ ⊕ Fin X.D.k) (o : Fin X.D.k) : Prop :=
  match i with
  | .inl e => e < X.N ∧ X.IsNb (X.att e) o
  | .inr b => X.IsBr b ∧ ¬ X.IsZ b ∧ b.1 ≠ 0 ∧ X.IsNb (X.hR.parFin b) o

private lemma isParI_key {i : ℕ ⊕ Fin X.D.k} {o : Fin X.D.k} (h : X.IsParI i o) : X.IsKey o := by
  cases i with
  | inl e => exact h.2.1
  | inr b => exact h.2.2.2.1

/-- The node of an item lies below its parent. -/
private lemma isParI_inSubtree {i : ℕ ⊕ Fin X.D.k} {o : Fin X.D.k} (h : X.IsParI i o) :
    X.hR.InSubtree o (X.nodeI i) := by
  cases i with
  | inl e => exact h.2.2.1
  | inr b => exact X.hR.inSubtree_of_kid X.hT ⟨h.2.2.1, rfl⟩ h.2.2.2.2.1

/-- A branching item lies strictly below its parent. -/
private lemma isParI_inr_ne {b o : Fin X.D.k} (h : X.IsParI (.inr b) o) : b ≠ o := by
  intro hbo
  have h2 := X.hR.idxOf_par_lt h.2.2.1
  have h3 : X.ord.idxOf o.1 ≤ X.ord.idxOf (X.hR.parFin b).1 := by
    by_cases hp : X.hR.parFin b = o
    · rw [hp]
    · exact (X.hR.idxOf_lt_of_inSubtree X.hT h.2.2.2.2.1 hp).le
  have h4 : X.ord.idxOf b.1 = X.ord.idxOf o.1 := by rw [hbo]
  wr_omega

/-- The leaves of an item lie below its node. -/
lemma mem_leafSetI {i : ℕ ⊕ Fin X.D.k} {o : Fin X.D.k} {e : ℕ} (h : X.IsParI i o) (he : e ∈ X.leafSetI i) :
    e < X.N ∧ X.hR.InSubtree (X.nodeI i) (X.att e) := by
  cases i with
  | inl e' =>
    simp only [leafSetI, mem_singleton] at he
    subst he
    exact ⟨h.1, X.hR.inSubtree_self X.hT _⟩
  | inr b => exact mem_leafSet.mp he

lemma leafSetI_subset {i : ℕ ⊕ Fin X.D.k} {o : Fin X.D.k} (h : X.IsParI i o) :
    X.leafSetI i ⊆ X.leafSet o := fun e he => by
  obtain ⟨heN, hs⟩ := X.mem_leafSetI h he
  exact mem_leafSet.mpr ⟨heN, X.hR.inSubtree_trans X.hT (X.isParI_inSubtree h) hs⟩

private lemma leafSetI_nonempty {i : ℕ ⊕ Fin X.D.k} {o : Fin X.D.k} (h : X.IsParI i o) :
    (X.leafSetI i).Nonempty := by
  cases i with
  | inl e => exact ⟨e, mem_singleton_self e⟩
  | inr b => exact X.leafSet_nonempty_of_isBr h.1

/-- **Main fact.** Below a child `u` of a key node (more generally, below a node `u` whose parent
has `b` as its deepest key node) that holds a leaf, exactly one item has parent `b`, and its
leaves are those below `u`. -/
private theorem unique_item {b : Fin X.D.k} (u : Fin X.D.k) (hu0 : u.1 ≠ 0)
    (hnb : X.IsNb (X.hR.parFin u) b) (hne : (X.leafSet u).Nonempty) :
    ∃ i, X.IsParI i b ∧ X.hR.InSubtree u (X.nodeI i) ∧ X.leafSetI i = X.leafSet u ∧
      ∀ j, X.IsParI j b → X.hR.InSubtree u (X.nodeI j) → j = i := by
  suffices h : ∀ n, ∀ u : Fin X.D.k, X.D.k - X.ord.idxOf u.1 = n → u.1 ≠ 0 →
      X.IsNb (X.hR.parFin u) b → (X.leafSet u).Nonempty →
      ∃ i, X.IsParI i b ∧ X.hR.InSubtree u (X.nodeI i) ∧ X.leafSetI i = X.leafSet u ∧
        ∀ j, X.IsParI j b → X.hR.InSubtree u (X.nodeI j) → j = i from h _ u rfl hu0 hnb hne
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro u hn hu0 hnb hne
  have hkey : X.IsKey b := hnb.1
  have hbu : X.hR.InSubtree b u := X.hR.inSubtree_of_kid X.hT ⟨hu0, rfl⟩ hnb.2.1
  have hub : u ≠ b := by
    intro hub
    have h1 := X.hR.idxOf_par_lt hu0
    have h3 : X.ord.idxOf b.1 ≤ X.ord.idxOf (X.hR.parFin u).1 := by
      by_cases hp : X.hR.parFin u = b
      · rw [hp]
      · exact (X.hR.idxOf_lt_of_inSubtree X.hT hnb.2.1 hp).le
    have h4 : X.ord.idxOf u.1 = X.ord.idxOf b.1 := by rw [hub]
    wr_omega
  have hlt : (X.leafSet u).card < X.N := X.card_leafSet_lt_of_below hkey hbu hub
  -- An item with parent `b` whose node is a key node `y` below `u` forces `y = u`.
  have hno_key_below : ∀ y, X.IsKey y → X.hR.InSubtree u y → ∀ j, X.IsParI j b →
      X.hR.InSubtree y (X.nodeI j) → X.nodeI j = y ∧ ∃ b', j = .inr b' := by
    intro y hy huy j hj hyj
    cases j with
    | inl e =>
      exfalso
      have h1 : X.hR.InSubtree y b := hj.2.2.2 y hy hyj
      have h3 : X.hR.InSubtree u b := X.hR.inSubtree_trans X.hT huy h1
      exact hub (X.hR.inSubtree_antisymm X.hT h3 hbu)
    | inr b' =>
      refine ⟨?_, b', rfl⟩
      by_contra hne'
      have h1 := X.hR.inSubtree_parFin X.hT hyj hne'
      have h2 : X.hR.InSubtree y b := hj.2.2.2.2.2 y hy h1
      have h3 : X.hR.InSubtree u b := X.hR.inSubtree_trans X.hT huy h2
      exact hub (X.hR.inSubtree_antisymm X.hT h3 hbu)
  by_cases hku : X.IsKey u
  · -- `u` is itself branching: the item is `u`.
    have hbr : X.IsBr u := by
      rcases hku with h | h
      · exact h
      · exact absurd h.1 (ne_of_lt hlt)
    have hnz : ¬ X.IsZ u := fun h => absurd h.1 (ne_of_lt hlt)
    refine ⟨.inr u, ⟨hbr, hnz, hu0, hnb⟩, X.hR.inSubtree_self X.hT u, rfl, fun j hj huj => ?_⟩
    obtain ⟨hju, b', rfl⟩ := hno_key_below u hku (X.hR.inSubtree_self X.hT u) j hj huj
    simp only [nodeI] at hju
    rw [hju]
  · have hnb' : X.IsNb u b := X.isNb_of_parFin hku hu0 hnb
    have hd : (X.posKids u).card + (X.attSet u).card ≤ 1 := by
      have h1 : ¬ 3 ≤ X.dirs u := fun h => hku (Or.inl h)
      simp only [dirs, hlt, ite_true] at h1
      wr_omega
    -- No branching node lies strictly below `u` outside a child that holds leaves.
    have hbr_below : ∀ b', X.IsBr b' → X.hR.InSubtree u b' →
        ∃ c ∈ X.posKids u, X.hR.InSubtree c b' := by
      intro b' hb' hub'
      rcases (X.hR.inSubtree_iff_kid X.hT u b').mp hub' with h | ⟨c, hc, hcb⟩
      · exact absurd (h ▸ hb') (fun h' => hku (Or.inl h'))
      · obtain ⟨e, he⟩ := X.leafSet_nonempty_of_isBr hb'
        exact ⟨c, mem_posKids.mpr ⟨hc, ⟨e, X.leafSet_mono hcb he⟩⟩, hcb⟩
    by_cases hat : (X.attSet u).Nonempty
    · obtain ⟨e, he⟩ := hat
      have hpk : X.posKids u = ∅ := by
        have : 0 < (X.attSet u).card := Finset.card_pos.mpr ⟨e, he⟩
        exact Finset.card_eq_zero.mp (by wr_omega)
      have hat1 : X.attSet u = {e} := by
        have h1 : (X.attSet u).card ≤ 1 := by wr_omega
        exact Finset.eq_singleton_iff_unique_mem.mpr
          ⟨he, fun e' he' => Finset.card_le_one.mp h1 e' he' e he⟩
      have hls : X.leafSet u = {e} := by rw [X.leafSet_eq_attSet hpk, hat1]
      obtain ⟨heN, hatt⟩ := mem_attSet.mp he
      refine ⟨.inl e, ⟨heN, by rw [hatt]; exact hnb'⟩, ?_, by simp only [leafSetI, hls], ?_⟩
      · simp only [nodeI, hatt]
        exact X.hR.inSubtree_self X.hT u
      · intro j hj huj
        cases j with
        | inl e' =>
          have : e' ∈ X.leafSet u := mem_leafSet.mpr ⟨hj.1, huj⟩
          rw [hls, mem_singleton] at this
          rw [this]
        | inr b' =>
          obtain ⟨c, hc, -⟩ := hbr_below b' hj.1 huj
          rw [hpk] at hc
          exact absurd hc (Finset.notMem_empty c)
    · rw [Finset.not_nonempty_iff_eq_empty] at hat
      have hpkpos : 0 < (X.posKids u).card := by
        rcases Nat.eq_zero_or_pos (X.posKids u).card with h0 | h0
        · exfalso
          have := X.leafSet_eq_attSet (Finset.card_eq_zero.mp h0)
          rw [hat] at this
          rw [this] at hne
          exact Finset.not_nonempty_empty hne
        · exact h0
      obtain ⟨c, hc⟩ := Finset.card_pos.mp hpkpos
      have hpk1 : X.posKids u = {c} :=
        Finset.eq_singleton_iff_unique_mem.mpr ⟨hc, fun c' hc' => by
          have h1 : (X.posKids u).card ≤ 1 := by wr_omega
          exact Finset.card_le_one.mp h1 c' hc' c hc⟩
      have hls := X.leafSet_eq_kid hpk1 hat
      obtain ⟨hck, hcne⟩ := mem_posKids.mp hc
      have hnbc : X.IsNb (X.hR.parFin c) b := by rw [hck.2]; exact hnb'
      have hidx := hck.idxOf_lt
      have hck_lt : X.ord.idxOf c.1 < X.D.k := X.hR.idxOf_lt c
      obtain ⟨i, hi, hci, hli, huniq⟩ :=
        ih (X.D.k - X.ord.idxOf c.1) (by wr_omega) c rfl hck.1 hnbc hcne
      refine ⟨i, hi, hck.inSubtree (hT := X.hT) hci, hli.trans hls.symm, fun j hj huj => ?_⟩
      apply huniq j hj
      rcases (X.hR.inSubtree_iff_kid X.hT u (X.nodeI j)).mp huj with h | ⟨c', hc', hcj⟩
      · exfalso
        cases j with
        | inl e =>
          have : e ∈ X.attSet u := mem_attSet.mpr ⟨hj.1, h⟩
          rw [hat] at this
          exact Finset.notMem_empty e this
        | inr b' =>
          simp only [nodeI] at h
          exact hku (Or.inl (h ▸ hj.1))
      · obtain ⟨e, he⟩ := X.leafSetI_nonempty hj
        obtain ⟨heN, hje⟩ := X.mem_leafSetI hj he
        have hc'p : c' ∈ X.posKids u :=
          mem_posKids.mpr ⟨hc', ⟨e, mem_leafSet.mpr ⟨heN, X.hR.inSubtree_trans X.hT hcj hje⟩⟩⟩
        rw [hpk1, mem_singleton] at hc'p
        rw [← hc'p]
        exact hcj

/-- The items with parent `b` are the leaves attached at `b` and, for each child of `b` that holds
leaves, one item below it with the same leaves. -/
private lemma parI_cases {b : Fin X.D.k} {i : ℕ ⊕ Fin X.D.k} (h : X.IsParI i b) :
    (∃ e ∈ X.attSet b, i = .inl e) ∨
      ∃ c ∈ X.posKids b, X.hR.InSubtree c (X.nodeI i) ∧ X.leafSetI i = X.leafSet c ∧
        ∀ j, X.IsParI j b → X.hR.InSubtree c (X.nodeI j) → j = i := by
  have hkey := X.isParI_key h
  rcases (X.hR.inSubtree_iff_kid X.hT b (X.nodeI i)).mp (X.isParI_inSubtree h) with
    hnb | ⟨c, hc, hci⟩
  · left
    cases i with
    | inl e => exact ⟨e, mem_attSet.mpr ⟨h.1, hnb⟩, rfl⟩
    | inr b' => exact absurd hnb (X.isParI_inr_ne h)
  · right
    obtain ⟨e, he⟩ := X.leafSetI_nonempty h
    obtain ⟨heN, hie⟩ := X.mem_leafSetI h he
    have hcne : (X.leafSet c).Nonempty := ⟨e, mem_leafSet.mpr ⟨heN, X.hR.inSubtree_trans X.hT hci hie⟩⟩
    have hnbc : X.IsNb (X.hR.parFin c) b := by rw [hc.2]; exact X.isNb_self hkey
    obtain ⟨i', hi', hci', hli', huniq⟩ := X.unique_item c hc.1 hnbc hcne
    have hii : i = i' := huniq i h hci
    subst hii
    exact ⟨c, mem_posKids.mpr ⟨hc, hcne⟩, hci', hli', huniq⟩

/-- Each leaf attached at a key node `b` is an item with parent `b`. -/
private lemma isParI_of_attSet {b : Fin X.D.k} (hkey : X.IsKey b) {e : ℕ} (he : e ∈ X.attSet b) :
    X.IsParI (.inl e) b := by
  obtain ⟨heN, hatt⟩ := mem_attSet.mp he
  exact ⟨heN, by rw [hatt]; exact X.isNb_self hkey⟩

/-- Below each child of a key node `b` that holds leaves there is an item with parent `b`. -/
private lemma exists_isParI_of_posKids {b c : Fin X.D.k} (hkey : X.IsKey b) (hc : c ∈ X.posKids b) :
    ∃ i, X.IsParI i b ∧ X.hR.InSubtree c (X.nodeI i) ∧ X.leafSetI i = X.leafSet c := by
  obtain ⟨hck, hcne⟩ := mem_posKids.mp hc
  have hnbc : X.IsNb (X.hR.parFin c) b := by rw [hck.2]; exact X.isNb_self hkey
  obtain ⟨i, hi, hci, hli, -⟩ := X.unique_item c hck.1 hnbc hcne
  exact ⟨i, hi, hci, hli⟩

/-- Two different items with the same parent have disjoint leaves. -/
private lemma leafSetI_disjoint {b : Fin X.D.k} {i j : ℕ ⊕ Fin X.D.k} (hi : X.IsParI i b)
    (hj : X.IsParI j b) (hne : i ≠ j) : Disjoint (X.leafSetI i) (X.leafSetI j) := by
  rw [Finset.disjoint_left]
  intro e hei hej
  obtain ⟨heN, hie⟩ := X.mem_leafSetI hi hei
  obtain ⟨-, hje⟩ := X.mem_leafSetI hj hej
  rcases X.parI_cases hi with ⟨e₁, he₁, rfl⟩ | ⟨c₁, hc₁, hc₁i, -, hu₁⟩
  · simp only [leafSetI, mem_singleton] at hei
    subst hei
    rcases X.parI_cases hj with ⟨e₂, he₂, rfl⟩ | ⟨c₂, hc₂, hc₂j, -, -⟩
    · simp only [leafSetI, mem_singleton] at hej
      exact hne (by rw [hej])
    · have h1 : e ∈ X.leafSet c₂ :=
        mem_leafSet.mpr ⟨heN, X.hR.inSubtree_trans X.hT hc₂j hje⟩
      exact Finset.disjoint_left.mp (X.attSet_disjoint_kid (mem_posKids.mp hc₂).1) he₁ h1
  · rcases X.parI_cases hj with ⟨e₂, he₂, rfl⟩ | ⟨c₂, hc₂, hc₂j, -, -⟩
    · simp only [leafSetI, mem_singleton] at hej
      subst hej
      have h1 : e ∈ X.leafSet c₁ :=
        mem_leafSet.mpr ⟨heN, X.hR.inSubtree_trans X.hT hc₁i hie⟩
      exact Finset.disjoint_left.mp (X.attSet_disjoint_kid (mem_posKids.mp hc₁).1) he₂ h1
    · by_cases hc : c₁ = c₂
      · subst hc
        exact hne (hu₁ j hj hc₂j).symm
      · have h1 : e ∈ X.leafSet c₁ :=
          mem_leafSet.mpr ⟨heN, X.hR.inSubtree_trans X.hT hc₁i hie⟩
        have h2 : e ∈ X.leafSet c₂ :=
          mem_leafSet.mpr ⟨heN, X.hR.inSubtree_trans X.hT hc₂j hje⟩
        exact Finset.disjoint_left.mp
          (X.leafSet_kid_disjoint (mem_posKids.mp hc₁).1 (mem_posKids.mp hc₂).1 hc) h1 h2

/-- The leaves below a key node `b` are the leaves of the items with parent `b`. -/
lemma mem_leafSet_iff_parI {b : Fin X.D.k} (hkey : X.IsKey b) {e : ℕ} :
    e ∈ X.leafSet b ↔ ∃ i, X.IsParI i b ∧ e ∈ X.leafSetI i := by
  constructor
  · intro he
    rcases mem_leafSet_iff.mp he with h | ⟨c, hc, hec⟩
    · exact ⟨.inl e, X.isParI_of_attSet hkey h, mem_singleton_self e⟩
    · obtain ⟨i, hi, -, hli⟩ :=
        X.exists_isParI_of_posKids hkey (mem_posKids.mpr ⟨hc, ⟨e, hec⟩⟩)
      exact ⟨i, hi, hli ▸ hec⟩
  · rintro ⟨i, hi, hei⟩
    exact X.leafSetI_subset hi hei

/-- A walk of `T` from a leaf of an item with parent `b` to any other leaf that is not a leaf of
this item passes through `b`. -/
lemma mem_support_of_parI {b : Fin X.D.k} {i : ℕ ⊕ Fin X.D.k} (hi : X.IsParI i b)
    {e₁ e₂ : ℕ} (he₁ : e₁ ∈ X.leafSetI i) (he₂N : e₂ < X.N) (he₂ : e₂ ∉ X.leafSetI i)
    (w : X.D.tree.Walk (X.att e₁) (X.att e₂)) : b ∈ w.support := by
  obtain ⟨-, hie⟩ := X.mem_leafSetI hi he₁
  rcases X.parI_cases hi with ⟨e, he, rfl⟩ | ⟨c, hc, hci, hli, -⟩
  · simp only [leafSetI, mem_singleton] at he₁
    subst he₁
    rw [← (mem_attSet.mp he).2]
    exact w.start_mem_support
  · have hck := (mem_posKids.mp hc).1
    have h1 : X.hR.InSubtree c (X.att e₁) := X.hR.inSubtree_trans X.hT hci hie
    have h2 : ¬ X.hR.InSubtree c (X.att e₂) := fun h2 => by
      have : e₂ ∈ X.leafSet c := mem_leafSet.mpr ⟨he₂N, h2⟩
      rw [← hli] at this
      exact he₂ this
    have := (X.hR.mem_support_of_exit X.hT h1 h2 w).2
    rw [hck.2] at this
    exact this

/-! ## Every item has one parent -/

/-- `i` is an item: a leaf `e < N`, or a branching node that is not the top. -/
@[expose] def IsItem : ℕ ⊕ Fin X.D.k → Prop
  | .inl e => e < X.N
  | .inr b => X.IsBr b ∧ ¬ X.IsZ b

lemma isItem_of_isParI {i : ℕ ⊕ Fin X.D.k} {o : Fin X.D.k} (h : X.IsParI i o) : X.IsItem i := by
  cases i with
  | inl e => exact h.1
  | inr b => exact ⟨h.1, h.2.1⟩

lemma isParI_unique {i : ℕ ⊕ Fin X.D.k} {o o' : Fin X.D.k} (h : X.IsParI i o)
    (h' : X.IsParI i o') : o = o' := by
  cases i with
  | inl e => exact X.isNb_unique h.2 h'.2
  | inr b => exact X.isNb_unique h.2.2.2 h'.2.2.2

/-- If some key node lies above `u`, a deepest one exists. -/
private lemma exists_isNb {u : Fin X.D.k} (h : ∃ y, X.IsKey y ∧ X.hR.InSubtree y u) :
    ∃ x, X.IsNb u x := by
  classical
  let S := univ.filter (fun y : Fin X.D.k => X.IsKey y ∧ X.hR.InSubtree y u)
  obtain ⟨y₀, hy₀⟩ := h
  have hS : S.Nonempty := ⟨y₀, by simp only [S, mem_filter, mem_univ, true_and]; exact hy₀⟩
  obtain ⟨x, hxS, hmax⟩ := S.exists_max_image (fun y => X.ord.idxOf y.1) hS
  simp only [S, mem_filter, mem_univ, true_and] at hxS
  refine ⟨x, hxS.1, hxS.2, fun y hy hyu => ?_⟩
  rcases X.hR.inSubtree_total X.hT hyu hxS.2 with h | h
  · exact h
  · by_cases hxy : y = x
    · rw [hxy]
      exact X.hR.inSubtree_self X.hT x
    · have h1 := X.hR.idxOf_lt_of_inSubtree X.hT h hxy
      have h2 := hmax y (by simp only [S, mem_filter, mem_univ, true_and]; exact ⟨hy, hyu⟩)
      wr_omega

/-- Every leaf lies below the top. -/
private lemma inSubtree_of_isZ {z : Fin X.D.k} (hz : X.IsZ z) {e : ℕ} (he : e < X.N) :
    X.hR.InSubtree z (X.att e) := by
  have : e ∈ X.leafSet z := by rw [X.leafSet_eq_range hz.1]; exact mem_range.mpr he
  exact (mem_leafSet.mp this).2

/-- Every branching node other than the top lies strictly below the top. -/
private lemma inSubtree_of_isZ_of_isBr {z b : Fin X.D.k} (hz : X.IsZ z) (hb : X.IsBr b)
    (hbz : ¬ X.IsZ b) : X.hR.InSubtree z b ∧ b ≠ z := by
  obtain ⟨e, he⟩ := X.leafSet_nonempty_of_isBr hb
  obtain ⟨heN, hbe⟩ := mem_leafSet.mp he
  refine ⟨?_, fun h => hbz (h ▸ hz)⟩
  rcases X.hR.inSubtree_total X.hT hbe (X.inSubtree_of_isZ hz heN) with h | h
  · exfalso
    have h1 := card_le_card (X.leafSet_mono h)
    rw [hz.1] at h1
    exact hbz (X.isZ_of_isBr_of_card hb (le_antisymm (X.card_leafSet_le b) h1))
  · exact h

/-- When a top exists, every item has a parent. -/
private lemma exists_isParI {z : Fin X.D.k} (hz : X.IsZ z) {i : ℕ ⊕ Fin X.D.k} (hi : X.IsItem i) :
    ∃ o, X.IsParI i o := by
  cases i with
  | inl e =>
    obtain ⟨o, ho⟩ := X.exists_isNb ⟨z, Or.inr hz, X.inSubtree_of_isZ hz hi⟩
    exact ⟨o, hi, ho⟩
  | inr b =>
    obtain ⟨hzb, hbz⟩ := X.inSubtree_of_isZ_of_isBr hz hi.1 hi.2
    have hb0 : b.1 ≠ 0 := by
      intro hb0
      have hbr : b = X.root := Fin.ext hb0
      have h1 : (X.leafSet b).card = X.N := by rw [hbr, leafSet_root, card_range]
      exact hi.2 (X.isZ_of_isBr_of_card hi.1 h1)
    obtain ⟨o, ho⟩ := X.exists_isNb ⟨z, Or.inr hz, X.hR.inSubtree_parFin X.hT hzb hbz⟩
    exact ⟨o, hi.1, hi.2, hb0, ho⟩

/-! ## The children of a key node -/

/-- The items whose parent is `o`. -/
@[expose] noncomputable def kidsI (o : Fin X.D.k) : Finset (ℕ ⊕ Fin X.D.k) := by
  classical exact ((range X.N).disjSum univ).filter (fun i => X.IsParI i o)

lemma mem_kidsI {o : Fin X.D.k} {i : ℕ ⊕ Fin X.D.k} : i ∈ X.kidsI o ↔ X.IsParI i o := by
  classical
  simp only [kidsI, mem_filter, and_iff_right_iff_imp]
  intro h
  cases i with
  | inl e => exact Finset.inl_mem_disjSum.mpr (mem_range.mpr h.1)
  | inr b => exact Finset.inr_mem_disjSum.mpr (mem_univ b)

/-- A key node has one child item for each attached leaf and for each child that holds leaves. -/
private lemma card_kidsI {o : Fin X.D.k} (hkey : X.IsKey o) :
    (X.kidsI o).card = (X.attSet o).card + (X.posKids o).card := by
  classical
  let f : Fin X.D.k → ℕ ⊕ Fin X.D.k := fun c =>
    if hc : c ∈ X.posKids o then Classical.choose (X.exists_isParI_of_posKids hkey hc) else .inl 0
  have hf : ∀ c (hc : c ∈ X.posKids o), X.IsParI (f c) o ∧ X.hR.InSubtree c (X.nodeI (f c)) := by
    intro c hc
    simp only [f, hc, ↓reduceDIte]
    exact ⟨(Classical.choose_spec (X.exists_isParI_of_posKids hkey hc)).1,
      (Classical.choose_spec (X.exists_isParI_of_posKids hkey hc)).2.1⟩
  have hinj : Set.InjOn f (X.posKids o) := by
    intro c₁ hc₁ c₂ hc₂ heq
    by_contra hne
    have h1 := (hf c₁ hc₁).2
    have h2 := (hf c₂ hc₂).2
    rw [heq] at h1
    exact (mem_posKids.mp hc₁).1.not_inSubtree X.hT (mem_posKids.mp hc₂).1 hne h1 h2
  have heq : X.kidsI o = (X.attSet o).map ⟨Sum.inl, Sum.inl_injective⟩ ∪ (X.posKids o).image f := by
    ext i
    rw [mem_kidsI, mem_union, mem_map, mem_image]
    constructor
    · intro hi
      rcases X.parI_cases hi with ⟨e, he, rfl⟩ | ⟨c, hc, hci, -, huniq⟩
      · exact Or.inl ⟨e, he, rfl⟩
      · exact Or.inr ⟨c, hc, huniq _ (hf c hc).1 (hf c hc).2⟩
    · rintro (⟨e, he, rfl⟩ | ⟨c, hc, rfl⟩)
      · exact X.isParI_of_attSet hkey he
      · exact (hf c hc).1
  rw [heq, card_union_of_disjoint, card_map, card_image_of_injOn hinj]
  rw [Finset.disjoint_left]
  rintro i hi1 hi2
  obtain ⟨e, he, rfl⟩ := mem_map.mp hi1
  obtain ⟨c, hc, hce⟩ := mem_image.mp hi2
  have h1 := (hf c hc).2
  rw [hce] at h1
  change X.hR.InSubtree c (X.att e) at h1
  rw [(mem_attSet.mp he).2] at h1
  exact (mem_posKids.mp hc).1.ne_of_inSubtree h1 rfl

/-- A branching node that is not the top has at least two child items. -/
lemma two_le_card_kidsI {b : Fin X.D.k} (hb : X.IsBr b) (hbz : ¬ X.IsZ b) :
    2 ≤ (X.kidsI b).card := by
  rw [X.card_kidsI (Or.inl hb)]
  have hlt : (X.leafSet b).card < X.N := by
    rcases Nat.lt_or_ge (X.leafSet b).card X.N with h | h
    · exact h
    · exact absurd (X.isZ_of_isBr_of_card hb (le_antisymm (X.card_leafSet_le b) h)) hbz
  have := hb
  unfold IsBr dirs at this
  simp only [hlt, ite_true] at this
  wr_omega

/-- The top has one child item for each of its directions. -/
private lemma card_kidsI_isZ {z : Fin X.D.k} (hz : X.IsZ z) : (X.kidsI z).card = X.dirs z := by
  rw [X.card_kidsI (Or.inr hz)]
  unfold dirs
  simp only [hz.1, lt_irrefl, ite_false]
  wr_omega

/-! ## The boundary of the leaves below a node -/

/-- Korhonen's vertex condition argument: the boundary in `H(G)` of the leaves below a node `b`
lies in the adhesion of `T` at the edge from `b` to its parent. -/
private lemma bd_leafSet_subset {G : Graph} (hD : X.D.IsTreeDecomposition G) (hN : X.N = G.n + G.m)
    (hatt : ∀ e < X.N, (HGraph.ofGraphNat G).inc e ⊆ X.D.bag (X.att e)) (b : Fin X.D.k) :
    (HGraph.ofGraphNat G).bd (X.leafSet b) ⊆ X.D.bag b ∩ X.D.bag (X.hR.parFin b) := by
  intro v hv
  obtain ⟨⟨e₁, he₁, -, hv₁⟩, ⟨e₂, he₂E, he₂, hv₂⟩⟩ := HGraph.mem_bd.mp hv
  have he₂N : e₂ < X.N := by
    have : e₂ ∈ Finset.range (G.n + G.m) := he₂E
    rw [hN]; exact mem_range.mp this
  obtain ⟨he₁N, hb₁⟩ := mem_leafSet.mp he₁
  have hb₂ : ¬ X.hR.InSubtree b (X.att e₂) := fun h => he₂ (mem_leafSet.mpr ⟨he₂N, h⟩)
  have hx : v ∈ X.D.bag (X.att e₁) := hatt e₁ he₁N hv₁
  have hy : v ∈ X.D.bag (X.att e₂) := hatt e₂ he₂N hv₂
  have hvn : v < G.n := hD.2.2.2.2.1 _ v hx
  obtain ⟨p, hp, -⟩ := X.hT.existsUnique_path (X.att e₁) (X.att e₂)
  obtain ⟨hbp, hpp⟩ := X.hR.mem_support_of_exit X.hT hb₁ hb₂ p
  exact mem_inter.mpr ⟨SuperbranchDecomp.mem_bag_of_mem_path_support hD hvn hx hy hp hbp,
    SuperbranchDecomp.mem_bag_of_mem_path_support hD hvn hx hy hp hpp⟩

lemma card_bd_leafSet_le {G : Graph} (hD : X.D.IsTreeDecomposition G) (hN : X.N = G.n + G.m)
    (hatt : ∀ e < X.N, (HGraph.ofGraphNat G).inc e ⊆ X.D.bag (X.att e)) {a : ℕ}
    (hadh : ∀ s t : Fin X.D.k, X.D.tree.Adj s t → (X.D.bag s ∩ X.D.bag t).card ≤ a)
    {b : Fin X.D.k} (hb0 : b.1 ≠ 0) :
    ((HGraph.ofGraphNat G).bd (X.leafSet b)).card ≤ a :=
  (card_le_card (X.bd_leafSet_subset hD hN hatt b)).trans (hadh _ _ (X.hR.adj_parFin hb0))

/-! ## The center and the final parents

The node of `T'` that the program keeps as the center of its star is a branching node `c`. When
the top `z` branches, `c = z`. Otherwise the top has exactly two child items (`card_kidsI_isZ`);
Korhonen's contraction of the degree-`2` node `z` joins them by an edge. One of them is a
branching node, which we take as `c`, and the other one becomes a child of `c`. -/

/-- `c` is a valid center for the top `z`. -/
@[expose] def IsCenter (z c : Fin X.D.k) : Prop :=
  X.IsZ z ∧ X.IsBr c ∧ (X.IsBr z → c = z) ∧ (¬ X.IsBr z → X.IsParI (.inr c) z)

/-- The parent of item `i` in `T'` when `c` is the center. -/
@[expose] def IsParF (z c : Fin X.D.k) (i : ℕ ⊕ Fin X.D.k) (o : Fin X.D.k) : Prop :=
  i ≠ .inr c ∧ ((X.IsParI i o ∧ X.IsBr o) ∨ (X.IsParI i z ∧ ¬ X.IsBr z ∧ o = c))

/-- With at least three leaves there is a center. -/
lemma exists_isCenter (hN : 3 ≤ X.N) : ∃ z c, X.IsCenter z c := by
  classical
  obtain ⟨z, hz⟩ := X.exists_isZ (by wr_omega)
  by_cases hzb : X.IsBr z
  · exact ⟨z, z, hz, hzb, fun _ => rfl, fun h => absurd hzb h⟩
  · have hcard : (X.kidsI z).card = 2 := by
      rw [X.card_kidsI_isZ hz]
      unfold IsBr at hzb
      have := hz.2
      wr_omega
    obtain ⟨i₁, i₂, hne, hk⟩ := Finset.card_eq_two.mp hcard
    have h₁ : X.IsParI i₁ z := X.mem_kidsI.mp (by rw [hk]; exact mem_insert_self _ _)
    have h₂ : X.IsParI i₂ z := X.mem_kidsI.mp (by rw [hk]; simp)
    have hcov : X.leafSet z ⊆ X.leafSetI i₁ ∪ X.leafSetI i₂ := by
      intro e he
      obtain ⟨i, hi, hei⟩ := (X.mem_leafSet_iff_parI (Or.inr hz)).mp he
      have : i ∈ X.kidsI z := X.mem_kidsI.mpr hi
      rw [hk, mem_insert, mem_singleton] at this
      rcases this with rfl | rfl
      · exact mem_union_left _ hei
      · exact mem_union_right _ hei
    -- Not both child items are leaves, since there are at least three leaves.
    have hb : (∃ b, i₁ = .inr b) ∨ (∃ b, i₂ = .inr b) := by
      by_contra hno
      simp only [not_or, not_exists] at hno
      have hc1 : (X.leafSetI i₁).card ≤ 1 := by
        cases i₁ with
        | inl e => simp [leafSetI]
        | inr b => exact absurd rfl (hno.1 b)
      have hc2 : (X.leafSetI i₂).card ≤ 1 := by
        cases i₂ with
        | inl e => simp [leafSetI]
        | inr b => exact absurd rfl (hno.2 b)
      have := (card_le_card hcov).trans (card_union_le _ _)
      rw [hz.1] at this
      wr_omega
    rcases hb with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · exact ⟨z, b, hz, h₁.1, fun h => absurd h hzb, fun _ => h₁⟩
    · exact ⟨z, b, hz, h₂.1, fun h => absurd h hzb, fun _ => h₂⟩

variable {z c : Fin X.D.k}

private lemma isParF_unique (hC : X.IsCenter z c) {i : ℕ ⊕ Fin X.D.k} {o o' : Fin X.D.k}
    (h : X.IsParF z c i o) (h' : X.IsParF z c i o') : o = o' := by
  rcases h.2 with ⟨h1, hb1⟩ | ⟨h1, hzb, rfl⟩ <;> rcases h'.2 with ⟨h2, hb2⟩ | ⟨h2, hzb', rfl⟩
  · exact X.isParI_unique h1 h2
  · exact absurd (X.isParI_unique h1 h2 ▸ hb1) hzb'
  · exact absurd (X.isParI_unique h2 h1 ▸ hb2) hzb
  · rfl

private lemma isParF_isItem {i : ℕ ⊕ Fin X.D.k} {o : Fin X.D.k} (h : X.IsParF z c i o) : X.IsItem i := by
  rcases h.2 with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact X.isItem_of_isParI h1
  · exact X.isItem_of_isParI h1

private lemma isParF_isBr (hC : X.IsCenter z c) {i : ℕ ⊕ Fin X.D.k} {o : Fin X.D.k}
    (h : X.IsParF z c i o) : X.IsBr o := by
  rcases h.2 with ⟨-, h1⟩ | ⟨-, -, rfl⟩
  · exact h1
  · exact hC.2.1

/-- Away from the center, the final parent is the parent of `IsParI`. -/
private lemma isParF_iff (hC : X.IsCenter z c) {b : Fin X.D.k} (hb : X.IsBr b) (hbc : b ≠ c)
    {i : ℕ ⊕ Fin X.D.k} : X.IsParF z c i b ↔ X.IsParI i b := by
  constructor
  · rintro ⟨-, ⟨h1, -⟩ | ⟨-, -, h2⟩⟩
    · exact h1
    · exact absurd h2 hbc
  · intro h
    refine ⟨?_, Or.inl ⟨h, hb⟩⟩
    rintro rfl
    by_cases hzb : X.IsBr z
    · exact h.2.1 (hC.2.2.1 hzb ▸ hC.1)
    · have := X.isParI_unique h (hC.2.2.2 hzb)
      exact hzb (this ▸ hb)

/-- Every item other than the center has a final parent. -/
private lemma exists_isParF (hC : X.IsCenter z c) {i : ℕ ⊕ Fin X.D.k} (hi : X.IsItem i)
    (hic : i ≠ .inr c) : ∃ o, X.IsParF z c i o := by
  obtain ⟨o, ho⟩ := X.exists_isParI hC.1 hi
  rcases X.isParI_key ho with hob | hoz
  · exact ⟨o, hic, Or.inl ⟨ho, hob⟩⟩
  · have hoz' : o = z := X.isZ_unique hoz hC.1
    subst hoz'
    by_cases hzb : X.IsBr o
    · exact ⟨o, hic, Or.inl ⟨ho, hzb⟩⟩
    · exact ⟨c, hic, Or.inr ⟨ho, hzb, rfl⟩⟩

/-- The final children of the center: their leaf sets cover all leaves. -/
lemma exists_isParF_center (hC : X.IsCenter z c) {e : ℕ} (he : e < X.N) :
    ∃ i, X.IsParF z c i c ∧ e ∈ X.leafSetI i := by
  have hez : e ∈ X.leafSet z := by rw [X.leafSet_eq_range hC.1.1]; exact mem_range.mpr he
  by_cases hzb : X.IsBr z
  · have hcz := hC.2.2.1 hzb
    subst hcz
    obtain ⟨i, hi, hei⟩ := (X.mem_leafSet_iff_parI (Or.inr hC.1)).mp hez
    refine ⟨i, ⟨?_, Or.inl ⟨hi, hzb⟩⟩, hei⟩
    rintro rfl
    exact hi.2.1 hC.1
  · have hcz := hC.2.2.2 hzb
    obtain ⟨i, hi, hei⟩ := (X.mem_leafSet_iff_parI (Or.inr hC.1)).mp hez
    by_cases hic : i = .inr c
    · subst hic
      obtain ⟨j, hj, hej⟩ := (X.mem_leafSet_iff_parI (Or.inl hC.2.1)).mp hei
      refine ⟨j, ⟨?_, Or.inl ⟨hj, hC.2.1⟩⟩, hej⟩
      rintro rfl
      exact X.isParI_inr_ne hj rfl
    · exact ⟨i, ⟨hic, Or.inr ⟨hi, hzb, rfl⟩⟩, hei⟩

/-- When the top does not branch, it has only two child items: the center and one more. -/
private lemma eq_of_isParI_top (hC : X.IsCenter z c) (hzb : ¬ X.IsBr z) {i j : ℕ ⊕ Fin X.D.k}
    (hi : X.IsParI i z) (hj : X.IsParI j z) (hic : i ≠ .inr c) (hjc : j ≠ .inr c) : i = j := by
  classical
  by_contra hij
  have hcard : (X.kidsI z).card = 2 := by
    rw [X.card_kidsI_isZ hC.1]
    unfold IsBr at hzb
    have := hC.1.2
    wr_omega
  have hsub : ({.inr c, i, j} : Finset (ℕ ⊕ Fin X.D.k)) ⊆ X.kidsI z := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact X.mem_kidsI.mpr (hC.2.2.2 hzb)
    · exact X.mem_kidsI.mpr hi
    · exact X.mem_kidsI.mpr hj
  have h3 := card_le_card hsub
  rw [hcard, card_insert_of_notMem (by simp [Ne.symm hic, Ne.symm hjc]),
    card_insert_of_notMem (by simp [hij]), card_singleton] at h3
  wr_omega

/-- A walk from a leaf of a final child of the center to a leaf outside that child passes through
the center. -/
lemma mem_support_center (hC : X.IsCenter z c) {i : ℕ ⊕ Fin X.D.k} (hi : X.IsParF z c i c)
    {e₁ e₂ : ℕ} (he₁ : e₁ ∈ X.leafSetI i) (he₂N : e₂ < X.N) (he₂ : e₂ ∉ X.leafSetI i)
    (w : X.D.tree.Walk (X.att e₁) (X.att e₂)) : c ∈ w.support := by
  rcases hi.2 with ⟨h1, -⟩ | ⟨h1, hzb, -⟩
  · exact X.mem_support_of_parI h1 he₁ he₂N he₂ w
  · have hez : e₂ ∈ X.leafSet z := by
      rw [X.leafSet_eq_range hC.1.1]; exact mem_range.mpr he₂N
    obtain ⟨j, hj, hej⟩ := (X.mem_leafSet_iff_parI (Or.inr hC.1)).mp hez
    have hjc : j = .inr c := by
      by_contra hjc
      exact he₂ (X.eq_of_isParI_top hC hzb h1 hj hi.1 hjc ▸ hej)
    subst hjc
    have hc2 : X.hR.InSubtree c (X.att e₂) := (mem_leafSet.mp hej).2
    have hc1 : ¬ X.hR.InSubtree c (X.att e₁) := by
      intro h
      have hne : (.inr c : ℕ ⊕ Fin X.D.k) ≠ i := fun h' => hi.1 h'.symm
      have hdis := X.leafSetI_disjoint (hC.2.2.2 hzb) h1 hne
      exact Finset.disjoint_left.mp hdis (mem_leafSet.mpr ⟨(X.mem_leafSetI h1 he₁).1, h⟩) he₁
    have := (X.hR.mem_support_of_exit X.hT hc2 hc1 w.reverse).1
    rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this

/-- Two different final children of the center have disjoint leaf sets. -/
lemma leafSetI_disjoint_center (hC : X.IsCenter z c) {i j : ℕ ⊕ Fin X.D.k}
    (hi : X.IsParF z c i c) (hj : X.IsParF z c j c) (hne : i ≠ j) :
    Disjoint (X.leafSetI i) (X.leafSetI j) := by
  rcases hi.2 with ⟨h1, -⟩ | ⟨h1, hzb, -⟩ <;> rcases hj.2 with ⟨h2, -⟩ | ⟨h2, hzb', -⟩
  · exact X.leafSetI_disjoint h1 h2 hne
  · have hcz := hC.2.2.2 hzb'
    have hne' : (.inr c : ℕ ⊕ Fin X.D.k) ≠ j := fun h => hj.1 h.symm
    exact Finset.disjoint_of_subset_left (X.leafSetI_subset h1) (X.leafSetI_disjoint hcz h2 hne')
  · have hcz := hC.2.2.2 hzb
    have hne' : (.inr c : ℕ ⊕ Fin X.D.k) ≠ i := fun h => hi.1 h.symm
    exact (Finset.disjoint_of_subset_left (X.leafSetI_subset h2)
      (X.leafSetI_disjoint hcz h1 hne')).symm
  · exact absurd (X.eq_of_isParI_top hC hzb h1 h2 hi.1 hj.1) hne

/-! ## Counting the final children -/

/-- The branching nodes that are not the top. -/
@[expose] noncomputable def brItems : Finset (Fin X.D.k) := by
  classical exact univ.filter (fun b => X.IsBr b ∧ ¬ X.IsZ b)

/-- All items. -/
@[expose] noncomputable def items : Finset (ℕ ⊕ Fin X.D.k) := (range X.N).disjSum X.brItems

lemma mem_items {i : ℕ ⊕ Fin X.D.k} : i ∈ X.items ↔ X.IsItem i := by
  classical
  cases i with
  | inl e => simp only [items, Finset.inl_mem_disjSum, mem_range]; rfl
  | inr b => simp only [items, Finset.inr_mem_disjSum, brItems, mem_filter, mem_univ, true_and]; rfl

/-- The final children of `o`. -/
@[expose] noncomputable def kidsF (z c o : Fin X.D.k) : Finset (ℕ ⊕ Fin X.D.k) := by
  classical exact X.items.filter (fun i => X.IsParF z c i o)

lemma mem_kidsF {o : Fin X.D.k} {i : ℕ ⊕ Fin X.D.k} : i ∈ X.kidsF z c o ↔ X.IsParF z c i o := by
  classical
  simp only [kidsF, mem_filter, and_iff_right_iff_imp]
  exact fun h => X.mem_items.mpr (X.isParF_isItem h)

/-- The center has at least three final children. -/
lemma three_le_card_kidsF (hC : X.IsCenter z c) : 3 ≤ (X.kidsF z c c).card := by
  classical
  by_cases hzb : X.IsBr z
  · have hcz := hC.2.2.1 hzb
    subst hcz
    have heq : X.kidsF c c c = X.kidsI c := by
      ext i
      rw [mem_kidsF, mem_kidsI]
      constructor
      · rintro ⟨-, ⟨h, -⟩ | ⟨h, -, -⟩⟩ <;> exact h
      · intro h
        exact ⟨fun h' => by subst h'; exact h.2.1 hC.1, Or.inl ⟨h, hzb⟩⟩
    rw [heq, X.card_kidsI_isZ hC.1]
    exact hzb
  · have hcz := hC.2.2.2 hzb
    have hcz' : ¬ X.IsZ c := hcz.2.1
    obtain ⟨ρ, hρ, hρc⟩ : ∃ ρ, X.IsParI ρ z ∧ ρ ≠ .inr c := by
      have hcard : (X.kidsI z).card = 2 := by
        rw [X.card_kidsI_isZ hC.1]; unfold IsBr at hzb; have := hC.1.2; wr_omega
      obtain ⟨i₁, i₂, hne, hk⟩ := Finset.card_eq_two.mp hcard
      have h₁ : X.IsParI i₁ z := X.mem_kidsI.mp (by rw [hk]; exact mem_insert_self _ _)
      have h₂ : X.IsParI i₂ z := X.mem_kidsI.mp (by rw [hk]; simp)
      by_cases h : i₁ = .inr c
      · exact ⟨i₂, h₂, fun h' => hne (h.trans h'.symm)⟩
      · exact ⟨i₁, h₁, h⟩
    have hsub : insert ρ (X.kidsI c) ⊆ X.kidsF z c c := by
      intro i hi
      rw [mem_insert] at hi
      rw [mem_kidsF]
      rcases hi with rfl | hi
      · exact ⟨hρc, Or.inr ⟨hρ, hzb, rfl⟩⟩
      · have h := X.mem_kidsI.mp hi
        exact ⟨fun h' => by subst h'; exact X.isParI_inr_ne h rfl, Or.inl ⟨h, hC.2.1⟩⟩
    have hρn : ρ ∉ X.kidsI c := by
      intro h
      have := X.isParI_unique (X.mem_kidsI.mp h) hρ
      subst this
      exact hzb hC.2.1
    have h2 := X.two_le_card_kidsI hC.2.1 hcz'
    have := card_le_card hsub
    rw [card_insert_of_notMem hρn] at this
    wr_omega

/-- A branching node other than the center is not the top. -/
lemma not_isZ_of_ne_center (hC : X.IsCenter z c) {b : Fin X.D.k} (hb : X.IsBr b) (hbc : b ≠ c) :
    ¬ X.IsZ b := by
  intro hbz
  have hbz' := X.isZ_unique hbz hC.1
  subst hbz'
  by_cases hzb : X.IsBr b
  · exact hbc (hC.2.2.1 hzb).symm
  · exact hzb hb

/-! ## The items at the center during the splits

The program splits the branching nodes other than the center in the reverse order of `ord`, so
every node is split after all nodes below it. After the nodes at places `j, j+1, …` of `ord` are
split (`IsDone`), the items that hang at the center are those that are not below a split node
(`IsTop`). -/

/-- `b` is split once the program has passed place `j` of `ord`. -/
@[expose] def IsDone (c : Fin X.D.k) (j : ℕ) (b : Fin X.D.k) : Prop :=
  X.IsBr b ∧ b ≠ c ∧ j ≤ X.ord.idxOf b.1

/-- Item `i` hangs at the center once the program has passed place `j` of `ord`. -/
@[expose] def IsTop (z c : Fin X.D.k) (j : ℕ) (i : ℕ ⊕ Fin X.D.k) : Prop :=
  X.IsItem i ∧ i ≠ .inr c ∧ (∀ b, i = .inr b → X.IsDone c j b) ∧
    ∀ o, X.IsParF z c i o → ¬ X.IsDone c j o

/-- Before any split, the items at the center are the leaves. -/
lemma isTop_init {j : ℕ} (hj : X.D.k ≤ j) {i : ℕ ⊕ Fin X.D.k} :
    X.IsTop z c j i ↔ ∃ e < X.N, i = .inl e := by
  have hnd : ∀ b, ¬ X.IsDone c j b := fun b hb => by
    have := X.hR.idxOf_lt b
    have := hb.2.2
    wr_omega
  constructor
  · rintro ⟨hi, -, hb, -⟩
    cases i with
    | inl e => exact ⟨e, hi, rfl⟩
    | inr b => exact absurd (hb b rfl) (hnd b)
  · rintro ⟨e, he, rfl⟩
    exact ⟨he, fun h => Sum.inl_ne_inr h, fun b h => Sum.inl_ne_inr h |>.elim,
      fun o _ => hnd o⟩

/-- After all splits, the items at the center are the final children of the center. -/
lemma isTop_zero (hC : X.IsCenter z c) {i : ℕ ⊕ Fin X.D.k} :
    X.IsTop z c 0 i ↔ X.IsParF z c i c := by
  constructor
  · rintro ⟨hi, hic, -, hpar⟩
    obtain ⟨o, ho⟩ := X.exists_isParF hC hi hic
    have hoc : o = c := by
      by_contra hoc
      exact hpar o ho ⟨X.isParF_isBr hC ho, hoc, Nat.zero_le _⟩
    rw [hoc] at ho
    exact ho
  · intro h
    refine ⟨X.isParF_isItem h, h.1, fun b hb => ?_, fun o ho hdone => ?_⟩
    · subst hb
      exact ⟨(X.isParF_isItem h).1, fun h' => h.1 (h' ▸ rfl), Nat.zero_le _⟩
    · exact hdone.2.1 (X.isParF_unique hC ho h)

private lemma idxOf_lt_of_isParI_inr {b o : Fin X.D.k} (h : X.IsParI (.inr b) o) :
    X.ord.idxOf o.1 < X.ord.idxOf b.1 :=
  X.hR.idxOf_lt_of_inSubtree X.hT (X.isParI_inSubtree h) (X.isParI_inr_ne h)

lemma eq_of_idxOf_eq {a b : Fin X.D.k} (h : X.ord.idxOf a.1 = X.ord.idxOf b.1) : a = b := by
  apply Fin.ext
  rw [← X.hR.getD_idxOf a, ← X.hR.getD_idxOf b, h]

/-- The children of a node `b` that the program is about to split all hang at the center. -/
lemma isTop_of_isParI (hC : X.IsCenter z c) {b : Fin X.D.k} (hb : X.IsBr b) (hbc : b ≠ c)
    {j : ℕ} (hj : X.ord.idxOf b.1 = j) {i : ℕ ⊕ Fin X.D.k} (hi : X.IsParI i b) :
    X.IsTop z c (j + 1) i := by
  have hF : X.IsParF z c i b := (X.isParF_iff hC hb hbc).mpr hi
  refine ⟨X.isItem_of_isParI hi, hF.1, fun b' hb' => ?_, fun o ho hdone => ?_⟩
  · subst hb'
    refine ⟨hi.1, fun h => hF.1 (h ▸ rfl), ?_⟩
    have := X.idxOf_lt_of_isParI_inr hi
    wr_omega
  · have := X.isParF_unique hC ho hF
    subst this
    have := hdone.2.2
    wr_omega

/-- Splitting `b` replaces its children at the center by `b`. -/
lemma isTop_split (hC : X.IsCenter z c) {b : Fin X.D.k} (hb : X.IsBr b) (hbc : b ≠ c)
    {j : ℕ} (hj : X.ord.idxOf b.1 = j) {i : ℕ ⊕ Fin X.D.k} :
    X.IsTop z c j i ↔ (X.IsTop z c (j + 1) i ∧ ¬ X.IsParI i b) ∨ i = .inr b := by
  have hdone : ∀ o, X.IsDone c j o ↔ X.IsDone c (j + 1) o ∨ o = b := by
    intro o
    constructor
    · rintro ⟨h1, h2, h3⟩
      by_cases hob : o = b
      · exact Or.inr hob
      · refine Or.inl ⟨h1, h2, ?_⟩
        have : X.ord.idxOf o.1 ≠ j := fun h => hob (X.eq_of_idxOf_eq (h.trans hj.symm))
        wr_omega
    · rintro (⟨h1, h2, h3⟩ | rfl)
      · exact ⟨h1, h2, by wr_omega⟩
      · exact ⟨hb, hbc, hj.ge⟩
  constructor
  · rintro ⟨hi, hic, hib, hpar⟩
    by_cases hbi : i = .inr b
    · exact Or.inr hbi
    · refine Or.inl ⟨⟨hi, hic, fun b' hb' => ?_, fun o ho h => hpar o ho ((hdone o).mpr (Or.inl h))⟩,
        fun hpb => hpar b ((X.isParF_iff hC hb hbc).mpr hpb) ((hdone b).mpr (Or.inr rfl))⟩
      rcases (hdone b').mp (hib b' hb') with h | h
      · exact h
      · exact absurd (h ▸ hb') hbi
  · rintro (⟨⟨hi, hic, hib, hpar⟩, hnb⟩ | rfl)
    · refine ⟨hi, hic, fun b' hb' => (hdone b').mpr (Or.inl (hib b' hb')), fun o ho h => ?_⟩
      rcases (hdone o).mp h with h | rfl
      · exact hpar o ho h
      · exact hnb ((X.isParF_iff hC hb hbc).mp ho)
    · refine ⟨⟨hb, X.not_isZ_of_ne_center hC hb hbc⟩, fun h => hbc (Sum.inr_injective h),
        fun b' hb' => (Sum.inr_injective hb') ▸ ⟨hb, hbc, hj.ge⟩, fun o ho h => ?_⟩
      rcases ho.2 with ⟨h1, -⟩ | ⟨-, -, rfl⟩
      · have := X.idxOf_lt_of_isParI_inr h1
        have := h.2.2
        wr_omega
      · exact h.2.1 rfl

/-- Places of `ord` that hold no node to split change nothing. -/
lemma isTop_skip {b : Fin X.D.k} (hb : ¬ (X.IsBr b ∧ b ≠ c)) {j : ℕ}
    (hj : X.ord.idxOf b.1 = j) {i : ℕ ⊕ Fin X.D.k} : X.IsTop z c j i ↔ X.IsTop z c (j + 1) i := by
  have hdone : ∀ o, X.IsDone c j o ↔ X.IsDone c (j + 1) o := by
    intro o
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, h2, ?_⟩
      have : X.ord.idxOf o.1 ≠ j := fun h => by
        have hob := X.eq_of_idxOf_eq (h.trans hj.symm)
        subst hob
        exact hb ⟨h1, h2⟩
      wr_omega
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, by wr_omega⟩
  simp only [IsTop, hdone]

/-! ## Items are determined by their leaves -/

/-- A branching node that is not the top has at least two leaves below it. -/
private lemma two_le_card_leafSet {b : Fin X.D.k} (hb : X.IsBr b) (hbz : ¬ X.IsZ b) :
    2 ≤ (X.leafSet b).card := by
  classical
  obtain ⟨i₁, h₁, i₂, h₂, hne⟩ := Finset.one_lt_card.mp (X.two_le_card_kidsI hb hbz)
  have h₁ := X.mem_kidsI.mp h₁
  have h₂ := X.mem_kidsI.mp h₂
  obtain ⟨e₁, he₁⟩ := X.leafSetI_nonempty h₁
  obtain ⟨e₂, he₂⟩ := X.leafSetI_nonempty h₂
  have hne' : e₁ ≠ e₂ := fun h => Finset.disjoint_left.mp (X.leafSetI_disjoint h₁ h₂ hne) he₁
    (h ▸ he₂)
  exact Finset.one_lt_card.mpr ⟨e₁, X.leafSetI_subset h₁ he₁, e₂, X.leafSetI_subset h₂ he₂, hne'⟩

/-- Two different items have different leaf sets. -/
lemma leafSetI_injective {i j : ℕ ⊕ Fin X.D.k} (hi : X.IsItem i) (hj : X.IsItem j)
    (h : X.leafSetI i = X.leafSetI j) : i = j := by
  classical
  have key : ∀ {b b' : Fin X.D.k}, X.IsBr b → ¬ X.IsZ b → X.IsBr b' → ¬ X.IsZ b' →
      X.hR.InSubtree b' b → X.leafSet b = X.leafSet b' → b = b' := by
    intro b b' hb hbz hb' hbz' hsub heq
    by_contra hne
    rcases (X.hR.inSubtree_iff_kid X.hT b' b).mp hsub with h | ⟨c, hc, hcb⟩
    · exact hne h
    · have hle : X.leafSet b' ⊆ X.leafSet c := heq ▸ X.leafSet_mono hcb
      obtain ⟨i₁, h₁, i₂, h₂, hne12⟩ := Finset.one_lt_card.mp (X.two_le_card_kidsI hb' hbz')
      have h₁ := X.mem_kidsI.mp h₁
      have h₂ := X.mem_kidsI.mp h₂
      -- A child item of `b'` either is attached at `b'` or lies below a child of `b'`; since all
      -- leaves of `b'` lie below `c`, both items lie below `c`, so they are equal.
      have below : ∀ i, X.IsParI i b' → X.hR.InSubtree c (X.nodeI i) ∧
          ∀ j, X.IsParI j b' → X.hR.InSubtree c (X.nodeI j) → j = i := by
        intro i hi
        rcases X.parI_cases hi with ⟨e, he, rfl⟩ | ⟨c', hc', hc'i, hli, huniq⟩
        · exfalso
          have := hle (X.attSet_subset b' he)
          exact Finset.disjoint_left.mp (X.attSet_disjoint_kid hc) he this
        · have hcc : c' = c := by
            by_contra hcc
            obtain ⟨e, he⟩ := (mem_posKids.mp hc').2
            have h1 := hle (X.leafSet_kid_subset (mem_posKids.mp hc').1 he)
            exact Finset.disjoint_left.mp
              (X.leafSet_kid_disjoint (mem_posKids.mp hc').1 hc hcc) he h1
          subst hcc
          exact ⟨hc'i, huniq⟩
      exact hne12 ((below i₁ h₁).2 i₂ h₂ (below i₂ h₂).1).symm
  cases i with
  | inl e =>
    cases j with
    | inl e' =>
      simp only [leafSetI] at h
      rw [Finset.singleton_inj.mp h]
    | inr b' =>
      have := X.two_le_card_leafSet hj.1 hj.2
      simp only [leafSetI] at h
      rw [← h, card_singleton] at this
      wr_omega
  | inr b =>
    cases j with
    | inl e' =>
      have := X.two_le_card_leafSet hi.1 hi.2
      simp only [leafSetI] at h
      rw [h, card_singleton] at this
      wr_omega
    | inr b' =>
      simp only [leafSetI] at h
      obtain ⟨e, he⟩ := X.leafSet_nonempty_of_isBr hi.1
      have he' : e ∈ X.leafSet b' := h ▸ he
      rcases X.hR.inSubtree_total X.hT (mem_leafSet.mp he).2 (mem_leafSet.mp he').2 with hs | hs
      · rw [key hj.1 hj.2 hi.1 hi.2 hs h.symm]
      · rw [key hi.1 hi.2 hj.1 hj.2 hs h]

/-- The place of an item in the program's arrays: a leaf `e` at `e`, a branching node `b` at
`N + b`. -/
@[expose] def enc : ℕ ⊕ Fin X.D.k → ℕ
  | .inl e => e
  | .inr b => X.N + b.1

lemma enc_injective {i j : ℕ ⊕ Fin X.D.k} (hi : X.IsItem i) (hj : X.IsItem j)
    (h : X.enc i = X.enc j) : i = j := by
  cases i with
  | inl e =>
    cases j with
    | inl e' => simp only [enc] at h; rw [h]
    | inr b' => simp only [enc] at h; have : e < X.N := hi; wr_omega
  | inr b =>
    cases j with
    | inl e' => simp only [enc] at h; have : e' < X.N := hj; wr_omega
    | inr b' => simp only [enc] at h; rw [Fin.ext (by wr_omega : b.1 = b'.1)]

lemma enc_lt {i : ℕ ⊕ Fin X.D.k} (hi : X.IsItem i) : X.enc i < X.N + X.D.k := by
  cases i with
  | inl e => simp only [enc]; have : e < X.N := hi; wr_omega
  | inr b => simp only [enc]; have := b.2; wr_omega

end LeafCtx

end MinorDecomp
