module

public import MinorDecomp.Mso.GraphTree
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fintype.Card
import MinorDecomp.Wram.FastArithHook

/-!
# Encoding bounded-width tree decompositions as binary labelled trees

This file constructs a `ValidTreeEncoding L lv le k` from any rooted `(k + 1)`-colored tree
decomposition `D` of a valid labelled graph `L` (`BagEncoding`), and defines the array-tree
bridge `IsArrayTreeOf` used by the word-RAM tree builder and automaton runner.

## Main components

* `pos_k_of_isTreeDecomposition` (`0 < D.k`) and
  `length_treeEdges_of_isTreeDecomposition` (`D.treeEdges.length + 1 = D.k`).
* `TreeRooting D`: a rooting of `D.tree` at node `0` given by `parent` and `depth`.
  Using `SimpleGraph.IsTree.existsUnique_path`, we prove:
  - `TreeRooting.mem_bag_parent`: if `v ∈ D.bag t`, `v ∈ D.bag s`, and `s` is a strict ancestor of
    `t`, then `v ∈ D.bag (parent t)`.
  - `TreeRooting.ancestor_of_first_in_order`: if every non-root bag follows its parent in a bag
    ordering, then the first bag containing `v` is an ancestor of every bag containing `v`.
  - `TreeRooting.owner_mem_bag`: for any edge `e = (u, w)`, the deeper of `birth u` and `birth w`
    contains both `u` and `w`.
* `BagEncoding L D lv le k`: a rooted tree decomposition equipped with a global `(k + 1)`-coloring
  injective on each bag, birth bags, edge owners, per-bag attachment lists, and child lists.
* `BagEncoding.toValidTreeEncoding`: builds the binary tree (bag heads, left attachment chains,
  right glue combs for children) and proves it satisfies `ValidTreeEncoding L lv le k`, showing in
  particular that `TreeInc` coincides with graph incidence.
* `IsArrayTreeOf`: connects an array-based binary tree (`tLabel`, `tLeft`, `tRight`) to a `BTree`
  via a bijection between array indices `Fin N` and valid positions `Pos`.
-/

@[expose] public section

namespace MinorDecomp.Mso

/-! ## Basic tree decomposition facts -/

theorem pos_k_of_isTreeDecomposition {G : Graph} {D : TreeDecomp}
    (hD : D.IsTreeDecomposition G) : 0 < D.k := by
  have hne : Nonempty (Fin D.k) := hD.2.2.1.connected.nonempty
  exact Fin.pos (Classical.choice hne)

theorem length_treeEdges_of_isTreeDecomposition {G : Graph} {D : TreeDecomp}
    (hD : D.IsTreeDecomposition G) : D.treeEdges.length + 1 = D.k := by
  classical
  have hcard := hD.2.2.1.card_edgeFinset
  rw [Fintype.card_fin] at hcard
  have hinj : Function.Injective (Sym2.map (Fin.val : Fin D.k → ℕ)) :=
    Sym2.map.injective Fin.val_injective
  have himg : D.tree.edgeFinset.image (Sym2.map (Fin.val : Fin D.k → ℕ)) =
      (D.treeEdges.map fun e => s(e.1, e.2)).toFinset := by
    ext x
    simp only [Finset.mem_image, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
      List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨e, he, rfl⟩
      induction e using Sym2.ind with
      | _ u v =>
        obtain ⟨_, ed, hed, hjoin⟩ := he
        refine ⟨ed, hed, ?_⟩
        rcases hjoin with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · change s(ed.1, ed.2) = s(u.1, v.1); rw [h1, h2]
        · change s(ed.1, ed.2) = s(u.1, v.1); rw [h1, h2, Sym2.eq_swap]
    · rintro ⟨ed, hed, rfl⟩
      obtain ⟨h1, h2, hne⟩ := hD.1 ed hed
      refine ⟨s(⟨ed.1, h1⟩, ⟨ed.2, h2⟩), ?_, rfl⟩
      exact ⟨fun h => hne (congrArg Fin.val h), ed, hed, Or.inl ⟨rfl, rfl⟩⟩
  have hlen : D.treeEdges.length = D.tree.edgeFinset.card := by
    calc D.treeEdges.length
        = (D.treeEdges.map fun e => s(e.1, e.2)).length := (List.length_map _).symm
      _ = (D.treeEdges.map fun e => s(e.1, e.2)).toFinset.card :=
          (List.toFinset_card_of_nodup hD.2.1).symm
      _ = (D.tree.edgeFinset.image (Sym2.map (Fin.val : Fin D.k → ℕ))).card := by rw [himg]
      _ = D.tree.edgeFinset.card := Finset.card_image_of_injective _ hinj
  omega

/-! ## Rooted tree decompositions and bag-connectivity lemmas -/

/-- A rooting of `D.tree` at node `0`, given by `parent` and `depth`. -/
structure TreeRooting (D : TreeDecomp) where
  pos_k : 0 < D.k
  parent : Fin D.k → Fin D.k
  depth : Fin D.k → ℕ
  parent_root : parent ⟨0, pos_k⟩ = ⟨0, pos_k⟩
  depth_root : depth ⟨0, pos_k⟩ = 0
  adj_parent : ∀ t : Fin D.k, t ≠ ⟨0, pos_k⟩ → D.tree.Adj t (parent t)
  depth_parent : ∀ t : Fin D.k, t ≠ ⟨0, pos_k⟩ → depth t = depth (parent t) + 1

namespace TreeRooting

variable {D : TreeDecomp} (R : TreeRooting D)

/-- The root bag `⟨0, R.pos_k⟩`. -/
abbrev root : Fin D.k := ⟨0, R.pos_k⟩

/-- `a` is an ancestor of `b` (`m` steps of `parent` from `b` reach `a`). -/
def IsAncestor (a b : Fin D.k) : Prop :=
  ∃ m : ℕ, R.parent^[m] b = a

/-- `a` is a strict ancestor of `b`. -/
def IsProperAncestor (a b : Fin D.k) : Prop :=
  R.IsAncestor a b ∧ a ≠ b

/-- `s` lies strictly below `a` on the ancestor path to `b` (`s ∈ (a, b]`). -/
def IsStrictBetween (a s b : Fin D.k) : Prop :=
  R.IsProperAncestor a s ∧ R.IsAncestor s b

theorem isAncestor_refl (t : Fin D.k) : R.IsAncestor t t := ⟨0, rfl⟩

theorem isAncestor_trans {a b c : Fin D.k} (h1 : R.IsAncestor a b) (h2 : R.IsAncestor b c) :
    R.IsAncestor a c := by
  obtain ⟨m1, rfl⟩ := h1
  obtain ⟨m2, rfl⟩ := h2
  exact ⟨m1 + m2, by rw [Function.iterate_add_apply]⟩

theorem isAncestor_parent {t : Fin D.k} : R.IsAncestor (R.parent t) t := ⟨1, rfl⟩

theorem depth_eq_zero_iff (t : Fin D.k) : R.depth t = 0 ↔ t = R.root := by
  constructor
  · intro h
    by_contra hne
    have := R.depth_parent t hne
    omega
  · rintro rfl; exact R.depth_root

theorem depth_iterate_parent_le (m : ℕ) (t : Fin D.k) : R.depth (R.parent^[m] t) ≤ R.depth t := by
  induction m generalizing t with
  | zero => exact le_rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    by_cases ht : t = R.root
    · subst ht; rw [R.parent_root]; exact ih R.root
    · have := R.depth_parent t ht
      have := ih (R.parent t)
      omega

theorem depth_iterate_parent_eq {m : ℕ} {t : Fin D.k} (hm : m ≤ R.depth t) :
    R.depth (R.parent^[m] t) = R.depth t - m := by
  induction m generalizing t with
  | zero => simp
  | succ m ih =>
    have htr : t ≠ R.root := fun h => by subst h; rw [R.depth_root] at hm; omega
    have hdp := R.depth_parent t htr
    rw [Function.iterate_succ_apply, ih (by omega)]
    omega

theorem depth_le_of_isAncestor {a b : Fin D.k} (h : R.IsAncestor a b) : R.depth a ≤ R.depth b := by
  obtain ⟨m, rfl⟩ := h
  exact R.depth_iterate_parent_le m b

theorem depth_lt_of_isProperAncestor {a b : Fin D.k} (h : R.IsProperAncestor a b) :
    R.depth a < R.depth b := by
  obtain ⟨⟨m, rfl⟩, hne⟩ := h
  cases m with
  | zero => exact absurd rfl hne
  | succ m =>
    rw [Function.iterate_succ_apply]
    by_cases hb : b = R.root
    · subst hb
      have hfix : ∀ n, R.parent^[n] R.root = R.root := fun n => by
        induction n with
        | zero => rfl
        | succ n ih => rw [Function.iterate_succ_apply, R.parent_root, ih]
      exact absurd (hfix (m + 1)) hne
    · have := R.depth_parent b hb
      have := R.depth_iterate_parent_le m (R.parent b)
      omega

theorem iterate_parent_eq_of_isAncestor {a b : Fin D.k} (h : R.IsAncestor a b) :
    R.parent^[R.depth b - R.depth a] b = a := by
  obtain ⟨m, hm⟩ := h
  induction m generalizing b with
  | zero =>
    have : b = a := hm
    subst this; simp
  | succ m ih =>
    by_cases hb : b = R.root
    · subst hb
      have hfix : ∀ n, R.parent^[n] R.root = R.root := fun n => by
        induction n with
        | zero => rfl
        | succ n ih' => rw [Function.iterate_succ_apply, R.parent_root, ih']
      rw [hfix] at hm
      subst hm; simp
    · have hd := R.depth_parent b hb
      rw [Function.iterate_succ_apply] at hm
      have hle : R.depth a ≤ R.depth (R.parent b) := hm ▸ R.depth_iterate_parent_le m (R.parent b)
      have hsub : R.depth b - R.depth a = (R.depth (R.parent b) - R.depth a) + 1 := by omega
      rw [hsub, Function.iterate_succ_apply]
      exact ih hm

theorem isAncestor_parent_of_isProperAncestor {a b : Fin D.k} (h : R.IsProperAncestor a b) :
    R.IsAncestor a (R.parent b) := by
  have hlt := R.depth_lt_of_isProperAncestor h
  have hb : b ≠ R.root := fun heq => by subst heq; rw [R.depth_root] at hlt; omega
  have hd := R.depth_parent b hb
  have hit := R.iterate_parent_eq_of_isAncestor h.1
  have hsub : R.depth b - R.depth a = (R.depth (R.parent b) - R.depth a) + 1 := by omega
  rw [hsub, Function.iterate_succ_apply] at hit
  exact ⟨R.depth (R.parent b) - R.depth a, hit⟩

theorem isAncestor_root (t : Fin D.k) : R.IsAncestor R.root t := by
  suffices ∀ d t, R.depth t = d → R.IsAncestor R.root t from this (R.depth t) t rfl
  intro d
  induction d with
  | zero => intro t ht; rw [(R.depth_eq_zero_iff t).mp ht]; exact R.isAncestor_refl _
  | succ d ih =>
    intro t ht
    have hne : t ≠ R.root := fun h => by rw [h, R.depth_root] at ht; omega
    have hdp := R.depth_parent t hne
    exact R.isAncestor_trans (ih (R.parent t) (by omega)) R.isAncestor_parent

theorem isAncestor_antisymm {a b : Fin D.k} (h1 : R.IsAncestor a b) (h2 : R.IsAncestor b a) :
    a = b := by
  by_contra hne
  have := R.depth_lt_of_isProperAncestor ⟨h1, hne⟩
  have := R.depth_le_of_isAncestor h2
  omega

/-- Two ancestors of the same node `t` are comparable in ancestor order. -/
theorem isAncestor_total_of_common {a b t : Fin D.k}
    (ha : R.IsAncestor a t) (hb : R.IsAncestor b t) :
    R.IsAncestor a b ∨ R.IsAncestor b a := by
  have h1 := R.iterate_parent_eq_of_isAncestor ha
  have h2 := R.iterate_parent_eq_of_isAncestor hb
  have hda := R.depth_le_of_isAncestor ha
  have hdb := R.depth_le_of_isAncestor hb
  rcases Nat.le_total (R.depth a) (R.depth b) with hle | hle
  · left
    refine ⟨R.depth b - R.depth a, ?_⟩
    calc R.parent^[R.depth b - R.depth a] b
        = R.parent^[R.depth b - R.depth a] (R.parent^[R.depth t - R.depth b] t) := by rw [h2]
      _ = R.parent^[R.depth b - R.depth a + (R.depth t - R.depth b)] t :=
          (Function.iterate_add_apply ..).symm
      _ = R.parent^[R.depth t - R.depth a] t := by congr 1; omega
      _ = a := h1
  · right
    refine ⟨R.depth a - R.depth b, ?_⟩
    calc R.parent^[R.depth a - R.depth b] a
        = R.parent^[R.depth a - R.depth b] (R.parent^[R.depth t - R.depth a] t) := by rw [h1]
      _ = R.parent^[R.depth a - R.depth b + (R.depth t - R.depth a)] t :=
          (Function.iterate_add_apply ..).symm
      _ = R.parent^[R.depth t - R.depth b] t := by congr 1; omega
      _ = b := h2

/-- The upward walk along `parent` from `b` to `a` when `R.IsAncestor a b`. -/
def upWalk (R : TreeRooting D) : (m : ℕ) → (b a : Fin D.k) → R.depth b - R.depth a = m →
    R.IsAncestor a b → D.tree.Walk b a
  | 0, b, a, hm, hab =>
    have heq : b = a := by
      by_contra hne
      have := R.depth_lt_of_isProperAncestor ⟨hab, Ne.symm hne⟩
      omega
    heq ▸ .nil
  | m + 1, b, a, hm, hab =>
    have hne : b ≠ a := fun h => by subst h; omega
    have hlt := R.depth_lt_of_isProperAncestor ⟨hab, Ne.symm hne⟩
    have hbr : b ≠ R.root := fun h => by subst h; rw [R.depth_root] at hlt; omega
    have hdp := R.depth_parent b hbr
    have hanc' := R.isAncestor_parent_of_isProperAncestor ⟨hab, Ne.symm hne⟩
    .cons (R.adj_parent b hbr) (upWalk R m (R.parent b) a (by omega) hanc')

theorem mem_upWalk_depth_le {m : ℕ} {b a x : Fin D.k} {hm : R.depth b - R.depth a = m}
    {hab : R.IsAncestor a b} (hx : x ∈ (R.upWalk m b a hm hab).support) :
    R.depth a ≤ R.depth x ∧ R.depth x ≤ R.depth b := by
  induction m generalizing b with
  | zero =>
    have heq : b = a := by
      by_contra hne
      have := R.depth_lt_of_isProperAncestor ⟨hab, Ne.symm hne⟩
      omega
    subst heq
    simp only [upWalk, SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
    subst hx; exact ⟨le_rfl, le_rfl⟩
  | succ m ih =>
    simp only [upWalk, SimpleGraph.Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨R.depth_le_of_isAncestor hab, le_rfl⟩
    · have hne : b ≠ a := fun h => by subst h; omega
      have hlt := R.depth_lt_of_isProperAncestor ⟨hab, Ne.symm hne⟩
      have hbr : b ≠ R.root := fun h => by subst h; rw [R.depth_root] at hlt; omega
      have hdp := R.depth_parent b hbr
      have ⟨h1, h2⟩ := ih hx
      exact ⟨h1, by omega⟩

theorem upWalk_isPath (m : ℕ) (b a : Fin D.k) (hm : R.depth b - R.depth a = m)
    (hab : R.IsAncestor a b) : (R.upWalk m b a hm hab).IsPath := by
  induction m generalizing b with
  | zero =>
    have heq : b = a := by
      by_contra hne
      have := R.depth_lt_of_isProperAncestor ⟨hab, Ne.symm hne⟩
      omega
    subst heq
    exact SimpleGraph.Walk.IsPath.nil
  | succ m ih =>
    have hne : b ≠ a := fun h => by subst h; omega
    have hlt := R.depth_lt_of_isProperAncestor ⟨hab, Ne.symm hne⟩
    have hbr : b ≠ R.root := fun h => by subst h; rw [R.depth_root] at hlt; omega
    have hdp := R.depth_parent b hbr
    have hanc' := R.isAncestor_parent_of_isProperAncestor ⟨hab, Ne.symm hne⟩
    refine SimpleGraph.Walk.IsPath.cons (ih (R.parent b) (by omega) hanc') ?_
    intro hmem
    have hle := (R.mem_upWalk_depth_le hmem).2
    omega

/-- In a tree decomposition, every node on the unique path between two bags containing `v` also
contains `v`. -/
theorem mem_bag_of_mem_path {G : Graph} (hD : D.IsTreeDecomposition G) {v : ℕ} (hv : v < G.n)
    {s t : Fin D.k} (hs : v ∈ D.bag s) (ht : v ∈ D.bag t)
    {p : D.tree.Walk s t} (hp : p.IsPath) {x : Fin D.k} (hx : x ∈ p.support) :
    v ∈ D.bag x := by
  have hconn := hD.2.2.2.2.2.2.2 v hv
  obtain ⟨w⟩ := hconn ⟨s, hs⟩ ⟨t, ht⟩
  let q : D.tree.Walk s t := w.map (SimpleGraph.Embedding.induce {u : Fin D.k | v ∈ D.bag u}).toHom
  let qp := q.toPath
  have heq : p = qp.1 := (hD.2.2.1.existsUnique_path s t).unique hp qp.2
  have hx' : x ∈ (w.map (SimpleGraph.Embedding.induce {u : Fin D.k | v ∈ D.bag u}).toHom).support :=
    SimpleGraph.Walk.support_toPath_subset_support q (heq ▸ hx)
  rw [SimpleGraph.Walk.support_map, List.mem_map] at hx'
  obtain ⟨y, _, rfl⟩ := hx'
  exact y.2

/-- If `v ∈ D.bag t`, `v ∈ D.bag s`, and `s` is a strict ancestor of `t`, then
`v ∈ D.bag (R.parent t)`. -/
theorem mem_bag_parent {G : Graph} (hD : D.IsTreeDecomposition G) {v : ℕ} (hv : v < G.n)
    {s t : Fin D.k} (hs : v ∈ D.bag s) (ht : v ∈ D.bag t) (hanc : R.IsProperAncestor s t) :
    v ∈ D.bag (R.parent t) := by
  have hlt := R.depth_lt_of_isProperAncestor hanc
  obtain ⟨m, hm⟩ : ∃ m, R.depth t - R.depth s = m + 1 := ⟨R.depth t - R.depth s - 1, by omega⟩
  have hp := R.upWalk_isPath (m + 1) t s hm hanc.1
  have hmem : R.parent t ∈ (R.upWalk (m + 1) t s hm hanc.1).support := by
    simp only [upWalk, SimpleGraph.Walk.support_cons, List.mem_cons]
    exact Or.inr (SimpleGraph.Walk.start_mem_support _)
  exact mem_bag_of_mem_path hD hv ht hs hp hmem

/-- If `v ∈ D.bag s`, `v ∈ D.bag t`, and `u` lies on the ancestor chain between `s` and `t`, then
`v ∈ D.bag u`. -/
theorem mem_bag_of_between {G : Graph} (hD : D.IsTreeDecomposition G) {v : ℕ} (hv : v < G.n)
    {s u t : Fin D.k} (hs : v ∈ D.bag s) (ht : v ∈ D.bag t)
    (h1 : R.IsAncestor s u) (h2 : R.IsAncestor u t) : v ∈ D.bag u := by
  obtain ⟨m, hm⟩ := h2
  induction m generalizing t with
  | zero => exact hm ▸ ht
  | succ m ih =>
    by_cases hut : u = t
    · exact hut ▸ ht
    · have hanc' : R.IsProperAncestor s t :=
        ⟨R.isAncestor_trans h1 ⟨m + 1, hm⟩, fun heq => by
          subst heq; exact hut (R.isAncestor_antisymm h1 ⟨m + 1, hm⟩).symm⟩
      have hpt : v ∈ D.bag (R.parent t) := R.mem_bag_parent hD hv hs ht hanc'
      have h2' : R.IsAncestor u (R.parent t) :=
        R.isAncestor_parent_of_isProperAncestor ⟨⟨m + 1, hm⟩, hut⟩
      have hsub : R.parent^[R.depth (R.parent t) - R.depth u] (R.parent t) = u :=
        R.iterate_parent_eq_of_isAncestor h2'
      -- Simply induct on `depth t - depth u` directly
      exact ih (t := R.parent t) hpt (by
        have hlt := R.depth_lt_of_isProperAncestor ⟨⟨m + 1, hm⟩, hut⟩
        have htr : t ≠ R.root := fun h => by subst h; rw [R.depth_root] at hlt; omega
        rw [Function.iterate_succ_apply] at hm
        exact hm)

/-- Any two nodes `a, b` have a lowest common ancestor `lca` that lies on the unique path between
`a` and `b`. -/
theorem exists_lca_on_path {G : Graph} (hD : D.IsTreeDecomposition G) (a b : Fin D.k) :
    ∃ l : Fin D.k, R.IsAncestor l a ∧ R.IsAncestor l b ∧
      ∀ {v : ℕ}, v < G.n → v ∈ D.bag a → v ∈ D.bag b → v ∈ D.bag l := by
  -- Strong induction on `R.depth a + R.depth b`
  suffices ∀ n a b, R.depth a + R.depth b ≤ n →
      ∃ l : Fin D.k, R.IsAncestor l a ∧ R.IsAncestor l b ∧
        ∀ {v : ℕ}, v < G.n → v ∈ D.bag a → v ∈ D.bag b → v ∈ D.bag l from
    this (R.depth a + R.depth b) a b le_rfl
  intro n
  induction n with
  | zero =>
    intro a b hle
    have ha : a = R.root := (R.depth_eq_zero_iff a).mp (by omega)
    have hb : b = R.root := (R.depth_eq_zero_iff b).mp (by omega)
    subst ha hb
    exact ⟨R.root, R.isAncestor_refl _, R.isAncestor_refl _, fun _ h _ => h⟩
  | succ n ih =>
    intro a b hle
    by_cases hab : a = b
    · subst hab
      exact ⟨a, R.isAncestor_refl _, R.isAncestor_refl _, fun _ h _ => h⟩
    · -- Whichever has larger depth cannot equal the other or be root, and we can step up to its parent
      -- unless the parent is already on the path: in a tree, the deeper endpoint's parent lies on
      -- the unique path between `a` and `b`!
      wlog hge : R.depth b ≤ R.depth a generalizing a b
      · obtain ⟨l, hl1, hl2, hlbag⟩ := this b a (by omega) (Ne.symm hab) (by omega)
        exact ⟨l, hl2, hl1, fun hv ha hb => hlbag hv hb ha⟩
      have ha_pos : 0 < R.depth a := by
        by_contra h0
        have ha0 : a = R.root := (R.depth_eq_zero_iff a).mp (by omega)
        have hb0 : b = R.root := (R.depth_eq_zero_iff b).mp (by omega)
        exact hab (ha0.trans hb0.symm)
      have har : a ≠ R.root := fun h => by rw [h, R.depth_root] at ha_pos; omega
      have hdp := R.depth_parent a har
      obtain ⟨l, hla, hlb, hlbag⟩ := ih (R.parent a) b (by omega)
      refine ⟨l, R.isAncestor_trans hla R.isAncestor_parent, hlb, fun {v} hv hva hvb => ?_⟩
      -- Show `v ∈ D.bag (R.parent a)` by checking that `R.parent a` lies on the unique path from `a` to `b`
      have hpa : v ∈ D.bag (R.parent a) := by
        -- Let `p` be the unique path from `R.parent a` to `b`
        obtain ⟨p, hp, _⟩ := hD.2.2.1.existsUnique_path (R.parent a) b
        by_cases hmem : a ∈ p.support
        · -- Impossible: `a` cannot lie on the simple path from `R.parent a` to `b`, because
          have hanc_ab : R.IsAncestor a b := by
            suffices ∀ {x y : Fin D.k} (q : D.tree.Walk x y), q.IsPath →
                (x ≠ R.root → R.parent x ∉ q.support) → R.IsAncestor x y from
              this (p.dropUntil a hmem) (hp.dropUntil hmem) (fun _ hpin => by
                have hsplit := SimpleGraph.Walk.take_spec p hmem
                have hnd := hp.support_nodup
                have htake_eq : p.takeUntil a hmem = .cons (R.adj_parent a har).symm .nil :=
                  (hD.2.2.1.existsUnique_path (R.parent a) a).unique (hp.takeUntil hmem)
                    (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by
                      simp [(R.adj_parent a har).ne']))
                rw [← hsplit, htake_eq] at hnd
                simp only [SimpleGraph.Walk.cons_append, SimpleGraph.Walk.nil_append,
                  SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
                exact hnd.1 hpin)
            intro x y q hq hno
            induction q with
            | nil => exact R.isAncestor_refl _
            | @cons u w z hadj q' ihq =>
              -- `u` is adjacent to `w` in `D.tree`, and `w ≠ R.parent u` (when `u ≠ R.root`),
              -- so `R.parent w = u`!
              have hpw : R.parent w = u := by
                have hwr : w ≠ R.root := by
                  intro hwr
                  subst hwr
                  have hur : u ≠ R.root := hadj.ne
                  -- Both `u → R.parent u` and `u → R.root` are paths to `R.root`!
                  have hpu : R.parent u = R.root := by
                    obtain ⟨m, hm⟩ : ∃ m, R.depth u - R.depth R.root = m + 1 :=
                      ⟨R.depth u - 1, by rw [R.depth_root]; have := R.depth_parent u hur; omega⟩
                    have h1 := R.upWalk_isPath (m + 1) u R.root hm (R.isAncestor_root u)
                    have h2 : (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil).IsPath :=
                      SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hadj.ne])
                    have heq := (hD.2.2.1.existsUnique_path u R.root).unique h1 h2
                    have hsupp := congrArg SimpleGraph.Walk.support heq
                    simp only [upWalk, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                      List.cons.injEq] at hsupp
                    have hhd := congrArg List.head? hsupp.2
                    have hhead : ∀ {a b : Fin D.k} (p : D.tree.Walk a b), p.support.head? = some a :=
                      fun p => by cases p <;> rfl
                    rw [hhead] at hhd
                    simpa using hhd
                  exact hno hur (by rw [hpu]; simp)
                by_contra hne
                have hhead : ∀ {a b : Fin D.k} (p : D.tree.Walk a b), p.support.head? = some a :=
                  fun p => by cases p <;> rfl
                by_cases hur : u = R.root
                · subst hur
                  obtain ⟨m, hm⟩ : ∃ m, R.depth w - R.depth R.root = m + 1 :=
                    ⟨R.depth w - 1, by rw [R.depth_root]; have := R.depth_parent w hwr; omega⟩
                  have h1 := R.upWalk_isPath (m + 1) w R.root hm (R.isAncestor_root w)
                  have h2 : (SimpleGraph.Walk.cons hadj.symm SimpleGraph.Walk.nil).IsPath :=
                    SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hadj.ne'])
                  have heq := (hD.2.2.1.existsUnique_path w R.root).unique h1 h2
                  have hsupp := congrArg SimpleGraph.Walk.support heq
                  simp only [upWalk, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                    List.cons.injEq] at hsupp
                  have hhd := congrArg List.head? hsupp.2
                  rw [hhead] at hhd
                  exact hne (by simpa using hhd)
                · have hne_pu : w ≠ R.parent u := fun h =>
                    hno hur (by rw [← h, SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support q'))
                  have hm_u : R.depth u - R.depth R.root = (R.depth u - 1) + 1 := by
                    rw [R.depth_root]; have := R.depth_parent u hur; omega
                  have hm_w : R.depth w - R.depth R.root = (R.depth w - 1) + 1 := by
                    rw [R.depth_root]; have := R.depth_parent w hwr; omega
                  have hp_u := R.upWalk_isPath _ u R.root hm_u (R.isAncestor_root u)
                  have hp_w := R.upWalk_isPath _ w R.root hm_w (R.isAncestor_root w)
                  by_cases hw_in : w ∈ (R.upWalk _ u R.root hm_u (R.isAncestor_root u)).support
                  · -- `w` is an ancestor of `u`! Prove `mem_upWalk_isAncestor`:
                    have hw_anc : R.IsAncestor w u := by
                      suffices ∀ {m} {b a x : Fin D.k} {hm : R.depth b - R.depth a = m}
                          {hab : R.IsAncestor a b}, x ∈ (R.upWalk m b a hm hab).support → R.IsAncestor x b from
                        this hw_in
                      intro m
                      induction m with
                      | zero =>
                        intro b a x hm hab hx
                        have heq : b = a := by
                          by_contra hne'; have := R.depth_lt_of_isProperAncestor ⟨hab, Ne.symm hne'⟩; omega
                        subst heq
                        simp only [upWalk, SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
                        subst hx; exact R.isAncestor_refl _
                      | succ m ihm =>
                        intro b a x hm hab hx
                        simp only [upWalk, SimpleGraph.Walk.support_cons, List.mem_cons] at hx
                        rcases hx with rfl | hx
                        · exact R.isAncestor_refl _
                        · exact R.isAncestor_trans (ihm hx) R.isAncestor_parent
                    have hanc_wu : R.IsProperAncestor w u := ⟨hw_anc, hadj.ne'⟩
                    have hanc_wpu : R.IsAncestor w (R.parent u) :=
                      R.isAncestor_parent_of_isProperAncestor hanc_wu
                    have hlt_wu := R.depth_lt_of_isProperAncestor hanc_wu
                    have hd_pu := R.depth_parent u hur
                    have hm_uw : R.depth u - R.depth w = (R.depth (R.parent u) - R.depth w) + 1 := by omega
                    have hp_uw := R.upWalk_isPath _ u w hm_uw hw_anc
                    have h1edge : (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil).IsPath :=
                      SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hadj.ne])
                    have heq := (hD.2.2.1.existsUnique_path u w).unique hp_uw h1edge
                    have hsupp := congrArg SimpleGraph.Walk.support heq
                    simp only [upWalk, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                      List.cons.injEq] at hsupp
                    have hhd := congrArg List.head? hsupp.2
                    rw [hhead] at hhd
                    have hpeq : R.parent u = w := by simpa using hhd
                    exact hne_pu hpeq.symm
                  · have hpath : (SimpleGraph.Walk.cons hadj.symm
                        (R.upWalk _ u R.root hm_u (R.isAncestor_root u))).IsPath :=
                      SimpleGraph.Walk.IsPath.cons hp_u hw_in
                    have heq := (hD.2.2.1.existsUnique_path w R.root).unique hp_w hpath
                    have hsupp := congrArg SimpleGraph.Walk.support heq
                    simp only [upWalk, SimpleGraph.Walk.support_cons, List.cons.injEq] at hsupp
                    have hhd := congrArg List.head? hsupp.2
                    rw [hhead] at hhd
                    exact hne (by simpa using hhd)
              have hq' : q'.IsPath := hq.of_cons
              have hno' : w ≠ R.root → R.parent w ∉ q'.support := by
                intro _ hmem'
                rw [hpw] at hmem'
                have hnd := hq.support_nodup
                simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
                exact hnd.1 hmem'
              exact R.isAncestor_trans (hpw ▸ R.isAncestor_parent) (ihq hq' hno')
          have hlt := R.depth_lt_of_isProperAncestor ⟨hanc_ab, hab⟩
          omega
        · have hp' : (SimpleGraph.Walk.cons (R.adj_parent a har) p).IsPath :=
            SimpleGraph.Walk.IsPath.cons hp hmem
          have hmem_pa : R.parent a ∈ (SimpleGraph.Walk.cons (R.adj_parent a har) p).support := by
            simp [SimpleGraph.Walk.start_mem_support]
          exact mem_bag_of_mem_path hD hv hva hvb hp' hmem_pa
      exact hlbag hv hpa hvb

/-- If `order` is a list containing all bags such that every non-root bag appears after its parent,
and `birth` is the first bag in `order` containing `v`, then `birth` is an ancestor of every bag
containing `v`. -/
theorem ancestor_of_first_in_order {G : Graph} (hD : D.IsTreeDecomposition G)
    (posOf : Fin D.k → ℕ)
    (hparent_lt : ∀ t : Fin D.k, t ≠ R.root → posOf (R.parent t) < posOf t)
    {v : ℕ} (hv : v < G.n) {b : Fin D.k}
    (hb : v ∈ D.bag b) (hmin : ∀ t : Fin D.k, v ∈ D.bag t → posOf b ≤ posOf t)
    {t : Fin D.k} (ht : v ∈ D.bag t) : R.IsAncestor b t := by
  have hlt_anc : ∀ {x y : Fin D.k}, R.IsProperAncestor x y → posOf x < posOf y := by
    intro x y hxy
    obtain ⟨m, hm⟩ := hxy.1
    induction m generalizing y with
    | zero => exact absurd hm.symm hxy.2
    | succ m ih =>
      have hlt := R.depth_lt_of_isProperAncestor hxy
      have hyr : y ≠ R.root := fun h => by subst h; rw [R.depth_root] at hlt; omega
      have hpy := hparent_lt y hyr
      have hanc' := R.isAncestor_parent_of_isProperAncestor hxy
      by_cases hxp : x = R.parent y
      · exact hxp ▸ hpy
      · have := ih ⟨hanc', hxp⟩ (by rw [Function.iterate_succ_apply] at hm; exact hm)
        omega
  obtain ⟨l, hlb, hlt, hlbag⟩ := R.exists_lca_on_path hD b t
  have hvl : v ∈ D.bag l := hlbag hv hb ht
  have hle : posOf b ≤ posOf l := hmin l hvl
  have heq : l = b := by
    by_contra hne
    have := hlt_anc ⟨hlb, hne⟩
    omega
  exact heq ▸ hlt

/-- For any edge `e = (u, w)` of `G`, the deeper of `birth u` and `birth w` contains both `u` and
`w`. -/
theorem owner_mem_bag {G : Graph} (hD : D.IsTreeDecomposition G)
    (birth : Fin G.n → Fin D.k)
    (hbirth_mem : ∀ v : Fin G.n, v.1 ∈ D.bag (birth v))
    (hbirth_anc : ∀ (v : Fin G.n) (t : Fin D.k), v.1 ∈ D.bag t → R.IsAncestor (birth v) t)
    (u w : Fin G.n) (hshared : ∃ t : Fin D.k, u.1 ∈ D.bag t ∧ w.1 ∈ D.bag t) :
    let own := if R.depth (birth w) ≤ R.depth (birth u) then birth u else birth w
    u.1 ∈ D.bag own ∧ w.1 ∈ D.bag own := by
  obtain ⟨t, hut, hwt⟩ := hshared
  have hau : R.IsAncestor (birth u) t := hbirth_anc u t hut
  have haw : R.IsAncestor (birth w) t := hbirth_anc w t hwt
  have htot := R.isAncestor_total_of_common hau haw
  dsimp only
  split_ifs with hle
  · refine ⟨hbirth_mem u, ?_⟩
    have hwu : R.IsAncestor (birth w) (birth u) := by
      rcases htot with huw | hwu
      · have hle' := R.depth_le_of_isAncestor huw
        by_cases heq : birth u = birth w
        · exact heq ▸ R.isAncestor_refl _
        · have := R.depth_lt_of_isProperAncestor ⟨huw, heq⟩; omega
      · exact hwu
    exact R.mem_bag_of_between hD w.2 (hbirth_mem w) hwt hwu hau
  · refine ⟨?_, hbirth_mem w⟩
    have huw : R.IsAncestor (birth u) (birth w) := by
      rcases htot with huw | hwu
      · exact huw
      · have := R.depth_le_of_isAncestor hwu; omega
    exact R.mem_bag_of_between hD u.2 (hbirth_mem u) hut huw haw

end TreeRooting

/-! ## Concrete binary tree encoding from a colored rooted tree decomposition -/

/-- An item attached in the left attachment chain of a bag: either a born vertex or an owned edge. -/
inductive AttachItem (G : Graph) where
  | vert (v : Fin G.n) : AttachItem G
  | edge (e : Fin G.m) : AttachItem G
  deriving DecidableEq

/-- A rooted `(k + 1)`-colored tree decomposition with attachment and child lists, ready to be
converted into a `ValidTreeEncoding`. -/
structure BagEncoding (L : LabelledGraph) (D : TreeDecomp) (lv le k : ℕ) where
  validL : L.IsValid lv le
  validD : D.IsTreeDecomposition L.graph
  rooting : TreeRooting D
  birth : Fin L.graph.n → Fin D.k
  col : Fin L.graph.n → Fin (k + 1)
  owner : Fin L.graph.m → Fin D.k
  birth_mem : ∀ v : Fin L.graph.n, v.1 ∈ D.bag (birth v)
  birth_anc : ∀ (v : Fin L.graph.n) (t : Fin D.k), v.1 ∈ D.bag t → rooting.IsAncestor (birth v) t
  col_inj : ∀ (t : Fin D.k) (u v : Fin L.graph.n),
    u.1 ∈ D.bag t → v.1 ∈ D.bag t → col u = col v → u = v
  owner_mem : ∀ e : Fin L.graph.m,
    (L.graph.edge e).1 ∈ D.bag (owner e) ∧ (L.graph.edge e).2 ∈ D.bag (owner e)
  attach : Fin D.k → List (AttachItem L.graph)
  attach_nodup : ∀ t : Fin D.k, (attach t).Nodup
  attach_vert_iff : ∀ (t : Fin D.k) (v : Fin L.graph.n),
    AttachItem.vert v ∈ attach t ↔ birth v = t
  attach_edge_iff : ∀ (t : Fin D.k) (e : Fin L.graph.m),
    AttachItem.edge e ∈ attach t ↔ owner e = t
  children : Fin D.k → List (Fin D.k)
  children_nodup : ∀ t : Fin D.k, (children t).Nodup
  children_mem_iff : ∀ (t s : Fin D.k),
    s ∈ children t ↔ s ≠ rooting.root ∧ rooting.parent s = t

namespace BagEncoding

variable {L : LabelledGraph} {D : TreeDecomp} {lv le k : ℕ} (B : BagEncoding L D lv le k)

/-- Bag state of color `c` at bag `t`: `0` = absent, `1` = inherited (`birth v ≠ t`), `2` = born
(`birth v = t`). -/
def bagState (t : Fin D.k) (c : Fin (k + 1)) : Fin 3 :=
  if ∃ v : Fin L.graph.n, v.1 ∈ D.bag t ∧ B.col v = c ∧ B.birth v = t then ⟨2, by omega⟩
  else if ∃ v : Fin L.graph.n, v.1 ∈ D.bag t ∧ B.col v = c then ⟨1, by omega⟩
  else ⟨0, by omega⟩

theorem bagState_eq_one_iff (t : Fin D.k) (c : Fin (k + 1)) :
    (B.bagState t c).1 = 1 ↔ ∃ v : Fin L.graph.n, v.1 ∈ D.bag t ∧ B.col v = c ∧ B.birth v ≠ t := by
  unfold bagState
  split_ifs with h2 h1
  · simp only [show (2 : ℕ) ≠ 1 by omega, false_iff]
    rintro ⟨v, hvt, hvc, hvb⟩
    obtain ⟨u, hut, huc, hub⟩ := h2
    have huv : u = v := B.col_inj t u v hut hvt (huc.trans hvc.symm)
    exact hvb (huv ▸ hub)
  · simp only [true_iff]
    obtain ⟨v, hvt, hvc⟩ := h1
    refine ⟨v, hvt, hvc, fun hvb => h2 ⟨v, hvt, hvc, hvb⟩⟩
  · simp only [show (0 : ℕ) ≠ 1 by omega, false_iff]
    rintro ⟨v, hvt, hvc, _⟩
    exact h1 ⟨v, hvt, hvc⟩

/-- **Core bag-membership characterization**: vertex `v` lies in bag `t` iff `t = birth v` or `t` is
a strict descendant of `birth v` such that every bag `s ∈ (birth v, t]` has color `col v`
inherited (`bagState s (col v) = 1`). -/
theorem mem_bag_iff_alive (v : Fin L.graph.n) (t : Fin D.k) :
    v.1 ∈ D.bag t ↔
      t = B.birth v ∨
      (B.rooting.IsProperAncestor (B.birth v) t ∧
        ∀ s : Fin D.k, B.rooting.IsStrictBetween (B.birth v) s t → (B.bagState s (B.col v)).1 = 1) := by
  constructor
  · intro hvt
    by_cases heq : t = B.birth v
    · exact Or.inl heq
    · right
      have hanc : B.rooting.IsProperAncestor (B.birth v) t :=
        ⟨B.birth_anc v t hvt, Ne.symm heq⟩
      refine ⟨hanc, fun s hs => (B.bagState_eq_one_iff s (B.col v)).mpr ?_⟩
      have hvs : v.1 ∈ D.bag s :=
        B.rooting.mem_bag_of_between B.validD v.2 (B.birth_mem v) hvt hs.1.1 hs.2
      exact ⟨v, hvs, rfl, hs.1.2⟩
  · rintro (rfl | ⟨hanc, hall⟩)
    · exact B.birth_mem v
    · -- Induct on `depth t - depth (birth v)`
      suffices ∀ m (u : Fin D.k), B.rooting.depth u - B.rooting.depth (B.birth v) = m →
          B.rooting.IsAncestor (B.birth v) u →
          (∀ s, B.rooting.IsStrictBetween (B.birth v) s u → (B.bagState s (B.col v)).1 = 1) →
          v.1 ∈ D.bag u from
        this (B.rooting.depth t - B.rooting.depth (B.birth v)) t rfl hanc.1 hall
      intro m
      induction m with
      | zero =>
        intro u hm hu _
        have heq : u = B.birth v := by
          by_contra hne
          have := B.rooting.depth_lt_of_isProperAncestor ⟨hu, Ne.symm hne⟩
          omega
        exact heq ▸ B.birth_mem v
      | succ m ih =>
        intro u hm hu hall'
        have hne : u ≠ B.birth v := fun h => by subst h; omega
        have hprop : B.rooting.IsProperAncestor (B.birth v) u := ⟨hu, Ne.symm hne⟩
        have hlt := B.rooting.depth_lt_of_isProperAncestor hprop
        have hur : u ≠ B.rooting.root := fun h => by subst h; rw [B.rooting.depth_root] at hlt; omega
        have hdp := B.rooting.depth_parent u hur
        have hanc_p := B.rooting.isAncestor_parent_of_isProperAncestor hprop
        have hvp : v.1 ∈ D.bag (B.rooting.parent u) :=
          ih (B.rooting.parent u) (by omega) hanc_p fun s hs =>
            hall' s ⟨hs.1, B.rooting.isAncestor_trans hs.2 B.rooting.isAncestor_parent⟩
        have hst : (B.bagState u (B.col v)).1 = 1 :=
          hall' u ⟨hprop, B.rooting.isAncestor_refl u⟩
        obtain ⟨w, hwu, hwc, hwb⟩ := (B.bagState_eq_one_iff u (B.col v)).mp hst
        have hw_anc : B.rooting.IsProperAncestor (B.birth w) u :=
          ⟨B.birth_anc w u hwu, hwb⟩
        have hwp : w.1 ∈ D.bag (B.rooting.parent u) :=
          B.rooting.mem_bag_parent B.validD w.2 (B.birth_mem w) hwu hw_anc
        have hvw : w = v := B.col_inj (B.rooting.parent u) w v hwp hvp hwc
        exact hvw ▸ hwu

/-- Label code of an attachment item. -/
def itemCode : AttachItem L.graph → Fin (treeAlphabetSize k lv le)
  | .vert v =>
    have hv : v.1 < L.vLabel.length := by rw [B.validL.2.1]; exact v.2
    have hl : L.vLabel[v.1]'hv < lv := B.validL.2.2.2.1 _ (List.getElem_mem hv)
    codeVert (B.col v) ⟨L.vLabel[v.1]'hv, hl⟩
  | .edge e =>
    have he : e.1 < L.eLabel.length := by rw [B.validL.2.2.1]; exact e.2
    have hl : L.eLabel[e.1]'he < le := B.validL.2.2.2.2 _ (List.getElem_mem he)
    have hends := B.validL.1 _ (List.getElem_mem e.2)
    codeEdge (B.col ⟨(L.graph.edge e).1, hends.1⟩) (B.col ⟨(L.graph.edge e).2, hends.2⟩)
      ⟨L.eLabel[e.1]'he, hl⟩

/-- Build the left-leaning attachment chain for a list of items. -/
def attachChain (B : BagEncoding L D lv le k) :
    List (AttachItem L.graph) → BTree (Fin (treeAlphabetSize k lv le))
  | [] => .empty
  | x :: xs => .node (B.itemCode x) (attachChain B xs) .empty

/-- Build the right-hand binary tree comb from a list of child subtrees. -/
def buildComb (k lv le : ℕ) :
    List (BTree (Fin (treeAlphabetSize k lv le))) → BTree (Fin (treeAlphabetSize k lv le))
  | [] => .empty
  | [c] => c
  | c :: c₂ :: cs => .node (codeGlue k lv le) c (buildComb k lv le (c₂ :: cs))

/-- Every bag has depth `< D.k` (since `depth` is strictly decreasing along `upWalk`, which is a
path in `Fin D.k`). -/
theorem depth_lt_k (t : Fin D.k) : B.rooting.depth t < D.k := by
  have hm : B.rooting.depth t - B.rooting.depth B.rooting.root = B.rooting.depth t := by
    rw [B.rooting.depth_root, Nat.sub_zero]
  have hp := B.rooting.upWalk_isPath (B.rooting.depth t) t B.rooting.root hm
    (B.rooting.isAncestor_root t)
  have hlen : (B.rooting.upWalk (B.rooting.depth t) t B.rooting.root hm
      (B.rooting.isAncestor_root t)).length = B.rooting.depth t := by
    suffices ∀ m (b a : Fin D.k) (hm' : B.rooting.depth b - B.rooting.depth a = m)
        (hab : B.rooting.IsAncestor a b), (B.rooting.upWalk m b a hm' hab).length = m from
      this _ _ _ _ _
    intro m
    induction m with
    | zero =>
      intro b a hm' hab
      have heq : b = a := by
        by_contra hne
        have := B.rooting.depth_lt_of_isProperAncestor ⟨hab, Ne.symm hne⟩
        omega
      subst heq; rfl
    | succ m ih =>
      intro b a hm' hab
      simp only [TreeRooting.upWalk, SimpleGraph.Walk.length_cons, ih]
  have hcard : (B.rooting.upWalk _ t B.rooting.root hm (B.rooting.isAncestor_root t)).support.length ≤ D.k := by
    have := List.Nodup.length_le_card hp.support_nodup
    simpa [Fintype.card_fin] using this
  have hsupp := SimpleGraph.Walk.length_support
    (B.rooting.upWalk _ t B.rooting.root hm (B.rooting.isAncestor_root t))
  omega

/-- Build the binary tree rooted at bag `t`, using fuel `fuel` (with `fuel ≥ D.k - depth t`). -/
def buildBagTree (B : BagEncoding L D lv le k) :
    ℕ → Fin D.k → BTree (Fin (treeAlphabetSize k lv le))
  | 0, _ => .empty
  | fuel + 1, t =>
      .node (codeBag (B.bagState t))
        (B.attachChain (B.attach t))
        (buildComb k lv le ((B.children t).map (buildBagTree B fuel)))

/-- The full binary tree encoding rooted at bag `0`. -/
def tree : BTree (Fin (treeAlphabetSize k lv le)) :=
  B.buildBagTree D.k B.rooting.root

theorem buildBagTree_congr {f₁ f₂ : ℕ} {t : Fin D.k}
    (hf₁ : D.k - B.rooting.depth t ≤ f₁) (hf₂ : D.k - B.rooting.depth t ≤ f₂) :
    B.buildBagTree f₁ t = B.buildBagTree f₂ t := by
  induction f₁ generalizing f₂ t with
  | zero => have := B.depth_lt_k t; omega
  | succ f₁ ih =>
    cases f₂ with
    | zero => have := B.depth_lt_k t; omega
    | succ f₂ =>
      simp only [buildBagTree]
      congr 1
      congr 1
      refine List.map_congr_left fun s hs => ?_
      have ⟨hsr, hps⟩ := (B.children_mem_iff t s).mp hs
      have hds := B.rooting.depth_parent s hsr
      rw [hps] at hds
      exact ih (by omega) (by omega)

theorem buildBagTree_unfold (t : Fin D.k) :
    B.buildBagTree (D.k - B.rooting.depth t) t =
      .node (codeBag (B.bagState t))
        (B.attachChain (B.attach t))
        (buildComb k lv le ((B.children t).map fun s => B.buildBagTree (D.k - B.rooting.depth s) s)) := by
  have hlt := B.depth_lt_k t
  obtain ⟨f, hf⟩ : ∃ f, D.k - B.rooting.depth t = f + 1 := ⟨D.k - B.rooting.depth t - 1, by omega⟩
  rw [hf, buildBagTree]
  congr 1; congr 1
  refine List.map_congr_left fun s hs => ?_
  have ⟨hsr, hps⟩ := (B.children_mem_iff t s).mp hs
  have hds := B.rooting.depth_parent s hsr
  rw [hps] at hds
  exact B.buildBagTree_congr (by omega) le_rfl

/-- Position of child index `idx` inside `buildComb` of a list of length `len` (`idx < len`). -/
def combStep (len idx : ℕ) : Pos :=
  if len ≤ 1 then []
  else if idx = 0 then [false]
  else true :: combStep (len - 1) (idx - 1)

theorem combStep_eq_lt {len idx : ℕ} (h : idx + 1 < len) :
    combStep len idx = List.replicate idx true ++ [false] := by
  induction idx generalizing len with
  | zero =>
    unfold combStep
    simp [show ¬ len ≤ 1 by omega]
  | succ idx ih =>
    unfold combStep
    simp only [show ¬ len ≤ 1 by omega, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      Nat.add_sub_cancel]
    rw [ih (by omega), List.replicate_succ, List.cons_append]

theorem combStep_eq_last {len : ℕ} (h : 0 < len) :
    combStep len (len - 1) = List.replicate (len - 1) true := by
  induction len with
  | zero => omega
  | succ len ih =>
    cases len with
    | zero => simp [combStep]
    | succ len' =>
      unfold combStep
      simp only [show ¬ (len' + 2 ≤ 1) by omega, ↓reduceIte, Nat.add_sub_cancel,
        Nat.add_eq_zero_iff, one_ne_zero, and_false]
      have := ih (by omega)
      simpa [List.replicate_succ] using this

private theorem subtreeAt_nil {α : Type*} (t : BTree α) : t.subtreeAt [] = t := by
  cases t <;> rfl

theorem subtreeAt_buildComb (k lv le : ℕ) (cs : List (BTree (Fin (treeAlphabetSize k lv le))))
    {idx : ℕ} (hi : idx < cs.length) :
    (buildComb k lv le cs).subtreeAt (combStep cs.length idx) = cs[idx]'hi := by
  induction cs generalizing idx with
  | nil => simp at hi
  | cons c rest ih =>
    cases rest with
    | nil =>
      have hidx : idx = 0 := by simp at hi; omega
      subst hidx
      simp [buildComb, combStep, subtreeAt_nil]
    | cons c₂ rest' =>
      unfold buildComb combStep
      have hlen : ¬ (c :: c₂ :: rest').length ≤ 1 := by simp
      simp only [hlen, ↓reduceIte]
      cases idx with
      | zero => simp [BTree.subtreeAt, subtreeAt_nil]
      | succ idx' =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, BTree.subtreeAt,
          List.length_cons, Nat.add_sub_cancel, List.getElem_cons_succ]
        exact ih (by simp at hi ⊢; omega)

/-- Every node reached strictly before a child leaf in `buildComb` is a `.glue` node. -/
theorem buildComb_path_glue (k lv le : ℕ) (cs : List (BTree (Fin (treeAlphabetSize k lv le))))
    {idx : ℕ} (hi : idx < cs.length) :
    ∀ pref : Pos, pref.length < (combStep cs.length idx).length →
      pref <+: combStep cs.length idx →
      (buildComb k lv le cs).labelAt? pref = some (codeGlue k lv le) := by
  induction cs generalizing idx with
  | nil => simp at hi
  | cons c rest ih =>
    cases rest with
    | nil =>
      have hidx : idx = 0 := by simp at hi; omega
      subst hidx
      intro pref hlt _
      simp [combStep] at hlt
    | cons c₂ rest' =>
      intro pref hlt hpre
      unfold buildComb
      unfold combStep at hlt hpre
      have hlen : ¬ (c :: c₂ :: rest').length ≤ 1 := by simp
      simp only [hlen, ↓reduceIte] at hlt hpre
      cases idx with
      | zero =>
        simp only [↓reduceIte, List.length_singleton] at hlt hpre
        cases pref with
        | nil => rfl
        | cons _ _ => simp at hlt
      | succ idx' =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          List.length_cons, Nat.add_sub_cancel] at hlt hpre
        cases pref with
        | nil => rfl
        | cons b pref' =>
          obtain ⟨t, ht⟩ := hpre
          simp only [List.cons_append, List.cons.injEq] at ht
          obtain ⟨rfl, ht'⟩ := ht
          simp only [BTree.labelAt?]
          exact ih (by simp at hi ⊢; omega) pref' (by simp at hlt; omega) ⟨t, ht'⟩

/-- Every valid position of `buildComb cs` is either a `.glue` node or lies inside one of `cs[idx]`. -/
theorem buildComb_validPos_cases (k lv le : ℕ) (cs : List (BTree (Fin (treeAlphabetSize k lv le))))
    {p : Pos} (hp : (buildComb k lv le cs).ValidPos p) :
    ((buildComb k lv le cs).labelAt? p = some (codeGlue k lv le)) ∨
    ∃ (idx : ℕ) (hi : idx < cs.length) (q : Pos),
      p = combStep cs.length idx ++ q ∧ (cs[idx]'hi).ValidPos q := by
  induction cs generalizing p with
  | nil => exact absurd hp (BTree.validPos_empty p)
  | cons c rest ih =>
    cases rest with
    | nil =>
      right
      refine ⟨0, by simp, p, ?_, hp⟩
      simp [combStep]
    | cons c₂ rest' =>
      cases p with
      | nil => left; rfl
      | cons b p' =>
        cases b
        · right
          refine ⟨0, by simp, p', ?_, (BTree.validPos_node_false ..).mp hp⟩
          simp [combStep]
        · have hp' : (buildComb k lv le (c₂ :: rest')).ValidPos p' := (BTree.validPos_node_true ..).mp hp
          rcases ih hp' with hglue | ⟨idx, hi, q, rfl, hq⟩
          · left; exact hglue
          · right
            refine ⟨idx + 1, by simp at hi ⊢; omega, q, ?_, hq⟩
            conv_rhs => rw [combStep]
            have hlen : ¬ (c :: c₂ :: rest').length ≤ 1 := by simp
            simp [hlen]

/-- Every valid position of `attachChain xs` is `List.replicate i false` for a unique `i < xs.length`. -/
theorem attachChain_validPos_iff (xs : List (AttachItem L.graph)) (p : Pos) :
    (B.attachChain xs).ValidPos p ↔ ∃ i < xs.length, p = List.replicate i false := by
  induction xs generalizing p with
  | nil => simp [attachChain]
  | cons x xs ih =>
    cases p with
    | nil =>
      simp only [attachChain, BTree.validPos_node_nil, List.length_cons, true_iff]
      exact ⟨0, by omega, rfl⟩
    | cons b p =>
      cases b
      · simp only [attachChain, BTree.validPos_node_false, ih, List.length_cons]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact ⟨i + 1, by omega, rfl⟩
        · rintro ⟨i, hi, heq⟩
          cases i with
          | zero => simp at heq
          | succ i =>
            simp only [List.replicate_succ, List.cons.injEq, true_and] at heq
            exact ⟨i, by omega, heq⟩
      · simp only [attachChain, BTree.validPos_node_true, BTree.validPos_empty, false_iff,
          not_exists, not_and]
        intro i _ heq
        cases i with
        | zero => simp at heq
        | succ i => simp [List.replicate_succ] at heq

theorem attachChain_labelAt?_replicate (xs : List (AttachItem L.graph)) {i : ℕ} (hi : i < xs.length) :
    (B.attachChain xs).labelAt? (List.replicate i false) = some (B.itemCode (xs[i]'hi)) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih (by simp at hi; omega)

/-- Index of an element in a list (0 if absent). -/
def idxOf {α : Type*} [DecidableEq α] (x : α) : List α → ℕ
  | [] => 0
  | y :: ys => if x = y then 0 else idxOf x ys + 1

theorem idxOf_lt {α : Type*} [DecidableEq α] {x : α} {xs : List α} (hx : x ∈ xs) :
    idxOf x xs < xs.length := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    unfold idxOf
    split_ifs with h
    · simp
    · simp only [List.length_cons]
      have hx' : x ∈ ys := by rcases List.mem_cons.mp hx with rfl | h'; exact absurd rfl h; exact h'
      have := ih hx'; omega

theorem getElem_idxOf {α : Type*} [DecidableEq α] {x : α} {xs : List α} (hx : x ∈ xs) :
    xs[idxOf x xs]'(idxOf_lt hx) = x := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    unfold idxOf
    split_ifs with h
    · simpa using h.symm
    · have hx' : x ∈ ys := by rcases List.mem_cons.mp hx with rfl | h'; exact absurd rfl h; exact h'
      exact ih hx'

theorem idxOf_getElem {α : Type*} [DecidableEq α] {xs : List α} (hnd : xs.Nodup)
    {i : ℕ} (hi : i < xs.length) : idxOf (xs[i]'hi) xs = i := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons y ys ih =>
    obtain ⟨hy, hnd'⟩ := List.nodup_cons.mp hnd
    cases i with
    | zero => simp [idxOf]
    | succ i =>
      simp only [List.getElem_cons_succ, idxOf]
      have hne : ys[i]'(by simp at hi; omega) ≠ y := fun h => hy (h ▸ List.getElem_mem _)
      simp [hne, ih hnd' (by simp at hi; omega)]

/-- The position of bag `t` in `B.tree`, computed by recursing on `depth t`. -/
def bagPosAux (B : BagEncoding L D lv le k) : ℕ → Fin D.k → Pos
  | 0, _ => []
  | d + 1, t =>
      if t = B.rooting.root then []
      else
        let p := B.rooting.parent t
        bagPosAux B d p ++ [true] ++ combStep (B.children p).length (idxOf t (B.children p))

/-- The position of bag `t` in `B.tree`. -/
def bagPos (t : Fin D.k) : Pos :=
  B.bagPosAux (B.rooting.depth t) t

theorem bagPos_root : B.bagPos B.rooting.root = [] := by
  simp [bagPos, B.rooting.depth_root, bagPosAux]

theorem bagPos_step {t : Fin D.k} (ht : t ≠ B.rooting.root) :
    B.bagPos t = B.bagPos (B.rooting.parent t) ++ [true] ++
      combStep (B.children (B.rooting.parent t)).length (idxOf t (B.children (B.rooting.parent t))) := by
  unfold bagPos
  conv_lhs => rw [B.rooting.depth_parent t ht]
  simp only [bagPosAux, ht, ↓reduceIte]

theorem subtreeAt_bagPos (t : Fin D.k) :
    B.tree.subtreeAt (B.bagPos t) = B.buildBagTree (D.k - B.rooting.depth t) t := by
  suffices ∀ d (t : Fin D.k), B.rooting.depth t = d →
      B.tree.subtreeAt (B.bagPos t) = B.buildBagTree (D.k - B.rooting.depth t) t from
    this (B.rooting.depth t) t rfl
  intro d
  induction d with
  | zero =>
    intro t ht
    have htr := (B.rooting.depth_eq_zero_iff t).mp ht
    subst htr
    simp [bagPos_root, tree, B.rooting.depth_root, subtreeAt_nil]
  | succ d ih =>
    intro t ht
    have htr : t ≠ B.rooting.root := fun h => by rw [h, B.rooting.depth_root] at ht; omega
    set p := B.rooting.parent t
    have hdp : B.rooting.depth p = d := by
      have h1 := B.rooting.depth_parent t htr
      change B.rooting.depth t = B.rooting.depth p + 1 at h1
      omega
    have hih := ih p hdp
    have hstep := B.bagPos_step htr
    have hmem : t ∈ B.children p := (B.children_mem_iff p t).mpr ⟨htr, rfl⟩
    have hidx := idxOf_lt hmem
    have hget := getElem_idxOf hmem
    have hsub_app : ∀ (T : BTree (Fin (treeAlphabetSize k lv le))) (p₁ p₂ : Pos),
        T.subtreeAt (p₁ ++ p₂) = (T.subtreeAt p₁).subtreeAt p₂ := by
      intro T p₁ p₂
      induction T generalizing p₁ with
      | empty => simp [BTree.subtreeAt]
      | node a l r ihl ihr =>
        cases p₁ with
        | nil => rfl
        | cons b p₁ => cases b <;> [exact ihl p₁; exact ihr p₁]
    rw [hstep, List.append_assoc, hsub_app, hih, B.buildBagTree_unfold p]
    simp only [List.cons_append, List.nil_append, BTree.subtreeAt]
    have hmap_len : ((B.children p).map fun s => B.buildBagTree (D.k - B.rooting.depth s) s).length =
        (B.children p).length := List.length_map _
    rw [← hmap_len, subtreeAt_buildComb k lv le _ (by rw [hmap_len]; exact hidx)]
    simp only [List.getElem_map]
    change B.buildBagTree (D.k - B.rooting.depth (B.children p)[idxOf t (B.children p)])
      (B.children p)[idxOf t (B.children p)] = _
    rw [hget]

theorem labelAt?_bagPos (t : Fin D.k) :
    B.tree.labelAt? (B.bagPos t) = some (codeBag (B.bagState t)) := by
  have h := B.subtreeAt_bagPos t
  have h1 : B.tree.labelAt? (B.bagPos t) = (B.tree.subtreeAt (B.bagPos t)).labelAt? [] := by
    rw [BTree.labelAt?_subtreeAt, List.append_nil]
  rw [h1, h, B.buildBagTree_unfold t]
  rfl

/-- Position of vertex `v` in `B.tree`. -/
def vertPos (v : Fin L.graph.n) : Pos :=
  B.bagPos (B.birth v) ++ false :: List.replicate (idxOf (AttachItem.vert v) (B.attach (B.birth v))) false

/-- Position of edge `e` in `B.tree`. -/
def edgePos (e : Fin L.graph.m) : Pos :=
  B.bagPos (B.owner e) ++ false :: List.replicate (idxOf (AttachItem.edge e) (B.attach (B.owner e))) false

theorem labelAt?_vertPos (v : Fin L.graph.n) :
    B.tree.labelAt? (B.vertPos v) = some (B.itemCode (AttachItem.vert v)) := by
  unfold vertPos
  rw [← BTree.labelAt?_subtreeAt, B.subtreeAt_bagPos, B.buildBagTree_unfold]
  simp only [BTree.labelAt?]
  have hmem : AttachItem.vert v ∈ B.attach (B.birth v) := (B.attach_vert_iff _ _).mpr rfl
  rw [B.attachChain_labelAt?_replicate _ (idxOf_lt hmem), getElem_idxOf hmem]

theorem labelAt?_edgePos (e : Fin L.graph.m) :
    B.tree.labelAt? (B.edgePos e) = some (B.itemCode (AttachItem.edge e)) := by
  unfold edgePos
  rw [← BTree.labelAt?_subtreeAt, B.subtreeAt_bagPos, B.buildBagTree_unfold]
  simp only [BTree.labelAt?]
  have hmem : AttachItem.edge e ∈ B.attach (B.owner e) := (B.attach_edge_iff _ _).mpr rfl
  rw [B.attachChain_labelAt?_replicate _ (idxOf_lt hmem), getElem_idxOf hmem]

/-- Every valid position of `B.buildBagTree (D.k - depth t) t` is either:
- `bagPos s` (shifted relative to `t`) for some descendant `s` of `t`,
- a `.glue` node, or
- an attachment node `false :: replicate i false` under some descendant `s` of `t`. -/
theorem validPos_classify (t : Fin D.k) {p : Pos}
    (hp : (B.buildBagTree (D.k - B.rooting.depth t) t).ValidPos p) :
    (∃ s : Fin D.k, B.rooting.IsAncestor t s ∧ B.bagPos s = B.bagPos t ++ p) ∨
    ((B.buildBagTree (D.k - B.rooting.depth t) t).labelAt? p = some (codeGlue k lv le)) ∨
    (∃ (s : Fin D.k) (i : ℕ) (hi : i < (B.attach s).length),
      B.rooting.IsAncestor t s ∧ B.bagPos t ++ p = B.bagPos s ++ false :: List.replicate i false) := by
  suffices ∀ fuel (t : Fin D.k) (hf : D.k - B.rooting.depth t = fuel) {p : Pos},
      (B.buildBagTree fuel t).ValidPos p →
      (∃ s : Fin D.k, B.rooting.IsAncestor t s ∧ B.bagPos s = B.bagPos t ++ p) ∨
      ((B.buildBagTree fuel t).labelAt? p = some (codeGlue k lv le)) ∨
      (∃ (s : Fin D.k) (i : ℕ) (hi : i < (B.attach s).length),
        B.rooting.IsAncestor t s ∧ B.bagPos t ++ p = B.bagPos s ++ false :: List.replicate i false) from
    this (D.k - B.rooting.depth t) t rfl hp
  intro fuel
  induction fuel with
  | zero => intro t hf; have := B.depth_lt_k t; omega
  | succ fuel ih =>
    intro t hf p hp
    have hunf := B.buildBagTree_unfold t
    rw [hf] at hunf
    rw [hunf] at hp ⊢
    cases p with
    | nil =>
      left; exact ⟨t, B.rooting.isAncestor_refl t, by simp⟩
    | cons b p' =>
      cases b
      · right; right
        have hch := (B.attachChain_validPos_iff (B.attach t) p').mp ((BTree.validPos_node_false ..).mp hp)
        obtain ⟨i, hi, rfl⟩ := hch
        exact ⟨t, i, hi, B.rooting.isAncestor_refl t, rfl⟩
      · have hcomb := buildComb_validPos_cases k lv le _ ((BTree.validPos_node_true ..).mp hp)
        rcases hcomb with hglue | ⟨idx, hi, q, rfl, hq⟩
        · right; left; exact hglue
        · have hi' : idx < (B.children t).length := by simpa using hi
          set s := (B.children t)[idx]'hi'
          have hs_mem : s ∈ B.children t := List.getElem_mem hi'
          have ⟨hsr, hps⟩ := (B.children_mem_iff t s).mp hs_mem
          have hds := B.rooting.depth_parent s hsr
          rw [hps] at hds
          have hf_s : D.k - B.rooting.depth s = fuel := by omega
          have hq' : (B.buildBagTree fuel s).ValidPos q := by
            rw [← hf_s]; simpa [s] using hq
          have hstep := B.bagPos_step hsr
          have hidx_eq : idxOf s (B.children t) = idx := idxOf_getElem (B.children_nodup t) hi'
          rw [hps, hidx_eq] at hstep
          have hmap_len : ((B.children t).map fun u => B.buildBagTree (D.k - B.rooting.depth u) u).length =
              (B.children t).length := List.length_map _
          have hbag_eq : B.bagPos t ++ true :: (combStep ((B.children t).map fun u =>
              B.buildBagTree (D.k - B.rooting.depth u) u).length idx ++ q) = B.bagPos s ++ q := by
            rw [hmap_len, hstep]; simp [List.append_assoc]
          have hanc_ts : B.rooting.IsAncestor t s := hps ▸ B.rooting.isAncestor_parent
          rcases ih s hf_s hq' with ⟨s', hs', heq⟩ | hglue | ⟨s', i, hii, hs', heq⟩
          · left; exact ⟨s', B.rooting.isAncestor_trans hanc_ts hs', by rw [heq, hbag_eq]⟩
          · right; left
            change (buildComb k lv le _).labelAt? (combStep _ idx ++ q) = some (codeGlue k lv le)
            rw [← BTree.labelAt?_subtreeAt, subtreeAt_buildComb k lv le _ hi]
            simp only [List.getElem_map]
            rw [hf_s]; exact hglue
          · right; right
            exact ⟨s', i, hii, B.rooting.isAncestor_trans hanc_ts hs', by rw [hbag_eq, heq]⟩

/-- Every valid position of `B.tree` is a `.bag` node `bagPos t`, a `.glue` node, or an attachment
node `bagPos t ++ false :: replicate i false`. -/
theorem tree_validPos_classify {p : Pos} (hp : B.tree.ValidPos p) :
    (∃ t : Fin D.k, p = B.bagPos t) ∨
    (B.tree.labelAt? p = some (codeGlue k lv le)) ∨
    (∃ (t : Fin D.k) (i : ℕ) (hi : i < (B.attach t).length),
      p = B.bagPos t ++ false :: List.replicate i false) := by
  have hp' : (B.buildBagTree (D.k - B.rooting.depth B.rooting.root) B.rooting.root).ValidPos p := by
    simpa [tree, B.rooting.depth_root] using hp
  rcases B.validPos_classify B.rooting.root hp' with ⟨t, _, heq⟩ | hglue | ⟨t, i, hi, _, heq⟩
  · left; exact ⟨t, by simpa [B.bagPos_root] using heq.symm⟩
  · right; left; simpa [tree, B.rooting.depth_root] using hglue
  · right; right; exact ⟨t, i, hi, by simpa [B.bagPos_root] using heq⟩

/-- Injectivity of `bagPos`: distinct bags occupy distinct positions in `B.tree`. -/
theorem bagPos_inj : Function.Injective B.bagPos := by
  intro t₁ t₂ heq
  -- Induct on `depth t₁ + depth t₂`
  suffices ∀ n (a b : Fin D.k), B.rooting.depth a + B.rooting.depth b ≤ n →
      B.bagPos a = B.bagPos b → a = b from
    this (B.rooting.depth t₁ + B.rooting.depth t₂) t₁ t₂ le_rfl heq
  intro n
  induction n with
  | zero =>
    intro a b hle _
    exact ((B.rooting.depth_eq_zero_iff a).mp (by omega)).trans
      ((B.rooting.depth_eq_zero_iff b).mp (by omega)).symm
  | succ n ih =>
    intro a b hle hpos
    by_cases ha : a = B.rooting.root
    · subst ha
      rw [B.bagPos_root] at hpos
      by_contra hbr
      rw [B.bagPos_step (Ne.symm hbr)] at hpos
      have : ([] : Pos).length = _ := congrArg List.length hpos
      simp at this
    · by_cases hb : b = B.rooting.root
      · subst hb
        rw [B.bagPos_root, B.bagPos_step ha] at hpos
        have : _ = ([] : Pos).length := congrArg List.length hpos
        simp at this
      · -- Both non-root: compare how `bagPos` ends!
        have hlastBag : ∀ {x : Fin D.k} (hx : x ≠ B.rooting.root) (pref : Pos),
            pref <+: B.bagPos x → pref ≠ B.bagPos x →
            B.tree.labelAt? pref = some (codeBag (B.bagState (B.rooting.parent x))) ∨
            (∃ s, B.tree.labelAt? pref = some (codeBag s)) →
            pref.length ≤ (B.bagPos (B.rooting.parent x)).length := by
          intro x hx pref hpre hne hbag
          by_contra hgt
          rw [B.bagPos_step hx, List.append_assoc] at hpre hne
          -- `pref` splits as `bagPos (parent x) ++ true :: rest` where `rest` is a proper prefix of `combStep`!
          obtain ⟨suf, hsuf⟩ := hpre
          have hlen_p : (B.bagPos (B.rooting.parent x)).length < pref.length := by omega
          have hpref_split : pref = B.bagPos (B.rooting.parent x) ++
              pref.drop (B.bagPos (B.rooting.parent x)).length := by
            have h1 := congrArg (List.take (B.bagPos (B.rooting.parent x)).length) hsuf
            rw [List.take_append_of_le_length (by omega),
              List.take_append_of_le_length le_rfl, List.take_length] at h1
            conv_lhs => rw [← List.take_append_drop (B.bagPos (B.rooting.parent x)).length pref, h1]
          have hdrop_ne : pref.drop (B.bagPos (B.rooting.parent x)).length ≠ [] := by
            intro he; have := congrArg List.length he; simp at this; omega
          obtain ⟨hd, tl, hdt⟩ := List.exists_cons_of_ne_nil hdrop_ne
          rw [hpref_split, hdt, List.append_assoc] at hsuf
          have htail := List.append_cancel_left hsuf
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at htail
          obtain ⟨rfl, htl⟩ := htail
          have htl_pre : tl <+: combStep (B.children (B.rooting.parent x)).length
              (idxOf x (B.children (B.rooting.parent x))) := ⟨suf, htl⟩
          have htl_lt : tl.length < (combStep (B.children (B.rooting.parent x)).length
              (idxOf x (B.children (B.rooting.parent x)))).length := by
            by_contra hge
            have hsuf_len : suf.length = 0 := by
              have := congrArg List.length htl; simp at this; omega
            have hsuf_nil : suf = [] := List.eq_nil_of_length_eq_zero hsuf_len
            subst hsuf_nil
            simp only [List.append_nil] at htl
            apply hne
            rw [hpref_split, hdt, htl]; simp [List.append_assoc]
          have hmem : x ∈ B.children (B.rooting.parent x) :=
            (B.children_mem_iff _ _).mpr ⟨hx, rfl⟩
          have hglue : B.tree.labelAt? pref = some (codeGlue k lv le) := by
            rw [hpref_split, hdt, ← BTree.labelAt?_subtreeAt, B.subtreeAt_bagPos,
              B.buildBagTree_unfold]
            simp only [BTree.labelAt?]
            have hml : ((B.children (B.rooting.parent x)).map fun u =>
                B.buildBagTree (D.k - B.rooting.depth u) u).length =
                (B.children (B.rooting.parent x)).length := List.length_map _
            have := buildComb_path_glue k lv le ((B.children (B.rooting.parent x)).map fun u =>
                B.buildBagTree (D.k - B.rooting.depth u) u) (by rw [hml]; exact idxOf_lt hmem)
              tl (by rw [hml]; exact htl_lt) (by rw [hml]; exact htl_pre)
            exact this
          rw [hglue] at hbag
          rcases hbag with h | ⟨s, h⟩ <;>
          · simp only [Option.some.injEq] at h
            have h1 := congrArg (isGlueCode k lv le) h
            simp at h1
        have hpa_pre : B.bagPos (B.rooting.parent a) <+: B.bagPos b := by
          rw [← hpos, B.bagPos_step ha, List.append_assoc]
          exact List.prefix_append _ _
        have hpb_pre : B.bagPos (B.rooting.parent b) <+: B.bagPos a := by
          rw [hpos, B.bagPos_step hb, List.append_assoc]
          exact List.prefix_append _ _
        have hpa_ne : B.bagPos (B.rooting.parent a) ≠ B.bagPos b := by
          rw [← hpos, B.bagPos_step ha]
          intro h; have := congrArg List.length h; simp at this
        have hpb_ne : B.bagPos (B.rooting.parent b) ≠ B.bagPos a := by
          rw [hpos, B.bagPos_step hb]
          intro h; have := congrArg List.length h; simp at this
        have hle1 := hlastBag hb (B.bagPos (B.rooting.parent a)) hpa_pre hpa_ne
          (Or.inr ⟨_, B.labelAt?_bagPos _⟩)
        have hle2 := hlastBag ha (B.bagPos (B.rooting.parent b)) hpb_pre hpb_ne
          (Or.inr ⟨_, B.labelAt?_bagPos _⟩)
        have hlen_eq : (B.bagPos (B.rooting.parent a)).length = (B.bagPos (B.rooting.parent b)).length := by
          omega
        -- Two prefixes of the same list `B.bagPos a` of equal length are equal!
        have hp_pos_eq : B.bagPos (B.rooting.parent a) = B.bagPos (B.rooting.parent b) := by
          obtain ⟨s1, hs1⟩ := (show B.bagPos (B.rooting.parent a) <+: B.bagPos a from by
            rw [B.bagPos_step ha, List.append_assoc]; exact List.prefix_append _ _)
          obtain ⟨s2, hs2⟩ := hpb_pre
          have h1 := congrArg (List.take (B.bagPos (B.rooting.parent a)).length) (hs1.trans hs2.symm)
          rw [List.take_append_of_le_length le_rfl, List.take_length,
            hlen_eq, List.take_append_of_le_length le_rfl, List.take_length] at h1
          exact h1
        have hda := B.rooting.depth_parent a ha
        have hdb := B.rooting.depth_parent b hb
        have hpar_eq : B.rooting.parent a = B.rooting.parent b :=
          ih (B.rooting.parent a) (B.rooting.parent b) (by omega) hp_pos_eq
        -- Now both `a` and `b` are in `B.children p` and have the same `combStep`!
        rw [B.bagPos_step ha, B.bagPos_step hb, hpar_eq, List.append_assoc, List.append_assoc] at hpos
        have hcomb_eq := List.cons.inj (List.append_cancel_left hpos) |>.2
        -- `combStep len i = combStep len j` with `i, j < len` implies `i = j`!
        have hcomb_inj : ∀ len i j, i < len → j < len → combStep len i = combStep len j → i = j := by
          intro len
          induction len with
          | zero => intro i _ hi; omega
          | succ len ihl =>
            intro i j hi hj hce
            cases len with
            | zero => omega
            | succ len' =>
              unfold combStep at hce
              simp only [show ¬ (len' + 2 ≤ 1) by omega, ↓reduceIte] at hce
              cases i with
              | zero =>
                cases j with
                | zero => rfl
                | succ j => simp at hce
              | succ i =>
                cases j with
                | zero => simp at hce
                | succ j =>
                  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
                    Nat.add_sub_cancel, List.cons.injEq, true_and] at hce
                  exact congrArg (· + 1) (ihl i j (by omega) (by omega) hce)
        have hma : a ∈ B.children (B.rooting.parent b) :=
          (B.children_mem_iff _ _).mpr ⟨ha, hpar_eq⟩
        have hmb : b ∈ B.children (B.rooting.parent b) :=
          (B.children_mem_iff _ _).mpr ⟨hb, rfl⟩
        have hidx_eq := hcomb_inj _ _ _ (idxOf_lt hma) (idxOf_lt hmb) hcomb_eq
        calc a = (B.children (B.rooting.parent b))[idxOf a (B.children (B.rooting.parent b))]'(idxOf_lt hma) :=
              (getElem_idxOf hma).symm
          _ = (B.children (B.rooting.parent b))[idxOf b (B.children (B.rooting.parent b))]'(idxOf_lt hmb) := by
              congr 1
          _ = b := getElem_idxOf hmb

/-- Attachment node `bagPos t ++ false :: replicate i false` uniquely determines `(t, i)`. -/
theorem attachPos_inj {t₁ t₂ : Fin D.k} {i₁ i₂ : ℕ}
    (h : B.bagPos t₁ ++ false :: List.replicate i₁ false =
         B.bagPos t₂ ++ false :: List.replicate i₂ false) :
    t₁ = t₂ ∧ i₁ = i₂ := by
  -- Notice `bagPos t₁` has label `codeBag`, while every node at `bagPos t₁ ++ false :: ...` has label `isAttachCode`!
  have hlen_eq : (B.bagPos t₁).length = (B.bagPos t₂).length := by
    by_contra hne
    wlog hlt : (B.bagPos t₁).length < (B.bagPos t₂).length generalizing t₁ t₂ i₁ i₂
    · exact this h.symm (Ne.symm hne) (by omega)
    -- Then `bagPos t₂ = bagPos t₁ ++ false :: replicate j false` for some `j ≤ i₁`,
    -- impossible because `bagPos t₂` has label `codeBag` while `bagPos t₁ ++ false :: ...` is in `attachChain`!
    have hpre : B.bagPos t₁ ++ [false] <+: B.bagPos t₂ := by
      have h1 := congrArg (List.take ((B.bagPos t₁).length + 1)) h
      have h1' : (B.bagPos t₁ ++ [false]) ++ List.replicate i₁ false =
          B.bagPos t₁ ++ false :: List.replicate i₁ false := by simp
      rw [← h1', List.take_append_of_le_length (by simp),
        show ((B.bagPos t₁).length + 1) = (B.bagPos t₁ ++ [false]).length by simp,
        List.take_length] at h1
      rw [show (B.bagPos t₁ ++ [false]).length = (B.bagPos t₁).length + 1 by simp,
        List.take_append_of_le_length (by omega)] at h1
      exact ⟨B.bagPos t₂ |>.drop ((B.bagPos t₁).length + 1), by rw [h1, List.take_append_drop]⟩
    obtain ⟨suf, hsuf⟩ := hpre
    have hlab := B.labelAt?_bagPos t₂
    rw [← hsuf, List.append_assoc, ← BTree.labelAt?_subtreeAt, B.subtreeAt_bagPos,
      B.buildBagTree_unfold] at hlab
    simp only [List.cons_append, List.nil_append, BTree.labelAt?] at hlab
    have hv := BTree.validPos_of_labelAt?_eq_some hlab
    obtain ⟨j, hj, rfl⟩ := (B.attachChain_validPos_iff _ suf).mp hv
    rw [B.attachChain_labelAt?_replicate _ hj] at hlab
    simp only [Option.some.injEq] at hlab
    have h1 := congrArg (isBagCode k lv le) hlab
    cases hitem : (B.attach t₁)[j]'hj <;> simp [itemCode, hitem] at h1
  have hbag : B.bagPos t₁ = B.bagPos t₂ := by
    have h1 := congrArg (List.take (B.bagPos t₁).length) h
    rw [List.take_append_of_le_length le_rfl, List.take_length,
      hlen_eq, List.take_append_of_le_length le_rfl, List.take_length] at h1
    exact h1
  have ht : t₁ = t₂ := B.bagPos_inj hbag
  subst ht
  have htail := List.append_cancel_left h
  have := congrArg List.length htail
  simp at this
  exact ⟨rfl, this⟩

theorem vertPos_inj : Function.Injective B.vertPos := by
  intro v₁ v₂ h
  obtain ⟨hb, hi⟩ := B.attachPos_inj h
  have hm1 : AttachItem.vert v₁ ∈ B.attach (B.birth v₁) := (B.attach_vert_iff _ _).mpr rfl
  have hm2 : AttachItem.vert v₂ ∈ B.attach (B.birth v₂) := (B.attach_vert_iff _ _).mpr rfl
  have heq : AttachItem.vert v₁ = AttachItem.vert v₂ := by
    rw [← getElem_idxOf hm1, ← getElem_idxOf hm2]
    simp only [hb] at hi ⊢
    congr 1
  cases heq; rfl

theorem edgePos_inj : Function.Injective B.edgePos := by
  intro e₁ e₂ h
  obtain ⟨hb, hi⟩ := B.attachPos_inj h
  have hm1 : AttachItem.edge e₁ ∈ B.attach (B.owner e₁) := (B.attach_edge_iff _ _).mpr rfl
  have hm2 : AttachItem.edge e₂ ∈ B.attach (B.owner e₂) := (B.attach_edge_iff _ _).mpr rfl
  have heq : AttachItem.edge e₁ = AttachItem.edge e₂ := by
    rw [← getElem_idxOf hm1, ← getElem_idxOf hm2]
    simp only [hb] at hi ⊢
    congr 1
  cases heq; rfl

/-- Exact characterization of `ownerBagRel` on `B.tree` for an attachment node. -/
theorem ownerBagRel_attach_iff (ph : Pos) (t : Fin D.k) {i : ℕ} (hi : i < (B.attach t).length) :
    ownerBagRel B.tree ph (B.bagPos t ++ false :: List.replicate i false) ↔ ph = B.bagPos t := by
  constructor
  · rintro ⟨⟨ah, hlab_h, hbag_h⟩, _, hpf, hall⟩
    -- `ph` is a `.bag` node, so `ph = bagPos t'` for some `t'`
    rcases B.tree_validPos_classify (BTree.validPos_of_labelAt?_eq_some hlab_h) with
      ⟨t', rfl⟩ | hglue | ⟨t', j, hj, rfl⟩
    · -- Define `S` to be the exact attachment chain of `t'`!
      let S : Pos → Bool := fun q =>
        decide (∃ r : ℕ, r < (B.attach t').length ∧ q = B.bagPos t' ++ false :: List.replicate r false)
      have hne_att : 0 < (B.attach t').length := by
        unfold BTree.ValidPos at hpf
        rw [← BTree.labelAt?_subtreeAt, B.subtreeAt_bagPos, B.buildBagTree_unfold] at hpf
        cases h : B.attach t' with
        | nil => simp [attachChain, BTree.labelAt?, h] at hpf
        | cons _ _ => simp
      have hS0 : S (B.bagPos t' ++ [false]) = true := by
        exact decide_eq_true ⟨0, hne_att, rfl⟩
      have hScl : ∀ a, B.tree.ValidPos a → B.tree.ValidPos (a ++ [false]) → S a = true →
          HasLabelPred B.tree (isAttachCode k lv le) a → S (a ++ [false]) = true := by
        intro a _ haf hSa _
        obtain ⟨r, hr, rfl⟩ := decide_eq_true_eq.mp hSa
        have haf' : (B.attachChain (B.attach t')).ValidPos (List.replicate (r + 1) false) := by
          unfold BTree.ValidPos at haf ⊢
          rw [List.append_assoc, ← BTree.labelAt?_subtreeAt, B.subtreeAt_bagPos,
            B.buildBagTree_unfold] at haf
          simpa [List.replicate_succ', BTree.labelAt?] using haf
        obtain ⟨r', hr', hrep⟩ := (B.attachChain_validPos_iff _ _).mp haf'
        have hreq : r + 1 = r' := by
          have := congrArg List.length hrep; simpa using this
        refine decide_eq_true ⟨r + 1, by omega, ?_⟩
        simp [List.append_assoc, List.replicate_succ']
      have hSz := hall S hS0 hScl
      obtain ⟨r, _, hreq⟩ := decide_eq_true_eq.mp hSz
      exact congrArg B.bagPos (B.attachPos_inj hreq).1.symm
    · rw [hglue] at hlab_h; simp only [Option.some.injEq] at hlab_h; subst hlab_h; simp at hbag_h
    · rw [← BTree.labelAt?_subtreeAt, B.subtreeAt_bagPos, B.buildBagTree_unfold] at hlab_h
      simp only [BTree.labelAt?, B.attachChain_labelAt?_replicate _ hj, Option.some.injEq] at hlab_h
      subst hlab_h
      cases hx : (B.attach t')[j]'hj <;> simp [itemCode, hx] at hbag_h
  · rintro rfl
    have hlab_z : B.tree.labelAt? (B.bagPos t ++ false :: List.replicate i false) =
        some (B.itemCode ((B.attach t)[i]'hi)) := by
      rw [← BTree.labelAt?_subtreeAt, B.subtreeAt_bagPos, B.buildBagTree_unfold]
      simp only [BTree.labelAt?]
      exact B.attachChain_labelAt?_replicate _ hi
    have hatt_z : HasLabelPred B.tree (isAttachCode k lv le) (B.bagPos t ++ false :: List.replicate i false) := by
      refine ⟨B.itemCode ((B.attach t)[i]'hi), hlab_z, ?_⟩
      cases (B.attach t)[i]'hi <;> simp [itemCode]
    have hpf : B.tree.ValidPos (B.bagPos t ++ [false]) := by
      refine BTree.validPos_of_labelAt?_eq_some (a := B.itemCode ((B.attach t)[0]'(by omega))) ?_
      rw [← BTree.labelAt?_subtreeAt, B.subtreeAt_bagPos, B.buildBagTree_unfold]
      simp only [BTree.labelAt?]
      exact B.attachChain_labelAt?_replicate _ (i := 0) (by omega)
    refine ⟨⟨codeBag (B.bagState t), B.labelAt?_bagPos t, isBagCode_codeBag _⟩, hatt_z, hpf,
      fun S hS0 hScl => ?_⟩
    clear hlab_z hatt_z
    induction i with
    | zero => exact hS0
    | succ i ih =>
      have hi' : i < (B.attach t).length := by omega
      have hSi := ih hi'
      have hlab_s : B.tree.labelAt? (B.bagPos t ++ false :: List.replicate (i + 1) false) =
          some (B.itemCode ((B.attach t)[i + 1]'hi)) := by
        rw [← BTree.labelAt?_subtreeAt, B.subtreeAt_bagPos, B.buildBagTree_unfold]
        simp only [BTree.labelAt?]
        exact B.attachChain_labelAt?_replicate _ hi
      have hval_i : B.tree.ValidPos (B.bagPos t ++ false :: List.replicate i false) := by
        refine BTree.validPos_of_labelAt?_eq_some (a := B.itemCode ((B.attach t)[i]'hi')) ?_
        rw [← BTree.labelAt?_subtreeAt, B.subtreeAt_bagPos, B.buildBagTree_unfold]
        simp only [BTree.labelAt?]
        exact B.attachChain_labelAt?_replicate _ hi'
      have hval_s : B.tree.ValidPos ((B.bagPos t ++ false :: List.replicate i false) ++ [false]) := by
        have : (B.bagPos t ++ false :: List.replicate i false) ++ [false] =
            B.bagPos t ++ false :: List.replicate (i + 1) false := by
          simp [List.append_assoc, List.replicate_succ']
        rw [this]
        exact BTree.validPos_of_labelAt?_eq_some hlab_s
      have hatt_i : HasLabelPred B.tree (isAttachCode k lv le)
          (B.bagPos t ++ false :: List.replicate i false) := by
        refine ⟨B.itemCode ((B.attach t)[i]'hi'), ?_, ?_⟩
        · rw [← BTree.labelAt?_subtreeAt, B.subtreeAt_bagPos, B.buildBagTree_unfold]
          simp only [BTree.labelAt?]
          exact B.attachChain_labelAt?_replicate _ hi'
        · cases (B.attach t)[i]'hi' <;> simp [itemCode]
      have hstep := hScl _ hval_i hval_s hSi hatt_i
      have heq : (B.bagPos t ++ false :: List.replicate i false) ++ [false] =
          B.bagPos t ++ false :: List.replicate (i + 1) false := by
        simp [List.append_assoc, List.replicate_succ']
      exact heq ▸ hstep

/-- Exact characterization of `bagAliveRel` on `B.tree` between two bag positions. -/
theorem bagAliveRel_bagPos_iff (c : Fin (k + 1)) (t₁ t₂ : Fin D.k) :
    bagAliveRel B.tree c (B.bagPos t₁) (B.bagPos t₂) ↔
      B.rooting.IsProperAncestor t₁ t₂ ∧
      ∀ s : Fin D.k, B.rooting.IsStrictBetween t₁ s t₂ → (B.bagState s c).1 = 1 := by
  -- Helper: stepping from `bagPos u ++ [true]` through glue nodes reaches `bagPos child`!
  have hcomb_reach : ∀ (u v : Fin D.k), v ∈ B.children u →
      ∀ S : Pos → Bool, S (B.bagPos u ++ [true]) = true →
      (∀ a b, B.tree.ValidPos a → B.tree.ValidPos b → S a = true →
        HasLabelPred B.tree (isGlueCode k lv le) a → (b = a ++ [false] ∨ b = a ++ [true]) →
        S b = true) →
      S (B.bagPos v) = true := by
    intro u v hv S hSu hglue_cl
    have ⟨hvr, hpv⟩ := (B.children_mem_iff u v).mp hv
    have hstep := B.bagPos_step hvr
    rw [hpv] at hstep
    rw [hstep, List.append_assoc]
    set cs := (B.children u).map fun s => B.buildBagTree (D.k - B.rooting.depth s) s
    have hml : cs.length = (B.children u).length := List.length_map _
    set path := combStep (B.children u).length (idxOf v (B.children u))
    -- Induct on prefixes `pref` of `path` of length `j ≤ path.length`
    suffices ∀ j (hj : j ≤ path.length), S (B.bagPos u ++ true :: path.take j) = true by
      have h := this path.length le_rfl
      simpa [List.take_length] using h
    intro j
    induction j with
    | zero => intro _; simpa using hSu
    | succ j ih =>
      intro hj
      have hj' : j < path.length := by omega
      have hSj := ih (by omega)
      have htake_eq : path.take (j + 1) = path.take j ++ [path[j]'hj'] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hj']; rfl
      have hpre : path.take j <+: path := List.take_prefix j path
      have hlen_lt : (path.take j).length < path.length := by
        rw [List.length_take, Nat.min_eq_left (by omega)]; exact hj'
      have hglue_a : B.tree.labelAt? (B.bagPos u ++ true :: path.take j) = some (codeGlue k lv le) := by
        rw [← BTree.labelAt?_subtreeAt, B.subtreeAt_bagPos, B.buildBagTree_unfold]
        simp only [BTree.labelAt?]
        exact buildComb_path_glue k lv le cs (by rw [hml]; exact idxOf_lt hv) (path.take j)
          (by rw [hml]; exact hlen_lt) (by rw [hml]; exact hpre)
      have hva : B.tree.ValidPos (B.bagPos u ++ true :: path.take j) :=
        BTree.validPos_of_labelAt?_eq_some hglue_a
      have hvb : B.tree.ValidPos ((B.bagPos u ++ true :: path.take j) ++ [path[j]'hj']) := by
        have hpre2 : (B.bagPos u ++ true :: path.take j) ++ [path[j]'hj'] <+: B.bagPos v :=
          ⟨path.drop (j + 1), by
            rw [hstep, show (B.bagPos u ++ true :: path.take j) ++ [path[j]'hj'] =
              B.bagPos u ++ true :: path.take (j + 1) by rw [htake_eq]; simp [List.append_assoc]]
            simp [List.append_assoc, List.take_append_drop, path]⟩
        obtain ⟨suf, hsuf⟩ := hpre2
        exact BTree.validPos_prefix (hsuf.symm ▸ BTree.validPos_of_labelAt?_eq_some (B.labelAt?_bagPos v))
      have hnext := hglue_cl _ _ hva hvb hSj
        ⟨codeGlue k lv le, hglue_a, isGlueCode_codeGlue k lv le⟩
        (by cases path[j]'hj' <;> simp)
      have heq : (B.bagPos u ++ true :: path.take j) ++ [path[j]'hj'] =
          B.bagPos u ++ true :: path.take (j + 1) := by
        rw [htake_eq]; simp [List.append_assoc]
      exact heq ▸ hnext
  constructor
  · -- (→): construct the exact witness set `S` of reachable nodes from `t₁` along `c`-inherited bags!
    rintro ⟨_, hlab2, hpt1, hall⟩
    classical
    let GoodBag (s : Fin D.k) : Prop :=
      B.rooting.IsProperAncestor t₁ s ∧
      ∀ u : Fin D.k, B.rooting.IsStrictBetween t₁ u s → u ≠ s → (B.bagState u c).1 = 1
    let GoodComb (u : Fin D.k) : Prop :=
      u = t₁ ∨ (GoodBag u ∧ (B.bagState u c).1 = 1)
    let S : Pos → Bool := fun q =>
      decide ((∃ s : Fin D.k, GoodBag s ∧ q = B.bagPos s) ∨
        (∃ u : Fin D.k, GoodComb u ∧
          ∃ r : ℕ, r + 1 < (B.children u).length ∧ q = B.bagPos u ++ true :: List.replicate r true))
    have hchild_good : ∀ (u ch : Fin D.k), GoodComb u → ch ∈ B.children u → GoodBag ch := by
      intro u ch hgu hmem
      have ⟨hchr, hpch⟩ := (B.children_mem_iff u ch).mp hmem
      rcases hgu with rfl | ⟨hgu, hust1⟩
      · refine ⟨⟨hpch ▸ B.rooting.isAncestor_parent, fun h => by
          have := B.rooting.depth_parent ch hchr; rw [hpch, ← h] at this; omega⟩,
          fun w hw hwne => by
            have hanc_p := B.rooting.isAncestor_parent_of_isProperAncestor ⟨hw.2, hwne⟩
            rw [hpch] at hanc_p
            have := B.rooting.depth_lt_of_isProperAncestor hw.1
            have := B.rooting.depth_le_of_isAncestor hanc_p
            omega⟩
      · refine ⟨⟨B.rooting.isAncestor_trans hgu.1.1 (hpch ▸ B.rooting.isAncestor_parent),
          fun h => by
            have h1 := B.rooting.depth_lt_of_isProperAncestor hgu.1
            have h2 := B.rooting.depth_parent ch hchr
            rw [hpch, ← h] at h2; omega⟩,
          fun w hw hwne => by
            have hanc_p := B.rooting.isAncestor_parent_of_isProperAncestor ⟨hw.2, hwne⟩
            rw [hpch] at hanc_p
            by_cases hwu : w = u
            · exact hwu ▸ hust1
            · exact hgu.2 w ⟨hw.1, hanc_p⟩ hwu⟩
    have hS_start : S (B.bagPos t₁ ++ [true]) = true := by
      have hne_ch : B.children t₁ ≠ [] := by
        intro hemp
        unfold BTree.ValidPos at hpt1
        rw [← BTree.labelAt?_subtreeAt, B.subtreeAt_bagPos, B.buildBagTree_unfold] at hpt1
        simp [hemp, buildComb, BTree.labelAt?] at hpt1
      cases hch : B.children t₁ with
      | nil => exact absurd hch hne_ch
      | cons ch rest =>
        cases rest with
        | nil =>
          have hmem : ch ∈ B.children t₁ := by rw [hch]; simp
          have ⟨hchr, hpch⟩ := (B.children_mem_iff t₁ ch).mp hmem
          have hpos_ch : B.bagPos ch = B.bagPos t₁ ++ [true] := by
            rw [B.bagPos_step hchr, hpch, hch]; simp [combStep, idxOf]
          exact decide_eq_true (Or.inl ⟨ch, hchild_good t₁ ch (Or.inl rfl) hmem, hpos_ch.symm⟩)
        | cons ch₂ rest' =>
          refine decide_eq_true (Or.inr ⟨t₁, Or.inl rfl, 0, ?_, rfl⟩)
          simp [hch]
    have hS_cl : ∀ a b, B.tree.ValidPos a → B.tree.ValidPos b → S a = true →
        ((HasLabelPred B.tree (isGlueCode k lv le) a ∧ (b = a ++ [false] ∨ b = a ++ [true])) ∨
         (HasLabelPred B.tree (isBagInheritedCode k lv le c) a ∧ b = a ++ [true])) →
        S b = true := by
      intro a b _ hb hSa hstep
      rcases decide_eq_true_eq.mp hSa with ⟨s, hgs, rfl⟩ | ⟨u, hgu, r, hr, rfl⟩
      · rcases hstep with ⟨⟨x, hx, hgx⟩, _⟩ | ⟨⟨x, hx, hix⟩, rfl⟩
        · rw [B.labelAt?_bagPos] at hx; simp only [Option.some.injEq] at hx; subst hx; simp at hgx
        · rw [B.labelAt?_bagPos] at hx; simp only [Option.some.injEq] at hx; subst hx
          have hst1 : (B.bagState s c).1 = 1 := (isBagInheritedCode_codeBag c _).mp hix
          cases hch : B.children s with
          | nil =>
            exfalso
            unfold BTree.ValidPos at hb
            rw [← BTree.labelAt?_subtreeAt, B.subtreeAt_bagPos, B.buildBagTree_unfold] at hb
            simp [hch, buildComb, BTree.labelAt?] at hb
          | cons ch rest =>
            cases rest with
            | nil =>
              have hmem : ch ∈ B.children s := by rw [hch]; simp
              have ⟨hchr, hpch⟩ := (B.children_mem_iff s ch).mp hmem
              have hpos_ch : B.bagPos ch = B.bagPos s ++ [true] := by
                rw [B.bagPos_step hchr, hpch, hch]; simp [combStep, idxOf]
              exact decide_eq_true (Or.inl ⟨ch, hchild_good s ch (Or.inr ⟨hgs, hst1⟩) hmem, hpos_ch.symm⟩)
            | cons ch₂ rest' =>
              refine decide_eq_true (Or.inr ⟨s, Or.inr ⟨hgs, hst1⟩, 0, ?_, rfl⟩)
              simp [hch]
      · rcases hstep with ⟨_, rfl | rfl⟩ | ⟨⟨x, hx, hix⟩, _⟩
        · -- Left child of glue node `r` is `(B.children u)[r]`!
          have hr_lt : r < (B.children u).length := by omega
          set ch := (B.children u)[r]'hr_lt
          have hmem : ch ∈ B.children u := List.getElem_mem hr_lt
          have ⟨hchr, hpch⟩ := (B.children_mem_iff u ch).mp hmem
          have hpos_ch : B.bagPos ch = (B.bagPos u ++ true :: List.replicate r true) ++ [false] := by
            rw [B.bagPos_step hchr, hpch, idxOf_getElem (B.children_nodup u) hr_lt,
              combStep_eq_lt hr]
            simp [List.append_assoc]
          exact decide_eq_true (Or.inl ⟨ch, hchild_good u ch hgu hmem, hpos_ch.symm⟩)
        · -- Right child of glue node `r` is glue node `r + 1` or the last child `(B.children u)[len - 1]`!
          by_cases hr2 : r + 2 < (B.children u).length
          · refine decide_eq_true (Or.inr ⟨u, hgu, r + 1, by omega, ?_⟩)
            simp [List.append_assoc, List.replicate_succ']
          · have hreq : r + 1 = (B.children u).length - 1 := by omega
            have hlen_pos : 0 < (B.children u).length := by omega
            have hr_lt : (B.children u).length - 1 < (B.children u).length := by omega
            set ch := (B.children u)[(B.children u).length - 1]'hr_lt
            have hmem : ch ∈ B.children u := List.getElem_mem hr_lt
            have ⟨hchr, hpch⟩ := (B.children_mem_iff u ch).mp hmem
            have hpos_ch : B.bagPos ch = (B.bagPos u ++ true :: List.replicate r true) ++ [true] := by
              rw [B.bagPos_step hchr, hpch, idxOf_getElem (B.children_nodup u) hr_lt,
                combStep_eq_last hlen_pos, ← hreq]
              simp [List.append_assoc, List.replicate_succ']
            exact decide_eq_true (Or.inl ⟨ch, hchild_good u ch hgu hmem, hpos_ch.symm⟩)
        · -- A glue node cannot satisfy `isBagInheritedCode`!
          have hr_lt : r < (B.children u).length := by omega
          have hmem : (B.children u)[r]'hr_lt ∈ B.children u := List.getElem_mem hr_lt
          have hcs_len : ((B.children u).map fun s => B.buildBagTree (D.k - B.rooting.depth s) s).length =
              (B.children u).length := List.length_map _
          have hgl_a : B.tree.labelAt? (B.bagPos u ++ true :: List.replicate r true) =
              some (codeGlue k lv le) := by
            rw [← BTree.labelAt?_subtreeAt, B.subtreeAt_bagPos, B.buildBagTree_unfold]
            simp only [BTree.labelAt?]
            have hpre : List.replicate r true <+: combStep (B.children u).length r := by
              rw [combStep_eq_lt hr]; exact ⟨[false], rfl⟩
            have hlt_len : (List.replicate r true).length < (combStep (B.children u).length r).length := by
              rw [combStep_eq_lt hr]; simp
            exact buildComb_path_glue k lv le _ (by rw [hcs_len]; exact hr_lt) (List.replicate r true)
              (by rw [hcs_len]; exact hlt_len) (by rw [hcs_len]; exact hpre)
          rw [hgl_a] at hx; simp only [Option.some.injEq] at hx; subst hx
          simp [isBagInheritedCode, codeGlue] at hix
    have hSt2 := hall S hS_start hS_cl
    rcases decide_eq_true_eq.mp hSt2 with ⟨s, hgs, hs_eq⟩ | ⟨u, _, r, hr, hgl_eq⟩
    · have hst : s = t₂ := B.bagPos_inj hs_eq.symm
      subst hst
      obtain ⟨x, hx, hix⟩ := hlab2
      rw [B.labelAt?_bagPos] at hx; simp only [Option.some.injEq] at hx; subst hx
      have hst2 : (B.bagState s c).1 = 1 := (isBagInheritedCode_codeBag c _).mp hix
      refine ⟨hgs.1, fun w hw => ?_⟩
      by_cases hws : w = s
      · exact hws ▸ hst2
      · exact hgs.2 w hw hws
    · -- Impossible: `bagPos t₂` is a `.bag` node, not a `.glue` node!
      exfalso
      have hr_lt : r < (B.children u).length := by omega
      have hcs_len : ((B.children u).map fun s => B.buildBagTree (D.k - B.rooting.depth s) s).length =
          (B.children u).length := List.length_map _
      have hgl_a : B.tree.labelAt? (B.bagPos t₂) = some (codeGlue k lv le) := by
        rw [hgl_eq, ← BTree.labelAt?_subtreeAt, B.subtreeAt_bagPos, B.buildBagTree_unfold]
        simp only [BTree.labelAt?]
        have hpre : List.replicate r true <+: combStep (B.children u).length r := by
          rw [combStep_eq_lt hr]; exact ⟨[false], rfl⟩
        have hlt_len : (List.replicate r true).length < (combStep (B.children u).length r).length := by
          rw [combStep_eq_lt hr]; simp
        exact buildComb_path_glue k lv le _ (by rw [hcs_len]; exact hr_lt) (List.replicate r true)
          (by rw [hcs_len]; exact hlt_len) (by rw [hcs_len]; exact hpre)
      rw [B.labelAt?_bagPos] at hgl_a
      simp only [Option.some.injEq] at hgl_a
      have := congrArg (isGlueCode k lv le) hgl_a
      simp at this
  · -- (←): induct on `depth t₂ - depth t₁` using `hcomb_reach`!
    rintro ⟨hanc, hall⟩
    have hlt := B.rooting.depth_lt_of_isProperAncestor hanc
    have ht2_state : (B.bagState t₂ c).1 = 1 := hall t₂ ⟨hanc, B.rooting.isAncestor_refl t₂⟩
    have hlab2 : HasLabelPred B.tree (isBagInheritedCode k lv le c) (B.bagPos t₂) :=
      ⟨codeBag (B.bagState t₂), B.labelAt?_bagPos t₂, (isBagInheritedCode_codeBag c _).mpr ht2_state⟩
    have hpt1 : B.tree.ValidPos (B.bagPos t₁ ++ [true]) := by
      obtain ⟨m, hm⟩ : ∃ m, B.rooting.depth t₂ - B.rooting.depth t₁ = m + 1 :=
        ⟨B.rooting.depth t₂ - B.rooting.depth t₁ - 1, by omega⟩
      set ch := B.rooting.parent^[m] t₂
      have hch_d : B.rooting.depth ch = B.rooting.depth t₁ + 1 := by
        rw [B.rooting.depth_iterate_parent_eq (by omega)]; omega
      have hch_ne : ch ≠ B.rooting.root := fun hr => by
        rw [hr, B.rooting.depth_root] at hch_d; omega
      have hch_par : B.rooting.parent ch = t₁ := by
        have hit := B.rooting.iterate_parent_eq_of_isAncestor hanc.1
        rw [hm, Function.iterate_succ_apply'] at hit
        exact hit
      have hstep := B.bagPos_step hch_ne
      rw [hch_par] at hstep
      exact BTree.validPos_prefix (hstep ▸ BTree.validPos_of_labelAt?_eq_some (B.labelAt?_bagPos ch))
    refine ⟨⟨codeBag (B.bagState t₁), B.labelAt?_bagPos t₁, isBagCode_codeBag _⟩, hlab2, hpt1,
      fun S hS0 hScl => ?_⟩
    suffices ∀ m (u : Fin D.k), B.rooting.depth u - B.rooting.depth t₁ = m + 1 →
        B.rooting.IsProperAncestor t₁ u →
        (∀ s, B.rooting.IsStrictBetween t₁ s u → (B.bagState s c).1 = 1) →
        S (B.bagPos u) = true from
      this (B.rooting.depth t₂ - B.rooting.depth t₁ - 1) t₂ (by omega) hanc hall
    intro m
    induction m with
    | zero =>
      intro u hm hu _
      have hlt_u := B.rooting.depth_lt_of_isProperAncestor hu
      have hur : u ≠ B.rooting.root := fun h => by rw [h, B.rooting.depth_root] at hlt_u; omega
      have hpu : B.rooting.parent u = t₁ := by
        have hit := B.rooting.iterate_parent_eq_of_isAncestor hu.1
        rw [hm] at hit; simpa using hit
      have hmem : u ∈ B.children t₁ := (B.children_mem_iff t₁ u).mpr ⟨hur, hpu⟩
      exact hcomb_reach t₁ u hmem S hS0 fun a b ha hb hSa hga hdir =>
        hScl a b ha hb hSa (Or.inl ⟨hga, hdir⟩)
    | succ m ih =>
      intro u hm hu hall'
      have hlt_u := B.rooting.depth_lt_of_isProperAncestor hu
      have hur : u ≠ B.rooting.root := fun h => by rw [h, B.rooting.depth_root] at hlt_u; omega
      have hdp := B.rooting.depth_parent u hur
      set p := B.rooting.parent u
      have hanc_p : B.rooting.IsAncestor t₁ p := B.rooting.isAncestor_parent_of_isProperAncestor hu
      have hne_p : t₁ ≠ p := fun h => by subst h; omega
      have hSp : S (B.bagPos p) = true := ih p (by omega) ⟨hanc_p, hne_p⟩ fun s hs =>
        hall' s ⟨hs.1, B.rooting.isAncestor_trans hs.2 B.rooting.isAncestor_parent⟩
      have hp_st : (B.bagState p c).1 = 1 :=
        hall' p ⟨⟨hanc_p, hne_p⟩, B.rooting.isAncestor_parent⟩
      have hmem : u ∈ B.children p := (B.children_mem_iff p u).mpr ⟨hur, rfl⟩
      have hstep := B.bagPos_step hur
      have hvp_r : B.tree.ValidPos (B.bagPos p ++ [true]) :=
        BTree.validPos_prefix (hstep ▸ BTree.validPos_of_labelAt?_eq_some (B.labelAt?_bagPos u))
      have hSp_r : S (B.bagPos p ++ [true]) = true :=
        hScl (B.bagPos p) (B.bagPos p ++ [true])
          (BTree.validPos_of_labelAt?_eq_some (B.labelAt?_bagPos p)) hvp_r hSp
          (Or.inr ⟨⟨codeBag (B.bagState p), B.labelAt?_bagPos p,
            (isBagInheritedCode_codeBag c _).mpr hp_st⟩, rfl⟩)
      exact hcomb_reach p u hmem S hSp_r fun a b ha hb hSa hga hdir =>
        hScl a b ha hb hSa (Or.inl ⟨hga, hdir⟩)

/-- **Incidence equivalence**: graph incidence coincides with `TreeInc` on `B.tree`. -/
theorem treeInc_iff (v : Fin L.graph.n) (e : Fin L.graph.m) :
    ((L.graph.edge e).1 = v.1 ∨ (L.graph.edge e).2 = v.1) ↔
      TreeInc B.tree (B.vertPos v) (B.edgePos e) := by
  have hends := B.validL.1 _ (List.getElem_mem e.2)
  set u₁ : Fin L.graph.n := ⟨(L.graph.edge e).1, hends.1⟩
  set u₂ : Fin L.graph.n := ⟨(L.graph.edge e).2, hends.2⟩
  have hm_v : AttachItem.vert v ∈ B.attach (B.birth v) := (B.attach_vert_iff _ _).mpr rfl
  have hm_e : AttachItem.edge e ∈ B.attach (B.owner e) := (B.attach_edge_iff _ _).mpr rfl
  have hob_v : ∀ ph, ownerBagRel B.tree ph (B.vertPos v) ↔ ph = B.bagPos (B.birth v) :=
    fun ph => B.ownerBagRel_attach_iff ph (B.birth v) (idxOf_lt hm_v)
  have hob_e : ∀ ph, ownerBagRel B.tree ph (B.edgePos e) ↔ ph = B.bagPos (B.owner e) :=
    fun ph => B.ownerBagRel_attach_iff ph (B.owner e) (idxOf_lt hm_e)
  have hcol_v : ∀ c, HasLabelPred B.tree (isVertWithColor k lv le c) (B.vertPos v) ↔ B.col v = c := by
    intro c
    simp only [HasLabelPred, B.labelAt?_vertPos v, Option.some.injEq, exists_eq_left',
      itemCode, isVertWithColor_codeVert]
  have hcol_e : ∀ c, HasLabelPred B.tree (isEdgeWithColor k lv le c) (B.edgePos e) ↔
      B.col u₁ = c ∨ B.col u₂ = c := by
    intro c
    simp only [HasLabelPred, B.labelAt?_edgePos e, Option.some.injEq, exists_eq_left',
      itemCode, isEdgeWithColor_codeEdge]
    rfl
  unfold TreeInc
  constructor
  · intro hinc
    refine ⟨B.col v, (hcol_v _).mpr rfl, (hcol_e _).mpr ?_,
      B.bagPos (B.birth v), B.bagPos (B.owner e),
      BTree.validPos_of_labelAt?_eq_some (B.labelAt?_bagPos _),
      BTree.validPos_of_labelAt?_eq_some (B.labelAt?_bagPos _),
      (hob_v _).mpr rfl, (hob_e _).mpr rfl, ?_⟩
    · rcases hinc with h1 | h2
      · left; exact congrArg B.col (Fin.ext h1)
      · right; exact congrArg B.col (Fin.ext h2)
    · have hv_own : v.1 ∈ D.bag (B.owner e) := by
        rcases hinc with h1 | h2
        · exact h1 ▸ (B.owner_mem e).1
        · exact h2 ▸ (B.owner_mem e).2
      rcases (B.mem_bag_iff_alive v (B.owner e)).mp hv_own with heq | halive
      · exact Or.inl (congrArg B.bagPos heq.symm)
      · exact Or.inr ((B.bagAliveRel_bagPos_iff (B.col v) (B.birth v) (B.owner e)).mpr halive)
  · rintro ⟨c, hcv, hce, ph₁, ph₂, _, _, hob1, hob2, hrel⟩
    have hc : B.col v = c := (hcol_v c).mp hcv
    subst hc
    have hce' : B.col u₁ = B.col v ∨ B.col u₂ = B.col v := (hcol_e (B.col v)).mp hce
    have hp1 : ph₁ = B.bagPos (B.birth v) := (hob_v ph₁).mp hob1
    have hp2 : ph₂ = B.bagPos (B.owner e) := (hob_e ph₂).mp hob2
    subst hp1 hp2
    have hv_own : v.1 ∈ D.bag (B.owner e) := by
      rw [B.mem_bag_iff_alive]
      rcases hrel with heq | halive
      · exact Or.inl (B.bagPos_inj heq).symm
      · exact Or.inr ((B.bagAliveRel_bagPos_iff (B.col v) (B.birth v) (B.owner e)).mp halive)
    rcases hce' with h1 | h2
    · left
      exact congrArg Fin.val (B.col_inj (B.owner e) u₁ v (B.owner_mem e).1 hv_own h1)
    · right
      exact congrArg Fin.val (B.col_inj (B.owner e) u₂ v (B.owner_mem e).2 hv_own h2)

/-- Build a `ValidTreeEncoding L lv le k` from any `BagEncoding L D lv le k`. -/
def toValidTreeEncoding : ValidTreeEncoding L lv le k where
  tree := B.tree
  vertPos := B.vertPos
  edgePos := B.edgePos
  vertPos_inj := B.vertPos_inj
  edgePos_inj := B.edgePos_inj
  vert_label v := by
    have hv : v.1 < L.vLabel.length := by rw [B.validL.2.1]; exact v.2
    have hl : L.vLabel[v.1]'hv < lv := B.validL.2.2.2.1 _ (List.getElem_mem hv)
    exact ⟨B.col v, hv, hl, B.labelAt?_vertPos v⟩
  vert_surj p a hlab hva := by
    rcases B.tree_validPos_classify (BTree.validPos_of_labelAt?_eq_some hlab) with
      ⟨t, rfl⟩ | hglue | ⟨t, i, hi, rfl⟩
    · rw [B.labelAt?_bagPos] at hlab; simp only [Option.some.injEq] at hlab; subst hlab; simp at hva
    · rw [hglue] at hlab; simp only [Option.some.injEq] at hlab; subst hlab; simp at hva
    · rw [← BTree.labelAt?_subtreeAt, B.subtreeAt_bagPos, B.buildBagTree_unfold] at hlab
      simp only [BTree.labelAt?, B.attachChain_labelAt?_replicate _ hi, Option.some.injEq] at hlab
      subst hlab
      cases hitem : (B.attach t)[i]'hi with
      | vert v =>
        have hmem : AttachItem.vert v ∈ B.attach t := hitem ▸ List.getElem_mem hi
        have hbt : B.birth v = t := (B.attach_vert_iff t v).mp hmem
        refine ⟨v, ?_⟩
        unfold vertPos
        subst hbt
        rw [← hitem, idxOf_getElem (B.attach_nodup (B.birth v)) hi]
      | edge e => simp [itemCode, hitem] at hva
  edge_label e := by
    have he : e.1 < L.eLabel.length := by rw [B.validL.2.2.1]; exact e.2
    have hl : L.eLabel[e.1]'he < le := B.validL.2.2.2.2 _ (List.getElem_mem he)
    have hends := B.validL.1 _ (List.getElem_mem e.2)
    exact ⟨B.col ⟨(L.graph.edge e).1, hends.1⟩, B.col ⟨(L.graph.edge e).2, hends.2⟩,
      he, hl, B.labelAt?_edgePos e⟩
  edge_surj p a hlab hea := by
    rcases B.tree_validPos_classify (BTree.validPos_of_labelAt?_eq_some hlab) with
      ⟨t, rfl⟩ | hglue | ⟨t, i, hi, rfl⟩
    · rw [B.labelAt?_bagPos] at hlab; simp only [Option.some.injEq] at hlab; subst hlab; simp at hea
    · rw [hglue] at hlab; simp only [Option.some.injEq] at hlab; subst hlab; simp at hea
    · rw [← BTree.labelAt?_subtreeAt, B.subtreeAt_bagPos, B.buildBagTree_unfold] at hlab
      simp only [BTree.labelAt?, B.attachChain_labelAt?_replicate _ hi, Option.some.injEq] at hlab
      subst hlab
      cases hitem : (B.attach t)[i]'hi with
      | vert v => simp [itemCode, hitem] at hea
      | edge e =>
        have hmem : AttachItem.edge e ∈ B.attach t := hitem ▸ List.getElem_mem hi
        have hot : B.owner e = t := (B.attach_edge_iff t e).mp hmem
        refine ⟨e, ?_⟩
        unfold edgePos
        subst hot
        rw [← hitem, idxOf_getElem (B.attach_nodup (B.owner e)) hi]
  inc_iff := B.treeInc_iff

end BagEncoding

/-! ## Array-based binary tree bridge (for the Word-RAM program) -/

/-- `IsArrayTreeOf σ N tLabel tLeft tRight t` says that arrays `tLabel`, `tLeft`, `tRight` of
length `N` (with sentinel `N` for empty child and root `0`) represent the binary tree
`t : BTree (Fin σ)` via a bijection `pos : Fin N → Pos` onto valid positions of `t`. -/
structure IsArrayTreeOf (σ N : ℕ) (tLabel tLeft tRight : List ℕ) (t : BTree (Fin σ)) where
  pos_N : 0 < N
  len_label : tLabel.length = N
  len_left : tLeft.length = N
  len_right : tRight.length = N
  pos : Fin N → Pos
  pos_root : pos ⟨0, pos_N⟩ = []
  pos_inj : Function.Injective pos
  pos_valid : ∀ u : Fin N, t.ValidPos (pos u)
  pos_surj : ∀ p, t.ValidPos p → ∃ u : Fin N, pos u = p
  label_eq : ∀ u : Fin N, ∃ h : tLabel[u.1]'(len_label ▸ u.2) < σ,
    t.labelAt? (pos u) = some ⟨tLabel[u.1]'(len_label ▸ u.2), h⟩
  left_le : ∀ u : Fin N, tLeft[u.1]'(len_left ▸ u.2) ≤ N
  right_le : ∀ u : Fin N, tRight[u.1]'(len_right ▸ u.2) ≤ N
  left_iff : ∀ u : Fin N,
    tLeft[u.1]'(len_left ▸ u.2) < N ↔ t.ValidPos (pos u ++ [false])
  left_pos : ∀ (u : Fin N) (hl : tLeft[u.1]'(len_left ▸ u.2) < N),
    pos ⟨tLeft[u.1]'(len_left ▸ u.2), hl⟩ = pos u ++ [false]
  right_iff : ∀ u : Fin N,
    tRight[u.1]'(len_right ▸ u.2) < N ↔ t.ValidPos (pos u ++ [true])
  right_pos : ∀ (u : Fin N) (hr : tRight[u.1]'(len_right ▸ u.2) < N),
    pos ⟨tRight[u.1]'(len_right ▸ u.2), hr⟩ = pos u ++ [true]

end MinorDecomp.Mso
