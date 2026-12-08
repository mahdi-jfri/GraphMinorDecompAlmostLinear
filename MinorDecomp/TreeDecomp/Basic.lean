module

public import MinorDecomp.Statement.Graph
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import MinorDecomp.Wram.FastArithHook

/-!
# Basic properties of tree decompositions and tree gluing

This file provides foundational definitions and lemmas for working with `TreeDecomp`
(`MinorDecomp/Statement/Graph.lean`):

* `TreeDecomp.empty`: the single-bag decomposition of the empty graph (Section 4: "For the empty
  graph use a single empty bag").
* `TreeDecomp.IsTreeDecompositionOn V E D`: a tree decomposition of a subgraph with vertex set
  `V : Finset ℕ` and edge list `E : List (ℕ × ℕ)`, allowing non-contiguous vertex labels within a
  host graph. When `V = Finset.range G.n` and `E = G.edges`, this is equivalent to
  `D.IsTreeDecomposition G`.
* `TreeDecomp.attachOne D₁ D₂ u v`: glues two tree decompositions along a single tree edge between
  node `u` of `D₁` and node `v` of `D₂`, together with the proof that the resulting graph is a
  tree.
-/

@[expose] public section

namespace MinorDecomp

namespace TreeDecomp

/-- The single empty-bag tree decomposition, used for the empty graph (Section 4). -/
def empty : TreeDecomp where
  bags := [[]]
  treeEdges := []

@[simp] lemma empty_k : empty.k = 1 := rfl

@[simp] lemma empty_bag (t : ℕ) : empty.bag t = ∅ := by
  unfold empty bag
  cases t <;> simp

/-- `TreeDecomp.empty` is a valid tree decomposition of any graph with `0` vertices and no edges. -/
lemma empty_isTreeDecomposition {G : Graph} (hn : G.n = 0) (he : G.edges = []) :
    empty.IsTreeDecomposition G := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e h; simp [empty] at h
  · simp [empty]
  · have : Nonempty (Fin empty.k) := ⟨⟨0, by decide⟩⟩
    have : Subsingleton (Fin empty.k) :=
      ⟨fun a b => Fin.ext (by have ha : a.1 < 1 := a.2; have hb : b.1 < 1 := b.2; omega)⟩
    exact SimpleGraph.IsTree.of_subsingleton
  · intro _; rfl
  · intro t v hv; simp at hv
  · intro v hv; omega
  · intro e h; simp [he] at h
  · intro v hv; omega

/-- A valid tree decomposition has at least one node. -/
lemma k_pos_of_isTree {D : TreeDecomp} (hT : D.tree.IsTree) : 0 < D.k := by
  have : Nonempty (Fin D.k) := hT.connected.nonempty
  exact Fin.pos (Classical.arbitrary (Fin D.k))

/-- Edges of `G` whose both ends belong to `V`. -/
def edgesIn (G : Graph) (V : Finset ℕ) : List (ℕ × ℕ) :=
  G.edges.filter fun e => decide (e.1 ∈ V ∧ e.2 ∈ V)

@[simp] lemma mem_edgesIn {G : Graph} {V : Finset ℕ} {e : ℕ × ℕ} :
    e ∈ edgesIn G V ↔ e ∈ G.edges ∧ e.1 ∈ V ∧ e.2 ∈ V := by
  simp [edgesIn]

/-- `D` is a tree decomposition of the graph with vertex set `V` and edge list `E`, without
requiring `D.k = 1` when `V = ∅`. Used as an intermediate invariant when gluing decompositions. -/
def IsTreeDecompositionOnRaw (V : Finset ℕ) (E : List (ℕ × ℕ)) (D : TreeDecomp) : Prop :=
  (∀ e ∈ D.treeEdges, e.1 < D.k ∧ e.2 < D.k ∧ e.1 ≠ e.2) ∧
  (D.treeEdges.map fun e => s(e.1, e.2)).Nodup ∧
  D.tree.IsTree ∧
  (∀ t : Fin D.k, ∀ v ∈ D.bag t, v ∈ V) ∧
  (∀ v ∈ V, ∃ t : Fin D.k, v ∈ D.bag t) ∧
  (∀ e ∈ E, ∃ t : Fin D.k, e.1 ∈ D.bag t ∧ e.2 ∈ D.bag t) ∧
  ∀ v ∈ V, (D.tree.induce {t : Fin D.k | v ∈ D.bag t}).Connected

/-- `D` is a tree decomposition of the graph with vertex set `V` and edge list `E`, using a single
empty bag when `V = ∅` (Section 4). -/
def IsTreeDecompositionOn (V : Finset ℕ) (E : List (ℕ × ℕ)) (D : TreeDecomp) : Prop :=
  D.IsTreeDecompositionOnRaw V E ∧ (V = ∅ → D.k = 1)

lemma empty_isTreeDecompositionOn {E : List (ℕ × ℕ)} (hE : E = []) :
    empty.IsTreeDecompositionOn ∅ E := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun _ => rfl⟩
  · intro e h; simp [empty] at h
  · simp [empty]
  · have : Nonempty (Fin empty.k) := ⟨⟨0, by decide⟩⟩
    have : Subsingleton (Fin empty.k) :=
      ⟨fun a b => Fin.ext (by have ha : a.1 < 1 := a.2; have hb : b.1 < 1 := b.2; omega)⟩
    exact SimpleGraph.IsTree.of_subsingleton
  · intro t v hv; simp at hv
  · intro v hv; simp at hv
  · intro e h; simp [hE] at h
  · intro v hv; simp at hv

/-- On `V = Finset.range G.n` and `E = G.edges`, `IsTreeDecompositionOn` is equivalent to
`IsTreeDecomposition`. -/
lemma isTreeDecompositionOn_iff_isTreeDecomposition {G : Graph} {D : TreeDecomp} :
    D.IsTreeDecompositionOn (Finset.range G.n) G.edges ↔ D.IsTreeDecomposition G := by
  unfold IsTreeDecompositionOn IsTreeDecompositionOnRaw IsTreeDecomposition
  constructor
  · rintro ⟨⟨h1, h2, h3, h5, h6, h7, h8⟩, h4⟩
    refine ⟨h1, h2, h3, ?_, ?_, ?_, h7, ?_⟩
    · intro hn; exact h4 (by simp [hn])
    · intro t v hv; exact Finset.mem_range.mp (h5 t v hv)
    · intro v hv; exact h6 v (Finset.mem_range.mpr hv)
    · intro v hv; exact h8 v (Finset.mem_range.mpr hv)
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    refine ⟨⟨h1, h2, h3, ?_, ?_, h7, ?_⟩, ?_⟩
    · intro t v hv; exact Finset.mem_range.mpr (h5 t v hv)
    · intro v hv; exact h6 v (Finset.mem_range.mp hv)
    · intro v hv; exact h8 v (Finset.mem_range.mp hv)
    · intro hV
      apply h4
      by_contra hn
      have h0 : 0 ∈ Finset.range G.n := Finset.mem_range.mpr (Nat.pos_of_ne_zero hn)
      rw [hV] at h0
      simp at h0

/-- Glue two tree decompositions `D₁` and `D₂` by joining node `u` of `D₁` to node `v` of `D₂`
with a single tree edge. Nodes of `D₁` keep indices `0, …, D₁.k - 1`, and nodes of `D₂` are
shifted by `D₁.k`. -/
def attachOne (D₁ D₂ : TreeDecomp) (u v : ℕ) : TreeDecomp where
  bags := D₁.bags ++ D₂.bags
  treeEdges :=
    D₁.treeEdges ++
    (D₂.treeEdges.map fun e => (e.1 + D₁.k, e.2 + D₁.k)) ++
    [(u, v + D₁.k)]

@[simp] lemma attachOne_k (D₁ D₂ : TreeDecomp) (u v : ℕ) :
    (attachOne D₁ D₂ u v).k = D₁.k + D₂.k := by
  simp [attachOne, k]

lemma attachOne_bag_left (D₁ D₂ : TreeDecomp) (u v : ℕ) {t : ℕ} (ht : t < D₁.k) :
    (attachOne D₁ D₂ u v).bag t = D₁.bag t := by
  simp only [attachOne, bag, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by simpa [k] using ht)]

lemma attachOne_bag_right (D₁ D₂ : TreeDecomp) (u v : ℕ) {t : ℕ} (ht : D₁.k ≤ t) :
    (attachOne D₁ D₂ u v).bag t = D₂.bag (t - D₁.k) := by
  simp only [attachOne, bag, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simpa [k] using ht)]
  rfl

/-- Inclusion of `Fin D₁.k` into `Fin (attachOne D₁ D₂ u v).k`. -/
def attachLeft (D₁ D₂ : TreeDecomp) (u v : ℕ) (t : Fin D₁.k) : Fin (attachOne D₁ D₂ u v).k :=
  ⟨t.1, by rw [attachOne_k]; omega⟩

/-- Shifted inclusion of `Fin D₂.k` into `Fin (attachOne D₁ D₂ u v).k`. -/
def attachRight (D₁ D₂ : TreeDecomp) (u v : ℕ) (t : Fin D₂.k) : Fin (attachOne D₁ D₂ u v).k :=
  ⟨t.1 + D₁.k, by rw [attachOne_k]; omega⟩

@[simp] lemma attachLeft_val (D₁ D₂ : TreeDecomp) (u v : ℕ) (t : Fin D₁.k) :
    (attachLeft D₁ D₂ u v t).1 = t.1 := rfl

@[simp] lemma attachRight_val (D₁ D₂ : TreeDecomp) (u v : ℕ) (t : Fin D₂.k) :
    (attachRight D₁ D₂ u v t).1 = t.1 + D₁.k := rfl

lemma attachOne_adj_left {D₁ D₂ : TreeDecomp} {u v : ℕ} {s t : Fin D₁.k}
    (h : D₁.tree.Adj s t) :
    (attachOne D₁ D₂ u v).tree.Adj (attachLeft D₁ D₂ u v s) (attachLeft D₁ D₂ u v t) := by
  rcases h with ⟨hne, e, he, hj⟩
  refine ⟨fun hEq => hne (Fin.ext (by simpa using congrArg Fin.val hEq)), e, ?_, hj⟩
  simp [attachOne, he]

lemma attachOne_adj_right {D₁ D₂ : TreeDecomp} {u v : ℕ} {s t : Fin D₂.k}
    (h : D₂.tree.Adj s t) :
    (attachOne D₁ D₂ u v).tree.Adj (attachRight D₁ D₂ u v s) (attachRight D₁ D₂ u v t) := by
  rcases h with ⟨hne, e, he, hj⟩
  refine ⟨fun hEq => hne (Fin.ext (by
    have := congrArg Fin.val hEq; simp at this; omega)), (e.1 + D₁.k, e.2 + D₁.k), ?_, ?_⟩
  · simp only [attachOne, List.mem_append, List.mem_map]
    exact Or.inl (Or.inr ⟨e, he, rfl⟩)
  · rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; simp [h1, h2]
    · right; simp [h1, h2]

lemma attachOne_adj_join {D₁ D₂ : TreeDecomp} (u : Fin D₁.k) (v : Fin D₂.k) :
    (attachOne D₁ D₂ u.1 v.1).tree.Adj
      (attachLeft D₁ D₂ u.1 v.1 u) (attachRight D₁ D₂ u.1 v.1 v) := by
  refine ⟨fun hEq => ?_, (u.1, v.1 + D₁.k), ?_, Or.inl ⟨rfl, rfl⟩⟩
  · have := congrArg Fin.val hEq; simp at this; omega
  · simp [attachOne]

lemma attachOne_sub_lt {D₁ D₂ : TreeDecomp} {u v : ℕ}
    (x : Fin (attachOne D₁ D₂ u v).k) (hx : D₁.k ≤ x.1) : x.1 - D₁.k < D₂.k := by
  have hlt : x.1 < D₁.k + D₂.k := (attachOne_k D₁ D₂ u v) ▸ x.2
  omega

lemma attachOne_adj_iff {D₁ D₂ : TreeDecomp}
    (he₁ : ∀ e ∈ D₁.treeEdges, e.1 < D₁.k ∧ e.2 < D₁.k ∧ e.1 ≠ e.2)
    (he₂ : ∀ e ∈ D₂.treeEdges, e.1 < D₂.k ∧ e.2 < D₂.k ∧ e.1 ≠ e.2)
    (u : Fin D₁.k) (v : Fin D₂.k) (x y : Fin (attachOne D₁ D₂ u.1 v.1).k) :
    (attachOne D₁ D₂ u.1 v.1).tree.Adj x y ↔
      (∃ hx : x.1 < D₁.k, ∃ hy : y.1 < D₁.k, D₁.tree.Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩) ∨
      (∃ hx : D₁.k ≤ x.1, ∃ hy : D₁.k ≤ y.1,
        D₂.tree.Adj ⟨x.1 - D₁.k, attachOne_sub_lt x hx⟩
                    ⟨y.1 - D₁.k, attachOne_sub_lt y hy⟩) ∨
      (x.1 = u.1 ∧ y.1 = v.1 + D₁.k) ∨ (x.1 = v.1 + D₁.k ∧ y.1 = u.1) := by
  constructor
  · rintro ⟨hne, e, he, hj⟩
    simp only [attachOne, List.mem_append, List.mem_map, List.mem_singleton] at he
    rcases he with (he | ⟨e', he', rfl⟩) | rfl
    · obtain ⟨h1, h2, _⟩ := he₁ e he
      rcases hj with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · exact Or.inl ⟨h1' ▸ h1, h2' ▸ h2,
          fun hEq => hne (Fin.ext (congrArg (·.1) hEq)), e, he, Or.inl ⟨h1', h2'⟩⟩
      · exact Or.inl ⟨h2' ▸ h2, h1' ▸ h1,
          fun hEq => hne (Fin.ext (congrArg (·.1) hEq)), e, he, Or.inr ⟨h1', h2'⟩⟩
    · obtain ⟨h1, h2, _⟩ := he₂ e' he'
      rcases hj with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · refine Or.inr (Or.inl ⟨by omega, by omega, ?_, e', he', ?_⟩)
        · intro hEq; apply hne; apply Fin.ext; have := congrArg Fin.val hEq; dsimp at this; omega
        · left; constructor <;> dsimp <;> omega
      · refine Or.inr (Or.inl ⟨by omega, by omega, ?_, e', he', ?_⟩)
        · intro hEq; apply hne; apply Fin.ext; have := congrArg Fin.val hEq; dsimp at this; omega
        · right; constructor <;> dsimp <;> omega
    · rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr (Or.inr (Or.inl ⟨h1.symm, h2.symm⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h2.symm, h1.symm⟩))
  · rintro (⟨hx, hy, h⟩ | ⟨hx, hy, h⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩)
    · convert attachOne_adj_left (D₂ := D₂) (u := u.1) (v := v.1) h using 1 <;>
        (apply Fin.ext; rfl)
    · convert attachOne_adj_right (D₁ := D₁) (u := u.1) (v := v.1) h using 1 <;>
        (apply Fin.ext; dsimp; omega)
    · have := attachOne_adj_join u v
      convert this using 1 <;> (apply Fin.ext; simp [hx, hy])
    · have := (attachOne_adj_join u v).symm
      convert this using 1 <;> (apply Fin.ext; simp [hx, hy])

lemma attachOne_treeEdges_valid {D₁ D₂ : TreeDecomp}
    (he₁ : ∀ e ∈ D₁.treeEdges, e.1 < D₁.k ∧ e.2 < D₁.k ∧ e.1 ≠ e.2)
    (he₂ : ∀ e ∈ D₂.treeEdges, e.1 < D₂.k ∧ e.2 < D₂.k ∧ e.1 ≠ e.2)
    (u : Fin D₁.k) (v : Fin D₂.k) :
    ∀ e ∈ (attachOne D₁ D₂ u.1 v.1).treeEdges,
      e.1 < (attachOne D₁ D₂ u.1 v.1).k ∧ e.2 < (attachOne D₁ D₂ u.1 v.1).k ∧ e.1 ≠ e.2 := by
  intro e he
  rw [attachOne_k]
  simp only [attachOne, List.mem_append, List.mem_map, List.mem_singleton] at he
  rcases he with (he | ⟨e', he', rfl⟩) | rfl
  · obtain ⟨h1, h2, h3⟩ := he₁ e he; exact ⟨by omega, by omega, h3⟩
  · obtain ⟨h1, h2, h3⟩ := he₂ e' he'; dsimp; exact ⟨by omega, by omega, by omega⟩
  · exact ⟨by omega, by omega, by omega⟩

lemma attachOne_treeEdges_nodup {D₁ D₂ : TreeDecomp}
    (he₁ : ∀ e ∈ D₁.treeEdges, e.1 < D₁.k ∧ e.2 < D₁.k ∧ e.1 ≠ e.2)
    (he₂ : ∀ e ∈ D₂.treeEdges, e.1 < D₂.k ∧ e.2 < D₂.k ∧ e.1 ≠ e.2)
    (hnd₁ : (D₁.treeEdges.map fun e => s(e.1, e.2)).Nodup)
    (hnd₂ : (D₂.treeEdges.map fun e => s(e.1, e.2)).Nodup)
    (u : Fin D₁.k) (v : Fin D₂.k) :
    ((attachOne D₁ D₂ u.1 v.1).treeEdges.map fun e => s(e.1, e.2)).Nodup := by
  simp only [attachOne, List.map_append, List.map_map, List.map_cons, List.map_nil]
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨hnd₁, ?_, ?_⟩, List.nodup_singleton _, ?_⟩
  · have hmap : (D₂.treeEdges.map ((fun e : ℕ × ℕ => s(e.1, e.2)) ∘
        (fun e : ℕ × ℕ => (e.1 + D₁.k, e.2 + D₁.k)))) =
        (D₂.treeEdges.map fun e => s(e.1, e.2)).map (Sym2.map (· + D₁.k)) := by
      simp [List.map_map, Function.comp_def]
    rw [hmap]
    exact hnd₂.map (Sym2.map.injective (fun _ _ h => by omega))
  · intro a ha b hb hEq
    subst hEq
    simp only [List.mem_map, Function.comp_apply] at ha hb
    rcases ha with ⟨e₁, he₁', rfl⟩
    rcases hb with ⟨e₂, he₂', hEq⟩
    obtain ⟨h1, _, _⟩ := he₁ e₁ he₁'
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  · intro a ha b hb hEq
    subst hEq
    simp only [List.mem_singleton] at hb
    subst hb
    simp only [List.mem_append, List.mem_map, Function.comp_apply] at ha
    rcases ha with ⟨e₁, he₁', hEq⟩ | ⟨e₂, he₂', hEq⟩
    · obtain ⟨h1, h2, _⟩ := he₁ e₁ he₁'
      rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨_, h⟩ | ⟨h, _⟩ <;> omega
    · obtain ⟨h1, h2, _⟩ := he₂ e₂ he₂'
      rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨h, _⟩ | ⟨_, h⟩ <;> omega

private lemma mem_edges_of_side_ne {V : Type*} {G : SimpleGraph V}
    (side : V → Bool) (eStar : Sym2 V)
    (hcross : ∀ {x y}, G.Adj x y → side x ≠ side y → s(x, y) = eStar)
    {a b : V} (p : G.Walk a b) (hne : side a ≠ side b) :
    eStar ∈ p.edges := by
  induction p with
  | nil => exact absurd rfl hne
  | @cons a x b h q ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons]
    by_cases hs : side a = side x
    · exact Or.inr (ih (hs ▸ hne))
    · exact Or.inl (hcross h hs).symm

private lemma two_le_count_edges_of_mem {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (side : V → Bool) (eStar : Sym2 V)
    (hcross : ∀ {x y}, G.Adj x y → side x ≠ side y → s(x, y) = eStar)
    (hflip : ∀ {x y}, s(x, y) = eStar → side x ≠ side y)
    {a b : V} (p : G.Walk a b) (heq : side a = side b) (hmem : eStar ∈ p.edges) :
    2 ≤ p.edges.count eStar := by
  induction p with
  | nil => simp at hmem
  | @cons a x b h q ih =>
    simp only [SimpleGraph.Walk.edges_cons] at hmem ⊢
    by_cases hax : s(a, x) = eStar
    · have hsax : side a ≠ side x := hflip hax
      have hsxb : side x ≠ side b := fun h' => hsax (heq.trans h'.symm)
      have hmem' : eStar ∈ q.edges := mem_edges_of_side_ne side eStar hcross q hsxb
      have hpos : 1 ≤ q.edges.count eStar := List.count_pos_iff.mpr hmem'
      rw [List.count_cons]; simp [hax]; omega
    · have hsax : side a = side x := by
        by_contra hne
        exact hax (hcross h hne)
      have hmem' : eStar ∈ q.edges := by
        simp only [List.mem_cons] at hmem
        exact hmem.resolve_left (Ne.symm hax)
      have hle := ih (hsax.symm.trans heq) hmem'
      rw [List.count_cons]; simp [hax]; exact hle

/-- Lifting a walk of `attachOne D₁ D₂ u v` that stays in the left side (`< D₁.k`) back to `D₁`. -/
private def liftWalkLeft {D₁ D₂ : TreeDecomp}
    (he₁ : ∀ e ∈ D₁.treeEdges, e.1 < D₁.k ∧ e.2 < D₁.k ∧ e.1 ≠ e.2)
    (he₂ : ∀ e ∈ D₂.treeEdges, e.1 < D₂.k ∧ e.2 < D₂.k ∧ e.1 ≠ e.2)
    (u : Fin D₁.k) (v : Fin D₂.k)
    {a b : Fin (attachOne D₁ D₂ u.1 v.1).k} :
    (p : (attachOne D₁ D₂ u.1 v.1).tree.Walk a b) →
    (hp : ∀ x ∈ p.support, x.1 < D₁.k) →
    D₁.tree.Walk ⟨a.1, hp a p.start_mem_support⟩ ⟨b.1, hp b p.end_mem_support⟩
  | .nil, _ => .nil
  | .cons (v := x) h q, hp =>
    have ha : a.1 < D₁.k := hp a (by simp)
    have hx : x.1 < D₁.k := hp x (by simp)
    have hadj : D₁.tree.Adj ⟨a.1, ha⟩ ⟨x.1, hx⟩ := by
      rw [attachOne_adj_iff he₁ he₂ u v] at h
      rcases h with ⟨_, _, h'⟩ | ⟨hge, _, _⟩ | ⟨_, hge⟩ | ⟨hge, _⟩
      · exact h'
      · omega
      · omega
      · omega
    .cons hadj (liftWalkLeft he₁ he₂ u v q fun z hz => hp z (by simp [hz]))

private lemma liftWalkLeft_support {D₁ D₂ : TreeDecomp}
    (he₁ : ∀ e ∈ D₁.treeEdges, e.1 < D₁.k ∧ e.2 < D₁.k ∧ e.1 ≠ e.2)
    (he₂ : ∀ e ∈ D₂.treeEdges, e.1 < D₂.k ∧ e.2 < D₂.k ∧ e.1 ≠ e.2)
    (u : Fin D₁.k) (v : Fin D₂.k)
    {a b : Fin (attachOne D₁ D₂ u.1 v.1).k}
    (p : (attachOne D₁ D₂ u.1 v.1).tree.Walk a b)
    (hp : ∀ x ∈ p.support, x.1 < D₁.k) :
    (liftWalkLeft he₁ he₂ u v p hp).support.map (attachLeft D₁ D₂ u.1 v.1) = p.support := by
  induction p with
  | nil =>
    simp [liftWalkLeft, attachLeft]
  | cons h q ih =>
    simp only [liftWalkLeft, SimpleGraph.Walk.support_cons, List.map_cons]
    congr 1
    exact ih (fun z hz => hp z (by simp [hz]))

private lemma liftWalkLeft_edges {D₁ D₂ : TreeDecomp}
    (he₁ : ∀ e ∈ D₁.treeEdges, e.1 < D₁.k ∧ e.2 < D₁.k ∧ e.1 ≠ e.2)
    (he₂ : ∀ e ∈ D₂.treeEdges, e.1 < D₂.k ∧ e.2 < D₂.k ∧ e.1 ≠ e.2)
    (u : Fin D₁.k) (v : Fin D₂.k)
    {a b : Fin (attachOne D₁ D₂ u.1 v.1).k}
    (p : (attachOne D₁ D₂ u.1 v.1).tree.Walk a b)
    (hp : ∀ x ∈ p.support, x.1 < D₁.k) :
    (liftWalkLeft he₁ he₂ u v p hp).edges.map (Sym2.map (attachLeft D₁ D₂ u.1 v.1)) = p.edges := by
  induction p with
  | nil => rfl
  | cons h q ih =>
    simp only [liftWalkLeft, SimpleGraph.Walk.edges_cons, List.map_cons]
    congr 1
    exact ih (fun z hz => hp z (by simp [hz]))

/-- Lifting a walk of `attachOne D₁ D₂ u v` that stays in the right side (`≥ D₁.k`) back to `D₂`. -/
private def liftWalkRight {D₁ D₂ : TreeDecomp}
    (he₁ : ∀ e ∈ D₁.treeEdges, e.1 < D₁.k ∧ e.2 < D₁.k ∧ e.1 ≠ e.2)
    (he₂ : ∀ e ∈ D₂.treeEdges, e.1 < D₂.k ∧ e.2 < D₂.k ∧ e.1 ≠ e.2)
    (u : Fin D₁.k) (v : Fin D₂.k)
    {a b : Fin (attachOne D₁ D₂ u.1 v.1).k} :
    (p : (attachOne D₁ D₂ u.1 v.1).tree.Walk a b) →
    (hp : ∀ x ∈ p.support, D₁.k ≤ x.1) →
    D₂.tree.Walk
      ⟨a.1 - D₁.k, attachOne_sub_lt a (hp a p.start_mem_support)⟩
      ⟨b.1 - D₁.k, attachOne_sub_lt b (hp b p.end_mem_support)⟩
  | .nil, _ => .nil
  | .cons (v := x) h q, hp =>
    have ha : D₁.k ≤ a.1 := hp a (by simp)
    have hx : D₁.k ≤ x.1 := hp x (by simp)
    have hadj : D₂.tree.Adj
        ⟨a.1 - D₁.k, attachOne_sub_lt a ha⟩
        ⟨x.1 - D₁.k, attachOne_sub_lt x hx⟩ := by
      rw [attachOne_adj_iff he₁ he₂ u v] at h
      rcases h with ⟨hlt, _, _⟩ | ⟨_, _, h'⟩ | ⟨hlt, _⟩ | ⟨_, hlt⟩
      · omega
      · exact h'
      · omega
      · omega
    .cons hadj (liftWalkRight he₁ he₂ u v q fun z hz => hp z (by simp [hz]))

private lemma liftWalkRight_support {D₁ D₂ : TreeDecomp}
    (he₁ : ∀ e ∈ D₁.treeEdges, e.1 < D₁.k ∧ e.2 < D₁.k ∧ e.1 ≠ e.2)
    (he₂ : ∀ e ∈ D₂.treeEdges, e.1 < D₂.k ∧ e.2 < D₂.k ∧ e.1 ≠ e.2)
    (u : Fin D₁.k) (v : Fin D₂.k)
    {a b : Fin (attachOne D₁ D₂ u.1 v.1).k}
    (p : (attachOne D₁ D₂ u.1 v.1).tree.Walk a b)
    (hp : ∀ x ∈ p.support, D₁.k ≤ x.1) :
    (liftWalkRight he₁ he₂ u v p hp).support.map (attachRight D₁ D₂ u.1 v.1) = p.support := by
  induction p with
  | @nil a =>
    simp only [liftWalkRight, SimpleGraph.Walk.support_nil, List.map_cons, List.map_nil]
    congr 1
    apply Fin.ext
    have := hp a (by simp)
    simp [attachRight]; omega
  | @cons a x b h q ih =>
    simp only [liftWalkRight, SimpleGraph.Walk.support_cons, List.map_cons]
    congr 1
    · apply Fin.ext
      have := hp a (by simp)
      simp [attachRight]; omega
    · exact ih (fun z hz => hp z (by simp [hz]))

private lemma liftWalkRight_edges {D₁ D₂ : TreeDecomp}
    (he₁ : ∀ e ∈ D₁.treeEdges, e.1 < D₁.k ∧ e.2 < D₁.k ∧ e.1 ≠ e.2)
    (he₂ : ∀ e ∈ D₂.treeEdges, e.1 < D₂.k ∧ e.2 < D₂.k ∧ e.1 ≠ e.2)
    (u : Fin D₁.k) (v : Fin D₂.k)
    {a b : Fin (attachOne D₁ D₂ u.1 v.1).k}
    (p : (attachOne D₁ D₂ u.1 v.1).tree.Walk a b)
    (hp : ∀ x ∈ p.support, D₁.k ≤ x.1) :
    (liftWalkRight he₁ he₂ u v p hp).edges.map (Sym2.map (attachRight D₁ D₂ u.1 v.1)) = p.edges := by
  induction p with
  | nil => rfl
  | @cons a x b h q ih =>
    simp only [liftWalkRight, SimpleGraph.Walk.edges_cons, List.map_cons]
    congr 1
    · have ha := hp a (by simp)
      have hx := hp x (by simp)
      change s(attachRight D₁ D₂ u.1 v.1 ⟨a.1 - D₁.k, _⟩,
               attachRight D₁ D₂ u.1 v.1 ⟨x.1 - D₁.k, _⟩) = s(a, x)
      congr 1 <;> (apply Fin.ext; simp [attachRight]; omega)
    · exact ih (fun z hz => hp z (by simp [hz]))

/-- Gluing two trees by a single edge produces a tree. -/
theorem attachOne_isTree {D₁ D₂ : TreeDecomp}
    (he₁ : ∀ e ∈ D₁.treeEdges, e.1 < D₁.k ∧ e.2 < D₁.k ∧ e.1 ≠ e.2)
    (he₂ : ∀ e ∈ D₂.treeEdges, e.1 < D₂.k ∧ e.2 < D₂.k ∧ e.1 ≠ e.2)
    (hT₁ : D₁.tree.IsTree) (hT₂ : D₂.tree.IsTree)
    (u : Fin D₁.k) (v : Fin D₂.k) :
    (attachOne D₁ D₂ u.1 v.1).tree.IsTree := by
  let D := attachOne D₁ D₂ u.1 v.1
  let fL : D₁.tree →g D.tree := ⟨attachLeft D₁ D₂ u.1 v.1, fun h => attachOne_adj_left h⟩
  let fR : D₂.tree →g D.tree := ⟨attachRight D₁ D₂ u.1 v.1, fun h => attachOne_adj_right h⟩
  have hConn : D.tree.Connected := by
    have : Nonempty (Fin D.k) := ⟨fL u⟩
    have htoU : ∀ x : Fin D.k, D.tree.Reachable x (fL u) := fun x => by
      by_cases hx : x.1 < D₁.k
      · have hreach := (hT₁.connected ⟨x.1, hx⟩ u).map fL
        have hxEq : fL ⟨x.1, hx⟩ = x := Fin.ext rfl
        rwa [hxEq] at hreach
      · have hge : D₁.k ≤ x.1 := Nat.le_of_not_lt hx
        have hlt : x.1 - D₁.k < D₂.k := attachOne_sub_lt x hge
        have hreach := (hT₂.connected ⟨x.1 - D₁.k, hlt⟩ v).map fR
        have hxEq : fR ⟨x.1 - D₁.k, hlt⟩ = x := by apply Fin.ext; simp [fR, attachRight]; omega
        rw [hxEq] at hreach
        exact hreach.trans (SimpleGraph.Adj.reachable (attachOne_adj_join u v).symm)
    exact ⟨fun x y => (htoU x).trans (htoU y).symm⟩
  have hAcyc : D.tree.IsAcyclic := by
    intro w c hc
    let side : Fin D.k → Bool := fun x => decide (x.1 < D₁.k)
    let eStar : Sym2 (Fin D.k) := s(fL u, fR v)
    have hcross : ∀ {x y : Fin D.k}, D.tree.Adj x y → side x ≠ side y → s(x, y) = eStar := by
      intro x y hadj hne
      rw [attachOne_adj_iff he₁ he₂ u v] at hadj
      rcases hadj with ⟨hx, hy, _⟩ | ⟨hx, hy, _⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact absurd (by simp [side, hx, hy]) hne
      · exact absurd (by simp [side, Nat.not_lt.mpr hx, Nat.not_lt.mpr hy]) hne
      · rw [Sym2.eq_iff]; left
        exact ⟨Fin.ext hx, Fin.ext hy⟩
      · rw [Sym2.eq_iff]; right
        exact ⟨Fin.ext hx, Fin.ext hy⟩
    have hflip : ∀ {x y : Fin D.k}, s(x, y) = eStar → side x ≠ side y := by
      intro x y hEq
      rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [side, fL, fR, attachLeft, attachRight, u.2]
      · simp [side, fL, fR, attachLeft, attachRight, u.2]
    by_cases hmem : eStar ∈ c.edges
    · have h2 := two_le_count_edges_of_mem side eStar hcross hflip c rfl hmem
      have h1 : c.edges.count eStar ≤ 1 := List.nodup_iff_count_le_one.mp hc.isTrail.edges_nodup eStar
      omega
    · have hsame : ∀ x ∈ c.support, side x = side w := by
        intro x hx
        by_contra hne
        have hmem' := mem_edges_of_side_ne side eStar hcross (c.takeUntil x hx) (Ne.symm hne)
        exact hmem (c.edges_takeUntil_subset_edges hx hmem')
      by_cases hw : w.1 < D₁.k
      · have hleft : ∀ x ∈ c.support, x.1 < D₁.k := fun x hx => by
          have := hsame x hx; simp [side, hw] at this; exact this
        let c₁ := liftWalkLeft he₁ he₂ u v c hleft
        have hsupp : c₁.support.map (attachLeft D₁ D₂ u.1 v.1) = c.support :=
          liftWalkLeft_support he₁ he₂ u v c hleft
        have hc₁_ne : c₁ ≠ .nil := by
          intro hnil
          have h1 : c.support.length = 1 := by
            rw [← hsupp, hnil]; simp
          have h3 := hc.three_le_length
          have hls := c.length_support
          omega
        have hc₁_tail : c₁.support.tail.Nodup := by
          have htail := hc.support_nodup
          rw [← hsupp] at htail
          have htm : (c₁.support.map (attachLeft D₁ D₂ u.1 v.1)).tail =
              c₁.support.tail.map (attachLeft D₁ D₂ u.1 v.1) := by
            cases c₁.support <;> rfl
          rw [htm] at htail
          exact List.Nodup.of_map _ htail
        have hc₁_edges : c₁.edges.Nodup := by
          have hnd := hc.isTrail.edges_nodup
          rw [← liftWalkLeft_edges he₁ he₂ u v c hleft] at hnd
          exact List.Nodup.of_map _ hnd
        exact hT₁.isAcyclic c₁ ⟨⟨⟨hc₁_edges⟩, hc₁_ne⟩, hc₁_tail⟩
      · have hright : ∀ x ∈ c.support, D₁.k ≤ x.1 := fun x hx => by
          have := hsame x hx; simp [side, hw] at this; exact this
        let c₂ := liftWalkRight he₁ he₂ u v c hright
        have hsupp : c₂.support.map (attachRight D₁ D₂ u.1 v.1) = c.support :=
          liftWalkRight_support he₁ he₂ u v c hright
        have hc₂_ne : c₂ ≠ .nil := by
          intro hnil
          have h1 : c.support.length = 1 := by
            rw [← hsupp, hnil]; simp
          have h3 := hc.three_le_length
          have hls := c.length_support
          omega
        have hc₂_tail : c₂.support.tail.Nodup := by
          have htail := hc.support_nodup
          rw [← hsupp] at htail
          have htm : (c₂.support.map (attachRight D₁ D₂ u.1 v.1)).tail =
              c₂.support.tail.map (attachRight D₁ D₂ u.1 v.1) := by
            cases c₂.support <;> rfl
          rw [htm] at htail
          exact List.Nodup.of_map _ htail
        have hc₂_edges : c₂.edges.Nodup := by
          have hnd := hc.isTrail.edges_nodup
          rw [← liftWalkRight_edges he₁ he₂ u v c hright] at hnd
          exact List.Nodup.of_map _ hnd
        exact hT₂.isAcyclic c₂ ⟨⟨⟨hc₂_edges⟩, hc₂_ne⟩, hc₂_tail⟩
  exact ⟨hConn, hAcyc⟩

end TreeDecomp

end MinorDecomp
