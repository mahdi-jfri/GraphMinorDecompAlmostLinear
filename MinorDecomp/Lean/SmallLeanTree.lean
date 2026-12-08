module

public import MinorDecomp.Lean.SmallLeanWit
import MinorDecomp.Wram.FastArithHook

/-!
# Paths of the tree in terms of distances (for Lemma 15.22)

The search of Korhonen's Lemma 15.22 (`lem:smallleanfindminiwitness`) needs,
for two nodes `t₁, t₂` of the tree `T`:
* the least size `α` of a `(t₁, t₂)`-adhesion, and
* the numbers `d_{t₁,t₂}(v)` of the weights `w(v) = |V(T)| · |V(G)| + d_{t₁,t₂}(v)`
 .

A program only has the matrix of distances of `T`. In a tree the unique path between two nodes
is a shortest walk, so both quantities can be read off this matrix.

* `onPath_iff`: a node `z` lies on the `(t₁, t₂)`-path exactly when
  `dist(t₁, z) + dist(z, t₂) = dist(t₁, t₂)`.
* `isPathAdhesion_iff`: `S` is a `(t₁, t₂)`-adhesion exactly when `S = bag(x) ∩ bag(y)` for an
  edge `xy` with `dist(t₁, x) + 1 + dist(y, t₂) = dist(t₁, t₂)`.
* `mnr` and `mnr2` are the running minima that the programs compute, and `vDist_eq_mnr2` writes
  `d_{t₁,t₂}(v)` as such a minimum.
-/

@[expose] public section

open Finset

namespace MinorDecomp

/-! ## Running minima -/

/-- `mnr f c j` is the least of `c, f 0, …, f (j - 1)`. A loop that starts with `c` and takes the
minimum with `f i` at step `i` holds `mnr f c j` after `j` steps. -/
def mnr (f : ℕ → ℕ) (c : ℕ) : ℕ → ℕ
  | 0 => c
  | j + 1 => min (mnr f c j) (f j)

lemma mnr_le_c (f : ℕ → ℕ) (c j : ℕ) : mnr f c j ≤ c := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact le_trans (min_le_left _ _) ih

lemma mnr_le (f : ℕ → ℕ) (c : ℕ) {i j : ℕ} (hij : i < j) : mnr f c j ≤ f i := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with h | rfl
    · exact le_trans (min_le_left _ _) (ih h)
    · exact min_le_right _ _

lemma mnr_cases (f : ℕ → ℕ) (c j : ℕ) : mnr f c j = c ∨ ∃ i < j, mnr f c j = f i := by
  induction j with
  | zero => exact Or.inl rfl
  | succ j ih =>
    show min (mnr f c j) (f j) = c ∨ ∃ i < j + 1, min (mnr f c j) (f j) = f i
    rcases le_total (mnr f c j) (f j) with h | h
    · rw [min_eq_left h]
      rcases ih with h' | ⟨i, hi, h'⟩
      · exact Or.inl h'
      · exact Or.inr ⟨i, by omega, h'⟩
    · rw [min_eq_right h]
      exact Or.inr ⟨j, by omega, rfl⟩

lemma mnr_succ (f : ℕ → ℕ) (c j : ℕ) : mnr f c (j + 1) = min (mnr f c j) (f j) := rfl

/-- `mnr2 g c K T` is the least of `c` and `g t x` for `t < T` and `x < K`: the value of two
nested loops, the outer one over `t` and the inner one over `x`. -/
def mnr2 (g : ℕ → ℕ → ℕ) (c K : ℕ) : ℕ → ℕ
  | 0 => c
  | t + 1 => mnr (g t) (mnr2 g c K t) K

lemma mnr2_le_c (g : ℕ → ℕ → ℕ) (c K T : ℕ) : mnr2 g c K T ≤ c := by
  induction T with
  | zero => exact le_rfl
  | succ T ih => exact le_trans (mnr_le_c _ _ _) ih

lemma mnr2_le (g : ℕ → ℕ → ℕ) (c K : ℕ) {t x T : ℕ} (ht : t < T) (hx : x < K) :
    mnr2 g c K T ≤ g t x := by
  induction T with
  | zero => omega
  | succ T ih =>
    show mnr (g T) (mnr2 g c K T) K ≤ g t x
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h | rfl
    · exact le_trans (mnr_le_c _ _ _) (ih h)
    · exact mnr_le _ _ hx

lemma mnr2_cases (g : ℕ → ℕ → ℕ) (c K T : ℕ) :
    mnr2 g c K T = c ∨ ∃ t < T, ∃ x < K, mnr2 g c K T = g t x := by
  induction T with
  | zero => exact Or.inl rfl
  | succ T ih =>
    show mnr (g T) (mnr2 g c K T) K = c ∨
      ∃ t < T + 1, ∃ x < K, mnr (g T) (mnr2 g c K T) K = g t x
    rcases mnr_cases (g T) (mnr2 g c K T) K with h | ⟨x, hx, h⟩
    · rw [h]
      rcases ih with h' | ⟨t, ht, x, hx, h'⟩
      · exact Or.inl h'
      · exact Or.inr ⟨t, by omega, x, hx, h'⟩
    · exact Or.inr ⟨T, by omega, x, hx, h⟩

namespace TreeDecomp

/-! ## Paths of a tree are shortest walks -/

/-- In a tree, every path is a shortest walk: the unique path has the length of a shortest
one. -/
lemma length_eq_dist_of_isTree {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {u v : V}
    {p : T.Walk u v} (hp : p.IsPath) : p.length = T.dist u v := by
  obtain ⟨q, hq, hql⟩ := hT.1.exists_path_of_dist u v
  have : (⟨p, hp⟩ : T.Path u v) = ⟨q, hq⟩ := (hT.2.subsingleton_path u v).elim _ _
  rw [show p = q from congrArg Subtype.val this, hql]

/-- **The nodes of the `(t₁, t₂)`-path.** In a tree, `z` lies on the `(t₁, t₂)`-path exactly when
`dist(t₁, z) + dist(z, t₂) = dist(t₁, t₂)`. If `z` is on the path, the path splits at `z` into two
paths, whose lengths are the two distances. Conversely, two shortest paths through `z` form a walk
of length `dist(t₁, t₂)`, which is a path by `Walk.isPath_of_length_eq_dist`. -/
lemma onPath_iff (D : TreeDecomp) (hT : D.tree.IsTree) (t₁ t₂ z : Fin D.k) :
    D.OnPath t₁ t₂ z ↔ D.tree.dist t₁ z + D.tree.dist z t₂ = D.tree.dist t₁ t₂ := by
  constructor
  · rintro ⟨p, hp, hz⟩
    have h1 := length_eq_dist_of_isTree hT (hp.takeUntil hz)
    have h2 := length_eq_dist_of_isTree hT (hp.dropUntil hz)
    have h3 := length_eq_dist_of_isTree hT hp
    rw [← p.take_spec hz, SimpleGraph.Walk.length_append] at h3
    omega
  · intro h
    obtain ⟨p, -, hpl⟩ := hT.1.exists_path_of_dist t₁ z
    obtain ⟨q, -, hql⟩ := hT.1.exists_path_of_dist z t₂
    refine ⟨p.append q, (p.append q).isPath_of_length_eq_dist (by
      rw [SimpleGraph.Walk.length_append]; omega), ?_⟩
    exact (SimpleGraph.Walk.mem_support_append_iff p q).mpr (Or.inl p.end_mem_support)

/-- An edge `uv` of a path `p` from `a` to `b` in a tree has `dist(a, u) + 1 + dist(v, b) =
dist(a, b)` for one of its two orientations. -/
lemma dist_of_mem_edges {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {a b : V}
    {p : T.Walk a b} (hp : p.IsPath) {u v : V} (he : s(u, v) ∈ p.edges) :
    T.dist a u + 1 + T.dist v b = T.dist a b ∨ T.dist a v + 1 + T.dist u b = T.dist a b := by
  induction p with
  | nil => simp at he
  | @cons a c b hac q ih =>
    have hp' := hp
    rw [SimpleGraph.Walk.cons_isPath_iff] at hp'
    have hq := length_eq_dist_of_isTree hT hp'.1
    have hpl := length_eq_dist_of_isTree hT hp
    rw [SimpleGraph.Walk.length_cons] at hpl
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    rcases he with he | he
    · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left; rw [SimpleGraph.dist_self]; omega
      · right; rw [SimpleGraph.dist_self]; omega
    · have hac1 : T.dist a c = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hac
      have huv : T.dist u v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr (q.adj_of_mem_edges he)
      have hvu : T.dist v u = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr (q.adj_of_mem_edges he).symm
      have t1 : T.dist a u ≤ T.dist a c + T.dist c u := hT.1.dist_triangle
      have t2 : T.dist a v ≤ T.dist a c + T.dist c v := hT.1.dist_triangle
      have t3 : T.dist a b ≤ T.dist a u + T.dist u b := hT.1.dist_triangle
      have t4 : T.dist u b ≤ T.dist u v + T.dist v b := hT.1.dist_triangle
      have t5 : T.dist a b ≤ T.dist a v + T.dist v b := hT.1.dist_triangle
      have t6 : T.dist v b ≤ T.dist v u + T.dist u b := hT.1.dist_triangle
      rcases ih hp'.1 he with h | h
      · left; omega
      · right; omega

/-- **The `(t₁, t₂)`-adhesions.** In a tree decomposition, `S` is a `(t₁, t₂)`-adhesion exactly
when `S = bag(x) ∩ bag(y)` for an edge `xy` of `T` with `dist(t₁, x) + 1 + dist(y, t₂) =
dist(t₁, t₂)`. One direction is `dist_of_mem_edges`. For the other, two shortest paths joined by
the edge `xy` form a walk of length `dist(t₁, t₂)`, which is a path. -/
lemma isPathAdhesion_iff (D : TreeDecomp) (hT : D.tree.IsTree) (t₁ t₂ : Fin D.k)
    (S : Finset ℕ) :
    D.IsPathAdhesion t₁ t₂ S ↔ ∃ x y : Fin D.k, D.tree.Adj x y ∧
      D.tree.dist t₁ x + 1 + D.tree.dist y t₂ = D.tree.dist t₁ t₂ ∧ S = D.bag x ∩ D.bag y := by
  constructor
  · rintro ⟨p, hp, u, v, he, rfl⟩
    have hadj := p.adj_of_mem_edges he
    rcases dist_of_mem_edges hT hp he with h | h
    · exact ⟨u, v, hadj, h, rfl⟩
    · exact ⟨v, u, hadj.symm, h, Finset.inter_comm _ _⟩
  · rintro ⟨x, y, hxy, h, rfl⟩
    obtain ⟨p, -, hpl⟩ := hT.1.exists_path_of_dist t₁ x
    obtain ⟨q, -, hql⟩ := hT.1.exists_path_of_dist y t₂
    let r := p.append (SimpleGraph.Walk.cons hxy q)
    have hrl : r.length = D.tree.dist t₁ t₂ := by
      simp only [r, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons]; omega
    refine ⟨r, r.isPath_of_length_eq_dist hrl, x, y, ?_, rfl⟩
    simp [r, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_cons]

/-! ## The distance matrix and the bag marks -/

/-- The distance of two nodes of `T`, given as numbers; `0` if one of them is not a node. -/
noncomputable def tdist (D : TreeDecomp) (x y : ℕ) : ℕ :=
  if h : x < D.k ∧ y < D.k then D.tree.dist ⟨x, h.1⟩ ⟨y, h.2⟩ else 0

lemma tdist_fin (D : TreeDecomp) (x y : Fin D.k) : D.tdist x y = D.tree.dist x y := by
  simp [tdist, x.2, y.2]

/-- The number `d_{t₁,t₂}(v)` as the program computes it: the least `dist(t, z)` over the nodes
`t` whose bag contains `v` and the nodes `z` on the `(t₁, t₂)`-path, capped at `|V(T)|`. The
argument `g t z` of the minimum is `|V(T)|` when `(t, z)` does not count. -/
noncomputable def slVDArg (D : TreeDecomp) (t₁ t₂ v : ℕ) (t z : ℕ) : ℕ :=
  if v ∈ D.bag t ∧ D.tdist t₁ z + D.tdist z t₂ = D.tdist t₁ t₂ then D.tdist t z else D.k

/-- `d_{t₁,t₂}(v)` is the minimum that the program computes, for every vertex `v` that lies in a
bag. The minimum is attained at a node `t ∋ v` and a node `z` of the path (`onPath_iff`), and the
cap `|V(T)|` is above every distance (`vDist_lt_k`). -/
lemma vDist_eq_mnr2 (D : TreeDecomp) (hT : D.tree.IsTree) (t₁ t₂ : Fin D.k) {v : ℕ}
    (hv : ∃ t : Fin D.k, v ∈ D.bag t) :
    D.vDist t₁ t₂ v = mnr2 (D.slVDArg t₁ t₂ v) D.k D.k D.k := by
  have hne : {d | ∃ t x : Fin D.k, v ∈ D.bag t ∧ D.OnPath t₁ t₂ x ∧ D.tree.dist t x = d}.Nonempty := by
    obtain ⟨t, ht⟩ := hv
    exact ⟨_, t, t₁, ht, ⟨SimpleGraph.Walk.nil.append (hT.1.exists_path_of_dist t₁ t₂).choose,
      by simpa using (hT.1.exists_path_of_dist t₁ t₂).choose_spec.1,
      by simp⟩, rfl⟩
  apply le_antisymm
  · rcases mnr2_cases (D.slVDArg t₁ t₂ v) D.k D.k D.k with h | ⟨t, ht, z, hz, h⟩
    · rw [h]; exact (D.vDist_lt_k hT t₁ t₂ v).le
    · rw [h]
      unfold slVDArg
      split_ifs with hc
      · have hpath : D.OnPath t₁ t₂ ⟨z, hz⟩ := by
          rw [onPath_iff D hT]
          have := hc.2
          rwa [D.tdist_fin t₁ ⟨z, hz⟩, D.tdist_fin ⟨z, hz⟩ t₂, D.tdist_fin t₁ t₂] at this
        refine Nat.sInf_le ⟨⟨t, ht⟩, ⟨z, hz⟩, hc.1, hpath, ?_⟩
        exact (D.tdist_fin ⟨t, ht⟩ ⟨z, hz⟩).symm
      · exact (D.vDist_lt_k hT t₁ t₂ v).le
  · obtain ⟨t, z, hvt, hz, hd⟩ := Nat.sInf_mem hne
    have hle := mnr2_le (D.slVDArg t₁ t₂ v) D.k D.k (T := D.k) t.2 z.2
    have harg : D.slVDArg t₁ t₂ v t z = D.vDist t₁ t₂ v := by
      have hc : v ∈ D.bag t ∧ D.tdist t₁ z + D.tdist z t₂ = D.tdist t₁ t₂ :=
        ⟨hvt, by rw [D.tdist_fin, D.tdist_fin, D.tdist_fin]; exact (onPath_iff D hT _ _ _).mp hz⟩
      unfold slVDArg
      rw [ite_eq_left_of_eq_true _ _ (eq_true hc), D.tdist_fin, hd]
      rfl
    rw [harg] at hle
    exact hle

end TreeDecomp

end MinorDecomp
