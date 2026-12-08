module

public import MinorDecomp.Lean.Defs
import MinorDecomp.Wram.FastArithHook

/-!
# Minimum vertex-weighted separators by blowing up vertices

The proof of Korhonen's Lemma 15.22 (`lem:smallleanfindminiwitness`) needs an
`(X₁, X₂)`-separator `S` of minimum weight `∑_{v ∈ S} w(v)`, for integer weights of polynomial size
on a small graph. We reduce this to a minimum separator of an unweighted graph, which
`disjointPaths` finds.

The *blow-up* `wcGraph G w` replaces each vertex `v` by `w(v)` copies `wcCopies w v` (the numbers
`wcOff w v, …, wcOff w v + w(v) - 1`, where `wcOff w v = ∑_{u < v} w(u)`), and each edge `uv` by all
the edges between a copy of `u` and a copy of `v`. A set `T` of vertices of `G` becomes the set
`wcLift w T` of all copies of its vertices, which has `∑_{v ∈ T} w(v)` elements (`card_wcLift`).

* Each `(X₁, X₂)`-separator `T` of `G` lifts to a separator of the blow-up
  (`wcLift_isSeparator`): a walk of the blow-up projects to a walk of `G`.
* For each separator `S'` of the blow-up, the vertices all of whose copies are in `S'`
  (`wcProj w n S'`) form a separator of `G` (`wcProj_isSeparator`): a walk of `G` that misses
  them lifts to a walk of the blow-up that misses `S'`.

So if `S'` is a minimum separator of the blow-up, then `wcProj w n S'` is a separator of `G` of
minimum weight (`wcProj_weight_le`).
-/

@[expose] public section

namespace MinorDecomp.Flow

open Finset

/-! ## The copies of a vertex -/

/-- The first copy of the vertex `v` in the blow-up: `∑_{u < v} w(u)`. -/
def wcOff (w : ℕ → ℕ) (v : ℕ) : ℕ := ∑ u ∈ range v, w u

lemma wcOff_succ (w : ℕ → ℕ) (v : ℕ) : wcOff w (v + 1) = wcOff w v + w v :=
  Finset.sum_range_succ _ _

lemma wcOff_mono (w : ℕ → ℕ) {u v : ℕ} (h : u ≤ v) : wcOff w u ≤ wcOff w v :=
  Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr h)

/-- The copies of the vertex `v` in the blow-up. -/
def wcCopies (w : ℕ → ℕ) (v : ℕ) : Finset ℕ := Finset.Ico (wcOff w v) (wcOff w v + w v)

lemma mem_wcCopies {w : ℕ → ℕ} {v x : ℕ} :
    x ∈ wcCopies w v ↔ wcOff w v ≤ x ∧ x < wcOff w v + w v :=
  Finset.mem_Ico

/-- A copy of a vertex `v < n` is a vertex of the blow-up. -/
lemma lt_of_mem_wcCopies {w : ℕ → ℕ} {n v x : ℕ} (hv : v < n) (hx : x ∈ wcCopies w v) :
    x < wcOff w n := by
  have h := wcOff_mono w (show v + 1 ≤ n by omega)
  rw [wcOff_succ] at h
  rw [mem_wcCopies] at hx
  omega

/-- The copies of two distinct vertices are distinct, since the copies of `u < v` are below
`wcOff w (u + 1) ≤ wcOff w v`. -/
lemma wcCopies_disjoint (w : ℕ → ℕ) {u v : ℕ} (h : u ≠ v) :
    Disjoint (wcCopies w u) (wcCopies w v) := by
  have key : ∀ a b : ℕ, a < b → Disjoint (wcCopies w a) (wcCopies w b) := fun a b hab => by
    rw [Finset.disjoint_left]
    intro x hxa hxb
    have h1 := wcOff_mono w (show a + 1 ≤ b by omega)
    rw [wcOff_succ] at h1
    rw [mem_wcCopies] at hxa hxb
    omega
  rcases Nat.lt_or_gt_of_ne h with h' | h'
  · exact key u v h'
  · exact (key v u h').symm

/-- All the copies of the vertices of `T`. -/
def wcLift (w : ℕ → ℕ) (T : Finset ℕ) : Finset ℕ := T.biUnion (wcCopies w)

lemma card_wcLift (w : ℕ → ℕ) (T : Finset ℕ) : (wcLift w T).card = ∑ v ∈ T, w v := by
  rw [wcLift, Finset.card_biUnion (fun u _ v _ h => wcCopies_disjoint w h)]
  simp [wcCopies]

lemma wcLift_subset_range {w : ℕ → ℕ} {n : ℕ} {T : Finset ℕ} (hT : T ⊆ range n) :
    wcLift w T ⊆ range (wcOff w n) := fun x hx => by
  obtain ⟨v, hv, hxv⟩ := Finset.mem_biUnion.mp hx
  exact Finset.mem_range.mpr (lt_of_mem_wcCopies (Finset.mem_range.mp (hT hv)) hxv)

/-- The vertex whose copy `x` is: the number of vertices `v < n` whose copies all lie below `x`. -/
def wcOwner (w : ℕ → ℕ) (n x : ℕ) : ℕ := ((range n).filter fun v => wcOff w (v + 1) ≤ x).card

lemma wcOwner_eq {w : ℕ → ℕ} {n v x : ℕ} (hv : v < n) (hx : x ∈ wcCopies w v) :
    wcOwner w n x = v := by
  rw [mem_wcCopies] at hx
  have : (range n).filter (fun u => wcOff w (u + 1) ≤ x) = range v := by
    ext u
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨-, hle⟩
      by_contra hc
      have h1 := wcOff_mono w (show v + 1 ≤ u + 1 by omega)
      rw [wcOff_succ] at h1
      omega
    · intro hu
      exact ⟨by omega, le_trans (wcOff_mono w (show u + 1 ≤ v by omega)) hx.1⟩
  rw [wcOwner, this, card_range]

lemma exists_mem_wcCopies {w : ℕ → ℕ} {n x : ℕ} (hx : x < wcOff w n) :
    ∃ v < n, x ∈ wcCopies w v := by
  induction n with
  | zero => simp [wcOff] at hx
  | succ n ih =>
    by_cases h : x < wcOff w n
    · obtain ⟨v, hv, hxv⟩ := ih h
      exact ⟨v, by omega, hxv⟩
    · rw [wcOff_succ] at hx
      exact ⟨n, by omega, mem_wcCopies.mpr ⟨by omega, hx⟩⟩

/-- Each vertex `x` of the blow-up is a copy of `wcOwner w n x < n`. -/
lemma wcOwner_spec {w : ℕ → ℕ} {n x : ℕ} (hx : x < wcOff w n) :
    wcOwner w n x < n ∧ x ∈ wcCopies w (wcOwner w n x) := by
  obtain ⟨v, hv, hxv⟩ := exists_mem_wcCopies hx
  rw [wcOwner_eq hv hxv]
  exact ⟨hv, hxv⟩

/-! ## The blow-up -/

/-- The edges of the blow-up: for each edge `(u, v)` of `G`, all pairs of a copy of `u` and a
copy of `v`. -/
def wcEdges (G : Graph) (w : ℕ → ℕ) : List (ℕ × ℕ) :=
  G.edges.flatMap fun e => (List.range (w e.1)).flatMap fun i =>
    (List.range (w e.2)).map fun j => (wcOff w e.1 + i, wcOff w e.2 + j)

/-- The blow-up of `G` by the weights `w`. -/
def wcGraph (G : Graph) (w : ℕ → ℕ) : Graph := ⟨wcOff w G.n, wcEdges G w⟩

lemma mem_wcEdges {G : Graph} {w : ℕ → ℕ} {f : ℕ × ℕ} :
    f ∈ wcEdges G w ↔
      ∃ e ∈ G.edges, ∃ i < w e.1, ∃ j < w e.2, f = (wcOff w e.1 + i, wcOff w e.2 + j) := by
  simp only [wcEdges, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨e, he, i, hi, j, hj, rfl⟩
    exact ⟨e, he, i, hi, j, hj, rfl⟩
  · rintro ⟨e, he, i, hi, j, hj, rfl⟩
    exact ⟨e, he, i, hi, j, hj, rfl⟩

lemma wcGraph_isValid {G : Graph} (hG : G.IsValid) (w : ℕ → ℕ) : (wcGraph G w).IsValid := by
  intro f hf
  obtain ⟨e, he, i, hi, j, hj, rfl⟩ := mem_wcEdges.mp hf
  obtain ⟨h1, h2⟩ := hG e he
  exact ⟨lt_of_mem_wcCopies h1 (mem_wcCopies.mpr ⟨by omega, by omega⟩),
    lt_of_mem_wcCopies h2 (mem_wcCopies.mpr ⟨by omega, by omega⟩)⟩

/-- An edge of the blow-up joins two copies of one vertex, or copies of two adjacent vertices. -/
lemma wcGraph_adj {G : Graph} (hG : G.IsValid) {w : ℕ → ℕ} {x y : ℕ}
    (h : (wcGraph G w).adj.Adj x y) :
    wcOwner w G.n x = wcOwner w G.n y ∨ G.adj.Adj (wcOwner w G.n x) (wcOwner w G.n y) := by
  obtain ⟨-, f, hf, hj⟩ := h
  obtain ⟨e, he, i, hi, j, hj', rfl⟩ := mem_wcEdges.mp hf
  obtain ⟨he1, he2⟩ := hG e he
  have hx1 : wcOff w e.1 + i ∈ wcCopies w e.1 := mem_wcCopies.mpr ⟨by omega, by omega⟩
  have hx2 : wcOff w e.2 + j ∈ wcCopies w e.2 := mem_wcCopies.mpr ⟨by omega, by omega⟩
  rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only at h1 h2
    rw [← h1, ← h2, wcOwner_eq he1 hx1, wcOwner_eq he2 hx2]
    by_cases h12 : e.1 = e.2
    · exact Or.inl h12
    · exact Or.inr ⟨h12, e, he, Or.inl ⟨rfl, rfl⟩⟩
  · simp only at h1 h2
    rw [← h1, ← h2, wcOwner_eq he1 hx1, wcOwner_eq he2 hx2]
    by_cases h12 : e.2 = e.1
    · exact Or.inl h12
    · exact Or.inr ⟨h12, e, he, Or.inr ⟨rfl, rfl⟩⟩

/-- A walk of the blow-up projects to a walk of `G` between the owners of its ends, whose vertices
are owners of vertices of the walk. -/
lemma wc_walk_proj {G : Graph} (hG : G.IsValid) {w : ℕ → ℕ} {x y : ℕ}
    (p : (wcGraph G w).adj.Walk x y) (hx : x < wcOff w G.n) :
    ∃ q : G.adj.Walk (wcOwner w G.n x) (wcOwner w G.n y),
      ∀ z ∈ q.support, ∃ x' ∈ p.support, x' < wcOff w G.n ∧ z = wcOwner w G.n x' := by
  induction p with
  | nil => exact ⟨SimpleGraph.Walk.nil, fun z hz => ⟨_, SimpleGraph.Walk.start_mem_support _, hx,
      by simpa using hz⟩⟩
  | @cons a b c hab p ih =>
    have hb : b < wcOff w G.n := ((wcGraph_isValid hG w).adj_lt hab).2
    obtain ⟨q, hq⟩ := ih hb
    rcases wcGraph_adj hG hab with heq | hadj
    · refine ⟨q.copy heq.symm rfl, fun z hz => ?_⟩
      rw [SimpleGraph.Walk.support_copy] at hz
      obtain ⟨x', hx', hlt, rfl⟩ := hq z hz
      exact ⟨x', List.mem_cons_of_mem _ hx', hlt, rfl⟩
    · refine ⟨SimpleGraph.Walk.cons hadj q, fun z hz => ?_⟩
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact ⟨a, List.mem_cons_self .., hx, rfl⟩
      · obtain ⟨x', hx', hlt, rfl⟩ := hq z hz
        exact ⟨x', List.mem_cons_of_mem _ hx', hlt, rfl⟩

/-- A walk of `G` lifts to a walk of the blow-up through the chosen copies `c z` of its
vertices. -/
lemma wc_walk_lift {G : Graph} {w : ℕ → ℕ} (c : ℕ → ℕ) {u v : ℕ}
    (p : G.adj.Walk u v) (hc : ∀ z ∈ p.support, c z ∈ wcCopies w z) :
    ∃ q : (wcGraph G w).adj.Walk (c u) (c v), ∀ x ∈ q.support, ∃ z ∈ p.support, x = c z := by
  induction p with
  | nil => exact ⟨SimpleGraph.Walk.nil, fun x hx => ⟨_, SimpleGraph.Walk.start_mem_support _,
      by simpa using hx⟩⟩
  | @cons a b d hab p ih =>
    obtain ⟨q, hq⟩ := ih fun z hz => hc z (List.mem_cons_of_mem _ hz)
    have hca := mem_wcCopies.mp (hc a (List.mem_cons_self ..))
    have hcb := mem_wcCopies.mp (hc b (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _)))
    obtain ⟨hne, e, he, hj⟩ := hab
    have hadj : (wcGraph G w).adj.Adj (c a) (c b) := by
      refine ⟨fun h => Finset.disjoint_left.mp (wcCopies_disjoint w hne)
        (hc a (List.mem_cons_self ..)) (h ▸ hc b (List.mem_cons_of_mem _
          (SimpleGraph.Walk.start_mem_support _))), ?_⟩
      rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨(wcOff w e.1 + (c a - wcOff w a), wcOff w e.2 + (c b - wcOff w b)),
          mem_wcEdges.mpr ⟨e, he, c a - wcOff w a, by rw [h1]; omega, c b - wcOff w b,
            by rw [h2]; omega, rfl⟩, Or.inl ⟨by simp only; rw [h1]; omega, by simp only; rw [h2]; omega⟩⟩
      · refine ⟨(wcOff w e.1 + (c b - wcOff w b), wcOff w e.2 + (c a - wcOff w a)),
          mem_wcEdges.mpr ⟨e, he, c b - wcOff w b, by rw [h1]; omega, c a - wcOff w a,
            by rw [h2]; omega, rfl⟩, Or.inr ⟨by simp only; rw [h1]; omega, by simp only; rw [h2]; omega⟩⟩
    refine ⟨SimpleGraph.Walk.cons hadj q, fun x hx => ?_⟩
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨a, List.mem_cons_self .., rfl⟩
    · obtain ⟨z, hz, rfl⟩ := hq x hx
      exact ⟨z, List.mem_cons_of_mem _ hz, rfl⟩

/-- The vertices of a walk of a valid graph that starts at a vertex are vertices. -/
lemma walk_support_lt {G : Graph} (hG : G.IsValid) {u v : ℕ} (p : G.adj.Walk u v)
    (hu : u < G.n) : ∀ z ∈ p.support, z < G.n := by
  induction p with
  | nil => intro z hz; simp at hz; omega
  | @cons a b d hab p ih =>
    intro z hz
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact hu
    · exact ih (hG.adj_lt hab).2 z hz

/-! ## Separators -/

/-- The vertices `v < n` all of whose copies are in `S'`. -/
def wcProj (w : ℕ → ℕ) (n : ℕ) (S' : Finset ℕ) : Finset ℕ :=
  (range n).filter fun v => wcCopies w v ⊆ S'

/-- A separator of `G` lifts to a separator of the blow-up. -/
theorem wcLift_isSeparator {G : Graph} (hG : G.IsValid) {w : ℕ → ℕ} {X₁ X₂ T : Finset ℕ}
    (hX₁ : X₁ ⊆ range G.n) (hX₂ : X₂ ⊆ range G.n) (hT : G.IsSeparator X₁ X₂ T) :
    (wcGraph G w).IsSeparator (wcLift w X₁) (wcLift w X₂) (wcLift w T) := by
  rw [Graph.isSeparator_iff_walk] at hT ⊢
  refine ⟨wcLift_subset_range hT.1, fun x hx y hy p => ?_⟩
  obtain ⟨u, hu, hxu⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨v, hv, hyv⟩ := Finset.mem_biUnion.mp hy
  have hun : u < G.n := Finset.mem_range.mp (hX₁ hu)
  have hvn : v < G.n := Finset.mem_range.mp (hX₂ hv)
  obtain ⟨q, hq⟩ := wc_walk_proj hG p (lt_of_mem_wcCopies hun hxu)
  obtain ⟨z, hz, hzT⟩ := hT.2 u hu v hv (q.copy (wcOwner_eq hun hxu) (wcOwner_eq hvn hyv))
  rw [SimpleGraph.Walk.support_copy] at hz
  obtain ⟨x', hx', hlt, rfl⟩ := hq z hz
  exact ⟨x', hx', Finset.mem_biUnion.mpr ⟨_, hzT, (wcOwner_spec hlt).2⟩⟩

/-- For a separator `S'` of the blow-up, the vertices all of whose copies are in `S'` form a
separator of `G`: a walk of `G` that misses them lifts, through copies outside `S'`, to a walk of
the blow-up that misses `S'`. -/
theorem wcProj_isSeparator {G : Graph} (hG : G.IsValid) {w : ℕ → ℕ} {X₁ X₂ S' : Finset ℕ}
    (hX₁ : X₁ ⊆ range G.n)
    (hS' : (wcGraph G w).IsSeparator (wcLift w X₁) (wcLift w X₂) S') :
    G.IsSeparator X₁ X₂ (wcProj w G.n S') := by
  classical
  rw [Graph.isSeparator_iff_walk] at hS' ⊢
  refine ⟨Finset.filter_subset _ _, fun u hu v hv p => ?_⟩
  by_contra hno
  push Not at hno
  have hlt := walk_support_lt hG p (Finset.mem_range.mp (hX₁ hu))
  -- each vertex of the walk has a copy outside `S'`
  have hout : ∀ z ∈ p.support, ∃ x ∈ wcCopies w z, x ∉ S' := fun z hz => by
    have hz' := hno z hz
    simp only [wcProj, Finset.mem_filter, Finset.mem_range, not_and] at hz'
    have := hz' (hlt z hz)
    rw [Finset.not_subset] at this
    exact this
  let c : ℕ → ℕ := fun z => if h : ∃ x ∈ wcCopies w z, x ∉ S' then h.choose else 0
  have hc : ∀ z ∈ p.support, c z ∈ wcCopies w z ∧ c z ∉ S' := fun z hz => by
    have h := hout z hz
    have hcz : c z = h.choose := by
      simp only [c]
      split_ifs
      rfl
    rw [hcz]
    exact h.choose_spec
  obtain ⟨q, hq⟩ := wc_walk_lift c p fun z hz => (hc z hz).1
  obtain ⟨x, hx, hxS⟩ := hS'.2 (c u) (Finset.mem_biUnion.mpr ⟨u, hu,
    (hc u (SimpleGraph.Walk.start_mem_support _)).1⟩) (c v) (Finset.mem_biUnion.mpr ⟨v, hv,
    (hc v (SimpleGraph.Walk.end_mem_support _)).1⟩) q
  obtain ⟨z, hz, rfl⟩ := hq x hx
  exact (hc z hz).2 hxS

/-- **The weighted minimum cut**: for a minimum separator `S'` of the blow-up between the copies of
`X₁` and of `X₂`, the set `wcProj w n S'` is an `(X₁, X₂)`-separator of `G` whose weight is at
most the weight of every `(X₁, X₂)`-separator of `G`. -/
theorem wcProj_weight_le {G : Graph} (hG : G.IsValid) {w : ℕ → ℕ} {X₁ X₂ S' : Finset ℕ}
    (hX₁ : X₁ ⊆ range G.n) (hX₂ : X₂ ⊆ range G.n)
    (hS' : (wcGraph G w).IsMinSeparator (wcLift w X₁) (wcLift w X₂) S') {T : Finset ℕ}
    (hT : G.IsSeparator X₁ X₂ T) :
    ∑ v ∈ wcProj w G.n S', w v ≤ ∑ v ∈ T, w v := by
  have hsub : wcLift w (wcProj w G.n S') ⊆ S' := fun x hx => by
    obtain ⟨v, hv, hxv⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp hv).2 hxv
  calc
    ∑ v ∈ wcProj w G.n S', w v = (wcLift w (wcProj w G.n S')).card := (card_wcLift w _).symm
    _ ≤ S'.card := Finset.card_le_card hsub
    _ ≤ (wcLift w T).card := hS'.2 _ (wcLift_isSeparator hG hX₁ hX₂ hT)
    _ = ∑ v ∈ T, w v := card_wcLift w T

end MinorDecomp.Flow
