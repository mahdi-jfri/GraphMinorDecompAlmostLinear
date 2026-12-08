module

public import MinorDecomp.Lean.Defs
public import MinorDecomp.Torso.Torso
import MinorDecomp.Bridge.Lean
import MinorDecomp.Lean.Existence
import MinorDecomp.TreeDecomp.BagOwnership
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 8.2 (A bag linked to the boundary) — mathematical part

This file formalizes and proves the mathematical statements of **Lemma 8.2 (A bag linked to the
boundary)** from Section 8 ("Shortcuts at small boundaries") of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026):

> Given a graph `K`, a vertex set `Ω` and a positive integer `k`, find a vertex set `R` containing
> `Ω` such that every component off `R` has fewer than `k` neighbours. Any at most `k` vertices of
> `R` have disjoint paths to distinct vertices of `Ω`, allowing length zero. The time is linear for
> fixed `k`.
> For any `R` whose omitted components each have at most three neighbours, completing their
> neighbourhoods preserves the exact intersections with `R` of families of disjoint connected sets
> that all meet `R`. A forest realizing these intersections in the torso lifts to original trees in
> linear time.
> If in addition any at most four vertices of `R` link disjointly to `Ω`, every nonempty torso set
> off `Ω` has at least four neighbours.

The torso of a set `R` in `K` (completing the neighbourhood of every omitted component of `K - R`)
is `Graph.torso K R` (`MinorDecomp/Torso/Torso.lean`), and `setTorso` is a one-line `abbrev` for
it.

Main results:
* `augCliqueGraph`: the graph `K` augmented with a fresh `k`-clique `{K.n, …, K.n + k - 1}`
  adjacent to all of `Ω`.
* `linkedBag_of_isLean`: in any `k`-lean tree decomposition `D` of `augCliqueGraph K Ω k`
  (`k ≥ 1`), the fresh `k`-clique lies in a unique bag `t`, and deleting the fresh vertices from
  `D.bag t` yields a set `R` satisfying `IsLinkedBag K Ω.toFinset R k`. (Also used by the
  word-RAM program in `MinorDecomp/Society/LinkedBagAlgo.lean`.)
* `lemma_8_2_a`: existence of `R ⊇ Ω` with `IsLinkedBag K Ω R k` (part (a)).
* `lemma_8_2_b_restrict`, `lemma_8_2_b_lift`: preservation of exact intersections
  with `R` of families of disjoint connected sets meeting `R` when omitted components have at most
  three neighbours (part (b)).
* `lemma_8_2_c`: the four-neighbour property of the torso on `R` off `Ω` when any at most four
  society vertices of `R` link disjointly to `Ω` (part (c)).
-/

@[expose] public section

namespace MinorDecomp

/-! ## Torso of a set `R` (completing omitted-component neighbourhoods) -/

/-- Alias for the shared set torso `Graph.torso K R` (`MinorDecomp/Torso/Torso.lean`). -/
abbrev setTorso (K : Graph) (R : Finset ℕ) : SimpleGraph ℕ :=
  K.torso R

/-- Helper: every vertex in the support of a mapped induced walk satisfies the inducing predicate. -/
private lemma mem_of_mem_support_map_induce {V : Type*} {G : SimpleGraph V} {P : V → Prop}
    {a b : {v : V // P v}} (w : (G.induce {v | P v}).Walk a b) {z : V}
    (hz : z ∈ (w.map (SimpleGraph.Embedding.induce {v | P v}).toHom).support) : P z := by
  induction w with
  | @nil u =>
    simp only [SimpleGraph.Walk.map_nil, SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    exact hz ▸ u.2
  | @cons x y d _ w' ih =>
    simp only [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz'
    · exact x.2
    · exact ih hz'

/-! ## The augmented graph with a fresh `k`-clique adjacent to `Ω` -/

/-- The `k` fresh vertices `{base, base + 1, …, base + k - 1}`. -/
def freshClique (base k : ℕ) : Finset ℕ :=
  (Finset.range k).image (fun i => base + i)

theorem mem_freshClique_iff {base k x : ℕ} :
    x ∈ freshClique base k ↔ base ≤ x ∧ x < base + k := by
  simp only [freshClique, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨x - base, by omega, by omega⟩

theorem card_freshClique (base k : ℕ) : (freshClique base k).card = k := by
  unfold freshClique
  rw [Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]

theorem freshClique_mono {base k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    freshClique base k₁ ⊆ freshClique base k₂ := by
  intro x hx
  rw [mem_freshClique_iff] at hx ⊢
  omega

/-- Edges of the clique on `{base, …, base + k - 1}`: `(base + i, base + j)` for `0 ≤ i < j < k`. -/
def cliqueEdges (base k : ℕ) : List (ℕ × ℕ) :=
  (List.range k).flatMap fun i =>
    ((List.range k).drop (i + 1)).map fun j => (base + i, base + j)

/-- Edges joining every fresh vertex `base + i` (`i < k`) to every society vertex `v ∈ Ω`. -/
def joinEdges (base k : ℕ) (Ω : List ℕ) : List (ℕ × ℕ) :=
  (List.range k).flatMap fun i => Ω.map fun v => (base + i, v)

/-- The graph `K` augmented with a fresh `k`-clique `{K.n, …, K.n + k - 1}` adjacent to every
vertex in `Ω` (proof of Lemma 8.2). -/
def augCliqueGraph (K : Graph) (Ω : List ℕ) (k : ℕ) : Graph where
  n := K.n + k
  edges := K.edges ++ cliqueEdges K.n k ++ joinEdges K.n k Ω

theorem mem_cliqueEdges_iff {base k : ℕ} {e : ℕ × ℕ} :
    e ∈ cliqueEdges base k ↔
      ∃ i j, i < j ∧ j < k ∧ e = (base + i, base + j) := by
  simp only [cliqueEdges, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, j, hj, rfl⟩
    have hj' : j ∈ List.range k := List.mem_of_mem_drop hj
    have hj_lt : j < k := List.mem_range.mp hj'
    rw [List.mem_iff_getElem] at hj
    obtain ⟨idx, hidx, hget⟩ := hj
    simp only [List.getElem_drop, List.getElem_range] at hget
    exact ⟨i, j, by omega, hj_lt, rfl⟩
  · rintro ⟨i, j, hij, hjk, rfl⟩
    refine ⟨i, by omega, j, ?_, rfl⟩
    rw [List.mem_iff_getElem]
    refine ⟨j - (i + 1), by simp; omega, ?_⟩
    simp only [List.getElem_drop, List.getElem_range]
    omega

theorem mem_joinEdges_iff {base k : ℕ} {Ω : List ℕ} {e : ℕ × ℕ} :
    e ∈ joinEdges base k Ω ↔ ∃ i < k, ∃ v ∈ Ω, e = (base + i, v) := by
  simp only [joinEdges, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, v, hv, rfl⟩; exact ⟨i, hi, v, hv, rfl⟩
  · rintro ⟨i, hi, v, hv, rfl⟩; exact ⟨i, hi, v, hv, rfl⟩

theorem length_cliqueEdges (base k : ℕ) :
    (cliqueEdges base k).length = k * (k - 1) / 2 := by
  unfold cliqueEdges
  rw [List.length_flatMap]
  have hsum : ∀ m ≤ k,
      ((List.range m).map fun i => (((List.range k).drop (i + 1)).map fun j => (base + i, base + j)).length).sum =
      m * k - m * (m + 1) / 2 := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih (by omega)]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
        List.length_map, List.length_drop, List.length_range]
      have h1 : (m + 1) * (m + 1 + 1) / 2 = m * (m + 1) / 2 + (m + 1) := by
        have hmul : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by ring
        rw [hmul, Nat.add_mul_div_left _ _ (by omega)]
      have h2 : m * (m + 1) / 2 ≤ m * k := by
        have : m * (m + 1) ≤ 2 * (m * k) := by nlinarith
        omega
      have h3 : (m + 1) * k = m * k + k := by ring
      omega
  have h := hsum k le_rfl
  rw [h]
  cases k with
  | zero => simp
  | succ k =>
    have hmul : (k + 1) * (k + 1 + 1) = (k + 1) * k + 2 * (k + 1) := by ring
    have hdiv : (k + 1) * (k + 1 + 1) / 2 = (k + 1) * k / 2 + (k + 1) := by
      rw [hmul, Nat.add_mul_div_left _ _ (by omega)]
    have h2 : (k + 1) * k = 2 * ((k + 1) * k / 2) := by
      have hev : Even ((k + 1) * k) := by
        rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
        · exact ⟨(r + r + 1) * r, by ring⟩
        · exact ⟨(r + 1) * (2 * r + 1), by ring⟩
      rcases hev with ⟨q, hq⟩
      omega
    have hsq : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := by ring
    simp only [Nat.add_sub_cancel]
    omega

theorem length_joinEdges (base k : ℕ) (Ω : List ℕ) :
    (joinEdges base k Ω).length = k * Ω.length := by
  unfold joinEdges
  rw [List.length_flatMap]
  simp [List.length_map, List.sum_replicate]

theorem augCliqueGraph_m (K : Graph) (Ω : List ℕ) (k : ℕ) :
    (augCliqueGraph K Ω k).m = K.m + k * (k - 1) / 2 + k * Ω.length := by
  simp only [Graph.m, augCliqueGraph, List.length_append, length_cliqueEdges, length_joinEdges]

theorem augCliqueGraph_isValid {K : Graph} (hK : K.IsValid) {Ω : List ℕ}
    (hΩ : ∀ v ∈ Ω, v < K.n) (k : ℕ) :
    (augCliqueGraph K Ω k).IsValid := by
  intro e he
  change e.1 < K.n + k ∧ e.2 < K.n + k
  simp only [augCliqueGraph, List.mem_append] at he
  rcases he with (he | he) | he
  · have := hK e he; exact ⟨by omega, by omega⟩
  · rw [mem_cliqueEdges_iff] at he
    obtain ⟨i, j, _, _, rfl⟩ := he
    exact ⟨by omega, by omega⟩
  · rw [mem_joinEdges_iff] at he
    obtain ⟨i, hi, v, hv, rfl⟩ := he
    have := hΩ v hv
    exact ⟨by omega, by omega⟩

/-- Adjacency in `augCliqueGraph K Ω k` between two original vertices `< K.n` agrees with `K`. -/
theorem augCliqueGraph_adj_old_old {K : Graph} (_hK : K.IsValid) {Ω : List ℕ} {k u v : ℕ}
    (hu : u < K.n) (hv : v < K.n) :
    (augCliqueGraph K Ω k).adj.Adj u v ↔ K.adj.Adj u v := by
  constructor
  · rintro ⟨hne, e, he, hj⟩
    refine ⟨hne, ?_⟩
    simp only [augCliqueGraph, List.mem_append] at he
    rcases he with (he | he) | he
    · exact ⟨e, he, hj⟩
    · rw [mem_cliqueEdges_iff] at he
      obtain ⟨i, j, _, _, rfl⟩ := he
      rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    · rw [mem_joinEdges_iff] at he
      obtain ⟨i, _, w, _, rfl⟩ := he
      rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  · rintro ⟨hne, e, he, hj⟩
    exact ⟨hne, e, by simp [augCliqueGraph, he], hj⟩

/-- Any two distinct vertices of `freshClique K.n k` are adjacent in `augCliqueGraph K Ω k`. -/
theorem augCliqueGraph_adj_fresh_fresh {K : Graph} {Ω : List ℕ} {k u v : ℕ}
    (hu : u ∈ freshClique K.n k) (hv : v ∈ freshClique K.n k) (hne : u ≠ v) :
    (augCliqueGraph K Ω k).adj.Adj u v := by
  rw [mem_freshClique_iff] at hu hv
  refine ⟨hne, ?_⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨(u, v), ?_, Or.inl ⟨rfl, rfl⟩⟩
    simp only [augCliqueGraph, List.mem_append]
    left; right
    rw [mem_cliqueEdges_iff]
    exact ⟨u - K.n, v - K.n, by omega, by omega, by ext <;> dsimp <;> omega⟩
  · refine ⟨(v, u), ?_, Or.inr ⟨rfl, rfl⟩⟩
    simp only [augCliqueGraph, List.mem_append]
    left; right
    rw [mem_cliqueEdges_iff]
    exact ⟨v - K.n, u - K.n, by omega, by omega, by ext <;> dsimp <;> omega⟩

/-- Adjacency in `augCliqueGraph K Ω k` between an original vertex `u < K.n` and a fresh vertex
`q ∈ freshClique K.n k` holds iff `u ∈ Ω`. -/
theorem augCliqueGraph_adj_old_fresh {K : Graph} (hK : K.IsValid) {Ω : List ℕ} {k u q : ℕ}
    (hu : u < K.n) (hq : q ∈ freshClique K.n k) :
    (augCliqueGraph K Ω k).adj.Adj u q ↔ u ∈ Ω := by
  rw [mem_freshClique_iff] at hq
  constructor
  · rintro ⟨_, e, he, hj⟩
    simp only [augCliqueGraph, List.mem_append] at he
    rcases he with (he | he) | he
    · have := hK e he
      rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    · rw [mem_cliqueEdges_iff] at he
      obtain ⟨i, j, _, _, rfl⟩ := he
      rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    · rw [mem_joinEdges_iff] at he
      obtain ⟨i, _, w, hw, rfl⟩ := he
      rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · omega
      · dsimp only at h2; rwa [← h2]
  · intro huΩ
    refine ⟨by omega, (q, u), ?_, Or.inr ⟨rfl, rfl⟩⟩
    simp only [augCliqueGraph, List.mem_append]
    right
    rw [mem_joinEdges_iff]
    exact ⟨q - K.n, by omega, u, huΩ, by ext; (dsimp; omega); rfl⟩

/-! ## Omitted component neighbourhoods and the linked-bag property -/

/-- The neighbourhood in `R` of the connected component of `K - R` containing `w`.
(Empty when `w ≥ K.n` or `w ∈ R`.) -/
noncomputable def omittedCompNbrs (K : Graph) (R : Finset ℕ) (w : ℕ) : Finset ℕ := by
  classical
  exact R.filter fun x =>
    ∃ (hw : w < K.n ∧ w ∉ R) (w' : ℕ) (hw' : w' < K.n ∧ w' ∉ R),
      (K.adj.induce {v : ℕ | v < K.n ∧ v ∉ R}).Reachable ⟨w, hw⟩ ⟨w', hw'⟩ ∧
      K.adj.Adj w' x

theorem mem_omittedCompNbrs_iff {K : Graph} {R : Finset ℕ} {w x : ℕ}
    (hw : w < K.n ∧ w ∉ R) :
    x ∈ omittedCompNbrs K R w ↔
      x ∈ R ∧ ∃ (w' : ℕ) (hw' : w' < K.n ∧ w' ∉ R),
        (K.adj.induce {v : ℕ | v < K.n ∧ v ∉ R}).Reachable ⟨w, hw⟩ ⟨w', hw'⟩ ∧
        K.adj.Adj w' x := by
  classical
  simp only [omittedCompNbrs, Finset.mem_filter]
  constructor
  · rintro ⟨hxR, _, w', hw', hr, hadj⟩
    exact ⟨hxR, w', hw', hr, hadj⟩
  · rintro ⟨hxR, w', hw', hr, hadj⟩
    exact ⟨hxR, hw, w', hw', hr, hadj⟩

theorem omittedCompNbrs_eq_of_reachable {K : Graph} {R : Finset ℕ}
    {w₁ w₂ : ℕ} (hw₁ : w₁ < K.n ∧ w₁ ∉ R) (hw₂ : w₂ < K.n ∧ w₂ ∉ R)
    (hr : (K.adj.induce {v : ℕ | v < K.n ∧ v ∉ R}).Reachable ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩) :
    omittedCompNbrs K R w₁ = omittedCompNbrs K R w₂ := by
  ext x
  rw [mem_omittedCompNbrs_iff hw₁, mem_omittedCompNbrs_iff hw₂]
  constructor
  · rintro ⟨hxR, w', hw', h1, hadj⟩
    exact ⟨hxR, w', hw', hr.symm.trans h1, hadj⟩
  · rintro ⟨hxR, w', hw', h2, hadj⟩
    exact ⟨hxR, w', hw', hr.trans h2, hadj⟩

/-- The property of the linked bag `R` in Lemma 8.2(a):
* `Ω ⊆ R ⊆ V(K)`;
* every omitted component of `K - R` has fewer than `k` neighbours in `R`;
* any subset `S ⊆ R` of size at most `k` has `|S|` pairwise vertex-disjoint paths in `K` to
  distinct society vertices of `Ω` (allowing length zero). -/
def IsLinkedBag (K : Graph) (Ω R : Finset ℕ) (k : ℕ) : Prop :=
  Ω ⊆ R ∧ R ⊆ Finset.range K.n ∧
  (∀ w < K.n, w ∉ R → (omittedCompNbrs K R w).card < k) ∧
  (∀ S : Finset ℕ, S ⊆ R → S.card ≤ k → K.HasDisjointPaths S Ω S.card)

/-! ## Part (a): extracting `R` from a `k`-lean decomposition of `augCliqueGraph` -/

/-- Stopping a path in `augCliqueGraph K Ω k` from an original vertex `a < K.n` to a fresh vertex
`b ≥ K.n` at its first visit to `Ω` yields a path in `K` from `a` to some `z ∈ Ω` whose support is
a subset of the original path's support (proof of Lemma 8.2). -/
private lemma stop_at_first_omega {K : Graph} (hK : K.IsValid) {Ω : List ℕ}
    (hΩ : ∀ v ∈ Ω, v < K.n) {k : ℕ} {a b : ℕ} (ha : a < K.n) (hb : K.n ≤ b)
    (p : (augCliqueGraph K Ω k).adj.Walk a b) (hp : p.IsPath) :
    ∃ (z : ℕ) (_ : z ∈ Ω.toFinset) (p' : K.adj.Walk a z),
      p'.IsPath ∧ ∀ v ∈ p'.support, v ∈ p.support := by
  induction p with
  | nil => omega
  | @cons x y c hxy q ih =>
    by_cases hxΩ : x ∈ Ω
    · exact ⟨x, List.mem_toFinset.mpr hxΩ, .nil, SimpleGraph.Walk.IsPath.nil,
        fun v hv => by
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hv
          simp [hv]⟩
    · have hy_lt_n' : y < K.n + k := ((augCliqueGraph_isValid hK hΩ k).adj_lt hxy).2
      have hy_lt : y < K.n := by
        by_contra hge
        push Not at hge
        have hy_fresh : y ∈ freshClique K.n k := mem_freshClique_iff.mpr ⟨hge, hy_lt_n'⟩
        exact hxΩ ((augCliqueGraph_adj_old_fresh hK ha hy_fresh).mp hxy)
      have hxy_K : K.adj.Adj x y := (augCliqueGraph_adj_old_old hK ha hy_lt).mp hxy
      obtain ⟨z, hzΩ, q', hq'_path, hq'_sub⟩ := ih hy_lt hb hp.of_cons
      have hx_not_q : x ∉ q.support := by
        have hnd := hp.support_nodup
        rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1
      have hx_not_q' : x ∉ q'.support := fun h => hx_not_q (hq'_sub x h)
      refine ⟨z, hzΩ, SimpleGraph.Walk.cons hxy_K q',
        SimpleGraph.Walk.IsPath.cons hq'_path hx_not_q', fun v hv => ?_⟩
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hv ⊢
      rcases hv with rfl | hv
      · exact Or.inl rfl
      · exact Or.inr (hq'_sub v hv)

/-- **Core extraction lemma for Lemma 8.2(a)** (proof):
in any `k`-lean tree decomposition `D` of `augCliqueGraph K Ω k` (`k ≥ 1`), the fresh `k`-clique
`freshClique K.n k` is contained in a unique bag `t`, and deleting the fresh vertices from
`D.bag t` yields a set `R` satisfying `IsLinkedBag K Ω.toFinset R k`.

Used both to prove `lemma_8_2_a` (via `exists_isLean`) and to prove correctness of the linear-time
word-RAM program in `MinorDecomp/Society/LinkedBagAlgo.lean`. -/
theorem linkedBag_of_isLean {K : Graph} (hK : K.IsValid) {Ω : List ℕ}
    (hΩ : ∀ v ∈ Ω, v < K.n) {k : ℕ} (hk : 1 ≤ k) {D : TreeDecomp}
    (hlean : D.IsLean (augCliqueGraph K Ω k) k) :
    (∃! t : Fin D.k, freshClique K.n k ⊆ D.bag t.1) ∧
    ∀ t : Fin D.k, freshClique K.n k ⊆ D.bag t.1 →
      IsLinkedBag K Ω.toFinset (D.bag t.1 \ freshClique K.n k) k := by
  have hTD : D.IsTreeDecomposition (augCliqueGraph K Ω k) := hlean.1
  have hTree : D.tree.IsTree := hTD.2.2.1
  have hvalid' : (augCliqueGraph K Ω k).IsValid := augCliqueGraph_isValid hK hΩ k
  -- Uniqueness: two distinct bags containing `freshClique K.n k` would force an adhesion of size `≥ k`.
  have huniq : ∀ t₁ t₂ : Fin D.k,
      freshClique K.n k ⊆ D.bag t₁.1 → freshClique K.n k ⊆ D.bag t₂.1 → t₁ = t₂ := by
    intro t₁ t₂ h₁ h₂
    by_contra hne
    obtain ⟨p, hp, _⟩ := hTree.existsUnique_path t₁ t₂
    cases p with
    | nil => exact hne rfl
    | @cons _ u _ hadj q =>
      have hsub : freshClique K.n k ⊆ D.bag t₁.1 ∩ D.bag u.1 := by
        intro v hv
        have hv_lt : v < (augCliqueGraph K Ω k).n := (mem_freshClique_iff.mp hv).2
        have hconn_v := hTD.2.2.2.2.2.2.2 v hv_lt
        have hp_eq : SimpleGraph.Walk.cons hadj q = treePath hTree t₁ t₂ :=
          treePath_unique hTree hp
        have hu_on : u ∈ (treePath hTree t₁ t₂).support := by
          rw [← hp_eq]; simp [SimpleGraph.Walk.support_cons]
        have hu_mem : u ∈ {s : Fin D.k | v ∈ D.bag s.1} :=
          treePath_subset_of_connected_induce hTree hconn_v (h₁ hv) (h₂ hv) u hu_on
        exact Finset.mem_inter.mpr ⟨h₁ hv, hu_mem⟩
      have hcard : k ≤ (D.bag t₁.1 ∩ D.bag u.1).card := by
        rw [← card_freshClique K.n k]
        exact Finset.card_le_card hsub
      have hlt : (D.bag t₁.1 ∩ D.bag u.1).card < k := hlean.2.1 t₁ u hadj
      omega
  -- Existence: `freshClique K.n k` is a clique in `augCliqueGraph K Ω k`.
  obtain ⟨r⟩ := hTree.connected.nonempty
  have hQ_lt : ∀ v ∈ freshClique K.n k, v < (augCliqueGraph K Ω k).n := fun v hv =>
    (mem_freshClique_iff.mp hv).2
  have hQ_clq : ∀ u ∈ freshClique K.n k, ∀ v ∈ freshClique K.n k, u ≠ v →
      (augCliqueGraph K Ω k).adj.Adj u v := fun _ hu _ hv hne =>
    augCliqueGraph_adj_fresh_fresh hu hv hne
  let tStar : Fin D.k := cliqueOwner hTD r (freshClique K.n k) hQ_lt
  have htStar : freshClique K.n k ⊆ D.bag tStar.1 :=
    (clique_subset_cliqueOwner hTD r hQ_lt hQ_clq).1
  refine ⟨⟨tStar, htStar, fun t ht => huniq t tStar ht htStar⟩, ?_⟩
  intro t ht
  set R : Finset ℕ := D.bag t.1 \ freshClique K.n k
  -- 1. `Ω.toFinset ⊆ R`
  have hΩR : Ω.toFinset ⊆ R := by
    intro x hx
    have hxΩ : x ∈ Ω := List.mem_toFinset.mp hx
    have hx_lt : x < K.n := hΩ x hxΩ
    have hxQ_lt : ∀ v ∈ insert x (freshClique K.n k), v < (augCliqueGraph K Ω k).n := by
      intro v hv
      rcases Finset.mem_insert.mp hv with h | hv
      · rw [h]; change x < K.n + k; omega
      · exact hQ_lt v hv
    have hxQ_clq : ∀ u ∈ insert x (freshClique K.n k), ∀ v ∈ insert x (freshClique K.n k),
        u ≠ v → (augCliqueGraph K Ω k).adj.Adj u v := by
      intro u hu v hv hne
      rcases Finset.mem_insert.mp hu with hu_eq | hu <;>
        rcases Finset.mem_insert.mp hv with hv_eq | hv
      · exact absurd (hu_eq.trans hv_eq.symm) hne
      · rw [hu_eq]; exact (augCliqueGraph_adj_old_fresh hK hx_lt hv).mpr hxΩ
      · rw [hv_eq]; exact ((augCliqueGraph_adj_old_fresh hK hx_lt hu).mpr hxΩ).symm
      · exact augCliqueGraph_adj_fresh_fresh hu hv hne
    let t_x := cliqueOwner hTD r (insert x (freshClique K.n k)) hxQ_lt
    have ht_x : insert x (freshClique K.n k) ⊆ D.bag t_x.1 :=
      (clique_subset_cliqueOwner hTD r hxQ_lt hxQ_clq).1
    have hQ_tx : freshClique K.n k ⊆ D.bag t_x.1 :=
      (Finset.subset_insert x _).trans ht_x
    have hteq : t_x = t := huniq t_x t hQ_tx ht
    have hx_bag : x ∈ D.bag t.1 := hteq ▸ ht_x (Finset.mem_insert_self x _)
    exact Finset.mem_sdiff.mpr ⟨hx_bag, fun hmem => by have := (mem_freshClique_iff.mp hmem).1; omega⟩
  -- 2. `R ⊆ Finset.range K.n`
  have hR_range : R ⊆ Finset.range K.n := by
    intro v hv
    rw [Finset.mem_sdiff] at hv
    have hv_lt : v < K.n + k := hTD.2.2.2.2.1 t v hv.1
    rw [Finset.mem_range]
    by_contra hge
    push Not at hge
    exact hv.2 (mem_freshClique_iff.mpr ⟨hge, hv_lt⟩)
  -- 3. Every component off `R` attaches within one adhesion of `t`, hence has `< k` neighbours.
  have hcomp : ∀ w < K.n, w ∉ R → (omittedCompNbrs K R w).card < k := by
    classical
    intro w hw_lt hw_notR
    have hw : w < K.n ∧ w ∉ R := ⟨hw_lt, hw_notR⟩
    let C : Finset ℕ := (Finset.range K.n).filter fun u =>
      ∃ hu : u < K.n ∧ u ∉ R,
        (K.adj.induce {v : ℕ | v < K.n ∧ v ∉ R}).Reachable ⟨w, hw⟩ ⟨u, hu⟩
    have hCU : C ⊆ Finset.range (augCliqueGraph K Ω k).n := by
      intro u hu
      have hu_lt := Finset.mem_range.mp (Finset.mem_filter.mp hu).1
      exact Finset.mem_range.mpr (show u < K.n + k by omega)
    have hdisj : Disjoint C (D.bag t.1) := by
      rw [Finset.disjoint_left]
      intro u hu hu_bag
      obtain ⟨hu_r, ⟨hu_lt, hu_notR⟩, _⟩ := Finset.mem_filter.mp hu
      have hu_notQ : u ∉ freshClique K.n k := fun hq => by
        have := (mem_freshClique_iff.mp hq).1; omega
      exact hu_notR (Finset.mem_sdiff.mpr ⟨hu_bag, hu_notQ⟩)
    have hwC : w ∈ C :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hw_lt, hw, SimpleGraph.Reachable.refl _⟩
    have hCconn : ((augCliqueGraph K Ω k).adj.induce (C : Set ℕ)).Connected := by
      refine { preconnected := fun a b => ?_, nonempty := ⟨⟨w, hwC⟩⟩ }
      obtain ⟨_, ha, hra⟩ := Finset.mem_filter.mp a.2
      obtain ⟨_, hb, hrb⟩ := Finset.mem_filter.mp b.2
      obtain ⟨p⟩ := hra.symm.trans hrb
      have hmap : ∀ {x y : {v : ℕ // v < K.n ∧ v ∉ R}}
          (q : (K.adj.induce {v : ℕ | v < K.n ∧ v ∉ R}).Walk x y),
          (K.adj.induce {v : ℕ | v < K.n ∧ v ∉ R}).Reachable ⟨w, hw⟩ x →
          ∃ hxC : x.1 ∈ C, ∃ hyC : y.1 ∈ C,
            ((augCliqueGraph K Ω k).adj.induce (C : Set ℕ)).Reachable ⟨x.1, hxC⟩ ⟨y.1, hyC⟩ := by
        intro x y q hwx
        induction q with
        | @nil u =>
          have huC : u.1 ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr u.2.1, u.2, hwx⟩
          exact ⟨huC, huC, SimpleGraph.Reachable.refl _⟩
        | @cons u v d huv q' ih =>
          have huC : u.1 ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr u.2.1, u.2, hwx⟩
          have hwv : (K.adj.induce {v : ℕ | v < K.n ∧ v ∉ R}).Reachable ⟨w, hw⟩ v :=
            hwx.trans huv.reachable
          obtain ⟨hvC, hdC, hr'⟩ := ih hwv
          have huv' : ((augCliqueGraph K Ω k).adj.induce (C : Set ℕ)).Adj ⟨u.1, huC⟩ ⟨v.1, hvC⟩ :=
            (augCliqueGraph_adj_old_old hK u.2.1 v.2.1).mpr huv
          exact ⟨huC, hdC, huv'.reachable.trans hr'⟩
      obtain ⟨haC, hbC, hrab⟩ := hmap p hra
      exact hrab
    have hD_ind := hTD.toInduced
    obtain ⟨u, htu, hbr⟩ := exists_branch_of_connected_outside_bag hTree
      hD_ind.2.2.2.2.2.1 hD_ind.2.2.2.2.2.2.1 hD_ind.2.2.2.2.2.2.2
      t hCU hdisj ⟨w, hwC⟩ hCconn
    have hnbr_sub : omittedCompNbrs K R w ⊆ D.bag t.1 ∩ D.bag u.1 := by
      intro x hx
      rw [mem_omittedCompNbrs_iff hw] at hx
      obtain ⟨hxR, w', hw', hrw', hadj⟩ := hx
      have hx_bag_t : x ∈ D.bag t.1 := (Finset.mem_sdiff.mp hxR).1
      have hx_lt : x < K.n := Finset.mem_range.mp (hR_range hxR)
      have hw'C : w' ∈ C :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hw'.1, hw', hrw'⟩
      have hadj' : (augCliqueGraph K Ω k).adj.Adj w' x :=
        (augCliqueGraph_adj_old_old hK hw'.1 hx_lt).mpr hadj
      obtain ⟨s, hs_w', hs_x⟩ := hD_ind.2.2.2.2.2.2.1 w' (hCU hw'C) x
        (Finset.mem_range.mpr (show x < K.n + k by omega)) hadj'
      have hs_br : s ∈ treeBranch D.tree t u := hbr w' hw'C s hs_w'
      have hx_lt' : x < (augCliqueGraph K Ω k).n := show x < K.n + k by omega
      obtain ⟨wpath⟩ := hTD.2.2.2.2.2.2.2 x hx_lt' ⟨t, hx_bag_t⟩ ⟨s, hs_x⟩
      let wpath' : D.tree.Walk t s := wpath.map (SimpleGraph.Embedding.induce _).toHom
      have ht_br : t ∈ treeBranch D.tree u t := adj_mem_treeBranch hTree htu.symm
      obtain ⟨_, hu_supp⟩ := mem_support_of_walk_across_edge hTree htu ht_br hs_br wpath'
      have hx_bag_u : x ∈ D.bag u.1 := mem_of_mem_support_map_induce wpath hu_supp
      exact Finset.mem_inter.mpr ⟨hx_bag_t, hx_bag_u⟩
    exact lt_of_le_of_lt (Finset.card_le_card hnbr_sub) (hlean.2.1 t u htu)
  -- 4. Disjoint paths from any `S ⊆ R` with `S.card ≤ k` to `Ω.toFinset`.
  have hlink : ∀ S : Finset ℕ, S ⊆ R → S.card ≤ k → K.HasDisjointPaths S Ω.toFinset S.card := by
    intro S hSR hSk
    let Q' : Finset ℕ := freshClique K.n S.card
    have hS_bag : S ⊆ D.bag t.1 := hSR.trans Finset.sdiff_subset
    have hQ'_bag : Q' ⊆ D.bag t.1 := (freshClique_mono hSk).trans ht
    have hQ'_card : Q'.card = S.card := card_freshClique K.n S.card
    obtain ⟨P, hdisj⟩ :=
      hlean.hasDisjointPaths_same_bag_equal t hS_bag hQ'_bag hSk rfl hQ'_card
    have hex : ∀ i : Fin S.card,
        ∃ P' : K.XYPath S Ω.toFinset, ∀ v ∈ P'.walk.support, v ∈ (P i).walk.support := by
      intro i
      have ha : (P i).start < K.n := Finset.mem_range.mp (hR_range (hSR (P i).start_mem))
      have hb : K.n ≤ (P i).finish := (mem_freshClique_iff.mp (P i).finish_mem).1
      obtain ⟨z, hzΩ, p', hp'_path, hp'_sub⟩ :=
        stop_at_first_omega hK hΩ ha hb (P i).walk (P i).isPath
      exact ⟨⟨(P i).start, z, (P i).start_mem, hzΩ, p', hp'_path⟩, hp'_sub⟩
    choose P' hP'_sub using hex
    refine ⟨P', fun i j hij v hvi hvj => hdisj i j hij v (hP'_sub i v hvi) (hP'_sub j v hvj)⟩
  exact ⟨hΩR, hR_range, hcomp, hlink⟩

/-- **Lemma 8.2(a)** (Section 8):
Given a valid graph `K`, `Ω ⊆ V(K)` and `k ≥ 1`, there exists `R ⊇ Ω` such that every component
of `K - R` has fewer than `k` neighbours in `R` and any at most `k` society vertices of `R` have
disjoint paths in `K` to distinct society vertices of `Ω` (allowing length zero). -/
theorem lemma_8_2_a {K : Graph} (hK : K.IsValid) {Ω : Finset ℕ} (hΩ : Ω ⊆ Finset.range K.n)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ R : Finset ℕ, IsLinkedBag K Ω R k := by
  have hΩ_list : ∀ v ∈ Ω.toList, v < K.n := fun v hv =>
    Finset.mem_range.mp (hΩ (Finset.mem_toList.mp hv))
  obtain ⟨D, hlean⟩ := exists_isLean (augCliqueGraph_isValid hK hΩ_list k) hk
  obtain ⟨⟨t, ht, _⟩, hbag⟩ := linkedBag_of_isLean hK hΩ_list hk hlean
  have hlink := hbag t ht
  rw [Finset.toList_toFinset] at hlink
  exact ⟨D.bag t.1 \ freshClique K.n k, hlink⟩

/-! ## Part (b): completing `≤ 3`-terminal neighbourhoods preserves exact intersections with `R` -/

/-- Along a walk in `K[A]` starting outside `R` and ending in `R`, extract the first re-entry into
`R`: the preceding vertex `w_last` is reachable from the start inside `K - R`, is adjacent to the
entry vertex `z ∈ A ∩ R`, and the remaining suffix is strictly shorter. -/
private lemma first_entry_in_R {K : Graph} {R A : Finset ℕ}
    (hA : A ⊆ Finset.range K.n) {a y : (A : Set ℕ)}
    (ha_notR : a.1 ∉ R) (hyR : y.1 ∈ R)
    (q : (K.adj.induce (A : Set ℕ)).Walk a y) :
    ∃ (w_last z : (A : Set ℕ)) (hw_last : w_last.1 ∉ R) (_ : z.1 ∈ R)
      (q_tail : (K.adj.induce (A : Set ℕ)).Walk z y),
      (K.adj.induce {v : ℕ | v < K.n ∧ v ∉ R}).Reachable
        ⟨a.1, Finset.mem_range.mp (hA a.2), ha_notR⟩
        ⟨w_last.1, Finset.mem_range.mp (hA w_last.2), hw_last⟩ ∧
      K.adj.Adj w_last.1 z.1 ∧ q_tail.length < q.length := by
  induction q with
  | nil => exact absurd hyR ha_notR
  | @cons u v d huv q' ih =>
    by_cases hvR : v.1 ∈ R
    · exact ⟨u, v, ha_notR, hvR, q', SimpleGraph.Reachable.refl _, huv, Nat.lt_succ_self _⟩
    · obtain ⟨w_last, z, hw_last, hzR, q_tail, hr, hadj, hlen⟩ := ih hvR hyR
      have hstep : (K.adj.induce {x : ℕ | x < K.n ∧ x ∉ R}).Adj
          ⟨u.1, Finset.mem_range.mp (hA u.2), ha_notR⟩
          ⟨v.1, Finset.mem_range.mp (hA v.2), hvR⟩ := huv
      exact ⟨w_last, z, hw_last, hzR, q_tail,
        hstep.reachable.trans hr, hadj, Nat.lt_succ_of_lt hlen⟩

/-- **Lemma 8.2(b), restriction (shortcutting) direction**:
for any connected subset `A ⊆ V(K)` meeting `R`, its intersection `A ∩ R` is connected in the
torso `completedGraph K R` (proof of Lemma 8.2: "Shortcut excursions to restrict a
forest to `R`"). -/
theorem lemma_8_2_b_restrict {K : Graph} (_hK : K.IsValid) {R A : Finset ℕ}
    (hA : A ⊆ Finset.range K.n) (hconn : K.IsConnectedSet (A : Set ℕ))
    (hne : (A ∩ R).Nonempty) :
    ((setTorso K R).induce ((A ∩ R : Finset ℕ) : Set ℕ)).Connected := by
  obtain ⟨v₀, hv₀⟩ := hne
  refine { preconnected := fun x y => ?_, nonempty := ⟨⟨v₀, hv₀⟩⟩ }
  have hxA : x.1 ∈ (A : Set ℕ) := (Finset.mem_inter.mp x.2).1
  have hyA : y.1 ∈ (A : Set ℕ) := (Finset.mem_inter.mp y.2).1
  have hxR : x.1 ∈ R := (Finset.mem_inter.mp x.2).2
  have hyR : y.1 ∈ R := (Finset.mem_inter.mp y.2).2
  obtain ⟨p⟩ := hconn.preconnected ⟨x.1, hxA⟩ ⟨y.1, hyA⟩
  suffices h : ∀ n : ℕ, ∀ a : (A : Set ℕ), ∀ haR : a.1 ∈ R,
      ∀ q : (K.adj.induce (A : Set ℕ)).Walk a ⟨y.1, hyA⟩, q.length ≤ n →
      ((setTorso K R).induce ((A ∩ R : Finset ℕ) : Set ℕ)).Reachable
        ⟨a.1, Finset.mem_inter.mpr ⟨a.2, haR⟩⟩ y by
    exact h p.length ⟨x.1, hxA⟩ hxR p le_rfl
  intro n
  induction n with
  | zero =>
    intro a haR q hlen
    cases q with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro a haR q hlen
    cases q with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons _ v _ huv q' =>
      by_cases hvR : v.1 ∈ R
      · have hadj : ((setTorso K R).induce ((A ∩ R : Finset ℕ) : Set ℕ)).Adj
            ⟨a.1, Finset.mem_inter.mpr ⟨a.2, haR⟩⟩ ⟨v.1, Finset.mem_inter.mpr ⟨v.2, hvR⟩⟩ :=
          ⟨K.adj.ne_of_adj huv, haR, hvR, Or.inl huv⟩
        exact hadj.reachable.trans (ih v hvR q' (by simp at hlen; omega))
      · obtain ⟨w_last, z, hw_last, hzR, q_tail, hr, hadj_wz, hlt⟩ :=
          first_entry_in_R hA hvR hyR q'
        have htail_le : q_tail.length ≤ n := by simp at hlen; omega
        have hrest := ih z hzR q_tail htail_le
        by_cases huz : a.1 = z.1
        · have heq : (⟨a.1, Finset.mem_inter.mpr ⟨a.2, haR⟩⟩ : ((A ∩ R : Finset ℕ) : Set ℕ)) =
              ⟨z.1, Finset.mem_inter.mpr ⟨z.2, hzR⟩⟩ := Subtype.ext huz
          rw [heq]; exact hrest
        · have hadj : ((setTorso K R).induce ((A ∩ R : Finset ℕ) : Set ℕ)).Adj
              ⟨a.1, Finset.mem_inter.mpr ⟨a.2, haR⟩⟩ ⟨z.1, Finset.mem_inter.mpr ⟨z.2, hzR⟩⟩ :=
            ⟨huz, haR, hzR, Or.inr ⟨v.1, ⟨Finset.mem_range.mp (hA v.2), hvR⟩,
              w_last.1, ⟨Finset.mem_range.mp (hA w_last.2), hw_last⟩, hr, huv.symm, hadj_wz⟩⟩
          exact hadj.reachable.trans hrest

/-- **Lemma 8.2(b), lifting direction**:
if every omitted component of `K - R` has at most three neighbours in `R`, then any family
`(I i)_{i : ι}` of pairwise disjoint subsets of `R` that are each connected in `completedGraph K R`
lifts to a family `(A i)_{i : ι}` of pairwise disjoint connected subsets of `V(K)` with exact
intersections `A i ∩ R = I i` (proof of Lemma 8.2). -/
theorem lemma_8_2_b_lift {K : Graph} (_hK : K.IsValid) {R : Finset ℕ}
    (hR : R ⊆ Finset.range K.n)
    (h3 : ∀ w < K.n, w ∉ R → (omittedCompNbrs K R w).card ≤ 3)
    {ι : Type*} {I : ι → Finset ℕ}
    (hIR : ∀ i, I i ⊆ R)
    (hconn : ∀ i, ((setTorso K R).induce (I i : Set ℕ)).Connected)
    (hdisj : Pairwise fun i j => Disjoint (I i) (I j)) :
    ∃ A : ι → Finset ℕ,
      (∀ i, A i ⊆ Finset.range K.n ∧ K.IsConnectedSet (A i : Set ℕ) ∧ A i ∩ R = I i) ∧
      Pairwise fun i j => Disjoint (A i) (A j) := by
  classical
  -- For each distinct neighbourhood `N ⊆ R` realized by some omitted component, choose one
  -- supplying component vertex `rep N`.
  let hasSup (N : Finset ℕ) : Prop :=
    ∃ w : ℕ, w < K.n ∧ w ∉ R ∧ omittedCompNbrs K R w = N
  let compOf (w : ℕ) : Finset ℕ := (Finset.range K.n).filter fun u =>
    ∃ (hw : w < K.n ∧ w ∉ R) (hu : u < K.n ∧ u ∉ R),
      (K.adj.induce {v : ℕ | v < K.n ∧ v ∉ R}).Reachable ⟨w, hw⟩ ⟨u, hu⟩
  let supComp (N : Finset ℕ) : Finset ℕ :=
    if h : hasSup N then compOf (Classical.choose h) else ∅
  -- A neighbourhood `N` is used by `i` iff `N` has a supplying component and contains two distinct
  -- vertices of `I i`.
  let uses (i : ι) (N : Finset ℕ) : Prop :=
    hasSup N ∧ ∃ u ∈ I i, ∃ v ∈ I i, u ≠ v ∧ u ∈ N ∧ v ∈ N
  -- Key 3-terminal property: no two distinct indices `i ≠ j` can both use the same neighbourhood
  -- `N`
  -- ("Two trees using that clique would need four distinct terminals").
  have huses_uniq : ∀ {i j : ι} {N : Finset ℕ}, uses i N → uses j N → i = j := by
    intro i j N ⟨hsup, u₁, hu₁, v₁, hv₁, hne₁, hu₁N, hv₁N⟩ ⟨_, u₂, hu₂, v₂, hv₂, hne₂, hu₂N, hv₂N⟩
    by_contra hij
    have hd := hdisj hij
    obtain ⟨w, hw_lt, hw_notR, hw_eq⟩ := hsup
    have hcard3 : N.card ≤ 3 := hw_eq ▸ h3 w hw_lt hw_notR
    have hsub : ({u₁, v₁, u₂, v₂} : Finset ℕ) ⊆ N := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have h12 : u₁ ≠ u₂ := fun h => Finset.disjoint_left.mp hd hu₁ (h ▸ hu₂)
    have h13 : u₁ ≠ v₂ := fun h => Finset.disjoint_left.mp hd hu₁ (h ▸ hv₂)
    have h22 : v₁ ≠ u₂ := fun h => Finset.disjoint_left.mp hd hv₁ (h ▸ hu₂)
    have h23 : v₁ ≠ v₂ := fun h => Finset.disjoint_left.mp hd hv₁ (h ▸ hv₂)
    have hcard4 : ({u₁, v₁, u₂, v₂} : Finset ℕ).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hne₁, h12, h13]),
          Finset.card_insert_of_notMem (by simp [h22, h23]),
          Finset.card_insert_of_notMem (by simp [hne₂]),
          Finset.card_singleton]
    have hle := Finset.card_le_card hsub
    omega
  -- Basic facts about `supComp N`.
  have hsupComp_sub_range : ∀ N, supComp N ⊆ Finset.range K.n := by
    intro N u hu
    simp only [supComp] at hu
    split_ifs at hu with h
    · exact (Finset.mem_filter.mp hu).1
    · simp at hu
  have hsupComp_notR : ∀ N, ∀ u ∈ supComp N, u ∉ R := by
    intro N u hu
    simp only [supComp] at hu
    split_ifs at hu with h
    · obtain ⟨_, _, hu', _⟩ := Finset.mem_filter.mp hu
      exact hu'.2
    · simp at hu
  have hsupComp_nbrs : ∀ N, ∀ u ∈ supComp N, omittedCompNbrs K R u = N := by
    intro N u hu
    simp only [supComp] at hu
    split_ifs at hu with h
    · obtain ⟨_, hw, hu', hr⟩ := Finset.mem_filter.mp hu
      have hspec := Classical.choose_spec h
      rw [← hspec.2.2]
      exact (omittedCompNbrs_eq_of_reachable hw hu' hr).symm
    · simp at hu
  -- Define `A i` as `I i` together with the supplying components of all neighbourhoods used by `i`.
  let A : ι → Finset ℕ := fun i =>
    I i ∪ (R.powerset.filter fun N => uses i N).biUnion supComp
  refine ⟨A, ?_, ?_⟩
  · intro i
    have hAi_range : A i ⊆ Finset.range K.n := by
      intro u hu
      rcases Finset.mem_union.mp hu with huI | huB
      · exact hR (hIR i huI)
      · rw [Finset.mem_biUnion] at huB
        obtain ⟨N, _, huN⟩ := huB
        exact hsupComp_sub_range N huN
    have hAi_inter : A i ∩ R = I i := by
      ext u
      simp only [Finset.mem_inter, A, Finset.mem_union, Finset.mem_biUnion]
      constructor
      · rintro ⟨huI | ⟨N, _, huN⟩, huR⟩
        · exact huI
        · exact absurd huR (hsupComp_notR N u huN)
      · intro huI
        exact ⟨Or.inl huI, hIR i huI⟩
    -- Prove connectivity of `K[A i]`.
    have hAi_conn : K.IsConnectedSet (A i : Set ℕ) := by
      obtain ⟨⟨v₀, hv₀⟩⟩ := (hconn i).nonempty
      have hv₀A : v₀ ∈ (A i : Set ℕ) := Finset.mem_union_left _ hv₀
      -- Helper: any vertex of `supComp N` (for `N` used by `i`) reaches any `x ∈ N ∩ I i` in `K[A i]`.
      have hcomp_to_port : ∀ N (hN : N ∈ R.powerset.filter (fun N => uses i N)),
          ∀ u (hu : u ∈ supComp N), ∀ x (hxI : x ∈ I i), x ∈ N →
            (K.adj.induce (A i : Set ℕ)).Reachable
              ⟨u, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨N, hN, hu⟩)⟩
              ⟨x, Finset.mem_union_left _ hxI⟩ := by
        intro N hN u hu x hxI hxN
        have hN_uses : uses i N := (Finset.mem_filter.mp hN).2
        have hu_lt : u < K.n := Finset.mem_range.mp (hsupComp_sub_range N hu)
        have hu_notR : u ∉ R := hsupComp_notR N u hu
        have hu_nbrs : omittedCompNbrs K R u = N := hsupComp_nbrs N u hu
        have hx_mem : x ∈ omittedCompNbrs K R u := hu_nbrs.symm ▸ hxN
        rw [mem_omittedCompNbrs_iff ⟨hu_lt, hu_notR⟩] at hx_mem
        obtain ⟨_, w', hw', hr_uw', hadj_w'x⟩ := hx_mem
        -- Every vertex on a walk from `u` to `w'` in `K - R` belongs to `supComp N ⊆ A i`.
        have hstep_walk : ∀ {a b : {v : ℕ // v < K.n ∧ v ∉ R}}
            (q : (K.adj.induce {v : ℕ | v < K.n ∧ v ∉ R}).Walk a b)
            (haN : a.1 ∈ supComp N),
            ∃ hbN : b.1 ∈ supComp N,
              (K.adj.induce (A i : Set ℕ)).Reachable
                ⟨a.1, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨N, hN, haN⟩)⟩
                ⟨b.1, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨N, hN, hbN⟩)⟩ := by
          intro a b q haN
          induction q with
          | nil => exact ⟨haN, SimpleGraph.Reachable.refl _⟩
          | @cons p r d hpr q' ih =>
            have hrN : r.1 ∈ supComp N := by
              simp only [supComp] at haN ⊢
              split_ifs at haN ⊢ with h
              · obtain ⟨_, hw, hp', hrp⟩ := Finset.mem_filter.mp haN
                exact Finset.mem_filter.mpr
                  ⟨Finset.mem_range.mpr r.2.1, hw, r.2, hrp.trans hpr.reachable⟩
              · simp at haN
            obtain ⟨hdN, hrest⟩ := ih hrN
            have hstep : (K.adj.induce (A i : Set ℕ)).Adj
                ⟨p.1, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨N, hN, haN⟩)⟩
                ⟨r.1, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨N, hN, hrN⟩)⟩ := hpr
            exact ⟨hdN, hstep.reachable.trans hrest⟩
        obtain ⟨q⟩ := hr_uw'
        obtain ⟨hw'N, hr_A⟩ := hstep_walk q hu
        have hlast : (K.adj.induce (A i : Set ℕ)).Adj
            ⟨w', Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨N, hN, hw'N⟩)⟩
            ⟨x, Finset.mem_union_left _ hxI⟩ := hadj_w'x
        exact hr_A.trans hlast.reachable
      -- Helper: any two vertices in `I i` are reachable in `K[A i]`.
      have hI_reach : ∀ x y : (I i : Set ℕ),
          (K.adj.induce (A i : Set ℕ)).Reachable
            ⟨x.1, Finset.mem_union_left _ x.2⟩ ⟨y.1, Finset.mem_union_left _ y.2⟩ := by
        intro x y
        obtain ⟨p⟩ := (hconn i).preconnected x y
        induction p with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons a b d hab q ih =>
          have hab' : a.1 ≠ b.1 ∧ a.1 ∈ R ∧ b.1 ∈ R ∧
              (K.adj.Adj a.1 b.1 ∨
                ∃ (w₁ : ℕ) (hw₁ : w₁ < K.n ∧ w₁ ∉ R) (w₂ : ℕ) (hw₂ : w₂ < K.n ∧ w₂ ∉ R),
                  (K.adj.induce {v : ℕ | v < K.n ∧ v ∉ R}).Reachable ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ ∧
                  K.adj.Adj w₁ a.1 ∧ K.adj.Adj w₂ b.1) := hab
          have hab_reach : (K.adj.induce (A i : Set ℕ)).Reachable
              ⟨a.1, Finset.mem_union_left _ a.2⟩ ⟨b.1, Finset.mem_union_left _ b.2⟩ := by
            rcases hab'.2.2.2 with hKadj | ⟨w₁, hw₁, w₂, hw₂, hr, h1, h2⟩
            · exact SimpleGraph.Adj.reachable hKadj
            · let N := omittedCompNbrs K R w₁
              have hN_sub : N ⊆ R := Finset.filter_subset _ _
              have hN_sup : hasSup N := ⟨w₁, hw₁.1, hw₁.2, rfl⟩
              have haN : a.1 ∈ N := (mem_omittedCompNbrs_iff hw₁).mpr
                ⟨hab'.2.1, w₁, hw₁, SimpleGraph.Reachable.refl _, h1⟩
              have hbN : b.1 ∈ N := (mem_omittedCompNbrs_iff hw₁).mpr
                ⟨hab'.2.2.1, w₂, hw₂, hr, h2⟩
              have hN_uses : uses i N := ⟨hN_sup, a.1, a.2, b.1, b.2, hab'.1, haN, hbN⟩
              have hN_mem : N ∈ R.powerset.filter (fun N => uses i N) :=
                Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hN_sub, hN_uses⟩
              let w0 := Classical.choose hN_sup
              have hw0_spec := Classical.choose_spec hN_sup
              have hw0_mem : w0 ∈ supComp N := by
                simp only [supComp, hN_sup, ↓reduceDIte, compOf, Finset.mem_filter,
                  Finset.mem_range]
                exact ⟨hw0_spec.1, ⟨hw0_spec.1, hw0_spec.2.1⟩, ⟨hw0_spec.1, hw0_spec.2.1⟩,
                  SimpleGraph.Reachable.refl _⟩
              have hra := hcomp_to_port N hN_mem w0 hw0_mem a.1 a.2 haN
              have hrb := hcomp_to_port N hN_mem w0 hw0_mem b.1 b.2 hbN
              exact hra.symm.trans hrb
          exact hab_reach.trans ih
      -- Every vertex in `A i` reaches `v₀` in `K[A i]`.
      have hto_v₀ : ∀ x : (A i : Set ℕ),
          (K.adj.induce (A i : Set ℕ)).Reachable x ⟨v₀, hv₀A⟩ := by
        intro x
        rcases Finset.mem_union.mp x.2 with hxI | hxB
        · exact hI_reach ⟨x.1, hxI⟩ ⟨v₀, hv₀⟩
        · rw [Finset.mem_biUnion] at hxB
          obtain ⟨N, hN, hxN⟩ := hxB
          obtain ⟨_, u, huI, _, _, _, huN, _⟩ := (Finset.mem_filter.mp hN).2
          exact (hcomp_to_port N hN x.1 hxN u huI huN).trans (hI_reach ⟨u, huI⟩ ⟨v₀, hv₀⟩)
      exact { preconnected := fun x y => (hto_v₀ x).trans (hto_v₀ y).symm,
              nonempty := ⟨⟨v₀, hv₀A⟩⟩ }
    exact ⟨hAi_range, hAi_conn, hAi_inter⟩
  · -- Pairwise disjointness of `A i` and `A j` for `i ≠ j`.
    intro i j hij
    rw [Finset.disjoint_left]
    intro u hui huj
    rcases Finset.mem_union.mp hui with huiI | huiB <;>
      rcases Finset.mem_union.mp huj with hujI | hujB
    · exact Finset.disjoint_left.mp (hdisj hij) huiI hujI
    · rw [Finset.mem_biUnion] at hujB
      obtain ⟨N, _, huN⟩ := hujB
      exact hsupComp_notR N u huN (hIR i huiI)
    · rw [Finset.mem_biUnion] at huiB
      obtain ⟨N, _, huN⟩ := huiB
      exact hsupComp_notR N u huN (hIR j hujI)
    · rw [Finset.mem_biUnion] at huiB hujB
      obtain ⟨N₁, hN₁, huN₁⟩ := huiB
      obtain ⟨N₂, hN₂, huN₂⟩ := hujB
      have hEq : N₁ = N₂ := (hsupComp_nbrs N₁ u huN₁).symm.trans (hsupComp_nbrs N₂ u huN₂)
      subst hEq
      exact hij (huses_uniq (Finset.mem_filter.mp hN₁).2 (Finset.mem_filter.mp hN₂).2)

/-! ## Part (c): four-neighbour property of the torso off `Ω` -/

/-- Open neighbourhood of `U` in the torso `completedGraph K R` on `R`. -/
noncomputable def torsoNbrs (K : Graph) (R U : Finset ℕ) : Finset ℕ := by
  classical
  exact R.filter fun w => w ∉ U ∧ ∃ u ∈ U, (setTorso K R).Adj u w

/-- Shortcutting a family of `k` pairwise vertex-disjoint `(S, Ω)`-paths in `K` (with `S, Ω ⊆ R`)
yields `k` pairwise vertex-disjoint `(S, Ω)`-paths in `setTorso K R` (proof of Lemma 8.2: "The
disjoint links from `R` to `Ω` survive shortcutting"). -/
theorem shortcut_disjointPaths {K : Graph} (hK : K.IsValid) {R S Ω : Finset ℕ}
    (hSR : S ⊆ R) (hΩR : Ω ⊆ R) (hR : R ⊆ Finset.range K.n) {k : ℕ}
    (hP : K.HasDisjointPaths S Ω k) :
    ∃ (start finish : Fin k → ℕ),
      (∀ i, start i ∈ S ∧ finish i ∈ Ω) ∧
      ∃ (W : ∀ i : Fin k, (setTorso K R).Walk (start i) (finish i)),
        (∀ i, (W i).IsPath) ∧
        ∀ i j : Fin k, i ≠ j → ∀ v ∈ (W i).support, v ∉ (W j).support := by
  classical
  obtain ⟨P, hdisj⟩ := hP
  have hex : ∀ i : Fin k,
      ∃ w : (setTorso K R).Walk (P i).start (P i).finish,
        w.IsPath ∧ ∀ v ∈ w.support, v ∈ (P i).walk.support := by
    intro i
    let A : Finset ℕ := (P i).walk.support.toFinset
    have hA_range : A ⊆ Finset.range K.n := by
      intro v hv
      have hv' : v ∈ (P i).walk.support := List.mem_toFinset.mp hv
      have hstart_lt : (P i).start < K.n := Finset.mem_range.mp (hR (hSR (P i).start_mem))
      have hwalk_lt : ∀ {a b : ℕ} (q : K.adj.Walk a b), a < K.n →
          ∀ u ∈ q.support, u < K.n := by
        intro a b q ha u hu
        induction q with
        | nil =>
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hu
          exact hu ▸ ha
        | @cons x y c hxy q' ih =>
          simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hu
          rcases hu with rfl | hu
          · exact ha
          · exact ih (hK.adj_lt hxy).2 hu
      exact Finset.mem_range.mpr (hwalk_lt (P i).walk hstart_lt v hv')
    have hA_conn : K.IsConnectedSet (A : Set ℕ) := by
      have hsA : (P i).start ∈ (A : Set ℕ) :=
        List.mem_toFinset.mpr (P i).walk.start_mem_support
      have hreach_start : ∀ {a b : ℕ} (q : K.adj.Walk a b)
          (hq : ∀ u ∈ q.support, u ∈ (A : Set ℕ))
          (u : ℕ) (hu : u ∈ q.support),
            (K.adj.induce (A : Set ℕ)).Reachable ⟨a, hq a q.start_mem_support⟩ ⟨u, hq u hu⟩ := by
        intro a b q hq u hu
        induction q with
        | nil =>
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hu
          subst hu; exact SimpleGraph.Reachable.refl _
        | @cons x y c hxy q' ih =>
          have hq' : ∀ w ∈ q'.support, w ∈ (A : Set ℕ) := fun w hw => hq w (by simp [hw])
          simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hu
          rcases hu with rfl | hu
          · exact SimpleGraph.Reachable.refl _
          · have hstep : (K.adj.induce (A : Set ℕ)).Adj
                ⟨x, hq x (by simp)⟩ ⟨y, hq y (by simp)⟩ := hxy
            exact hstep.reachable.trans (ih hq' hu)
      refine { preconnected := fun u v => ?_, nonempty := ⟨⟨(P i).start, hsA⟩⟩ }
      have hq : ∀ w ∈ (P i).walk.support, w ∈ (A : Set ℕ) := fun w hw => List.mem_toFinset.mpr hw
      exact (hreach_start (P i).walk hq u.1 (List.mem_toFinset.mp u.2)).symm.trans
        (hreach_start (P i).walk hq v.1 (List.mem_toFinset.mp v.2))
    have hsAR : (P i).start ∈ A ∩ R :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (P i).walk.start_mem_support, hSR (P i).start_mem⟩
    have hfAR : (P i).finish ∈ A ∩ R :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (P i).walk.end_mem_support, hΩR (P i).finish_mem⟩
    have hTconn := lemma_8_2_b_restrict hK hA_range hA_conn ⟨(P i).start, hsAR⟩
    obtain ⟨q⟩ := hTconn.preconnected ⟨(P i).start, hsAR⟩ ⟨(P i).finish, hfAR⟩
    let w0 := (q.map (SimpleGraph.Embedding.induce _).toHom).toPath
    refine ⟨w0.1, w0.2, fun v hv => ?_⟩
    have hv' := SimpleGraph.Walk.support_toPath_subset_support _ hv
    have hvAR : v ∈ (A ∩ R : Finset ℕ) := mem_of_mem_support_map_induce q hv'
    exact List.mem_toFinset.mp (Finset.mem_inter.mp hvAR).1
  choose W hW_path hW_sub using hex
  refine ⟨fun i => (P i).start, fun i => (P i).finish,
    fun i => ⟨(P i).start_mem, (P i).finish_mem⟩, W, hW_path,
    fun i j hij v hvi hvj => hdisj i j hij v (hW_sub i v hvi) (hW_sub j v hvj)⟩

/-- Any walk in `completedGraph K R` starting in `U` and ending outside `U` must visit a vertex of
`torsoNbrs K R U`. -/
private lemma walk_exits_through_torsoNbrs {K : Graph} {R U : Finset ℕ}
    {a b : ℕ} (ha : a ∈ U) (hb : b ∉ U) (w : (setTorso K R).Walk a b) :
    ∃ z ∈ w.support, z ∈ torsoNbrs K R U := by
  classical
  induction w with
  | nil => exact absurd ha hb
  | @cons x y c hxy q ih =>
    by_cases hy : y ∈ U
    · obtain ⟨z, hz, hzN⟩ := ih hy hb
      exact ⟨z, List.mem_cons_of_mem x hz, hzN⟩
    · refine ⟨y, List.mem_cons_of_mem x q.start_mem_support, ?_⟩
      have hxy' : x ≠ y ∧ x ∈ R ∧ y ∈ R ∧ _ := hxy
      simp only [torsoNbrs, Finset.mem_filter]
      exact ⟨hxy'.2.2.1, hy, x, ha, hxy⟩

/-- **Lemma 8.2(c)** (Section 8):
If `Ω ⊆ R ⊆ V(K)` and any at most four society vertices of `R` link disjointly to `Ω` in `K`, then
every nonempty subset `U ⊆ R \ Ω` has at least four neighbours in the torso `completedGraph K R`. -/
theorem lemma_8_2_c {K : Graph} (hK : K.IsValid) {Ω R : Finset ℕ}
    (hΩR : Ω ⊆ R) (hR : R ⊆ Finset.range K.n)
    (hlink : ∀ S : Finset ℕ, S ⊆ R → S.card ≤ 4 → K.HasDisjointPaths S Ω S.card)
    {U : Finset ℕ} (hUne : U.Nonempty) (hUR : U ⊆ R) (hUΩ : Disjoint U Ω) :
    4 ≤ (torsoNbrs K R U).card := by
  classical
  by_contra hlt
  push Not at hlt
  obtain ⟨u₀, hu₀U⟩ := hUne
  let N := torsoNbrs K R U
  have hu₀_notN : u₀ ∉ N := fun h => (Finset.mem_filter.mp h).2.1 hu₀U
  let S : Finset ℕ := insert u₀ N
  have hSR : S ⊆ R := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hvN
    · exact hUR hu₀U
    · exact (Finset.mem_filter.mp hvN).1
  have hScard : S.card ≤ 4 := by
    have hNlt : N.card < 4 := hlt
    rw [Finset.card_insert_of_notMem hu₀_notN]; omega
  obtain ⟨start, finish, hsf, W, _, hdisj⟩ :=
    shortcut_disjointPaths hK hSR hΩR hR (hlink S hSR hScard)
  -- `start : Fin S.card → S` is injective (by pairwise disjointness), hence surjective onto `S`.
  let f : Fin S.card → S := fun i => ⟨start i, (hsf i).1⟩
  have hfinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hEq : start i = start j := congrArg Subtype.val hij
    exact hdisj i j hne (start i) (W i).start_mem_support (by rw [hEq]; exact (W j).start_mem_support)
  have hfsurj : Function.Surjective f :=
    (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq (by simp))).mp hfinj
  obtain ⟨i₀, hi₀⟩ := hfsurj ⟨u₀, Finset.mem_insert_self u₀ N⟩
  have hstart_i₀ : start i₀ = u₀ := congrArg Subtype.val hi₀
  have hfin_notU : finish i₀ ∉ U :=
    Finset.disjoint_right.mp hUΩ (hsf i₀).2
  obtain ⟨z, hz_supp, hzN⟩ :=
    walk_exits_through_torsoNbrs (hstart_i₀.symm ▸ hu₀U) hfin_notU (W i₀)
  obtain ⟨j, hj⟩ := hfsurj ⟨z, Finset.mem_insert_of_mem hzN⟩
  have hstart_j : start j = z := congrArg Subtype.val hj
  have hne : i₀ ≠ j := by
    intro heq
    subst heq
    rw [hstart_i₀] at hstart_j
    exact hu₀_notN (hstart_j ▸ hzN)
  exact hdisj i₀ j hne z hz_supp (hstart_j ▸ (W j).start_mem_support)

end MinorDecomp
