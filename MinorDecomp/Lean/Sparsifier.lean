module

public import MinorDecomp.Lean.Defs
import MinorDecomp.Wram.FastArithHook

/-!
# Nagamochi–Ibaraki `k`-sparsifier (Korhonen, Lemmas 3.7 and 3.8)

This file formalizes the mathematical foundation of the Nagamochi–Ibaraki `k`-sparsifier
([NI92b] H. Nagamochi and T. Ibaraki, *A Linear-Time Algorithm for Finding a Sparse `k`-Connected
Spanning Subgraph of a `k`-Connected Graph*, Algorithmica 7 (1992), 583–596, Lemmas 2.1–2.2 and
Theorem 2.2; [NI08] H. Nagamochi and T. Ibaraki, *Algorithmic Aspects of Graph Connectivity*,
Cambridge University Press, 2008, Section 2.2, Theorem 2.25) as stated in Section 3.5 of Korhonen,
*Linear-Time Algorithms for `k`-Edge-Connected Components, `k`-Lean Tree Decompositions, and More*,
arXiv:2411.02658v1:

* `Graph.IsSpanningSubgraph`, `Graph.IsSparsifier` (`k`-sparsifier, Korhonen Section 3.5), and the
  equivalence with component preservation `cc(G - S) = cc(G' - S)` for `|S| < k`.
* `Graph.IsProperSeparator`, `Graph.ProperConnGe` (`flow*_G(u, v) ≥ k` via proper separators),
  and **Korhonen Lemma 3.8** (`lem:delhighconn`, `Graph.IsSparsifier.properConnGe_of_adj_not_adj`).
* Maximum adjacency orderings (`Graph.IsMAO`), the edge bound `|E(G_k)| ≤ k |V(G)|`
  (`Graph.maoSparsifier_m_le`), the vertex-cut preservation invariant
  (`Graph.maoRank_le_sep_prefix`), and **Nagamochi–Ibaraki [NI92b, Theorem 2.2] / Korhonen
  Lemma 3.7 (mathematics)** (`Graph.isSparsifier_of_isMAO`).

The linear-time `O(‖G‖)` Word-RAM implementation using a bucket queue is in
`MinorDecomp/Lean/SparsifierWram.lean`.
-/

@[expose] public section

namespace MinorDecomp

namespace Graph

/-! ## Spanning subgraphs, `k`-sparsifiers, and proper separators -/

/-- `G'` is a spanning subgraph of `G`: same vertex set `{0, …, G.n - 1}`, valid, and every
adjacency of `G'` is an adjacency of `G`. -/
def IsSpanningSubgraph (G' G : Graph) : Prop :=
  G'.n = G.n ∧ G'.IsValid ∧ ∀ u v, G'.adj.Adj u v → G.adj.Adj u v

/-- **Korhonen, Section 3.5 (`subsec:nagamochiibaraki`):**
> Let `G` be a graph and `k ≥ 1` an integer. We define that a `k`-sparsifier of `G` is a subgraph
> `G'` of `G` so that `V(G') = V(G)` and for any set `S ⊆ V(G)` of size `|S| < k`, it holds that
> `cc(G - S) = cc(G' - S)`. Equivalently, if `(A, B)` is a vertex cut of `G'` of order `< k`, then
> `(A, B)` is a vertex cut of `G`. -/
def IsSparsifier (G : Graph) (k : ℕ) (G' : Graph) : Prop :=
  G'.IsSpanningSubgraph G ∧
  ∀ A B : Finset ℕ, G'.IsSeparation A B → (A ∩ B).card < k → G.IsSeparation A B

/-- Proper `(u, v)`-separator (Korhonen, Section 3.1): a `({u}, {v})`-separator disjoint from
`{u, v}`. -/
def IsProperSeparator (G : Graph) (u v : ℕ) (S : Finset ℕ) : Prop :=
  u ∉ S ∧ v ∉ S ∧ G.IsSeparator {u} {v} S

/-- `flow*_G(u, v) ≥ k` (proper separator form, Korhonen Section 3.1): `u, v` are distinct vertices
of `G` with no proper `(u, v)`-separator of size `< k`. For non-adjacent `u, v`, this agrees with
the maximum number of internally vertex-disjoint `(u, v)`-paths by Menger's theorem. -/
def ProperConnGe (G : Graph) (k u v : ℕ) : Prop :=
  u < G.n ∧ v < G.n ∧ u ≠ v ∧ ∀ S : Finset ℕ, G.IsProperSeparator u v S → k ≤ S.card

lemma ProperConnGe.symm {G : Graph} {k u v : ℕ} (h : G.ProperConnGe k u v) :
    G.ProperConnGe k v u := by
  refine ⟨h.2.1, h.1, h.2.2.1.symm, fun S ⟨hvS, huS, hsep⟩ => h.2.2.2 S ⟨huS, hvS, hsep.1, ?_⟩⟩
  intro a ha b hb p hp
  rw [Finset.mem_singleton] at ha hb; subst a; subst b
  obtain ⟨w, hw, hwS⟩ := hsep.2 v (Finset.mem_singleton_self v) u (Finset.mem_singleton_self u)
    p.reverse hp.reverse
  exact ⟨w, by simpa using hw, hwS⟩

private lemma mem_of_mem_support_map_induce {R : Set ℕ} {G : SimpleGraph ℕ}
    {a b : R} {q : (G.induce R).Walk a b} {w : ℕ}
    (hw : w ∈ (q.map (SimpleGraph.Embedding.induce R).toHom).support) : w ∈ R := by
  induction q with
  | @nil u =>
    simp only [SimpleGraph.Walk.map_nil, SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
    subst hw; exact u.2
  | @cons x y z hxy q' ih =>
    simp only [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hw'
    · exact x.2
    · exact ih hw'

/-- Any separator `S` between `X₁` and `X₂` in a valid graph `G` arises as `A ∩ B` for a vertex
cut `(A, B)` of `G` with `X₁ ⊆ A` and `X₂ ⊆ B` (taking `A` to be `S` plus all vertices reachable
from `X₁ \ S` in `G - S`). -/
theorem exists_isSeparation_of_isSeparator {G : Graph} (hG : G.IsValid) {X₁ X₂ S : Finset ℕ}
    (hX₁ : X₁ ⊆ Finset.range G.n) (hX₂ : X₂ ⊆ Finset.range G.n)
    (hS : G.IsSeparator X₁ X₂ S) :
    ∃ A B : Finset ℕ, G.IsSeparation A B ∧ X₁ ⊆ A ∧ X₂ ⊆ B ∧ A ∩ B = S := by
  classical
  let R : Set ℕ := {x | x < G.n ∧ x ∉ S}
  let reach : ℕ → Prop := fun v =>
    ∃ u ∈ X₁, ∃ hu : u ∈ R, ∃ hv : v ∈ R,
      (G.adj.induce R).Reachable ⟨u, hu⟩ ⟨v, hv⟩
  let A : Finset ℕ := S ∪ (Finset.range G.n).filter reach
  let B : Finset ℕ := S ∪ (Finset.range G.n).filter (fun v => ¬ reach v)
  have hA_sub : A ⊆ Finset.range G.n :=
    Finset.union_subset hS.1 (Finset.filter_subset _ _)
  have hB_sub : B ⊆ Finset.range G.n :=
    Finset.union_subset hS.1 (Finset.filter_subset _ _)
  have hAB_union : A ∪ B = Finset.range G.n := by
    apply Finset.Subset.antisymm (Finset.union_subset hA_sub hB_sub)
    intro v hv
    by_cases hr : reach v
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, hr⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, hr⟩))
  have hAB_inter : A ∩ B = S := by
    apply Finset.Subset.antisymm
    · intro v hv
      rcases Finset.mem_inter.mp hv with ⟨hA, hB⟩
      rcases Finset.mem_union.mp hA with hvS | hAr
      · exact hvS
      · rcases Finset.mem_union.mp hB with hvS | hBr
        · exact hvS
        · exact ((Finset.mem_filter.mp hBr).2 (Finset.mem_filter.mp hAr).2).elim
    · intro v hv
      exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hv, Finset.mem_union_left _ hv⟩
  have hno_edge : ∀ u ∈ A \ B, ∀ v ∈ B \ A, ¬ G.adj.Adj u v := by
    intro u hu v hv hadj
    have huA : u ∈ A := (Finset.mem_sdiff.mp hu).1
    have huB : u ∉ B := (Finset.mem_sdiff.mp hu).2
    have huS : u ∉ S := fun h => huB (Finset.mem_union_left _ h)
    have huR : reach u := by
      rcases Finset.mem_union.mp huA with h | h
      · exact (huS h).elim
      · exact (Finset.mem_filter.mp h).2
    have hvB : v ∈ B := (Finset.mem_sdiff.mp hv).1
    have hvA : v ∉ A := (Finset.mem_sdiff.mp hv).2
    have hvS : v ∉ S := fun h => hvA (Finset.mem_union_left _ h)
    have hv_lt : v < G.n := (hG.adj_lt hadj).2
    have hvNR : ¬ reach v := fun hr =>
      hvA (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv_lt, hr⟩))
    obtain ⟨x, hxX₁, hxR, huR', hrx⟩ := huR
    have hvR' : v ∈ R := ⟨hv_lt, hvS⟩
    have hadjR : (G.adj.induce R).Adj ⟨u, huR'⟩ ⟨v, hvR'⟩ := hadj
    exact hvNR ⟨x, hxX₁, hxR, hvR', hrx.trans hadjR.reachable⟩
  have hX₁A : X₁ ⊆ A := by
    intro u hu
    by_cases huS : u ∈ S
    · exact Finset.mem_union_left _ huS
    · have hu_lt : u < G.n := Finset.mem_range.mp (hX₁ hu)
      have huR : u ∈ R := ⟨hu_lt, huS⟩
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨hX₁ hu, u, hu, huR, huR, SimpleGraph.Reachable.refl _⟩)
  have hX₂B : X₂ ⊆ B := by
    intro v hv
    by_cases hvS : v ∈ S
    · exact Finset.mem_union_left _ hvS
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hX₂ hv, ?_⟩)
      rintro ⟨u, huX₁, huR, hvR, hreach⟩
      obtain ⟨q⟩ := hreach
      let p : G.adj.Walk u v := q.map (SimpleGraph.Embedding.induce R).toHom
      obtain ⟨w, hw, hwS⟩ := (isSeparator_iff_walk.mp hS).2 u huX₁ v hv p
      exact (mem_of_mem_support_map_induce hw).2 hwS
  exact ⟨A, B, ⟨hAB_union, hno_edge⟩, hX₁A, hX₂B, hAB_inter⟩

/-- **Korhonen, Lemma 3.8 (`lem:delhighconn`):**
> Let `G'` be a `k`-sparsifier of `G`. If `uv ∈ E(G) \ E(G')`, then `flow*_{G'}(u, v) ≥ k`. -/
theorem IsSparsifier.properConnGe_of_adj_not_adj {G G' : Graph} {k : ℕ}
    (hG : G.IsValid) (hsp : G.IsSparsifier k G') {u v : ℕ}
    (hadjG : G.adj.Adj u v) (_hnotG' : ¬ G'.adj.Adj u v) :
    G'.ProperConnGe k u v := by
  have hu_lt : u < G'.n := hsp.1.1.symm ▸ (hG.adj_lt hadjG).1
  have hv_lt : v < G'.n := hsp.1.1.symm ▸ (hG.adj_lt hadjG).2
  refine ⟨hu_lt, hv_lt, hadjG.ne, fun S ⟨huS, hvS, hsep⟩ => ?_⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨A, B, hAB', huA, hvB, hAB_eq⟩ :=
    exists_isSeparation_of_isSeparator hsp.1.2.1
      (Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr hu_lt))
      (Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr hv_lt))
      hsep
  have hAB : G.IsSeparation A B := hsp.2 A B hAB' (hAB_eq.symm ▸ hlt)
  have hu_mem : u ∈ A \ B := Finset.mem_sdiff.mpr
    ⟨huA (Finset.mem_singleton_self _), fun huB =>
      huS (hAB_eq ▸ Finset.mem_inter.mpr ⟨huA (Finset.mem_singleton_self _), huB⟩)⟩
  have hv_mem : v ∈ B \ A := Finset.mem_sdiff.mpr
    ⟨hvB (Finset.mem_singleton_self _), fun hvA =>
      hvS (hAB_eq ▸ Finset.mem_inter.mpr ⟨hvA, hvB (Finset.mem_singleton_self _)⟩)⟩
  exact hAB.2 u hu_mem v hv_mem hadjG

/-! ## Maximum adjacency orderings ([NI92b]) -/

/-- The adjacency count `r_a(ord b)` of vertex `ord b` with respect to the prefix `{ord p : p < a}`
of the vertex ordering `ord : Fin G.n ≃ Fin G.n`. -/
noncomputable def maoRank (G : Graph) (ord : Fin G.n ≃ Fin G.n) (a b : Fin G.n) : ℕ := by
  classical
  exact (Finset.univ.filter fun p : Fin G.n => p < a ∧ G.adj.Adj (ord p).1 (ord b).1).card

/-- `ord : Fin G.n ≃ Fin G.n` is a **maximum adjacency ordering (MAO)** of `G`
([NI92b], Algorithmica 7 (1992), Section 2; [NI08], Section 2.2): at each step `a`, the chosen
vertex `ord a` maximizes the number of neighbours among `{ord p : p < a}` over all unvisited
vertices `ord b` (`a ≤ b`). -/
def IsMAO (G : Graph) (ord : Fin G.n ≃ Fin G.n) : Prop :=
  ∀ a b : Fin G.n, a ≤ b → maoRank G ord a b ≤ maoRank G ord a a

lemma maoRank_lt_of_adj (G : Graph) (ord : Fin G.n ≃ Fin G.n) {a₁ a₂ b : Fin G.n}
    (hlt : a₁ < a₂) (hadj : G.adj.Adj (ord a₁).1 (ord b).1) :
    maoRank G ord a₁ b < maoRank G ord a₂ b := by
  classical
  unfold maoRank
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨a₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hadj⟩,
      fun h => lt_irrefl a₁ (Finset.mem_filter.mp h).2.1⟩
  · intro p hp
    have h := (Finset.mem_filter.mp hp).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1.trans hlt, h.2⟩

lemma maoRank_eq_of_eq_left {G : Graph} {ord : Fin G.n ≃ Fin G.n} {a₁ a₂ b : Fin G.n}
    (h1 : G.adj.Adj (ord a₁).1 (ord b).1) (h2 : G.adj.Adj (ord a₂).1 (ord b).1)
    (heq : maoRank G ord a₁ b = maoRank G ord a₂ b) : a₁ = a₂ := by
  rcases lt_trichotomy a₁ a₂ with hlt | rfl | hgt
  · exact absurd heq (ne_of_lt (maoRank_lt_of_adj G ord hlt h1))
  · rfl
  · exact absurd heq (ne_of_gt (maoRank_lt_of_adj G ord hgt h2))

/-! ## Vertex-cut preservation of MAO `k`-sparsifiers ([NI92b, Theorem 2.2]) -/

/-- **Key MAO Vertex-Cut Invariant ([NI92b, Lemma 2.2 / Theorem 2.2]; [NI08, Theorem 2.25]):**
Let `ord` be a maximum adjacency ordering of `G`, and let `G'` be a spanning subgraph of `G`
containing every edge `{(ord a).1, (ord b).1}` of `G` with `a < b` and `maoRank G ord a b < k`.
Let `(A, B)` be a vertex cut of `G'` of order `|A ∩ B| < k`.
Then for every `a < b` whose vertices `ord a` and `ord b` lie on opposite sides of `(A \ B, B \ A)`,
`maoRank G ord a b ≤ |{p < a : ord p ∈ A ∩ B}|`. -/
theorem maoRank_le_sep_prefix {G G' : Graph} {ord : Fin G.n ≃ Fin G.n} {k : ℕ}
    (hG'n : G'.n = G.n) (hMAO : G.IsMAO ord)
    (hkeep : ∀ a b : Fin G.n, a < b → G.adj.Adj (ord a).1 (ord b).1 →
      maoRank G ord a b < k → G'.adj.Adj (ord a).1 (ord b).1)
    {A B : Finset ℕ} (hAB : G'.IsSeparation A B) (hcard : (A ∩ B).card < k) :
    ∀ a b : Fin G.n, a < b →
      (((ord a).1 ∈ A \ B ∧ (ord b).1 ∈ B \ A) ∨ ((ord a).1 ∈ B \ A ∧ (ord b).1 ∈ A \ B)) →
      maoRank G ord a b ≤ (Finset.univ.filter fun p : Fin G.n => p < a ∧ (ord p).1 ∈ A ∩ B).card := by
  classical
  -- Strong induction on `a.1`.
  suffices h : ∀ (m : ℕ) (a b : Fin G.n), a.1 = m → a < b →
      (((ord a).1 ∈ A \ B ∧ (ord b).1 ∈ B \ A) ∨ ((ord a).1 ∈ B \ A ∧ (ord b).1 ∈ A \ B)) →
      maoRank G ord a b ≤ (Finset.univ.filter fun p : Fin G.n => p < a ∧ (ord p).1 ∈ A ∩ B).card by
    intro a b hab hopp; exact h a.1 a b rfl hab hopp
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro a b ha_eq hab hopp
    by_contra hgt
    push Not at hgt
    have hcore : ∀ (X Y : Finset ℕ), G'.IsSeparation X Y → (X ∩ Y).card < k →
        (∀ a' b' : Fin G.n, a'.1 < m → a' < b' →
          (((ord a').1 ∈ X \ Y ∧ (ord b').1 ∈ Y \ X) ∨
           ((ord a').1 ∈ Y \ X ∧ (ord b').1 ∈ X \ Y)) →
          maoRank G ord a' b' ≤
            (Finset.univ.filter fun p : Fin G.n => p < a' ∧ (ord p).1 ∈ X ∩ Y).card) →
        (ord a).1 ∈ X \ Y → (ord b).1 ∈ Y \ X →
        (Finset.univ.filter fun p : Fin G.n => p < a ∧ (ord p).1 ∈ X ∩ Y).card < maoRank G ord a b →
        False := by
      intro X Y hXY hXYcard hIH haXY hbYX hgt'
      let sPref : Finset (Fin G.n) := Finset.univ.filter fun p : Fin G.n => p < a ∧ (ord p).1 ∈ X ∩ Y
      let d : ℕ := sPref.card + 1
      have hd_le_k : d ≤ k := by
        have hsle : sPref.card ≤ (X ∩ Y).card := by
          have hsub : sPref.image (fun p => (ord p).1) ⊆ X ∩ Y := by
            intro v hv
            obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
            exact (Finset.mem_filter.mp hp).2.2
          calc sPref.card = (sPref.image (fun p => (ord p).1)).card :=
                (Finset.card_image_of_injective _ (fun x y h => ord.injective (Fin.ext h))).symm
            _ ≤ (X ∩ Y).card := Finset.card_le_card hsub
        omega
      have hrb_ge : d ≤ maoRank G ord a b := by
        have hlt : sPref.card < maoRank G ord a b := hgt'
        omega
      have hra_ge : d ≤ maoRank G ord a a := hrb_ge.trans (hMAO a b (le_of_lt hab))
      let Pa : Finset (Fin G.n) := Finset.univ.filter fun p : Fin G.n =>
        p < a ∧ G.adj.Adj (ord p).1 (ord a).1 ∧ maoRank G ord p a < d
      let Pb : Finset (Fin G.n) := Finset.univ.filter fun q : Fin G.n =>
        q < a ∧ G.adj.Adj (ord q).1 (ord b).1 ∧ maoRank G ord q b < d
      have hcard_early : ∀ z : Fin G.n, d ≤ maoRank G ord a z →
          d ≤ (Finset.univ.filter fun p : Fin G.n =>
            p < a ∧ G.adj.Adj (ord p).1 (ord z).1 ∧ maoRank G ord p z < d).card := by
        intro z hrz
        let Nz : Finset (Fin G.n) := Finset.univ.filter fun p : Fin G.n =>
          p < a ∧ G.adj.Adj (ord p).1 (ord z).1
        have hNz_eq : Nz.card = maoRank G ord a z := by
          unfold maoRank; apply congrArg Finset.card; ext p
          simp only [Nz, Finset.mem_filter, Finset.mem_univ, true_and]
        have hNz_card : d ≤ Nz.card := hNz_eq.symm ▸ hrz
        have hinj : Set.InjOn (fun p : Fin G.n => maoRank G ord p z) (Nz : Set (Fin G.n)) := by
          intro p₁ hp₁ p₂ hp₂ heq
          exact maoRank_eq_of_eq_left (Finset.mem_filter.mp hp₁).2.2 (Finset.mem_filter.mp hp₂).2.2 heq
        have hsub_range : Nz.image (fun p => maoRank G ord p z) ⊆ Finset.range Nz.card := by
          intro r hr
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr
          rw [Finset.mem_range, hNz_eq]
          exact maoRank_lt_of_adj G ord (Finset.mem_filter.mp hp).2.1 (Finset.mem_filter.mp hp).2.2
        have himg_eq : Nz.image (fun p => maoRank G ord p z) = Finset.range Nz.card :=
          Finset.eq_of_subset_of_card_le hsub_range
            (by rw [Finset.card_range, Finset.card_image_of_injOn hinj])
        have hsub_early : Finset.range d ⊆
            (Finset.univ.filter fun p : Fin G.n =>
              p < a ∧ G.adj.Adj (ord p).1 (ord z).1 ∧ maoRank G ord p z < d).image
              (fun p => maoRank G ord p z) := by
          intro r hr
          have hr' : r ∈ Nz.image (fun p => maoRank G ord p z) := by
            rw [himg_eq]; exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hr) hNz_card)
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr'
          have hp' := (Finset.mem_filter.mp hp).2
          exact Finset.mem_image_of_mem _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp'.1, hp'.2, Finset.mem_range.mp hr⟩)
        calc d = (Finset.range d).card := (Finset.card_range d).symm
          _ ≤ _ := Finset.card_le_card hsub_early
          _ ≤ _ := Finset.card_image_le
      have hPa_card : d ≤ Pa.card := hcard_early a hra_ge
      have hPb_card : d ≤ Pb.card := hcard_early b hrb_ge
      have hPa_X : ∀ p ∈ Pa, (ord p).1 ∈ X := by
        intro p hp
        have h := (Finset.mem_filter.mp hp).2
        have hadj' : G'.adj.Adj (ord p).1 (ord a).1 := hkeep p a h.1 h.2.1 (lt_of_lt_of_le h.2.2 hd_le_k)
        have hmem : (ord p).1 ∈ X ∪ Y := by rw [hXY.1, hG'n]; exact Finset.mem_range.mpr (ord p).2
        rcases Finset.mem_union.mp hmem with hX | hY
        · exact hX
        · by_contra hnotX
          exact hXY.2 _ haXY _ (Finset.mem_sdiff.mpr ⟨hY, hnotX⟩) hadj'.symm
      have hPb_Y : ∀ q ∈ Pb, (ord q).1 ∈ Y := by
        intro q hq
        have h := (Finset.mem_filter.mp hq).2
        have hadj' : G'.adj.Adj (ord q).1 (ord b).1 :=
          hkeep q b (h.1.trans hab) h.2.1 (lt_of_lt_of_le h.2.2 hd_le_k)
        have hmem : (ord q).1 ∈ X ∪ Y := by rw [hXY.1, hG'n]; exact Finset.mem_range.mpr (ord q).2
        rcases Finset.mem_union.mp hmem with hX | hY
        · by_contra hnotY
          exact hXY.2 _ (Finset.mem_sdiff.mpr ⟨hX, hnotY⟩) _ hbYX hadj'
        · exact hY
      -- At least one element of `Pa` lies in `X \ Y`, and at least one of `Pb` lies in `Y \ X`.
      let PaPure := Pa.filter fun p => (ord p).1 ∈ X \ Y
      let PbPure := Pb.filter fun q => (ord q).1 ∈ Y \ X
      have hPaPure_ne : PaPure.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hsub : Pa ⊆ sPref := by
          intro p hp
          have h := (Finset.mem_filter.mp hp).2
          have hpX := hPa_X p hp
          have hpY : (ord p).1 ∈ Y := by
            by_contra hnotY
            exact Finset.notMem_empty p (hemp ▸ Finset.mem_filter.mpr
              ⟨hp, Finset.mem_sdiff.mpr ⟨hpX, hnotY⟩⟩)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, Finset.mem_inter.mpr ⟨hpX, hpY⟩⟩
        have := Finset.card_le_card hsub; omega
      have hPbPure_ne : PbPure.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hsub : Pb ⊆ sPref := by
          intro q hq
          have h := (Finset.mem_filter.mp hq).2
          have hqY := hPb_Y q hq
          have hqX : (ord q).1 ∈ X := by
            by_contra hnotX
            exact Finset.notMem_empty q (hemp ▸ Finset.mem_filter.mpr
              ⟨hq, Finset.mem_sdiff.mpr ⟨hqY, hnotX⟩⟩)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, Finset.mem_inter.mpr ⟨hqX, hqY⟩⟩
        have := Finset.card_le_card hsub; omega
      obtain ⟨pStar, hpStar_mem, hpStar_max⟩ := PaPure.exists_max_image (fun p => p.1) hPaPure_ne
      obtain ⟨qStar, hqStar_mem, hqStar_max⟩ := PbPure.exists_max_image (fun q => q.1) hPbPure_ne
      have hpStar_Pa : pStar ∈ Pa := (Finset.mem_filter.mp hpStar_mem).1
      have hpStar_XY : (ord pStar).1 ∈ X \ Y := (Finset.mem_filter.mp hpStar_mem).2
      have hpStar_lt : pStar < a := (Finset.mem_filter.mp hpStar_Pa).2.1
      have hqStar_Pb : qStar ∈ Pb := (Finset.mem_filter.mp hqStar_mem).1
      have hqStar_YX : (ord qStar).1 ∈ Y \ X := (Finset.mem_filter.mp hqStar_mem).2
      have hqStar_lt : qStar < a := (Finset.mem_filter.mp hqStar_Pb).2.1
      have hne_pq : pStar ≠ qStar := fun h => by
        subst h; exact (Finset.mem_sdiff.mp hpStar_XY).2 (Finset.mem_sdiff.mp hqStar_YX).1
      -- Helper for the symmetric counting step: if `w < a` has `(ord w).1 ∉ X ∩ Y` and every element of
      -- `Pz` (`|Pz| ≥ d`, all `< a`, all adjacent to `ord z`) with `p ≥ w` lies in `sPref` (with `p > w`),
      -- then `maoRank G ord w z > |{p < w : ord p ∈ X ∩ Y}|`.
      have hcount_step : ∀ (w z : Fin G.n) (Pz : Finset (Fin G.n)),
          w < a → w < z → (ord w).1 ∉ X ∩ Y → d ≤ Pz.card →
          (∀ p ∈ Pz, p < a ∧ G.adj.Adj (ord p).1 (ord z).1) →
          (∀ p ∈ Pz, ¬ p < w → p ∈ sPref ∧ w < p) →
          (Finset.univ.filter fun p : Fin G.n => p < w ∧ (ord p).1 ∈ X ∩ Y).card <
            maoRank G ord w z := by
        intro w z Pz hwa _ hwS hPz_card hPz_prop hPz_ge
        let Pz_lt := Pz.filter fun p => p < w
        let Pz_ge := Pz.filter fun p => ¬ p < w
        let sPref_lt := sPref.filter fun p => p < w
        let sPref_ge := sPref.filter fun p => ¬ p < w
        have hPz_split : Pz_lt.card + Pz_ge.card = Pz.card := by
          rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
          congr 1; ext p; simp only [Finset.mem_union, Finset.mem_filter]; tauto
        have hsPref_split : sPref_lt.card + sPref_ge.card = sPref.card := by
          rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
          congr 1; ext p; simp only [Finset.mem_union, Finset.mem_filter]; tauto
        have hge_sub : Pz_ge ⊆ sPref_ge := by
          intro p hp
          have h := Finset.mem_filter.mp hp
          exact Finset.mem_filter.mpr ⟨(hPz_ge p h.1 h.2).1, h.2⟩
        have hlt_sub : Pz_lt ⊆ Finset.univ.filter fun p : Fin G.n =>
            p < w ∧ G.adj.Adj (ord p).1 (ord z).1 := by
          intro p hp
          have h := Finset.mem_filter.mp hp
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2, (hPz_prop p h.1).2⟩
        have hsPref_lt_eq : sPref_lt =
            Finset.univ.filter fun p : Fin G.n => p < w ∧ (ord p).1 ∈ X ∩ Y := by
          ext p
          simp only [sPref_lt, sPref, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨⟨_, hS⟩, hpw⟩ => ⟨hpw, hS⟩, fun ⟨hpw, hS⟩ => ⟨⟨hpw.trans hwa, hS⟩, hpw⟩⟩
        have h1 : Pz_ge.card ≤ sPref_ge.card := Finset.card_le_card hge_sub
        have h2 : Pz_lt.card ≤ maoRank G ord w z := by
          have hcard_eq : (Finset.univ.filter fun p : Fin G.n => p < w ∧ G.adj.Adj (ord p).1 (ord z).1).card =
              maoRank G ord w z := by
            unfold maoRank; apply congrArg Finset.card; ext p
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hcard_eq ▸ Finset.card_le_card hlt_sub
        rw [← hsPref_lt_eq]
        omega
      rcases lt_or_gt_of_ne hne_pq with hpq | hqp
      · -- Case 1: `pStar < qStar < a`. Apply IH at `(qStar, a)`.
        have hgt_qa := hcount_step qStar a Pa hqStar_lt hqStar_lt
          (fun h => (Finset.mem_sdiff.mp hqStar_YX).2 (Finset.mem_inter.mp h).1)
          hPa_card (fun p hp => ⟨(Finset.mem_filter.mp hp).2.1, (Finset.mem_filter.mp hp).2.2.1⟩)
          (fun p hp hnotlt => by
            have h := (Finset.mem_filter.mp hp).2
            have hpX := hPa_X p hp
            have hpY : (ord p).1 ∈ Y := by
              by_contra hnotY
              have hle := hpStar_max p (Finset.mem_filter.mpr ⟨hp, Finset.mem_sdiff.mpr ⟨hpX, hnotY⟩⟩)
              have : p.1 < qStar.1 := lt_of_le_of_lt hle (Fin.lt_def.mp hpq)
              exact hnotlt (Fin.lt_def.mpr this)
            have hpne : p ≠ qStar := fun heq => by
              subst heq; exact (Finset.mem_sdiff.mp hqStar_YX).2 hpX
            exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, Finset.mem_inter.mpr ⟨hpX, hpY⟩⟩,
              lt_of_le_of_ne (not_lt.mp hnotlt) hpne.symm⟩)
        have hle_qa := hIH qStar a (by rw [← ha_eq]; exact Fin.lt_def.mp hqStar_lt) hqStar_lt
          (Or.inr ⟨hqStar_YX, haXY⟩)
        omega
      · -- Case 2: `qStar < pStar < a`. Apply IH at `(pStar, b)`.
        have hgt_pb := hcount_step pStar b Pb hpStar_lt (hpStar_lt.trans hab)
          (fun h => (Finset.mem_sdiff.mp hpStar_XY).2 (Finset.mem_inter.mp h).2)
          hPb_card (fun q hq => ⟨(Finset.mem_filter.mp hq).2.1, (Finset.mem_filter.mp hq).2.2.1⟩)
          (fun q hq hnotlt => by
            have h := (Finset.mem_filter.mp hq).2
            have hqY := hPb_Y q hq
            have hqX : (ord q).1 ∈ X := by
              by_contra hnotX
              have hle := hqStar_max q (Finset.mem_filter.mpr ⟨hq, Finset.mem_sdiff.mpr ⟨hqY, hnotX⟩⟩)
              have : q.1 < pStar.1 := lt_of_le_of_lt hle (Fin.lt_def.mp hqp)
              exact hnotlt (Fin.lt_def.mpr this)
            have hqne : q ≠ pStar := fun heq => by
              subst heq; exact (Finset.mem_sdiff.mp hpStar_XY).2 hqY
            exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, Finset.mem_inter.mpr ⟨hqX, hqY⟩⟩,
              lt_of_le_of_ne (not_lt.mp hnotlt) hqne.symm⟩)
        have hle_pb := hIH pStar b (by rw [← ha_eq]; exact Fin.lt_def.mp hpStar_lt)
          (hpStar_lt.trans hab) (Or.inl ⟨hpStar_XY, hbYX⟩)
        omega
    rcases hopp with ⟨haAB, hbBA⟩ | ⟨haBA, hbAB⟩
    · exact hcore A B hAB hcard (fun a' b' hlt => ih a'.1 hlt a' b' rfl) haAB hbBA hgt
    · exact hcore B A hAB.symm (by rwa [Finset.inter_comm])
        (fun a' b' hlt h1 h2 => by
          have := ih a'.1 hlt a' b' rfl h1 h2.symm
          rwa [Finset.inter_comm] at this)
        haBA hbAB (by rwa [Finset.inter_comm])

/-- **[NI92b, Theorem 2.2] / Korhonen, Lemma 3.7 (mathematical correctness):**
Let `ord` be a maximum adjacency ordering of a valid graph `G`, and let `G'` be any spanning
subgraph of `G` containing every edge `{(ord a).1, (ord b).1}` of `G` with `a < b` and
`maoRank G ord a b < k`. Then `G'` is a `k`-sparsifier of `G`. -/
theorem isSparsifier_of_isMAO {G G' : Graph} {ord : Fin G.n ≃ Fin G.n} {k : ℕ}
    (hG : G.IsValid) (hsub : G'.IsSpanningSubgraph G) (hMAO : G.IsMAO ord)
    (hkeep : ∀ a b : Fin G.n, a < b → G.adj.Adj (ord a).1 (ord b).1 →
      maoRank G ord a b < k → G'.adj.Adj (ord a).1 (ord b).1) :
    G.IsSparsifier k G' := by
  refine ⟨hsub, fun A B hAB hcard => ⟨hsub.1 ▸ hAB.1, fun u hu v hv hadj => ?_⟩⟩
  have hu_lt : u < G.n := (hG.adj_lt hadj).1
  have hv_lt : v < G.n := (hG.adj_lt hadj).2
  let a := ord.symm ⟨u, hu_lt⟩
  let b := ord.symm ⟨v, hv_lt⟩
  have ha_val : (ord a).1 = u := by simp [a]
  have hb_val : (ord b).1 = v := by simp [b]
  have hab_ne : a ≠ b := fun h => hadj.ne (by rw [← ha_val, ← hb_val, h])
  have hpref_le : ∀ c : Fin G.n,
      (Finset.univ.filter fun p : Fin G.n => p < c ∧ (ord p).1 ∈ A ∩ B).card ≤ (A ∩ B).card := by
    intro c
    have hsub_img : (Finset.univ.filter fun p : Fin G.n => p < c ∧ (ord p).1 ∈ A ∩ B).image
        (fun p => (ord p).1) ⊆ A ∩ B := by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp hp).2.2
    calc _ = ((Finset.univ.filter fun p : Fin G.n => p < c ∧ (ord p).1 ∈ A ∩ B).image
              (fun p => (ord p).1)).card :=
            (Finset.card_image_of_injective _ (fun x y h => ord.injective (Fin.ext h))).symm
      _ ≤ (A ∩ B).card := Finset.card_le_card hsub_img
  rcases lt_or_gt_of_ne hab_ne with hlt | hgt
  · have hle := maoRank_le_sep_prefix hsub.1 hMAO hkeep hAB hcard a b hlt
      (Or.inl ⟨ha_val.symm ▸ hu, hb_val.symm ▸ hv⟩)
    have hrk : maoRank G ord a b < k := lt_of_le_of_lt (hle.trans (hpref_le a)) hcard
    have hadj' : G'.adj.Adj u v := by
      rw [← ha_val, ← hb_val]
      exact hkeep a b hlt (by rwa [ha_val, hb_val]) hrk
    exact hAB.2 u hu v hv hadj'
  · have hle := maoRank_le_sep_prefix hsub.1 hMAO hkeep hAB hcard b a hgt
      (Or.inr ⟨hb_val.symm ▸ hv, ha_val.symm ▸ hu⟩)
    have hrk : maoRank G ord b a < k := lt_of_le_of_lt (hle.trans (hpref_le b)) hcard
    have hadj' : G'.adj.Adj v u := by
      rw [← hb_val, ← ha_val]
      exact hkeep b a hgt (by rw [hb_val, ha_val]; exact hadj.symm) hrk
    exact hAB.2 u hu v hv hadj'.symm

/-! ## The pure MAO `k`-sparsifier -/

/-- The canonical MAO `k`-sparsifier `G_k` built from a maximum adjacency ordering `ord` of `G`:
keeps every edge `((ord a).1, (ord b).1)` with `a < b`, `G.adj.Adj (ord a).1 (ord b).1`, and
`maoRank G ord a b < k`. -/
noncomputable def maoSparsifier (G : Graph) (ord : Fin G.n ≃ Fin G.n) (k : ℕ) : Graph := by
  classical
  exact
    { n := G.n
      edges := ((List.finRange G.n).flatMap fun a =>
        (List.finRange G.n).filterMap fun b =>
          if a < b ∧ G.adj.Adj (ord a).1 (ord b).1 ∧ maoRank G ord a b < k
          then some ((ord a).1, (ord b).1) else none) }

lemma mem_maoSparsifier_edges {G : Graph} {ord : Fin G.n ≃ Fin G.n} {k : ℕ} {e : ℕ × ℕ} :
    e ∈ (maoSparsifier G ord k).edges ↔
      ∃ a b : Fin G.n, a < b ∧ G.adj.Adj (ord a).1 (ord b).1 ∧
        maoRank G ord a b < k ∧ e = ((ord a).1, (ord b).1) := by
  classical
  simp only [maoSparsifier, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨a, b, h⟩
    split_ifs at h with hc
    · injection h with heq; exact ⟨a, b, hc.1, hc.2.1, hc.2.2, heq.symm⟩
  · rintro ⟨a, b, hlt, hadj, hrk, rfl⟩
    exact ⟨a, b, by simp [hlt, hadj, hrk]⟩

lemma maoSparsifier_isSimple (G : Graph) (ord : Fin G.n ≃ Fin G.n) (k : ℕ) :
    (maoSparsifier G ord k).IsSimple := by
  classical
  refine ⟨fun e he => ?_, fun e he => ?_, ?_⟩
  · obtain ⟨a, b, _, _, _, rfl⟩ := mem_maoSparsifier_edges.mp he
    exact ⟨(ord a).2, (ord b).2⟩
  · obtain ⟨a, b, _, hadj, _, rfl⟩ := mem_maoSparsifier_edges.mp he
    exact hadj.ne
  · -- Show `(edges.map (fun e => s(e.1, e.2))).Nodup`: each pair `(a, b)` with `a < b` appears at most once.
    have hnd_pairs : ((List.finRange G.n).flatMap fun a =>
        (List.finRange G.n).filterMap fun b =>
          if a < b ∧ G.adj.Adj (ord a).1 (ord b).1 ∧ maoRank G ord a b < k
          then some (a, b) else none).Nodup := by
      rw [List.nodup_flatMap]
      refine ⟨fun a _ => ?_, ?_⟩
      · refine List.Nodup.filterMap ?_ (List.nodup_finRange G.n)
        intro b₁ b₂ p h1 h2
        split_ifs at h1 h2
        · simp only [Option.mem_def, Option.some.injEq] at h1 h2
          exact congrArg Prod.snd (h1.trans h2.symm)
        · simp at h2
        · simp at h1
        · simp at h1
      · refine (List.nodup_finRange G.n).imp fun {a₁ a₂} hne => ?_
        change List.Disjoint _ _
        rw [List.disjoint_iff_ne]
        intro p₁ hp₁ p₂ hp₂ heq
        simp only [List.mem_filterMap, List.mem_finRange, true_and] at hp₁ hp₂
        obtain ⟨b₁, hb₁⟩ := hp₁; obtain ⟨b₂, hb₂⟩ := hp₂
        by_cases h1 : a₁ < b₁ ∧ G.adj.Adj (ord a₁).1 (ord b₁).1 ∧ maoRank G ord a₁ b₁ < k
        · rw [ite_eq_left h1] at hb₁
          by_cases h2 : a₂ < b₂ ∧ G.adj.Adj (ord a₂).1 (ord b₂).1 ∧ maoRank G ord a₂ b₂ < k
          · rw [ite_eq_left h2] at hb₂
            injection hb₁ with h1'; injection hb₂ with h2'
            exact hne (congrArg Prod.fst (h1'.trans (heq.trans h2'.symm)))
          · rw [ite_eq_right h2] at hb₂; cases hb₂
        · rw [ite_eq_right h1] at hb₁; cases hb₁
    have hmap_eq : (maoSparsifier G ord k).edges.map (fun e => s(e.1, e.2)) =
        (((List.finRange G.n).flatMap fun a =>
          (List.finRange G.n).filterMap fun b =>
            if a < b ∧ G.adj.Adj (ord a).1 (ord b).1 ∧ maoRank G ord a b < k
            then some (a, b) else none)).map (fun p => s((ord p.1).1, (ord p.2).1)) := by
      simp only [maoSparsifier, List.map_flatMap, List.map_filterMap]
      congr 1; funext a; congr 1; funext b
      split_ifs <;> rfl
    rw [hmap_eq]
    refine List.Nodup.map_on (fun p₁ hp₁ p₂ hp₂ heq => ?_) hnd_pairs
    simp only [List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and] at hp₁ hp₂
    obtain ⟨a₁, b₁, hb₁⟩ := hp₁; obtain ⟨a₂, b₂, hb₂⟩ := hp₂
    split_ifs at hb₁ hb₂ with h1 h2
    injection hb₁ with h1'; injection hb₂ with h2'
    subst h1'; subst h2'
    rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨hab, hba⟩
    · exact Prod.ext (ord.injective (Fin.ext ha)) (ord.injective (Fin.ext hb))
    · have h1' := ord.injective (Fin.ext hab)
      have h2' := ord.injective (Fin.ext hba)
      subst h1'; subst h2'
      exact absurd h1.1 (not_lt.mpr (le_of_lt h2.1))

lemma maoSparsifier_m_le (G : Graph) (ord : Fin G.n ≃ Fin G.n) (k : ℕ) :
    (maoSparsifier G ord k).m ≤ k * G.n := by
  classical
  -- Inject the edges of `maoSparsifier G ord k` into `Fin G.n × Fin k` via `(ord a, ord b) ↦ (b, maoRank a b)`.
  let E_fin : Finset (Fin G.n × Fin G.n) := Finset.univ.filter fun p =>
    p.1 < p.2 ∧ G.adj.Adj (ord p.1).1 (ord p.2).1 ∧ maoRank G ord p.1 p.2 < k
  have hlen_le : (maoSparsifier G ord k).edges.length ≤ E_fin.card := by
    have hnd : (maoSparsifier G ord k).edges.Nodup :=
      List.Nodup.of_map _ (maoSparsifier_isSimple G ord k).2.2
    rw [← List.toFinset_card_of_nodup hnd]
    have hsub : (maoSparsifier G ord k).edges.toFinset ⊆
        E_fin.image (fun p => ((ord p.1).1, (ord p.2).1)) := by
      intro e he
      obtain ⟨a, b, hlt, hadj, hrk, rfl⟩ := mem_maoSparsifier_edges.mp (List.mem_toFinset.mp he)
      exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hadj, hrk⟩, rfl⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hE_le : E_fin.card ≤ k * G.n := by
    let f : E_fin → Fin k × Fin G.n := fun p =>
      (⟨maoRank G ord p.1.1 p.1.2, (Finset.mem_filter.mp p.2).2.2.2⟩, p.1.2)
    have hf_inj : Function.Injective f := by
      intro p₁ p₂ heq
      have h2 : p₁.1.2 = p₂.1.2 := congrArg (fun x => x.2) heq
      have hr : maoRank G ord p₁.1.1 p₁.1.2 = maoRank G ord p₂.1.1 p₂.1.2 :=
        congrArg (fun x => x.1.1) heq
      have h1 : p₁.1.1 = p₂.1.1 := maoRank_eq_of_eq_left
        (h2 ▸ (Finset.mem_filter.mp p₁.2).2.2.1)
        (Finset.mem_filter.mp p₂.2).2.2.1
        (by rwa [h2] at hr)
      exact Subtype.ext (Prod.ext h1 h2)
    have hcard := Fintype.card_le_of_injective f hf_inj
    simpa [Fintype.card_prod, Fintype.card_fin] using hcard
  exact hlen_le.trans hE_le

end Graph

end MinorDecomp
