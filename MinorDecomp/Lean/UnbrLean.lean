module

public import MinorDecomp.Lean.Bodlaender
public import MinorDecomp.Lean.Basic
import MinorDecomp.Wram.FastArithHook

/-!
# Lean tree decompositions of unbreakable graphs (Korhonen, Section 15, mathematics)

This file formalizes the mathematical lemmas of Section 15 of Korhonen,
*Linear-Time Algorithms for `k`-Edge-Connected Components, `k`-Lean Tree Decompositions, and More*,
arXiv:2411.02658v1 (note that Lemmas 15.23–15.31 on the Bellenbaum–Diestel refinement and
potential function are already formalized in `MinorDecomp/Lean/Existence.lean`):

* `TreeDecomp.IsTreeDecomposition.edgeSeparation`: the vertex separation `(X, Y)` induced by an
  edge `u ~ v` of a tree decomposition, with `X ∩ Y = D.bag u ∩ D.bag v`.
* **Lemma 15.1** (`lem:atmostonelargebag`, `TreeDecomp.card_bags_ge_le_one`): a tree decomposition
  of adhesion `< k` of an `(s, k)`-unbreakable graph has at most one bag of size `≥ s`.
* **Lemma 15.2** (`lem:bigbagexists`, `TreeDecomp.existsUnique_bag_ge_two_mul`): if `G` is
  `(s, k)`-unbreakable with `|V(G)| ≥ (2s)^{k+2}` (`s ≥ k ≥ 1`), then any tree decomposition of `G`
  with adhesion `< k` has a unique bag of size `≥ 2s`.
* **Lemma 15.3** (`lem:leanwitstruct`, `TreeDecomp.exists_structured_nonLeanWitness`): if a tree
  decomposition of adhesion `< k` of an `(s, k)`-unbreakable graph has a bag `t` of size `≥ 2s`,
  then any non-`k`-lean-witness `(A, B, x, y)` yields a non-`k`-lean-witness `(A', B', x', y')`
  with `dist(x', y') ≤ dist(x, y)` such that either `x' = y' = t` or the unique `(x', y')`-path
  avoids `t`.
* Star decompositions (`TreeDecomp.IsStarDecomp`), big-star-`k`-lean decompositions
  (`TreeDecomp.IsBigStarLean`), clique-cut graphs `G ◁ (A, B)` (`Graph.IsCliqueCutGraph`), and
  **Lemma 15.8** (`lem:mergeintolean`,
  `TreeDecomp.isLean_mergeBigStar_struct` in `UnbrLeanMergeCopy.lean`): replacing each leaf `x`
  of a big-star-`k`-lean decomposition
  by a `k`-lean tree decomposition of `G ◁ (bag(x), V(G) \ bag(x) ∪ adh(x, t))` yields a `k`-lean
  tree decomposition of `G`.
* **Lemma 15.14** (`lem:degnodecenter`, `TreeDecomp.highDeg_mem_largeBag`): in a tree decomposition
  of adhesion `< k` of an `(s, k)`-unbreakable graph, any bag of size `≥ s` contains every vertex
  of degree `≥ s`.
* **Lemma 15.15** (`lem:wellstructwitness`, `TreeDecomp.exists_wellStructured_nonLeanWitness`): if a
  bag `t` of size `≥ s` in a tree decomposition of adhesion `< k` of an `(s, k)`-unbreakable graph
  admits a non-`k`-lean-witness `(A, B, t, t)`, then it admits a well-structured one satisfying all
  six structural properties.
-/

@[expose] public section

namespace MinorDecomp

/-! ## Edge-induced separations and submodularity of vertex cuts -/

/-- The separation `(X, Y)` of `G` induced by an edge `u ~ v` of a tree decomposition `D`:
`X` is the union of bags in `treeBranch D.tree v u` and `Y` is the union of bags in
`treeBranch D.tree u v`, with `X ∩ Y = D.bag u ∩ D.bag v`. -/
lemma TreeDecomp.IsTreeDecomposition.edgeSeparation {G : Graph} {D : TreeDecomp}
    (hD : D.IsTreeDecomposition G) {u v : Fin D.k} (huv : D.tree.Adj u v) :
    ∃ X Y : Finset ℕ, G.IsSeparation X Y ∧ X ∩ Y = D.bag u ∩ D.bag v ∧
    (∀ t : Fin D.k, t ∈ treeBranch D.tree v u → D.bag t ⊆ X) ∧
    (∀ t : Fin D.k, t ∈ treeBranch D.tree u v → D.bag t ⊆ Y) ∧
    (∀ x ∈ X, ∃ t : Fin D.k, t ∈ treeBranch D.tree v u ∧ x ∈ D.bag t) := by
  classical
  have hT : D.tree.IsTree := hD.2.2.1
  let X : Finset ℕ := (Finset.range G.n).filter fun x =>
    ∃ t : Fin D.k, t ∈ treeBranch D.tree v u ∧ x ∈ D.bag t
  let Y : Finset ℕ := (Finset.range G.n).filter fun x =>
    ∃ t : Fin D.k, t ∈ treeBranch D.tree u v ∧ x ∈ D.bag t
  have hsep : G.IsSeparation X Y := by
    refine ⟨?_, ?_⟩
    · ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, X, Y]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        obtain ⟨t, ht⟩ := hD.2.2.2.2.2.1 x hx
        rcases mem_treeBranch_or_symm hT huv t with htv | htu
        · exact Or.inr ⟨hx, t, htv, ht⟩
        · exact Or.inl ⟨hx, t, htu, ht⟩
    · intro a ha b hb hab
      obtain ⟨e, he_mem, hje⟩ : ∃ e ∈ G.edges, Joins e a b := hab.2
      obtain ⟨t, ht1, ht2⟩ := hD.2.2.2.2.2.2.1 e he_mem
      have hat : a ∈ D.bag t ∧ b ∈ D.bag t := by
        rcases hje with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨ht1, ht2⟩
        · exact ⟨ht2, ht1⟩
      have ha_lt : a < G.n := hD.2.2.2.2.1 t a hat.1
      have hb_lt : b < G.n := hD.2.2.2.2.1 t b hat.2
      rcases mem_treeBranch_or_symm hT huv t with htv | htu
      · exact (Finset.mem_sdiff.mp ha).2
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha_lt, t, htv, hat.1⟩)
      · exact (Finset.mem_sdiff.mp hb).2
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb_lt, t, htu, hat.2⟩)
  have hXY : X ∩ Y = D.bag u ∩ D.bag v := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_range, X, Y]
    constructor
    · rintro ⟨⟨hx, s₁, hs₁, hxs₁⟩, ⟨_, s₂, hs₂, hxs₂⟩⟩
      obtain ⟨w⟩ := hD.2.2.2.2.2.2.2 x hx ⟨s₁, hxs₁⟩ ⟨s₂, hxs₂⟩
      let w' : D.tree.Walk s₁ s₂ := w.map (SimpleGraph.Embedding.induce _).toHom
      obtain ⟨hu_supp, hv_supp⟩ := mem_support_of_walk_across_edge hT huv hs₁ hs₂ w'
      have haux : ∀ {a b : {t : Fin D.k | x ∈ D.bag t.1}}
          (q : (D.tree.induce {t : Fin D.k | x ∈ D.bag t.1}).Walk a b),
          ∀ z ∈ (q.map (SimpleGraph.Embedding.induce _).toHom).support, x ∈ D.bag z.1 := by
        intro a b q
        induction q with
        | @nil c => intro z hz; simp at hz; subst hz; exact c.2
        | @cons c₁ c₂ c₃ _ q' ih =>
          intro z hz; simp only [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.support_cons,
            List.mem_cons] at hz
          rcases hz with rfl | hz'
          · exact c₁.2
          · exact ih z hz'
      exact ⟨haux w u hu_supp, haux w v hv_supp⟩
    · rintro ⟨hxu, hxv⟩
      have hx_lt : x < G.n := hD.2.2.2.2.1 u x hxu
      exact ⟨⟨hx_lt, u, adj_mem_treeBranch hT huv.symm, hxu⟩,
             ⟨hx_lt, v, adj_mem_treeBranch hT huv, hxv⟩⟩
  have hsubX : ∀ t : Fin D.k, t ∈ treeBranch D.tree v u → D.bag t ⊆ X := fun t ht x hx =>
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hD.2.2.2.2.1 t x hx), t, ht, hx⟩
  have hsubY : ∀ t : Fin D.k, t ∈ treeBranch D.tree u v → D.bag t ⊆ Y := fun t ht x hx =>
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hD.2.2.2.2.1 t x hx), t, ht, hx⟩
  have hX_mem : ∀ x ∈ X, ∃ t : Fin D.k, t ∈ treeBranch D.tree v u ∧ x ∈ D.bag t := fun x hx =>
    (Finset.mem_filter.mp hx).2
  exact ⟨X, Y, hsep, hXY, hsubX, hsubY, hX_mem⟩

/-- Submodularity of vertex separations (Korhonen, Lemma 3.1): if `(A, B)` and `(C, D)` are
separations of `G`, then `(A ∩ C, B ∪ D)` and `(A ∪ C, B ∩ D)` are separations of `G`, and
`|(A ∩ C) ∩ (B ∪ D)| + |(A ∪ C) ∩ (B ∩ D)| ≤ |A ∩ B| + |C ∩ D|`. -/
lemma Graph.IsSeparation.submod {G : Graph} {A B C D : Finset ℕ}
    (hAB : G.IsSeparation A B) (hCD : G.IsSeparation C D) :
    G.IsSeparation (A ∩ C) (B ∪ D) ∧ G.IsSeparation (A ∪ C) (B ∩ D) ∧
    ((A ∩ C) ∩ (B ∪ D)).card + ((A ∪ C) ∩ (B ∩ D)).card ≤ (A ∩ B).card + (C ∩ D).card := by
  have h1 : G.IsSeparation (A ∩ C) (B ∪ D) := by
    refine ⟨?_, ?_⟩
    · ext v
      simp only [Finset.mem_union, Finset.mem_inter]
      have h1' : v ∈ A ∨ v ∈ B ↔ v ∈ Finset.range G.n := by
        rw [← Finset.mem_union, hAB.1]
      have h2' : v ∈ C ∨ v ∈ D ↔ v ∈ Finset.range G.n := by
        rw [← Finset.mem_union, hCD.1]
      tauto
    · intro u hu v hv hadj
      rw [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union, not_or] at hu
      rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter, not_and_or] at hv
      rcases hv.1 with hvB | hvD
      · rcases hv.2 with hvA | hvC
        · exact hAB.2 u (Finset.mem_sdiff.mpr ⟨hu.1.1, hu.2.1⟩) v (Finset.mem_sdiff.mpr ⟨hvB, hvA⟩) hadj
        · by_cases hvA : v ∈ A
          · by_cases hvD' : v ∈ D
            · exact hCD.2 u (Finset.mem_sdiff.mpr ⟨hu.1.2, hu.2.2⟩) v (Finset.mem_sdiff.mpr ⟨hvD', hvC⟩) hadj
            · -- impossible since `v ∈ range G.n = C ∪ D`
              have hvR : v ∈ Finset.range G.n := hAB.subset_range_left hvA
              rw [← hCD.1, Finset.mem_union] at hvR
              exact hvR.elim hvC hvD'
          · exact hAB.2 u (Finset.mem_sdiff.mpr ⟨hu.1.1, hu.2.1⟩) v (Finset.mem_sdiff.mpr ⟨hvB, hvA⟩) hadj
      · rcases hv.2 with hvA | hvC
        · by_cases hvC' : v ∈ C
          · have hvR : v ∈ Finset.range G.n := hCD.subset_range_left hvC'
            rw [← hAB.1, Finset.mem_union] at hvR
            exact hAB.2 u (Finset.mem_sdiff.mpr ⟨hu.1.1, hu.2.1⟩) v
              (Finset.mem_sdiff.mpr ⟨hvR.resolve_left hvA, hvA⟩) hadj
          · exact hCD.2 u (Finset.mem_sdiff.mpr ⟨hu.1.2, hu.2.2⟩) v (Finset.mem_sdiff.mpr ⟨hvD, hvC'⟩) hadj
        · exact hCD.2 u (Finset.mem_sdiff.mpr ⟨hu.1.2, hu.2.2⟩) v (Finset.mem_sdiff.mpr ⟨hvD, hvC⟩) hadj
  have h2 : G.IsSeparation (A ∪ C) (B ∩ D) := by
    have := h1.symm
    -- Symmetric proof directly via swapping `(A, B)` and `(C, D)` roles:
    refine ⟨?_, ?_⟩
    · ext v
      simp only [Finset.mem_union, Finset.mem_inter]
      have h1' : v ∈ A ∨ v ∈ B ↔ v ∈ Finset.range G.n := by rw [← Finset.mem_union, hAB.1]
      have h2' : v ∈ C ∨ v ∈ D ↔ v ∈ Finset.range G.n := by rw [← Finset.mem_union, hCD.1]
      tauto
    · intro u hu v hv hadj
      rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter, not_and_or] at hu
      rw [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union, not_or] at hv
      rcases hu.1 with huA | huC
      · rcases hu.2 with huB | huD
        · exact hAB.2 u (Finset.mem_sdiff.mpr ⟨huA, huB⟩) v (Finset.mem_sdiff.mpr ⟨hv.1.1, hv.2.1⟩) hadj
        · by_cases huB' : u ∈ B
          · have huR : u ∈ Finset.range G.n := hAB.subset_range_left huA
            rw [← hCD.1, Finset.mem_union] at huR
            exact hCD.2 u (Finset.mem_sdiff.mpr ⟨huR.resolve_right huD, huD⟩) v
              (Finset.mem_sdiff.mpr ⟨hv.1.2, hv.2.2⟩) hadj
          · exact hAB.2 u (Finset.mem_sdiff.mpr ⟨huA, huB'⟩) v (Finset.mem_sdiff.mpr ⟨hv.1.1, hv.2.1⟩) hadj
      · rcases hu.2 with huB | huD
        · by_cases huD' : u ∈ D
          · have huR : u ∈ Finset.range G.n := hCD.subset_range_left huC
            rw [← hAB.1, Finset.mem_union] at huR
            exact hAB.2 u (Finset.mem_sdiff.mpr ⟨huR.resolve_right huB, huB⟩) v
              (Finset.mem_sdiff.mpr ⟨hv.1.1, hv.2.1⟩) hadj
          · exact hCD.2 u (Finset.mem_sdiff.mpr ⟨huC, huD'⟩) v (Finset.mem_sdiff.mpr ⟨hv.1.2, hv.2.2⟩) hadj
        · exact hCD.2 u (Finset.mem_sdiff.mpr ⟨huC, huD⟩) v (Finset.mem_sdiff.mpr ⟨hv.1.2, hv.2.2⟩) hadj
  have hsubU : ((A ∩ C) ∩ (B ∪ D)) ∪ ((A ∪ C) ∩ (B ∩ D)) ⊆ (A ∩ B) ∪ (C ∩ D) := by
    intro v hv
    simp only [Finset.mem_union, Finset.mem_inter] at hv ⊢
    tauto
  have hsubI : ((A ∩ C) ∩ (B ∪ D)) ∩ ((A ∪ C) ∩ (B ∩ D)) ⊆ (A ∩ B) ∩ (C ∩ D) := by
    intro v hv
    simp only [Finset.mem_union, Finset.mem_inter] at hv ⊢
    tauto
  have hcard : ((A ∩ C) ∩ (B ∪ D)).card + ((A ∪ C) ∩ (B ∩ D)).card ≤ (A ∩ B).card + (C ∩ D).card := by
    calc ((A ∩ C) ∩ (B ∪ D)).card + ((A ∪ C) ∩ (B ∩ D)).card
        = (((A ∩ C) ∩ (B ∪ D)) ∪ ((A ∪ C) ∩ (B ∩ D))).card +
          (((A ∩ C) ∩ (B ∪ D)) ∩ ((A ∪ C) ∩ (B ∩ D))).card :=
          (Finset.card_union_add_card_inter _ _).symm
      _ ≤ ((A ∩ B) ∪ (C ∩ D)).card + ((A ∩ B) ∩ (C ∩ D)).card :=
          Nat.add_le_add (Finset.card_le_card hsubU) (Finset.card_le_card hsubI)
      _ = (A ∩ B).card + (C ∩ D).card := Finset.card_union_add_card_inter _ _
  exact ⟨h1, h2, hcard⟩

/-! ## Korhonen, Lemma 15.1 (`lem:atmostonelargebag`) -/

/-- **Korhonen, Lemma 15.1 (`lem:atmostonelargebag`):**
> Let `s ≥ k ≥ 1` be integers and `G` be an `(s, k)`-unbreakable graph. Then any tree
> decomposition `D` of `G` with `adhsize(D) < k` has at most one bag of size `≥ s`. -/
theorem TreeDecomp.card_bags_ge_le_one {G : Graph} {s k : ℕ} {D : TreeDecomp}
    (hD : D.IsTreeDecomposition G) (hunbr : G.IsUnbreakable s k)
    (hadh : ∀ u v : Fin D.k, D.tree.Adj u v → (D.bag u ∩ D.bag v).card < k) :
    (Finset.univ.filter fun t : Fin D.k => s ≤ (D.bag t).card).card ≤ 1 := by
  classical
  rw [Finset.card_le_one]
  intro t₁ ht₁ t₂ ht₂
  have h1 : s ≤ (D.bag t₁).card := (Finset.mem_filter.mp ht₁).2
  have h2 : s ≤ (D.bag t₂).card := (Finset.mem_filter.mp ht₂).2
  by_contra hne
  obtain ⟨u, ht₁u, ht₂_br⟩ := exists_adj_mem_treeBranch_of_ne hD.2.2.1 (Ne.symm hne)
  obtain ⟨X, Y, hsep, hXY, hsubX, hsubY, _⟩ := hD.edgeSeparation ht₁u
  have hord : (X ∩ Y).card < k := by rw [hXY]; exact hadh t₁ u ht₁u
  have hbag1 : D.bag t₁ ⊆ X := hsubX t₁ (adj_mem_treeBranch hD.2.2.1 ht₁u.symm)
  have hbag2 : D.bag t₂ ⊆ Y := hsubY t₂ ht₂_br
  rcases hunbr X Y hsep hord with hlt1 | hlt2
  · have hle : (D.bag t₁).card ≤ (X ∩ Finset.range G.n).card :=
      Finset.card_le_card (Finset.subset_inter hbag1 (fun v hv => Finset.mem_range.mpr (hD.2.2.2.2.1 t₁ v hv)))
    omega
  · have hle : (D.bag t₂).card ≤ (Y ∩ Finset.range G.n).card :=
      Finset.card_le_card (Finset.subset_inter hbag2 (fun v hv => Finset.mem_range.mpr (hD.2.2.2.2.1 t₂ v hv)))
    omega

/-! ## Korhonen, Lemma 15.2 (`lem:bigbagexists`) -/

private lemma card_powerset_card_le {α : Type*} [DecidableEq α] (B : Finset α) :
    ∀ j : ℕ, (B.powerset.filter fun S => S.card ≤ j).card ≤ (B.card + 1) ^ j := by
  intro j
  induction j with
  | zero =>
    have hsub : B.powerset.filter (fun S => S.card ≤ 0) ⊆ {∅} := by
      intro S hS
      rw [Finset.mem_singleton]
      exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (Finset.mem_filter.mp hS).2)
    calc (B.powerset.filter fun S => S.card ≤ 0).card ≤ ({∅} : Finset (Finset α)).card :=
          Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton _
      _ = (B.card + 1) ^ 0 := rfl
  | succ j ih =>
    let prev := B.powerset.filter fun S => S.card ≤ j
    let opts : Finset (Option α) := insert none (B.image some)
    have hopts_card : opts.card = B.card + 1 := by
      rw [Finset.card_insert_of_notMem (by simp),
        Finset.card_image_of_injective _ (Option.some_injective α)]
    let f : Option α × Finset α → Finset α := fun p =>
      match p.1 with
      | none => p.2
      | some a => insert a p.2
    have hsub : B.powerset.filter (fun S => S.card ≤ j + 1) ⊆ (opts ×ˢ prev).image f := by
      intro S hS
      obtain ⟨hSB, hScard⟩ := Finset.mem_filter.mp hS
      rw [Finset.mem_powerset] at hSB
      by_cases hemp : S = ∅
      · exact Finset.mem_image.mpr ⟨(none, ∅), Finset.mem_product.mpr
          ⟨Finset.mem_insert_self _ _, Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp⟩⟩, hemp.symm⟩
      · obtain ⟨a, haS⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        refine Finset.mem_image.mpr ⟨(some a, S.erase a), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
        · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a, hSB haS, rfl⟩)
        · refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.erase_subset a S).trans hSB), ?_⟩
          have := Finset.card_erase_add_one haS
          dsimp only; omega
        · exact Finset.insert_erase haS
    calc (B.powerset.filter fun S => S.card ≤ j + 1).card
        ≤ ((opts ×ˢ prev).image f).card := Finset.card_le_card hsub
      _ ≤ (opts ×ˢ prev).card := Finset.card_image_le
      _ = opts.card * prev.card := Finset.card_product _ _
      _ = (B.card + 1) * prev.card := by rw [hopts_card]
      _ ≤ (B.card + 1) * (B.card + 1) ^ j := Nat.mul_le_mul_left _ ih
      _ = (B.card + 1) ^ (j + 1) := by rw [pow_succ, mul_comm]

/-- **Korhonen, Lemma 15.2 (`lem:bigbagexists`):**
> Let `s ≥ k ≥ 1` be integers and `G` an `(s, k)`-unbreakable graph with `|V(G)| ≥ (2s)^{k+2}`.
> Any tree decomposition of `G` with adhesion size `< k` has exactly one bag of size `≥ 2s`. -/
theorem TreeDecomp.existsUnique_bag_ge_two_mul {G : Graph} {s k : ℕ} {D : TreeDecomp}
    (hs : k ≤ s) (hk : 1 ≤ k) (hD : D.IsTreeDecomposition G)
    (hunbr : G.IsUnbreakable s k)
    (hbig : (2 * s) ^ (k + 2) ≤ G.n)
    (hadh : ∀ u v : Fin D.k, D.tree.Adj u v → (D.bag u ∩ D.bag v).card < k) :
    ∃! t : Fin D.k, 2 * s ≤ (D.bag t).card := by
  classical
  have huniq : ∀ t₁ t₂ : Fin D.k, 2 * s ≤ (D.bag t₁).card → 2 * s ≤ (D.bag t₂).card → t₁ = t₂ := by
    intro t₁ t₂ h1 h2
    have hle1 := D.card_bags_ge_le_one hD hunbr hadh
    rw [Finset.card_le_one] at hle1
    exact hle1 (a := t₁) (Finset.mem_filter.mpr ⟨Finset.mem_univ t₁, by omega⟩)
      (b := t₂) (Finset.mem_filter.mpr ⟨Finset.mem_univ t₂, by omega⟩)
  suffices hex : ∃ t : Fin D.k, 2 * s ≤ (D.bag t).card by
    obtain ⟨t, ht⟩ := hex
    exact ⟨t, ht, fun t' ht' => huniq t' t ht' ht⟩
  by_contra hnone; push Not at hnone
  -- Pick a centroid `c` of `D` with unit vertex weights (`wt = 1`).
  obtain ⟨owner, c, hown, hc, hcomp⟩ := exists_owner_and_centroid hD (fun _ => 1)
  have hT : D.tree.IsTree := hD.2.2.1
  have hvalid : G.IsValid := hD.graph_isValid
  let R : Finset ℕ := Finset.range G.n \ D.bag c
  let H := G.adj.induce (R : Set ℕ)
  -- For `v ∈ R`, `comp v` is the connected component of `v` in `G - D.bag c`.
  let comp (v : ℕ) : Finset ℕ :=
    if hv : v ∈ R then R.filter fun w => ∃ hw : w ∈ R, H.Reachable ⟨v, hv⟩ ⟨w, hw⟩ else ∅
  have hcomp_sub : ∀ v ∈ R, comp v ⊆ R := fun v hv => by
    simp only [comp, dite_eq_left hv]; exact Finset.filter_subset _ _
  have hcomp_self : ∀ v ∈ R, v ∈ comp v := fun v hv => by
    simp only [comp, dite_eq_left hv, Finset.mem_filter]; exact ⟨hv, hv, SimpleGraph.Reachable.refl _⟩
  have hcomp_eq_of_mem : ∀ v ∈ R, ∀ w ∈ comp v, comp w = comp v := by
    intro v hv w hw
    have hwR : w ∈ R := hcomp_sub v hv hw
    simp only [comp, dite_eq_left hv, Finset.mem_filter] at hw
    obtain ⟨_, _, hvw⟩ := hw
    ext x
    simp only [comp, dite_eq_left hv, dite_eq_left hwR, Finset.mem_filter]
    constructor
    · rintro ⟨hxR, _, hwx⟩; exact ⟨hxR, hxR, hvw.trans hwx⟩
    · rintro ⟨hxR, _, hvx⟩; exact ⟨hxR, hxR, hvw.symm.trans hvx⟩
  have hcomp_no_edge : ∀ v ∈ R, ∀ x ∈ comp v, ∀ y ∈ R \ comp v, ¬ G.adj.Adj x y := by
    intro v hv x hx y hy hxy
    have hxR : x ∈ R := hcomp_sub v hv hx
    have hyR : y ∈ R := (Finset.mem_sdiff.mp hy).1
    simp only [comp, dite_eq_left hv, Finset.mem_filter] at hx
    have hyC : y ∈ comp v := by
      simp only [comp, dite_eq_left hv, Finset.mem_filter]
      exact ⟨hyR, hyR, hx.2.2.trans (SimpleGraph.Adj.reachable (show H.Adj ⟨x, hxR⟩ ⟨y, hyR⟩ from hxy))⟩
    exact (Finset.mem_sdiff.mp hy).2 hyC
  have hcomp_conn : ∀ v ∈ R, (G.adj.induce (comp v : Set ℕ)).Connected := by
    intro v hv
    have : Nonempty (comp v : Set ℕ) := ⟨⟨v, hcomp_self v hv⟩⟩
    refine ⟨fun a b => ?_⟩
    have haR : a.1 ∈ R := hcomp_sub v hv a.2
    have hbR : b.1 ∈ R := hcomp_sub v hv b.2
    have ha : a.1 ∈ comp v := a.2
    have hb : b.1 ∈ comp v := b.2
    simp only [comp, dite_eq_left hv, Finset.mem_filter] at ha hb
    obtain ⟨p⟩ := ha.2.2.symm.trans hb.2.2
    -- Every vertex on `p` lies in `comp v`.
    have hp_in : ∀ {x y : (R : Set ℕ)} (q : H.Walk x y) (hrx : H.Reachable ⟨v, hv⟩ x),
        ∃ q' : (G.adj.induce (comp v : Set ℕ)).Walk
          ⟨x.1, Finset.mem_coe.mpr (by simp only [comp, dite_eq_left hv, Finset.mem_filter]; exact ⟨x.2, x.2, hrx⟩)⟩
          ⟨y.1, Finset.mem_coe.mpr (by simp only [comp, dite_eq_left hv, Finset.mem_filter]; exact ⟨y.2, y.2, hrx.trans q.reachable⟩)⟩,
        True := by
      intro x y q
      induction q with
      | nil => intro _; exact ⟨SimpleGraph.Walk.nil, trivial⟩
      | @cons x₁ x₂ x₃ h12 q' ih =>
        intro hrx₁
        obtain ⟨q'', _⟩ := ih (hrx₁.trans h12.reachable)
        have h12' : (G.adj.induce (comp v : Set ℕ)).Adj
            ⟨x₁.1, Finset.mem_coe.mpr (by simp only [comp, dite_eq_left hv, Finset.mem_filter]; exact ⟨x₁.2, x₁.2, hrx₁⟩)⟩
            ⟨x₂.1, Finset.mem_coe.mpr (by simp only [comp, dite_eq_left hv, Finset.mem_filter]; exact ⟨x₂.2, x₂.2, hrx₁.trans h12.reachable⟩)⟩ := h12
        exact ⟨SimpleGraph.Walk.cons h12' q'', trivial⟩
    obtain ⟨q', _⟩ := hp_in p ha.2.2
    exact ⟨q'⟩
  -- For each component `C = comp v`, its neighbourhood `N(C)` lies in `D.bag c ∩ D.bag u` (`|N(C)| < k`)
  -- and `|C| < s`.
  let N (C : Finset ℕ) : Finset ℕ := (C.biUnion fun x => G.nbrFinset x) \ C
  have hG_ge_4s : 4 * s ≤ G.n := by
    have h2s2 : 2 ≤ 2 * s := by omega
    have hpow : (2 * s) ^ 2 ≤ (2 * s) ^ (k + 2) := by
      have : (2 * s) ^ 2 * 1 ≤ (2 * s) ^ 2 * (2 * s) ^ k :=
        Nat.mul_le_mul_left _ (Nat.one_le_pow k (2 * s) (by omega))
      rw [mul_one, ← pow_add, Nat.add_comm] at this
      exact this
    have h4s : 4 * s ≤ (2 * s) ^ 2 := by
      rw [sq]
      calc 4 * s = 2 * s * 2 := by omega
        _ ≤ 2 * s * (2 * s) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hcomp_props : ∀ v ∈ R, N (comp v) ⊆ D.bag c ∧ (N (comp v)).card < k ∧ (comp v).card < s := by
    intro v hv
    have hdisj : Disjoint (comp v) (D.bag c) :=
      Finset.disjoint_of_subset_left (hcomp_sub v hv) Finset.sdiff_disjoint
    obtain ⟨u, hcu, hbr, hhalf⟩ := hcomp (comp v)
      ((hcomp_sub v hv).trans Finset.sdiff_subset) hdisj ⟨v, hcomp_self v hv⟩ (hcomp_conn v hv)
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_range] at hhalf
    have hN_sub : N (comp v) ⊆ D.bag c ∩ D.bag u := by
      intro y hy
      rw [Finset.mem_sdiff, Finset.mem_biUnion] at hy
      obtain ⟨⟨x, hxC, hxy⟩, hyNotC⟩ := hy
      have hadj : G.adj.Adj x y := (Graph.mem_nbrFinset hvalid).mp hxy
      have hy_lt : y < G.n := (hvalid.adj_lt hadj).2
      have hy_bagc : y ∈ D.bag c := by
        by_contra hnot
        exact hcomp_no_edge v hv x hxC y
          (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hy_lt, hnot⟩, hyNotC⟩) hadj
      obtain ⟨_, e, he, hje⟩ := hadj
      obtain ⟨t, ht1, ht2⟩ := hD.2.2.2.2.2.2.1 e he
      have hxt : x ∈ D.bag t ∧ y ∈ D.bag t := by
        rcases hje with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨ht1, ht2⟩
        · exact ⟨ht2, ht1⟩
      have ht_br : t ∈ treeBranch D.tree c u := hbr x hxC t hxt.1
      obtain ⟨w⟩ := hD.2.2.2.2.2.2.2 y hy_lt ⟨c, hy_bagc⟩ ⟨t, hxt.2⟩
      let w' : D.tree.Walk c t := w.map (SimpleGraph.Embedding.induce _).toHom
      have hu_in : u ∈ w'.support :=
        w'.support_toPath_subset_support ((mem_treeBranch_iff_mem_path_support hT hcu w'.toPath.2).mp ht_br)
      have hy_bagu : y ∈ D.bag u := by
        have haux : ∀ {a b : {q : Fin D.k | y ∈ D.bag q.1}}
            (q : (D.tree.induce {q : Fin D.k | y ∈ D.bag q.1}).Walk a b),
            ∀ z ∈ (q.map (SimpleGraph.Embedding.induce _).toHom).support, y ∈ D.bag z.1 := by
          intro a b q
          induction q with
          | @nil d => intro z hz; simp at hz; subst hz; exact d.2
          | @cons d₁ d₂ d₃ _ q' ih =>
            intro z hz; simp only [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.support_cons,
              List.mem_cons] at hz
            rcases hz with rfl | hz'
            · exact d₁.2
            · exact ih z hz'
        exact haux w u hu_in
      exact Finset.mem_inter.mpr ⟨hy_bagc, hy_bagu⟩
    have hN_card : (N (comp v)).card < k :=
      lt_of_le_of_lt (Finset.card_le_card hN_sub) (hadh c u hcu)
    -- Form separation `(comp v ∪ N (comp v), range G.n \ comp v)` of order `|N (comp v)| < k`.
    let A := comp v ∪ N (comp v)
    let B := Finset.range G.n \ comp v
    have hAB : G.IsSeparation A B := by
      refine ⟨?_, ?_⟩
      · ext x
        simp only [A, B, Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro ((hx | hx) | ⟨hx, _⟩)
          · exact Finset.sdiff_subset (hcomp_sub v hv hx)
          · exact Finset.mem_range.mpr (hD.2.2.2.2.1 c x (Finset.inter_subset_left (hN_sub hx)))
          · exact hx
        · intro hx
          by_cases hxC : x ∈ comp v
          · exact Or.inl (Or.inl hxC)
          · exact Or.inr ⟨hx, hxC⟩
      · intro x hx y hy hadj
        have hxC : x ∈ comp v := by
          rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hx).1 with hxC | hxN
          · exact hxC
          · exfalso
            have hx_lt : x < G.n := hD.2.2.2.2.1 c x (Finset.inter_subset_left (hN_sub hxN))
            exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hx_lt, (Finset.mem_sdiff.mp hxN).2⟩)
        have hyNotC : y ∉ comp v := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hy).1).2
        have hyN : y ∈ N (comp v) := Finset.mem_sdiff.mpr
          ⟨Finset.mem_biUnion.mpr ⟨x, hxC, (Graph.mem_nbrFinset hvalid).mpr hadj⟩, hyNotC⟩
        exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_union_right _ hyN)
    have hAB_inter : A ∩ B = N (comp v) := by
      ext x
      simp only [A, B, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro ⟨hxC | hxN, _, hxNotC⟩
        · exact (hxNotC hxC).elim
        · exact hxN
      · intro hxN
        have hx_lt : x < G.n := hD.2.2.2.2.1 c x (Finset.inter_subset_left (hN_sub hxN))
        exact ⟨Or.inr hxN, Finset.mem_range.mpr hx_lt, (Finset.mem_sdiff.mp hxN).2⟩
    have hB_ge : s ≤ (B ∩ Finset.range G.n).card := by
      rw [Finset.inter_eq_left.mpr Finset.sdiff_subset]
      have h1 : (comp v).card + B.card = G.n := by
        rw [add_comm, Finset.card_sdiff_add_card_eq_card ((hcomp_sub v hv).trans Finset.sdiff_subset),
          Finset.card_range]
      dsimp only [B] at h1 ⊢; omega
    rcases hunbr A B hAB (by rw [hAB_inter]; exact hN_card) with hA_lt | hB_lt
    · have hC_le : (comp v).card ≤ (A ∩ Finset.range G.n).card := by
        refine Finset.card_le_card fun x hx => Finset.mem_inter.mpr
          ⟨Finset.mem_union_left _ hx, Finset.sdiff_subset (hcomp_sub v hv hx)⟩
      exact ⟨hN_sub.trans Finset.inter_subset_left, hN_card, lt_of_le_of_lt hC_le hA_lt⟩
    · omega
  -- Group vertices `v ∈ R` by `N (comp v) ∈ SmallSubsets`.
  let SmallSubsets := (D.bag c).powerset.filter fun S => S.card ≤ k - 1
  have hSmall_card : SmallSubsets.card ≤ (2 * s) ^ k := by
    have h1 := card_powerset_card_le (D.bag c) (k - 1)
    have hbag_lt : (D.bag c).card < 2 * s := hnone c
    have h2 : ((D.bag c).card + 1) ^ (k - 1) ≤ (2 * s) ^ (k - 1) :=
      Nat.pow_le_pow_left (by omega) _
    have h3 : (2 * s) ^ (k - 1) ≤ (2 * s) ^ k :=
      Nat.pow_le_pow_right (by omega) (by omega)
    dsimp only [SmallSubsets]; omega
  -- Show `R.card ≥ s * (2 * s) ^ k`, so some `S ∈ SmallSubsets` has `|group S| ≥ s`!
  have hR_card : s * (2 * s) ^ k ≤ R.card := by
    have hbc_sub : D.bag c ⊆ Finset.range G.n := fun x hx =>
      Finset.mem_range.mpr (hD.2.2.2.2.1 c x hx)
    have hR_add : R.card + (D.bag c).card = G.n := by
      rw [Finset.card_sdiff_add_card_eq_card hbc_sub, Finset.card_range]
    have hbag_lt : (D.bag c).card < 2 * s := hnone c
    have hpow_ge : 2 * s + s * (2 * s) ^ k ≤ (2 * s) ^ (k + 2) := by
      have h2sk : 2 ≤ (2 * s) ^ k := by
        calc 2 ≤ 2 * s := by omega
          _ = (2 * s) ^ 1 := (pow_one _).symm
          _ ≤ (2 * s) ^ k := Nat.pow_le_pow_right (by omega) hk
      have hsq : (2 * s) ^ (k + 2) = 4 * s * s * (2 * s) ^ k := by
        rw [pow_add, sq, Nat.mul_comm ((2 * s) ^ k)]
        congr 1
        calc 2 * s * (2 * s) = 2 * (s * (2 * s)) := Nat.mul_assoc 2 s (2 * s)
          _ = 2 * (2 * s * s) := by rw [Nat.mul_comm s (2 * s)]
          _ = 2 * (2 * (s * s)) := by rw [Nat.mul_assoc 2 s s]
          _ = (2 * 2) * (s * s) := (Nat.mul_assoc 2 2 (s * s)).symm
          _ = 4 * s * s := (Nat.mul_assoc 4 s s).symm
      have h1 : 4 * s ≤ 4 * s * s := Nat.le_mul_of_pos_right _ (by omega)
      have h2 : 4 * s * (2 * s) ^ k ≤ (2 * s) ^ (k + 2) := by
        rw [hsq]; exact Nat.mul_le_mul_right _ h1
      have h3 : 2 * s ≤ 2 * s * (2 * s) ^ k := Nat.le_mul_of_pos_right _ (by omega)
      calc 2 * s + s * (2 * s) ^ k ≤ 2 * s * (2 * s) ^ k + s * (2 * s) ^ k :=
            Nat.add_le_add_right h3 _
        _ = 3 * s * (2 * s) ^ k := by rw [← Nat.add_mul]; congr 1; omega
        _ ≤ 4 * s * (2 * s) ^ k := Nat.mul_le_mul_right _ (by omega)
        _ ≤ (2 * s) ^ (k + 2) := h2
    omega
  have hmaps : ∀ v ∈ R, N (comp v) ∈ SmallSubsets := fun v hv => by
    obtain ⟨hsub, hlt, _⟩ := hcomp_props v hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, by omega⟩
  have hex_S : ∃ S ∈ SmallSubsets, s ≤ (R.filter fun v => N (comp v) = S).card := by
    by_contra hall; push Not at hall
    have hsum_eq : ∑ S ∈ SmallSubsets, (R.filter fun v => N (comp v) = S).card = R.card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext v
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun ⟨_, _, hv, _⟩ => hv, fun hv => ⟨N (comp v), hmaps v hv, hv, rfl⟩⟩
      · intro S₁ _ S₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro v h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hsum_lt : ∑ S ∈ SmallSubsets, (R.filter fun v => N (comp v) = S).card < s * SmallSubsets.card := by
      have hSne : SmallSubsets.Nonempty := ⟨∅, Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp⟩⟩
      calc ∑ S ∈ SmallSubsets, (R.filter fun v => N (comp v) = S).card
          < ∑ _S ∈ SmallSubsets, s := Finset.sum_lt_sum_of_nonempty hSne hall
        _ = s * SmallSubsets.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hmul_le : s * SmallSubsets.card ≤ s * (2 * s) ^ k := Nat.mul_le_mul_left s hSmall_card
    omega
  obtain ⟨S, hS_mem, hS_card⟩ := hex_S
  have hS_sub_c : S ⊆ D.bag c := Finset.mem_powerset.mp (Finset.mem_filter.mp hS_mem).1
  have hS_lt_k : S.card < k := by have := (Finset.mem_filter.mp hS_mem).2; omega
  -- Collect distinct components in group `S`: `Gcomps = (R.filter (N ∘ comp = S)).image comp`.
  let groupV := R.filter fun v => N (comp v) = S
  let Gcomps := groupV.image comp
  have hGcomps_disj : (Gcomps : Set (Finset ℕ)).PairwiseDisjoint id := by
    intro C₁ hC₁ C₂ hC₂ hne
    obtain ⟨v₁, hv₁, rfl⟩ := Finset.mem_image.mp hC₁
    obtain ⟨v₂, hv₂, rfl⟩ := Finset.mem_image.mp hC₂
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have heq1 := hcomp_eq_of_mem v₁ (Finset.mem_filter.mp hv₁).1 x hx1
    have heq2 := hcomp_eq_of_mem v₂ (Finset.mem_filter.mp hv₂).1 x hx2
    exact hne (heq1.symm.trans heq2)
  have hGcomps_union : Gcomps.biUnion id = groupV := by
    ext x
    simp only [Gcomps, Finset.mem_biUnion, Finset.mem_image, id]
    constructor
    · rintro ⟨C, ⟨v, hv, rfl⟩, hxC⟩
      have hvR := (Finset.mem_filter.mp hv).1
      have hxR := hcomp_sub v hvR hxC
      have heq := hcomp_eq_of_mem v hvR x hxC
      exact Finset.mem_filter.mpr ⟨hxR, by rw [heq]; exact (Finset.mem_filter.mp hv).2⟩
    · intro hx
      exact ⟨comp x, ⟨x, hx, rfl⟩, hcomp_self x (Finset.mem_filter.mp hx).1⟩
  have hGcomps_lt : ∀ C ∈ Gcomps, C.card < s := by
    intro C hC
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hC
    exact (hcomp_props v (Finset.mem_filter.mp hv).1).2.2
  -- Pick a subset `F ⊆ Gcomps` with `s ≤ (F.biUnion id).card < 2 * s` (minimal subset with sum ≥ s).
  let GoodF := Gcomps.powerset.filter fun F => s ≤ (F.biUnion id).card
  have hGood_ne : GoodF.Nonempty := ⟨Gcomps, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), by rw [hGcomps_union]; exact hS_card⟩⟩
  obtain ⟨F, hF_mem, hF_min⟩ := GoodF.exists_min_image Finset.card hGood_ne
  have hF_sub : F ⊆ Gcomps := Finset.mem_powerset.mp (Finset.mem_filter.mp hF_mem).1
  have hF_ge : s ≤ (F.biUnion id).card := (Finset.mem_filter.mp hF_mem).2
  have hF_ne : F.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.biUnion_empty, Finset.card_empty] at hF_ge; omega
  obtain ⟨C₀, hC₀F⟩ := hF_ne
  have hF_lt_2s : (F.biUnion id).card < 2 * s := by
    have hmin_erase : ((F.erase C₀).biUnion id).card < s := by
      by_contra hge; push Not at hge
      have hmem : F.erase C₀ ∈ GoodF := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr ((Finset.erase_subset C₀ F).trans hF_sub), hge⟩
      have hle := hF_min (F.erase C₀) hmem
      have := Finset.card_erase_add_one hC₀F
      omega
    have hC₀_lt : C₀.card < s := hGcomps_lt C₀ (hF_sub hC₀F)
    have hU : F.biUnion id ⊆ C₀ ∪ (F.erase C₀).biUnion id := by
      intro x hx
      obtain ⟨C, hCF, hxC⟩ := Finset.mem_biUnion.mp hx
      by_cases hCC : C = C₀
      · subst hCC; exact Finset.mem_union_left _ hxC
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨C, Finset.mem_erase.mpr ⟨hCC, hCF⟩, hxC⟩)
    have hle := (Finset.card_le_card hU).trans (Finset.card_union_le _ _)
    omega
  -- Form separation `(C' ∪ S, range G.n \ C')` of order `≤ |S| < k`!
  let C' := F.biUnion id
  have hC'_sub : C' ⊆ R := by
    intro x hx
    have : x ∈ groupV := hGcomps_union ▸ Finset.biUnion_subset_biUnion_of_subset_left id hF_sub hx
    exact (Finset.mem_filter.mp this).1
  have hS_sub_range : S ⊆ Finset.range G.n := fun x hx =>
    Finset.mem_range.mpr (hD.2.2.2.2.1 c x (hS_sub_c hx))
  have hsep' : G.IsSeparation (C' ∪ S) (Finset.range G.n \ C') := by
    refine ⟨?_, ?_⟩
    · ext x
      simp only [Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro ((hx | hx) | ⟨hx, _⟩)
        · exact Finset.sdiff_subset (hC'_sub hx)
        · exact hS_sub_range hx
        · exact hx
      · intro hx
        by_cases hxC : x ∈ C'
        · exact Or.inl (Or.inl hxC)
        · exact Or.inr ⟨hx, hxC⟩
    · intro x hx y hy hadj
      have hxC' : x ∈ C' := by
        rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hx).1 with h1 | h2
        · exact h1
        · exfalso
          have hxNotC' : x ∉ C' := fun h => (Finset.mem_sdiff.mp (hC'_sub h)).2 (hS_sub_c h2)
          exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mpr ⟨hS_sub_range h2, hxNotC'⟩)
      obtain ⟨C, hCF, hxC⟩ := Finset.mem_biUnion.mp hxC'
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (hF_sub hCF)
      have hvR := (Finset.mem_filter.mp hv).1
      have hNv := (Finset.mem_filter.mp hv).2
      have hyNotC' : y ∉ C' := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hy).1).2
      have hyNotC : y ∉ comp v := fun h => hyNotC' (Finset.mem_biUnion.mpr ⟨comp v, hCF, h⟩)
      have hyN : y ∈ N (comp v) := Finset.mem_sdiff.mpr
        ⟨Finset.mem_biUnion.mpr ⟨x, hxC, (Graph.mem_nbrFinset hvalid).mpr hadj⟩, hyNotC⟩
      rw [hNv] at hyN
      exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_union_right _ hyN)
  have hinter' : (C' ∪ S) ∩ (Finset.range G.n \ C') ⊆ S := by
    intro x hx
    rcases Finset.mem_union.mp (Finset.mem_inter.mp hx).1 with h1 | h2
    · exact ((Finset.mem_sdiff.mp (Finset.mem_inter.mp hx).2).2 h1).elim
    · exact h2
  have hord' : ((C' ∪ S) ∩ (Finset.range G.n \ C')).card < k :=
    lt_of_le_of_lt (Finset.card_le_card hinter') hS_lt_k
  rcases hunbr _ _ hsep' hord' with h1 | h2
  · have hle : C'.card ≤ ((C' ∪ S) ∩ Finset.range G.n).card :=
      Finset.card_le_card fun x hx => Finset.mem_inter.mpr
        ⟨Finset.mem_union_left _ hx, Finset.sdiff_subset (hC'_sub hx)⟩
    dsimp only [C'] at hle h1; omega
  · rw [Finset.inter_eq_left.mpr Finset.sdiff_subset] at h2
    have hadd : C'.card + (Finset.range G.n \ C').card = G.n := by
      rw [add_comm, Finset.card_sdiff_add_card_eq_card (hC'_sub.trans Finset.sdiff_subset), Finset.card_range]
    dsimp only [C'] at hadd h2; omega

/-! ## Korhonen, Lemma 15.3 (`lem:leanwitstruct`) -/

/-- **Korhonen, Lemma 15.3 (`lem:leanwitstruct`):**
> Let `s ≥ k ≥ 1` be integers, `G` an `(s, k)`-unbreakable graph, and `D` a tree decomposition of
> `G` with `adhsize(D) < k` containing a node `t` with `|bag(t)| ≥ 2s`. If there exists a
> non-`k`-lean-witness `(A, B, x, y)` for `D`, then there exists a non-`k`-lean-witness
> `(A', B', x', y')` for `D` such that `dist(x', y') ≤ dist(x, y)` and either `x' = y' = t` or
> the unique `(x', y')`-path in `D.tree` does not contain `t`. -/
theorem TreeDecomp.exists_structured_nonLeanWitness {G : Graph} {s k : ℕ} {D : TreeDecomp}
    (hs : k ≤ s) (hD : D.IsTreeDecomposition G) (hunbr : G.IsUnbreakable s k)
    (hadh : ∀ u v : Fin D.k, D.tree.Adj u v → (D.bag u ∩ D.bag v).card < k)
    {t : Fin D.k} (ht : 2 * s ≤ (D.bag t).card)
    {A B : Finset ℕ} {x y : Fin D.k} (hw : D.IsNonLeanWitness G k A B x y) :
    ∃ A' B' x' y', D.IsNonLeanWitness G k A' B' x' y' ∧
      ((x' = t ∧ y' = t) ∨ ∀ p : D.tree.Walk x' y', p.IsPath → t ∉ p.support) ∧
      D.tree.dist x' y' ≤ D.tree.dist x y := by
  classical
  have hT : D.tree.IsTree := hD.2.2.1
  -- Helper: symmetric witness `(B, A, y, x)`.
  have hsymm : ∀ A₀ B₀ x₀ y₀, D.IsNonLeanWitness G k A₀ B₀ x₀ y₀ →
      D.IsNonLeanWitness G k B₀ A₀ y₀ x₀ := by
    intro A₀ B₀ x₀ y₀ ⟨hsep, hord, h1, h2, hadh0⟩
    refine ⟨hsep.symm, by rwa [Finset.inter_comm], by rwa [Finset.inter_comm],
      by rwa [Finset.inter_comm], fun S ⟨p, hp, u, v, he, hS⟩ => ?_⟩
    rw [Finset.inter_comm]
    refine hadh0 S ⟨p.reverse, hp.reverse, v, u, ?_, by rw [Finset.inter_comm]; exact hS⟩
    rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse, Sym2.eq_swap]
    exact he
  -- First orient so `A.card < s`.
  suffices hori : ∀ A₀ B₀ x₀ y₀, D.IsNonLeanWitness G k A₀ B₀ x₀ y₀ → A₀.card < s →
      ∃ A' B' x' y', D.IsNonLeanWitness G k A' B' x' y' ∧
        ((x' = t ∧ y' = t) ∨ ∀ p : D.tree.Walk x' y', p.IsPath → t ∉ p.support) ∧
        D.tree.dist x' y' ≤ D.tree.dist x₀ y₀ by
    rcases hunbr A B hw.1 hw.2.1 with hA | hB
    · rw [Finset.inter_eq_left.mpr hw.1.subset_range_left] at hA
      exact hori A B x y hw hA
    · rw [Finset.inter_eq_left.mpr hw.1.subset_range_right] at hB
      obtain ⟨A', B', x', y', hw', hst, hdist⟩ := hori B A y x (hsymm A B x y hw) hB
      rw [D.tree.dist_comm (u := y) (v := x)] at hdist
      exact ⟨A', B', x', y', hw', hst, hdist⟩
  intro A₀ B₀ x₀ y₀ hw₀ hA₀
  obtain ⟨pxy, hpxy, _⟩ := hT.existsUnique_path x₀ y₀
  by_cases ht_on : t ∈ pxy.support
  · -- `t` lies on the unique `(x₀, y₀)`-path `pxy`.
    -- Show `(A₀, B₀, x₀, t)` is a non-`k`-lean-witness with `dist x₀ t ≤ dist x₀ y₀`.
    have hbagt_B : (A₀ ∩ B₀).card < (D.bag t ∩ B₀).card := by
      have hsub : D.bag t \ A₀ ⊆ D.bag t ∩ B₀ := by
        intro v hv
        rw [Finset.mem_sdiff] at hv
        have hv_r : v ∈ A₀ ∪ B₀ := by
          rw [hw₀.1.1]; exact Finset.mem_range.mpr (hD.2.2.2.2.1 t v hv.1)
        exact Finset.mem_inter.mpr ⟨hv.1, (Finset.mem_union.mp hv_r).resolve_left hv.2⟩
      have hge : (D.bag t).card - A₀.card ≤ (D.bag t \ A₀).card := Finset.le_card_sdiff A₀ (D.bag t)
      have hle : (D.bag t \ A₀).card ≤ (D.bag t ∩ B₀).card := Finset.card_le_card hsub
      have := hw₀.2.1
      omega
    have hpxt_sub : ∀ (q : D.tree.Walk x₀ t), q.IsPath → q.edges ⊆ pxy.edges ∧ q.length ≤ pxy.length := by
      intro q hq
      let p1 := pxy.takeUntil t ht_on
      have hp1 : p1.IsPath := hpxy.takeUntil ht_on
      have hq_eq : q = p1 := congrArg Subtype.val ((hT.isAcyclic.subsingleton_path x₀ t).elim ⟨q, hq⟩ ⟨p1, hp1⟩)
      subst hq_eq
      refine ⟨fun e he => ?_, ?_⟩
      · have hspec := SimpleGraph.Walk.take_spec pxy ht_on
        rw [← hspec, SimpleGraph.Walk.edges_append]
        exact List.mem_append_left _ he
      · have hspec := SimpleGraph.Walk.take_spec pxy ht_on
        have hlen := congrArg SimpleGraph.Walk.length hspec
        rw [SimpleGraph.Walk.length_append] at hlen
        dsimp only [p1]; omega
    have hwt : D.IsNonLeanWitness G k A₀ B₀ x₀ t := by
      refine ⟨hw₀.1, hw₀.2.1, hw₀.2.2.1, hbagt_B, fun S ⟨q, hq, u, v, he, hS⟩ => ?_⟩
      exact hw₀.2.2.2.2 S ⟨pxy, hpxy, u, v, (hpxt_sub q hq).1 he, hS⟩
    have hdist_xt : D.tree.dist x₀ t ≤ D.tree.dist x₀ y₀ := by
      obtain ⟨q, hq, _⟩ := hT.existsUnique_path x₀ t
      rw [← path_length_eq_dist hT hq, ← path_length_eq_dist hT hpxy]
      exact (hpxt_sub q hq).2
    by_cases hxt : x₀ = t
    · subst hxt
      exact ⟨A₀, B₀, x₀, x₀, hwt, Or.inl ⟨rfl, rfl⟩, hdist_xt⟩
    · -- `x₀ ≠ t`: let `c` be the neighbour of `t` on the `(x₀, t)`-path.
      obtain ⟨c, htc, hx₀_br⟩ := exists_adj_mem_treeBranch_of_ne hT hxt
      obtain ⟨C, Dset, hCD, hCD_inter, hsubC, hsubD, _⟩ := hD.edgeSeparation htc.symm
      have hbagx_C : D.bag x₀ ⊆ C := hsubC x₀ hx₀_br
      have hbagt_D : D.bag t ⊆ Dset := hsubD t (adj_mem_treeBranch hT htc.symm)
      have hCD_lt_k : (C ∩ Dset).card < k := by rw [hCD_inter]; exact hadh c t htc.symm
      obtain ⟨hsep1, hsep2, hsubmod⟩ := hw₀.1.submod hCD
      by_cases hcase1 : ((A₀ ∩ C) ∩ (B₀ ∪ Dset)).card ≤ (A₀ ∩ B₀).card
      · -- Claim 1: `(A₀ ∩ C, B₀ ∪ Dset, x₀, c)` is a non-`k`-lean-witness and `(x₀, c)`-path avoids `t`.
        obtain ⟨qxc, hqxc, _⟩ := hT.existsUnique_path x₀ c
        have ht_not_qxc : t ∉ qxc.support := by
          intro htq
          have hmem_br : x₀ ∈ treeBranch D.tree t c := hx₀_br
          have hrev : t ∈ qxc.reverse.support := by simpa [SimpleGraph.Walk.support_reverse] using htq
          have hx_not_c : x₀ ∈ treeBranch D.tree c t :=
            (mem_treeBranch_iff_mem_path_support hT htc.symm hqxc.reverse).mpr hrev
          exact notMem_treeBranch_symm hmem_br hx_not_c
        have hqxt_path : (qxc.concat htc.symm).IsPath := by
          have h1 : (SimpleGraph.Walk.cons htc qxc.reverse).IsPath :=
            SimpleGraph.Walk.IsPath.cons hqxc.reverse (by simpa [SimpleGraph.Walk.support_reverse] using ht_not_qxc)
          have h2 : (SimpleGraph.Walk.cons htc qxc.reverse).reverse.IsPath := h1.reverse
          rw [SimpleGraph.Walk.reverse_cons, SimpleGraph.Walk.reverse_reverse] at h2
          exact h2
        have hct_adh : (A₀ ∩ B₀).card < (D.bag c ∩ D.bag t).card := by
          apply hwt.2.2.2.2 (D.bag c ∩ D.bag t)
          refine ⟨qxc.concat htc.symm, hqxt_path, c, t, ?_, rfl⟩
          rw [SimpleGraph.Walk.edges_concat, List.concat_eq_append]
          exact List.mem_append_right _ (List.mem_singleton_self _)
        have hw1 : D.IsNonLeanWitness G k (A₀ ∩ C) (B₀ ∪ Dset) x₀ c := by
          refine ⟨hsep1, lt_of_le_of_lt hcase1 hwt.2.1, ?_, ?_, fun S ⟨q, hq, u, v, he, hS⟩ => ?_⟩
          · have heq : D.bag x₀ ∩ (A₀ ∩ C) = D.bag x₀ ∩ A₀ := by
              ext z; simp only [Finset.mem_inter]
              exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, hbagx_C h1⟩⟩
            rw [heq]; exact lt_of_le_of_lt hcase1 hwt.2.2.1
          · have hsub : D.bag c ∩ D.bag t ⊆ D.bag c ∩ (B₀ ∪ Dset) := fun z hz =>
              Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).1,
                Finset.mem_union_right _ (hbagt_D (Finset.mem_inter.mp hz).2)⟩
            exact lt_of_le_of_lt hcase1 (lt_of_lt_of_le hct_adh (Finset.card_le_card hsub))
          · have hq_eq : q = qxc := congrArg Subtype.val ((hT.isAcyclic.subsingleton_path x₀ c).elim ⟨q, hq⟩ ⟨qxc, hqxc⟩)
            rw [hq_eq] at he
            have he' : s(u, v) ∈ (qxc.concat htc.symm).edges := by
              rw [SimpleGraph.Walk.edges_concat, List.concat_eq_append]; exact List.mem_append_left _ he
            exact lt_of_le_of_lt hcase1 (hwt.2.2.2.2 S ⟨qxc.concat htc.symm, hqxt_path, u, v, he', hS⟩)
        refine ⟨A₀ ∩ C, B₀ ∪ Dset, x₀, c, hw1, Or.inr ?_, ?_⟩
        · intro q hq
          have hq_eq : q = qxc := congrArg Subtype.val ((hT.isAcyclic.subsingleton_path x₀ c).elim ⟨q, hq⟩ ⟨qxc, hqxc⟩)
          exact hq_eq ▸ ht_not_qxc
        · have hlen : D.tree.dist x₀ c + 1 = D.tree.dist x₀ t := by
            rw [← path_length_eq_dist hT hqxc, ← path_length_eq_dist hT hqxt_path,
              SimpleGraph.Walk.length_concat]
          omega
      · -- Claim 2: `|(A₀ ∪ C) ∩ (B₀ ∩ Dset)| < |C ∩ Dset|`, so `(A₀ ∪ C, B₀ ∩ Dset, t, t)` is a witness!
        have hcase2 : ((A₀ ∪ C) ∩ (B₀ ∩ Dset)).card < (C ∩ Dset).card := by omega
        have hw2 : D.IsNonLeanWitness G k (A₀ ∪ C) (B₀ ∩ Dset) t t := by
          refine ⟨hsep2, lt_trans hcase2 hCD_lt_k, ?_, ?_, fun S hS => (D.not_isPathAdhesion_self t S hS).elim⟩
          · have hsub : C ∩ Dset ⊆ D.bag t ∩ (A₀ ∪ C) := fun z hz => by
              have h1 : z ∈ D.bag c ∩ D.bag t := hCD_inter ▸ hz
              exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h1).2,
                Finset.mem_union_right _ (Finset.mem_inter.mp hz).1⟩
            exact lt_of_lt_of_le hcase2 (Finset.card_le_card hsub)
          · -- Direct bound without needing `|V(G)| ≥ 4s`: `bag(t) \ A₀ ⊆ bag(t) ∩ (B₀ ∩ Dset)`!
            have hsub : D.bag t \ A₀ ⊆ D.bag t ∩ (B₀ ∩ Dset) := by
              intro z hz
              rw [Finset.mem_sdiff] at hz
              have hz_r : z ∈ A₀ ∪ B₀ := by
                rw [hw₀.1.1]; exact Finset.mem_range.mpr (hD.2.2.2.2.1 t z hz.1)
              exact Finset.mem_inter.mpr ⟨hz.1, Finset.mem_inter.mpr
                ⟨(Finset.mem_union.mp hz_r).resolve_left hz.2, hbagt_D hz.1⟩⟩
            have hge : (D.bag t).card - A₀.card ≤ (D.bag t \ A₀).card := Finset.le_card_sdiff A₀ (D.bag t)
            have hle : (D.bag t \ A₀).card ≤ (D.bag t ∩ (B₀ ∩ Dset)).card := Finset.card_le_card hsub
            omega
        exact ⟨A₀ ∪ C, B₀ ∩ Dset, t, t, hw2, Or.inl ⟨rfl, rfl⟩, by simp⟩
  · -- `t` is not on the unique `(x₀, y₀)`-path: `(A₀, B₀, x₀, y₀)` already works!
    refine ⟨A₀, B₀, x₀, y₀, hw₀, Or.inr fun p hp => ?_, le_rfl⟩
    have hp_eq : p = pxy := congrArg Subtype.val ((hT.isAcyclic.subsingleton_path x₀ y₀).elim ⟨p, hp⟩ ⟨pxy, hpxy⟩)
    exact hp_eq ▸ ht_on

/-! ## Star decompositions, `G ◁ (A, B)`, and Korhonen Lemma 15.8 (`lem:mergeintolean`) -/

/-- A *star decomposition* rooted at `r` is a tree decomposition in which every non-root node has
degree `1` (a unique neighbour in `D.tree`) (Korhonen, Section 15.1). -/
def TreeDecomp.IsStarDecomp (D : TreeDecomp) (r : Fin D.k) : Prop :=
  ∀ x : Fin D.k, x ≠ r → ∃! y : Fin D.k, D.tree.Adj x y

/-- In a star tree decomposition rooted at `r`, every non-root node `x ≠ r` is adjacent to `r` and
has no other neighbours. -/
lemma TreeDecomp.IsStarDecomp.adj_root {D : TreeDecomp} {r : Fin D.k}
    (hT : D.tree.IsTree) (hstar : D.IsStarDecomp r) {x : Fin D.k} (hne : x ≠ r) :
    D.tree.Adj x r ∧ ∀ y : Fin D.k, D.tree.Adj x y → y = r := by
  obtain ⟨p, hp, _⟩ := hT.existsUnique_path x r
  cases p with
  | nil => exact (hne rfl).elim
  | @cons _ y _ hxy q =>
    obtain ⟨y₀, _, hy₀_uniq⟩ := hstar x hne
    have huniq_x : ∀ z : Fin D.k, D.tree.Adj x z → z = y := fun z hxz =>
      (hy₀_uniq z hxz).trans (hy₀_uniq y hxy).symm
    have hyr : y = r := by
      by_contra hyne
      cases q with
      | nil => exact hyne rfl
      | @cons _ z _ hyz q' =>
        obtain ⟨z₀, _, hz₀_uniq⟩ := hstar y hyne
        have hxz : x = z := (hz₀_uniq x hxy.symm).trans (hz₀_uniq z hyz).symm
        have hnd := hp.support_nodup
        simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
        exact hnd.1 (Or.inr (hxz ▸ q'.start_mem_support))
    subst hyr
    exact ⟨hxy, huniq_x⟩

/-- A star decomposition `D` rooted at `r` is *big-star-`k`-lean* (with respect to `(s, k)`) if
`adhsize(D) < k`, every non-root node has bag size `< s`, and there is no non-`k`-lean-witness of
the form `(A, B, r, r)` (Korhonen, Section 15.1). -/
def TreeDecomp.IsBigStarLean (G : Graph) (s k : ℕ) (D : TreeDecomp) (r : Fin D.k) : Prop :=
  D.IsTreeDecomposition G ∧
  D.IsStarDecomp r ∧
  (∀ u v : Fin D.k, D.tree.Adj u v → (D.bag u ∩ D.bag v).card < k) ∧
  (∀ x : Fin D.k, x ≠ r → (D.bag x).card < s) ∧
  ¬ ∃ A B, D.IsNonLeanWitness G k A B r r

/-- `G'` (with vertex bijection `φ : {0, …, G'.n - 1} → A`) is the clique-cut graph `G ◁ (A, B)`
obtained from `G[A]` by adding edges between all pairs of distinct vertices in `A ∩ B`
(Korhonen, Section 15.1). -/
def Graph.IsCliqueCutGraph (G : Graph) (A B : Finset ℕ) (G' : Graph) (φ : ℕ → ℕ) : Prop :=
  G'.IsValid ∧
  (∀ u < G'.n, φ u ∈ A) ∧
  (∀ u < G'.n, ∀ v < G'.n, φ u = φ v → u = v) ∧
  (∀ a ∈ A, ∃ u < G'.n, φ u = a) ∧
  (∀ u < G'.n, ∀ v < G'.n, G'.adj.Adj u v ↔
    u ≠ v ∧ (G.adj.Adj (φ u) (φ v) ∨ (φ u ∈ A ∩ B ∧ φ v ∈ A ∩ B)))

/-! ## Korhonen, Lemma 15.14 (`lem:degnodecenter`) -/

/-- **Korhonen, Lemma 15.14 (`lem:degnodecenter`):**
> Let `s ≥ k ≥ 1` be integers, `G` an `(s, k)`-unbreakable graph, `D` a tree decomposition of `G`
> with `adhsize(D) < k`, and `t` a node with `|bag(t)| ≥ s`. Then `bag(t)` contains all vertices
> of degree `≥ s` of `G`. -/
theorem TreeDecomp.highDeg_mem_largeBag {G : Graph} {s k : ℕ} {D : TreeDecomp}
    (hD : D.IsTreeDecomposition G) (hunbr : G.IsUnbreakable s k)
    (hadh : ∀ u v : Fin D.k, D.tree.Adj u v → (D.bag u ∩ D.bag v).card < k)
    {t : Fin D.k} (ht : s ≤ (D.bag t).card)
    {v : ℕ} (hv : v < G.n) (hdeg : s ≤ (G.nbrFinset v).card) :
    v ∈ D.bag t := by
  classical
  by_contra hvNot
  have hT : D.tree.IsTree := hD.2.2.1
  let Bv := Finset.univ.filter fun z : Fin D.k => v ∈ D.bag z
  have hBv_ne : Bv.Nonempty := by
    obtain ⟨z, hz⟩ := hD.2.2.2.2.2.1 v hv
    exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩⟩
  obtain ⟨tv, htv_mem, htv_min⟩ := Bv.exists_min_image (fun z => D.tree.dist z t) hBv_ne
  have hv_tv : v ∈ D.bag tv := (Finset.mem_filter.mp htv_mem).2
  have hne : tv ≠ t := fun h => hvNot (h ▸ hv_tv)
  -- Let `p` be the neighbour of `tv` on the `(tv, t)`-path.
  obtain ⟨p, htvp, ht_br⟩ := exists_adj_mem_treeBranch_of_ne hT hne.symm
  have hv_not_p : v ∉ D.bag p := by
    intro hvp
    have hp_mem : p ∈ Bv := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvp⟩
    have hle := htv_min p hp_mem
    have hdist : D.tree.dist t tv = D.tree.dist t p + 1 := dist_eq_add_one_of_mem_treeBranch hT htvp ht_br
    rw [D.tree.dist_comm (u := t) (v := tv), D.tree.dist_comm (u := t) (v := p)] at hdist
    omega
  obtain ⟨X, Y, hsep, hXY, hsubX, hsubY, _⟩ := hD.edgeSeparation htvp
  have hvX : v ∈ X := hsubX tv (adj_mem_treeBranch hT htvp.symm) hv_tv
  have hvNotY : v ∉ Y := fun hvY =>
    hv_not_p (Finset.mem_inter.mp (hXY ▸ Finset.mem_inter.mpr ⟨hvX, hvY⟩)).2
  -- Every neighbour of `v` lies in `X` (since `(X, Y)` is a separation and `v ∈ X \ Y`).
  have hN_sub_X : G.nbrFinset v ⊆ X := by
    intro w hw
    have hadj := (Graph.mem_nbrFinset hD.graph_isValid).mp hw
    have hw_r : w ∈ X ∪ Y := by rw [hsep.1]; exact Finset.mem_range.mpr (hD.graph_isValid.adj_lt hadj).2
    by_contra hwNotX
    exact hsep.2 v (Finset.mem_sdiff.mpr ⟨hvX, hvNotY⟩) w
      (Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp hw_r).resolve_left hwNotX, hwNotX⟩) hadj
  have hord : (X ∩ Y).card < k := by rw [hXY]; exact hadh tv p htvp
  rcases hunbr X Y hsep hord with h1 | h2
  · rw [Finset.inter_eq_left.mpr hsep.subset_range_left] at h1
    have := Finset.card_le_card hN_sub_X
    omega
  · rw [Finset.inter_eq_left.mpr hsep.subset_range_right] at h2
    have := Finset.card_le_card (hsubY t ht_br)
    omega

/-! ## Korhonen, Lemma 15.15 (`lem:wellstructwitness`) -/

/-- **Korhonen, Lemma 15.15 (`lem:wellstructwitness`):**
> Let `s ≥ k ≥ 1` be integers, `G` an `(s, k)`-unbreakable graph, `D` a tree decomposition of `G`
> with `adhsize(D) < k`, and `t` a node with `|bag(t)| ≥ s`. Let `L` be the set of vertices of `G`
> of degree `< s`. If there is a non-`k`-lean-witness of form `(A, B, t, t)` for `D`, then there
> is such a witness satisfying:
> 1. `|A| < s`,
> 2. `A \ B ⊆ L`,
> 3. `A \ B ≠ ∅`,
> 4. `N(A \ B) = A ∩ B`,
> 5. `G[A ∩ L]` is connected, and
> 6. `G[A \ B]` has at most `k` connected components. -/
theorem TreeDecomp.exists_wellStructured_nonLeanWitness {G : Graph} {s k : ℕ} {D : TreeDecomp}
    (hD : D.IsTreeDecomposition G) (hunbr : G.IsUnbreakable s k)
    (hadh : ∀ u v : Fin D.k, D.tree.Adj u v → (D.bag u ∩ D.bag v).card < k)
    {t : Fin D.k} (ht : s ≤ (D.bag t).card)
    (hex : ∃ A B, D.IsNonLeanWitness G k A B t t) :
    let L := (Finset.range G.n).filter fun v => (G.nbrFinset v).card < s
    ∃ A B, D.IsNonLeanWitness G k A B t t ∧
      A.card < s ∧
      A \ B ⊆ L ∧
      (A \ B).Nonempty ∧
      ((A \ B).biUnion fun v => G.nbrFinset v) \ (A \ B) = A ∩ B ∧
      (G.adj.induce ((A ∩ L : Finset ℕ) : Set ℕ)).Connected ∧
      Nat.card (G.adj.induce ((A \ B : Finset ℕ) : Set ℕ)).ConnectedComponent ≤ k := by
  classical
  have hvalid : G.IsValid := hD.graph_isValid
  let L := (Finset.range G.n).filter fun v => (G.nbrFinset v).card < s
  -- Choose `(A, B)` minimizing `A.card` among all witnesses `(A, B, t, t)`.
  have hex_nat : ∃ m : ℕ, ∃ A B, D.IsNonLeanWitness G k A B t t ∧ A.card = m := by
    obtain ⟨A, B, hw⟩ := hex; exact ⟨A.card, A, B, hw, rfl⟩
  let m := Nat.find hex_nat
  obtain ⟨A, B, hw, hAm⟩ := Nat.find_spec hex_nat
  have hmin : ∀ A' B', D.IsNonLeanWitness G k A' B' t t → A.card ≤ A'.card := fun A' B' hw' => by
    rw [hAm]; exact Nat.find_min' hex_nat ⟨A', B', hw', rfl⟩
  -- Condition (1): `A.card < s` (by swapping `A, B` if needed and using unbreakability).
  have h1 : A.card < s := by
    rcases hunbr A B hw.1 hw.2.1 with hA | hB
    · rwa [Finset.inter_eq_left.mpr hw.1.subset_range_left] at hA
    · rw [Finset.inter_eq_left.mpr hw.1.subset_range_right] at hB
      have hsymm : D.IsNonLeanWitness G k B A t t :=
        ⟨hw.1.symm, by rw [Finset.inter_comm]; exact hw.2.1,
         by rw [Finset.inter_comm]; exact hw.2.2.2.1,
         by rw [Finset.inter_comm]; exact hw.2.2.1,
         fun S hS => (D.not_isPathAdhesion_self t S hS).elim⟩
      have := hmin B A hsymm
      omega
  -- Condition (2): `A \ B ⊆ L` (a vertex in `A \ B` has all its neighbours in `A`, so deg `< |A| < s`).
  have h2 : A \ B ⊆ L := by
    intro v hv
    have hvA := (Finset.mem_sdiff.mp hv).1
    have hv_lt : v < G.n := Finset.mem_range.mp (hw.1.subset_range_left hvA)
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv_lt, ?_⟩
    have hsub : G.nbrFinset v ⊆ A := by
      intro w hw_n
      have hadj := (Graph.mem_nbrFinset hvalid).mp hw_n
      have hw_r : w ∈ A ∪ B := by rw [hw.1.1]; exact Finset.mem_range.mpr (hvalid.adj_lt hadj).2
      by_contra hwNotA
      exact hw.1.2 v hv w (Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp hw_r).resolve_left hwNotA, hwNotA⟩) hadj
    exact lt_of_le_of_lt (Finset.card_le_card hsub) h1
  -- Condition (3): `(A \ B).Nonempty` (else `A ⊆ A ∩ B`, contradicting `|bag(t) ∩ A| > |A ∩ B|`).
  have h3 : (A \ B).Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    have hsub : D.bag t ∩ A ⊆ A ∩ B := fun v hv =>
      Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).2, hemp (Finset.mem_inter.mp hv).2⟩
    have := Finset.card_le_card hsub
    have := hw.2.2.1
    omega
  -- Condition (4): `N(A \ B) = A ∩ B`.
  let NAB := ((A \ B).biUnion fun v => G.nbrFinset v) \ (A \ B)
  have h4_sub : NAB ⊆ A ∩ B := by
    intro u hu
    rw [Finset.mem_sdiff, Finset.mem_biUnion] at hu
    obtain ⟨⟨v, hv, hvu⟩, huNot⟩ := hu
    have hadj := (Graph.mem_nbrFinset hvalid).mp hvu
    have hu_r : u ∈ A ∪ B := by rw [hw.1.1]; exact Finset.mem_range.mpr (hvalid.adj_lt hadj).2
    have huA : u ∈ A := by
      by_contra huNotA
      exact hw.1.2 v hv u (Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp hu_r).resolve_left huNotA, huNotA⟩) hadj
    have huB : u ∈ B := by
      by_contra huNotB
      exact huNot (Finset.mem_sdiff.mpr ⟨huA, huNotB⟩)
    exact Finset.mem_inter.mpr ⟨huA, huB⟩
  have h4 : NAB = A ∩ B := by
    apply Finset.Subset.antisymm h4_sub
    by_contra hnot
    let A' := (A \ B) ∪ NAB
    have hA'_sub : A' ⊆ A := Finset.union_subset Finset.sdiff_subset (h4_sub.trans Finset.inter_subset_left)
    have hA'_strict : A'.card < A.card := by
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hA'_sub, fun heq => hnot ?_⟩)
      intro u hu
      have huA' : u ∈ A' := heq.symm ▸ (Finset.mem_inter.mp hu).1
      rcases Finset.mem_union.mp huA' with h1' | h2'
      · exact ((Finset.mem_sdiff.mp h1').2 (Finset.mem_inter.mp hu).2).elim
      · exact h2'
    have hA'B_inter : A' ∩ B = NAB := by
      ext u
      simp only [A', Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨h1' | h2', huB⟩
        · exact ((Finset.mem_sdiff.mp h1').2 huB).elim
        · exact h2'
      · intro huN; exact ⟨Or.inr huN, (Finset.mem_inter.mp (h4_sub huN)).2⟩
    have hA'B_sep : G.IsSeparation A' B := by
      refine ⟨?_, ?_⟩
      · ext u
        simp only [A', Finset.mem_union, Finset.mem_sdiff]
        rw [← hw.1.1, Finset.mem_union]
        constructor
        · rintro ((⟨hA, _⟩ | hN) | hB)
          · exact Or.inl hA
          · exact Or.inl (Finset.mem_inter.mp (h4_sub hN)).1
          · exact Or.inr hB
        · rintro (hA | hB)
          · by_cases hB : u ∈ B
            · exact Or.inr hB
            · exact Or.inl (Or.inl ⟨hA, hB⟩)
          · exact Or.inr hB
      · intro v hv u hu hadj
        have hvAB : v ∈ A \ B := by
          rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hv).1 with h1' | h2'
          · exact h1'
          · exact ((Finset.mem_sdiff.mp hv).2 (Finset.mem_inter.mp (h4_sub h2')).2).elim
        have huNotAB : u ∉ A \ B := fun h => (Finset.mem_sdiff.mp hu).2 (Finset.mem_union_left _ h)
        have huN : u ∈ NAB := Finset.mem_sdiff.mpr
          ⟨Finset.mem_biUnion.mpr ⟨v, hvAB, (Graph.mem_nbrFinset hvalid).mpr hadj⟩, huNotAB⟩
        exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_union_right _ huN)
    have hdiff_eq : A \ A' = (A ∩ B) \ NAB := by
      ext u
      simp only [A', Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter, not_or]
      constructor
      · rintro ⟨hA, h1', h2'⟩
        have hB : u ∈ B := by_contra fun hn => h1' ⟨hA, hn⟩
        exact ⟨⟨hA, hB⟩, h2'⟩
      · rintro ⟨⟨hA, hB⟩, h2'⟩
        exact ⟨hA, fun h => h.2 hB, h2'⟩
    have hcard_diff : (A \ A').card + NAB.card = (A ∩ B).card := by
      rw [hdiff_eq, Finset.card_sdiff_add_card_eq_card h4_sub]
    have hbag_A' : NAB.card < (D.bag t ∩ A').card := by
      have hsub : D.bag t ∩ A ⊆ (D.bag t ∩ A') ∪ (A \ A') := fun u hu => by
        by_cases huA' : u ∈ A'
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hu).1, huA'⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hu).2, huA'⟩)
      have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have := hw.2.2.1
      omega
    have hw' : D.IsNonLeanWitness G k A' B t t := by
      refine ⟨hA'B_sep, ?_, ?_, ?_, fun S hS => (D.not_isPathAdhesion_self t S hS).elim⟩
      · rw [hA'B_inter]; exact lt_of_le_of_lt (Finset.card_le_card h4_sub) hw.2.1
      · rw [hA'B_inter]; exact hbag_A'
      · rw [hA'B_inter]; exact lt_of_le_of_lt (Finset.card_le_card h4_sub) hw.2.2.2.1
    have := hmin A' B hw'
    omega
  -- Condition (5): `G[A ∩ L]` is connected.
  have hAL_ne : (A ∩ L).Nonempty := by
    obtain ⟨v, hv⟩ := h3
    exact ⟨v, Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hv).1, h2 hv⟩⟩
  have h5 : (G.adj.induce ((A ∩ L : Finset ℕ) : Set ℕ)).Connected := by
    by_contra hnot_conn
    let H := G.adj.induce ((A ∩ L : Finset ℕ) : Set ℕ)
    -- Utility `util X = (X ∩ bag t).card - (X ∩ B).card` in `ℤ`.
    let util (X : Finset ℕ) : ℤ := ((X ∩ D.bag t).card : ℤ) - ((X ∩ B).card : ℤ)
    have hutil_A : 0 < util A := by
      simp only [util, Finset.inter_comm A (D.bag t)]
      have := hw.2.2.1; omega
    have hutil_AnotL : util (A \ L) = 0 := by
      have hsubB : A \ L ⊆ B := fun v hv => by
        by_contra hvNotB
        exact (Finset.mem_sdiff.mp hv).2 (h2 (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hv).1, hvNotB⟩))
      have hsubBag : A \ L ⊆ D.bag t := fun v hv => by
        have hvA := (Finset.mem_sdiff.mp hv).1
        have hv_lt := Finset.mem_range.mp (hw.1.subset_range_left hvA)
        have hdeg : s ≤ (G.nbrFinset v).card := by
          by_contra hlt; push Not at hlt
          exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv_lt, hlt⟩)
        exact D.highDeg_mem_largeBag hD hunbr hadh ht hv_lt hdeg
      simp only [util, Finset.inter_eq_left.mpr hsubBag, Finset.inter_eq_left.mpr hsubB, sub_self]
    have hutil_add : ∀ X Y : Finset ℕ, Disjoint X Y → util (X ∪ Y) = util X + util Y := by
      intro X Y hd
      simp only [util, Finset.union_inter_distrib_right,
        Finset.card_union_of_disjoint (hd.mono Finset.inter_subset_left Finset.inter_subset_left)]
      push_cast; omega
    have hutil_AL : 0 < util (A ∩ L) := by
      have hU : (A ∩ L) ∪ (A \ L) = A := by ext v; simp
      have hd : Disjoint (A ∩ L) (A \ L) := by rw [Finset.disjoint_left]; intro v h1 h2; exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
      have heq := hutil_add (A ∩ L) (A \ L) hd
      rw [hU, hutil_AnotL, add_zero] at heq
      omega
    -- Collect components of `H` as finsets `compC c ⊆ A ∩ L`.
    let _ : Fintype H.ConnectedComponent := Fintype.ofSurjective H.connectedComponentMk fun c => c.exists_rep
    let compC (c : H.ConnectedComponent) : Finset ℕ :=
      (A ∩ L).filter fun v => ∃ hv : v ∈ A ∩ L, H.connectedComponentMk ⟨v, hv⟩ = c
    have hcompC_ne : ∀ c : H.ConnectedComponent, (compC c).Nonempty := fun c => by
      obtain ⟨⟨v, hv⟩, rfl⟩ := c.exists_rep
      exact ⟨v, Finset.mem_filter.mpr ⟨hv, hv, rfl⟩⟩
    have hcompC_sub : ∀ c : H.ConnectedComponent, compC c ⊆ A ∩ L := fun _ => Finset.filter_subset _ _
    have hcompC_disj : ∀ c₁ c₂ : H.ConnectedComponent, c₁ ≠ c₂ → Disjoint (compC c₁) (compC c₂) := by
      intro c₁ c₂ hne
      rw [Finset.disjoint_left]
      intro v h1 h2
      obtain ⟨_, _, hc1⟩ := Finset.mem_filter.mp h1
      obtain ⟨_, _, hc2⟩ := Finset.mem_filter.mp h2
      exact hne (hc1.symm.trans hc2)
    have hcompC_union : (Finset.univ : Finset H.ConnectedComponent).biUnion compC = A ∩ L := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, compC, Finset.mem_filter]
      exact ⟨fun ⟨_, hv, _, _⟩ => hv, fun hv => ⟨H.connectedComponentMk ⟨v, hv⟩, hv, hv, rfl⟩⟩
    -- Since `H` is nonempty and not connected, there are at least 2 connected components!
    have h2comp : 2 ≤ (Finset.univ : Finset H.ConnectedComponent).card := by
      have : Nonempty ((A ∩ L : Finset ℕ) : Set ℕ) := ⟨⟨hAL_ne.choose, Finset.mem_coe.mpr hAL_ne.choose_spec⟩⟩
      by_contra hlt; push Not at hlt
      apply hnot_conn
      refine ⟨fun a b => ?_⟩
      have hle1 : (Finset.univ : Finset H.ConnectedComponent).card ≤ 1 := by omega
      have heq : H.connectedComponentMk a = H.connectedComponentMk b :=
        Finset.card_le_one.mp hle1 (H.connectedComponentMk a) (Finset.mem_univ _)
          (H.connectedComponentMk b) (Finset.mem_univ _)
      exact SimpleGraph.ConnectedComponent.exact heq
    -- Pick a component `c₀` minimizing `util (compC c)`.
    have huniv_ne : (Finset.univ : Finset H.ConnectedComponent).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨c₀, _, hc₀_min⟩ := (Finset.univ : Finset H.ConnectedComponent).exists_min_image
      (fun c => util (compC c)) huniv_ne
    let C := compC c₀
    have hC_sub_AL : C ⊆ A ∩ L := hcompC_sub c₀
    have hC_sub_A : C ⊆ A := hC_sub_AL.trans Finset.inter_subset_left
    have hC_ne : C.Nonempty := hcompC_ne c₀
    -- Show `util (A \ C) > 0`!
    have hutil_AL_minus_C : 0 < util ((A ∩ L) \ C) := by
      have heq_sdiff : (A ∩ L) \ C = ((Finset.univ : Finset H.ConnectedComponent).erase c₀).biUnion compC := by
        ext v
        simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true,
          C, compC, Finset.mem_filter]
        constructor
        · rintro ⟨hv, hnot⟩
          refine ⟨H.connectedComponentMk ⟨v, hv⟩, fun heq => hnot ⟨hv, hv, heq⟩, hv, hv, rfl⟩
        · rintro ⟨c, hne, hv, _, rfl⟩
          exact ⟨hv, fun ⟨_, _, heq⟩ => hne heq⟩
      have hsum_er : util (A ∩ L) = util C + util ((A ∩ L) \ C) := by
        have hU : C ∪ ((A ∩ L) \ C) = A ∩ L := Finset.union_sdiff_of_subset hC_sub_AL
        rw [← hutil_add C ((A ∩ L) \ C) Finset.disjoint_sdiff, hU]
      by_cases hc₀_le : util C ≤ 0
      · omega
      · -- `util C > 0`, and there exists another component `c₁ ≠ c₀` with `util (compC c₁) ≥ util C > 0`.
        have hsum_pos : ∀ S : Finset H.ConnectedComponent,
            (∀ c ∈ S, 0 < util (compC c)) → S.Nonempty → 0 < util (S.biUnion compC) := by
          intro S
          induction S using Finset.induction_on with
          | empty => intro _ hne; exact (Finset.not_nonempty_empty hne).elim
          | @insert c S hcS ih =>
            intro hpos _
            rw [Finset.biUnion_insert, hutil_add]
            · by_cases hS : S = ∅
              · subst hS
                have hc_pos := hpos c (Finset.mem_insert_self _ _)
                simp only [Finset.biUnion_empty, util, Finset.empty_inter, Finset.card_empty,
                  Nat.cast_zero, sub_self, add_zero] at hc_pos ⊢
                exact hc_pos
              · have := ih (fun c' hc' => hpos c' (Finset.mem_insert_of_mem hc')) (Finset.nonempty_iff_ne_empty.mpr hS)
                have := hpos c (Finset.mem_insert_self _ _)
                omega
            · rw [Finset.disjoint_left]
              intro v hv1 hv2
              obtain ⟨c', hc'S, hv2'⟩ := Finset.mem_biUnion.mp hv2
              exact Finset.disjoint_left.mp (hcompC_disj c c' (fun h => hcS (h ▸ hc'S))) hv1 hv2'
        rw [heq_sdiff]
        apply hsum_pos
        · intro c _; have := hc₀_min c (Finset.mem_univ _); dsimp only [C] at hc₀_le; omega
        · rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ c₀)]; omega
    have hutil_AC : 0 < util (A \ C) := by
      have hU : ((A ∩ L) \ C) ∪ (A \ L) = A \ C := by
        ext v; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
        constructor
        · rintro (⟨⟨hA, _⟩, hC⟩ | ⟨hA, hL⟩)
          · exact ⟨hA, hC⟩
          · exact ⟨hA, fun h => hL (Finset.mem_inter.mp (hC_sub_AL h)).2⟩
        · rintro ⟨hA, hC⟩
          by_cases hL : v ∈ L
          · exact Or.inl ⟨⟨hA, hL⟩, hC⟩
          · exact Or.inr ⟨hA, hL⟩
      have hd : Disjoint ((A ∩ L) \ C) (A \ L) := by
        rw [Finset.disjoint_left]
        intro v h1 h2
        exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp (Finset.mem_sdiff.mp h1).1).2
      rw [← hU, hutil_add _ _ hd, hutil_AnotL, add_zero]
      exact hutil_AL_minus_C
    -- Claim: `(A \ C, B ∪ C)` is a separation of `G`!
    have hsep_C : G.IsSeparation (A \ C) (B ∪ C) := by
      refine ⟨?_, ?_⟩
      · ext v
        simp only [Finset.mem_union, Finset.mem_sdiff]
        rw [← hw.1.1, Finset.mem_union]
        constructor
        · rintro (⟨hA, _⟩ | hB | hC)
          · exact Or.inl hA
          · exact Or.inr hB
          · exact Or.inl (hC_sub_A hC)
        · rintro (hA | hB)
          · by_cases hC : v ∈ C
            · exact Or.inr (Or.inr hC)
            · exact Or.inl ⟨hA, hC⟩
          · exact Or.inr (Or.inl hB)
      · intro u hu v hv hadj
        have huAB : u ∈ A \ B := Finset.mem_sdiff.mpr
          ⟨(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hu).1).1,
           fun hB => (Finset.mem_sdiff.mp hu).2 (Finset.mem_union_left _ hB)⟩
        have huNotC : u ∉ C := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hu).1).2
        rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hv).1 with hvB | hvC
        · by_cases hvA : v ∈ A
          · -- Then `v ∈ C` (since `v ∉ A \ C`), contradiction with `u ∈ A ∩ L` and `C` a component!
            have hvC' : v ∈ C := by_contra fun hn => (Finset.mem_sdiff.mp hv).2 (Finset.mem_sdiff.mpr ⟨hvA, hn⟩)
            have huAL : u ∈ A ∩ L := Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp huAB).1, h2 huAB⟩
            have hvAL : v ∈ A ∩ L := hC_sub_AL hvC'
            have hreach : H.Reachable ⟨v, hvAL⟩ ⟨u, huAL⟩ := SimpleGraph.Adj.reachable hadj.symm
            have hcu : H.connectedComponentMk ⟨u, huAL⟩ = c₀ := by
              obtain ⟨_, _, hcv⟩ := Finset.mem_filter.mp hvC'
              exact (SimpleGraph.ConnectedComponent.eq.mpr hreach.symm).trans hcv
            exact huNotC (Finset.mem_filter.mpr ⟨huAL, huAL, hcu⟩)
          · exact hw.1.2 u huAB v (Finset.mem_sdiff.mpr ⟨hvB, hvA⟩) hadj
        · have huAL : u ∈ A ∩ L := Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp huAB).1, h2 huAB⟩
          have hvAL : v ∈ A ∩ L := hC_sub_AL hvC
          have hreach : H.Reachable ⟨v, hvAL⟩ ⟨u, huAL⟩ := SimpleGraph.Adj.reachable hadj.symm
          have hcu : H.connectedComponentMk ⟨u, huAL⟩ = c₀ := by
            obtain ⟨_, _, hcv⟩ := Finset.mem_filter.mp hvC
            exact (SimpleGraph.ConnectedComponent.eq.mpr hreach.symm).trans hcv
          exact huNotC (Finset.mem_filter.mpr ⟨huAL, huAL, hcu⟩)
    have hinter_C : (A \ C) ∩ (B ∪ C) = (A \ C) ∩ B := by
      ext v; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union]; tauto
    have hw_C : D.IsNonLeanWitness G k (A \ C) (B ∪ C) t t := by
      refine ⟨hsep_C, ?_, ?_, ?_, fun S hS => (D.not_isPathAdhesion_self t S hS).elim⟩
      · rw [hinter_C]
        exact lt_of_le_of_lt (Finset.card_le_card (Finset.inter_subset_inter_right Finset.sdiff_subset)) hw.2.1
      · rw [hinter_C]
        simp only [util, Finset.inter_comm (A \ C) (D.bag t)] at hutil_AC
        omega
      · rw [hinter_C]
        have h1' : ((A \ C) ∩ B).card ≤ (A ∩ B).card :=
          Finset.card_le_card (Finset.inter_subset_inter_right Finset.sdiff_subset)
        have h2' : (D.bag t ∩ B).card ≤ (D.bag t ∩ (B ∪ C)).card :=
          Finset.card_le_card (Finset.inter_subset_inter_left Finset.subset_union_left)
        have := hw.2.2.2.1
        omega
    have hle := hmin (A \ C) (B ∪ C) hw_C
    have hlt : (A \ C).card < A.card := by
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun heq => ?_⟩)
      obtain ⟨v, hvC⟩ := hC_ne
      have : v ∈ A \ C := heq.symm ▸ hC_sub_A hvC
      exact (Finset.mem_sdiff.mp this).2 hvC
    omega
  -- Condition (6): `G[A \ B]` has at most `k` connected components.
  have h6 : Nat.card (G.adj.induce ((A \ B : Finset ℕ) : Set ℕ)).ConnectedComponent ≤ k := by
    let Hab := G.adj.induce ((A \ B : Finset ℕ) : Set ℕ)
    let _ : Fintype Hab.ConnectedComponent := Fintype.ofSurjective Hab.connectedComponentMk fun c => c.exists_rep
    rw [Nat.card_eq_fintype_card]
    let compAB (c : Hab.ConnectedComponent) : Finset ℕ :=
      (A \ B).filter fun v => ∃ hv : v ∈ A \ B, Hab.connectedComponentMk ⟨v, hv⟩ = c
    have hcompAB_ne : ∀ c : Hab.ConnectedComponent, (compAB c).Nonempty := fun c => by
      obtain ⟨⟨v, hv⟩, rfl⟩ := c.exists_rep
      exact ⟨v, Finset.mem_filter.mpr ⟨hv, hv, rfl⟩⟩
    have hcompAB_sub : ∀ c : Hab.ConnectedComponent, compAB c ⊆ A \ B := fun _ => Finset.filter_subset _ _
    have hcompAB_disj : ∀ c₁ c₂ : Hab.ConnectedComponent, c₁ ≠ c₂ → Disjoint (compAB c₁) (compAB c₂) := by
      intro c₁ c₂ hne
      rw [Finset.disjoint_left]
      intro v h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
    -- For ANY component `C = compAB c`, `(A \ C, B ∪ C)` is a separation with `(A \ C) ∩ (B ∪ C) = A ∩ B`.
    have hsep_AB : ∀ c : Hab.ConnectedComponent,
        G.IsSeparation (A \ compAB c) (B ∪ compAB c) ∧
        (A \ compAB c) ∩ (B ∪ compAB c) = A ∩ B := by
      intro c
      let C := compAB c
      have hC_sub_AB : C ⊆ A \ B := hcompAB_sub c
      have hC_sub_A : C ⊆ A := hC_sub_AB.trans Finset.sdiff_subset
      have hC_disj_B : Disjoint C B := Finset.disjoint_of_subset_left hC_sub_AB Finset.sdiff_disjoint
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · ext v; simp only [Finset.mem_union, Finset.mem_sdiff]; rw [← hw.1.1, Finset.mem_union]
        constructor
        · rintro (⟨hA, _⟩ | hB | hC)
          · exact Or.inl hA
          · exact Or.inr hB
          · exact Or.inl (hC_sub_A hC)
        · rintro (hA | hB)
          · by_cases hC : v ∈ C
            · exact Or.inr (Or.inr hC)
            · exact Or.inl ⟨hA, hC⟩
          · exact Or.inr (Or.inl hB)
      · intro u hu v hv hadj
        have huAB : u ∈ A \ B := Finset.mem_sdiff.mpr
          ⟨(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hu).1).1,
           fun hB => (Finset.mem_sdiff.mp hu).2 (Finset.mem_union_left _ hB)⟩
        have huNotC : u ∉ C := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hu).1).2
        rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hv).1 with hvB | hvC
        · by_cases hvA : v ∈ A
          · have hvC' : v ∈ C := by_contra fun hn => (Finset.mem_sdiff.mp hv).2 (Finset.mem_sdiff.mpr ⟨hvA, hn⟩)
            exact Finset.disjoint_left.mp hC_disj_B hvC' hvB
          · exact hw.1.2 u huAB v (Finset.mem_sdiff.mpr ⟨hvB, hvA⟩) hadj
        · have hvAB : v ∈ A \ B := hC_sub_AB hvC
          have hreach : Hab.Reachable ⟨v, hvAB⟩ ⟨u, huAB⟩ := SimpleGraph.Adj.reachable hadj.symm
          have hcu : Hab.connectedComponentMk ⟨u, huAB⟩ = c := by
            obtain ⟨_, _, hcv⟩ := Finset.mem_filter.mp hvC
            exact (SimpleGraph.ConnectedComponent.eq.mpr hreach.symm).trans hcv
          exact huNotC (Finset.mem_filter.mpr ⟨huAB, huAB, hcu⟩)
      · ext v; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨⟨hA, hNotC⟩, hB | hC⟩
          · exact ⟨hA, hB⟩
          · exact (hNotC hC).elim
        · rintro ⟨hA, hB⟩
          exact ⟨⟨hA, fun hC => Finset.disjoint_left.mp hC_disj_B hC hB⟩, Or.inl hB⟩
    -- Every component `compAB c` must meet `D.bag t` (else dropping it gives a smaller witness!).
    have hmeet : ∀ c : Hab.ConnectedComponent, (D.bag t ∩ compAB c).Nonempty := by
      intro c
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      obtain ⟨hsepC, hinterC⟩ := hsep_AB c
      have hbag_eq : D.bag t ∩ (A \ compAB c) = D.bag t ∩ A := by
        ext v; simp only [Finset.mem_inter, Finset.mem_sdiff]
        exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩,
          fun ⟨h1, h2⟩ => ⟨h1, h2, fun hC =>
            Finset.notMem_empty v (hemp ▸ Finset.mem_inter.mpr ⟨h1, hC⟩)⟩⟩
      have hwC : D.IsNonLeanWitness G k (A \ compAB c) (B ∪ compAB c) t t := by
        refine ⟨hsepC, ?_, ?_, ?_, fun S hS => (D.not_isPathAdhesion_self t S hS).elim⟩
        · rw [hinterC]; exact hw.2.1
        · rw [hinterC, hbag_eq]; exact hw.2.2.1
        · rw [hinterC]
          exact lt_of_lt_of_le hw.2.2.2.1
            (Finset.card_le_card (Finset.inter_subset_inter_left Finset.subset_union_left))
      have hle := hmin (A \ compAB c) (B ∪ compAB c) hwC
      obtain ⟨v, hvC⟩ := hcompAB_ne c
      have hlt : (A \ compAB c).card < A.card := by
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun heq => ?_⟩)
        exact (Finset.mem_sdiff.mp (heq.symm ▸ (Finset.mem_sdiff.mp (hcompAB_sub c hvC)).1)).2 hvC
      omega
    -- If there are `> k` components, dropping one `c₀` leaves `≥ k` components, each meeting `D.bag t`,
    -- so `|D.bag t ∩ (A \ compAB c₀)| ≥ k > |A ∩ B|`, contradicting minimality of `|A|`!
    by_contra hgt; push Not at hgt
    have hgt' : k < Fintype.card Hab.ConnectedComponent := hgt
    have huniv_ne : (Finset.univ : Finset Hab.ConnectedComponent).Nonempty := by
      rw [← Finset.card_pos, Finset.card_univ]; omega
    obtain ⟨c₀, _⟩ := huniv_ne
    obtain ⟨hsepC, hinterC⟩ := hsep_AB c₀
    have hge_k : k ≤ (D.bag t ∩ (A \ compAB c₀)).card := by
      let rest := (Finset.univ : Finset Hab.ConnectedComponent).erase c₀
      have hsub : rest.biUnion (fun c => D.bag t ∩ compAB c) ⊆ D.bag t ∩ (A \ compAB c₀) := by
        intro v hv
        obtain ⟨c, hc, hvc⟩ := Finset.mem_biUnion.mp hv
        have hne : c ≠ c₀ := (Finset.mem_erase.mp hc).1
        refine Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hvc).1, Finset.mem_sdiff.mpr
          ⟨(Finset.mem_sdiff.mp (hcompAB_sub c (Finset.mem_inter.mp hvc).2)).1,
           fun h0 => Finset.disjoint_left.mp (hcompAB_disj c c₀ hne) (Finset.mem_inter.mp hvc).2 h0⟩⟩
      have hdisj_r : (rest : Set Hab.ConnectedComponent).PairwiseDisjoint (fun c => D.bag t ∩ compAB c) := by
        intro c₁ _ c₂ _ hne
        exact (hcompAB_disj c₁ c₂ hne).mono Finset.inter_subset_right Finset.inter_subset_right
      calc k ≤ rest.card := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_univ]; omega
        _ = ∑ _c ∈ rest, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ c ∈ rest, (D.bag t ∩ compAB c).card :=
            Finset.sum_le_sum fun c _ => Finset.card_pos.mpr (hmeet c)
        _ = (rest.biUnion fun c => D.bag t ∩ compAB c).card := (Finset.card_biUnion hdisj_r).symm
        _ ≤ (D.bag t ∩ (A \ compAB c₀)).card := Finset.card_le_card hsub
    have hwC : D.IsNonLeanWitness G k (A \ compAB c₀) (B ∪ compAB c₀) t t := by
      refine ⟨hsepC, ?_, ?_, ?_, fun S hS => (D.not_isPathAdhesion_self t S hS).elim⟩
      · rw [hinterC]; exact hw.2.1
      · rw [hinterC]; exact lt_of_lt_of_le hw.2.1 hge_k
      · rw [hinterC]
        exact lt_of_lt_of_le hw.2.2.2.1
          (Finset.card_le_card (Finset.inter_subset_inter_left Finset.subset_union_left))
    have hle := hmin (A \ compAB c₀) (B ∪ compAB c₀) hwC
    obtain ⟨v, hvC⟩ := hcompAB_ne c₀
    have hlt : (A \ compAB c₀).card < A.card := by
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun heq => ?_⟩)
      exact (Finset.mem_sdiff.mp (heq.symm ▸ (Finset.mem_sdiff.mp (hcompAB_sub c₀ hvC)).1)).2 hvC
    omega
  exact ⟨A, B, hw, h1, h2, h3, h4, h5, h6⟩

end MinorDecomp
