module

public import MinorDecomp.Lean.Superbranch
import MinorDecomp.Wram.FastArithHook

/-!
# Minimal non-lean-witnesses (Korhonen, Section 15.4, Lemma 15.22)

Korhonen's Lemma 15.22 (`lem:smallleanfindminiwitness`) finds a *minimal*
non-`k`-lean-witness for a tree decomposition `𝒯 = (T, bag)`. This file states Korhonen's
definition of a minimal witness for the stored `TreeDecomp`, and proves the two facts that the
algorithm of
Lemma 15.22 rests on.

* `TreeDecomp.vDist`: the number `d_{t₁,t₂}(v)`, the distance in `T` from the `(t₁, t₂)`-path to
  the closest node whose bag contains `v`.
* `TreeDecomp.IsMinNonLeanWitness`: a non-`k`-lean-witness `(A, B, t₁, t₂)` that minimizes the
  distance of `t₁` and `t₂`, then the size of `A ∩ B` among the separators of
  `(bag(t₁) ∩ A, bag(t₂) ∩ B)`, then `∑_{v ∈ A ∩ B} d_{t₁,t₂}(v)` among them.
* `not_isNonLeanWitness_of_flow`: the test of "Finding a non-`k`-lean-witness"
  for two given nodes. If every pair `X₁ ⊆ bag(t₁)`, `X₂ ⊆ bag(t₂)` with
  `|X₁| = |X₂| ≤ k` has no separator smaller than `min(|X₁|, α)`, where `α` is the size of the
  smallest `(t₁, t₂)`-adhesion, then there is no witness `(A, B, t₁, t₂)`.
* `isMinNonLeanWitness_of_minWeight`: the step "Minimalizing the witness".
  For a witness `(A, B, t₁, t₂)` with `t₁, t₂` at the least distance, a separator `S` of minimum
  weight `w(v) = |V(T)| · |V(G)| + d_{t₁,t₂}(v)` gives a minimal witness `(A', B', t₁, t₂)` for
  any separation `(A', B')` with `A' ∩ B' = S` and the two sides on the right sides.
-/

@[expose] public section

open Finset

namespace MinorDecomp

namespace Graph

/-- A separator of two sets separates any two smaller sets. -/
lemma IsSeparator.mono {G : Graph} {X₁ X₂ Y₁ Y₂ S : Finset ℕ} (hS : G.IsSeparator X₁ X₂ S)
    (h₁ : Y₁ ⊆ X₁) (h₂ : Y₂ ⊆ X₂) : G.IsSeparator Y₁ Y₂ S :=
  ⟨hS.1, fun u hu v hv p hp => hS.2 u (h₁ hu) v (h₂ hv) p hp⟩

end Graph

namespace TreeDecomp

/-! ## The distance `d_{t₁,t₂}(v)` -/

/-- The node `x` lies on the `(t₁, t₂)`-path of the tree `T`. -/
def OnPath (D : TreeDecomp) (t₁ t₂ x : Fin D.k) : Prop :=
  ∃ p : D.tree.Walk t₁ t₂, p.IsPath ∧ x ∈ p.support

/-- Korhonen, Section 15.4: "for two nodes `t₁, t₂ ∈ V(T)` and a vertex
`v ∈ V(G)`, let us denote by `d_{t₁,t₂}(v)` the distance in `T` from the unique `t₁`-`t₂`-path
to the closest node of `T` whose bag contains `v`." It is `0` when no bag contains `v`. -/
noncomputable def vDist (D : TreeDecomp) (t₁ t₂ : Fin D.k) (v : ℕ) : ℕ :=
  sInf {d | ∃ t x : Fin D.k, v ∈ D.bag t ∧ D.OnPath t₁ t₂ x ∧ D.tree.dist t x = d}

/-- In a tree, the distance of two nodes is less than the number of nodes. -/
lemma dist_lt_k (D : TreeDecomp) (hT : D.tree.IsTree) (t x : Fin D.k) : D.tree.dist t x < D.k := by
  obtain ⟨p⟩ := hT.1.preconnected t x
  have h1 := SimpleGraph.dist_le p.toPath.1
  have h2 := p.toPath.2.length_lt
  rw [Fintype.card_fin] at h2
  omega

/-- `d_{t₁,t₂}(v) < |V(T)|` for every vertex `v` of a tree decomposition. -/
lemma vDist_lt_k (D : TreeDecomp) (hT : D.tree.IsTree) (t₁ t₂ : Fin D.k) (v : ℕ) :
    D.vDist t₁ t₂ v < D.k := by
  by_cases hne : {d | ∃ t x : Fin D.k, v ∈ D.bag t ∧ D.OnPath t₁ t₂ x ∧ D.tree.dist t x = d}.Nonempty
  · obtain ⟨d, t, x, hv, hx, rfl⟩ := hne
    exact lt_of_le_of_lt (Nat.sInf_le ⟨t, x, hv, hx, rfl⟩) (D.dist_lt_k hT t x)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [vDist, hne, Nat.sInf_empty]
    exact Nat.pos_of_ne_zero fun h => by
      have := t₁.2
      omega

/-! ## Minimal non-lean-witnesses -/

/-- Korhonen, Section 15.4: "a non-`k`-lean-witness `(A, B, t₁, t₂)` for
`𝒯` is a *minimal non-`k`-lean-witness* for `𝒯` if among all non-`k`-lean-witnesses it
1. minimizes the distance between `t₁` and `t₂` in `T`, and
2. subject to 1, among all `(bag(t₁) ∩ A, bag(t₂) ∩ B)`-separators, `A ∩ B` minimizes
   `|A ∩ B|`, and
3. subject to 1 and 2, among all `(bag(t₁) ∩ A, bag(t₂) ∩ B)`-separators, `A ∩ B` minimizes
   `∑_{v ∈ A ∩ B} d_{t₁,t₂}(v)`." -/
def IsMinNonLeanWitness (G : Graph) (k : ℕ) (D : TreeDecomp) (A B : Finset ℕ)
    (t₁ t₂ : Fin D.k) : Prop :=
  D.IsNonLeanWitness G k A B t₁ t₂ ∧
  (∀ A' B' (x y : Fin D.k), D.IsNonLeanWitness G k A' B' x y →
    D.tree.dist t₁ t₂ ≤ D.tree.dist x y) ∧
  (∀ S, G.IsSeparator (D.bag t₁ ∩ A) (D.bag t₂ ∩ B) S → (A ∩ B).card ≤ S.card) ∧
  (∀ S, G.IsSeparator (D.bag t₁ ∩ A) (D.bag t₂ ∩ B) S → S.card = (A ∩ B).card →
    ∑ v ∈ A ∩ B, D.vDist t₁ t₂ v ≤ ∑ v ∈ S, D.vDist t₁ t₂ v)

/-! ## Finding a witness for two given nodes -/

/-- The test of Lemma 15.22 for two given nodes: if for every
`X₁ ⊆ bag(t₁)` and `X₂ ⊆ bag(t₂)` with `|X₁| = |X₂| ≤ k`, every `(X₁, X₂)`-separator `S` has
`|S| ≥ |X₁|` or is at least as large as some `(t₁, t₂)`-adhesion, then there is no
non-`k`-lean-witness of the form `(A, B, t₁, t₂)`.

This is the condition `flow(X₁, X₂) ≥ min(|X₁|, α)` of Lemma 15.22, with `α` the least size of a
`(t₁, t₂)`-adhesion, stated for every separator. -/
theorem not_isNonLeanWitness_of_flow {G : Graph} (hG : G.IsValid) {k : ℕ} {D : TreeDecomp}
    {t₁ t₂ : Fin D.k}
    (h : ∀ X₁ ⊆ D.bag t₁, ∀ X₂ ⊆ D.bag t₂, X₁.card = X₂.card → X₁.card ≤ k →
      ∀ S, G.IsSeparator X₁ X₂ S → X₁.card ≤ S.card ∨ ∃ A, D.IsPathAdhesion t₁ t₂ A ∧ A.card ≤ S.card)
    (A B : Finset ℕ) : ¬ D.IsNonLeanWitness G k A B t₁ t₂ := by
  rintro ⟨hsep, hk, h₁, h₂, hα⟩
  obtain ⟨X₁, hX₁, hc₁⟩ := Finset.exists_subset_card_eq (show (A ∩ B).card + 1 ≤ (D.bag t₁ ∩ A).card by omega)
  obtain ⟨X₂, hX₂, hc₂⟩ := Finset.exists_subset_card_eq (show (A ∩ B).card + 1 ≤ (D.bag t₂ ∩ B).card by omega)
  have hS : G.IsSeparator X₁ X₂ (A ∩ B) :=
    hsep.isSeparator hG (hX₁.trans Finset.inter_subset_right)
      (hX₂.trans Finset.inter_subset_right)
  rcases h X₁ (hX₁.trans Finset.inter_subset_left) X₂ (hX₂.trans Finset.inter_subset_left)
      (by omega) (by omega) _ hS with hle | ⟨S, hS', hle⟩
  · omega
  · have := hα S hS'
    omega

/-! ## Minimalizing the witness -/

/-- The weights of "Minimalizing the witness":
`w(v) = |V(T)| · |V(G)| + d_{t₁,t₂}(v)`. -/
noncomputable def slWeight (G : Graph) (D : TreeDecomp) (t₁ t₂ : Fin D.k) (v : ℕ) : ℕ :=
  D.k * G.n + D.vDist t₁ t₂ v

lemma sum_slWeight (G : Graph) (D : TreeDecomp) (t₁ t₂ : Fin D.k) (S : Finset ℕ) :
    ∑ v ∈ S, D.slWeight G t₁ t₂ v = S.card * (D.k * G.n) + ∑ v ∈ S, D.vDist t₁ t₂ v := by
  simp [slWeight, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]

/-- The `d`-part of the weight of a set of at most `|V(G)|` vertices is below `|V(T)| · |V(G)|`
when `V(G)` is not empty. -/
lemma sum_vDist_lt (G : Graph) (D : TreeDecomp) (hT : D.tree.IsTree) (t₁ t₂ : Fin D.k)
    {S : Finset ℕ} (hS : S ⊆ Finset.range G.n) (hn : 0 < G.n) :
    ∑ v ∈ S, D.vDist t₁ t₂ v < D.k * G.n := by
  have hle : ∑ v ∈ S, D.vDist t₁ t₂ v ≤ ∑ _v ∈ S, (D.k - 1) :=
    Finset.sum_le_sum fun v _ => Nat.le_sub_one_of_lt (D.vDist_lt_k hT t₁ t₂ v)
  have hc : S.card ≤ G.n := by simpa using Finset.card_le_card hS
  rw [Finset.sum_const, smul_eq_mul] at hle
  have hk : 0 < D.k := Nat.lt_of_le_of_lt (Nat.zero_le _) t₁.2
  calc ∑ v ∈ S, D.vDist t₁ t₂ v ≤ S.card * (D.k - 1) := hle
    _ ≤ G.n * (D.k - 1) := Nat.mul_le_mul_right _ hc
    _ < D.k * G.n := by
      rw [Nat.mul_comm D.k]
      exact Nat.mul_lt_mul_of_pos_left (by omega) hn

/-- A separator of minimum weight `w` has minimum size: `|V(T)| · |V(G)|` is more than the
`d`-part of any weight. -/
lemma card_le_of_slWeight_le {G : Graph} {D : TreeDecomp} (hT : D.tree.IsTree) {t₁ t₂ : Fin D.k}
    {S S' : Finset ℕ} (hS : S ⊆ Finset.range G.n) (hS' : S' ⊆ Finset.range G.n)
    (hw : ∑ v ∈ S, D.slWeight G t₁ t₂ v ≤ ∑ v ∈ S', D.slWeight G t₁ t₂ v) :
    S.card ≤ S'.card := by
  rcases Nat.eq_zero_or_pos G.n with hn | hn
  · have : S = ∅ := by
      rw [hn, Finset.range_zero, Finset.subset_empty] at hS; exact hS
    simp [this]
  rw [sum_slWeight, sum_slWeight] at hw
  have h' := sum_vDist_lt G D hT t₁ t₂ hS' hn
  by_contra hlt
  push Not at hlt
  have : (S'.card + 1) * (D.k * G.n) ≤ S.card * (D.k * G.n) := Nat.mul_le_mul_right _ hlt
  rw [Nat.add_mul, one_mul] at this
  omega

/-- **Korhonen, Lemma 15.22, "Minimalizing the witness"**. Let
`(A, B, t₁, t₂)` be a non-`k`-lean-witness whose nodes are at the least distance among all
witnesses. Let `S` be a `(bag(t₁) ∩ A, bag(t₂) ∩ B)`-separator of minimum weight
`w(v) = |V(T)| · |V(G)| + d_{t₁,t₂}(v)`, and `(A', B')` a separation with
`bag(t₁) ∩ A ⊆ A'`, `bag(t₂) ∩ B ⊆ B'` and `A' ∩ B' = S`. Then `(A', B', t₁, t₂)` is a minimal
non-`k`-lean-witness.

The separators in conditions 2 and 3 of the definition are those of
`(bag(t₁) ∩ A', bag(t₂) ∩ B')`. These sets contain `bag(t₁) ∩ A` and `bag(t₂) ∩ B`, so each such
separator is also a separator of the smaller sets, and `S` has weight at most its weight. -/
theorem isMinNonLeanWitness_of_minWeight {G : Graph} (hG : G.IsValid) {k : ℕ} {D : TreeDecomp}
    (hD : D.IsTreeDecomposition G) {A B : Finset ℕ} {t₁ t₂ : Fin D.k}
    (hw : D.IsNonLeanWitness G k A B t₁ t₂)
    (hdist : ∀ A' B' (x y : Fin D.k), D.IsNonLeanWitness G k A' B' x y →
      D.tree.dist t₁ t₂ ≤ D.tree.dist x y)
    {S : Finset ℕ} (hS : G.IsSeparator (D.bag t₁ ∩ A) (D.bag t₂ ∩ B) S)
    (hmin : ∀ S', G.IsSeparator (D.bag t₁ ∩ A) (D.bag t₂ ∩ B) S' →
      ∑ v ∈ S, D.slWeight G t₁ t₂ v ≤ ∑ v ∈ S', D.slWeight G t₁ t₂ v)
    {A' B' : Finset ℕ} (hsep : G.IsSeparation A' B') (h₁ : D.bag t₁ ∩ A ⊆ A')
    (h₂ : D.bag t₂ ∩ B ⊆ B') (hAB : A' ∩ B' = S) :
    D.IsMinNonLeanWitness G k A' B' t₁ t₂ := by
  have hT : D.tree.IsTree := hD.2.2.1
  obtain ⟨hsepAB, hk, hc₁, hc₂, hα⟩ := hw
  have hABsep : G.IsSeparator (D.bag t₁ ∩ A) (D.bag t₂ ∩ B) (A ∩ B) :=
    hsepAB.isSeparator hG Finset.inter_subset_right Finset.inter_subset_right
  have hSAB : S.card ≤ (A ∩ B).card :=
    card_le_of_slWeight_le hT hS.1 hABsep.1 (hmin _ hABsep)
  have hsub₁ : D.bag t₁ ∩ A ⊆ D.bag t₁ ∩ A' := fun v hv =>
    Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1, h₁ hv⟩
  have hsub₂ : D.bag t₂ ∩ B ⊆ D.bag t₂ ∩ B' := fun v hv =>
    Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1, h₂ hv⟩
  have hd₁ := Finset.card_le_card hsub₁
  have hd₂ := Finset.card_le_card hsub₂
  refine ⟨⟨hsep, ?_, ?_, ?_, fun S' hS' => ?_⟩, hdist, fun S' hS' => ?_, fun S' hS' hc => ?_⟩
  · rw [hAB]; omega
  · rw [hAB]; omega
  · rw [hAB]; omega
  · rw [hAB]; have := hα S' hS'; omega
  · rw [hAB]
    have hS'' := hS'.mono hsub₁ hsub₂
    exact card_le_of_slWeight_le hT hS.1 hS''.1 (hmin _ hS'')
  · rw [hAB] at hc ⊢
    have hS'' := hS'.mono hsub₁ hsub₂
    have := hmin _ hS''
    rw [sum_slWeight, sum_slWeight, hc] at this
    omega

end TreeDecomp

end MinorDecomp
