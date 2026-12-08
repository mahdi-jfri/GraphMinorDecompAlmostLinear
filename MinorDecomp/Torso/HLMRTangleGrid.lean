module

public import MinorDecomp.Planar.Main
public import MinorDecomp.Torso.HLMRDecomp
import GraphMinor.GM10.Section12
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Tangle-controlled grid minors (`HLMRTangleGrid`)

From a tangle `𝒯` of order `θ ≥ planarForcingBound (a * a)` in `toHypergraph G hG` and `2 ≤ n`
with `2 * n ≤ a`, this file extracts a `grid (2 * n) (2 * n)` minor model `M` in `G` that is
controlled by `𝒯` at order `n`: no separation `(X, Y) ∈ 𝒯` of order `< n` can place an entire
row of `M` inside `X.vertexSet`.

When `𝒯` is `Z`-focused (`IsFocusedTangle hG Z θ 𝒯`), every `< n`-separation `(A, C)` of `G`
with `Z ⊆ A` orients toward `C` in `𝒯`, so no full row of `M` can lie inside `C`
(`exists_controlled_grid_of_focused_tangle`).
-/

namespace MinorDecomp

open GraphMinor GraphMinor.Hypergraph GraphMinor.GM10

/-- A simple path `p` in `G` that starts outside `X.vertexSet` and visits some vertex in
`X.vertexSet` must hit `(X ∩ Y).vertexSet` for any hypergraph separation `(X, Y)` of
`toHypergraph G hG`. -/
private lemma simplePath_hits_sep {G : Graph} (hG : G.IsValid)
    {X Y : GraphMinor.Hypergraph ℕ (Fin G.m)}
    (hsep : (toHypergraph G hG).IsSeparation X Y)
    {p : List ℕ} (hp : G.IsSimplePath p)
    {a b : ℕ} (ha_head : p.head? = some a) (ha_notX : a ∉ X.vertexSet)
    (hb_mem : b ∈ p) (hb_X : b ∈ X.vertexSet) :
    ∃ w ∈ p, w ∈ (X ∩ Y).vertexSet := by
  have hp_ne : p ≠ [] := fun h => by simp [h] at ha_head
  have ha_eq : p[0]'(List.length_pos_of_ne_nil hp_ne) = a := by
    cases p with
    | nil => exact absurd rfl hp_ne
    | cons x xs => simpa using ha_head
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hb_mem
  suffices hstep : ∀ m (hm : m < p.length), p[m]'hm ∈ X.vertexSet →
      ∃ w ∈ p, w ∈ (X ∩ Y).vertexSet from hstep k hk hb_X
  intro m
  induction m with
  | zero =>
    intro hm h0
    rw [ha_eq] at h0
    exact absurd h0 ha_notX
  | succ m ih =>
    intro hm hmX
    by_cases hprev : p[m]'(by omega) ∈ X.vertexSet
    · exact ih (by omega) hprev
    · have hadj : G.adj.Adj (p[m]'(by omega)) (p[m + 1]'hm) := hp.2.2.2 m hm
      rcases hadj with ⟨hne, e, he, hdir⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
      have hne_e : (G.edge ⟨j, hj⟩).1 ≠ (G.edge ⟨j, hj⟩).2 := by
        rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact h1 ▸ h2 ▸ hne
        · exact h1 ▸ h2 ▸ hne.symm
      have hinc1 : (toHypergraph G hG).Inc ⟨j, hj⟩ (p[m]'(by omega)) := by
        refine ⟨hne_e, ?_⟩
        rcases hdir with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact Or.inl h1.symm
        · exact Or.inr h2.symm
      have hinc2 : (toHypergraph G hG).Inc ⟨j, hj⟩ (p[m + 1]'hm) := by
        refine ⟨hne_e, ?_⟩
        rcases hdir with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact Or.inr h2.symm
        · exact Or.inl h1.symm
      have hinc1_or : X.Inc ⟨j, hj⟩ (p[m]'(by omega)) ∨ Y.Inc ⟨j, hj⟩ (p[m]'(by omega)) := by
        rw [← hsep.union_eq] at hinc1; exact hinc1
      have hinc1Y : Y.Inc ⟨j, hj⟩ (p[m]'(by omega)) :=
        hinc1_or.resolve_left fun h => hprev (X.vertex_mem_of_inc h)
      have hjY : (⟨j, hj⟩ : Fin G.m) ∈ Y.edgeSet := Y.edge_mem_of_inc hinc1Y
      have hinc2_or : X.Inc ⟨j, hj⟩ (p[m + 1]'hm) ∨ Y.Inc ⟨j, hj⟩ (p[m + 1]'hm) := by
        rw [← hsep.union_eq] at hinc2; exact hinc2
      have hinc2Y : Y.Inc ⟨j, hj⟩ (p[m + 1]'hm) :=
        hinc2_or.resolve_left fun h => by
          have hjX : (⟨j, hj⟩ : Fin G.m) ∈ X.edgeSet := X.edge_mem_of_inc h
          have : (⟨j, hj⟩ : Fin G.m) ∈ (X ∩ Y).edgeSet := ⟨hjX, hjY⟩
          rw [hsep.edgeSet_inter_eq] at this
          exact this
      exact ⟨p[m + 1]'hm, List.getElem_mem hm, hmX, Y.vertex_mem_of_inc hinc2Y⟩

/-- Convert a graph separation `(A, C)` of `G` into a hypergraph separation `(X, Y)` of
`toHypergraph G hG` with `X.vertexSet = A` and `Y.vertexSet = C`. -/
private lemma graph_sep_to_hypergraph_sep {G : Graph} (hG : G.IsValid)
    {A C : Finset ℕ} (hsep : G.IsSeparation A C) :
    ∃ X Y : GraphMinor.Hypergraph ℕ (Fin G.m),
      (toHypergraph G hG).IsSeparation X Y ∧
      X.vertexSet = (A : Set ℕ) ∧
      Y.vertexSet = (C : Set ℕ) ∧
      separationOrder X Y = (A ∩ C).card := by
  let H := toHypergraph G hG
  let X : GraphMinor.Hypergraph ℕ (Fin G.m) := {
    vertexSet := (A : Set ℕ)
    edgeSet := {j : Fin G.m | j ∈ H.edgeSet ∧ (G.edge j).1 ∈ A ∧ (G.edge j).2 ∈ A}
    Inc := fun j v => ((G.edge j).1 ∈ A ∧ (G.edge j).2 ∈ A) ∧ H.Inc j v
    vertexSet_finite := A.finite_toSet
    edgeSet_finite := Set.toFinite _
    edge_mem_of_inc := fun _ _ h => ⟨H.edge_mem_of_inc h.2, h.1⟩
    vertex_mem_of_inc := fun j v h => by
      rcases h.2.2 with rfl | rfl
      · exact h.1.1
      · exact h.1.2
  }
  let Y : GraphMinor.Hypergraph ℕ (Fin G.m) := {
    vertexSet := (C : Set ℕ)
    edgeSet := {j : Fin G.m | j ∈ H.edgeSet ∧ ¬ ((G.edge j).1 ∈ A ∧ (G.edge j).2 ∈ A)}
    Inc := fun j v => ¬ ((G.edge j).1 ∈ A ∧ (G.edge j).2 ∈ A) ∧ H.Inc j v
    vertexSet_finite := C.finite_toSet
    edgeSet_finite := Set.toFinite _
    edge_mem_of_inc := fun _ _ h => ⟨H.edge_mem_of_inc h.2, h.1⟩
    vertex_mem_of_inc := fun j v h => by
      have hv := hG (G.edge j) (List.getElem_mem j.2)
      have h1U : (G.edge j).1 ∈ A ∪ C := hsep.1.symm ▸ Finset.mem_range.mpr hv.1
      have h2U : (G.edge j).2 ∈ A ∪ C := hsep.1.symm ▸ Finset.mem_range.mpr hv.2
      have hadj : G.adj.Adj (G.edge j).1 (G.edge j).2 :=
        ⟨h.2.1, G.edge j, List.getElem_mem j.2, Or.inl ⟨rfl, rfl⟩⟩
      have hC : (G.edge j).1 ∈ C ∧ (G.edge j).2 ∈ C := by
        by_contra hnot
        have h1_or := Finset.mem_union.mp h1U
        have h2_or := Finset.mem_union.mp h2U
        by_cases h1C : (G.edge j).1 ∈ C
        · have h2nC : (G.edge j).2 ∉ C := fun h2C => hnot ⟨h1C, h2C⟩
          have h2A : (G.edge j).2 ∈ A := h2_or.resolve_right h2nC
          have h1nA : (G.edge j).1 ∉ A := fun h1A => h.1 ⟨h1A, h2A⟩
          exact hsep.2 (G.edge j).2 (Finset.mem_sdiff.mpr ⟨h2A, h2nC⟩)
            (G.edge j).1 (Finset.mem_sdiff.mpr ⟨h1C, h1nA⟩) hadj.symm
        · have h1A : (G.edge j).1 ∈ A := h1_or.resolve_right h1C
          have h2nA : (G.edge j).2 ∉ A := fun h2A => h.1 ⟨h1A, h2A⟩
          have h2C : (G.edge j).2 ∈ C := h2_or.resolve_left h2nA
          exact hsep.2 (G.edge j).1 (Finset.mem_sdiff.mpr ⟨h1A, h1C⟩)
            (G.edge j).2 (Finset.mem_sdiff.mpr ⟨h2C, h2nA⟩) hadj
      rcases h.2.2 with rfl | rfl
      · exact hC.1
      · exact hC.2
  }
  have hXle : X ≤ H :=
    ⟨fun v hv => Finset.mem_coe.mpr (hsep.subset_range_left (Finset.mem_coe.mp hv)),
      fun _ ⟨h, _⟩ => h,
      fun j hj => Set.ext fun v => by
        change H.Inc j v ↔ ((G.edge j).1 ∈ A ∧ (G.edge j).2 ∈ A) ∧ H.Inc j v
        exact ⟨fun h => ⟨hj.2, h⟩, fun h => h.2⟩⟩
  have hYle : Y ≤ H :=
    ⟨fun v hv => Finset.mem_coe.mpr (hsep.subset_range_right (Finset.mem_coe.mp hv)),
      fun _ ⟨h, _⟩ => h,
      fun j hj => Set.ext fun v => by
        change H.Inc j v ↔ ¬ ((G.edge j).1 ∈ A ∧ (G.edge j).2 ∈ A) ∧ H.Inc j v
        exact ⟨fun h => ⟨hj.2, h⟩, fun h => h.2⟩⟩
  have hunion : X ∪ Y = H := by
    refine Hypergraph.ext ?_ ?_ ?_
    · ext v
      change v ∈ (A : Set ℕ) ∨ v ∈ (C : Set ℕ) ↔ v ∈ (Finset.range G.n : Set ℕ)
      constructor
      · rintro (h | h)
        · exact hsep.subset_range_left h
        · exact hsep.subset_range_right h
      · intro hv
        have : v ∈ A ∪ C := hsep.1.symm ▸ Finset.mem_coe.mp hv
        exact Finset.mem_union.mp this
    · ext j
      change (j ∈ H.edgeSet ∧ (G.edge j).1 ∈ A ∧ (G.edge j).2 ∈ A) ∨
        (j ∈ H.edgeSet ∧ ¬ ((G.edge j).1 ∈ A ∧ (G.edge j).2 ∈ A)) ↔ j ∈ H.edgeSet
      tauto
    · funext j v
      apply propext
      change (((G.edge j).1 ∈ A ∧ (G.edge j).2 ∈ A) ∧ H.Inc j v) ∨
        (¬ ((G.edge j).1 ∈ A ∧ (G.edge j).2 ∈ A) ∧ H.Inc j v) ↔ H.Inc j v
      tauto
  have hinterE : (X ∩ Y).edgeSet = ∅ := by
    ext j
    change (j ∈ H.edgeSet ∧ (G.edge j).1 ∈ A ∧ (G.edge j).2 ∈ A) ∧
      (j ∈ H.edgeSet ∧ ¬ ((G.edge j).1 ∈ A ∧ (G.edge j).2 ∈ A)) ↔ False
    tauto
  have hord : separationOrder X Y = (A ∩ C).card := by
    rw [separationOrder]
    have hV : (X ∩ Y).vertexSet = ((A ∩ C : Finset ℕ) : Set ℕ) := by
      ext v; simp only [Finset.coe_inter, Set.mem_inter_iff]; rfl
    rw [hV, Set.ncard_coe_finset]
  exact ⟨X, Y, ⟨hXle, hYle, hunion, hinterE⟩, rfl, rfl, hord⟩

public section

/-- Given `2 ≤ n`, `2 * n ≤ a`, and a tangle `𝒯` of order `θ ≥ planarForcingBound (a * a)` in
`toHypergraph G hG`, there exists a `grid (2 * n) (2 * n)` minor model `M` in `G` such that no
separation `(X, Y) ∈ 𝒯` of order `< n` contains an entire row of `M` in `X.vertexSet`. -/
theorem exists_controlled_grid_of_tangle {n a θ : ℕ} {G : Graph} (hG : G.IsValid)
    (hn : 2 ≤ n) (hna : 2 * n ≤ a)
    {𝒯 : Set (GraphMinor.Hypergraph ℕ (Fin G.m) × GraphMinor.Hypergraph ℕ (Fin G.m))}
    (h𝒯 : GraphMinor.GM10.IsTangle (toHypergraph G hG) θ 𝒯)
    (hθ : planarForcingBound (a * a) ≤ θ) :
    ∃ M : MinorModel, MinorModel.IsModel (grid (2 * n) (2 * n)) G M ∧
      ∀ (X Y : GraphMinor.Hypergraph ℕ (Fin G.m)), (X, Y) ∈ 𝒯 →
        GraphMinor.Hypergraph.separationOrder X Y < n →
        ∀ r : Fin (2 * n), ¬ (∀ c : Fin (2 * n),
          M.branchSet (gridVertex (2 * n) r.1 c.1) ⊆ X.vertexSet) := by
  classical
  let N := 2 * n
  have hθN : planarForcingBound (N * N) ≤ θ :=
    (planarForcingBound_mono (Nat.mul_le_mul hna hna)).trans hθ
  obtain ⟨A, B, _, hAB_free, hcase⟩ := grid_minor_anchored_of_tangle hG (by omega : 2 ≤ N) h𝒯 hθN
  let Zf := A.vertexSet_finite.toFinset ∩ B.vertexSet_finite.toFinset
  have hZf_eq : (Zf : Set ℕ) = (A ∩ B).vertexSet := by
    ext v
    simp only [Zf, Finset.coe_inter, Set.mem_inter_iff, Set.Finite.mem_toFinset, Finset.mem_coe]
    rfl
  have hfree_inter : ∀ (X Y : GraphMinor.Hypergraph ℕ (Fin G.m)), (X, Y) ∈ 𝒯 →
      ((Zf : Set ℕ) ∩ X.vertexSet).ncard ≤ separationOrder X Y := fun X Y hXY => by
    rw [hZf_eq]
    have hsub_free : GM10.IsFreeSet (toHypergraph G hG) 𝒯 θ ((A ∩ B).vertexSet ∩ X.vertexSet) :=
      hAB_free.subset h𝒯 Set.inter_subset_left
    exact hsub_free.2.2 hXY Set.inter_subset_right
  rcases hcase with ⟨M, P, hM, hP, hP_disj, hhit⟩ | ⟨M, hM, hmeet⟩
  · refine ⟨M, hM, fun X Y hXY hord r hrow => ?_⟩
    have hsepXY := h𝒯.isSeparation hXY
    choose aOf haOf_Z haOf_head using fun t : Fin N => (hP t).2
    have haOf_mem : ∀ t : Fin N, aOf t ∈ P t := fun t => by
      have hhd := haOf_head t
      cases hpt : P t with
      | nil => rw [hpt] at hhd; simp at hhd
      | cons x xs => rw [hpt] at hhd; simp at hhd; simp [hhd]
    have haOf_inj : Function.Injective aOf := fun t₁ t₂ heq => by
      by_contra hne
      exact hP_disj t₁ t₂ hne (aOf t₁) (haOf_mem t₁) (heq ▸ haOf_mem t₂)
    let Sin : Finset (Fin N) := Finset.univ.filter fun t => aOf t ∈ X.vertexSet
    let Sout : Finset (Fin N) := Finset.univ.filter fun t => aOf t ∉ X.vertexSet
    have hcard_sum : N = Sin.card + Sout.card := by
      have hun : Sin ∪ Sout = Finset.univ := by
        ext t; simp [Sin, Sout, em]
      have hdis : Disjoint Sin Sout := Finset.disjoint_left.mpr fun t h1 h2 =>
        (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      rw [← Finset.card_union_of_disjoint hdis, hun, Finset.card_univ, Fintype.card_fin]
    have hSin_le : Sin.card ≤ separationOrder X Y := by
      have himg_sub : ((Sin.image aOf : Finset ℕ) : Set ℕ) ⊆ (Zf : Set ℕ) ∩ X.vertexSet := by
        intro v hv
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨t, ht, rfl⟩
        exact ⟨Finset.mem_coe.mpr (haOf_Z t), (Finset.mem_filter.mp ht).2⟩
      have h1 : Sin.card = ((Sin.image aOf : Finset ℕ) : Set ℕ).ncard := by
        rw [Set.ncard_coe_finset, Finset.card_image_of_injective _ haOf_inj]
      rw [h1]
      exact (Set.ncard_le_ncard himg_sub (Zf.finite_toSet.inter_of_left _)).trans
        (hfree_inter X Y hXY)
    have hSout_hit : ∀ t ∈ Sout, ∃ w ∈ P t, w ∈ (X ∩ Y).vertexSet := fun t ht => by
      obtain ⟨c, v, hvM, hvP⟩ := hhit r t
      exact simplePath_hits_sep hG hsepXY (hP t).1 (haOf_head t)
        (Finset.mem_filter.mp ht).2 hvP (hrow c hvM)
    let wOf : Fin N → ℕ := fun t => if ht : t ∈ Sout then (hSout_hit t ht).choose else 0
    have hwOf_mem : ∀ t (ht : t ∈ Sout), wOf t ∈ P t ∧ wOf t ∈ (X ∩ Y).vertexSet := fun t ht => by
      simp only [wOf, ht, ↓reduceDIte]
      exact (hSout_hit t ht).choose_spec
    have hwOf_inj : Set.InjOn wOf (Sout : Set (Fin N)) := fun t₁ ht₁ t₂ ht₂ heq => by
      by_contra hne
      exact hP_disj t₁ t₂ hne (wOf t₁) (hwOf_mem t₁ ht₁).1 (heq ▸ (hwOf_mem t₂ ht₂).1)
    have hSout_le : Sout.card ≤ separationOrder X Y := by
      have himg_sub : ((Sout.image wOf : Finset ℕ) : Set ℕ) ⊆ (X ∩ Y).vertexSet := by
        intro v hv
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨t, ht, rfl⟩
        exact (hwOf_mem t ht).2
      have h1 : Sout.card = ((Sout.image wOf : Finset ℕ) : Set ℕ).ncard := by
        rw [Set.ncard_coe_finset, Finset.card_image_of_injOn hwOf_inj]
      rw [h1]
      exact Set.ncard_le_ncard himg_sub (X ∩ Y).vertexSet_finite
    omega
  · refine ⟨M, hM, fun X Y hXY hord r hrow => ?_⟩
    choose zOf hzOf_b hzOf_Z using fun c : Fin N =>
      hmeet (gridVertex N r.1 c.1) (gridVertex_lt r.2 c.2)
    have hzOf_inj : Function.Injective zOf := fun c₁ c₂ heq => by
      by_contra hne
      have hvne : gridVertex N r.1 c₁.1 ≠ gridVertex N r.1 c₂.1 := fun h =>
        hne (Fin.ext (gridVertex_inj c₁.2 c₂.2 h).2)
      exact Set.disjoint_left.mp
        (hM.2.2.2.2.1 _ (gridVertex_lt r.2 c₁.2) _ (gridVertex_lt r.2 c₂.2) hvne)
        (hzOf_b c₁) (heq ▸ hzOf_b c₂)
    have himg_sub : ((Finset.univ.image zOf : Finset ℕ) : Set ℕ) ⊆ (Zf : Set ℕ) ∩ X.vertexSet := by
      intro v hv
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨c, _, rfl⟩
      exact ⟨Finset.mem_coe.mpr (hzOf_Z c), hrow c (hzOf_b c)⟩
    have hN_le : N ≤ separationOrder X Y := by
      have h1 : N = ((Finset.univ.image zOf : Finset ℕ) : Set ℕ).ncard := by
        rw [Set.ncard_coe_finset, Finset.card_image_of_injective _ hzOf_inj,
          Finset.card_univ, Fintype.card_fin]
      rw [h1]
      exact (Set.ncard_le_ncard himg_sub (Zf.finite_toSet.inter_of_left _)).trans
        (hfree_inter X Y hXY)
    omega

/-- **Focused-tangle controlled grid minor:**
Given a `Z`-focused tangle `𝒯` of order `θ ≥ planarForcingBound (a * a)` in `toHypergraph G hG`,
`2 ≤ n`, `2 * n ≤ a`, and `n ≤ θ`, there exists a `grid (2 * n) (2 * n)` minor model `M` in `G`
such that no `< n`-separation `(A, C)` of `G` with `Z ⊆ A` contains a full row of `M` in `C`. -/
theorem exists_controlled_grid_of_focused_tangle {n a θ : ℕ} {G : Graph} (hG : G.IsValid)
    {Z : Finset ℕ} (hn : 2 ≤ n) (hna : 2 * n ≤ a) (hnθ : n ≤ θ)
    {𝒯 : Set (GraphMinor.Hypergraph ℕ (Fin G.m) × GraphMinor.Hypergraph ℕ (Fin G.m))}
    (h𝒯 : IsFocusedTangle hG Z θ 𝒯)
    (hθ : planarForcingBound (a * a) ≤ θ) :
    ∃ M : MinorModel, MinorModel.IsModel (grid (2 * n) (2 * n)) G M ∧
      ∀ (A C : Finset ℕ), G.IsSeparation A C → (A ∩ C).card < n → Z ⊆ A →
        ∀ r : Fin (2 * n), ¬ (∀ c : Fin (2 * n),
          M.branchSet (gridVertex (2 * n) r.1 c.1) ⊆ (C : Set ℕ)) := by
  obtain ⟨M, hM, hctrl⟩ := exists_controlled_grid_of_tangle hG hn hna h𝒯.1 hθ
  refine ⟨M, hM, fun A C hsep hcard hZA r hrow => ?_⟩
  obtain ⟨X, Y, hsepXY, hXV, hYV, hordXY⟩ := graph_sep_to_hypergraph_sep hG hsep
  have hord_lt : separationOrder X Y < θ := by omega
  have hYX : (Y, X) ∈ 𝒯 := (h𝒯.1.axiom1 hsepXY hord_lt).resolve_left fun hXY =>
    h𝒯.2 X Y hXY (hXV.symm ▸ Finset.coe_subset.mpr hZA)
  have hordYX : separationOrder Y X < n := by
    have hsym : separationOrder Y X = separationOrder X Y := by
      simp only [separationOrder]
      congr 1
      exact Set.inter_comm _ _
    omega
  exact hctrl Y X hYX hordYX r (hYV.symm ▸ hrow)

end

end MinorDecomp
