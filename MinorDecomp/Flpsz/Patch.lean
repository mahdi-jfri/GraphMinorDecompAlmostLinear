/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Flpsz.PatchGrid
public import MinorDecomp.Bridge.Plane22
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Section 13.2 (Part 2) of `[FLPSZ]` & the apex-or-folio step of Lemma 14.1: Irrelevant Up-Nooses
(Lemma 13.4) and Parameter Specializations

This file completes Section 13.2 of `[FLPSZ]` (Fomin, Lokshtanov, Panolan, Saurabh, and Zehavi,
*Hitting Topological Minors is FPT*, `arXiv:1904.02944v2`) and provides the
specialized parameter forms used by the apex-or-folio step of Lemma 14.1:

* **Part 1 (Folio Iso-Canonicalization)**:
  - `iso_folio_fixing`: converts any `S₁ : FolioSolution I` into an iso-invariant folio solution
    `S_iso` fixing any chosen witness `(H₀, hH₀)` verbatim (`S_iso H₀ hH₀ = S₁ H₀ hH₀`), allowing
    `lemma_13_4` to hold for **arbitrary** `S₁ : FolioSolution I` without any iso-invariance
    hypothesis.
* **Part 2 (5-Case Sewing & Direct Contraction — Claims 13.1–13.2)**:
  - `sew_witness_from_miniature`: sews a miniature `P_min`, a `(lam - 2 * η)`-empty patch
    `PatchData`, and the exterior edges of `Mhat` along each `H*`-edge chain and takes `.toPath`
    (directly contracting `P.C_set` subdivision vertices),
    then applies `contractSubdivided` (`H* → H`) to obtain a witness `M_new` of `H` avoiding
    all up-nooses of `Frame[lam * s - 1 .. lam * s + lam - 2 * η - 2]` and preserving exterior
    vertices, exterior branch images, and strictly exterior edges.
* **Part 3 (Lemma 13.4 — `[FLPSZ, Lemma 13.4]`)**:
  - `FlpszInstance.lemma_13_4`: general `Proposition92Statement h` version with explicit constants
    `c = 33`, `c' = 13`, `η = 48 * (r + 2)`.
* **Part 4 (Apex-or-Folio Computable Parameters & `GM22.hBound` Instantiations)**:
  - `flpszR`, `flpszEta`, `flpszLambda`, `flpszMu`, `flpszQ` (computable).
  - `FlpszInstance.lemma_13_2_folioApex` and `FlpszInstance.lemma_13_4_folioApex` (discharging all
    numerical conditions automatically).
  - `FlpszInstance.lemma_13_4_folioApex_GM22` instantiated at
    `h = GraphMinor.GM22.hBound` via `MinorDecomp.proposition_9_2`.
-/

namespace MinorDecomp

/-! ## Part 1: Folio Iso-Canonicalization (Zero Iso-Invariance Hypothesis on `S₁`) -/

namespace PatchHelpers

private def IsRootedIso (H₁ H₂ : RootedGraph) (f g : ℕ → ℕ) : Prop :=
  (∀ v ∈ H₁.graph.verts, f v ∈ H₂.graph.verts ∧ g (f v) = v) ∧
  (∀ v ∈ H₂.graph.verts, g v ∈ H₁.graph.verts ∧ f (g v) = v) ∧
  (∀ u ∈ H₁.graph.verts, ∀ v ∈ H₁.graph.verts, H₁.graph.adj.Adj u v ↔ H₂.graph.adj.Adj (f u) (f v)) ∧
  (∀ v ∈ H₁.graph.verts, (v ∈ H₁.roots ↔ f v ∈ H₂.roots) ∧ (v ∈ H₁.roots → H₁.label v = H₂.label (f v)))

private def RootedIso (H₁ H₂ : RootedGraph) : Prop :=
  ∃ f g : ℕ → ℕ, IsRootedIso H₁ H₂ f g

private theorem rootedIso_refl (H : RootedGraph) : RootedIso H H :=
  ⟨id, id, fun _ hv => ⟨hv, rfl⟩, fun _ hv => ⟨hv, rfl⟩, fun _ _ _ _ => Iff.rfl,
    fun _ _ => ⟨Iff.rfl, fun _ => rfl⟩⟩

private theorem rootedIso_symm {H₁ H₂ : RootedGraph} (h : RootedIso H₁ H₂) : RootedIso H₂ H₁ := by
  obtain ⟨f, g, hfg, hgf, hadj, hrt⟩ := h
  refine ⟨g, f, hgf, hfg, fun u hu v hv => ?_, fun v hv => ?_⟩
  · have hgu := (hgf u hu).1; have hgv := (hgf v hv).1
    have h1 := hadj (g u) hgu (g v) hgv
    rw [(hgf u hu).2, (hgf v hv).2] at h1
    exact h1.symm
  · have hgv := (hgf v hv).1
    have h1 := hrt (g v) hgv
    rw [(hgf v hv).2] at h1
    exact ⟨h1.1.symm, fun hr => (h1.2 (h1.1.mpr hr)).symm⟩

private theorem rootedIso_trans {H₁ H₂ H₃ : RootedGraph}
    (h12 : RootedIso H₁ H₂) (h23 : RootedIso H₂ H₃) : RootedIso H₁ H₃ := by
  obtain ⟨f₁, g₁, h1, h2, h3, h4⟩ := h12
  obtain ⟨f₂, g₂, k1, k2, k3, k4⟩ := h23
  refine ⟨f₂ ∘ f₁, g₁ ∘ g₂, fun v hv => ?_, fun v hv => ?_, fun u hu v hv => ?_, fun v hv => ?_⟩
  · have hv2 := (h1 v hv).1
    exact ⟨(k1 _ hv2).1, by simp [Function.comp, (k1 _ hv2).2, (h1 v hv).2]⟩
  · have hv2 := (k2 v hv).1
    exact ⟨(h2 _ hv2).1, by simp [Function.comp, (h2 _ hv2).2, (k2 v hv).2]⟩
  · exact (h3 u hu v hv).trans (k3 _ (h1 u hu).1 _ (h1 v hv).1)
  · have hv2 := (h1 v hv).1
    exact ⟨(h4 v hv).1.trans (k4 _ hv2).1, fun hr => (h4 v hv).2 hr |>.trans ((k4 _ hv2).2 ((h4 v hv).1.mp hr))⟩

private theorem walk_support_reverse_intern {G : SimpleGraph ℕ} {a b : ℕ} (w : G.Walk a b) :
    w.reverse.support.tail.dropLast = w.support.tail.dropLast.reverse := by
  have hrev := SimpleGraph.Walk.support_reverse w
  rw [hrev]
  cases hs : w.support with
  | nil => exact absurd hs (SimpleGraph.Walk.support_ne_nil w)
  | cons x xs =>
    cases xs with
    | nil => simp
    | cons y ys =>
      have hrev_tail : ∀ l : List ℕ, l.reverse.tail = l.dropLast.reverse := by
        intro l
        induction l with
        | nil => rfl
        | cons a tl ih =>
          cases tl with
          | nil => rfl
          | cons b bs =>
            have hne_b : (b :: bs).reverse ≠ [] := by simp
            rw [List.dropLast_cons_of_ne_nil (by simp)]
            conv_lhs => rw [List.reverse_cons, List.tail_append_of_ne_nil hne_b, ih]
            rw [List.reverse_cons]
      have hne : (y :: ys).reverse ≠ [] := by simp
      rw [List.reverse_cons, List.tail_append_of_ne_nil hne, List.dropLast_append_of_ne_nil (by simp),
        List.dropLast_singleton, List.append_nil, List.tail_cons, hrev_tail]

/-- Transport a `RootedTopoMinor H₂ G` along a rooted graph isomorphism `H₁ ≃ H₂`, preserving
`terminals` and `realization` identically. -/
private noncomputable def transportWitness {H₁ H₂ G : RootedGraph}
    (M₂ : RootedTopoMinor H₂ G) {f g : ℕ → ℕ} (hiso : IsRootedIso H₁ H₂ f g) :
    RootedTopoMinor H₁ G := by
  classical
  have ⟨hfg, hgf, hadj, hrt⟩ := hiso
  have hf_inj : ∀ u ∈ H₁.graph.verts, ∀ v ∈ H₁.graph.verts, f u = f v → u = v := fun u hu v hv h => by
    have := congrArg g h; rwa [(hfg u hu).2, (hfg v hv).2] at this
  exact
    { phi := fun v => M₂.phi (f v)
      phi_maps := fun v hv => M₂.phi_maps (f v) (hfg v hv).1
      phi_inj := fun u hu v hv h => hf_inj u hu v hv (M₂.phi_inj _ (hfg u hu).1 _ (hfg v hv).1 h)
      phi_roots := fun r hr => by
        have hrV := H₁.roots_sub hr
        have hr2 := (hrt r hrV).1.mp hr
        have hpr := M₂.phi_roots (f r) hr2
        exact ⟨hpr.1, ((hrt r hrV).2 hr).trans hpr.2⟩
      varphi := fun u v hlt ha =>
        have ha2 : H₂.graph.adj.Adj (f u) (f v) := (hadj u (H₁.graph.adj_verts u v ha).1 v (H₁.graph.adj_verts u v ha).2).mp ha
        have hne : f u ≠ f v := H₂.graph.adj.ne_of_adj ha2
        if h : f u < f v then M₂.varphi (f u) (f v) h ha2
        else (M₂.varphi (f v) (f u) (by omega) ha2.symm).reverse
      varphi_isPath := fun u v hlt ha => by
        dsimp only
        split_ifs with h
        · exact M₂.varphi_isPath _ _ h _
        · exact (M₂.varphi_isPath _ _ _ _).reverse
      intern_avoid_branch := fun u v hlt ha h hh hmem => by
        dsimp only at hmem
        split_ifs at hmem with hlt2
        · exact M₂.intern_avoid_branch _ _ hlt2 _ (f h) (hfg h hh).1 hmem
        · rw [walk_support_reverse_intern, List.mem_reverse] at hmem
          exact M₂.intern_avoid_branch _ _ _ _ (f h) (hfg h hh).1 hmem
      intern_disjoint := fun u₁ v₁ h1 ha1 u₂ v₂ h2 ha2 hne x hx1 hx2 => by
        have hu1 := (H₁.graph.adj_verts u₁ v₁ ha1).1
        have hv1 := (H₁.graph.adj_verts u₁ v₁ ha1).2
        have hu2 := (H₁.graph.adj_verts u₂ v₂ ha2).1
        have hv2 := (H₁.graph.adj_verts u₂ v₂ ha2).2
        dsimp only at hx1 hx2
        split_ifs at hx1 with h1' <;> split_ifs at hx2 with h2'
        · refine M₂.intern_disjoint _ _ h1' _ _ _ h2' _ (fun heq => hne (Prod.ext
            (hf_inj u₁ hu1 u₂ hu2 (Prod.mk.inj heq).1) (hf_inj v₁ hv1 v₂ hv2 (Prod.mk.inj heq).2))) x hx1 hx2
        · rw [walk_support_reverse_intern, List.mem_reverse] at hx2
          refine M₂.intern_disjoint _ _ h1' _ _ _ _ _ (fun heq => by
            have := hf_inj u₁ hu1 v₂ hv2 (Prod.mk.inj heq).1
            have := hf_inj v₁ hv1 u₂ hu2 (Prod.mk.inj heq).2; omega) x hx1 hx2
        · rw [walk_support_reverse_intern, List.mem_reverse] at hx1
          refine M₂.intern_disjoint _ _ _ _ _ _ h2' _ (fun heq => by
            have := hf_inj v₁ hv1 u₂ hu2 (Prod.mk.inj heq).1
            have := hf_inj u₁ hu1 v₂ hv2 (Prod.mk.inj heq).2; omega) x hx1 hx2
        · rw [walk_support_reverse_intern, List.mem_reverse] at hx1 hx2
          refine M₂.intern_disjoint _ _ _ _ _ _ _ _ (fun heq => hne (Prod.ext
            (hf_inj u₁ hu1 u₂ hu2 (Prod.mk.inj heq).2) (hf_inj v₁ hv1 v₂ hv2 (Prod.mk.inj heq).1))) x hx1 hx2 }

private theorem transportWitness_terminals_and_realization {H₁ H₂ G : RootedGraph}
    (M₂ : RootedTopoMinor H₂ G) {f g : ℕ → ℕ} (hiso : IsRootedIso H₁ H₂ f g) :
    (transportWitness M₂ hiso).terminals = M₂.terminals ∧
    (transportWitness M₂ hiso).realization = M₂.realization := by
  classical
  have ⟨hfg, hgf, hadj, hrt⟩ := hiso
  have hterm : (transportWitness M₂ hiso).terminals = M₂.terminals := by
    ext x
    simp only [RootedTopoMinor.terminals, transportWitness, Finset.mem_image]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨f v, (hfg v hv).1, rfl⟩
    · rintro ⟨w, hw, rfl⟩; exact ⟨g w, (hgf w hw).1, by rw [(hgf w hw).2]⟩
  have hvarphi_eq : ∀ {a₁ b₁ a₂ b₂ : ℕ} (h1 : a₁ < b₁) (ha1 : H₂.graph.adj.Adj a₁ b₁)
      (h2 : a₂ < b₂) (ha2 : H₂.graph.adj.Adj a₂ b₂), a₁ = a₂ → b₁ = b₂ →
      (M₂.varphi a₁ b₁ h1 ha1).support = (M₂.varphi a₂ b₂ h2 ha2).support ∧
      (M₂.varphi a₁ b₁ h1 ha1).edges = (M₂.varphi a₂ b₂ h2 ha2).edges := by
    rintro _ _ _ _ _ _ _ _ rfl rfl; exact ⟨rfl, rfl⟩
  have hverts : (transportWitness M₂ hiso).realization.verts = M₂.realization.verts := by
    ext x
    simp only [RootedTopoMinor.realization, RootedTopoMinor.terminals, Finset.mem_union,
      Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro (⟨v, hv, rfl⟩ | ⟨⟨u, v⟩, hp, hxp⟩)
      · exact Or.inl ⟨f v, (hfg v hv).1, rfl⟩
      · simp only [FinSimpleGraph.edgePairs, Finset.mem_filter, Finset.mem_product] at hp
        rcases hp with ⟨⟨hu, hv⟩, hlt, ha⟩
        rw [dite_eq_left_of_eq_true (eq_true ⟨hlt, ha⟩), List.mem_toFinset] at hxp
        have ha2 := (hadj u hu v hv).mp ha
        have hne2 := H₂.graph.adj.ne_of_adj ha2
        dsimp only [transportWitness] at hxp
        split_ifs at hxp with hlt2
        · refine Or.inr ⟨(f u, f v), ?_, ?_⟩
          · simp only [FinSimpleGraph.edgePairs, Finset.mem_filter, Finset.mem_product]
            exact ⟨⟨(hfg u hu).1, (hfg v hv).1⟩, hlt2, ha2⟩
          · rw [dite_eq_left_of_eq_true (eq_true ⟨hlt2, ha2⟩), List.mem_toFinset]; exact hxp
        · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hxp
          have hgt2 : f v < f u := by omega
          refine Or.inr ⟨(f v, f u), ?_, ?_⟩
          · simp only [FinSimpleGraph.edgePairs, Finset.mem_filter, Finset.mem_product]
            exact ⟨⟨(hfg v hv).1, (hfg u hu).1⟩, hgt2, ha2.symm⟩
          · rw [dite_eq_left_of_eq_true (eq_true ⟨hgt2, ha2.symm⟩), List.mem_toFinset]; exact hxp
    · rintro (⟨w, hw, rfl⟩ | ⟨⟨u, v⟩, hp, hxp⟩)
      · exact Or.inl ⟨g w, (hgf w hw).1, by dsimp [transportWitness]; rw [(hgf w hw).2]⟩
      · simp only [FinSimpleGraph.edgePairs, Finset.mem_filter, Finset.mem_product] at hp
        rcases hp with ⟨⟨hu, hv⟩, hlt, ha⟩
        rw [dite_eq_left_of_eq_true (eq_true ⟨hlt, ha⟩), List.mem_toFinset] at hxp
        have ha1 : H₁.graph.adj.Adj (g u) (g v) := by
          have := hadj (g u) (hgf u hu).1 (g v) (hgf v hv).1
          rw [(hgf u hu).2, (hgf v hv).2] at this; exact this.mpr ha
        have hne1 := H₁.graph.adj.ne_of_adj ha1
        rcases lt_or_gt_of_ne hne1 with h1 | h1
        · refine Or.inr ⟨(g u, g v), ?_, ?_⟩
          · simp only [FinSimpleGraph.edgePairs, Finset.mem_filter, Finset.mem_product]
            exact ⟨⟨(hgf u hu).1, (hgf v hv).1⟩, h1, ha1⟩
          · rw [dite_eq_left_of_eq_true (eq_true ⟨h1, ha1⟩), List.mem_toFinset]
            dsimp only [transportWitness]
            have hlt' : f (g u) < f (g v) := by rw [(hgf u hu).2, (hgf v hv).2]; exact hlt
            rw [dite_eq_left_of_eq_true (eq_true hlt')]
            have hfu := (hgf u hu).2; have hfv := (hgf v hv).2
            have heq := (hvarphi_eq hlt' ((hadj _ (hgf u hu).1 _ (hgf v hv).1).mp ha1) hlt ha hfu hfv).1
            rwa [heq]
        · refine Or.inr ⟨(g v, g u), ?_, ?_⟩
          · simp only [FinSimpleGraph.edgePairs, Finset.mem_filter, Finset.mem_product]
            exact ⟨⟨(hgf v hv).1, (hgf u hu).1⟩, h1, ha1.symm⟩
          · rw [dite_eq_left_of_eq_true (eq_true ⟨h1, ha1.symm⟩), List.mem_toFinset]
            dsimp only [transportWitness]
            have hnot : ¬ f (g v) < f (g u) := by rw [(hgf u hu).2, (hgf v hv).2]; omega
            rw [dite_eq_right_of_eq_false (eq_false hnot), SimpleGraph.Walk.support_reverse, List.mem_reverse]
            have hfu := (hgf u hu).2; have hfv := (hgf v hv).2
            have hlt' : f (g u) < f (g v) := by rw [hfu, hfv]; exact hlt
            have heq := (hvarphi_eq hlt' ((hadj _ (hgf v hv).1 _ (hgf u hu).1).mp ha1.symm).symm hlt ha hfu hfv).1
            rwa [heq]
  have hadj_eq : (transportWitness M₂ hiso).realization.adj = M₂.realization.adj := by
    ext x y
    simp only [RootedTopoMinor.realization]
    constructor
    · rintro ⟨⟨u, v⟩, ⟨hlt, ha⟩, he⟩
      have hu := (H₁.graph.adj_verts u v ha).1; have hv := (H₁.graph.adj_verts u v ha).2
      have ha2 := (hadj u hu v hv).mp ha
      have hne2 := H₂.graph.adj.ne_of_adj ha2
      dsimp only [transportWitness] at he
      split_ifs at he with hlt2
      · exact ⟨(f u, f v), ⟨hlt2, ha2⟩, he⟩
      · rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at he
        exact ⟨(f v, f u), ⟨by omega, ha2.symm⟩, he⟩
    · rintro ⟨⟨u, v⟩, ⟨hlt, ha⟩, he⟩
      have hu := (H₂.graph.adj_verts u v ha).1; have hv := (H₂.graph.adj_verts u v ha).2
      have ha1 : H₁.graph.adj.Adj (g u) (g v) := by
        have := hadj (g u) (hgf u hu).1 (g v) (hgf v hv).1
        rw [(hgf u hu).2, (hgf v hv).2] at this; exact this.mpr ha
      have hne1 := H₁.graph.adj.ne_of_adj ha1
      have hfu := (hgf u hu).2; have hfv := (hgf v hv).2
      rcases lt_or_gt_of_ne hne1 with h1 | h1
      · refine ⟨(g u, g v), ⟨h1, ha1⟩, ?_⟩
        dsimp only [transportWitness]
        have hlt' : f (g u) < f (g v) := by rw [hfu, hfv]; exact hlt
        rw [dite_eq_left_of_eq_true (eq_true hlt')]
        have heq := (hvarphi_eq hlt' ((hadj _ (hgf u hu).1 _ (hgf v hv).1).mp ha1) hlt ha hfu hfv).2
        rwa [heq]
      · refine ⟨(g v, g u), ⟨h1, ha1.symm⟩, ?_⟩
        dsimp only [transportWitness]
        have hnot : ¬ f (g v) < f (g u) := by rw [hfu, hfv]; omega
        rw [dite_eq_right_of_eq_false (eq_false hnot), SimpleGraph.Walk.edges_reverse, List.mem_reverse]
        have hlt' : f (g u) < f (g v) := by rw [hfu, hfv]; exact hlt
        have heq := (hvarphi_eq hlt' ((hadj _ (hgf v hv).1 _ (hgf u hu).1).mp ha1.symm).symm hlt ha hfu hfv).2
        rwa [heq]
  refine ⟨hterm, ?_⟩
  cases h1 : (transportWitness M₂ hiso).realization with
  | mk v1 a1 av1 =>
    cases h2 : M₂.realization with
    | mk v2 a2 av2 =>
      rw [h1, h2] at hverts hadj_eq
      dsimp only at hverts hadj_eq
      subst hverts; subst hadj_eq; rfl

/-- Given ANY `S₁ : FolioSolution I` and ANY fixed `(H₀, hH₀)`, construct an iso-invariant
`S_iso : FolioSolution I` with `S_iso H₀ hH₀ = S₁ H₀ hH₀`. -/
private theorem iso_folio_fixing (I : FlpszInstance) (S₁ : FolioSolution I)
    (H₀ : RootedGraph) (hH₀ : InDeltaFolio I.δ_star I.G H₀) :
    ∃ S_iso : FolioSolution I,
      S_iso H₀ hH₀ = S₁ H₀ hH₀ ∧
      ∀ H₁ (h₁ : InDeltaFolio I.δ_star I.G H₁) H₂ (h₂ : InDeltaFolio I.δ_star I.G H₂),
        RootedIso H₁ H₂ →
        (S_iso H₁ h₁).terminals = (S_iso H₂ h₂).terminals ∧
        (S_iso H₁ h₁).realization = (S_iso H₂ h₂).realization := by
  classical
  -- Equivalence class predicate:
  let cls (H : RootedGraph) : Set RootedGraph := {H' | InDeltaFolio I.δ_star I.G H' ∧ RootedIso H H'}
  have hcls_eq : ∀ {H₁ H₂}, RootedIso H₁ H₂ → cls H₁ = cls H₂ := by
    intro H₁ H₂ h12
    ext H'
    exact ⟨fun ⟨h', h1'⟩ => ⟨h', rootedIso_trans (rootedIso_symm h12) h1'⟩,
           fun ⟨h', h2'⟩ => ⟨h', rootedIso_trans h12 h2'⟩⟩
  let repOf (H : RootedGraph) (hH : InDeltaFolio I.δ_star I.G H) : RootedGraph :=
    if RootedIso H H₀ then H₀
    else Classical.choose (show ∃ H', H' ∈ cls H from ⟨H, hH, rootedIso_refl H⟩)
  have hrep_spec : ∀ H (hH : InDeltaFolio I.δ_star I.G H),
      InDeltaFolio I.δ_star I.G (repOf H hH) ∧ RootedIso H (repOf H hH) := by
    intro H hH
    dsimp only [repOf]
    split_ifs with h0
    · exact ⟨hH₀, h0⟩
    · exact Classical.choose_spec (show ∃ H', H' ∈ cls H from ⟨H, hH, rootedIso_refl H⟩)
  have hrep_eq : ∀ H₁ (h₁ : InDeltaFolio I.δ_star I.G H₁) H₂ (h₂ : InDeltaFolio I.δ_star I.G H₂),
      RootedIso H₁ H₂ → repOf H₁ h₁ = repOf H₂ h₂ := by
    intro H₁ h₁ H₂ h₂ h12
    dsimp only [repOf]
    by_cases h01 : RootedIso H₁ H₀
    · have h02 : RootedIso H₂ H₀ := rootedIso_trans (rootedIso_symm h12) h01
      rw [ite_eq_left_iff.mpr (fun h => absurd h01 h), ite_eq_left_iff.mpr (fun h => absurd h02 h)]
    · have h02 : ¬ RootedIso H₂ H₀ := fun h => h01 (rootedIso_trans h12 h)
      rw [ite_eq_right_iff.mpr (fun h => absurd h h01), ite_eq_right_iff.mpr (fun h => absurd h h02)]
      have hc := hcls_eq h12
      congr 1; exact congrArg (·.1) hc
  let S_iso : FolioSolution I := fun H hH =>
    if hEq : H = H₀ then hEq ▸ S₁ H₀ hH₀
    else
      let hsp := hrep_spec H hH
      transportWitness (S₁ (repOf H hH) hsp.1) hsp.2.choose_spec.choose_spec
  have hS1_congr : ∀ {A B : RootedGraph} (hA : InDeltaFolio I.δ_star I.G A) (hB : InDeltaFolio I.δ_star I.G B),
      A = B → (S₁ A hA).terminals = (S₁ B hB).terminals ∧ (S₁ A hA).realization = (S₁ B hB).realization := by
    intro A B hA hB hAB; subst hAB; exact ⟨rfl, rfl⟩
  have hS_tr : ∀ H (hH : InDeltaFolio I.δ_star I.G H),
      (S_iso H hH).terminals = (S₁ (repOf H hH) (hrep_spec H hH).1).terminals ∧
      (S_iso H hH).realization = (S₁ (repOf H hH) (hrep_spec H hH).1).realization := by
    intro H hH
    dsimp only [S_iso]
    by_cases hEq : H = H₀
    · subst hEq
      rw [dite_eq_left_of_eq_true (eq_true rfl)]
      have hrep0 : repOf H hH = H := by
        dsimp only [repOf]; rw [ite_eq_left_iff.mpr (fun h => absurd (rootedIso_refl H) h)]
      exact hS1_congr hH (hrep_spec H hH).1 hrep0.symm
    · rw [dite_eq_right_of_eq_false (eq_false hEq)]
      exact transportWitness_terminals_and_realization _ _
  refine ⟨S_iso, ?_, ?_⟩
  · dsimp only [S_iso]; rw [dite_eq_left_of_eq_true (eq_true rfl)]
  · intro H₁ h₁ H₂ h₂ h12
    have h1 := hS_tr H₁ h₁
    have h2 := hS_tr H₂ h₂
    have hr := hrep_eq H₁ h₁ H₂ h₂ h12
    have hS1_eq := hS1_congr (hrep_spec H₁ h₁).1 (hrep_spec H₂ h₂).1 hr
    exact ⟨h1.1.trans (hS1_eq.1.trans h2.1.symm), h1.2.trans (hS1_eq.2.trans h2.2.symm)⟩

end PatchHelpers

/-! ## Part 2: Subdivision Degree Bound & 5-Case Sewing (`sew_witness_from_miniature`) -/

namespace FlpszInstance

private theorem walk_support_zero {G : SimpleGraph ℕ} {a b : ℕ} (w : G.Walk a b) :
    w.support[0]'(by rw [SimpleGraph.Walk.length_support]; omega) = a := by
  cases w <;> rfl

/-- Helper: every vertex of `I.diskExtVerts W ℓ` (`1 ≤ ℓ`) either lies in `I.diskExtVerts W (ℓ - 1)`,
or in `W.frameVerts ℓ`, or in the interior of a flap `F` with a port in `W.frameVerts ℓ`. -/
private theorem mem_diskExtVerts_prev_or_frame_or_flap (I : FlpszInstance) {q ℓ : ℕ}
    (W : Workspace I.D.plane (2 * q)) (hℓ1 : 1 ≤ ℓ) {x : ℕ} (hx : x ∈ I.diskExtVerts W ℓ) :
    x ∈ I.diskExtVerts W (ℓ - 1) ∨
    x ∈ W.frameVerts ℓ ∨
    ∃ F ∈ I.D.flaps, I.D.ports F ⊆ W.diskVerts ℓ ∧ x ∈ I.D.interior F ∧
      ∃ p ∈ I.D.ports F, p ∈ W.frameVerts ℓ := by
  rcases (I.mem_diskExtVerts_iff W ℓ x).mp hx with hxD | ⟨F, hF, hsub, hxF⟩
  · rcases (W.mem_diskVerts_iff ℓ x).mp hxD with ⟨t, ht, hfr⟩
    by_cases htℓ : t = ℓ
    · exact Or.inr (Or.inl (htℓ ▸ hfr))
    · exact Or.inl ((I.mem_diskExtVerts_iff W (ℓ - 1) x).mpr (Or.inl ((W.mem_diskVerts_iff (ℓ - 1) x).mpr ⟨t, by omega, hfr⟩)))
  · by_cases hxG0 : x ∈ I.D.G0.verts
    · have hxD : x ∈ W.diskVerts ℓ := hsub (Finset.mem_inter.mpr ⟨hxF, hxG0⟩)
      rcases (W.mem_diskVerts_iff ℓ x).mp hxD with ⟨t, ht, hfr⟩
      by_cases htℓ : t = ℓ
      · exact Or.inr (Or.inl (htℓ ▸ hfr))
      · exact Or.inl ((I.mem_diskExtVerts_iff W (ℓ - 1) x).mpr (Or.inl ((W.mem_diskVerts_iff (ℓ - 1) x).mpr ⟨t, by omega, hfr⟩)))
    · by_cases hsubP : I.D.ports F ⊆ W.diskVerts (ℓ - 1)
      · exact Or.inl ((I.mem_diskExtVerts_iff W (ℓ - 1) x).mpr (Or.inr ⟨F, hF, hsubP, hxF⟩))
      · rw [Finset.not_subset] at hsubP
        obtain ⟨p, hpP, hpNot⟩ := hsubP
        rcases (W.mem_diskVerts_iff ℓ p).mp (hsub hpP) with ⟨t, ht, hfr⟩
        have htℓ : t = ℓ := by
          by_contra hne
          exact hpNot ((W.mem_diskVerts_iff (ℓ - 1) p).mpr ⟨t, by omega, hfr⟩)
        exact Or.inr (Or.inr ⟨F, hF, hsub, Finset.mem_sdiff.mpr ⟨hxF, hxG0⟩, p, hpP, htℓ ▸ hfr⟩)

/-- Helper: every vertex on a walk in `(I.starRooted W ℓ).graph` starting in `I.diskExtVerts W ℓ`
stays in `I.diskExtVerts W ℓ`. -/
private theorem star_walk_in_diskExt (I : FlpszInstance) {q ℓ : ℕ}
    (W : Workspace I.D.plane (2 * q)) {s t : ℕ} (w : (I.starRooted W ℓ).graph.adj.Walk s t)
    (hs : s ∈ I.diskExtVerts W ℓ) : ∀ z ∈ w.support, z ∈ I.diskExtVerts W ℓ := by
  induction w with
  | nil => intro z hz; simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ hs
  | @cons p' q' _ hpq rest ih =>
    intro z hz
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact hpq.2.1
    · exact ih hpq.2.2 z hz

/-- Helper: `I.extRegion (W.frameBandVerts ℓ d) ⊆ I.extRegion W.verts` for every `ℓ, d`. -/
private theorem extRegion_frameBand_sub_extRegion_verts (I : FlpszInstance) {q ℓ d : ℕ}
    (W : Workspace I.D.plane (2 * q)) :
    I.extRegion (W.frameBandVerts ℓ d) ⊆ I.extRegion W.verts := by
  intro x hx
  rcases (I.mem_extRegion_iff _ x).mp hx with hxU | ⟨F, hF, ⟨z, hz⟩, hxF⟩
  · exact (I.mem_extRegion_iff _ x).mpr (Or.inl (W.frameBandVerts_sub_verts ℓ d hxU))
  · rcases Finset.mem_inter.mp hz with ⟨hzF, hzU⟩
    exact (I.mem_extRegion_iff _ x).mpr
      (Or.inr ⟨F, hF, ⟨z, Finset.mem_inter.mpr ⟨hzF, W.frameBandVerts_sub_verts ℓ d hzU⟩⟩, hxF⟩)

/-- Helper: every vertex of a patch path `patch.YG k` lies in `I.extRegion W.verts`. -/
private theorem patch_YG_sub_extRegion_verts (I : FlpszInstance) {q lam η s ℓ f : ℕ}
    (W : Workspace I.D.plane (2 * q))
    {P_min : I.PartialSolution W (s * lam - 1) η}
    {P : I.PartialSolution W ℓ η}
    {hlen : P_min.cList.length = P.cList.length}
    (patch : I.PatchData (lam := lam) (η := η) (s := s) (ℓ := ℓ) (f := f) W P_min P hlen)
    (k : Fin P.cList.length) {x : ℕ} (hx : x ∈ (patch.YG k).support) :
    x ∈ I.extRegion W.verts := by
  have hY_W : ∀ z ∈ (patch.Y k).support, z ∈ W.verts := fun z hz => by
    rcases patch.hY_cells k z hz with h1 | h2 | ⟨t, _, _, h3⟩
    · exact W.cell_sub_verts _ _ h1
    · exact W.cell_sub_verts _ _ h2
    · exact W.frameVerts_sub_verts t h3
  rcases patch.hYG_supp k x hx with hxY | ⟨F, hF, hxI, a, _, _, haY, _, haP, _⟩
  · exact (I.mem_extRegion_iff W.verts x).mpr (Or.inl (hY_W x hxY))
  · exact (I.mem_extRegion_iff W.verts x).mpr
      (Or.inr ⟨F, hF, ⟨a, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp haP).1, hY_W a haY⟩⟩,
        (Finset.mem_sdiff.mp hxI).1⟩)

/-- Helper: every vertex of `P_min.M_G.realization` lies in `I.diskExtVerts W ℓstar` and avoids
every up-noose cell of `Frame[t]` for all `t ≥ ℓstar`. -/
private theorem partial_realization_props (I : FlpszInstance) {q ℓstar η : ℕ}
    (W : Workspace I.D.plane (2 * q)) (P_min : I.PartialSolution W ℓstar η) :
    (∀ x ∈ P_min.M_G.realization.verts, x ∈ I.diskExtVerts W ℓstar) ∧
    (∀ x ∈ P_min.M_G.realization.verts, ∀ t, ℓstar ≤ t →
      ∀ (r c : Fin (2 * q)), Workspace.inFrame q t r c →
        Workspace.frameSide q t r c = .up → x ∉ W.cell r c) := by
  classical
  have hsub : ∀ x ∈ P_min.M_G.realization.verts, x ∈ I.diskExtVerts W ℓstar := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxT | hxE
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hxT
      exact (Finset.mem_inter.mp (P_min.M_phys.phi_maps v hv)).2
    · obtain ⟨⟨a, b⟩, _, hxp⟩ := Finset.mem_biUnion.mp hxE
      split_ifs at hxp with hp
      · have hx' : x ∈ (P_min.M_phys.varphi a b hp.1 hp.2).support := by
          simpa [PartialSolution.M_G, liftStarTopoMinor, SimpleGraph.Walk.support_map] using List.mem_toFinset.mp hxp
        exact I.star_walk_in_diskExt W (P_min.M_phys.varphi a b hp.1 hp.2)
          (Finset.mem_inter.mp (P_min.M_phys.phi_maps a (P_min.H'.graph.adj_verts a b hp.2).1)).2 x hx'
      · simp at hxp
  refine ⟨hsub, fun x hx t ht r c hfr hup hxc => ?_⟩
  have hxG0 : x ∈ I.D.G0.verts := I.D.G0_verts_eq.symm ▸ W.verts_sub (W.cell_sub_verts _ _ hxc)
  have hxD : x ∈ W.diskVerts ℓstar := (I.mem_diskExtVerts_of_mem_G0 W hxG0).mp (hsub x hx)
  rcases eq_or_lt_of_le ht with rfl | hgt
  · -- `t = ℓstar`: `x ∈ W.cell r c` is an up-noose of `Frame[ℓstar]`, so `x ∉ C_set.image phi`,
    -- hence by `P_min.rep_in_prev`, `x ∈ I.diskExtVerts W (ℓstar - 1)`, contradicting `x ∈ Frame[ℓstar]`!
    have hx_rep : x ∈ (I.repWitness P_min.M_G).realization.verts := by
      rcases Finset.mem_union.mp hx with hxT | hxE
      · exact Finset.mem_union_left _ hxT
      · obtain ⟨⟨a, b⟩, hp_mem, hxp⟩ := Finset.mem_biUnion.mp hxE
        split_ifs at hxp with hp
        · have hxR : x ∈ (I.repWalk (P_min.M_G.varphi a b hp.1 hp.2)).support :=
            (I.repWalk_props (P_min.M_G.varphi a b hp.1 hp.2)).2.1 x (List.mem_toFinset.mp hxp) hxG0
          refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(a, b), hp_mem, ?_⟩)
          rw [dite_eq_left_of_eq_true (eq_true hp), List.mem_toFinset]; exact hxR
        · simp at hxp
    have hnotC : x ∉ (P_min.H'.graph.verts \ P_min.H.graph.verts).image P_min.M_phys.phi := by
      intro hC
      obtain ⟨v, hvC, rfl⟩ := Finset.mem_image.mp hC
      obtain ⟨r', c', hfr', hlr', hvc'⟩ := P_min.new_in_lr v hvC
      have heq_rc : (r', c') = (r, c) := by
        by_contra hne
        exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ hne) hvc' hxc
      rcases Prod.mk.inj heq_rc with ⟨rfl, rfl⟩
      rw [hup] at hlr'; rcases hlr' with h | h <;> cases h
    have ⟨hge1, hxprev⟩ := P_min.rep_in_prev x hx_rep hnotC
    rcases (W.mem_diskVerts_iff (ℓstar - 1) x).mp ((I.mem_diskExtVerts_of_mem_G0 W hxG0).mp hxprev) with ⟨t', ht', hfrt'⟩
    exact Finset.disjoint_left.mp (W.frameVerts_disjoint (show t' ≠ ℓstar by omega)) hfrt'
      ((W.mem_frameVerts_iff ℓstar x).mpr ⟨r, c, hfr, hxc⟩)
  · rcases (W.mem_diskVerts_iff ℓstar x).mp hxD with ⟨t', ht', hfrt'⟩
    exact Finset.disjoint_left.mp (W.frameVerts_disjoint (show t' ≠ t by omega)) hfrt'
      ((W.mem_frameVerts_iff t x).mpr ⟨r, c, hfr, hxc⟩)

private lemma mem_intern_of_ne {G : FinSimpleGraph} {u v : ℕ} (w : G.adj.Walk u v) {x : ℕ}
    (hx : x ∈ w.support) (hnu : x ≠ u) (hnv : x ≠ v) : x ∈ w.support.tail.dropLast := by
  obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp hx
  have hlen_s := SimpleGraph.Walk.length_support w
  have h0 : 0 < idx := by
    by_contra h0'; have : idx = 0 := by omega
    subst this; exact hnu (heq.symm.trans (FlpszInstance.walk_support_zero w))
  have hL : idx < w.length := by
    by_contra hL'; have hidxL : idx = w.length := by omega
    have hlast : w.support[idx]'hidx = v := by
      have : w.support[idx]'hidx = w.support[w.length]'(by omega) := by congr 1
      rw [this, ← SimpleGraph.Walk.getVert_eq_support_getElem w le_rfl, SimpleGraph.Walk.getVert_length]
    exact hnv (heq.symm.trans hlast)
  rw [List.mem_iff_getElem]
  refine ⟨idx - 1, by simp [List.length_dropLast, List.length_tail, hlen_s]; omega, ?_⟩
  rw [List.getElem_dropLast, List.getElem_tail]
  have hidx' : idx - 1 + 1 = idx := by omega
  simpa only [hidx'] using heq

private lemma mem_intern_ne {G : FinSimpleGraph} {u v : ℕ} (w : G.adj.Walk u v) (hw : w.IsPath)
    {x : ℕ} (hx : x ∈ w.support.tail.dropLast) : x ∈ w.support ∧ x ≠ u ∧ x ≠ v := by
  have hx_supp : x ∈ w.support := List.mem_of_mem_tail (List.mem_of_mem_dropLast hx)
  obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp hx
  have hlen_s := SimpleGraph.Walk.length_support w
  have hlen_td : w.support.tail.dropLast.length = w.length - 1 := by
    rw [List.length_dropLast, List.length_tail, hlen_s]; omega
  have hget : w.support[idx + 1]'(by omega) = x := by
    rw [List.getElem_dropLast, List.getElem_tail] at heq; exact heq
  have hne_u : x ≠ u := fun h => by
    have h0 : w.support[0]'(by omega) = u := FlpszInstance.walk_support_zero w
    have := (List.Nodup.getElem_inj_iff hw.support_nodup).mp (hget.trans (h.trans h0.symm)); omega
  have hne_v : x ≠ v := fun h => by
    have hL : w.support[w.length]'(by omega) = v := by
      rw [← SimpleGraph.Walk.getVert_eq_support_getElem w le_rfl, SimpleGraph.Walk.getVert_length]
    have := (List.Nodup.getElem_inj_iff hw.support_nodup).mp (hget.trans (h.trans hL.symm)); omega
  exact ⟨hx_supp, hne_u, hne_v⟩

private lemma flap_eq_of_mem_interior (I : FlpszInstance) {F F' : FinSimpleGraph}
    (hF : F ∈ I.D.flaps) (hF' : F' ∈ I.D.flaps) {x : ℕ}
    (hxI : x ∈ I.D.interior F) (hxF' : x ∈ F'.verts) : F = F' := by
  obtain ⟨j₁, hj₁, rfl⟩ := List.mem_iff_getElem.mp hF
  obtain ⟨j₂, hj₂, hF'_eq⟩ := List.mem_iff_getElem.mp hF'
  by_cases hij : (⟨j₁, hj₁⟩ : Fin I.D.flaps.length) = ⟨j₂, hj₂⟩
  · cases hij; exact hF'_eq
  · exfalso
    exact (Finset.mem_sdiff.mp hxI).2 (I.D.flaps_inter_G0 ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ hij
      (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hxI).1, hF'_eq ▸ hxF'⟩))

private lemma patch_Y_not_in_disk_prev (I : FlpszInstance) {q lam η s ℓ f : ℕ}
    (W : Workspace I.D.plane (2 * q))
    {P : I.PartialSolution W ℓ η} {P_min : I.PartialSolution W (s * lam - 1) η}
    {hlen : P_min.cList.length = P.cList.length}
    (hℓstar_lt : s * lam - 1 + 1 < ℓ)
    (patch : I.PatchData (lam := lam) (f := f) W P_min P hlen)
    (k : Fin P.cList.length) {y : ℕ} (hyY : y ∈ (patch.Y k).support)
    (hyD : y ∈ W.diskVerts ((s * lam - 1) - 1)) (h1 : 1 ≤ s * lam - 1) : False := by
  rcases (W.mem_diskVerts_iff ((s * lam - 1) - 1) y).mp hyD with ⟨t', ht', hfrt'⟩
  rcases patch.hY_cells k y hyY with h1' | h2' | ⟨t, ht1, _, h3'⟩
  · exact Finset.disjoint_left.mp (W.frameVerts_disjoint (show t' ≠ s * lam - 1 by omega)) hfrt'
      ((W.mem_frameVerts_iff (s * lam - 1) y).mpr ⟨_, _, (patch.hN_spec k).2.1, h1'⟩)
  · exact Finset.disjoint_left.mp (W.frameVerts_disjoint (show t' ≠ ℓ by omega)) hfrt'
      ((W.mem_frameVerts_iff ℓ y).mpr ⟨_, _, (patch.hM_spec k).2.1, h2'⟩)
  · exact Finset.disjoint_left.mp (W.frameVerts_disjoint (show t' ≠ t by omega)) hfrt' h3'

private lemma pmin_edge_disk (I : FlpszInstance) {q ℓstar η : ℕ}
    (W : Workspace I.D.plane (2 * q)) (P_min : I.PartialSolution W ℓstar η)
    {c d : ℕ} (hcd : c < d) (ha : P_min.H'.graph.adj.Adj c d)
    {x : ℕ} (hx : x ∈ (P_min.M_G.varphi c d hcd ha).support) : x ∈ I.diskExtVerts W ℓstar := by
  have hx' : x ∈ (P_min.M_phys.varphi c d hcd ha).support := by
    simpa [PartialSolution.M_G, liftStarTopoMinor, SimpleGraph.Walk.support_map] using hx
  exact I.star_walk_in_diskExt W (P_min.M_phys.varphi c d hcd ha)
    (Finset.mem_inter.mp (P_min.M_phys.phi_maps c (P_min.H'.graph.adj_verts c d ha).1)).2 x hx'

private lemma pmin_T_in_prev (I : FlpszInstance) {q ℓstar η : ℕ}
    (W : Workspace I.D.plane (2 * q)) (P_min : I.PartialSolution W ℓstar η)
    {u : ℕ} (hu : u ∈ P_min.T_set) : 1 ≤ ℓstar ∧ P_min.M_phys.phi u ∈ I.diskExtVerts W (ℓstar - 1) := by
  have huV : u ∈ P_min.H'.graph.verts := (Finset.mem_inter.mp hu).1
  have huH : u ∈ P_min.H.graph.verts := (Finset.mem_inter.mp hu).2
  have hmem_rep : P_min.M_phys.phi u ∈ (I.repWitness P_min.M_G).realization.verts :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u, huV, rfl⟩)
  have hnotC : P_min.M_phys.phi u ∉ (P_min.H'.graph.verts \ P_min.H.graph.verts).image P_min.M_phys.phi := by
    intro hC; obtain ⟨c, hcC, heq⟩ := Finset.mem_image.mp hC
    have := P_min.M_phys.phi_inj c (Finset.mem_sdiff.mp hcC).1 u huV heq
    exact (Finset.mem_sdiff.mp hcC).2 (this ▸ huH)
  exact P_min.rep_in_prev _ hmem_rep hnotC

private def SewOutEdge (I : FlpszInstance) {q : ℕ} (W : Workspace I.D.plane (2 * q)) (ℓ : ℕ)
    {Hhat : RootedGraph} (Mhat : RootedTopoMinor Hhat I.G)
    (a b : ℕ) (hab : a < b) (hadj : Hhat.graph.adj.Adj a b) : Prop :=
  Mhat.phi a ∉ I.A ∧ Mhat.phi b ∉ I.A ∧
  (∀ z ∈ (Mhat.varphi a b hab hadj).support, z ∉ I.diskExtVerts W (ℓ - 1)) ∧
  (∀ z ∈ (Mhat.varphi a b hab hadj).support, z ∈ W.frameVerts ℓ →
    (∃ i j, Workspace.inFrame q ℓ i j ∧ Mhat.phi a ∈ W.cell i j ∧ z ∈ W.cell i j) ∨
    (∃ i j, Workspace.inFrame q ℓ i j ∧ Mhat.phi b ∈ W.cell i j ∧ z ∈ W.cell i j))

private def SewSubMem (K : Finset ℕ) (base us vs : ℕ) (wSupp : List ℕ) (y : ℕ) : Prop :=
  y = us ∨ y = vs ∨ ∃ z ∈ K, y = base + z ∧ z ∈ wSupp.tail.dropLast

private def SewStarVertOk (I : FlpszInstance) {q lam η s ℓ : ℕ}
    (W : Workspace I.D.plane (2 * q))
    (P : I.PartialSolution W ℓ η) (P_min : I.PartialSolution W (s * lam - 1) η)
    (τ : ℕ → ℕ)
    {Hstar Hhat : RootedGraph} (Mhat : RootedTopoMinor Hhat I.G)
    (pWalk : ∀ v, v ∈ P.C_set → I.G.graph.adj.Walk (P_min.M_phys.phi (τ v)) (Mhat.phi v))
    (K : Finset ℕ) (us vs : ℕ) (wSupp : List ℕ) (x : ℕ) : Prop :=
  (∃ (a b : ℕ) (_ : a < b) (_ : P.H'.graph.adj.Adj a b),
    SewSubMem K (subBase Hstar) us vs wSupp a ∧ SewSubMem K (subBase Hstar) us vs wSupp b ∧
    ((∃ (hlt : τ a < τ b) (ha' : P_min.H'.graph.adj.Adj (τ a) (τ b)),
        x ∈ (P_min.M_G.varphi (τ a) (τ b) hlt ha').support) ∨
     (∃ (hgt : τ b < τ a) (ha' : P_min.H'.graph.adj.Adj (τ b) (τ a)),
        x ∈ (P_min.M_G.varphi (τ b) (τ a) hgt ha').support))) ∨
  (∃ (v : ℕ) (hv : v ∈ P.C_set) (z : ℕ), z ∈ K ∧ v = subBase Hstar + z ∧
    z ∈ wSupp.tail.dropLast ∧ x ∈ (pWalk v hv).support) ∨
  (x ∈ wSupp ∧ x ∉ I.diskExtVerts W (ℓ - 1) ∧
    ∃ (a b : ℕ) (hab : a < b) (haH : Hhat.graph.adj.Adj a b),
      SewSubMem K (subBase Hstar) us vs wSupp a ∧ SewSubMem K (subBase Hstar) us vs wSupp b ∧
      SewOutEdge I W ℓ Mhat a b hab haH ∧ x ∈ (Mhat.varphi a b hab haH).support)

private def SewStarEdgeOk (I : FlpszInstance) {q lam η s ℓ : ℕ}
    (W : Workspace I.D.plane (2 * q))
    (P : I.PartialSolution W ℓ η) (P_min : I.PartialSolution W (s * lam - 1) η)
    (τ : ℕ → ℕ) {Hhat : RootedGraph} (Mhat : RootedTopoMinor Hhat I.G)
    (pWalk : ∀ v, v ∈ P.C_set → I.G.graph.adj.Walk (P_min.M_phys.phi (τ v)) (Mhat.phi v))
    (wEdges : List (Sym2 ℕ)) (e : Sym2 ℕ) : Prop :=
  (∃ (c d : ℕ) (hcd : c < d) (ha' : P_min.H'.graph.adj.Adj c d),
    e ∈ (P_min.M_G.varphi c d hcd ha').edges) ∨
  (∃ (v : ℕ) (hv : v ∈ P.C_set), e ∈ (pWalk v hv).edges) ∨
  e ∈ wEdges

/-! ## Disjointness Lemmas A–D -/

private lemma sew_patch_disj_Pmin_edge (I : FlpszInstance) {q lam η s ℓ f : ℕ}
    (W : Workspace I.D.plane (2 * q)) (hℓstar_lt : s * lam - 1 + 1 < ℓ)
    {P : I.PartialSolution W ℓ η} {P_min : I.PartialSolution W (s * lam - 1) η}
    {hlen : P_min.cList.length = P.cList.length}
    (patch : I.PatchData (lam := lam) (f := f) W P_min P hlen)
    (τ : ℕ → ℕ) (hτ_C : ∀ v ∈ P.C_set, τ v ∈ P_min.C_set)
    (kOf : ∀ v, v ∈ P.C_set → Fin P.cList.length)
    (hτ_kOf : ∀ v (hv : v ∈ P.C_set), P_min.cList[(kOf v hv).1]'(hlen.symm ▸ (kOf v hv).2) = τ v)
    {v : ℕ} (hv : v ∈ P.C_set) {c d : ℕ} (hcd : c < d) (hadj : P_min.H'.graph.adj.Adj c d)
    (hvc : τ v ≠ c) (hvd : τ v ≠ d) {x : ℕ}
    (hxP : x ∈ (patch.YG (kOf v hv)).support) (hxE : x ∈ (P_min.M_G.varphi c d hcd hadj).support) :
    False := by
  classical
  set k := kOf v hv
  have hE_disk : ∀ z ∈ (P_min.M_G.varphi c d hcd hadj).support, z ∈ I.diskExtVerts W (s * lam - 1) :=
    fun z hz => pmin_edge_disk I W P_min hcd hadj hz
  have hnoG0 : ∀ y ∈ (P_min.M_G.varphi c d hcd hadj).support, y ∈ (patch.Y k).support → False := by
    intro y hyE hyY
    have hy_W : y ∈ W.verts := by
      rcases patch.hY_cells k y hyY with h1 | h2 | ⟨t, _, _, h3⟩
      · exact W.cell_sub_verts _ _ h1
      · exact W.cell_sub_verts _ _ h2
      · exact W.frameVerts_sub_verts t h3
    have hyG0 : y ∈ I.D.G0.verts := I.D.G0_verts_eq.symm ▸ W.verts_sub hy_W
    rcases patch.hY_cells k y hyY with hyN | hyM | ⟨t, ht1, _, hyt⟩
    · have hy_rep : y ∈ (I.repWitness P_min.M_G).realization.verts := by
        have hyR := (I.repWalk_props (P_min.M_G.varphi c d hcd hadj)).2.1 y hyE hyG0
        have hp_mem : (c, d) ∈ P_min.H'.graph.edgePairs := by
          simp only [FinSimpleGraph.edgePairs, Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨(P_min.H'.graph.adj_verts c d hadj).1, (P_min.H'.graph.adj_verts c d hadj).2⟩, hcd, hadj⟩
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(c, d), hp_mem, ?_⟩)
        rw [dite_eq_left_of_eq_true (eq_true ⟨hcd, hadj⟩), List.mem_toFinset]; exact hyR
      have hyC : y ∈ P_min.C_set.image P_min.M_phys.phi := by
        by_contra hnotC
        have ⟨h1, hyP⟩ := P_min.rep_in_prev y hy_rep hnotC
        exact patch_Y_not_in_disk_prev I W hℓstar_lt patch k hyY
          ((I.mem_diskExtVerts_of_mem_G0 W hyG0).mp hyP) h1
      obtain ⟨u', hu'C, rfl⟩ := Finset.mem_image.mp hyC
      have hu'eq : u' = τ v := by
        have hτv_C : τ v ∈ P_min.C_set := hτ_C v hv
        have hmem_τv : P_min.M_phys.phi (τ v) ∈ W.cell (patch.Ncell k).1 (patch.Ncell k).2 :=
          hτ_kOf v hv ▸ (patch.hN_spec k).2.2
        exact P_min.noose_uniq _ _ (patch.hN_spec k).2.1 u' (Finset.mem_sdiff.mp hu'C).1
          (τ v) (Finset.mem_sdiff.mp hτv_C).1 hyN hmem_τv
      subst hu'eq
      have hne_c : P_min.M_G.phi (τ v) ≠ P_min.M_G.phi c := fun h =>
        hvc (P_min.M_phys.phi_inj _ (Finset.mem_sdiff.mp hu'C).1 _ (P_min.H'.graph.adj_verts c d hadj).1 h)
      have hne_d : P_min.M_G.phi (τ v) ≠ P_min.M_G.phi d := fun h =>
        hvd (P_min.M_phys.phi_inj _ (Finset.mem_sdiff.mp hu'C).1 _ (P_min.H'.graph.adj_verts c d hadj).2 h)
      exact P_min.M_G.intern_avoid_branch c d hcd hadj (τ v) (Finset.mem_sdiff.mp hu'C).1
        (mem_intern_of_ne _ hyE hne_c hne_d)
    · rcases (W.mem_diskVerts_iff (s * lam - 1) y).mp ((I.mem_diskExtVerts_of_mem_G0 W hyG0).mp (hE_disk y hyE)) with ⟨t', ht', hfrt'⟩
      exact Finset.disjoint_left.mp (W.frameVerts_disjoint (show t' ≠ ℓ by omega)) hfrt'
        ((W.mem_frameVerts_iff ℓ y).mpr ⟨_, _, (patch.hM_spec k).2.1, hyM⟩)
    · rcases (W.mem_diskVerts_iff (s * lam - 1) y).mp ((I.mem_diskExtVerts_of_mem_G0 W hyG0).mp (hE_disk y hyE)) with ⟨t', ht', hfrt'⟩
      exact Finset.disjoint_left.mp (W.frameVerts_disjoint (show t' ≠ t by omega)) hfrt' hyt
  rcases patch.hYG_supp k x hxP with hxY | ⟨F, hF, hxI, a₁, b₁, hab₁, ha1, hb1, haP1, hbP1⟩
  · exact hnoG0 x hxE hxY
  · have hE_noA : ∀ z ∈ (P_min.M_G.varphi c d hcd hadj).support, z ∉ I.A := fun z hz hzA =>
      I.diskExtVerts_disjoint_A W (s * lam - 1) (Finset.mem_inter.mpr ⟨hE_disk z hz, hzA⟩)
    have hnot_int_end : ∀ u' ∈ P_min.H'.graph.verts, P_min.M_G.phi u' ∉ I.D.interior F := by
      intro u' hu' hu'I
      by_cases hu'C : u' ∈ P_min.C_set
      · obtain ⟨_, _, _, _, hmc⟩ := P_min.cellOfOpt_spec hu'C
        exact (Finset.mem_sdiff.mp hu'I).2 (I.D.G0_verts_eq.symm ▸ W.verts_sub (W.cell_sub_verts _ _ hmc))
      · have hu'T : u' ∈ P_min.T_set := Finset.mem_inter.mpr ⟨hu', by
          by_contra hnotH; exact hu'C (Finset.mem_sdiff.mpr ⟨hu', hnotH⟩)⟩
        obtain ⟨h1, hu'P⟩ := pmin_T_in_prev I W P_min hu'T
        rcases (I.mem_diskExtVerts_iff W ((s * lam - 1) - 1) _).mp hu'P with hD | ⟨F', hF', hsub', hF'v⟩
        · exact (Finset.mem_sdiff.mp hu'I).2 (I.D.G0_verts_eq.symm ▸ W.verts_sub (W.diskVerts_sub_verts _ hD))
        · have hFeq := flap_eq_of_mem_interior I hF hF' hu'I hF'v
          subst hFeq
          exact patch_Y_not_in_disk_prev I W hℓstar_lt patch k ha1 (hsub' haP1) h1
    obtain ⟨q₁, q₂, hqne, hq1E, hq2E, hq1P, hq2P⟩ :=
      I.flap_entry_exit_ports hF (P_min.M_G.varphi c d hcd hadj) (P_min.M_G.varphi_isPath c d hcd hadj)
        hE_noA (hnot_int_end c (P_min.H'.graph.adj_verts c d hadj).1)
        (hnot_int_end d (P_min.H'.graph.adj_verts c d hadj).2) ⟨x, hxE, hxI⟩
    exact I.flap_ports_four_false hF hab₁ hqne haP1 hbP1 hq1P hq2P
      (fun h => hnoG0 q₁ hq1E (h ▸ ha1)) (fun h => hnoG0 q₂ hq2E (h ▸ ha1))
      (fun h => hnoG0 q₁ hq1E (h ▸ hb1)) (fun h => hnoG0 q₂ hq2E (h ▸ hb1))

private lemma sew_patch_avoid_Pmin_phi (I : FlpszInstance) {q lam η s ℓ f : ℕ}
    (W : Workspace I.D.plane (2 * q)) (hℓstar_lt : s * lam - 1 + 1 < ℓ)
    {P : I.PartialSolution W ℓ η} {P_min : I.PartialSolution W (s * lam - 1) η}
    {hlen : P_min.cList.length = P.cList.length}
    (patch : I.PatchData (lam := lam) (f := f) W P_min P hlen)
    (τ τ_inv : ℕ → ℕ)
    (hτ_inv_maps : ∀ u ∈ P_min.H'.graph.verts, τ_inv u ∈ P.H'.graph.verts ∧ τ (τ_inv u) = u)
    (hτ_T : ∀ v ∈ P.T_set, τ v ∈ P_min.T_set)
    (kOf : ∀ v, v ∈ P.C_set → Fin P.cList.length)
    (hkOf_inj : ∀ {v₁ v₂} (h1 : v₁ ∈ P.C_set) (h2 : v₂ ∈ P.C_set), kOf v₁ h1 = kOf v₂ h2 → v₁ = v₂)
    (hτ_kOf : ∀ v (hv : v ∈ P.C_set), P_min.cList[(kOf v hv).1]'(hlen.symm ▸ (kOf v hv).2) = τ v)
    {v : ℕ} (hv : v ∈ P.C_set) {u' : ℕ} (hu' : u' ∈ P_min.H'.graph.verts) (hne : u' ≠ τ v)
    (hmem : P_min.M_phys.phi u' ∈ (patch.YG (kOf v hv)).support) : False := by
  classical
  by_cases hu'C : u' ∈ P_min.C_set
  · set v' := τ_inv u'
    have hv'V : v' ∈ P.H'.graph.verts := (hτ_inv_maps u' hu').1
    have hτv' : τ v' = u' := (hτ_inv_maps u' hu').2
    have hv'C : v' ∈ P.C_set := by
      by_contra hnotC
      have hv'T : v' ∈ P.T_set := Finset.mem_inter.mpr ⟨hv'V, by
        by_contra hnotH; exact hnotC (Finset.mem_sdiff.mpr ⟨hv'V, hnotH⟩)⟩
      have hτT := hτ_T v' hv'T; rw [hτv'] at hτT
      exact (Finset.mem_sdiff.mp hu'C).2 (Finset.mem_inter.mp hτT).2
    have hne_v : v ≠ v' := fun h => hne (hτv'.symm.trans (congrArg τ h.symm))
    have hk_ne : kOf v hv ≠ kOf v' hv'C := fun h => hne_v (hkOf_inj hv hv'C h)
    have hstart : P_min.M_phys.phi u' ∈ (patch.YG (kOf v' hv'C)).support := by
      have heq : P_min.M_phys.phi (P_min.cList[(kOf v' hv'C).1]'(hlen.symm ▸ (kOf v' hv'C).2)) = P_min.M_phys.phi u' :=
        congrArg P_min.M_phys.phi ((hτ_kOf v' hv'C).trans hτv')
      exact heq ▸ (patch.YG (kOf v' hv'C)).start_mem_support
    exact patch.hYG_disj _ _ hk_ne _ hmem hstart
  · have hu'T : u' ∈ P_min.T_set := Finset.mem_inter.mpr ⟨hu', by
      by_contra hnotH; exact hu'C (Finset.mem_sdiff.mpr ⟨hu', hnotH⟩)⟩
    obtain ⟨h1, hu'P⟩ := pmin_T_in_prev I W P_min hu'T
    set k := kOf v hv
    rcases patch.hYG_supp k _ hmem with hxY | ⟨F, hF, hxI, a₁, _, _, ha1, _, haP1, _⟩
    · have hxG0 : P_min.M_phys.phi u' ∈ I.D.G0.verts := by
        rcases patch.hY_cells k _ hxY with h1' | h2' | ⟨t, _, _, h3'⟩
        · exact I.D.G0_verts_eq.symm ▸ W.verts_sub (W.cell_sub_verts _ _ h1')
        · exact I.D.G0_verts_eq.symm ▸ W.verts_sub (W.cell_sub_verts _ _ h2')
        · exact I.D.G0_verts_eq.symm ▸ W.verts_sub (W.frameVerts_sub_verts t h3')
      exact patch_Y_not_in_disk_prev I W hℓstar_lt patch k hxY
        ((I.mem_diskExtVerts_of_mem_G0 W hxG0).mp hu'P) h1
    · rcases (I.mem_diskExtVerts_iff W ((s * lam - 1) - 1) _).mp hu'P with hD | ⟨F', hF', hsub', hF'v⟩
      · exact (Finset.mem_sdiff.mp hxI).2 (I.D.G0_verts_eq.symm ▸ W.verts_sub (W.diskVerts_sub_verts _ hD))
      · have hFeq := flap_eq_of_mem_interior I hF hF' hxI hF'v
        subst hFeq
        exact patch_Y_not_in_disk_prev I W hℓstar_lt patch k ha1 (hsub' haP1) h1

private lemma sew_patch_avoid_out_phi (I : FlpszInstance) {q lam η s ℓ f : ℕ}
    (W : Workspace I.D.plane (2 * q)) (hℓ1 : 1 ≤ ℓ) (hℓ_hi : ℓ < q) (hℓstar_lt : s * lam - 1 + 1 < ℓ)
    {H : RootedGraph} (M₂ : RootedTopoMinor H I.G) (htf3 : I.IsWitnessTermFree W ℓ 3 M₂)
    {P : I.PartialSolution W ℓ η} {P_min : I.PartialSolution W (s * lam - 1) η}
    {hlen : P_min.cList.length = P.cList.length}
    (patch : I.PatchData (lam := lam) (f := f) W P_min P hlen)
    (hV'_eq : P.H'.graph.verts = (I.extendGraph W ℓ M₂).graph.verts.filter fun v =>
      (I.extendWitness W M₂ htf3).phi v ∈ I.diskExtVerts W ℓ)
    (hMhat_phi_S : ∀ v ∈ (I.apexGraph M₂).graph.verts,
      (I.extendWitness W M₂ htf3).phi v = (I.apexWitness M₂).phi v)
    (hMhat_phi_sub : ∀ z, (I.extendWitness W M₂ htf3).phi (subBase (I.apexGraph M₂) + z) = z)
    (k : Fin P.cList.length) {u' : ℕ}
    (hu' : u' ∈ (I.extendGraph W ℓ M₂).graph.verts) (hu'Not : u' ∉ P.H'.graph.verts)
    (hmem : (I.extendWitness W M₂ htf3).phi u' ∈ (patch.YG k).support) : False := by
  classical
  have htf_star := I.apexWitness_termFree W M₂ htf3
  have hu'_notD : (I.extendWitness W M₂ htf3).phi u' ∉ I.diskExtVerts W ℓ := fun hD =>
    hu'Not (by rw [hV'_eq]; exact Finset.mem_filter.mpr ⟨hu', hD⟩)
  rcases patch.hYG_supp k _ hmem with hxY | ⟨F, hF, hxI, a₁, _, _, ha1, _, haP1, _⟩
  · refine hu'_notD ((I.mem_diskExtVerts_iff W ℓ _).mpr (Or.inl ?_))
    rcases patch.hY_cells k _ hxY with h1' | h2' | ⟨t, _, ht2, h3'⟩
    · exact (W.mem_diskVerts_iff ℓ _).mpr ⟨s * lam - 1, by omega, (W.mem_frameVerts_iff (s * lam - 1) _).mpr ⟨_, _, (patch.hN_spec k).2.1, h1'⟩⟩
    · exact (W.mem_diskVerts_iff ℓ _).mpr ⟨ℓ, le_rfl, (W.mem_frameVerts_iff ℓ _).mpr ⟨_, _, (patch.hM_spec k).2.1, h2'⟩⟩
    · exact (W.mem_diskVerts_iff ℓ _).mpr ⟨t, by omega, h3'⟩
  · have hu'S : u' ∈ (I.apexGraph M₂).graph.verts := by
      rcases Finset.mem_union.mp hu' with hS | hImg
      · exact hS
      · exfalso
        obtain ⟨z, hzK, rfl⟩ := Finset.mem_image.mp hImg
        rw [hMhat_phi_sub z] at hxI
        exact (Finset.mem_sdiff.mp hxI).2
          (I.D.G0_verts_eq.symm ▸ W.verts_sub (W.frameVerts_sub_verts ℓ (Finset.mem_filter.mp hzK).1))
    have hphi_ms : (I.extendWitness W M₂ htf3).phi u' = (I.apexWitness M₂).phi u' := hMhat_phi_S u' hu'S
    rcases patch.hY_cells k a₁ ha1 with h1' | h2' | ⟨t, _, ht2, h3'⟩
    · have ha_prev : a₁ ∈ W.diskVerts (ℓ - 1) :=
        (W.mem_diskVerts_iff (ℓ - 1) a₁).mpr ⟨s * lam - 1, by omega, (W.mem_frameVerts_iff (s * lam - 1) a₁).mpr ⟨_, _, (patch.hN_spec k).2.1, h1'⟩⟩
      exact hu'_notD ((I.flap_sub_diskExtVerts_of_port_in_prev W hℓ1 hℓ_hi hF haP1 ha_prev).2 (Finset.mem_sdiff.mp hxI).1)
    · have ha_fr : a₁ ∈ W.frameVerts ℓ := (W.mem_frameVerts_iff ℓ a₁).mpr ⟨_, _, (patch.hM_spec k).2.1, h2'⟩
      have hF_sub : F.verts ⊆ I.extRegion (W.frameBandVerts ℓ 3) := fun z hz =>
        (I.mem_extRegion_iff _ z).mpr (Or.inr ⟨F, hF, ⟨a₁, Finset.mem_inter.mpr
          ⟨(Finset.mem_inter.mp haP1).1, (W.mem_frameBandVerts_iff ℓ 3 a₁).mpr ⟨ℓ, by omega, by omega, ha_fr⟩⟩⟩, hz⟩)
      exact htf_star.1 _ (Finset.mem_image.mpr ⟨u', hu'S, rfl⟩) (hphi_ms ▸ hF_sub (Finset.mem_sdiff.mp hxI).1)
    · have ha_prev : a₁ ∈ W.diskVerts (ℓ - 1) := (W.mem_diskVerts_iff (ℓ - 1) a₁).mpr ⟨t, by omega, h3'⟩
      exact hu'_notD ((I.flap_sub_diskExtVerts_of_port_in_prev W hℓ1 hℓ_hi hF haP1 ha_prev).2 (Finset.mem_sdiff.mp hxI).1)

private lemma sew_patch_disj_out_edge (I : FlpszInstance) {q lam η s ℓ f : ℕ}
    (W : Workspace I.D.plane (2 * q)) (hℓ1 : 1 ≤ ℓ) (hℓ_hi : ℓ < q) (hℓstar_lt : s * lam - 1 + 1 < ℓ)
    {H : RootedGraph} (M₂ : RootedTopoMinor H I.G) (htf3 : I.IsWitnessTermFree W ℓ 3 M₂)
    {P : I.PartialSolution W ℓ η} {P_min : I.PartialSolution W (s * lam - 1) η}
    {hlen : P_min.cList.length = P.cList.length}
    (patch : I.PatchData (lam := lam) (f := f) W P_min P hlen)
    (hV'_eq : P.H'.graph.verts = (I.extendGraph W ℓ M₂).graph.verts.filter fun v =>
      (I.extendWitness W M₂ htf3).phi v ∈ I.diskExtVerts W ℓ)
    (hphi_P_eq : ∀ v ∈ P.H'.graph.verts, P.M_phys.phi v = (I.extendWitness W M₂ htf3).phi v)
    (hMhat_phi_S : ∀ v ∈ (I.apexGraph M₂).graph.verts,
      (I.extendWitness W M₂ htf3).phi v = (I.apexWitness M₂).phi v)
    (hMhat_phi_sub : ∀ z, (I.extendWitness W M₂ htf3).phi (subBase (I.apexGraph M₂) + z) = z)
    (kOf : ∀ v, v ∈ P.C_set → Fin P.cList.length)
    (hkOf_eq : ∀ v (hv : v ∈ P.C_set), P.cList[(kOf v hv).1]'(kOf v hv).2 = v)
    {v : ℕ} (hv : v ∈ P.C_set) {a b : ℕ} (hab : a < b)
    (hadj : (I.extendGraph W ℓ M₂).graph.adj.Adj a b)
    (hout : SewOutEdge I W ℓ (I.extendWitness W M₂ htf3) a b hab hadj)
    (hva : v ≠ a) (hvb : v ≠ b) {x : ℕ}
    (hxP : x ∈ (patch.YG (kOf v hv)).support)
    (hxE : x ∈ ((I.extendWitness W M₂ htf3).varphi a b hab hadj).support) : False := by
  classical
  set Hstar := I.apexGraph M₂
  set Mstar := I.apexWitness M₂
  set Hhat := I.extendGraph W ℓ M₂
  set Mhat := I.extendWitness W M₂ htf3
  have htf_star := I.apexWitness_termFree W M₂ htf3
  obtain ⟨haA, hbA, hout_prev, hout_fr⟩ := hout
  set k := kOf v hv
  have hnoG0 : ∀ y ∈ (Mhat.varphi a b hab hadj).support, y ∈ (patch.Y k).support → False := by
    intro y hyE hyY
    rcases patch.hY_cells k y hyY with h1' | h2' | ⟨t, _, ht2, h3'⟩
    · exact hout_prev y hyE ((I.mem_diskExtVerts_iff W (ℓ - 1) y).mpr (Or.inl
        ((W.mem_diskVerts_iff (ℓ - 1) y).mpr ⟨s * lam - 1, by omega, (W.mem_frameVerts_iff (s * lam - 1) y).mpr ⟨_, _, (patch.hN_spec k).2.1, h1'⟩⟩)))
    · have hyFr : y ∈ W.frameVerts ℓ := (W.mem_frameVerts_iff ℓ y).mpr ⟨_, _, (patch.hM_spec k).2.1, h2'⟩
      have hmv : Mhat.phi v ∈ W.cell (patch.Mcell k).1 (patch.Mcell k).2 := by
        have := (patch.hM_spec k).2.2
        rw [hkOf_eq v hv, hphi_P_eq v (Finset.mem_sdiff.mp hv).1] at this; exact this
      have hcontra_end : ∀ {u : ℕ}, u ∈ Hhat.graph.verts → v ≠ u →
          ∀ {i j}, Workspace.inFrame q ℓ i j → Mhat.phi u ∈ W.cell i j → y ∈ W.cell i j → False := by
        intro u hu hvu i j hfri hu_ij hy_ij
        have hij : (i, j) = patch.Mcell k := by
          by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ hne) hy_ij h2'
        rcases Prod.mk.inj hij with ⟨rfl, rfl⟩
        have hu' : u ∈ P.H'.graph.verts := by
          rw [hV'_eq]; exact Finset.mem_filter.mpr ⟨hu,
            (I.mem_diskExtVerts_iff W ℓ _).mpr (Or.inl ((W.mem_diskVerts_iff ℓ _).mpr ⟨ℓ, le_rfl,
              (W.mem_frameVerts_iff ℓ _).mpr ⟨_, _, hfri, hu_ij⟩⟩))⟩
        exact hvu (P.noose_uniq _ _ hfri v (Finset.mem_sdiff.mp hv).1 u hu'
          (by rw [hphi_P_eq v (Finset.mem_sdiff.mp hv).1]; exact hmv)
          (by rw [hphi_P_eq u hu']; exact hu_ij))
      rcases hout_fr y hyE hyFr with ⟨i, j, hfri, ha_ij, hy_ij⟩ | ⟨i, j, hfri, hb_ij, hy_ij⟩
      · exact hcontra_end (Hhat.graph.adj_verts a b hadj).1 hva hfri ha_ij hy_ij
      · exact hcontra_end (Hhat.graph.adj_verts a b hadj).2 hvb hfri hb_ij hy_ij
    · exact hout_prev y hyE ((I.mem_diskExtVerts_iff W (ℓ - 1) y).mpr (Or.inl
        ((W.mem_diskVerts_iff (ℓ - 1) y).mpr ⟨t, by omega, h3'⟩)))
  rcases patch.hYG_supp k x hxP with hxY | ⟨F, hF, hxI, a₁, b₁, hab₁, ha1, hb1, haP1, hbP1⟩
  · exact hnoG0 x hxE hxY
  · have hE_noA : ∀ z ∈ (Mhat.varphi a b hab hadj).support, z ∉ I.A := by
      obtain ⟨us, vs, hus, has, _, _, _, hPsub, _⟩ :=
        subWitness_edge_spec Mstar (I.extCutSet_disj_term W M₂ htf3) (I.extCutSet_sub_real W M₂) hab hadj
      have hnotA_parent : Mstar.phi us ∉ I.A ∧ Mstar.phi vs ∉ I.A := by
        by_contra hnot
        have hA_p : Mstar.phi us ∈ I.A ∨ Mstar.phi vs ∈ I.A := by tauto
        obtain ⟨hlen1, _⟩ := I.apexWitness_apex_edge_len_one M₂ hus has hA_p
        change (Mstar.varphi us vs hus has).length = 1 at hlen1
        obtain ⟨k1, hk1, _, _, hg1⟩ := hPsub (Mhat.phi a) (Mhat.varphi a b hab hadj).start_mem_support
        obtain ⟨k2, hk2, _, _, hg2⟩ := hPsub (Mhat.phi b) (Mhat.varphi a b hab hadj).end_mem_support
        have hne_ab : Mhat.phi a ≠ Mhat.phi b := fun h => by
          have := Mhat.phi_inj _ (Hhat.graph.adj_verts a b hadj).1 _ (Hhat.graph.adj_verts a b hadj).2 h; omega
        have h0_eq : (Mstar.varphi us vs hus has).support[0]'(by rw [SimpleGraph.Walk.length_support]; omega) = Mstar.phi us :=
          FlpszInstance.walk_support_zero _
        have h1_eq : (Mstar.varphi us vs hus has).support[1]'(by rw [SimpleGraph.Walk.length_support]; omega) = Mstar.phi vs := by
          have : (Mstar.varphi us vs hus has).support[1]'(by rw [SimpleGraph.Walk.length_support]; omega) =
              (Mstar.varphi us vs hus has).support[(Mstar.varphi us vs hus has).length]'(by rw [SimpleGraph.Walk.length_support]; omega) := by
            congr 1; omega
          rw [this, ← SimpleGraph.Walk.getVert_eq_support_getElem _ le_rfl, SimpleGraph.Walk.getVert_length]
        have hk1_01 : k1 = 0 ∨ k1 = 1 := by omega
        have hk2_01 : k2 = 0 ∨ k2 = 1 := by omega
        rcases hk1_01 with rfl | rfl <;> rcases hk2_01 with rfl | rfl
        · exact hne_ab (hg1.symm.trans hg2)
        · rw [h0_eq] at hg1; rw [h1_eq] at hg2; rcases hA_p with h | h <;> [exact haA (hg1 ▸ h); exact hbA (hg2 ▸ h)]
        · rw [h1_eq] at hg1; rw [h0_eq] at hg2; rcases hA_p with h | h <;> [exact hbA (hg2 ▸ h); exact haA (hg1 ▸ h)]
        · exact hne_ab (hg1.symm.trans hg2)
      intro z hz
      obtain ⟨k', hk', _, _, hgk'⟩ := hPsub z hz
      rw [← hgk']
      exact I.apexWitness_nonA_edge_avoid_A M₂ hus has hnotA_parent.1 hnotA_parent.2 _ (List.getElem_mem _)
    have hnot_int_end : ∀ u' ∈ Hhat.graph.verts, Mhat.phi u' ∉ I.D.interior F := by
      intro u' hu' hu'I
      have hband_contra : ∀ (t : ℕ), ℓ - 3 ≤ t → t ≤ ℓ + 3 → a₁ ∈ W.frameVerts t → False := by
        intro t ht1 ht2 ha_fr
        have hF_sub : F.verts ⊆ I.extRegion (W.frameBandVerts ℓ 3) := fun z hz =>
          (I.mem_extRegion_iff _ z).mpr (Or.inr ⟨F, hF, ⟨a₁, Finset.mem_inter.mpr
            ⟨(Finset.mem_inter.mp haP1).1, (W.mem_frameBandVerts_iff ℓ 3 a₁).mpr ⟨t, ht1, ht2, ha_fr⟩⟩⟩, hz⟩)
        rcases Finset.mem_union.mp hu' with hS | hImg
        · exact htf_star.1 _ (Finset.mem_image.mpr ⟨u', hS, rfl⟩) (hMhat_phi_S u' hS ▸ hF_sub (Finset.mem_sdiff.mp hu'I).1)
        · obtain ⟨z, hzK, rfl⟩ := Finset.mem_image.mp hImg
          rw [hMhat_phi_sub z] at hu'I
          exact (Finset.mem_sdiff.mp hu'I).2 (I.D.G0_verts_eq.symm ▸ W.verts_sub (W.frameVerts_sub_verts ℓ (Finset.mem_filter.mp hzK).1))
      rcases patch.hY_cells k a₁ ha1 with h1' | h2' | ⟨t, _, ht2, h3'⟩
      · have ha_p2 : a₁ ∈ W.diskVerts ((ℓ - 1) - 1) :=
          (W.mem_diskVerts_iff _ a₁).mpr ⟨s * lam - 1, by omega, (W.mem_frameVerts_iff (s * lam - 1) a₁).mpr ⟨_, _, (patch.hN_spec k).2.1, h1'⟩⟩
        exact hout_prev x hxE ((I.flap_sub_diskExtVerts_of_port_in_prev W (by omega) (by omega) hF haP1 ha_p2).2 (Finset.mem_sdiff.mp hxI).1)
      · exact hband_contra ℓ (by omega) (by omega) ((W.mem_frameVerts_iff ℓ a₁).mpr ⟨_, _, (patch.hM_spec k).2.1, h2'⟩)
      · by_cases ht_lt : t ≤ ℓ - 2
        · have ha_p2 : a₁ ∈ W.diskVerts ((ℓ - 1) - 1) := (W.mem_diskVerts_iff _ a₁).mpr ⟨t, ht_lt, h3'⟩
          exact hout_prev x hxE ((I.flap_sub_diskExtVerts_of_port_in_prev W (by omega) (by omega) hF haP1 ha_p2).2 (Finset.mem_sdiff.mp hxI).1)
        · exact hband_contra t (by omega) (by omega) h3'
    obtain ⟨q₁, q₂, hqne, hq1E, hq2E, hq1P, hq2P⟩ :=
      I.flap_entry_exit_ports hF (Mhat.varphi a b hab hadj) (Mhat.varphi_isPath a b hab hadj)
        hE_noA (hnot_int_end a (Hhat.graph.adj_verts a b hadj).1)
        (hnot_int_end b (Hhat.graph.adj_verts a b hadj).2) ⟨x, hxE, hxI⟩
    exact I.flap_ports_four_false hF hab₁ hqne haP1 hbP1 hq1P hq2P
      (fun h => hnoG0 q₁ hq1E (h ▸ ha1)) (fun h => hnoG0 q₂ hq2E (h ▸ ha1))
      (fun h => hnoG0 q₁ hq1E (h ▸ hb1)) (fun h => hnoG0 q₂ hq2E (h ▸ hb1))

/-! ## Edge sewing on `Hhat` and `Hstar` -/

private lemma sew_hat_edge (I : FlpszInstance) {q lam η s ℓ : ℕ}
    (W : Workspace I.D.plane (2 * q)) (hℓ1 : 1 ≤ ℓ) (hℓ_hi : ℓ < q)
    {H : RootedGraph} (hH : H.graph.edgePairs.card + H.graph.isolatedVerts.card ≤ I.δ_star)
    (M₂ : RootedTopoMinor H I.G) (hunt : I.IsWitnessUntangled W ℓ η M₂)
    (P_min : I.PartialSolution W (s * lam - 1) η)
    (τ : ℕ → ℕ)
    (hτ_adj : ∀ u ∈ (I.restrictPartial W hℓ1 hℓ_hi hH M₂ hunt).H'.graph.verts,
      ∀ v ∈ (I.restrictPartial W hℓ1 hℓ_hi hH M₂ hunt).H'.graph.verts,
      (I.restrictPartial W hℓ1 hℓ_hi hH M₂ hunt).H'.graph.adj.Adj u v ↔ P_min.H'.graph.adj.Adj (τ u) (τ v))
    (phi_hat : ℕ → ℕ)
    (hphi_in : ∀ v ∈ (I.restrictPartial W hℓ1 hℓ_hi hH M₂ hunt).H'.graph.verts, phi_hat v = P_min.M_phys.phi (τ v))
    (hphi_out : ∀ v, v ∉ (I.restrictPartial W hℓ1 hℓ_hi hH M₂ hunt).H'.graph.verts →
      phi_hat v = (I.extendWitness W M₂ hunt.1).phi v)
    (hV'_eq : (I.restrictPartial W hℓ1 hℓ_hi hH M₂ hunt).H'.graph.verts =
      (I.extendGraph W ℓ M₂).graph.verts.filter fun v =>
        (I.extendWitness W M₂ hunt.1).phi v ∈ I.diskExtVerts W ℓ)
    (hT_in_prev : ∀ v ∈ (I.restrictPartial W hℓ1 hℓ_hi hH M₂ hunt).T_set,
      (I.extendWitness W M₂ hunt.1).phi v = (I.apexWitness M₂).phi v ∧
      (I.extendWitness W M₂ hunt.1).phi v ∈ I.diskExtVerts W (ℓ - 1))
    (hapex_adj : ∀ {a b : ℕ}, a < b → (I.extendGraph W ℓ M₂).graph.adj.Adj a b →
      ((I.extendWitness W M₂ hunt.1).phi a ∈ I.A ∨ (I.extendWitness W M₂ hunt.1).phi b ∈ I.A) →
      I.G.graph.adj.Adj (phi_hat a) (phi_hat b))
    (pWalk : ∀ v, v ∈ (I.restrictPartial W hℓ1 hℓ_hi hH M₂ hunt).C_set →
      I.G.graph.adj.Walk (P_min.M_phys.phi (τ v)) ((I.extendWitness W M₂ hunt.1).phi v))
    (a b : ℕ) (hab : a < b) (hadj : (I.extendGraph W ℓ M₂).graph.adj.Adj a b) :
    let P := I.restrictPartial W hℓ1 hℓ_hi hH M₂ hunt
    let Mhat := I.extendWitness W M₂ hunt.1
    ∃ W_new : I.G.graph.adj.Walk (phi_hat a) (phi_hat b),
      W_new.IsPath ∧
      ((P.H'.graph.adj.Adj a b ∧
        ((∃ (h : τ a < τ b) (ha' : P_min.H'.graph.adj.Adj (τ a) (τ b)),
          W_new.support = (P_min.M_G.varphi (τ a) (τ b) h ha').support ∧
          W_new.edges = (P_min.M_G.varphi (τ a) (τ b) h ha').edges) ∨
         (∃ (h : τ b < τ a) (ha' : P_min.H'.graph.adj.Adj (τ b) (τ a)),
          W_new.support = (P_min.M_G.varphi (τ b) (τ a) h ha').reverse.support ∧
          W_new.edges = (P_min.M_G.varphi (τ b) (τ a) h ha').reverse.edges))) ∨
       ((Mhat.phi a ∈ I.A ∨ Mhat.phi b ∈ I.A) ∧ W_new.length = 1 ∧ W_new.support = [phi_hat a, phi_hat b]) ∨
       (¬ P.H'.graph.adj.Adj a b ∧ SewOutEdge I W ℓ Mhat a b hab hadj ∧
        (∀ x ∈ W_new.support,
          x ∈ (Mhat.varphi a b hab hadj).support ∨
          (∃ ha : a ∈ P.C_set, x ∈ (pWalk a ha).support) ∨
          (∃ hb : b ∈ P.C_set, x ∈ (pWalk b hb).support)) ∧
        (∀ e ∈ W_new.edges,
          e ∈ (Mhat.varphi a b hab hadj).edges ∨
          (∃ ha : a ∈ P.C_set, e ∈ (pWalk a ha).edges) ∨
          (∃ hb : b ∈ P.C_set, e ∈ (pWalk b hb).edges)))) := by
  classical
  let P := I.restrictPartial W hℓ1 hℓ_hi hH M₂ hunt
  have hP_spec := I.restrictPartial_spec W hℓ1 hℓ_hi hH M₂ hunt
  let Hhat := I.extendGraph W ℓ M₂
  let Mhat := I.extendWitness W M₂ hunt.1
  by_cases hadjP : P.H'.graph.adj.Adj a b
  · have ha' : a ∈ P.H'.graph.verts := (P.H'.graph.adj_verts a b hadjP).1
    have hb' : b ∈ P.H'.graph.verts := (P.H'.graph.adj_verts a b hadjP).2
    have hadjMin : P_min.H'.graph.adj.Adj (τ a) (τ b) := (hτ_adj a ha' b hb').mp hadjP
    rcases lt_or_gt_of_ne (P_min.H'.graph.adj.ne_of_adj hadjMin) with hlt | hgt
    · let w0 := (P_min.M_G.varphi (τ a) (τ b) hlt hadjMin).copy (hphi_in a ha').symm (hphi_in b hb').symm
      refine ⟨w0, by
        rw [SimpleGraph.Walk.isPath_def, show w0.support = _ from SimpleGraph.Walk.support_copy _ _ _]
        exact (P_min.M_G.varphi_isPath _ _ hlt hadjMin).support_nodup,
        Or.inl ⟨hadjP, Or.inl ⟨hlt, hadjMin, SimpleGraph.Walk.support_copy _ _ _, SimpleGraph.Walk.edges_copy _ _ _⟩⟩⟩
    · let w0 := (P_min.M_G.varphi (τ b) (τ a) hgt hadjMin.symm).reverse.copy (hphi_in a ha').symm (hphi_in b hb').symm
      refine ⟨w0, by
        rw [SimpleGraph.Walk.isPath_def, show w0.support = _ from SimpleGraph.Walk.support_copy _ _ _]
        exact (P_min.M_G.varphi_isPath _ _ hgt hadjMin.symm).reverse.support_nodup,
        Or.inl ⟨hadjP, Or.inr ⟨hgt, hadjMin.symm, SimpleGraph.Walk.support_copy _ _ _, SimpleGraph.Walk.edges_copy _ _ _⟩⟩⟩
  · obtain hIn | hAp | hOut := I.extendWitness_edge_dichotomy W hℓ1 hℓ_hi M₂ hunt hab hadj
    · exfalso
      have ha' : a ∈ P.H'.graph.verts := by rw [hV'_eq]; exact Finset.mem_filter.mpr ⟨(Hhat.graph.adj_verts a b hadj).1, hIn.1⟩
      have hb' : b ∈ P.H'.graph.verts := by rw [hV'_eq]; exact Finset.mem_filter.mpr ⟨(Hhat.graph.adj_verts a b hadj).2, hIn.2.1⟩
      exact hadjP (by rw [hP_spec.2.1]; exact ⟨by rwa [← hV'_eq], by rwa [← hV'_eq], hadj, Or.inl ⟨hab, hIn.2.2.1⟩⟩)
    · have hadjG := hapex_adj hab hadj hAp.1
      have hne : phi_hat a ≠ phi_hat b := I.G.graph.adj.ne_of_adj hadjG
      exact ⟨.cons hadjG .nil, by rw [SimpleGraph.Walk.isPath_def]; simp [hne], Or.inr (Or.inl ⟨hAp.1, rfl, rfl⟩)⟩
    · have hmem_C : ∀ {v : ℕ}, v ∈ P.H'.graph.verts → Mhat.phi v ∈ (Mhat.varphi a b hab hadj).support → v ∈ P.C_set := by
        intro v hv' hmv; by_contra hnotC
        have hvT : v ∈ P.T_set := Finset.mem_inter.mpr ⟨hv', by
          by_contra hnotH; exact hnotC (Finset.mem_sdiff.mpr ⟨hv', hnotH⟩)⟩
        exact hOut.2.2.1 _ hmv (hT_in_prev v hvT).2
      have hpref : ∃ pre : I.G.graph.adj.Walk (phi_hat a) (Mhat.phi a),
          (∀ x ∈ pre.support, x = Mhat.phi a ∨ ∃ ha : a ∈ P.C_set, x ∈ (pWalk a ha).support) ∧
          (∀ e ∈ pre.edges, ∃ ha : a ∈ P.C_set, e ∈ (pWalk a ha).edges) := by
        by_cases ha' : a ∈ P.H'.graph.verts
        · have haC := hmem_C ha' (Mhat.varphi a b hab hadj).start_mem_support
          exact ⟨(pWalk a haC).copy (hphi_in a ha').symm rfl,
            fun x hx => Or.inr ⟨haC, by rwa [SimpleGraph.Walk.support_copy] at hx⟩,
            fun e he => ⟨haC, by rwa [SimpleGraph.Walk.edges_copy] at he⟩⟩
        · exact ⟨SimpleGraph.Walk.nil.copy (hphi_out a ha').symm rfl,
            fun x hx => Or.inl (by rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_nil, List.mem_singleton] at hx; exact hx),
            fun e he => by rw [SimpleGraph.Walk.edges_copy] at he; simp at he⟩
      have hsuff : ∃ suf : I.G.graph.adj.Walk (Mhat.phi b) (phi_hat b),
          (∀ x ∈ suf.support, x = Mhat.phi b ∨ ∃ hb : b ∈ P.C_set, x ∈ (pWalk b hb).support) ∧
          (∀ e ∈ suf.edges, ∃ hb : b ∈ P.C_set, e ∈ (pWalk b hb).edges) := by
        by_cases hb' : b ∈ P.H'.graph.verts
        · have hbC := hmem_C hb' (Mhat.varphi a b hab hadj).end_mem_support
          exact ⟨(pWalk b hbC).reverse.copy rfl (hphi_in b hb').symm,
            fun x hx => Or.inr ⟨hbC, by rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse, List.mem_reverse] at hx; exact hx⟩,
            fun e he => ⟨hbC, by rw [SimpleGraph.Walk.edges_copy, SimpleGraph.Walk.edges_reverse, List.mem_reverse] at he; exact he⟩⟩
        · exact ⟨SimpleGraph.Walk.nil.copy rfl (hphi_out b hb').symm,
            fun x hx => Or.inl (by rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_nil, List.mem_singleton] at hx; exact hx),
            fun e he => by rw [SimpleGraph.Walk.edges_copy] at he; simp at he⟩
      obtain ⟨pre, hpre_v, hpre_e⟩ := hpref
      obtain ⟨suf, hsuf_v, hsuf_e⟩ := hsuff
      let raw := (pre.append (Mhat.varphi a b hab hadj)).append suf
      refine ⟨raw.toPath.1, raw.toPath.2, Or.inr (Or.inr ⟨hadjP, hOut, ?_, ?_⟩)⟩
      · intro x hx
        have hx' := SimpleGraph.Walk.support_toPath_subset_support raw hx
        dsimp only [raw] at hx'; rw [SimpleGraph.Walk.support_append, List.mem_append] at hx'
        rcases hx' with h1 | h2
        · rw [SimpleGraph.Walk.support_append, List.mem_append] at h1
          rcases h1 with h1a | h1b
          · rcases hpre_v x h1a with rfl | hP
            · exact Or.inl (Mhat.varphi a b hab hadj).start_mem_support
            · exact Or.inr (Or.inl hP)
          · exact Or.inl (List.mem_of_mem_tail h1b)
        · rcases hsuf_v x (List.mem_of_mem_tail h2) with rfl | hP
          · exact Or.inl (Mhat.varphi a b hab hadj).end_mem_support
          · exact Or.inr (Or.inr hP)
      · intro e he
        have he' := SimpleGraph.Walk.edges_toPath_subset_edges raw he
        dsimp only [raw] at he'; rw [SimpleGraph.Walk.edges_append, List.mem_append] at he'
        rcases he' with h1 | h2
        · rw [SimpleGraph.Walk.edges_append, List.mem_append] at h1
          rcases h1 with h1a | h1b
          · exact Or.inr (Or.inl (hpre_e e h1a))
          · exact Or.inl h1b
        · exact Or.inr (Or.inr (hsuf_e e h2))

private lemma sew_star_edge (I : FlpszInstance) {q lam η s ℓ : ℕ}
    (W : Workspace I.D.plane (2 * q)) (hℓ1 : 1 ≤ ℓ) (hℓ_hi : ℓ < q)
    {H : RootedGraph} (hH : H.graph.edgePairs.card + H.graph.isolatedVerts.card ≤ I.δ_star)
    (M₂ : RootedTopoMinor H I.G) (hunt : I.IsWitnessUntangled W ℓ η M₂)
    (P_min : I.PartialSolution W (s * lam - 1) η)
    (τ : ℕ → ℕ) (phi_hat : ℕ → ℕ)
    (hlt_base : ∀ v ∈ (I.apexGraph M₂).graph.verts, v < subBase (I.apexGraph M₂))
    (hMhat_phi_S : ∀ v ∈ (I.apexGraph M₂).graph.verts,
      (I.extendWitness W M₂ hunt.1).phi v = (I.apexWitness M₂).phi v)
    (hapex_adj : ∀ {a b : ℕ}, a < b → (I.extendGraph W ℓ M₂).graph.adj.Adj a b →
      ((I.extendWitness W M₂ hunt.1).phi a ∈ I.A ∨ (I.extendWitness W M₂ hunt.1).phi b ∈ I.A) →
      I.G.graph.adj.Adj (phi_hat a) (phi_hat b))
    (pWalk : ∀ v, v ∈ (I.restrictPartial W hℓ1 hℓ_hi hH M₂ hunt).C_set →
      I.G.graph.adj.Walk (P_min.M_phys.phi (τ v)) ((I.extendWitness W M₂ hunt.1).phi v))
    (hsew_edge : ∀ (a b : ℕ) (hab : a < b) (hadj : (I.extendGraph W ℓ M₂).graph.adj.Adj a b),
      let P := I.restrictPartial W hℓ1 hℓ_hi hH M₂ hunt
      let Mhat := I.extendWitness W M₂ hunt.1
      ∃ W_new : I.G.graph.adj.Walk (phi_hat a) (phi_hat b),
        W_new.IsPath ∧
        ((P.H'.graph.adj.Adj a b ∧
          ((∃ (h : τ a < τ b) (ha' : P_min.H'.graph.adj.Adj (τ a) (τ b)),
            W_new.support = (P_min.M_G.varphi (τ a) (τ b) h ha').support ∧
            W_new.edges = (P_min.M_G.varphi (τ a) (τ b) h ha').edges) ∨
           (∃ (h : τ b < τ a) (ha' : P_min.H'.graph.adj.Adj (τ b) (τ a)),
            W_new.support = (P_min.M_G.varphi (τ b) (τ a) h ha').reverse.support ∧
            W_new.edges = (P_min.M_G.varphi (τ b) (τ a) h ha').reverse.edges))) ∨
         ((Mhat.phi a ∈ I.A ∨ Mhat.phi b ∈ I.A) ∧ W_new.length = 1 ∧ W_new.support = [phi_hat a, phi_hat b]) ∨
         (¬ P.H'.graph.adj.Adj a b ∧ SewOutEdge I W ℓ Mhat a b hab hadj ∧
          (∀ x ∈ W_new.support,
            x ∈ (Mhat.varphi a b hab hadj).support ∨
            (∃ ha : a ∈ P.C_set, x ∈ (pWalk a ha).support) ∨
            (∃ hb : b ∈ P.C_set, x ∈ (pWalk b hb).support)) ∧
          (∀ e ∈ W_new.edges,
            e ∈ (Mhat.varphi a b hab hadj).edges ∨
            (∃ ha : a ∈ P.C_set, e ∈ (pWalk a ha).edges) ∨
            (∃ hb : b ∈ P.C_set, e ∈ (pWalk b hb).edges)))))
    (us vs : ℕ) (hus : us < vs) (has : (I.apexGraph M₂).graph.adj.Adj us vs) :
    let P := I.restrictPartial W hℓ1 hℓ_hi hH M₂ hunt
    let Mstar := I.apexWitness M₂
    let Mhat := I.extendWitness W M₂ hunt.1
    let w := Mstar.varphi us vs hus has
    ∃ W_s : I.G.graph.adj.Walk (phi_hat us) (phi_hat vs),
      W_s.IsPath ∧
      (((Mstar.phi us ∈ I.A ∨ Mstar.phi vs ∈ I.A) ∧ W_s.length = 1 ∧ W_s.support = [phi_hat us, phi_hat vs]) ∨
       (Mstar.phi us ∉ I.A ∧ Mstar.phi vs ∉ I.A ∧
        (∀ x ∈ W_s.support, SewStarVertOk I W P P_min τ (Hstar := I.apexGraph M₂) Mhat pWalk (I.extCutSet W ℓ M₂) us vs w.support x) ∧
        (∀ e ∈ W_s.edges, SewStarEdgeOk I W P P_min τ Mhat pWalk w.edges e))) := by
  classical
  let P := I.restrictPartial W hℓ1 hℓ_hi hH M₂ hunt
  have hP_spec := I.restrictPartial_spec W hℓ1 hℓ_hi hH M₂ hunt
  let Hstar := I.apexGraph M₂
  let Mstar := I.apexWitness M₂
  let Hhat := I.extendGraph W ℓ M₂
  let Mhat := I.extendWitness W M₂ hunt.1
  let K := I.extCutSet W ℓ M₂
  let w := Mstar.varphi us vs hus has
  let c := walkCutIdxs w K
  have hne_phi : Mstar.phi us ≠ Mstar.phi vs := fun h => by
    have := Mstar.phi_inj _ (Hstar.graph.adj_verts _ _ has).1 _ (Hstar.graph.adj_verts _ _ has).2 h; omega
  have hc2 : 2 ≤ c.length := walkCutIdxs_length_ge_two w K hne_phi
  have h0_eq : c[0]'(by omega) = 0 := walkCutIdxs_getElem_zero w K hne_phi
  have hL_eq : c[c.length - 1]'(by omega) = w.length := walkCutIdxs_getElem_last w K hne_phi
  have hpw : ∀ (i j : ℕ) (hi : i < c.length) (hj : j < c.length), i < j → c[i]'hi < c[j]'hj :=
    List.pairwise_iff_getElem.mp (walkCutIdxs_pairwise w K)
  have hcut_mem : ∀ (j : ℕ) (hj : j < c.length),
      c[j]'hj ≤ w.length ∧
      (j = 0 → subVertOf us vs (subBase Hstar) w (c[j]'hj) = us) ∧
      (j = c.length - 1 → subVertOf us vs (subBase Hstar) w (c[j]'hj) = vs) ∧
      (0 < j → j < c.length - 1 →
        let z := w.support[c[j]'hj]'(by
          have hle := ((mem_walkCutIdxs_iff w K (c[j]'hj)).mp (List.getElem_mem hj)).1
          rw [SimpleGraph.Walk.length_support]; omega)
        z ∈ K ∧ subVertOf us vs (subBase Hstar) w (c[j]'hj) = subBase Hstar + z ∧
        z ∈ w.support.tail.dropLast) := by
    intro j hj
    have hmem_c := (mem_walkCutIdxs_iff w K (c[j]'hj)).mp (List.getElem_mem hj)
    refine ⟨hmem_c.1, fun hj0 => ?_, fun hjL => ?_, fun hjpos hjlt => ?_⟩
    · subst hj0; rw [h0_eq]; unfold subVertOf; simp
    · subst hjL; rw [hL_eq]; unfold subVertOf
      have hpos : w.length ≠ 0 := fun h0 => by
        have := SimpleGraph.Walk.getVert_zero w; have hL := SimpleGraph.Walk.getVert_length w
        rw [h0] at hL; exact hne_phi (this.symm.trans hL)
      simp [hpos]
    · have hgt0 : 0 < c[j]'hj := by rw [← h0_eq]; exact hpw 0 j (by omega) hj hjpos
      have hltL : c[j]'hj < w.length := by rw [← hL_eq]; exact hpw j (c.length - 1) hj (by omega) hjlt
      have hlen_w := SimpleGraph.Walk.length_support w
      have hzK : w.support[c[j]'hj]'(by omega) ∈ K := by
        rcases hmem_c.2 with h0 | hL | ⟨_, hz⟩
        · omega
        · omega
        · exact hz
      have hsubv : subVertOf us vs (subBase Hstar) w (c[j]'hj) = subBase Hstar + w.support[c[j]'hj]'(by omega) := by
        unfold subVertOf
        rw [ite_eq_right_iff.mpr (fun h => by omega), ite_eq_right_iff.mpr (fun h => by omega),
          dite_eq_left_of_eq_true (eq_true (by omega : c[j]'hj < w.support.length))]
      have hint : w.support[c[j]'hj]'(by omega) ∈ w.support.tail.dropLast := by
        rw [List.mem_iff_getElem]
        refine ⟨c[j]'hj - 1, by simp [List.length_dropLast, List.length_tail, hlen_w]; omega, ?_⟩
        rw [List.getElem_dropLast, List.getElem_tail]; congr 1; omega
      exact ⟨hzK, hsubv, hint⟩
  by_cases hA_usvs : Mstar.phi us ∈ I.A ∨ Mstar.phi vs ∈ I.A
  · obtain ⟨hlen1, _⟩ := I.apexWitness_apex_edge_len_one M₂ hus has hA_usvs
    change w.length = 1 at hlen1
    have hc_eq2 : c.length = 2 := by
      have hle : c.length ≤ 2 := by
        unfold c walkCutIdxs
        calc ((List.range (w.length + 1)).filter _).length ≤ (List.range (w.length + 1)).length := List.length_filter_le _ _
          _ = 2 := by rw [List.length_range, hlen1]
      omega
    have hadj_Hhat : Hhat.graph.adj.Adj us vs :=
      ⟨us, vs, hus, has, 0, by change 0 + 1 < c.length; omega,
        Or.inl ⟨((hcut_mem 0 (by omega)).2.1 rfl).symm, ((hcut_mem 1 (by omega)).2.2.1 (by omega)).symm⟩⟩
    have hadjG := hapex_adj hus hadj_Hhat (by rwa [hMhat_phi_S us (Hstar.graph.adj_verts _ _ has).1, hMhat_phi_S vs (Hstar.graph.adj_verts _ _ has).2])
    exact ⟨.cons hadjG .nil, by rw [SimpleGraph.Walk.isPath_def]; simp [I.G.graph.adj.ne_of_adj hadjG],
      Or.inl ⟨hA_usvs, rfl, rfl⟩⟩
  · push Not at hA_usvs
    have hnoA_w := I.apexWitness_nonA_edge_avoid_A M₂ hus has hA_usvs.1 hA_usvs.2
    have hstep_walk : ∀ (j : ℕ) (hj : j + 1 < c.length),
        let v₁ := subVertOf us vs (subBase Hstar) w (c[j]'(Nat.lt_of_succ_lt hj))
        let v₂ := subVertOf us vs (subBase Hstar) w (c[j + 1]'hj)
        ∃ sw : I.G.graph.adj.Walk (phi_hat v₁) (phi_hat v₂),
          (∀ x ∈ sw.support, SewStarVertOk I W P P_min τ (Hstar := Hstar) Mhat pWalk K us vs w.support x) ∧
          (∀ e ∈ sw.edges, SewStarEdgeOk I W P P_min τ Mhat pWalk w.edges e) := by
      intro j hj
      set v₁ := subVertOf us vs (subBase Hstar) w (c[j]'(Nat.lt_of_succ_lt hj))
      set v₂ := subVertOf us vs (subBase Hstar) w (c[j + 1]'hj)
      have ha_step : Hhat.graph.adj.Adj v₁ v₂ := ⟨us, vs, hus, has, j, hj, Or.inl ⟨rfl, rfl⟩⟩
      have hne12 := Hhat.graph.adj.ne_of_adj ha_step
      have hv_cls : ∀ (idx : ℕ) (hidx : idx < c.length),
          SewSubMem K (subBase Hstar) us vs w.support (subVertOf us vs (subBase Hstar) w (c[idx]'hidx)) := by
        intro idx hidx
        by_cases h0 : idx = 0
        · exact Or.inl ((hcut_mem idx hidx).2.1 h0)
        · by_cases hL : idx = c.length - 1
          · exact Or.inr (Or.inl ((hcut_mem idx hidx).2.2.1 hL))
          · exact Or.inr (Or.inr ⟨_, (hcut_mem idx hidx).2.2.2 (by omega) (by omega)⟩)
      have hv1_cls := hv_cls j (Nat.lt_of_succ_lt hj)
      have hv2_cls := hv_cls (j + 1) hj
      have hdir_sew : ∀ (a b : ℕ) (hab : a < b) (haH : Hhat.graph.adj.Adj a b),
          SewSubMem K (subBase Hstar) us vs w.support a → SewSubMem K (subBase Hstar) us vs w.support b →
          (∀ x ∈ (Mhat.varphi a b hab haH).support, x ∈ w.support) →
          (∀ e ∈ (Mhat.varphi a b hab haH).edges, e ∈ w.edges) →
          let sw := (hsew_edge a b hab haH).choose
          (∀ x ∈ sw.support, SewStarVertOk I W P P_min τ (Hstar := Hstar) Mhat pWalk K us vs w.support x) ∧
          (∀ e ∈ sw.edges, SewStarEdgeOk I W P P_min τ Mhat pWalk w.edges e) := by
        intro a b hab haH ha_c hb_c hsub_v hsub_e
        rcases (hsew_edge a b hab haH).choose_spec.2 with ⟨haP, hdir⟩ | ⟨hAp, _, _⟩ | ⟨_, hout, hsupp, hedges⟩
        · refine ⟨fun x hx => ?_, fun e he => ?_⟩
          · unfold SewStarVertOk; left; refine ⟨a, b, hab, haP, ha_c, hb_c, ?_⟩
            rcases hdir with ⟨hlt, ha', hws, _⟩ | ⟨hgt, ha', hws, _⟩
            · rw [hws] at hx; exact Or.inl ⟨hlt, ha', hx⟩
            · rw [hws, SimpleGraph.Walk.support_reverse, List.mem_reverse] at hx; exact Or.inr ⟨hgt, ha', hx⟩
          · unfold SewStarEdgeOk; left
            rcases hdir with ⟨hlt, ha', _, hwe⟩ | ⟨hgt, ha', _, hwe⟩
            · rw [hwe] at he; exact ⟨τ a, τ b, hlt, ha', he⟩
            · rw [hwe, SimpleGraph.Walk.edges_reverse, List.mem_reverse] at he; exact ⟨τ b, τ a, hgt, ha', he⟩
        · exfalso
          rcases hAp with hA | hA
          · exact hnoA_w _ (hsub_v _ (Mhat.varphi a b hab haH).start_mem_support) hA
          · exact hnoA_w _ (hsub_v _ (Mhat.varphi a b hab haH).end_mem_support) hA
        · refine ⟨fun x hx => ?_, fun e he => ?_⟩
          · unfold SewStarVertOk
            rcases hsupp x hx with hOut | ⟨haC, hPa⟩ | ⟨hbC, hPb⟩
            · exact Or.inr (Or.inr ⟨hsub_v x hOut, hout.2.2.1 x hOut, a, b, hab, haH, ha_c, hb_c, hout, hOut⟩)
            · rcases ha_c with rfl | rfl | ⟨z, hzK, haz, hzInt⟩
              · exact absurd (Hstar.graph.adj_verts _ _ has).1 (by have := (Finset.mem_sdiff.mp haC).2; rwa [hP_spec.1] at this)
              · exact absurd (Hstar.graph.adj_verts _ _ has).2 (by have := (Finset.mem_sdiff.mp haC).2; rwa [hP_spec.1] at this)
              · exact Or.inr (Or.inl ⟨a, haC, z, hzK, haz, hzInt, hPa⟩)
            · rcases hb_c with rfl | rfl | ⟨z, hzK, hbz, hzInt⟩
              · exact absurd (Hstar.graph.adj_verts _ _ has).1 (by have := (Finset.mem_sdiff.mp hbC).2; rwa [hP_spec.1] at this)
              · exact absurd (Hstar.graph.adj_verts _ _ has).2 (by have := (Finset.mem_sdiff.mp hbC).2; rwa [hP_spec.1] at this)
              · exact Or.inr (Or.inl ⟨b, hbC, z, hzK, hbz, hzInt, hPb⟩)
          · unfold SewStarEdgeOk
            rcases hedges e he with hOut | ⟨haC, hPa⟩ | ⟨hbC, hPb⟩
            · exact Or.inr (Or.inr (hsub_e e hOut))
            · exact Or.inr (Or.inl ⟨a, haC, hPa⟩)
            · exact Or.inr (Or.inl ⟨b, hbC, hPb⟩)
      have hMhat_sub_w : ∀ (a b : ℕ) (hab : a < b) (haH : Hhat.graph.adj.Adj a b),
          ((a = v₁ ∧ b = v₂) ∨ (a = v₂ ∧ b = v₁)) →
          (∀ x ∈ (Mhat.varphi a b hab haH).support, x ∈ w.support) ∧
          (∀ e ∈ (Mhat.varphi a b hab haH).edges, e ∈ w.edges) := by
        intro a b hab haH hpair_ab
        obtain ⟨u', v', hu', ha', r', hr', hpair', hPsub', _, _, hPedges', _⟩ :=
          subWitness_edge_spec Mstar (I.extCutSet_disj_term W M₂ hunt.1) (I.extCutSet_sub_real W M₂) hab haH
        have huv_eq : (u', v') = (us, vs) := by
          have ha_c : SewSubMem K (subBase Hstar) us vs w.support a := by
            rcases hpair_ab with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact hv1_cls; exact hv2_cls
          have hb_c : SewSubMem K (subBase Hstar) us vs w.support b := by
            rcases hpair_ab with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact hv2_cls; exact hv1_cls
          by_cases hsub_exists : (∃ z ∈ K, a = subBase Hstar + z ∧ z ∈ w.support.tail.dropLast) ∨
                                 (∃ z ∈ K, b = subBase Hstar + z ∧ z ∈ w.support.tail.dropLast)
          · have hget_int : ∀ {y z : ℕ}, y = subBase Hstar + z → z ∈ w.support.tail.dropLast →
                (y = subVertOf u' v' (subBase Hstar) (Mstar.varphi u' v' hu' ha') ((walkCutIdxs (Mstar.varphi u' v' hu' ha') K)[r']'(Nat.lt_of_succ_lt hr')) ∨
                 y = subVertOf u' v' (subBase Hstar) (Mstar.varphi u' v' hu' ha') ((walkCutIdxs (Mstar.varphi u' v' hu' ha') K)[r' + 1]'hr')) →
                (u', v') = (us, vs) := by
              intro y z hyz hzW hsuby
              have hu'lt : u' < subBase Hstar := hlt_base u' (Hstar.graph.adj_verts _ _ ha').1
              have hv'lt : v' < subBase Hstar := hlt_base v' (Hstar.graph.adj_verts _ _ ha').2
              have haux : ∀ idx' ∈ walkCutIdxs (Mstar.varphi u' v' hu' ha') K,
                  subBase Hstar + z = subVertOf u' v' (subBase Hstar) (Mstar.varphi u' v' hu' ha') idx' →
                  z ∈ (Mstar.varphi u' v' hu' ha').support.tail.dropLast := by
                intro idx' hmem_i h1
                have hle' := ((mem_walkCutIdxs_iff (Mstar.varphi u' v' hu' ha') K idx').mp hmem_i).1
                have hlen' := SimpleGraph.Walk.length_support (Mstar.varphi u' v' hu' ha')
                unfold subVertOf at h1
                by_cases h0' : idx' = 0
                · rw [ite_eq_left_iff.mpr (fun h => absurd h0' h)] at h1; omega
                · rw [ite_eq_right_iff.mpr (fun h => absurd h h0')] at h1
                  by_cases hL' : idx' = (Mstar.varphi u' v' hu' ha').length
                  · rw [ite_eq_left_iff.mpr (fun h => absurd hL' h)] at h1; omega
                  · rw [ite_eq_right_iff.mpr (fun h => absurd h hL')] at h1
                    have hlt_s' : idx' < (Mstar.varphi u' v' hu' ha').support.length := by omega
                    rw [dite_eq_left_of_eq_true (eq_true hlt_s')] at h1
                    have hzeq : (Mstar.varphi u' v' hu' ha').support[idx']'hlt_s' = z := by omega
                    rw [← hzeq, List.mem_iff_getElem]
                    refine ⟨idx' - 1, by simp [List.length_dropLast, List.length_tail, hlen']; omega, ?_⟩
                    rw [List.getElem_dropLast, List.getElem_tail]; congr 1; omega
              have hz_in_p' : z ∈ (Mstar.varphi u' v' hu' ha').support.tail.dropLast := by
                rcases hsuby with h1 | h1 <;> exact haux _ (List.getElem_mem _) (hyz ▸ h1)
              by_contra hne; exact Mstar.intern_disjoint u' v' hu' ha' us vs hus has hne z hz_in_p' hzW
            rcases hsub_exists with ⟨z, _, haz, hzW⟩ | ⟨z, _, hbz, hzW⟩
            · exact hget_int haz hzW (by rcases hpair' with ⟨h1, _⟩ | ⟨h1, _⟩; exact Or.inl h1; exact Or.inr h1)
            · exact hget_int hbz hzW (by rcases hpair' with ⟨_, h2⟩ | ⟨_, h2⟩; exact Or.inr h2; exact Or.inl h2)
          · push Not at hsub_exists
            have ha_uv : a = us ∨ a = vs := by
              rcases ha_c with h | h | ⟨z, hzK, haz, hzW⟩
              · exact Or.inl h
              · exact Or.inr h
              · exact absurd hzW (hsub_exists.1 z hzK haz)
            have hb_uv : b = us ∨ b = vs := by
              rcases hb_c with h | h | ⟨z, hzK, hbz, hzW⟩
              · exact Or.inl h
              · exact Or.inr h
              · exact absurd hzW (hsub_exists.2 z hzK hbz)
            have ha_lt : a < subBase Hstar := by
              rcases ha_uv with rfl | rfl <;> exact hlt_base _ (by first | exact (Hstar.graph.adj_verts _ _ has).1 | exact (Hstar.graph.adj_verts _ _ has).2)
            have hb_lt : b < subBase Hstar := by
              rcases hb_uv with rfl | rfl <;> exact hlt_base _ (by first | exact (Hstar.graph.adj_verts _ _ has).1 | exact (Hstar.graph.adj_verts _ _ has).2)
            have hsubv_orig : ∀ {y i : ℕ}, y < subBase Hstar → i ≤ (Mstar.varphi u' v' hu' ha').length →
                y = subVertOf u' v' (subBase Hstar) (Mstar.varphi u' v' hu' ha') i → y = u' ∨ y = v' := by
              intro y i hylt hi hy
              have hls := SimpleGraph.Walk.length_support (Mstar.varphi u' v' hu' ha')
              unfold subVertOf at hy; split_ifs at hy <;> [exact Or.inl hy; exact Or.inr hy; omega; omega]
            have hle1 := ((mem_walkCutIdxs_iff _ K _).mp (List.getElem_mem (Nat.lt_of_succ_lt hr'))).1
            have hle2 := ((mem_walkCutIdxs_iff _ K _).mp (List.getElem_mem hr')).1
            have ha_u'v' : a = u' ∨ a = v' := by
              rcases hpair' with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hsubv_orig ha_lt hle1 h1; exact hsubv_orig ha_lt hle2 h1]
            have hb_u'v' : b = u' ∨ b = v' := by
              rcases hpair' with ⟨_, h2⟩ | ⟨_, h2⟩ <;> [exact hsubv_orig hb_lt hle2 h2; exact hsubv_orig hb_lt hle1 h2]
            rcases ha_uv with h1 | h1 <;> rcases hb_uv with h2 | h2 <;>
              rcases ha_u'v' with h3 | h3 <;> rcases hb_u'v' with h4 | h4 <;>
              exact Prod.ext (by omega) (by omega)
        rcases Prod.mk.inj huv_eq with ⟨rfl, rfl⟩
        exact ⟨fun x hx => by obtain ⟨_, _, _, _, rfl⟩ := hPsub' x hx; exact List.getElem_mem _, hPedges'⟩
      rcases lt_or_gt_of_ne hne12 with hlt | hgt
      · obtain ⟨hv_ok, he_ok⟩ := hMhat_sub_w v₁ v₂ hlt ha_step (Or.inl ⟨rfl, rfl⟩)
        exact ⟨(hsew_edge v₁ v₂ hlt ha_step).choose,
          hdir_sew v₁ v₂ hlt ha_step hv1_cls hv2_cls hv_ok he_ok⟩
      · obtain ⟨hv_ok, he_ok⟩ := hMhat_sub_w v₂ v₁ hgt ha_step.symm (Or.inr ⟨rfl, rfl⟩)
        obtain ⟨hv_s, he_s⟩ := hdir_sew v₂ v₁ hgt ha_step.symm hv2_cls hv1_cls hv_ok he_ok
        refine ⟨(hsew_edge v₂ v₁ hgt ha_step.symm).choose.reverse, ?_, ?_⟩
        · intro x hx; rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hx; exact hv_s x hx
        · intro e he; rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at he; exact he_s e he
    have hchain : ∀ (k : ℕ) (hk : k < c.length),
        ∃ raw : I.G.graph.adj.Walk (phi_hat us) (phi_hat (subVertOf us vs (subBase Hstar) w (c[k]'hk))),
          (∀ x ∈ raw.support, SewStarVertOk I W P P_min τ (Hstar := Hstar) Mhat pWalk K us vs w.support x) ∧
          (∀ e ∈ raw.edges, SewStarEdgeOk I W P P_min τ Mhat pWalk w.edges e) := by
      intro k
      induction k with
      | zero =>
        intro hk
        have h1 : 1 < c.length := by omega
        obtain ⟨sw0, hv0, _⟩ := hstep_walk 0 h1
        have h0u := (hcut_mem 0 hk).2.1 rfl
        refine ⟨SimpleGraph.Walk.nil.copy rfl (congrArg phi_hat h0u.symm), fun x hx => ?_, fun e he => ?_⟩
        · rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
          subst hx
          have hstart_eq : phi_hat (subVertOf us vs (subBase Hstar) w (c[0]'(Nat.lt_of_succ_lt h1))) = phi_hat us :=
            congrArg phi_hat h0u
          rw [← hstart_eq]; exact hv0 _ sw0.start_mem_support
        · rw [SimpleGraph.Walk.edges_copy] at he; simp at he
      | succ k' ih =>
        intro hk
        obtain ⟨raw1, hv1, he1⟩ := ih (Nat.lt_of_succ_lt hk)
        obtain ⟨sw, hv2, he2⟩ := hstep_walk k' hk
        refine ⟨raw1.append sw, fun x hx => ?_, fun e he => ?_⟩
        · rw [SimpleGraph.Walk.support_append, List.mem_append] at hx
          rcases hx with h1 | h2
          · exact hv1 x h1
          · exact hv2 x (List.mem_of_mem_tail h2)
        · rw [SimpleGraph.Walk.edges_append, List.mem_append] at he
          rcases he with h1 | h2
          · exact he1 e h1
          · exact he2 e h2
    obtain ⟨raw, hv_raw, he_raw⟩ := hchain (c.length - 1) (by omega)
    have hvs_eq := (hcut_mem (c.length - 1) (by omega)).2.2.1 rfl
    let W_s := raw.toPath.1.copy rfl (congrArg phi_hat hvs_eq)
    refine ⟨W_s, by
      dsimp only [W_s]; rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy]
      exact raw.toPath.2.support_nodup,
      Or.inr ⟨hA_usvs.1, hA_usvs.2, fun x hx => ?_, fun e he => ?_⟩⟩
    · dsimp only [W_s] at hx; rw [SimpleGraph.Walk.support_copy] at hx
      exact hv_raw x (SimpleGraph.Walk.support_toPath_subset_support raw hx)
    · dsimp only [W_s] at he; rw [SimpleGraph.Walk.edges_copy] at he
      exact he_raw e (SimpleGraph.Walk.edges_toPath_subset_edges raw he)

private lemma sew_star_intern_disjoint (I : FlpszInstance) {q lam η s ℓ f : ℕ}
    (W : Workspace I.D.plane (2 * q)) (hℓstar_lt : s * lam - 1 + 1 < ℓ)
    {H : RootedGraph} (M₂ : RootedTopoMinor H I.G) (htf3 : I.IsWitnessTermFree W ℓ 3 M₂)
    {P : I.PartialSolution W ℓ η} {P_min : I.PartialSolution W (s * lam - 1) η}
    {hlen : P_min.cList.length = P.cList.length}
    (patch : I.PatchData (lam := lam) (f := f) W P_min P hlen)
    (hP_H : P.H = I.apexGraph M₂)
    (τ τ_inv : ℕ → ℕ)
    (hτ_maps : ∀ v ∈ P.H'.graph.verts, τ v ∈ P_min.H'.graph.verts ∧ τ_inv (τ v) = v)
    (phi_hat : ℕ → ℕ)
    (hphi_in : ∀ v ∈ P.H'.graph.verts, phi_hat v = P_min.M_phys.phi (τ v))
    (hphi_out : ∀ v, v ∉ P.H'.graph.verts → phi_hat v = (I.extendWitness W M₂ htf3).phi v)
    (hlt_base : ∀ v ∈ (I.apexGraph M₂).graph.verts, v < subBase (I.apexGraph M₂))
    (hMhat_phi_S : ∀ v ∈ (I.apexGraph M₂).graph.verts,
      (I.extendWitness W M₂ htf3).phi v = (I.apexWitness M₂).phi v)
    (hT_in_prev : ∀ v ∈ P.T_set,
      (I.extendWitness W M₂ htf3).phi v = (I.apexWitness M₂).phi v ∧
      (I.extendWitness W M₂ htf3).phi v ∈ I.diskExtVerts W (ℓ - 1))
    (kOf : ∀ v, v ∈ P.C_set → Fin P.cList.length)
    (hkOf_inj : ∀ {v₁ v₂} (h1 : v₁ ∈ P.C_set) (h2 : v₂ ∈ P.C_set), kOf v₁ h1 = kOf v₂ h2 → v₁ = v₂)
    (pWalk : ∀ v, v ∈ P.C_set → I.G.graph.adj.Walk (P_min.M_phys.phi (τ v)) ((I.extendWitness W M₂ htf3).phi v))
    (hpWalk_supp : ∀ {v} (hv : v ∈ P.C_set), (pWalk v hv).support = (patch.YG (kOf v hv)).support)
    (hpatch_disj_Pmin_edge : ∀ {v : ℕ} (hv : v ∈ P.C_set) {c d : ℕ} (hcd : c < d)
      (hadj : P_min.H'.graph.adj.Adj c d), τ v ≠ c → τ v ≠ d →
      ∀ x, x ∈ (pWalk v hv).support → x ∈ (P_min.M_G.varphi c d hcd hadj).support → False)
    (hpatch_disj_out_edge : ∀ {v : ℕ} (hv : v ∈ P.C_set) {a b : ℕ} (hab : a < b)
      (hadj : (I.extendGraph W ℓ M₂).graph.adj.Adj a b),
      SewOutEdge I W ℓ (I.extendWitness W M₂ htf3) a b hab hadj →
      v ≠ a → v ≠ b → ∀ x, x ∈ (pWalk v hv).support →
      x ∈ ((I.extendWitness W M₂ htf3).varphi a b hab hadj).support → False)
    {u₁ v₁ u₂ v₂ : ℕ} (h1 : u₁ < v₁) (ha1 : (I.apexGraph M₂).graph.adj.Adj u₁ v₁)
    (h2 : u₂ < v₂) (ha2 : (I.apexGraph M₂).graph.adj.Adj u₂ v₂) (hne : (u₁, v₁) ≠ (u₂, v₂))
    {x : ℕ} (hx1_u : x ≠ phi_hat u₁) (hx1_v : x ≠ phi_hat v₁)
    (hx2_u : x ≠ phi_hat u₂) (hx2_v : x ≠ phi_hat v₂)
    (h1_ok : SewStarVertOk I W P P_min τ (Hstar := I.apexGraph M₂) (I.extendWitness W M₂ htf3) pWalk
      (I.extCutSet W ℓ M₂) u₁ v₁ ((I.apexWitness M₂).varphi u₁ v₁ h1 ha1).support x)
    (h2_ok : SewStarVertOk I W P P_min τ (Hstar := I.apexGraph M₂) (I.extendWitness W M₂ htf3) pWalk
      (I.extCutSet W ℓ M₂) u₂ v₂ ((I.apexWitness M₂).varphi u₂ v₂ h2 ha2).support x) :
    False := by
  classical
  let Hstar := I.apexGraph M₂
  let Mstar := I.apexWitness M₂
  let K := I.extCutSet W ℓ M₂
  have hsub_disj : ∀ {uA vA uB vB : ℕ} (hA : uA < vA) (haA : Hstar.graph.adj.Adj uA vA)
      (hB : uB < vB) (haB : Hstar.graph.adj.Adj uB vB), (uA, vA) ≠ (uB, vB) →
      ∀ {v z : ℕ}, z ∈ K → v = subBase Hstar + z → z ∈ (Mstar.varphi uA vA hA haA).support.tail.dropLast →
      ∀ {y : ℕ}, SewSubMem K (subBase Hstar) uB vB (Mstar.varphi uB vB hB haB).support y → v ≠ y := by
    intro uA vA uB vB hA haA hB haB hneAB v z _ rfl hzA y hy heq
    rcases hy with rfl | rfl | ⟨z', _, hyz', hzB⟩
    · have : y < subBase Hstar := hlt_base _ (Hstar.graph.adj_verts _ _ haB).1; omega
    · have : y < subBase Hstar := hlt_base _ (Hstar.graph.adj_verts _ _ haB).2; omega
    · have hzz : z = z' := by omega
      exact Mstar.intern_disjoint uA vA hA haA uB vB hB haB hneAB z hzA (hzz ▸ hzB)
  have hout_intern : ∀ {u v : ℕ} (huv : u < v) (ha : Hstar.graph.adj.Adj u v),
      x ∈ (Mstar.varphi u v huv ha).support → x ∉ I.diskExtVerts W (ℓ - 1) →
      x ≠ phi_hat u → x ≠ phi_hat v → x ∈ (Mstar.varphi u v huv ha).support.tail.dropLast := by
    intro u v huv ha hxw hxPrev hnu hnv
    have hne_end : ∀ {y : ℕ}, y ∈ Hstar.graph.verts → x ≠ phi_hat y → x ≠ Mstar.phi y := by
      intro y hy hny heq
      by_cases hy' : y ∈ P.H'.graph.verts
      · have hyT : y ∈ P.T_set := Finset.mem_inter.mpr ⟨hy', hP_H.symm ▸ hy⟩
        exact hxPrev (heq.symm ▸ (hT_in_prev y hyT).1 ▸ (hT_in_prev y hyT).2)
      · exact hny (heq.trans ((hMhat_phi_S y hy).symm.trans (hphi_out y hy').symm))
    exact mem_intern_of_ne _ hxw (hne_end (Hstar.graph.adj_verts u v ha).1 hnu)
      (hne_end (Hstar.graph.adj_verts u v ha).2 hnv)
  have hτ_inj : ∀ a ∈ P.H'.graph.verts, ∀ b ∈ P.H'.graph.verts, τ a = τ b → a = b := fun a ha b hb heq => by
    have := congrArg τ_inv heq; rwa [(hτ_maps a ha).2, (hτ_maps b hb).2] at this
  have hsub_disj_12 := @hsub_disj u₁ v₁ u₂ v₂ h1 ha1 h2 ha2 hne
  have hsub_disj_21 := @hsub_disj u₂ v₂ u₁ v₁ h2 ha2 h1 ha1 hne.symm
  unfold SewStarVertOk at h1_ok h2_ok
  rcases h1_ok with ⟨a₁, b₁, hab₁, ha1P, ha1c, hb1c, hdir1⟩ | ⟨v₁', hv1C, z₁, hz1K, hv1z, hz1Int, hP1⟩ | ⟨hxw1, hx1Prev, a₁, b₁, hab₁, ha1H, ha1c, hb1c, hout1, hxM1⟩ <;>
    rcases h2_ok with ⟨a₂, b₂, hab₂, ha2P, ha2c, hb2c, hdir2⟩ | ⟨v₂', hv2C, z₂, hz2K, hv2z, hz2Int, hP2⟩ | ⟨hxw2, hx2Prev, a₂, b₂, hab₂, ha2H, ha2c, hb2c, hout2, hxM2⟩
  · have ha1' := (P.H'.graph.adj_verts a₁ b₁ ha1P).1; have hb1' := (P.H'.graph.adj_verts a₁ b₁ ha1P).2
    have ha2' := (P.H'.graph.adj_verts a₂ b₂ ha2P).1; have hb2' := (P.H'.graph.adj_verts a₂ b₂ ha2P).2
    have hab_ne : (a₁, b₁) ≠ (a₂, b₂) := fun heq => by
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      rcases ha1c with ha_u1 | ha_v1 | ⟨z, hzK, haz, hzInt⟩
      · rcases hb1c with hb_u1 | hb_v1 | ⟨z, hzK, hbz, hzInt⟩
        · omega
        · have hu1_lt := hlt_base u₁ (Hstar.graph.adj_verts _ _ ha1).1
          have hv1_lt := hlt_base v₁ (Hstar.graph.adj_verts _ _ ha1).2
          rcases ha2c with ha_u2 | ha_v2 | ⟨_, _, _, _⟩ <;> rcases hb2c with hb_u2 | hb_v2 | ⟨_, _, _, _⟩
          · exact hne (Prod.ext (ha_u1.symm.trans ha_u2) (by omega))
          · exact hne (Prod.ext (ha_u1.symm.trans ha_u2) (hb_v1.symm.trans hb_v2))
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
        · exact hsub_disj_12 hzK hbz hzInt hb2c rfl
      · rcases hb1c with _ | _ | ⟨z, hzK, hbz, hzInt⟩
        · omega
        · omega
        · exact hsub_disj_12 hzK hbz hzInt hb2c rfl
      · exact hsub_disj_12 hzK haz hzInt ha2c rfl
    have hnot_on_other : ∀ {y a b : ℕ}, y ∈ P.H'.graph.verts → a ∈ P.H'.graph.verts → b ∈ P.H'.graph.verts →
        y ≠ a → y ≠ b →
        ((∃ (hlt : τ a < τ b) (ha' : P_min.H'.graph.adj.Adj (τ a) (τ b)), x ∈ (P_min.M_G.varphi (τ a) (τ b) hlt ha').support) ∨
         (∃ (hgt : τ b < τ a) (ha' : P_min.H'.graph.adj.Adj (τ b) (τ a)), x ∈ (P_min.M_G.varphi (τ b) (τ a) hgt ha').support)) →
        x ≠ P_min.M_G.phi (τ y) := by
      intro y a b hy' ha' hb' hya hyb hdir heq
      have hne_a : P_min.M_G.phi (τ y) ≠ P_min.M_G.phi (τ a) := fun h =>
        hya (hτ_inj _ hy' _ ha' (P_min.M_phys.phi_inj _ (hτ_maps _ hy').1 _ (hτ_maps _ ha').1 h))
      have hne_b : P_min.M_G.phi (τ y) ≠ P_min.M_G.phi (τ b) := fun h =>
        hyb (hτ_inj _ hy' _ hb' (P_min.M_phys.phi_inj _ (hτ_maps _ hy').1 _ (hτ_maps _ hb').1 h))
      rcases hdir with ⟨hlt, ha', hxE⟩ | ⟨hgt, ha', hxE⟩
      · exact P_min.M_G.intern_avoid_branch _ _ hlt ha' (τ y) (hτ_maps _ hy').1 (mem_intern_of_ne _ (heq ▸ hxE) hne_a hne_b)
      · exact P_min.M_G.intern_avoid_branch _ _ hgt ha' (τ y) (hτ_maps _ hy').1 (mem_intern_of_ne _ (heq ▸ hxE) hne_b hne_a)
    have hne1 : ∀ {y : ℕ}, y ∈ P.H'.graph.verts → SewSubMem K (subBase Hstar) u₁ v₁ (Mstar.varphi u₁ v₁ h1 ha1).support y →
        x ≠ P_min.M_G.phi (τ y) := fun {y} hy' hyc => by
      rcases hyc with rfl | rfl | ⟨z, hzK, hyz, hzInt⟩
      · exact fun heq => hx1_u (heq.trans (hphi_in _ hy').symm)
      · exact fun heq => hx1_v (heq.trans (hphi_in _ hy').symm)
      · exact hnot_on_other hy' ha2' hb2' (hsub_disj_12 hzK hyz hzInt ha2c) (hsub_disj_12 hzK hyz hzInt hb2c) hdir2
    have hne2 : ∀ {y : ℕ}, y ∈ P.H'.graph.verts → SewSubMem K (subBase Hstar) u₂ v₂ (Mstar.varphi u₂ v₂ h2 ha2).support y →
        x ≠ P_min.M_G.phi (τ y) := fun {y} hy' hyc => by
      rcases hyc with rfl | rfl | ⟨z, hzK, hyz, hzInt⟩
      · exact fun heq => hx2_u (heq.trans (hphi_in _ hy').symm)
      · exact fun heq => hx2_v (heq.trans (hphi_in _ hy').symm)
      · exact hnot_on_other hy' ha1' hb1' (hsub_disj_21 hzK hyz hzInt ha1c) (hsub_disj_21 hzK hyz hzInt hb1c) hdir1
    have hne_a1 := hne1 ha1' ha1c; have hne_b1 := hne1 hb1' hb1c
    have hne_a2 := hne2 ha2' ha2c; have hne_b2 := hne2 hb2' hb2c
    rcases hdir1 with ⟨hlt1, hadj1', hx1E⟩ | ⟨hgt1, hadj1', hx1E⟩ <;>
      rcases hdir2 with ⟨hlt2, hadj2', hx2E⟩ | ⟨hgt2, hadj2', hx2E⟩
    · refine P_min.M_G.intern_disjoint _ _ hlt1 hadj1' _ _ hlt2 hadj2' (fun heq => hab_ne (Prod.ext
        (hτ_inj a₁ ha1' a₂ ha2' (Prod.mk.inj heq).1) (hτ_inj b₁ hb1' b₂ hb2' (Prod.mk.inj heq).2))) x
        (mem_intern_of_ne _ hx1E hne_a1 hne_b1) (mem_intern_of_ne _ hx2E hne_a2 hne_b2)
    · refine P_min.M_G.intern_disjoint _ _ hlt1 hadj1' _ _ hgt2 hadj2' (fun heq => by
        have := hτ_inj a₁ ha1' b₂ hb2' (Prod.mk.inj heq).1; have := hτ_inj b₁ hb1' a₂ ha2' (Prod.mk.inj heq).2; omega) x
        (mem_intern_of_ne _ hx1E hne_a1 hne_b1) (mem_intern_of_ne _ hx2E hne_b2 hne_a2)
    · refine P_min.M_G.intern_disjoint _ _ hgt1 hadj1' _ _ hlt2 hadj2' (fun heq => by
        have := hτ_inj b₁ hb1' a₂ ha2' (Prod.mk.inj heq).1; have := hτ_inj a₁ ha1' b₂ hb2' (Prod.mk.inj heq).2; omega) x
        (mem_intern_of_ne _ hx1E hne_b1 hne_a1) (mem_intern_of_ne _ hx2E hne_a2 hne_b2)
    · refine P_min.M_G.intern_disjoint _ _ hgt1 hadj1' _ _ hgt2 hadj2' (fun heq => hab_ne (Prod.ext
        (hτ_inj a₁ ha1' a₂ ha2' (Prod.mk.inj heq).2) (hτ_inj b₁ hb1' b₂ hb2' (Prod.mk.inj heq).1))) x
        (mem_intern_of_ne _ hx1E hne_b1 hne_a1) (mem_intern_of_ne _ hx2E hne_b2 hne_a2)
  · have ha1' := (P.H'.graph.adj_verts a₁ b₁ ha1P).1; have hb1' := (P.H'.graph.adj_verts a₁ b₁ ha1P).2
    have hv2_nea1 : τ v₂' ≠ τ a₁ := fun h => hsub_disj_21 hz2K hv2z hz2Int ha1c (hτ_inj _ (Finset.mem_sdiff.mp hv2C).1 _ ha1' h)
    have hv2_neb1 : τ v₂' ≠ τ b₁ := fun h => hsub_disj_21 hz2K hv2z hz2Int hb1c (hτ_inj _ (Finset.mem_sdiff.mp hv2C).1 _ hb1' h)
    rcases hdir1 with ⟨hlt1, hadj1', hx1E⟩ | ⟨hgt1, hadj1', hx1E⟩
    · exact hpatch_disj_Pmin_edge hv2C hlt1 hadj1' hv2_nea1 hv2_neb1 x hP2 hx1E
    · exact hpatch_disj_Pmin_edge hv2C hgt1 hadj1' hv2_neb1 hv2_nea1 x hP2 hx1E
  · rcases hdir1 with ⟨hlt1, hadj1', hx1E⟩ | ⟨hgt1, hadj1', hx1E⟩ <;>
      exact hx2Prev (I.diskExtVerts_mono W (by omega) (pmin_edge_disk I W P_min _ hadj1' hx1E))
  · have ha2' := (P.H'.graph.adj_verts a₂ b₂ ha2P).1; have hb2' := (P.H'.graph.adj_verts a₂ b₂ ha2P).2
    have hv1_nea2 : τ v₁' ≠ τ a₂ := fun h => hsub_disj_12 hz1K hv1z hz1Int ha2c (hτ_inj _ (Finset.mem_sdiff.mp hv1C).1 _ ha2' h)
    have hv1_neb2 : τ v₁' ≠ τ b₂ := fun h => hsub_disj_12 hz1K hv1z hz1Int hb2c (hτ_inj _ (Finset.mem_sdiff.mp hv1C).1 _ hb2' h)
    rcases hdir2 with ⟨hlt2, hadj2', hx2E⟩ | ⟨hgt2, hadj2', hx2E⟩
    · exact hpatch_disj_Pmin_edge hv1C hlt2 hadj2' hv1_nea2 hv1_neb2 x hP1 hx2E
    · exact hpatch_disj_Pmin_edge hv1C hgt2 hadj2' hv1_neb2 hv1_nea2 x hP1 hx2E
  · have hne_v : v₁' ≠ v₂' := hsub_disj_12 hz1K hv1z hz1Int (Or.inr (Or.inr ⟨z₂, hz2K, hv2z, hz2Int⟩))
    rw [hpWalk_supp hv1C] at hP1; rw [hpWalk_supp hv2C] at hP2
    exact patch.hYG_disj _ _ (fun h => hne_v (hkOf_inj hv1C hv2C h)) x hP1 hP2
  · exact hpatch_disj_out_edge hv1C hab₂ ha2H hout2
      (hsub_disj_12 hz1K hv1z hz1Int ha2c) (hsub_disj_12 hz1K hv1z hz1Int hb2c) x hP1 hxM2
  · rcases hdir2 with ⟨hlt2, ha2', hx2E⟩ | ⟨hgt2, ha2', hx2E⟩ <;>
      exact hx1Prev (I.diskExtVerts_mono W (by omega) (pmin_edge_disk I W P_min _ ha2' hx2E))
  · exact hpatch_disj_out_edge hv2C hab₁ ha1H hout1
      (hsub_disj_21 hz2K hv2z hz2Int ha1c) (hsub_disj_21 hz2K hv2z hz2Int hb1c) x hP2 hxM1
  · exact Mstar.intern_disjoint u₁ v₁ h1 ha1 u₂ v₂ h2 ha2 hne x
      (hout_intern h1 ha1 hxw1 hx1Prev hx1_u hx1_v) (hout_intern h2 ha2 hxw2 hx2Prev hx2_u hx2_v)

private lemma sew_star_intern_avoid_branch (I : FlpszInstance) {q lam η s ℓ : ℕ}
    (W : Workspace I.D.plane (2 * q)) (hℓstar_lt : s * lam - 1 + 1 < ℓ)
    {H : RootedGraph} (M₂ : RootedTopoMinor H I.G) (htf3 : I.IsWitnessTermFree W ℓ 3 M₂)
    {P : I.PartialSolution W ℓ η} {P_min : I.PartialSolution W (s * lam - 1) η}
    (hP_H : P.H = I.apexGraph M₂)
    (hV'_eq : P.H'.graph.verts = (I.extendGraph W ℓ M₂).graph.verts.filter fun v =>
      (I.extendWitness W M₂ htf3).phi v ∈ I.diskExtVerts W ℓ)
    (τ τ_inv : ℕ → ℕ)
    (hτ_maps : ∀ v ∈ P.H'.graph.verts, τ v ∈ P_min.H'.graph.verts ∧ τ_inv (τ v) = v)
    (hτ_T : ∀ v ∈ P.T_set, τ v ∈ P_min.T_set) (hτ_C : ∀ v ∈ P.C_set, τ v ∈ P_min.C_set)
    (phi_hat : ℕ → ℕ)
    (hphi_in : ∀ v ∈ P.H'.graph.verts, phi_hat v = P_min.M_phys.phi (τ v))
    (hphi_out : ∀ v, v ∉ P.H'.graph.verts → phi_hat v = (I.extendWitness W M₂ htf3).phi v)
    (hlt_base : ∀ v ∈ (I.apexGraph M₂).graph.verts, v < subBase (I.apexGraph M₂))
    (hMhat_phi_S : ∀ v ∈ (I.apexGraph M₂).graph.verts,
      (I.extendWitness W M₂ htf3).phi v = (I.apexWitness M₂).phi v)
    (pWalk : ∀ v, v ∈ P.C_set → I.G.graph.adj.Walk (P_min.M_phys.phi (τ v)) ((I.extendWitness W M₂ htf3).phi v))
    (hpatch_avoid_Pmin_phi : ∀ {v : ℕ} (hv : v ∈ P.C_set) {u' : ℕ}, u' ∈ P_min.H'.graph.verts →
      u' ≠ τ v → P_min.M_phys.phi u' ∈ (pWalk v hv).support → False)
    (hpatch_avoid_out_phi : ∀ {v : ℕ} (hv : v ∈ P.C_set) {u : ℕ}, u ∈ (I.extendGraph W ℓ M₂).graph.verts →
      u ∉ P.H'.graph.verts → (I.extendWitness W M₂ htf3).phi u ∈ (pWalk v hv).support → False)
    {us vs : ℕ} (hus : us < vs) (has : (I.apexGraph M₂).graph.adj.Adj us vs)
    {h : ℕ} (hh : h ∈ (I.apexGraph M₂).graph.verts) (hh_neu : h ≠ us) (hh_nev : h ≠ vs)
    (h_ok : SewStarVertOk I W P P_min τ (Hstar := I.apexGraph M₂) (I.extendWitness W M₂ htf3) pWalk
      (I.extCutSet W ℓ M₂) us vs ((I.apexWitness M₂).varphi us vs hus has).support (phi_hat h)) :
    False := by
  classical
  set Hstar := I.apexGraph M₂
  set Mstar := I.apexWitness M₂
  have hHstar_sub_Hhat : Hstar.graph.verts ⊆ (I.extendGraph W ℓ M₂).graph.verts := Finset.subset_union_left
  unfold SewStarVertOk at h_ok
  rcases h_ok with ⟨a, b, _, haP, ha_c, hb_c, hdir⟩ | ⟨v, hvC, _, _, _, _, hPv⟩ | ⟨hxw, hxPrev, _⟩
  · by_cases hh' : h ∈ P.H'.graph.verts
    · rw [hphi_in h hh'] at hdir
      have hne_end : ∀ {y : ℕ}, SewSubMem (I.extCutSet W ℓ M₂) (subBase Hstar) us vs (Mstar.varphi us vs hus has).support y → h ≠ y := by
        intro y hyc
        rcases hyc with rfl | rfl | ⟨_, _, rfl, _⟩
        · exact hh_neu
        · exact hh_nev
        · intro heq; have := hlt_base _ (heq ▸ hh); omega
      have hτne : ∀ {y : ℕ}, y ∈ P.H'.graph.verts → h ≠ y → P_min.M_G.phi (τ h) ≠ P_min.M_G.phi (τ y) := by
        intro y hy' hne heq
        have h1 := P_min.M_phys.phi_inj _ (hτ_maps h hh').1 _ (hτ_maps y hy').1 heq
        have h2 := congrArg τ_inv h1; rw [(hτ_maps h hh').2, (hτ_maps y hy').2] at h2
        exact hne h2
      have hτne_a := hτne (P.H'.graph.adj_verts a b haP).1 (hne_end ha_c)
      have hτne_b := hτne (P.H'.graph.adj_verts a b haP).2 (hne_end hb_c)
      rcases hdir with ⟨hlt, ha', hxE⟩ | ⟨hgt, ha', hxE⟩
      · exact P_min.M_G.intern_avoid_branch _ _ hlt ha' (τ h) (hτ_maps h hh').1 (mem_intern_of_ne _ hxE hτne_a hτne_b)
      · exact P_min.M_G.intern_avoid_branch _ _ hgt ha' (τ h) (hτ_maps h hh').1 (mem_intern_of_ne _ hxE hτne_b hτne_a)
    · rw [hphi_out h hh'] at hdir
      have hD : (I.extendWitness W M₂ htf3).phi h ∈ I.diskExtVerts W ℓ := by
        rcases hdir with ⟨_, ha', hxE⟩ | ⟨_, ha', hxE⟩ <;>
          exact I.diskExtVerts_mono W (by omega) (pmin_edge_disk I W P_min _ ha' hxE)
      exact hh' (by rw [hV'_eq]; exact Finset.mem_filter.mpr ⟨hHstar_sub_Hhat hh, hD⟩)
  · by_cases hh' : h ∈ P.H'.graph.verts
    · rw [hphi_in h hh'] at hPv
      have hhT : h ∈ P.T_set := Finset.mem_inter.mpr ⟨hh', hP_H.symm ▸ hh⟩
      have hτne : τ h ≠ τ v := fun heq =>
        (Finset.mem_sdiff.mp (hτ_C v hvC)).2 (heq ▸ (Finset.mem_inter.mp (hτ_T h hhT)).2)
      exact hpatch_avoid_Pmin_phi hvC (hτ_maps h hh').1 hτne hPv
    · rw [hphi_out h hh'] at hPv
      exact hpatch_avoid_out_phi hvC (hHstar_sub_Hhat hh) hh' hPv
  · by_cases hh' : h ∈ P.H'.graph.verts
    · rw [hphi_in h hh'] at hxPrev
      exact hxPrev (I.diskExtVerts_mono W (by omega) (Finset.mem_inter.mp (P_min.M_phys.phi_maps (τ h) (hτ_maps h hh').1)).2)
    · rw [hphi_out h hh', hMhat_phi_S h hh] at hxw
      have hne_mu : Mstar.phi h ≠ Mstar.phi us := fun heq => hh_neu (Mstar.phi_inj h hh us (Hstar.graph.adj_verts us vs has).1 heq)
      have hne_mv : Mstar.phi h ≠ Mstar.phi vs := fun heq => hh_nev (Mstar.phi_inj h hh vs (Hstar.graph.adj_verts us vs has).2 heq)
      exact Mstar.intern_avoid_branch us vs hus has h hh (mem_intern_of_ne _ hxw hne_mu hne_mv)

/-- **5-Case Sewing & Double Contraction (`[FLPSZ, Claims 13.1–13.2 & Lemma 13.4 core]`)**:
Given an `(ℓ, η)`-untangled witness `M₂` for `H`, an `(ℓ, s)`-miniature `P_min` of
`P = I.restrictPartial W hℓ1 hℓq hH M₂ hunt`, and a `(lam - 2 * η)`-empty patch `patch`,
constructs a new witness `M_new : RootedTopoMinor H I.G` avoiding every up-noose cell of
`Frame[t]` for all `t ∈ {lam * s - 1, …, lam * s + (lam - 2 * η) - 2}`, preserving `phi`
on all vertices outside `I.extRegion W.verts ∪ I.diskExtVerts W (q - 1)`, preserving all
exterior vertices, and preserving all edges with both endpoints outside
`I.extRegion W.verts ∪ I.diskExtVerts W (q - 1)`. -/
private theorem sew_witness_from_miniature (I : FlpszInstance) {q lam η s ℓ : ℕ}
    (W : Workspace I.D.plane (2 * q))
    (hs1 : 1 ≤ s) (hlam : 2 * η + 1 ≤ lam)
    (hℓ1 : 1 ≤ ℓ) (hℓ_lo : (s + 1) * lam ≤ ℓ) (hℓ_hi : ℓ < q)
    {H : RootedGraph} (hH : H.graph.edgePairs.card + H.graph.isolatedVerts.card ≤ I.δ_star)
    (M₂ : RootedTopoMinor H I.G) (hunt : I.IsWitnessUntangled W ℓ η M₂)
    (P_min : I.PartialSolution W (s * lam - 1) η)
    (hmin : I.IsMiniature W (I.restrictPartial W hℓ1 hℓ_hi hH M₂ hunt) P_min) :
    ∃ M_new : RootedTopoMinor H I.G,
      (∀ x ∈ M_new.realization.verts,
        ∀ t, lam * s - 1 ≤ t → t + 1 < lam * s + (lam - 2 * η) →
          ∀ (r c : Fin (2 * q)), Workspace.inFrame q t r c →
            Workspace.frameSide q t r c = .up → x ∉ W.cell r c) ∧
      (∀ v ∈ H.graph.verts, M₂.phi v ∉ I.extRegion W.verts ∪ I.diskExtVerts W (q - 1) →
        M_new.phi v = M₂.phi v) ∧
      (∀ x ∈ M_new.realization.verts,
        x ∉ I.extRegion W.verts ∪ I.diskExtVerts W (q - 1) → x ∈ M₂.realization.verts) ∧
      (∀ u w, M_new.realization.adj.Adj u w →
        u ∉ I.extRegion W.verts ∪ I.diskExtVerts W (q - 1) →
        w ∉ I.extRegion W.verts ∪ I.diskExtVerts W (q - 1) →
        M₂.realization.adj.Adj u w) := by
  classical
  let ℓstar := s * lam - 1
  have hℓstar_lt : ℓstar + 1 < ℓ := by
    have : 1 * 1 ≤ s * lam := Nat.mul_le_mul hs1 (by omega)
    have : (s + 1) * lam = s * lam + lam := by ring
    omega
  have hℓstar_le_q1 : ℓstar ≤ q - 1 := by omega
  let P := I.restrictPartial W hℓ1 hℓ_hi hH M₂ hunt
  have hP_spec := I.restrictPartial_spec W hℓ1 hℓ_hi hH M₂ hunt
  set Hstar := I.apexGraph M₂
  set Mstar := I.apexWitness M₂
  set Hhat := I.extendGraph W ℓ M₂
  set Mhat := I.extendWitness W M₂ hunt.1
  have htf3 := hunt.1
  have htf_star := I.apexWitness_termFree W M₂ htf3
  have hlt_base : ∀ v ∈ Hstar.graph.verts, v < subBase Hstar := fun v hv => by
    unfold subBase; have := Finset.le_sup (f := id) hv; dsimp only [id] at this; omega
  have hMhat_phi_S : ∀ v ∈ Hstar.graph.verts, Mhat.phi v = Mstar.phi v := fun v hv => by
    have h1 : Mhat.phi = subPhi Mstar := subWitness_phi Mstar _ _ _
    rw [h1]; unfold subPhi; rw [ite_eq_left_iff.mpr (fun h => absurd hv h)]
  have hMhat_phi_sub : ∀ z, Mhat.phi (subBase Hstar + z) = z := fun z => by
    have h1 : Mhat.phi = subPhi Mstar := subWitness_phi Mstar _ _ _
    rw [h1]; unfold subPhi
    have hnotS : subBase Hstar + z ∉ Hstar.graph.verts := fun h => by have := hlt_base _ h; omega
    rw [ite_eq_right_iff.mpr (fun h => absurd h hnotS), Nat.add_sub_cancel_left]
  have hMstar_phi_H : ∀ v ∈ H.graph.verts, Mstar.phi v = M₂.phi v := fun v hv => by
    have h1 : Mstar.phi = subPhi M₂ := subWitness_phi M₂ _ _ _
    rw [h1]; unfold subPhi; rw [ite_eq_left_iff.mpr (fun h => absurd hv h)]
  obtain ⟨_, _, τ, τ_inv, _, hτ_cList, hτ_maps, hτ_inv_maps, hτ_T, hτ_C, hτ_adj, hτ_roots, hτ_out⟩ :=
    I.observation_13_2 W P P_min hmin
  obtain ⟨hlen, ⟨patch⟩⟩ := I.lemma_13_3_patch_exists W hs1 hlam hℓ_lo hℓ_hi P P_min hmin
  have hV'_eq : P.H'.graph.verts = Hhat.graph.verts.filter fun v => Mhat.phi v ∈ I.diskExtVerts W ℓ := by
    rw [hP_spec.2.1]; rfl
  have hV'_sub_Hhat : P.H'.graph.verts ⊆ Hhat.graph.verts := by rw [hV'_eq]; exact Finset.filter_subset _ _
  have hphi_P_eq : ∀ v ∈ P.H'.graph.verts, P.M_phys.phi v = Mhat.phi v := hP_spec.2.2.2
  have hT_in_prev : ∀ v ∈ P.T_set, Mhat.phi v = Mstar.phi v ∧ Mhat.phi v ∈ I.diskExtVerts W (ℓ - 1) := by
    intro v hv
    have hv' := (Finset.mem_inter.mp hv).1
    have hvS : v ∈ Hstar.graph.verts := hP_spec.1 ▸ (Finset.mem_inter.mp hv).2
    have hphi_ms := hMhat_phi_S v hvS
    have hvD : Mhat.phi v ∈ I.diskExtVerts W ℓ := by rw [hV'_eq] at hv'; exact (Finset.mem_filter.mp hv').2
    refine ⟨hphi_ms, ?_⟩
    rcases I.mem_diskExtVerts_prev_or_frame_or_flap W hℓ1 hvD with hPrev | hFr | ⟨F, hF, _, hI, p, hpP, hpFr⟩
    · exact hPrev
    · exact absurd (hphi_ms ▸ (I.mem_extRegion_iff _ _).mpr (Or.inl ((W.mem_frameBandVerts_iff ℓ 3 _).mpr ⟨ℓ, by omega, by omega, hFr⟩)))
        (htf_star.1 _ (Finset.mem_image.mpr ⟨v, hvS, rfl⟩))
    · have hF_sub : F.verts ⊆ I.extRegion (W.frameBandVerts ℓ 3) := fun z hz =>
        (I.mem_extRegion_iff _ z).mpr (Or.inr ⟨F, hF, ⟨p, Finset.mem_inter.mpr
          ⟨(Finset.mem_inter.mp hpP).1, (W.mem_frameBandVerts_iff ℓ 3 p).mpr ⟨ℓ, by omega, by omega, hpFr⟩⟩⟩, hz⟩)
      exact absurd (hphi_ms ▸ hF_sub (Finset.mem_sdiff.mp hI).1) (htf_star.1 _ (Finset.mem_image.mpr ⟨v, hvS, rfl⟩))
  have hC_sub_extCut : ∀ v ∈ P.C_set, ∃ z ∈ I.extCutSet W ℓ M₂, v = subBase Hstar + z ∧ Mhat.phi v = z := by
    intro v hv
    rcases Finset.mem_sdiff.mp hv with ⟨hv', hvNotH⟩
    rcases Finset.mem_union.mp (hV'_sub_Hhat hv') with hS | hImg
    · exact absurd (hP_spec.1.symm ▸ hS) hvNotH
    · obtain ⟨z, hzK, rfl⟩ := Finset.mem_image.mp hImg; exact ⟨z, hzK, rfl, hMhat_phi_sub z⟩
  have hkOf_ex : ∀ v (hv : v ∈ P.C_set), ∃ k : Fin P.cList.length, P.cList[k.1]'k.2 = v := fun v hv => by
    obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp (P.mem_cList.mpr hv); exact ⟨⟨idx, hidx⟩, heq⟩
  let kOf : ∀ v, v ∈ P.C_set → Fin P.cList.length := fun v hv => (hkOf_ex v hv).choose
  have hkOf_eq : ∀ v (hv : v ∈ P.C_set), P.cList[(kOf v hv).1]'(kOf v hv).2 = v := fun v hv => (hkOf_ex v hv).choose_spec
  have hkOf_inj : ∀ {v₁ v₂} (h1 : v₁ ∈ P.C_set) (h2 : v₂ ∈ P.C_set), kOf v₁ h1 = kOf v₂ h2 → v₁ = v₂ :=
    fun h1 h2 heq => (hkOf_eq _ h1).symm.trans (heq ▸ hkOf_eq _ h2)
  have hτ_kOf : ∀ v (hv : v ∈ P.C_set), P_min.cList[(kOf v hv).1]'(hlen.symm ▸ (kOf v hv).2) = τ v := fun v hv => by
    have h1 := (hτ_cList (kOf v hv).1 (kOf v hv).2 (hlen.symm ▸ (kOf v hv).2)).1
    rw [hkOf_eq v hv] at h1; exact h1.symm
  let pWalk (v : ℕ) (hv : v ∈ P.C_set) : I.G.graph.adj.Walk (P_min.M_phys.phi (τ v)) (Mhat.phi v) :=
    (patch.YG (kOf v hv)).copy
      (congrArg P_min.M_phys.phi (hτ_kOf v hv))
      ((congrArg P.M_phys.phi (hkOf_eq v hv)).trans (hphi_P_eq v (Finset.mem_sdiff.mp hv).1))
  have hpWalk_supp : ∀ {v} (hv : v ∈ P.C_set), (pWalk v hv).support = (patch.YG (kOf v hv)).support :=
    fun _ => SimpleGraph.Walk.support_copy _ _ _
  obtain ⟨hPmin_disk, hPmin_noUp⟩ := I.partial_realization_props W P_min
  have hpatch_disj_Pmin_edge : ∀ {v : ℕ} (hv : v ∈ P.C_set) {c d : ℕ} (hcd : c < d)
      (hadj : P_min.H'.graph.adj.Adj c d), τ v ≠ c → τ v ≠ d →
      ∀ x, x ∈ (pWalk v hv).support → x ∈ (P_min.M_G.varphi c d hcd hadj).support → False :=
    fun {_} hv {_ _} hcd hadj hvc hvd _ hxP hxE =>
      sew_patch_disj_Pmin_edge I W hℓstar_lt patch τ hτ_C kOf hτ_kOf hv hcd hadj hvc hvd (hpWalk_supp hv ▸ hxP) hxE
  have hpatch_avoid_Pmin_phi : ∀ {v : ℕ} (hv : v ∈ P.C_set) {u' : ℕ}, u' ∈ P_min.H'.graph.verts →
      u' ≠ τ v → P_min.M_phys.phi u' ∈ (pWalk v hv).support → False :=
    fun {_} hv {_} hu' hne hmem =>
      sew_patch_avoid_Pmin_phi I W hℓstar_lt patch τ τ_inv hτ_inv_maps hτ_T kOf hkOf_inj hτ_kOf hv hu' hne (hpWalk_supp hv ▸ hmem)
  have hpatch_avoid_out_phi : ∀ {v : ℕ} (hv : v ∈ P.C_set) {u : ℕ}, u ∈ Hhat.graph.verts →
      u ∉ P.H'.graph.verts → Mhat.phi u ∈ (pWalk v hv).support → False :=
    fun {_} hv {_} hu huNot hmem =>
      sew_patch_avoid_out_phi I W hℓ1 hℓ_hi hℓstar_lt M₂ htf3 patch hV'_eq hMhat_phi_S hMhat_phi_sub (kOf _ hv) hu huNot (hpWalk_supp hv ▸ hmem)
  have hpatch_disj_out_edge : ∀ {v : ℕ} (hv : v ∈ P.C_set) {a b : ℕ} (hab : a < b)
      (hadj : Hhat.graph.adj.Adj a b), SewOutEdge I W ℓ Mhat a b hab hadj →
      v ≠ a → v ≠ b → ∀ x, x ∈ (pWalk v hv).support → x ∈ (Mhat.varphi a b hab hadj).support → False :=
    fun {_} hv {_ _} hab hadj hout hva hvb _ hxP hxE =>
      sew_patch_disj_out_edge I W hℓ1 hℓ_hi hℓstar_lt M₂ htf3 patch hV'_eq hphi_P_eq hMhat_phi_S hMhat_phi_sub
        kOf hkOf_eq hv hab hadj hout hva hvb (hpWalk_supp hv ▸ hxP) hxE
  let phi_hat : ℕ → ℕ := fun v => if v ∈ P.H'.graph.verts then P_min.M_phys.phi (τ v) else Mhat.phi v
  have hphi_in : ∀ v ∈ P.H'.graph.verts, phi_hat v = P_min.M_phys.phi (τ v) := fun v hv => ite_eq_left_iff.mpr (fun h => absurd hv h)
  have hphi_out : ∀ v, v ∉ P.H'.graph.verts → phi_hat v = Mhat.phi v := fun v hv => ite_eq_right_iff.mpr (fun h => absurd h hv)
  have hphi_hat_maps : ∀ v ∈ Hhat.graph.verts, phi_hat v ∈ I.G.graph.verts := by
    intro v hv; by_cases hv' : v ∈ P.H'.graph.verts
    · rw [hphi_in v hv']; exact P_min.M_G.phi_maps (τ v) (hτ_maps v hv').1
    · rw [hphi_out v hv']; exact Mhat.phi_maps v hv
  have hphi_hat_inj : ∀ u ∈ Hhat.graph.verts, ∀ v ∈ Hhat.graph.verts, phi_hat u = phi_hat v → u = v := by
    intro u hu v hv heq
    by_cases hu' : u ∈ P.H'.graph.verts <;> by_cases hv' : v ∈ P.H'.graph.verts
    · rw [hphi_in u hu', hphi_in v hv'] at heq
      have := congrArg τ_inv (P_min.M_phys.phi_inj _ (hτ_maps u hu').1 _ (hτ_maps v hv').1 heq)
      rwa [(hτ_maps u hu').2, (hτ_maps v hv').2] at this
    · rw [hphi_in u hu', hphi_out v hv'] at heq
      exact absurd (by rw [hV'_eq]; exact Finset.mem_filter.mpr ⟨hv,
        heq ▸ I.diskExtVerts_mono W (by omega) (Finset.mem_inter.mp (P_min.M_phys.phi_maps _ (hτ_maps u hu').1)).2⟩) hv'
    · rw [hphi_out u hu', hphi_in v hv'] at heq
      exact absurd (by rw [hV'_eq]; exact Finset.mem_filter.mpr ⟨hu,
        heq.symm ▸ I.diskExtVerts_mono W (by omega) (Finset.mem_inter.mp (P_min.M_phys.phi_maps _ (hτ_maps v hv').1)).2⟩) hu'
    · rw [hphi_out u hu', hphi_out v hv'] at heq; exact Mhat.phi_inj u hu v hv heq
  have hphi_hat_roots : ∀ r ∈ Hhat.roots, phi_hat r ∈ I.G.roots ∧ Hhat.label r = I.G.label (phi_hat r) := by
    intro r hr; by_cases hr' : r ∈ P.H'.graph.verts
    · rw [hphi_in r hr']
      have hr_P : r ∈ P.H'.roots := by rw [hP_spec.2.1]; exact Finset.mem_inter.mpr ⟨by rwa [← hV'_eq], hr⟩
      have hrT : r ∈ P.T_set := by
        have h1 := P.H'_sd.1; rw [h1] at hr_P
        exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hr_P).1, P.H.roots_sub (Finset.mem_inter.mp hr_P).2⟩
      rw [← ((hτ_roots r hrT).2 hr_P).1, hphi_P_eq r hr']; exact Mhat.phi_roots r hr
    · rw [hphi_out r hr']; exact Mhat.phi_roots r hr
  have hapex_adj : ∀ {a b : ℕ} (hab : a < b) (hadj : Hhat.graph.adj.Adj a b),
      (Mhat.phi a ∈ I.A ∨ Mhat.phi b ∈ I.A) → I.G.graph.adj.Adj (phi_hat a) (phi_hat b) := by
    intro a b hab hadj hA
    have hdir : ∀ {u v : ℕ}, u ∈ Hhat.graph.verts → v ∈ Hhat.graph.verts →
        Mhat.phi u ∈ I.A → M₂.realization.adj.Adj (Mhat.phi u) (Mhat.phi v) →
        I.G.graph.adj.Adj (phi_hat u) (phi_hat v) := by
      intro u v _ _ huA hadjM2
      have huNot' : u ∉ P.H'.graph.verts := fun hu' => by
        rw [hV'_eq] at hu'; exact I.diskExtVerts_disjoint_A W ℓ (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hu').2, huA⟩)
      rw [hphi_out u huNot']
      by_cases hv' : v ∈ P.H'.graph.verts
      · rw [hphi_in v hv']
        have hvT : v ∈ P.T_set := by
          by_contra hnotT
          obtain ⟨z, hzK, _, hzv⟩ := hC_sub_extCut v (Finset.mem_sdiff.mpr ⟨hv', fun hvH => hnotT (Finset.mem_inter.mpr ⟨hv', hvH⟩)⟩)
          rw [hzv] at hadjM2
          exact htf3.2 (Mhat.phi u) huA z
            ((I.mem_extRegion_iff _ z).mpr (Or.inl ((W.mem_frameBandVerts_iff ℓ 3 z).mpr ⟨ℓ, by omega, by omega, (Finset.mem_filter.mp hzK).1⟩))) hadjM2
        by_cases hvr : v ∈ P.H'.roots
        · rw [← ((hτ_roots v hvT).2 hvr).1, hphi_P_eq v hv']; exact M₂.realization_le.2 hadjM2
        · have hv_mem_out : Mhat.phi u ∈ P.out v := by
            rw [hP_spec.2.2.1]; unfold restrictOut; rw [Finset.mem_filter]
            exact ⟨huA, by rw [← (hT_in_prev v hvT).1]; exact hadjM2⟩
          exact (P_min.out_sub (τ v) (Finset.mem_sdiff.mpr ⟨hτ_T v hvT, fun hr => hvr ((hτ_roots v hvT).1.mpr hr)⟩)
            (Mhat.phi u) ((hτ_out v (Finset.mem_sdiff.mpr ⟨hvT, hvr⟩) (Mhat.phi u) huA).mp hv_mem_out)).2
      · rw [hphi_out v hv']; exact M₂.realization_le.2 hadjM2
    obtain h1 | ⟨_, hlen1, _⟩ | ⟨haNA, hbNA, _⟩ := I.extendWitness_edge_dichotomy W hℓ1 hℓ_hi M₂ hunt hab hadj
    · rcases hA with h | h
      · exact absurd (Finset.mem_inter.mpr ⟨h1.1, h⟩) (I.diskExtVerts_disjoint_A W ℓ)
      · exact absurd (Finset.mem_inter.mpr ⟨h1.2.1, h⟩) (I.diskExtVerts_disjoint_A W ℓ)
    · have hadj_Mhat : Mhat.realization.adj.Adj (Mhat.phi a) (Mhat.phi b) := by
        change (Mhat.varphi a b hab hadj).length = 1 at hlen1
        refine ⟨(a, b), ⟨hab, hadj⟩, ?_⟩
        have hge := SimpleGraph.Walk.getElem_edges (p := Mhat.varphi a b hab hadj) (i := 0) (by rw [SimpleGraph.Walk.length_edges]; omega)
        have h0 := SimpleGraph.Walk.getVert_zero (Mhat.varphi a b hab hadj)
        have h1 := SimpleGraph.Walk.getVert_length (Mhat.varphi a b hab hadj)
        rw [hlen1] at h1; rw [h0, h1] at hge; rw [← hge]; exact List.getElem_mem _
      have hadj_M2 : M₂.realization.adj.Adj (Mhat.phi a) (Mhat.phi b) := by
        have h1 : Mhat.realization.adj = Mstar.realization.adj :=
          (subWitness_realization_eq Mstar (I.extCutSet_disj_term W M₂ htf3) (I.extCutSet_sub_real W M₂)).2
        have h2 : Mstar.realization.adj = M₂.realization.adj :=
          (subWitness_realization_eq M₂ (I.apexCutSet_disj M₂) (I.apexCutSet_sub M₂)).2
        rw [h1, h2] at hadj_Mhat; exact hadj_Mhat
      rcases hA with haA | hbA
      · exact hdir (Hhat.graph.adj_verts a b hadj).1 (Hhat.graph.adj_verts a b hadj).2 haA hadj_M2
      · exact (hdir (Hhat.graph.adj_verts a b hadj).2 (Hhat.graph.adj_verts a b hadj).1 hbA hadj_M2.symm).symm
    · rcases hA with h | h <;> [exact absurd h haNA; exact absurd h hbNA]
  have hsew_edge := fun a b hab hadj =>
    sew_hat_edge I W hℓ1 hℓ_hi hH M₂ hunt P_min τ hτ_adj phi_hat hphi_in hphi_out hV'_eq hT_in_prev hapex_adj pWalk a b hab hadj
  have hstar_edge_sew := fun us vs hus has =>
    sew_star_edge I W hℓ1 hℓ_hi hH M₂ hunt P_min τ phi_hat hlt_base hMhat_phi_S hapex_adj pWalk hsew_edge us vs hus has
  have hHstar_sub_Hhat : Hstar.graph.verts ⊆ Hhat.graph.verts := Finset.subset_union_left
  let M_star_new : RootedTopoMinor Hstar I.G :=
    { phi := phi_hat
      phi_maps := fun v hv => hphi_hat_maps v (hHstar_sub_Hhat hv)
      phi_inj := fun u hu v hv => hphi_hat_inj u (hHstar_sub_Hhat hu) v (hHstar_sub_Hhat hv)
      phi_roots := fun r hr => hphi_hat_roots r hr
      varphi := fun us vs hus has => (hstar_edge_sew us vs hus has).choose
      varphi_isPath := fun us vs hus has => (hstar_edge_sew us vs hus has).choose_spec.1
      intern_avoid_branch := fun us vs hus has h hh hmem => by
        obtain ⟨hx_supp, hne_u, hne_v⟩ := mem_intern_ne _ (hstar_edge_sew us vs hus has).choose_spec.1 hmem
        rcases (hstar_edge_sew us vs hus has).choose_spec.2 with ⟨_, _, hsupp2⟩ | ⟨_, _, hv_s, _⟩
        · rw [hsupp2] at hmem; simp at hmem
        · exact sew_star_intern_avoid_branch I W hℓstar_lt M₂ htf3 hP_spec.1 hV'_eq τ τ_inv hτ_maps hτ_T hτ_C
            phi_hat hphi_in hphi_out hlt_base hMhat_phi_S pWalk hpatch_avoid_Pmin_phi hpatch_avoid_out_phi
            hus has hh (fun heq => hne_u (congrArg phi_hat heq)) (fun heq => hne_v (congrArg phi_hat heq)) (hv_s _ hx_supp)
      intern_disjoint := fun u₁ v₁ h1 ha1 u₂ v₂ h2 ha2 hne x hx1 hx2 => by
        obtain ⟨hx1_s, hx1_u, hx1_v⟩ := mem_intern_ne _ (hstar_edge_sew u₁ v₁ h1 ha1).choose_spec.1 hx1
        obtain ⟨hx2_s, hx2_u, hx2_v⟩ := mem_intern_ne _ (hstar_edge_sew u₂ v₂ h2 ha2).choose_spec.1 hx2
        rcases (hstar_edge_sew u₁ v₁ h1 ha1).choose_spec.2 with ⟨_, _, hsupp1⟩ | ⟨_, _, hv1_s, _⟩
        · rw [hsupp1] at hx1; simp at hx1
        rcases (hstar_edge_sew u₂ v₂ h2 ha2).choose_spec.2 with ⟨_, _, hsupp2⟩ | ⟨_, _, hv2_s, _⟩
        · rw [hsupp2] at hx2; simp at hx2
        exact sew_star_intern_disjoint I W hℓstar_lt M₂ htf3 patch hP_spec.1 τ τ_inv hτ_maps phi_hat hphi_in hphi_out
          hlt_base hMhat_phi_S hT_in_prev kOf hkOf_inj pWalk hpWalk_supp hpatch_disj_Pmin_edge hpatch_disj_out_edge
          h1 ha1 h2 ha2 hne hx1_u hx1_v hx2_u hx2_v (hv1_s x hx1_s) (hv2_s x hx2_s) }
  let M_new : RootedTopoMinor H I.G := contractSubdivided M₂ (I.apexCutSet_disj M₂) M_star_new
  have hreal_sub : M_new.realization.IsSubgraph M_star_new.realization :=
    contractSubdivided_realization_le M₂ (I.apexCutSet_disj M₂) M_star_new
  have hMstar_verts_eq : Mstar.realization.verts = M₂.realization.verts :=
    (subWitness_realization_eq M₂ (I.apexCutSet_disj M₂) (I.apexCutSet_sub M₂)).1
  have hMstar_adj_eq : Mstar.realization.adj = M₂.realization.adj :=
    (subWitness_realization_eq M₂ (I.apexCutSet_disj M₂) (I.apexCutSet_sub M₂)).2
  have hMstar_new_verts : ∀ x ∈ M_star_new.realization.verts,
      x ∈ P_min.M_G.realization.verts ∨
      (∃ k : Fin P.cList.length, x ∈ (patch.YG k).support) ∨
      (x ∈ M₂.realization.verts ∧ x ∉ I.diskExtVerts W (ℓ - 1)) := by
    intro x hx
    have hphi_in_cases : ∀ v ∈ Hstar.graph.verts,
        phi_hat v ∈ P_min.M_G.realization.verts ∨
        (phi_hat v ∈ M₂.realization.verts ∧ phi_hat v ∉ I.diskExtVerts W (ℓ - 1)) := by
      intro v hv; by_cases hv' : v ∈ P.H'.graph.verts
      · left; rw [hphi_in v hv']
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨τ v, (hτ_maps v hv').1, rfl⟩)
      · right; rw [hphi_out v hv']
        refine ⟨hMstar_verts_eq ▸ hMhat_phi_S v hv ▸ Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v, hv, rfl⟩), fun hD =>
          hv' (by rw [hV'_eq]; exact Finset.mem_filter.mpr ⟨hHstar_sub_Hhat hv, I.diskExtVerts_mono W (by omega) hD⟩)⟩
    rcases Finset.mem_union.mp hx with hxT | hxE
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hxT
      rcases hphi_in_cases v hv with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inr h2)
    · obtain ⟨⟨us, vs⟩, hp_mem, hxp⟩ := Finset.mem_biUnion.mp hxE
      split_ifs at hxp with hp
      · have hx_s : x ∈ (hstar_edge_sew us vs hp.1 hp.2).choose.support := List.mem_toFinset.mp hxp
        rcases (hstar_edge_sew us vs hp.1 hp.2).choose_spec.2 with ⟨_, _, hsupp2⟩ | ⟨_, _, hv_s, _⟩
        · rw [hsupp2] at hx_s; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx_s
          rcases hx_s with rfl | rfl
          · rcases hphi_in_cases us (Hstar.graph.adj_verts _ _ hp.2).1 with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inr h2)
          · rcases hphi_in_cases vs (Hstar.graph.adj_verts _ _ hp.2).2 with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inr h2)
        · rcases hv_s x hx_s with ⟨a, b, _, _, _, _, hdir⟩ | ⟨v, hvC, _, _, _, _, hPv⟩ | ⟨hxw, hxPrev, _⟩
          · left
            have hmem_pmin : ∀ {c d : ℕ} (hcd : c < d) (ha' : P_min.H'.graph.adj.Adj c d),
                x ∈ (P_min.M_G.varphi c d hcd ha').support → x ∈ P_min.M_G.realization.verts := fun {c d} hcd ha' hxE => by
              have hp' : (c, d) ∈ P_min.H'.graph.edgePairs := by
                simp only [FinSimpleGraph.edgePairs, Finset.mem_filter, Finset.mem_product]
                exact ⟨⟨(P_min.H'.graph.adj_verts _ _ ha').1, (P_min.H'.graph.adj_verts _ _ ha').2⟩, hcd, ha'⟩
              refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(c, d), hp', ?_⟩)
              rw [dite_eq_left_of_eq_true (eq_true ⟨hcd, ha'⟩), List.mem_toFinset]; exact hxE
            rcases hdir with ⟨hlt, ha', hxE⟩ | ⟨hgt, ha', hxE⟩
            · exact hmem_pmin hlt ha' hxE
            · exact hmem_pmin hgt ha' hxE
          · right; left; rw [hpWalk_supp hvC] at hPv; exact ⟨kOf v hvC, hPv⟩
          · right; right
            refine ⟨hMstar_verts_eq ▸ Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(us, vs), hp_mem, ?_⟩), hxPrev⟩
            dsimp only; rw [dite_eq_left_of_eq_true (eq_true hp), List.mem_toFinset]; exact hxw
      · simp at hxp
  refine ⟨M_new, ?_, ?_, ?_, ?_⟩
  · intro x hx t ht1 ht2 r c hfrt hup hxc
    have : lam * s = s * lam := Nat.mul_comm lam s
    rcases hMstar_new_verts x (hreal_sub.1 hx) with hPmin | ⟨k, hPat⟩ | ⟨_, hOut⟩
    · exact hPmin_noUp x hPmin t (by omega) r c hfrt hup hxc
    · exact patch.hYG_fEmpty k x hPat t ht1 ht2 r c hfrt hup hxc
    · have : (s + 1) * lam = lam * s + lam := by ring
      exact hOut ((I.mem_diskExtVerts_iff W (ℓ - 1) x).mpr (Or.inl
        ((W.mem_diskVerts_iff (ℓ - 1) x).mpr ⟨t, by omega, (W.mem_frameVerts_iff t x).mpr ⟨r, c, hfrt, hxc⟩⟩)))
  · intro v hv hnotW
    have h1 : M_new.phi v = phi_hat v := congrFun (contractSubdivided_phi M₂ (I.apexCutSet_disj M₂) M_star_new) v
    rw [h1]
    have hvS : v ∈ Hstar.graph.verts := Finset.mem_union_left _ hv
    have hphi_mh : Mhat.phi v = M₂.phi v := (hMhat_phi_S v hvS).trans (hMstar_phi_H v hv)
    have hvNot' : v ∉ P.H'.graph.verts := fun hv' => by
      rw [hV'_eq] at hv'
      exact hnotW (Finset.mem_union_right _ (I.diskExtVerts_mono W (by omega) (hphi_mh ▸ (Finset.mem_filter.mp hv').2)))
    rw [hphi_out v hvNot', hphi_mh]
  · intro x hx hnotW
    rcases hMstar_new_verts x (hreal_sub.1 hx) with hPmin | ⟨k, hPat⟩ | ⟨hxM2, _⟩
    · exact absurd (Finset.mem_union_right _ (I.diskExtVerts_mono W hℓstar_le_q1 (hPmin_disk x hPmin))) hnotW
    · exact absurd (Finset.mem_union_left _ (I.patch_YG_sub_extRegion_verts W patch k hPat)) hnotW
    · exact hxM2
  · intro u w hadj huNot hwNot
    obtain ⟨⟨us, vs⟩, hp, he⟩ := hreal_sub.2 hadj
    rcases (hstar_edge_sew us vs hp.1 hp.2).choose_spec.2 with ⟨hA, hlen1, _⟩ | ⟨_, _, _, he_s⟩
    · have h1_edge : s(u, w) = s(phi_hat us, phi_hat vs) := by
        have hlen_e : (hstar_edge_sew us vs hp.1 hp.2).choose.edges.length = 1 := by
          rw [SimpleGraph.Walk.length_edges]; exact hlen1
        obtain ⟨idx, hidx, he_eq⟩ := List.mem_iff_getElem.mp he
        dsimp only [M_star_new] at hidx
        have hidx0 : idx = 0 := by omega
        subst hidx0
        have hge := SimpleGraph.Walk.getElem_edges (p := (hstar_edge_sew us vs hp.1 hp.2).choose) (i := 0) hidx
        have h0 := SimpleGraph.Walk.getVert_zero (hstar_edge_sew us vs hp.1 hp.2).choose
        have h1 := SimpleGraph.Walk.getVert_length (hstar_edge_sew us vs hp.1 hp.2).choose
        rw [hlen1] at h1; rw [h0, h1] at hge; exact he_eq.symm.trans hge
      have hnot_in : ∀ z, (s(u, w) = s(phi_hat z, phi_hat vs) ∨ s(u, w) = s(phi_hat us, phi_hat z)) →
          z ∉ P.H'.graph.verts := fun z hsym hz => by
        have hD : phi_hat z ∈ I.diskExtVerts W (q - 1) := by
          rw [hphi_in z hz]; exact I.diskExtVerts_mono W hℓstar_le_q1 (Finset.mem_inter.mp (P_min.M_phys.phi_maps _ (hτ_maps z hz).1)).2
        rcases hsym with h | h <;> rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          first | exact huNot (Finset.mem_union_right _ hD) | exact hwNot (Finset.mem_union_right _ hD)
      have husNot := hnot_in us (Or.inl h1_edge)
      have hvsNot := hnot_in vs (Or.inr h1_edge)
      rw [hphi_out us husNot, hphi_out vs hvsNot,
          hMhat_phi_S us (Hstar.graph.adj_verts us vs hp.2).1, hMhat_phi_S vs (Hstar.graph.adj_verts us vs hp.2).2] at h1_edge
      obtain ⟨hlen1_ms, _⟩ := I.apexWitness_apex_edge_len_one M₂ hp.1 hp.2 hA
      change (Mstar.varphi us vs hp.1 hp.2).length = 1 at hlen1_ms
      have he_ms : s(Mstar.phi us, Mstar.phi vs) ∈ (Mstar.varphi us vs hp.1 hp.2).edges := by
        have hge := SimpleGraph.Walk.getElem_edges (p := Mstar.varphi us vs hp.1 hp.2) (i := 0) (by rw [SimpleGraph.Walk.length_edges]; omega)
        have h0 := SimpleGraph.Walk.getVert_zero (Mstar.varphi us vs hp.1 hp.2)
        have h1 := SimpleGraph.Walk.getVert_length (Mstar.varphi us vs hp.1 hp.2)
        rw [hlen1_ms] at h1; rw [h0, h1] at hge; rw [← hge]; exact List.getElem_mem _
      have hadj_ms : Mstar.realization.adj.Adj u w := ⟨(us, vs), hp, h1_edge ▸ he_ms⟩
      rwa [hMstar_adj_eq] at hadj_ms
    · rcases he_s _ he with ⟨c', d', hcd, ha', heP⟩ | ⟨v, hvC, hePat⟩ | heW
      · exact absurd (Finset.mem_union_right _ (I.diskExtVerts_mono W hℓstar_le_q1
          (pmin_edge_disk I W P_min hcd ha' ((P_min.M_G.varphi c' d' hcd ha').fst_mem_support_of_mem_edges heP)))) huNot
      · have hu_in := (pWalk v hvC).fst_mem_support_of_mem_edges hePat
        rw [hpWalk_supp hvC] at hu_in
        exact absurd (Finset.mem_union_left _ (I.patch_YG_sub_extRegion_verts W patch (kOf v hvC) hu_in)) huNot
      · have hadj_ms : Mstar.realization.adj.Adj u w := ⟨(us, vs), hp, heW⟩
        rwa [hMstar_adj_eq] at hadj_ms

/-! ## Part 3: Lemma 13.4 (`[FLPSZ, Lemma 13.4]`) -/

/-- **Lemma 13.4** (`[FLPSZ, Lemma 13.4]`, `lem:internalLayerTermFree`,
with explicit constants **`c = 33`**, **`c' = 13`**, **`η = 48 * (r + 2)`**, and **ZERO**
iso-invariance hypothesis on `S₁`):
Given a `μ`-redundancy stamp `s` for the `(η, lam)`-album (with `1 ≤ I.t`, `1 ≤ I.δ_star`,
`I.G.roots.card ≤ I.δ_star`, `h (2 * (I.δ_star + I.t)) < r`, `2 * (48 * (r + 2)) + 1 ≤ lam`,
`50 * (r + 5) ≤ lam`, `lam ∣ q`, `2 ^ (13 * I.δ_star ^ 2) * I.t < μ`) and ANY folio solution
`S₁ : FolioSolution I`, there exists a folio solution `S : FolioSolution I` such that for EVERY
`H ∈ InDeltaFolio I.δ_star I.G`:
1. `(S H hH).realization` avoids every vertex in every up-noose cell `W.cell r' c'` of `Frame[t]`
   for all `t ∈ {lam * s - 1, …, lam * s + (lam - 2 * η) - 2}`;
2. `(S H hH)` agrees with `(S₁ H hH)` on every branch vertex, realization vertex, and strictly
   exterior edge outside `I.extRegion W.verts ∪ I.diskExtVerts W (q - 1)`. -/
public theorem lemma_13_4 (I : FlpszInstance) {q lam μ s r : ℕ}
    (W : Workspace I.D.plane (2 * q))
    {h : ℕ → ℕ} (hProp92 : Proposition92Statement h)
    (ht : 1 ≤ I.t) (hδ : 1 ≤ I.δ_star) (hR : I.G.roots.card ≤ I.δ_star)
    (hr : h (2 * (I.δ_star + I.t)) < r)
    (hlam_eta : 2 * (48 * (r + 2)) + 1 ≤ lam)
    (hlam_r : 50 * (r + 5) ≤ lam)
    (hdvd : lam ∣ q)
    (hμ : 2 ^ (13 * I.δ_star ^ 2) * I.t < μ)
    (hstamp : I.IsRedundantStamp W lam (48 * (r + 2)) μ s)
    (S₁ : FolioSolution I) :
    ∃ S : FolioSolution I,
      ∀ H (hH : InDeltaFolio I.δ_star I.G H),
        (∀ x ∈ (S H hH).realization.verts,
          ∀ t, lam * s - 1 ≤ t → t + 1 < lam * s + (lam - 2 * (48 * (r + 2))) →
            ∀ (r' c' : Fin (2 * q)), Workspace.inFrame q t r' c' →
              Workspace.frameSide q t r' c' = .up → x ∉ W.cell r' c') ∧
        (∀ v ∈ H.graph.verts, (S₁ H hH).phi v ∉ I.extRegion W.verts ∪ I.diskExtVerts W (q - 1) →
          (S H hH).phi v = (S₁ H hH).phi v) ∧
        (∀ x ∈ (S H hH).realization.verts,
          x ∉ I.extRegion W.verts ∪ I.diskExtVerts W (q - 1) → x ∈ (S₁ H hH).realization.verts) ∧
        (∀ u w, (S H hH).realization.adj.Adj u w →
          u ∉ I.extRegion W.verts ∪ I.diskExtVerts W (q - 1) →
          w ∉ I.extRegion W.verts ∪ I.diskExtVerts W (q - 1) →
          (S₁ H hH).realization.adj.Adj u w) := by
  classical
  set η := 48 * (r + 2)
  have hbuild : ∀ H (hH : InDeltaFolio I.δ_star I.G H),
      ∃ M_new : RootedTopoMinor H I.G,
        (∀ x ∈ M_new.realization.verts,
          ∀ t, lam * s - 1 ≤ t → t + 1 < lam * s + (lam - 2 * η) →
            ∀ (r' c' : Fin (2 * q)), Workspace.inFrame q t r' c' →
              Workspace.frameSide q t r' c' = .up → x ∉ W.cell r' c') ∧
        (∀ v ∈ H.graph.verts, (S₁ H hH).phi v ∉ I.extRegion W.verts ∪ I.diskExtVerts W (q - 1) →
          M_new.phi v = (S₁ H hH).phi v) ∧
        (∀ x ∈ M_new.realization.verts,
          x ∉ I.extRegion W.verts ∪ I.diskExtVerts W (q - 1) → x ∈ (S₁ H hH).realization.verts) ∧
        (∀ u w, M_new.realization.adj.Adj u w →
          u ∉ I.extRegion W.verts ∪ I.diskExtVerts W (q - 1) →
          w ∉ I.extRegion W.verts ∪ I.diskExtVerts W (q - 1) →
          (S₁ H hH).realization.adj.Adj u w) := by
    intro H hH
    -- Step 1: Canonicalize `S₁` into an iso-invariant folio solution `S_iso` fixing `S_iso H hH = S₁ H hH`!
    obtain ⟨S_iso, hS_fix, hS_iso⟩ := PatchHelpers.iso_folio_fixing I S₁ H hH
    -- Step 2: Apply Observation 13.1 to find `j ∈ {s + 1, …, s + μ - 2}` with `S_iso` `(j * lam, lam - 1)`-terminal-free!
    obtain ⟨j, hj_lo, hj_hi, htf⟩ :=
      I.observation_13_1 W ht hδ hR (by omega) hdvd hstamp hμ S_iso hS_iso
    -- Arithmetic bounds for `ℓ = j * lam` and `d = lam - 1`:
    have hs1 : 1 ≤ s := hstamp.1
    have hμ_ge : 3 ≤ μ := by
      have h1 : 1 ≤ 2 ^ (13 * I.δ_star ^ 2) := Nat.one_le_pow _ _ (by omega)
      have : 2 ≤ 2 ^ (13 * I.δ_star ^ 2) := by
        have h2 : 1 ≤ 13 * I.δ_star ^ 2 := by nlinarith
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (13 * I.δ_star ^ 2) := Nat.pow_le_pow_right (by omega) h2
      nlinarith
    have hj1_le : j + 1 ≤ q / lam := by have := hstamp.2.1; omega
    have hj_mul_q : (j + 1) * lam ≤ q := by
      calc (j + 1) * lam ≤ (q / lam) * lam := Nat.mul_le_mul_right lam hj1_le
        _ = q := Nat.div_mul_cancel hdvd
    have hℓd : j * lam + (lam - 1) < q := by
      have : (j + 1) * lam = j * lam + lam := by ring
      omega
    have hdℓ : lam - 1 < j * lam := by
      have h2j : 2 ≤ j := by omega
      have : 2 * lam ≤ j * lam := Nat.mul_le_mul_right lam h2j
      omega
    have hℓ_lo : (s + 1) * lam ≤ j * lam := Nat.mul_le_mul_right lam hj_lo
    have hℓ_hi : j * lam < q := by omega
    have hℓ1 : 1 ≤ j * lam := by omega
    -- Step 3: Apply Lemma 11.6 to `S_iso` at `(j * lam, lam - 1)` to get `(j * lam, η)`-untangled `S₂`!
    obtain ⟨S₂, hunt₂, hext₂⟩ :=
      I.lemma_11_6 W hProp92 hℓd hdℓ hr (by omega) S_iso htf
    let M₂ := S₂ H hH
    have huntM₂ : I.IsWitnessUntangled W (j * lam) η M₂ := hunt₂ H hH
    obtain ⟨hphi₂, hv₂, he₂⟩ := hext₂ H hH
    rw [hS_fix] at hphi₂ hv₂ he₂
    -- Step 4: Obtain an `(j * lam, s)`-miniature `P_min` of `P = restrictPartial ... M₂` using Lemma 13.1 + redundancy stamp!
    set P := I.restrictPartial W hℓ1 hℓ_hi hH.1 M₂ huntM₂
    have hzoom_in : I.camera W (j * lam) η P ∈ I.snapshotCol W (j * lam) η := by
      simp only [snapshotCol, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨P, rfl⟩
    have hsmu_q : (s + μ - 1) * lam ≤ q := by
      calc (s + μ - 1) * lam ≤ (q / lam) * lam := Nat.mul_le_mul_right lam hstamp.2.1
        _ = q := Nat.div_mul_cancel hdvd
    have hj_le_end : j * lam ≤ (s + μ - 1) * lam - 1 := by
      have : j + 1 ≤ s + μ - 1 := by omega
      have h1 : (j + 1) * lam ≤ (s + μ - 1) * lam := Nat.mul_le_mul_right lam this
      have h2 : (j + 1) * lam = j * lam + lam := by ring
      omega
    have h1_pos : 1 ≤ (s + μ - 1) * lam := by
      have : 1 * 1 ≤ (s + μ - 1) * lam := Nat.mul_le_mul (by omega) (by omega)
      omega
    have hzoom_end : I.camera W (j * lam) η P ∈ I.album W lam η (s + μ - 1) :=
      I.snapshotCol_mono_le W hj_le_end (by omega) hzoom_in
    have hzoom_s : I.camera W (j * lam) η P ∈ I.album W lam η s := by
      rw [← hstamp.2.2 (s + μ - 1) (by omega) le_rfl]; exact hzoom_end
    simp only [album, snapshotCol, Finset.mem_filter, Finset.mem_univ, true_and] at hzoom_s
    obtain ⟨P_min, hmin⟩ := hzoom_s
    -- Step 5: Sew `P_min`, the `(lam - 2 * η)`-empty patch, and exterior `M₂` via `sew_witness_from_miniature`!
    obtain ⟨M_new, hnoUp, hphi_new, hv_new, he_new⟩ :=
      I.sew_witness_from_miniature W hs1 hlam_eta hℓ1 hℓ_lo hℓ_hi hH.1 M₂ huntM₂ P_min hmin
    have hband_sub : I.extRegion (W.frameBandVerts (j * lam) (lam - 1)) ⊆
        I.extRegion W.verts ∪ I.diskExtVerts W (q - 1) := fun z hz =>
      Finset.mem_union_left _ (I.extRegion_frameBand_sub_extRegion_verts W hz)
    refine ⟨M_new, hnoUp,
      fun v hv hnotW => (hphi_new v hv (by rw [hphi₂]; exact hnotW)).trans (congrFun hphi₂ v),
      fun x hx hnotW => hv₂ x (hv_new x hx hnotW) (fun h => hnotW (hband_sub h)),
      fun u w huw huNot hwNot => he₂ u w (he_new u w huw huNot hwNot) (fun ⟨h1, _⟩ => huNot (hband_sub h1))⟩
  choose S hS using hbuild
  exact ⟨S, hS⟩

/-! ## Part 4: Computable Apex-or-Folio Parameters & `GM22.hBound` Instantiations -/

@[expose] public section

/-- Computable `r` parameter for the apex-or-folio step of Lemma 14.1:
`flpszR h δ_star t = h (2 * (δ_star + t)) + 1`, guaranteeing `h (2 * (δ_star + t)) < flpszR h δ_star t`. -/
def flpszR (h : ℕ → ℕ) (δ_star t : ℕ) : ℕ :=
  h (2 * (δ_star + t)) + 1

/-- Computable `η = 48 * (r + 2)` parameter for the apex-or-folio step of Lemma 14.1. -/
def flpszEta (h : ℕ → ℕ) (δ_star t : ℕ) : ℕ :=
  48 * (flpszR h δ_star t + 2)

/-- Computable `λ = max (50 * (r + 5)) (2 * η + 3)` parameter for the apex-or-folio step of Lemma
14.1. -/
def flpszLambda (h : ℕ → ℕ) (δ_star t : ℕ) : ℕ :=
  max (50 * (flpszR h δ_star t + 5)) (2 * flpszEta h δ_star t + 3)

/-- Computable `μ = 2 ^ (13 * δ_star ^ 2) * t + 1` parameter for the apex-or-folio step of Lemma
14.1. -/
def flpszMu (δ_star t : ℕ) : ℕ :=
  2 ^ (13 * δ_star ^ 2) * t + 1

/-- Computable `q` parameter for the apex-or-folio step of Lemma 14.1: divisible by `flpszLambda`
and strictly exceeding the Lemma 13.2 pigeonhole threshold with `c = 33`. -/
def flpszQ (h : ℕ → ℕ) (δ_star t : ℕ) : ℕ :=
  let η := flpszEta h δ_star t
  let lam := flpszLambda h δ_star t
  let μ := flpszMu δ_star t
  lam * ((t + δ_star) ^ (33 * (t ^ 2 + t * δ_star)) * η ^ (33 * η) * (2 * μ) + μ)

end

/-- **Lemma 13.2 (apex-or-folio specialized form)**: automatically discharges all numerical
hypotheses at `q = flpszQ h I.δ_star I.t`, `lam = flpszLambda h I.δ_star I.t`,
`η = flpszEta h I.δ_star I.t`, `μ = flpszMu I.δ_star I.t`. -/
public theorem lemma_13_2_folioApex (I : FlpszInstance) {h : ℕ → ℕ}
    (W : Workspace I.D.plane (2 * flpszQ h I.δ_star I.t))
    (ht : 1 ≤ I.t) (hδ : 1 ≤ I.δ_star) (hR : I.G.roots.card ≤ I.δ_star) :
    ∃ s, I.IsRedundantStamp W (flpszLambda h I.δ_star I.t) (flpszEta h I.δ_star I.t)
      (flpszMu I.δ_star I.t) s := by
  have hlam_pos : 0 < flpszLambda h I.δ_star I.t := by
    unfold flpszLambda; exact lt_of_lt_of_le (by omega) (le_max_left _ _)
  have hdiv : flpszQ h I.δ_star I.t / flpszLambda h I.δ_star I.t =
      (I.t + I.δ_star) ^ (33 * (I.t ^ 2 + I.t * I.δ_star)) *
        (flpszEta h I.δ_star I.t) ^ (33 * flpszEta h I.δ_star I.t) *
        (2 * flpszMu I.δ_star I.t) + flpszMu I.δ_star I.t := by
    unfold flpszQ; exact Nat.mul_div_right _ hlam_pos
  exact I.lemma_13_2 W ht hδ (by unfold flpszEta; omega) hR (by omega)
    (by unfold flpszMu; omega) (dvd_mul_right _ _) (by rw [hdiv]; omega)

/-- **Lemma 13.4 (apex-or-folio specialized form)**: given ANY `μ`-redundancy stamp `s` (guaranteed
by `lemma_13_2_folioApex`) and ANY folio solution `S₁`, produces a folio solution `S` avoiding every
up-noose of `Frame[lam * s - 1 .. lam * s + (lam - 2 * η) - 2]` (in particular `Frame[lam * s - 1]`
and `Frame[lam * s]` since `3 ≤ lam - 2 * η`) and agreeing with `S₁` outside the workspace. -/
public theorem lemma_13_4_folioApex (I : FlpszInstance) {h : ℕ → ℕ}
    (hProp92 : Proposition92Statement h)
    (W : Workspace I.D.plane (2 * flpszQ h I.δ_star I.t))
    (ht : 1 ≤ I.t) (hδ : 1 ≤ I.δ_star) (hR : I.G.roots.card ≤ I.δ_star)
    {s : ℕ}
    (hstamp : I.IsRedundantStamp W (flpszLambda h I.δ_star I.t) (flpszEta h I.δ_star I.t)
      (flpszMu I.δ_star I.t) s)
    (S₁ : FolioSolution I) :
    ∃ S : FolioSolution I,
      ∀ H (hH : InDeltaFolio I.δ_star I.G H),
        (∀ x ∈ (S H hH).realization.verts,
          ∀ t, flpszLambda h I.δ_star I.t * s - 1 ≤ t →
            t + 1 < flpszLambda h I.δ_star I.t * s + (flpszLambda h I.δ_star I.t - 2 * flpszEta h I.δ_star I.t) →
            ∀ (r' c' : Fin (2 * flpszQ h I.δ_star I.t)), Workspace.inFrame (flpszQ h I.δ_star I.t) t r' c' →
              Workspace.frameSide (flpszQ h I.δ_star I.t) t r' c' = .up → x ∉ W.cell r' c') ∧
        (∀ v ∈ H.graph.verts,
          (S₁ H hH).phi v ∉ I.extRegion W.verts ∪ I.diskExtVerts W (flpszQ h I.δ_star I.t - 1) →
          (S H hH).phi v = (S₁ H hH).phi v) ∧
        (∀ x ∈ (S H hH).realization.verts,
          x ∉ I.extRegion W.verts ∪ I.diskExtVerts W (flpszQ h I.δ_star I.t - 1) →
          x ∈ (S₁ H hH).realization.verts) ∧
        (∀ u w, (S H hH).realization.adj.Adj u w →
          u ∉ I.extRegion W.verts ∪ I.diskExtVerts W (flpszQ h I.δ_star I.t - 1) →
          w ∉ I.extRegion W.verts ∪ I.diskExtVerts W (flpszQ h I.δ_star I.t - 1) →
          (S₁ H hH).realization.adj.Adj u w) :=
  I.lemma_13_4 W hProp92 ht hδ hR (by unfold flpszR; omega)
    (le_trans (by unfold flpszEta; omega) (le_max_right _ _))
    (le_max_left _ _) (dvd_mul_right _ _) (by unfold flpszMu; omega) hstamp S₁

/-- **`GM22.hBound`-instantiated Lemma 13.4 (apex-or-folio form)** (unconditional) combining
`lemma_13_2_folioApex` and `lemma_13_4_folioApex` at `h = GraphMinor.GM22.hBound`. -/
public theorem lemma_13_4_folioApex_GM22 (I : FlpszInstance)
    (W : Workspace I.D.plane (2 * flpszQ GraphMinor.GM22.hBound I.δ_star I.t))
    (ht : 1 ≤ I.t) (hδ : 1 ≤ I.δ_star) (hR : I.G.roots.card ≤ I.δ_star)
    (S₁ : FolioSolution I) :
    ∃ s,
      I.IsRedundantStamp W (flpszLambda GraphMinor.GM22.hBound I.δ_star I.t)
        (flpszEta GraphMinor.GM22.hBound I.δ_star I.t) (flpszMu I.δ_star I.t) s ∧
      ∃ S : FolioSolution I,
        ∀ H (hH : InDeltaFolio I.δ_star I.G H),
          (∀ x ∈ (S H hH).realization.verts,
            ∀ t, flpszLambda GraphMinor.GM22.hBound I.δ_star I.t * s - 1 ≤ t →
              t + 1 < flpszLambda GraphMinor.GM22.hBound I.δ_star I.t * s +
                (flpszLambda GraphMinor.GM22.hBound I.δ_star I.t - 2 * flpszEta GraphMinor.GM22.hBound I.δ_star I.t) →
              ∀ (r' c' : Fin (2 * flpszQ GraphMinor.GM22.hBound I.δ_star I.t)),
                Workspace.inFrame (flpszQ GraphMinor.GM22.hBound I.δ_star I.t) t r' c' →
                Workspace.frameSide (flpszQ GraphMinor.GM22.hBound I.δ_star I.t) t r' c' = .up →
                x ∉ W.cell r' c') ∧
          (∀ v ∈ H.graph.verts,
            (S₁ H hH).phi v ∉ I.extRegion W.verts ∪ I.diskExtVerts W (flpszQ GraphMinor.GM22.hBound I.δ_star I.t - 1) →
            (S H hH).phi v = (S₁ H hH).phi v) ∧
          (∀ x ∈ (S H hH).realization.verts,
            x ∉ I.extRegion W.verts ∪ I.diskExtVerts W (flpszQ GraphMinor.GM22.hBound I.δ_star I.t - 1) →
            x ∈ (S₁ H hH).realization.verts) ∧
          (∀ u w, (S H hH).realization.adj.Adj u w →
            u ∉ I.extRegion W.verts ∪ I.diskExtVerts W (flpszQ GraphMinor.GM22.hBound I.δ_star I.t - 1) →
            w ∉ I.extRegion W.verts ∪ I.diskExtVerts W (flpszQ GraphMinor.GM22.hBound I.δ_star I.t - 1) →
            (S₁ H hH).realization.adj.Adj u w) := by
  obtain ⟨s, hstamp⟩ := I.lemma_13_2_folioApex (h := GraphMinor.GM22.hBound) W ht hδ hR
  exact ⟨s, hstamp, I.lemma_13_4_folioApex MinorDecomp.proposition_9_2 W ht hδ hR hstamp S₁⟩

end FlpszInstance

end MinorDecomp
