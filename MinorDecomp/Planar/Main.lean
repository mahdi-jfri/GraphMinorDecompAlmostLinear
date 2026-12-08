module

public import MinorDecomp.Planar.Statement
public import MinorDecomp.Planar.Defs
public import MinorDecomp.Planar.Linkage
public import MinorDecomp.Planar.TangleTree
public import MinorDecomp.Planar.PlanarGrid
import MinorDecomp.Plane.EdgeOps
import MinorDecomp.Maps.Surfaces
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Leaf and Seymour (2015), Theorem 1.2 (Section 5 and derived forms)

This file completes the formalization of Theorem 1.2 of A. Leaf and P. Seymour,
*Tree-width and planar minors*, J. Combin. Theory Ser. B **111** (2015), 38–53:

> **1.2 (`leaf_seymour`).** For every simple planar graph `H` (`H.IsSimple`, `H.EmbedsIn 2 True`)
> and every valid graph `G` with `G.TreewidthGt (planarForcingBound H.n)` (where
> `planarForcingBound n = 2 ^ (15 * n) * n ^ (8 * n)`), `H` is a minor of `G` (`H.HasMinor G`).

## Proof structure

1. **Simple planar edge bound and spanning tree (`exists_planar_spanningTree`):**
   Given `H.IsSimple`, `3 ≤ H.n`, and `H.EmbedsIn 2 True` (a closed sphere map `M` with
   `M.eulerChar = 2`), we reduce `M` using `Map.contractEdge` and `Map.deleteEdge`
   (`MinorDecomp/Plane/EdgeOps.lean`) together with `Map.eulerChar_le_two`
   (`MinorDecomp/Maps/Surfaces.lean`) to a simple closed sphere map `M'` on exactly `H.n` vertices
   containing `H`. Every face of `M'` has length at least `3` (hence at least `6` flags), so
   `6 * F ≤ M'.F = 4 * E` and Euler's formula `V - E + F = 2` yields `E ≤ 3 * H.n - 6`. Taking
   any spanning tree `T₀` of the underlying graph of `M'` leaves at most `2 * H.n - 5` edges of
   `H` outside `T₀`.
2. **Tree inflation and `5.1` (`ls15_5_1`):**
   Given a simple graph `H` (`3 ≤ H.n`) that is a minor of `grid g g` and a spanning tree `T₀`
   on `H.n` vertices with `extra` non-tree edges of `H` (`m = extra.length - 1`), we inflate `T₀`
   into a tree `T` by attaching `ls15Coeff g H.n m i` pendant leaves to each endpoint of
   `extra[i]`, apply `ls15_4_3` (`TangleTree.lean`) to obtain a separation `(A, B)` left-containing
   `T` with `A ∩ B` linked in `G[B]`, apply `ls15_3_5` (`Linkage.lean`) to find pairwise
   vertex-disjoint `(A ∩ B)`-proper paths linking the leaf boundaries of each `extra[i]`, and merge
   each path (except its last vertex) and the corresponding leaf branches into an `H`-minor model
   in `G`.
3. **`5.2` (`ls15_5_2`), `5.3` (`ls15_5_3`), and `leaf_seymour`:**
   Combine `ls15_5_1`, `planar_hasMinor_grid` (`g = 2 * H.n`), `ls15_base_le_160`,
   `exists_planar_spanningTree`, `ls15_5_2_to_5_3`, and `leafSeymour_of_n_le_two`.
4. **Derived forms used by the paper:**
   - `grid_minor_of_treewidthGt`: `G.TreewidthGt (planarForcingBound (a * a)) → (grid a a).HasMinor G`.
   - `exists_treeDecomp_of_not_grid_minor`: contrapositive tree-decomposition form for square grids.
-/

namespace MinorDecomp

/-! ## Section 1: Simple sphere map reduction and Euler edge bound -/

/-- A simple graph `H` embedded in a closed sphere map `M` (`M.eulerChar = 2`). -/
private structure SphereEmbed (H : Graph) where
  M : Map
  hM : M.IsClosed
  hχ : M.eulerChar = 2
  φ : ℕ → Fin M.F
  ψ : Fin H.m → Fin M.F
  hφ_inj : ∀ u < H.n, ∀ v < H.n, M.SameVertex (φ u) (φ v) → u = v
  hψ_inj : ∀ i j : Fin H.m, M.SameEdge (ψ i) (ψ j) → i = j
  hψ_inc : ∀ j : Fin H.m, M.SameVertex (ψ j) (φ (H.edge j).1) ∧
    M.SameVertex (M.t0 (ψ j)) (φ (H.edge j).2)

/-- Every closed map has `V(M) ≤ 2 * E(M)` (each vertex has at least 2 flags `{x, t2 x}`). -/
private lemma card_vStep_le_two_mul_eStep {M : Map} (hM : M.IsClosed) :
    Nat.card (Quot M.vStep) ≤ 2 * Nat.card (Quot M.eStep) := by
  classical
  let _ : Fintype (Quot M.vStep) := Fintype.ofFinite _
  have hF : M.F = 4 * Nat.card (Quot M.eStep) := M.F_eq_four_mul_edges hM
  have hcard_fin : Fintype.card (Fin M.F) = M.F := Fintype.card_fin M.F
  have hfib : ∀ q : Quot M.vStep, 2 ≤ (Finset.univ.filter fun y : Fin M.F => Quot.mk M.vStep y = q).card := by
    intro q
    induction q using Quot.ind with
    | _ x =>
      have hsub : ({x, M.t2 x} : Finset (Fin M.F)) ⊆
          Finset.univ.filter fun y : Fin M.F => Quot.mk M.vStep y = Quot.mk M.vStep x := by
        intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ y, ?_⟩
        rcases hy with rfl | rfl
        · rfl
        · exact (M.sameVertex_t2 x).symm
      calc 2 = ({x, M.t2 x} : Finset (Fin M.F)).card := (Finset.card_pair (hM.t2_ne x).symm).symm
        _ ≤ _ := Finset.card_le_card hsub
  have hsum : 2 * Fintype.card (Quot M.vStep) ≤ Fintype.card (Fin M.F) := by
    calc 2 * Fintype.card (Quot M.vStep)
        = ∑ _q : Quot M.vStep, 2 := by simp [Nat.mul_comm]
      _ ≤ ∑ q : Quot M.vStep, (Finset.univ.filter fun y : Fin M.F => Quot.mk M.vStep y = q).card :=
          Finset.sum_le_sum fun q _ => hfib q
      _ = Fintype.card (Fin M.F) := by
          rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := Quot.mk M.vStep)
            (fun _ _ => Finset.mem_univ _)]
  rw [← Nat.card_eq_fintype_card, hcard_fin] at hsum
  omega

/-- If `E : SphereEmbed H`, then `H.n ≤ Nat.card (Quot E.M.vStep)`. -/
private lemma sphereEmbed_n_le_V {H : Graph} (E : SphereEmbed H) :
    H.n ≤ Nat.card (Quot E.M.vStep) := by
  classical
  let _ : Fintype (Quot E.M.vStep) := Fintype.ofFinite _
  have hinj : Function.Injective (fun u : Fin H.n => Quot.mk E.M.vStep (E.φ u.1)) :=
    fun u v h => Fin.ext (E.hφ_inj u.1 u.2 v.1 v.2 h)
  calc H.n = Fintype.card (Fin H.n) := (Fintype.card_fin H.n).symm
    _ ≤ Fintype.card (Quot E.M.vStep) := Fintype.card_le_of_injective _ hinj
    _ = Nat.card (Quot E.M.vStep) := (Nat.card_eq_fintype_card).symm

/-- If `M` is closed with `2 ≤ E(M)` and deleting `x` keeps a bypass path between remaining flags
at `v(x)` and `v(t0 x)`, then `M.deleteEdge x` is connected. -/
private lemma deleteEdge_connected_of_bypass {M : Map} (hM : M.IsClosed) (x : Fin M.F)
    (a b : Fin (M.deleteEdge x).F)
    (ha : M.SameVertex (M.deleteEdgeEquiv x a).1 x)
    (hb : M.SameVertex (M.deleteEdgeEquiv x b).1 (M.t0 x))
    (hab : Relation.EqvGen (M.deleteEdge x).step a b) :
    ∀ u v : Fin (M.deleteEdge x).F, Relation.EqvGen (M.deleteEdge x).step u v := by
  classical
  let M' := M.deleteEdge x
  let e := M.deleteEdgeEquiv x
  have hsv_to_step : ∀ u v : Fin M'.F, M'.SameVertex u v → Relation.EqvGen M'.step u v := by
    intro u v huv
    have heqv := Map.sameVertex_iff_eqvGen.mp huv
    clear huv
    induction heqv with
    | rel _ _ h =>
      rcases h with rfl | rfl
      · exact Relation.EqvGen.rel _ _ (Or.inr (Or.inl rfl))
      · exact Relation.EqvGen.rel _ _ (Or.inr (Or.inr rfl))
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans _ _ _ ih2
  let rep : Fin M.F → Fin M'.F := fun w =>
    if hw : ¬ M.SameEdge x w then e.symm ⟨w, hw⟩
    else if M.SameVertex w x then a else b
  have hrep_sv : ∀ w : Fin M.F, M.SameVertex (e (rep w)).1 w := by
    intro w
    by_cases h1 : ¬ M.SameEdge x w
    · have hr : rep w = e.symm ⟨w, h1⟩ := by simp [rep, h1]
      rw [hr, e.apply_symm_apply]; exact M.sameVertex_refl w
    · by_cases h2 : M.SameVertex w x
      · have hr : rep w = a := by simp [rep, h1, h2]
        rw [hr]; exact ha.trans h2.symm
      · have hr : rep w = b := by simp [rep, h1, h2]
        rw [hr]
        have hse : M.SameEdge x w := not_not.mp h1
        have hw_t0 : M.SameVertex w (M.t0 x) := by
          rcases (M.sameEdge_iff hM).mp hse with hw' | hw' | hw' | hw'
          · exact absurd (hw' ▸ M.sameVertex_refl x) h2
          · rw [hw']; exact M.sameVertex_refl (M.t0 x)
          · exact absurd (hw' ▸ (M.sameVertex_t2 x).symm) h2
          · rw [hw', hM.t0_t2]; exact (M.sameVertex_t2 (M.t0 x)).symm
        exact hb.trans hw_t0.symm
  have hrep_step : ∀ w₁ w₂ : Fin M.F, M.step w₁ w₂ →
      Relation.EqvGen M'.step (rep w₁) (rep w₂) := by
    intro w₁ w₂ hstep
    rcases hstep with rfl | rfl | rfl
    · by_cases hw : ¬ M.SameEdge x w₁
      · have hw' : ¬ M.SameEdge x (M.t0 w₁) := fun h => hw (h.trans (M.sameEdge_t0 w₁).symm)
        have h1 : rep w₁ = e.symm ⟨w₁, hw⟩ := by simp [rep, hw]
        have h2 : rep (M.t0 w₁) = M'.t0 (rep w₁) := by
          apply e.injective
          apply Subtype.ext
          rw [Map.deleteEdgeEquiv_t0, h1, e.apply_symm_apply]
          simp [rep, hw']
        rw [h2]
        exact Relation.EqvGen.rel _ _ (Or.inl rfl)
      · have h1 : rep w₁ = a ∨ rep w₁ = b := by
          simp only [rep, hw, ↓reduceDIte]
          split_ifs <;> simp
        have h2 : rep (M.t0 w₁) = a ∨ rep (M.t0 w₁) = b := by
          have hw' : ¬ ¬ M.SameEdge x (M.t0 w₁) := not_not.mpr ((not_not.mp hw).trans (M.sameEdge_t0 w₁))
          simp only [rep, hw', ↓reduceDIte]
          split_ifs <;> simp
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2]
        · exact Relation.EqvGen.refl _
        · exact hab
        · exact hab.symm
        · exact Relation.EqvGen.refl _
    · have hsv : M.SameVertex (e (rep w₁)).1 (e (rep (M.t1 w₁))).1 :=
        ((hrep_sv w₁).trans (M.sameVertex_t1 w₁)).trans (hrep_sv (M.t1 w₁)).symm
      exact hsv_to_step _ _ ((Map.deleteEdge_sameVertex_iff hM x _ _).mpr hsv)
    · have hsv : M.SameVertex (e (rep w₁)).1 (e (rep (M.t2 w₁))).1 :=
        ((hrep_sv w₁).trans (M.sameVertex_t2 w₁)).trans (hrep_sv (M.t2 w₁)).symm
      exact hsv_to_step _ _ ((Map.deleteEdge_sameVertex_iff hM x _ _).mpr hsv)
  have hrep_eqv : ∀ w₁ w₂ : Fin M.F, Relation.EqvGen M.step w₁ w₂ →
      Relation.EqvGen M'.step (rep w₁) (rep w₂) := by
    intro w₁ w₂ heqv
    induction heqv with
    | rel _ _ h => exact hrep_step _ _ h
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans _ _ _ ih2
  intro u v
  have hru : rep (e u).1 = u := by
    dsimp only [rep]
    split
    · exact e.symm_apply_apply u
    · exact absurd (e u).2 ‹_›
  have hrv : rep (e v).1 = v := by
    dsimp only [rep]
    split
    · exact e.symm_apply_apply v
    · exact absurd (e v).2 ‹_›
  rw [← hru, ← hrv]
  exact hrep_eqv _ _ (hM.2.2.2.2 (e u).1 (e v).1)

/-- On the sphere (`M.eulerChar = 2`), any non-pendant edge whose deletion stays connected has
two distinct faces on its two sides (`¬ M.SameFace x (M.t2 x)`). -/
private lemma not_sameFace_of_deleteEdge_connected {M : Map} (hM : M.IsClosed)
    (hχ : M.eulerChar = 2) (x : Fin M.F) (hE2 : 2 ≤ Nat.card (Quot M.eStep))
    (hnp0 : M.t1 x ≠ M.t2 x) (hnp1 : M.t1 (M.t0 x) ≠ M.t0 (M.t2 x))
    (hconn : ∀ a b, Relation.EqvGen (M.deleteEdge x).step a b) :
    ¬ M.SameFace x (M.t2 x) := by
  intro hsf
  have hori : M.IsOrientable := Map.isOrientable_of_eulerChar_eq_two hM hχ
  rcases hM.sameFace_iff_orbits.mp hsf with horb | horb
  · exact Map.not_isOrientable_of_sameFaceOrbit_t2 horb hori
  · obtain ⟨hc', _, _, hχ'⟩ := Map.deleteEdge_of_sameFaceOrbit_t0 hM x hE2 hnp0 hnp1 horb hconn
    have hle := Map.eulerChar_le_two hc'
    omega

/-- Reduce any sphere embedding of a simple graph `H` (`3 ≤ H.n`) to a **simple** closed sphere
map on exactly `H.n` vertices (no dummy vertices, no loops, no parallel edges). -/
private lemma reduce_to_simple_sphereEmbed {H : Graph} (hH : H.IsSimple) (hh : 3 ≤ H.n)
    (E₀ : SphereEmbed H) :
    ∃ E : SphereEmbed H,
      Nat.card (Quot E.M.vStep) = H.n ∧
      (∀ x : Fin E.M.F, ¬ E.M.SameVertex x (E.M.t0 x)) ∧
      (∀ x y : Fin E.M.F, E.M.SameVertex x y → E.M.SameVertex (E.M.t0 x) (E.M.t0 y) →
        E.M.SameEdge x y) := by
  classical
  suffices hind : ∀ (n : ℕ) (E : SphereEmbed H), E.M.F ≤ n →
      ∃ E' : SphereEmbed H,
        Nat.card (Quot E'.M.vStep) = H.n ∧
        (∀ x : Fin E'.M.F, ¬ E'.M.SameVertex x (E'.M.t0 x)) ∧
        (∀ x y : Fin E'.M.F, E'.M.SameVertex x y → E'.M.SameVertex (E'.M.t0 x) (E'.M.t0 y) →
          E'.M.SameEdge x y) from
    hind E₀.M.F E₀ le_rfl
  intro n
  induction n with
  | zero =>
    intro E hle
    have := E.hM.1
    omega
  | succ n ih =>
    intro E hle
    let M := E.M
    let _ : Fintype (Quot M.vStep) := Fintype.ofFinite _
    have hM : M.IsClosed := E.hM
    have hV_ge : H.n ≤ Nat.card (Quot M.vStep) := sphereEmbed_n_le_V E
    have hE2 : 2 ≤ Nat.card (Quot M.eStep) := by
      have h2 := card_vStep_le_two_mul_eStep hM
      omega
    -- Case 1: there is an unlabeled (dummy) vertex (`H.n < V(M)`). Contract an edge joining an
    -- `H`-vertex to a dummy vertex!
    by_cases hV_gt : H.n < Nat.card (Quot M.vStep)
    · let isHVert : Fin M.F → Prop := fun z => ∃ u < H.n, M.SameVertex z (E.φ u)
      have hex_dummy : ∃ w : Fin M.F, ¬ isHVert w := by
        by_contra hall; push Not at hall
        have hsurj : Function.Surjective (fun u : Fin H.n => Quot.mk M.vStep (E.φ u.1)) := by
          intro q
          induction q using Quot.ind with
          | _ w =>
            obtain ⟨u, hu, hsw⟩ := hall w
            exact ⟨⟨u, hu⟩, hsw.symm⟩
        have hleV : Fintype.card (Quot M.vStep) ≤ Fintype.card (Fin H.n) :=
          Fintype.card_le_of_surjective _ hsurj
        rw [← Nat.card_eq_fintype_card, Fintype.card_fin] at hleV
        omega
      obtain ⟨w₀, hw₀⟩ := hex_dummy
      -- Walk along `M.step` from `E.φ 0` (an `H`-vertex) to `w₀` (a dummy vertex) to find a bridge `x`.
      have hstep_symm : ∀ a b : Fin M.F, M.step a b → M.step b a := by
        intro a b h
        rcases h with rfl | rfl | rfl
        · exact Or.inl (hM.t0_t0 a).symm
        · exact Or.inr (Or.inl (hM.t1_t1 a).symm)
        · exact Or.inr (Or.inr (hM.t2_t2 a).symm)
      have hbridge_ex : ∃ x : Fin M.F, isHVert x ∧ ¬ isHVert (M.t0 x) := by
        have hrec : ∀ a b : Fin M.F, Relation.EqvGen M.step a b →
            (isHVert a → ¬ isHVert b → ∃ x : Fin M.F, isHVert x ∧ ¬ isHVert (M.t0 x)) ∧
            (isHVert b → ¬ isHVert a → ∃ x : Fin M.F, isHVert x ∧ ¬ isHVert (M.t0 x)) := by
          intro a b heqv
          induction heqv with
          | rel a b h =>
            constructor
            · intro ha hnb
              rcases h with rfl | rfl | rfl
              · exact ⟨a, ha, hnb⟩
              · exact absurd (let ⟨u, hu, hsu⟩ := ha; ⟨u, hu, (M.sameVertex_t1 a).symm.trans hsu⟩) hnb
              · exact absurd (let ⟨u, hu, hsu⟩ := ha; ⟨u, hu, (M.sameVertex_t2 a).symm.trans hsu⟩) hnb
            · intro hb hna
              rcases hstep_symm a b h with h1 | h2 | h3
              · exact ⟨b, hb, h1 ▸ hna⟩
              · exact absurd (let ⟨u, hu, hsu⟩ := hb; ⟨u, hu, (h2 ▸ (M.sameVertex_t1 b).symm).trans hsu⟩) hna
              · exact absurd (let ⟨u, hu, hsu⟩ := hb; ⟨u, hu, (h3 ▸ (M.sameVertex_t2 b).symm).trans hsu⟩) hna
          | refl a => exact ⟨fun ha hna => absurd ha hna, fun ha hna => absurd ha hna⟩
          | symm a b _ ih => exact ⟨ih.2, ih.1⟩
          | trans a c b _ _ ih1 ih2 =>
            refine ⟨fun ha hnb => ?_, fun hb hna => ?_⟩
            · by_cases hc : isHVert c; exact ih2.1 hc hnb; exact ih1.1 ha hc
            · by_cases hc : isHVert c; exact ih1.2 hc hna; exact ih2.2 hb hc
        exact (hrec (E.φ 0) w₀ (hM.2.2.2.2 (E.φ 0) w₀)).1 ⟨0, by omega, M.sameVertex_refl _⟩ hw₀
      obtain ⟨x, ⟨u₀, hu₀, hxu₀⟩, hnot_t0⟩ := hbridge_ex
      have hnl : ¬ M.SameVertex x (M.t0 x) := fun h => hnot_t0 ⟨u₀, hu₀, h.symm.trans hxu₀⟩
      obtain ⟨hc', _, hcv', _, hχ', _⟩ := Map.contractEdge_of_nonLoop hM x hE2 hnl
      let M' := M.contractEdge x
      let e := M.contractEdgeEquiv x
      -- Find a remaining flag `y₀` adjacent to edge `x` (so `y₀` lies in the merged vertex of `u₀`)!
      have hex_y₀ : ∃ y₀ : Fin M'.F, M.SameVertex x (e y₀).1 ∨ M.SameVertex (M.t0 x) (e y₀).1 := by
        have hF'_pos : 0 < M'.F := hc'.1
        let z₀ : Fin M'.F := ⟨0, hF'_pos⟩
        have hrec : ∀ a b : Fin M.F, Relation.EqvGen M.step a b →
            (M.SameEdge x a → ¬ M.SameEdge x b →
              ∃ y : Fin M.F, ¬ M.SameEdge x y ∧ (M.SameVertex x y ∨ M.SameVertex (M.t0 x) y)) ∧
            (M.SameEdge x b → ¬ M.SameEdge x a →
              ∃ y : Fin M.F, ¬ M.SameEdge x y ∧ (M.SameVertex x y ∨ M.SameVertex (M.t0 x) y)) := by
          intro a b heqv
          induction heqv with
          | rel a b h =>
            have hsame : ∀ c d : Fin M.F, M.step c d → M.SameEdge x c → ¬ M.SameEdge x d →
                ∃ y : Fin M.F, ¬ M.SameEdge x y ∧ (M.SameVertex x y ∨ M.SameVertex (M.t0 x) y) := by
              intro c d hcd hsc hnd
              rcases hcd with rfl | rfl | rfl
              · exact absurd (hsc.trans (M.sameEdge_t0 c)) hnd
              · refine ⟨M.t1 c, hnd, ?_⟩
                rcases (M.sameEdge_iff hM).mp hsc with hc | hc | hc | hc
                · rw [hc]; exact Or.inl (M.sameVertex_t1 x)
                · rw [hc]; exact Or.inr (M.sameVertex_t1 (M.t0 x))
                · rw [hc]; exact Or.inl ((M.sameVertex_t2 x).trans (M.sameVertex_t1 (M.t2 x)))
                · rw [hc]; exact Or.inr ((by rw [hM.t0_t2]; exact M.sameVertex_t2 (M.t0 x) :
                    M.SameVertex (M.t0 x) (M.t0 (M.t2 x))).trans (M.sameVertex_t1 _))
              · exact absurd (hsc.trans (M.sameEdge_t2 c)) hnd
            exact ⟨hsame a b h, hsame b a (hstep_symm a b h)⟩
          | refl _ => exact ⟨fun h hn => absurd h hn, fun h hn => absurd h hn⟩
          | symm _ _ _ ih => exact ⟨ih.2, ih.1⟩
          | trans a c b _ _ ih1 ih2 =>
            refine ⟨fun ha hnb => ?_, fun hb hna => ?_⟩
            · by_cases hc : M.SameEdge x c; exact ih2.1 hc hnb; exact ih1.1 ha hc
            · by_cases hc : M.SameEdge x c; exact ih1.2 hc hna; exact ih2.2 hb hc
        obtain ⟨y, hy_ne, hy_sv⟩ := (hrec x (e z₀).1 (hM.2.2.2.2 x (e z₀).1)).1 (M.sameEdge_refl x) (e z₀).2
        exact ⟨e.symm ⟨y, hy_ne⟩, by simpa only [e.apply_symm_apply] using hy_sv⟩
      obtain ⟨y₀, hy₀⟩ := hex_y₀
      have hψ_notx : ∀ j : Fin H.m, ¬ M.SameEdge x (E.ψ j) := by
        intro j hse
        have he := hH.1 (H.edge j) (List.getElem_mem j.2)
        have ht0_isH : isHVert (M.t0 x) := by
          rcases (M.sameEdge_iff hM).mp hse with h | h | h | h
          · exact ⟨(H.edge j).2, he.2, by rw [← h]; exact (E.hψ_inc j).2⟩
          · exact ⟨(H.edge j).1, he.1, by rw [← h]; exact (E.hψ_inc j).1⟩
          · exact ⟨(H.edge j).2, he.2, by
              have : M.t0 x = M.t2 (M.t0 (E.ψ j)) := by
                rw [h, hM.t0_t2, hM.t2_t2]
              rw [this]; exact (M.sameVertex_t2 _).symm.trans (E.hψ_inc j).2⟩
          · exact ⟨(H.edge j).1, he.1, by
              have : M.t0 x = M.t2 (E.ψ j) := by
                rw [h, hM.t0_t2, hM.t2_t2]
              rw [this]; exact (M.sameVertex_t2 _).symm.trans (E.hψ_inc j).1⟩
        exact hnot_t0 ht0_isH
      have hφ_notx : ∀ u < H.n, u ≠ u₀ → ¬ M.SameEdge x (E.φ u) := by
        intro u hu hne hse
        rcases (M.sameEdge_iff hM).mp hse with h | h | h | h
        · exact hne (E.hφ_inj u hu u₀ hu₀ (h ▸ hxu₀))
        · exact hnot_t0 ⟨u, hu, h ▸ M.sameVertex_refl _⟩
        · exact hne (E.hφ_inj u hu u₀ hu₀ ((h ▸ (M.sameVertex_t2 x).symm).trans hxu₀))
        · exact hnot_t0 ⟨u, hu, by rw [h, hM.t0_t2]; exact M.sameVertex_t2 _⟩
      let φ' : ℕ → Fin M'.F := fun u =>
        if h : u < H.n ∧ u ≠ u₀ then e.symm ⟨E.φ u, hφ_notx u h.1 h.2⟩ else y₀
      let ψ' : Fin H.m → Fin M'.F := fun j => e.symm ⟨E.ψ j, hψ_notx j⟩
      have hφ'_sv : ∀ u < H.n, ∀ z : Fin M'.F,
          M'.SameVertex z (φ' u) ↔
            if u = u₀ then M.SameVertex x (e z).1 ∨ M.SameVertex (M.t0 x) (e z).1
            else M.SameVertex (e z).1 (E.φ u) := by
        intro u hu z
        by_cases hu0 : u = u₀
        · subst hu0
          have hφu : φ' u = y₀ := by simp [φ']
          rw [hφu, ite_eq_left_iff.mpr (fun h => absurd rfl h), hcv']
          rcases hy₀ with h1 | h1
          · constructor
            · rintro (h | ⟨h, _⟩ | ⟨h, _⟩)
              · exact Or.inl (h1.trans h.symm)
              · exact Or.inl h
              · exact Or.inr h
            · rintro (h | h)
              · exact Or.inl (h.symm.trans h1)
              · exact Or.inr (Or.inr ⟨h, h1⟩)
          · constructor
            · rintro (h | ⟨h, _⟩ | ⟨h, _⟩)
              · exact Or.inr (h1.trans h.symm)
              · exact Or.inl h
              · exact Or.inr h
            · rintro (h | h)
              · exact Or.inr (Or.inl ⟨h, h1⟩)
              · exact Or.inl (h.symm.trans h1)
        · have hφu : φ' u = e.symm ⟨E.φ u, hφ_notx u hu hu0⟩ := by simp [φ', hu, hu0]
          rw [hφu, ite_eq_right_iff.mpr (fun h => absurd h hu0), hcv', e.apply_symm_apply]
          have hnx : ¬ M.SameVertex x (E.φ u) := fun h => hu0 (E.hφ_inj u hu u₀ hu₀ (h.symm.trans hxu₀))
          have hnt0 : ¬ M.SameVertex (M.t0 x) (E.φ u) := fun h => hnot_t0 ⟨u, hu, h⟩
          constructor
          · rintro (h | ⟨_, h⟩ | ⟨_, h⟩)
            · exact h
            · exact absurd h hnt0
            · exact absurd h hnx
          · exact Or.inl
      let E' : SphereEmbed H := {
        M := M'
        hM := hc'
        hχ := hχ'.trans E.hχ
        φ := φ'
        ψ := ψ'
        hφ_inj := fun u hu v hv hsv => by
          rw [hφ'_sv v hv (φ' u)] at hsv
          by_cases hv0 : v = u₀
          · subst hv0
            rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)] at hsv
            by_cases hu0 : u = v
            · exact hu0
            · have hφu : (e (φ' u)).1 = E.φ u := by simp [φ', hu, hu0]
              rw [hφu] at hsv
              rcases hsv with h | h
              · exact E.hφ_inj u hu v hv (h.symm.trans hxu₀)
              · exact absurd ⟨u, hu, h⟩ hnot_t0
          · rw [ite_eq_right_iff.mpr (fun h => absurd h hv0)] at hsv
            by_cases hu0 : u = u₀
            · subst hu0
              have hφu : φ' u = y₀ := by simp [φ']
              rw [hφu] at hsv
              rcases hy₀ with h1 | h1
              · exact E.hφ_inj u hu v hv (hxu₀.symm.trans (h1.trans hsv))
              · exact absurd ⟨v, hv, h1.trans hsv⟩ hnot_t0
            · have hφu : (e (φ' u)).1 = E.φ u := by simp [φ', hu, hu0]
              rw [hφu] at hsv
              exact E.hφ_inj u hu v hv hsv
        hψ_inj := fun i j hse => by
          have h1 := (Map.contractEdge_sameEdge_iff hM x (ψ' i) (ψ' j)).mp hse
          have hi : (M.contractEdgeEquiv x (ψ' i)).1 = E.ψ i := by
            change (e (e.symm ⟨E.ψ i, hψ_notx i⟩)).1 = E.ψ i; rw [e.apply_symm_apply]
          have hj : (M.contractEdgeEquiv x (ψ' j)).1 = E.ψ j := by
            change (e (e.symm ⟨E.ψ j, hψ_notx j⟩)).1 = E.ψ j; rw [e.apply_symm_apply]
          rw [hi, hj] at h1
          exact E.hψ_inj i j h1
        hψ_inc := fun j => by
          have he := hH.1 (H.edge j) (List.getElem_mem j.2)
          constructor
          · rw [hφ'_sv (H.edge j).1 he.1 (ψ' j)]
            have heψ : (e (ψ' j)).1 = E.ψ j := by
              change (e (e.symm ⟨E.ψ j, hψ_notx j⟩)).1 = E.ψ j; rw [e.apply_symm_apply]
            rw [heψ]
            split_ifs with h1
            · exact Or.inl (hxu₀.trans (h1 ▸ (E.hψ_inc j).1.symm))
            · exact (E.hψ_inc j).1
          · rw [hφ'_sv (H.edge j).2 he.2 (M'.t0 (ψ' j))]
            have heψ : (e (M'.t0 (ψ' j))).1 = M.t0 (E.ψ j) := by
              change (M.contractEdgeEquiv x ((M.contractEdge x).t0 (ψ' j))).1 = M.t0 (E.ψ j)
              rw [Map.contractEdgeEquiv_t0]
              change M.t0 (e (e.symm ⟨E.ψ j, hψ_notx j⟩)).1 = M.t0 (E.ψ j)
              rw [e.apply_symm_apply]
            rw [heψ]
            split_ifs with h2
            · exact Or.inl (hxu₀.trans (h2 ▸ (E.hψ_inc j).2.symm))
            · exact (E.hψ_inc j).2
      }
      have hF' : E'.M.F ≤ n := by
        have h4 : M'.F + 4 = M.F := Map.contractEdge_F_add_four hM x
        change M'.F ≤ n
        have hleM : M.F ≤ n + 1 := hle
        omega
      exact ih E' hF'
    · have hV_eq : Nat.card (Quot M.vStep) = H.n := by omega
      -- Every flag `z` of `M` now belongs to some `H`-vertex (`u < H.n`)!
      have hcov : ∀ z : Fin M.F, ∃ u < H.n, M.SameVertex z (E.φ u) := by
        intro z
        have hinj : Function.Injective (fun u : Fin H.n => Quot.mk M.vStep (E.φ u.1)) :=
          fun u v h => Fin.ext (E.hφ_inj u.1 u.2 v.1 v.2 h)
        have hbij : Function.Bijective (fun u : Fin H.n => Quot.mk M.vStep (E.φ u.1)) :=
          (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by
            rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hV_eq]⟩
        obtain ⟨u, hu⟩ := hbij.2 (Quot.mk M.vStep z)
        exact ⟨u.1, u.2, hu.symm⟩
      -- Helper: deleting a non-`H`, non-pendant edge `x` whose deletion stays connected preserves `SphereEmbed H`!
      have hdel_step : ∀ (x : Fin M.F),
          (∀ j : Fin H.m, ¬ M.SameEdge x (E.ψ j)) →
          (M.t1 x ≠ M.t2 x) → (M.t1 (M.t0 x) ≠ M.t0 (M.t2 x)) →
          (∀ a b, Relation.EqvGen (M.deleteEdge x).step a b) →
          ∃ E' : SphereEmbed H, E'.M.F ≤ n := by
        intro x hnotH hnp0 hnp1 hconn
        have hnf : ¬ M.SameFace x (M.t2 x) :=
          not_sameFace_of_deleteEdge_connected hM E.hχ x hE2 hnp0 hnp1 hconn
        obtain ⟨hc', _, _, _, hχ', _⟩ := Map.deleteEdge_of_not_sameFace hM x hE2 hnf
        let M' := M.deleteEdge x
        let e := M.deleteEdgeEquiv x
        -- Every vertex of `M` still has a remaining flag (since `x` is non-pendant!).
        have hex_rem : ∀ w : Fin M.F, ∃ y : Fin M'.F, M.SameVertex (e y).1 w := by
          intro w
          by_cases hse : M.SameEdge x w
          · -- `w` is at `v(x)` or `v(t0 x)`; use `M.t1 x` or `M.t1 (M.t0 x)` (or loop case: find any non-`x` flag at `v(x)`)!
            have hrem_v : ∀ z : Fin M.F, M.t1 z ≠ M.t2 z →
                ∃ y : Fin M.F, ¬ M.SameEdge x y ∧ M.SameVertex y z := by
              intro z hz_np
              by_contra hnone; push Not at hnone
              have hsub_se : ∀ y : Fin M.F, M.SameVertex y z → M.SameEdge x y := fun y hy =>
                by_contra fun hne => hnone y hne hy
              -- Since `M` is connected and `V(M) ≥ 3`, pick a flag `u` NOT in `v(x)` and NOT in `v(t0 x)`!
              have hex_other : ∃ u : Fin M.F, ¬ M.SameVertex u x ∧ ¬ M.SameVertex u (M.t0 x) := by
                obtain ⟨u₁, hu₁, h1⟩ := hcov x
                obtain ⟨u₂, hu₂, h2⟩ := hcov (M.t0 x)
                have hex3 : ∃ u₃ < H.n, u₃ ≠ u₁ ∧ u₃ ≠ u₂ := by
                  by_cases h0 : 0 ≠ u₁ ∧ 0 ≠ u₂; exact ⟨0, by omega, h0⟩
                  by_cases h1' : 1 ≠ u₁ ∧ 1 ≠ u₂; exact ⟨1, by omega, h1'⟩
                  exact ⟨2, by omega, by omega, by omega⟩
                obtain ⟨u₃, hu₃, h31, h32⟩ := hex3
                exact ⟨E.φ u₃, fun h => h31 (E.hφ_inj u₃ hu₃ u₁ hu₁ (h.trans h1)),
                  fun h => h32 (E.hφ_inj u₃ hu₃ u₂ hu₂ (h.trans h2))⟩
              obtain ⟨u, hux, hut0⟩ := hex_other
              -- Walk from `z` to `u` along `M.step`: first step leaving `v(z)` MUST be a `t0`-step from some `w ∈ v(z)`!
              -- Since `w ∈ v(z)` ⇒ `M.SameEdge x w`, `M.t0 w` is also in `SameEdge x`!
              -- If `M.SameVertex x (M.t0 x)` (loop), then `M.t0 w ∈ v(z)`, so we can NEVER leave `v(z)`!
              -- If `¬ M.SameVertex x (M.t0 x)`, then `M.t1 z ∈ v(z)` is in `SameEdge x` AND at `v(z)`, so `M.t1 z ∈ {z, M.t2 z}` (contradicting `t1_ne` and `hz_np`)!
              by_cases hloop : M.SameVertex x (M.t0 x)
              · have hclosed : ∀ a b : Fin M.F, Relation.EqvGen M.step a b →
                    (M.SameVertex a z ↔ M.SameVertex b z) := by
                  intro a b heqv
                  induction heqv with
                  | rel a b h =>
                    rcases h with rfl | rfl | rfl
                    · constructor <;> intro ha
                      · have hse' : M.SameEdge x a := hsub_se a ha
                        have hsv_a : M.SameVertex a (M.t0 a) := by
                          rcases (M.sameEdge_iff hM).mp hse' with ha' | ha' | ha' | ha'
                          · rw [ha']; exact hloop
                          · rw [ha', hM.t0_t0]; exact hloop.symm
                          · rw [ha', hM.t0_t2]; exact (M.sameVertex_t2 x).symm.trans (hloop.trans (M.sameVertex_t2 (M.t0 x)))
                          · rw [ha', hM.t0_t0]
                            have ht : M.SameVertex (M.t0 (M.t2 x)) (M.t0 x) := by
                              rw [hM.t0_t2]; exact (M.sameVertex_t2 (M.t0 x)).symm
                            exact ht.trans (hloop.symm.trans (M.sameVertex_t2 x))
                        exact hsv_a.symm.trans ha
                      · have hse' : M.SameEdge x (M.t0 a) := hsub_se (M.t0 a) ha
                        have hsv_a : M.SameVertex a (M.t0 a) := by
                          have hse0 : M.SameEdge x a := by
                            have := hse'.trans (M.sameEdge_t0 (M.t0 a)); rwa [hM.t0_t0] at this
                          rcases (M.sameEdge_iff hM).mp hse0 with ha' | ha' | ha' | ha'
                          · rw [ha']; exact hloop
                          · rw [ha', hM.t0_t0]; exact hloop.symm
                          · rw [ha', hM.t0_t2]; exact (M.sameVertex_t2 x).symm.trans (hloop.trans (M.sameVertex_t2 (M.t0 x)))
                          · rw [ha', hM.t0_t0]
                            have ht : M.SameVertex (M.t0 (M.t2 x)) (M.t0 x) := by
                              rw [hM.t0_t2]; exact (M.sameVertex_t2 (M.t0 x)).symm
                            exact ht.trans (hloop.symm.trans (M.sameVertex_t2 x))
                        exact hsv_a.trans ha
                    · exact ⟨fun ha => (M.sameVertex_t1 a).symm.trans ha, fun hb => (M.sameVertex_t1 a).trans hb⟩
                    · exact ⟨fun ha => (M.sameVertex_t2 a).symm.trans ha, fun hb => (M.sameVertex_t2 a).trans hb⟩
                  | refl _ => exact Iff.rfl
                  | symm _ _ _ ih => exact ih.symm
                  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
                have huz : M.SameVertex u z := (hclosed z u (hM.2.2.2.2 z u)).mp (M.sameVertex_refl z)
                have hzx : M.SameVertex z x := by
                  rcases (M.sameEdge_iff hM).mp (hsub_se z (M.sameVertex_refl z)) with hz' | hz' | hz' | hz'
                  · rw [hz']; exact M.sameVertex_refl x
                  · rw [hz']; exact hloop.symm
                  · rw [hz']; exact (M.sameVertex_t2 x).symm
                  · rw [hz', hM.t0_t2]; exact (M.sameVertex_t2 (M.t0 x)).symm.trans hloop.symm
                exact hux (huz.trans hzx)
              · have hse_t1 : M.SameEdge x (M.t1 z) := hsub_se (M.t1 z) (M.sameVertex_t1 z).symm
                have hse_z : M.SameEdge x z := hsub_se z (M.sameVertex_refl z)
                have hsv_t1 : M.SameVertex z (M.t1 z) := M.sameVertex_t1 z
                have ht20 : M.SameVertex (M.t0 (M.t2 x)) (M.t0 x) := by
                  rw [hM.t0_t2]; exact (M.sameVertex_t2 (M.t0 x)).symm
                rcases (M.sameEdge_iff hM).mp hse_z with hz' | hz' | hz' | hz' <;>
                  (rw [hz'] at hse_t1 hsv_t1 hz_np;
                   rcases (M.sameEdge_iff hM).mp hse_t1 with h1 | h1 | h1 | h1)
                · exact hM.t1_ne x h1
                · rw [h1] at hsv_t1; exact hloop hsv_t1
                · exact hz_np h1
                · rw [h1] at hsv_t1; exact hloop (hsv_t1.trans ht20)
                · rw [h1] at hsv_t1; exact hloop hsv_t1.symm
                · exact hM.t1_ne (M.t0 x) h1
                · rw [h1] at hsv_t1; exact hloop ((M.sameVertex_t2 x).trans hsv_t1.symm)
                · exact hz_np (by rw [← hM.t0_t2]; exact h1)
                · exact hz_np (h1.trans (hM.t2_t2 x).symm)
                · rw [h1] at hsv_t1; exact hloop ((M.sameVertex_t2 x).trans hsv_t1)
                · exact hM.t1_ne (M.t2 x) h1
                · rw [h1] at hsv_t1; exact hloop ((M.sameVertex_t2 x).trans (hsv_t1.trans ht20))
                · rw [h1] at hsv_t1; exact hloop (hsv_t1.symm.trans ht20)
                · exact hz_np (by
                    have ht : M.t2 (M.t0 (M.t2 x)) = M.t0 x := by rw [hM.t0_t2, hM.t2_t2]
                    exact h1.trans ht.symm)
                · rw [h1] at hsv_t1; exact hloop ((M.sameVertex_t2 x).trans (hsv_t1.symm.trans ht20))
                · exact hM.t1_ne (M.t0 (M.t2 x)) h1
            -- Pick `z ∈ {x, M.t0 x}` with `M.SameVertex z w`!
            rcases (M.sameEdge_iff hM).mp hse with hw' | hw' | hw' | hw'
            · obtain ⟨y, hy1, hy2⟩ := hrem_v x hnp0
              exact ⟨e.symm ⟨y, hy1⟩, by rw [e.apply_symm_apply, hw']; exact hy2⟩
            · obtain ⟨y, hy1, hy2⟩ := hrem_v (M.t0 x) (by rw [← hM.t0_t2]; exact hnp1)
              exact ⟨e.symm ⟨y, hy1⟩, by rw [e.apply_symm_apply, hw']; exact hy2⟩
            · obtain ⟨y, hy1, hy2⟩ := hrem_v x hnp0
              exact ⟨e.symm ⟨y, hy1⟩, by rw [e.apply_symm_apply, hw']; exact hy2.trans (M.sameVertex_t2 x)⟩
            · obtain ⟨y, hy1, hy2⟩ := hrem_v (M.t0 x) (by rw [← hM.t0_t2]; exact hnp1)
              exact ⟨e.symm ⟨y, hy1⟩, by
                rw [e.apply_symm_apply, hw']; exact hy2.trans (by rw [hM.t0_t2]; exact M.sameVertex_t2 (M.t0 x))⟩
          · exact ⟨e.symm ⟨w, hse⟩, by rw [e.apply_symm_apply]; exact M.sameVertex_refl w⟩
        choose repV hrepV using hex_rem
        let φ' : ℕ → Fin M'.F := fun u => repV (E.φ u)
        let ψ' : Fin H.m → Fin M'.F := fun j => e.symm ⟨E.ψ j, hnotH j⟩
        refine ⟨{
          M := M'
          hM := hc'
          hχ := hχ'.trans E.hχ
          φ := φ'
          ψ := ψ'
          hφ_inj := fun u hu v hv hsv => by
            have h1 := (Map.deleteEdge_sameVertex_iff hM x (φ' u) (φ' v)).mp hsv
            exact E.hφ_inj u hu v hv (((hrepV (E.φ u)).symm.trans h1).trans (hrepV (E.φ v)))
          hψ_inj := fun i j hse => by
            have h1 := (Map.deleteEdge_sameEdge_iff hM x (ψ' i) (ψ' j)).mp hse
            have hi : (M.deleteEdgeEquiv x (ψ' i)).1 = E.ψ i := by
              change (e (e.symm ⟨E.ψ i, hnotH i⟩)).1 = E.ψ i; rw [e.apply_symm_apply]
            have hj : (M.deleteEdgeEquiv x (ψ' j)).1 = E.ψ j := by
              change (e (e.symm ⟨E.ψ j, hnotH j⟩)).1 = E.ψ j; rw [e.apply_symm_apply]
            rw [hi, hj] at h1
            exact E.hψ_inj i j h1
          hψ_inc := fun j => by
            constructor
            · refine (Map.deleteEdge_sameVertex_iff hM x (ψ' j) (φ' (H.edge j).1)).mpr ?_
              have h1 : (M.deleteEdgeEquiv x (ψ' j)).1 = E.ψ j := by
                change (e (e.symm ⟨E.ψ j, hnotH j⟩)).1 = E.ψ j; rw [e.apply_symm_apply]
              rw [h1]
              exact (E.hψ_inc j).1.trans (hrepV _).symm
            · refine (Map.deleteEdge_sameVertex_iff hM x (M'.t0 (ψ' j)) (φ' (H.edge j).2)).mpr ?_
              have h1 : (M.deleteEdgeEquiv x (M'.t0 (ψ' j))).1 = M.t0 (E.ψ j) := by
                rw [Map.deleteEdgeEquiv_t0]
                change M.t0 (e (e.symm ⟨E.ψ j, hnotH j⟩)).1 = M.t0 (E.ψ j); rw [e.apply_symm_apply]
              rw [h1]
              exact (E.hψ_inc j).2.trans (hrepV _).symm
        }, by
          change M'.F ≤ n
          have h4 : M'.F + 4 = M.F := Map.deleteEdge_F_add_four hM x
          have hleM : M.F ≤ n + 1 := hle
          omega⟩
      -- Case 2: `M` has a loop `x` (`M.SameVertex x (M.t0 x)`). Delete it!
      by_cases hloop : ∃ x : Fin M.F, M.SameVertex x (M.t0 x)
      · obtain ⟨x, hx_loop⟩ := hloop
        have hnotH : ∀ j : Fin H.m, ¬ M.SameEdge x (E.ψ j) := by
          intro j hse
          have he := hH.1 (H.edge j) (List.getElem_mem j.2)
          have hll := hH.2.1 (H.edge j) (List.getElem_mem j.2)
          have hloop_j : M.SameVertex (E.ψ j) (M.t0 (E.ψ j)) := by
            rcases (M.sameEdge_iff hM).mp hse with h | h | h | h
            · rw [h]; exact hx_loop
            · rw [h, hM.t0_t0]; exact hx_loop.symm
            · rw [h, hM.t0_t2]
              exact (M.sameVertex_t2 x).symm.trans (hx_loop.trans (M.sameVertex_t2 (M.t0 x)))
            · rw [h, hM.t0_t0]
              have ht : M.SameVertex (M.t0 (M.t2 x)) (M.t0 x) := by
                rw [hM.t0_t2]; exact (M.sameVertex_t2 (M.t0 x)).symm
              exact ht.trans (hx_loop.symm.trans (M.sameVertex_t2 x))
          exact hll (E.hφ_inj _ he.1 _ he.2 (((E.hψ_inc j).1.symm.trans hloop_j).trans (E.hψ_inc j).2))
        have hnp0 : M.t1 x ≠ M.t2 x := fun h => by
          rcases Map.sameVertex_of_t1_eq_t2 hM h hx_loop with h1 | h1
          · exact hM.t0_ne x h1
          · exact hM.t0_ne_t2 x h1
        have hnp1 : M.t1 (M.t0 x) ≠ M.t0 (M.t2 x) := fun h => by
          have h' : M.t1 (M.t0 x) = M.t2 (M.t0 x) := by rw [← hM.t0_t2]; exact h
          rcases Map.sameVertex_of_t1_eq_t2 hM h' hx_loop.symm with h1 | h1
          · exact hM.t0_ne x h1.symm
          · exact hM.t0_ne_t2 x (by rw [← hM.t0_t2] at h1; exact hM.t0_injective (by rw [hM.t0_t0]; exact h1))
        -- Find a remaining flag `a` at `v(x)` (exists since `M` is connected and `V(M) ≥ 3`!).
        have hex_a : ∃ a : Fin (M.deleteEdge x).F, M.SameVertex (M.deleteEdgeEquiv x a).1 x := by
          obtain ⟨u₀, hu₀, hxu₀⟩ := hcov x
          let u₁ : ℕ := if u₀ = 0 then 1 else 0
          have hu₁ : u₁ < H.n := by dsimp [u₁]; split_ifs <;> omega
          have hne01 : u₁ ≠ u₀ := by dsimp [u₁]; split_ifs <;> omega
          have hnsv : ¬ M.SameVertex (E.φ u₁) x := fun h => hne01 (E.hφ_inj u₁ hu₁ u₀ hu₀ (h.trans hxu₀))
          have hrec : ∀ p q : Fin M.F, Relation.EqvGen M.step p q →
              (M.SameVertex p x → ¬ M.SameVertex q x → ∃ y : Fin M.F, ¬ M.SameEdge x y ∧ M.SameVertex y x) ∧
              (M.SameVertex q x → ¬ M.SameVertex p x → ∃ y : Fin M.F, ¬ M.SameEdge x y ∧ M.SameVertex y x) := by
            intro p q heqv
            have hstep_symm : ∀ a b : Fin M.F, M.step a b → M.step b a := fun a b h => by
              rcases h with rfl | rfl | rfl
              · exact Or.inl (hM.t0_t0 a).symm
              · exact Or.inr (Or.inl (hM.t1_t1 a).symm)
              · exact Or.inr (Or.inr (hM.t2_t2 a).symm)
            induction heqv with
            | rel a b h =>
              have hone : ∀ c d : Fin M.F, M.step c d → M.SameVertex c x → ¬ M.SameVertex d x →
                  ∃ y : Fin M.F, ¬ M.SameEdge x y ∧ M.SameVertex y x := by
                intro c d hcd hc hnd
                rcases hcd with rfl | rfl | rfl
                · refine ⟨c, fun hse => hnd ?_, hc⟩
                  rcases (M.sameEdge_iff hM).mp hse with hc' | hc' | hc' | hc'
                  · rw [hc']; exact hx_loop.symm
                  · rw [hc', hM.t0_t0]; exact M.sameVertex_refl x
                  · rw [hc', hM.t0_t2]; exact (M.sameVertex_t2 (M.t0 x)).symm.trans hx_loop.symm
                  · rw [hc', hM.t0_t0]; exact (M.sameVertex_t2 x).symm
                · exact absurd ((M.sameVertex_t1 c).symm.trans hc) hnd
                · exact absurd ((M.sameVertex_t2 c).symm.trans hc) hnd
              exact ⟨hone a b h, hone b a (hstep_symm a b h)⟩
            | refl _ => exact ⟨fun h hn => absurd h hn, fun h hn => absurd h hn⟩
            | symm _ _ _ ih => exact ⟨ih.2, ih.1⟩
            | trans a c b _ _ ih1 ih2 =>
              refine ⟨fun ha hnb => ?_, fun hb hna => ?_⟩
              · by_cases hc : M.SameVertex c x; exact ih2.1 hc hnb; exact ih1.1 ha hc
              · by_cases hc : M.SameVertex c x; exact ih1.2 hc hna; exact ih2.2 hb hc
          obtain ⟨y, hy1, hy2⟩ := (hrec x (E.φ u₁) (hM.2.2.2.2 x (E.φ u₁))).1 (M.sameVertex_refl x) hnsv
          exact ⟨(M.deleteEdgeEquiv x).symm ⟨y, hy1⟩, by rw [Equiv.apply_symm_apply]; exact hy2⟩
        obtain ⟨a, ha⟩ := hex_a
        have hconn := deleteEdge_connected_of_bypass hM x a a ha (ha.trans hx_loop) (Relation.EqvGen.refl a)
        obtain ⟨E', hF'⟩ := hdel_step x hnotH hnp0 hnp1 hconn
        exact ih E' hF'
      · push Not at hloop
        -- Case 3: `M` has parallel edges `x, y` (`¬ M.SameEdge x y`, same endpoints)! Delete a non-`H` one!
        by_cases hpar : ∃ x y : Fin M.F, M.SameVertex x y ∧ M.SameVertex (M.t0 x) (M.t0 y) ∧ ¬ M.SameEdge x y
        · obtain ⟨x₁, y₁, hxy1, hxy2, hne_e⟩ := hpar
          -- At least one of `x₁, y₁` is NOT an `H`-edge (since `H` is simple!).
          have hex_nonH : ∃ x y : Fin M.F, M.SameVertex x y ∧ M.SameVertex (M.t0 x) (M.t0 y) ∧
              ¬ M.SameEdge x y ∧ ∀ j : Fin H.m, ¬ M.SameEdge x (E.ψ j) := by
            by_cases h1 : ∃ j : Fin H.m, M.SameEdge x₁ (E.ψ j)
            · by_cases h2 : ∃ j : Fin H.m, M.SameEdge y₁ (E.ψ j)
              · exfalso
                obtain ⟨j₁, hj₁⟩ := h1
                obtain ⟨j₂, hj₂⟩ := h2
                have hj_ne : j₁ ≠ j₂ := fun heq => hne_e (hj₁.trans (heq ▸ hj₂.symm))
                -- Both `H.edge j₁` and `H.edge j₂` have the same unordered endpoints!
                have hpair : ∀ (z : Fin M.F) (j : Fin H.m), M.SameEdge z (E.ψ j) →
                    (M.SameVertex z (E.φ (H.edge j).1) ∧ M.SameVertex (M.t0 z) (E.φ (H.edge j).2)) ∨
                    (M.SameVertex z (E.φ (H.edge j).2) ∧ M.SameVertex (M.t0 z) (E.φ (H.edge j).1)) := by
                  intro z j hse
                  rcases (M.sameEdge_iff hM).mp hse with h | h | h | h
                  · exact Or.inl (h ▸ E.hψ_inc j)
                  · exact Or.inr ⟨by rw [← hM.t0_t0 z, ← h]; exact (E.hψ_inc j).2,
                      by rw [← h]; exact (E.hψ_inc j).1⟩
                  · exact Or.inl ⟨(M.sameVertex_t2 z).trans (h ▸ (E.hψ_inc j).1),
                      by
                        have ht : M.t0 (E.ψ j) = M.t2 (M.t0 z) := by rw [h, hM.t0_t2]
                        exact (M.sameVertex_t2 (M.t0 z)).trans (ht ▸ (E.hψ_inc j).2)⟩
                  · exact Or.inr ⟨by
                      have ht : M.t0 (E.ψ j) = M.t2 z := by rw [h, hM.t0_t0]
                      exact (M.sameVertex_t2 z).trans (ht ▸ (E.hψ_inc j).2),
                      by
                      have ht : E.ψ j = M.t2 (M.t0 z) := by rw [h, hM.t0_t2]
                      exact (M.sameVertex_t2 (M.t0 z)).trans (ht ▸ (E.hψ_inc j).1)⟩
                have he1 := hH.1 (H.edge j₁) (List.getElem_mem j₁.2)
                have he2 := hH.1 (H.edge j₂) (List.getElem_mem j₂.2)
                have hsym : s((H.edge j₁).1, (H.edge j₁).2) = s((H.edge j₂).1, (H.edge j₂).2) := by
                  rw [Sym2.eq_iff]
                  rcases hpair x₁ j₁ hj₁ with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;>
                    rcases hpair y₁ j₂ hj₂ with ⟨a2, b2⟩ | ⟨a2, b2⟩
                  · exact Or.inl ⟨E.hφ_inj _ he1.1 _ he2.1 (a1.symm.trans (hxy1.trans a2)),
                      E.hφ_inj _ he1.2 _ he2.2 (b1.symm.trans (hxy2.trans b2))⟩
                  · exact Or.inr ⟨E.hφ_inj _ he1.1 _ he2.2 (a1.symm.trans (hxy1.trans a2)),
                      E.hφ_inj _ he1.2 _ he2.1 (b1.symm.trans (hxy2.trans b2))⟩
                  · exact Or.inr ⟨E.hφ_inj _ he1.1 _ he2.2 (b1.symm.trans (hxy2.trans b2)),
                      E.hφ_inj _ he1.2 _ he2.1 (a1.symm.trans (hxy1.trans a2))⟩
                  · exact Or.inl ⟨E.hφ_inj _ he1.1 _ he2.1 (b1.symm.trans (hxy2.trans b2)),
                      E.hφ_inj _ he1.2 _ he2.2 (a1.symm.trans (hxy1.trans a2))⟩
                have hnd := hH.2.2
                have hget : (H.edges.map fun p => s(p.1, p.2))[j₁.1]'(by rw [List.length_map]; exact j₁.2) =
                    (H.edges.map fun p => s(p.1, p.2))[j₂.1]'(by rw [List.length_map]; exact j₂.2) := by
                  simp only [List.getElem_map]; exact hsym
                exact hj_ne (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hget))
              · push Not at h2
                exact ⟨y₁, x₁, hxy1.symm, hxy2.symm, fun h => hne_e h.symm, h2⟩
            · push Not at h1
              exact ⟨x₁, y₁, hxy1, hxy2, hne_e, h1⟩
          obtain ⟨x, y, hxy1, hxy2, hne_e, hnotH⟩ := hex_nonH
          have hnp0 : M.t1 x ≠ M.t2 x := fun h => by
            rcases Map.sameVertex_of_t1_eq_t2 hM h hxy1 with hy' | hy'
            · exact hne_e (hy' ▸ M.sameEdge_refl x)
            · exact hne_e (hy' ▸ M.sameEdge_t2 x)
          have hnp1 : M.t1 (M.t0 x) ≠ M.t0 (M.t2 x) := fun h => by
            have h' : M.t1 (M.t0 x) = M.t2 (M.t0 x) := by rw [← hM.t0_t2]; exact h
            rcases Map.sameVertex_of_t1_eq_t2 hM h' hxy2 with h1 | h1
            · exact hne_e ((M.sameEdge_t0 x).trans (h1 ▸ (M.sameEdge_t0 y).symm))
            · exact hne_e (((M.sameEdge_t0 x).trans (M.sameEdge_t2 (M.t0 x))).trans
                (h1 ▸ (M.sameEdge_t0 y).symm))
          let e := M.deleteEdgeEquiv x
          let a : Fin (M.deleteEdge x).F := e.symm ⟨y, hne_e⟩
          let b : Fin (M.deleteEdge x).F := (M.deleteEdge x).t0 a
          have ha : M.SameVertex (e a).1 x := by rw [e.apply_symm_apply]; exact hxy1.symm
          have hb : M.SameVertex (e b).1 (M.t0 x) := by
            rw [Map.deleteEdgeEquiv_t0, e.apply_symm_apply]; exact hxy2.symm
          have hconn := deleteEdge_connected_of_bypass hM x a b ha hb
            (Relation.EqvGen.rel a b (Or.inl rfl))
          obtain ⟨E', hF'⟩ := hdel_step x hnotH hnp0 hnp1 hconn
          exact ih E' hF'
        · push Not at hpar
          exact ⟨E, hV_eq, hloop, hpar⟩

/-- In a simple closed sphere map `M` with `3 ≤ V(M)`, `E(M) ≤ 3 * V(M) - 6`. -/
private lemma simple_sphere_map_edges_le {M : Map} (hM : M.IsClosed) (hχ : M.eulerChar = 2)
    (hV3 : 3 ≤ Nat.card (Quot M.vStep))
    (hnl : ∀ x : Fin M.F, ¬ M.SameVertex x (M.t0 x))
    (hnpar : ∀ x y : Fin M.F, M.SameVertex x y → M.SameVertex (M.t0 x) (M.t0 y) → M.SameEdge x y) :
    Nat.card (Quot M.eStep) ≤ 3 * Nat.card (Quot M.vStep) - 6 := by
  classical
  -- Step 1: Every face has `faceLength x ≥ 3`!
  have hfl3 : ∀ x : Fin M.F, 3 ≤ M.faceLength x := by
    intro x
    have hpos : 0 < M.faceLength x := hM.faceLength_pos x
    by_contra hlt
    have hcases : M.faceLength x = 1 ∨ M.faceLength x = 2 := by omega
    rcases hcases with h1 | h2
    · have hp : M.faceStep^[1] x = x := by rw [← h1]; exact M.faceStep_iterate_faceLength x
      rw [Function.iterate_one, Map.faceStep] at hp
      have ht01 : M.t0 x = M.t1 x := hM.t1_injective (by rw [hM.t1_t1]; exact hp)
      exact hnl x (ht01 ▸ M.sameVertex_t1 x)
    · have hp : M.faceStep^[2] x = x := by rw [← h2]; exact M.faceStep_iterate_faceLength x
      let y := M.faceStep x
      have hy_def : y = M.t1 (M.t0 x) := rfl
      have hy2 : M.t1 (M.t0 y) = x := hp
      have ht0y : M.t0 y = M.t1 x := hM.t1_injective (by rw [hM.t1_t1]; exact hy2)
      -- Check if `M.SameEdge x y`!
      by_cases hse : M.SameEdge x y
      · rcases (M.sameEdge_iff hM).mp hse with h | h | h | h
        · have hyx : M.t1 (M.t0 x) = x := h
          have : M.t0 x = M.t1 x := hM.t1_injective (by rw [hM.t1_t1]; exact hyx)
          exact hnl x (this ▸ M.sameVertex_t1 x)
        · exact hM.t1_ne (M.t0 x) h
        · -- `t1 (t0 x) = t2 x` ⇒ `SameVertex (t0 x) (t2 x)` ⇒ `SameVertex x (t0 x)`!
          have hyx : M.t1 (M.t0 x) = M.t2 x := h
          exact hnl x ((M.sameVertex_t2 x).trans (hyx ▸ (M.sameVertex_t1 (M.t0 x)).symm))
        · -- `t1 (t0 x) = t0 (t2 x)` AND `t1 x = t0 y = t2 x`: both ends of `x` have degree 1!
          have h1x : M.t1 x = M.t2 x := by rw [← ht0y, h, hM.t0_t0]
          have h1t0 : M.t1 (M.t0 x) = M.t2 (M.t0 x) := by rw [← hM.t0_t2]; exact h
          -- Then `SameEdge x` is closed under ALL steps `t0, t1, t2`, so `M.F = 4` and `V ≤ 2`!
          have hclosed_e : ∀ a b : Fin M.F, Relation.EqvGen M.step a b →
              (M.SameEdge x a ↔ M.SameEdge x b) := by
            intro a b heqv
            induction heqv with
            | rel a b hs =>
              rcases hs with rfl | rfl | rfl
              · exact ⟨fun h => h.trans (M.sameEdge_t0 a), fun h => by
                  have := h.trans (M.sameEdge_t0 (M.t0 a)); rwa [hM.t0_t0] at this⟩
              · have ht1_se : ∀ c, M.SameEdge x c → M.SameEdge x (M.t1 c) := by
                  intro c hc
                  rcases (M.sameEdge_iff hM).mp hc with hc' | hc' | hc' | hc'
                  · rw [hc', h1x]; exact M.sameEdge_t2 x
                  · rw [hc', h1t0]; exact (M.sameEdge_t0 x).trans (M.sameEdge_t2 (M.t0 x))
                  · rw [hc']; have : M.t1 (M.t2 x) = x := by rw [← h1x, hM.t1_t1]
                    rw [this]; exact M.sameEdge_refl x
                  · rw [hc']; have : M.t1 (M.t0 (M.t2 x)) = M.t0 x := by
                      rw [hM.t0_t2, ← h1t0, hM.t1_t1]
                    rw [this]; exact M.sameEdge_t0 x
                exact ⟨ht1_se a, fun h => by have := ht1_se (M.t1 a) h; rwa [hM.t1_t1] at this⟩
              · exact ⟨fun h => h.trans (M.sameEdge_t2 a), fun h => by
                  have := h.trans (M.sameEdge_t2 (M.t2 a)); rwa [hM.t2_t2] at this⟩
            | refl _ => exact Iff.rfl
            | symm _ _ _ ih => exact ih.symm
            | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
          have hall : ∀ z : Fin M.F, M.SameEdge x z := fun z =>
            (hclosed_e x z (hM.2.2.2.2 x z)).mp (M.sameEdge_refl x)
          have hE1 : Nat.card (Quot M.eStep) = 1 := by
            have hF4 : M.F = 4 := by
              have hcard := Map.card_sameEdge_eq_four hM x
              have heq : Nat.card {z : Fin M.F // M.SameEdge x z} = Nat.card (Fin M.F) :=
                Nat.card_congr ⟨Subtype.val, fun z => ⟨z, hall z⟩, fun _ => rfl, fun _ => rfl⟩
              rw [heq, Nat.card_fin] at hcard; exact hcard
            have hF := M.F_eq_four_mul_edges hM
            omega
          have := card_vStep_le_two_mul_eStep hM
          omega
      · -- `¬ M.SameEdge x y`: then `x` and `M.t0 y` are parallel edges!
        have hsv1 : M.SameVertex x (M.t0 y) := ht0y ▸ M.sameVertex_t1 x
        have hsv2 : M.SameVertex (M.t0 x) (M.t0 (M.t0 y)) := by
          rw [hM.t0_t0]; exact M.sameVertex_t1 (M.t0 x)
        have hse' : M.SameEdge x (M.t0 y) := hnpar x (M.t0 y) hsv1 hsv2
        exact hse (hse'.trans (M.sameEdge_t0 y).symm)
  -- Step 2: Every face has at least 6 flags (inject `Fin 3 × Bool` into each face fiber)!
  let _ : Fintype (Quot M.fStep) := Fintype.ofFinite _
  have hfib : ∀ q : Quot M.fStep, 6 ≤ (Finset.univ.filter fun y : Fin M.F => Quot.mk M.fStep y = q).card := by
    intro q
    induction q using Quot.ind with
    | _ x =>
      let f : Fin 3 × Bool → Fin M.F := fun p =>
        if p.2 then M.t0 (M.faceStep^[p.1.1] x) else M.faceStep^[p.1.1] x
      have hf_mem : ∀ p, f p ∈ Finset.univ.filter fun y : Fin M.F => Quot.mk M.fStep y = Quot.mk M.fStep x := by
        intro ⟨k, b⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have horb : M.SameFaceOrbit x (M.faceStep^[k.1] x) := ⟨k.1, rfl⟩
        have hsf : M.SameFace x (M.faceStep^[k.1] x) := hM.sameFace_iff_orbits.mpr (Or.inl horb)
        cases b
        · exact hsf.symm
        · exact (M.sameFace_t0 _).symm.trans hsf.symm
      have hf_inj : Function.Injective f := by
        rintro ⟨k₁, b₁⟩ ⟨k₂, b₂⟩ heq
        have hk1 : k₁.1 < M.faceLength x := lt_of_lt_of_le k₁.2 (hfl3 x)
        have hk2 : k₂.1 < M.faceLength x := lt_of_lt_of_le k₂.2 (hfl3 x)
        cases b₁ <;> cases b₂ <;> dsimp [f] at heq
        · exact Prod.ext (Fin.ext ((Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hk1 hk2).mp heq)) rfl
        · exfalso
          have h1 : M.SameFaceOrbit x (M.faceStep^[k₁.1] x) := ⟨k₁.1, rfl⟩
          have h2 : M.SameFaceOrbit (M.t0 x) (M.t0 (M.faceStep^[k₂.1] x)) :=
            hM.sameFaceOrbit_t0_iff.mpr (by rw [hM.t0_t0]; exact ⟨k₂.1, rfl⟩)
          exact hM.not_sameFaceOrbit_t0 x (Map.sameFaceOrbit_trans h1 (heq ▸ hM.sameFaceOrbit_symm h2))
        · exfalso
          have h1 : M.SameFaceOrbit x (M.faceStep^[k₂.1] x) := ⟨k₂.1, rfl⟩
          have h2 : M.SameFaceOrbit (M.t0 x) (M.t0 (M.faceStep^[k₁.1] x)) :=
            hM.sameFaceOrbit_t0_iff.mpr (by rw [hM.t0_t0]; exact ⟨k₁.1, rfl⟩)
          exact hM.not_sameFaceOrbit_t0 x (Map.sameFaceOrbit_trans h1 (heq.symm ▸ hM.sameFaceOrbit_symm h2))
        · have heq' := hM.t0_injective heq
          exact Prod.ext (Fin.ext ((Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hk1 hk2).mp heq')) rfl
      calc 6 = Fintype.card (Fin 3 × Bool) := by simp
        _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
        _ ≤ _ := Finset.card_le_card (Finset.image_subset_iff.mpr fun p _ => hf_mem p)
  have hsum : 6 * Fintype.card (Quot M.fStep) ≤ Fintype.card (Fin M.F) := by
    calc 6 * Fintype.card (Quot M.fStep)
        = ∑ _q : Quot M.fStep, 6 := by simp [Nat.mul_comm]
      _ ≤ ∑ q : Quot M.fStep, (Finset.univ.filter fun y : Fin M.F => Quot.mk M.fStep y = q).card :=
          Finset.sum_le_sum fun q _ => hfib q
      _ = Fintype.card (Fin M.F) := by
          rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := Quot.mk M.fStep)
            (fun _ _ => Finset.mem_univ _)]
  have hF : M.F = 4 * Nat.card (Quot M.eStep) := M.F_eq_four_mul_edges hM
  rw [← Nat.card_eq_fintype_card, Fintype.card_fin] at hsum
  unfold Map.eulerChar at hχ
  omega

/-- Every simple connected graph `K` on `n ≥ 1` vertices has a spanning tree `T₀` with
`T₀.n = K.n`, `T₀.edges ⊆ K.edges`, and `T₀.edges.length = K.n - 1`. -/
private lemma exists_spanningTree_of_connected {K : Graph} (hK : K.IsSimple) (hKn : 1 ≤ K.n)
    (hconn : (K.adj.induce {v : ℕ | v < K.n}).Connected) :
    ∃ T₀ : Graph, T₀.IsSimple ∧ T₀.n = K.n ∧
      (T₀.adj.induce {v : ℕ | v < T₀.n}).IsTree ∧
      T₀.edges.length + 1 = K.n ∧
      ∀ e ∈ T₀.edges, e ∈ K.edges := by
  classical
  -- Induct on `K.edges.length`: if `K` has a cycle, delete one edge on the cycle keeping connectedness!
  suffices hind : ∀ (m : ℕ) (G : Graph), G.IsSimple → G.n = K.n →
      (G.adj.induce {v : ℕ | v < G.n}).Connected → G.edges.length ≤ m →
      (∀ e ∈ G.edges, e ∈ K.edges) →
      ∃ T₀ : Graph, T₀.IsSimple ∧ T₀.n = K.n ∧
        (T₀.adj.induce {v : ℕ | v < T₀.n}).IsTree ∧
        T₀.edges.length + 1 = K.n ∧
        ∀ e ∈ T₀.edges, e ∈ K.edges from
    hind K.edges.length K hK rfl hconn le_rfl (fun _ h => h)
  intro m
  induction m with
  | zero =>
    intro G hG hGn hGc hm hsub
    have hG0 : G.edges = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hacyc : (G.adj.induce {v : ℕ | v < G.n}).IsAcyclic := by
      intro v c hc
      cases c with
      | nil => exact absurd rfl hc.ne_nil
      | cons hadj _ => rcases hadj with ⟨_, e, he, _⟩; rw [hG0] at he; simp at he
    have htree : (G.adj.induce {v : ℕ | v < G.n}).IsTree := ⟨hGc, hacyc⟩
    have hcard := htree.card_edgeFinset
    -- `G.n = 1` because `G` is connected with 0 edges!
    have hGn1 : G.n = 1 := by
      by_contra hne
      obtain ⟨p⟩ := hGc.preconnected ⟨0, show 0 < G.n by omega⟩ ⟨1, show 1 < G.n by omega⟩
      cases p with
      | cons hadj _ => rcases hadj with ⟨_, e, he, _⟩; rw [hG0] at he; simp at he
    exact ⟨G, hG, hGn, htree, by omega, hsub⟩
  | succ m ih =>
    intro G hG hGn hGc hm hsub
    by_cases hacyc : (G.adj.induce {v : ℕ | v < G.n}).IsAcyclic
    · -- `G` is already a tree! Count its edges via `IsTree.card_edgeFinset`.
      have htree : (G.adj.induce {v : ℕ | v < G.n}).IsTree := ⟨hGc, hacyc⟩
      let S : SimpleGraph (Fin G.n) :=
        { Adj := fun a b => G.adj.Adj a.1 b.1
          symm := ⟨fun _ _ h => h.symm⟩
          loopless := ⟨fun _ h => h.ne rfl⟩ }
      let iso : (G.adj.induce {v : ℕ | v < G.n}) ≃g S :=
        { toEquiv := ⟨fun x => ⟨x.1, x.2⟩, fun x => ⟨x.1, x.2⟩, fun _ => rfl, fun _ => rfl⟩
          map_rel_iff' := Iff.rfl }
      have hStree : S.IsTree := by
        refine ⟨{ preconnected := fun a b => ?_, nonempty := ⟨⟨0, by omega⟩⟩ }, fun a c hc => ?_⟩
        · obtain ⟨w⟩ := hGc.preconnected (iso.symm a) (iso.symm b)
          exact ⟨w.map iso.toHom⟩
        · exact hacyc (c.map iso.symm.toHom) (hc.map iso.symm.injective)
      have hcardS := hStree.card_edgeFinset
      rw [Fintype.card_fin] at hcardS
      -- Bijection between `Fin G.m` and `S.edgeFinset`:
      have hbij : G.edges.length = S.edgeFinset.card := by
        let f : Fin G.edges.length → Sym2 (Fin G.n) := fun i =>
          let e := G.edges[i.1]'i.2
          let hv := hG.1 e (List.getElem_mem i.2)
          s(⟨e.1, hv.1⟩, ⟨e.2, hv.2⟩)
        have hf_mem : ∀ i, f i ∈ S.edgeFinset := by
          intro i
          rw [SimpleGraph.mem_edgeFinset]
          exact ⟨hG.2.1 _ (List.getElem_mem i.2), G.edges[i.1]'i.2, List.getElem_mem i.2, Or.inl ⟨rfl, rfl⟩⟩
        have hf_inj : Function.Injective f := by
          intro i j hij
          have hsym : s((G.edges[i.1]'i.2).1, (G.edges[i.1]'i.2).2) =
              s((G.edges[j.1]'j.2).1, (G.edges[j.1]'j.2).2) := by
            dsimp only [f] at hij
            rw [Sym2.eq_iff] at hij ⊢
            rcases hij with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩
            · exact Or.inr ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩
          have hget : (G.edges.map fun p => s(p.1, p.2))[i.1]'(by simp [i.2]) =
              (G.edges.map fun p => s(p.1, p.2))[j.1]'(by simp [j.2]) := by simpa using hsym
          exact Fin.ext ((List.Nodup.getElem_inj_iff hG.2.2).mp hget)
        have himg : Finset.univ.image f = S.edgeFinset := by
          ext s
          simp only [Finset.mem_image, Finset.mem_univ, true_and, SimpleGraph.mem_edgeFinset]
          induction s with
          | _ a b =>
            constructor
            · rintro ⟨i, hi⟩; rw [← hi]; exact SimpleGraph.mem_edgeFinset.mp (hf_mem i)
            · rintro ⟨_, e, he, hdir⟩
              obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
              refine ⟨⟨i, hi⟩, ?_⟩
              dsimp only [f]
              rw [Sym2.eq_iff]
              rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨Fin.ext h1, Fin.ext h2⟩
              · exact Or.inr ⟨Fin.ext h1, Fin.ext h2⟩
        rw [← himg, Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
      exact ⟨G, hG, hGn, htree, by omega, hsub⟩
    · -- `G` has a cycle `c` starting at `v`: delete its first edge `e₀`!
      unfold SimpleGraph.IsAcyclic at hacyc
      push Not at hacyc
      obtain ⟨v, c, hc⟩ := hacyc
      cases c with
      | nil => exact absurd rfl hc.ne_nil
      | @cons _ w _ hvw r =>
        have hnd_e : (s(v, w) :: r.edges).Nodup := by
          simpa [SimpleGraph.Walk.edges_cons] using hc.edges_nodup
        rcases hvw with ⟨hne_vw, e₀, he₀, hdir⟩
        let G' : Graph := { n := G.n, edges := G.edges.filter fun e => decide (s(e.1, e.2) ≠ s(v.1, w.1)) }
        have hG'_sub : ∀ e ∈ G'.edges, e ∈ G.edges := fun _ h => List.mem_of_mem_filter h
        have hG'_simp : G'.IsSimple := by
          refine ⟨fun e he => hG.1 e (hG'_sub e he), fun e he => hG.2.1 e (hG'_sub e he), ?_⟩
          have hnd : G.edges.Nodup := List.Nodup.of_map (fun p => s(p.1, p.2)) hG.2.2
          refine (List.nodup_map_iff_inj_on (hnd.filter _)).mpr fun e₁ he₁ e₂ he₂ hs => ?_
          exact (List.nodup_map_iff_inj_on hnd).mp hG.2.2 e₁ (hG'_sub e₁ he₁) e₂ (hG'_sub e₂ he₂) hs
        have hG'_len : G'.edges.length ≤ m := by
          have hlt : G'.edges.length < G.edges.length := by
            refine List.length_filter_lt_length_iff_exists.mpr ⟨e₀, he₀, ?_⟩
            simp only [decide_eq_true_eq, not_not]
            rw [Sym2.eq_iff]
            rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨h1, h2⟩
            · exact Or.inr ⟨h1, h2⟩
          omega
        -- Every edge of `r` is NOT `s(v, w)` (since `c` is a cycle, its dart list is nodup!).
        have hG'_adj : ∀ a b : ℕ, G.adj.Adj a b → s(a, b) ≠ s(v.1, w.1) → G'.adj.Adj a b := by
          rintro a b ⟨hne, e, he, hd⟩ hne_s
          refine ⟨hne, e, List.mem_filter.mpr ⟨he, by
            simp only [decide_eq_true_eq]
            rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hne_s
            · rwa [Sym2.eq_swap]⟩, hd⟩
        have hr_in_G' : (G'.adj.induce {x : ℕ | x < G'.n}).Reachable w v := by
          have hne_edges : ∀ e ∈ r.edges, e ≠ s(v, w) := by
            rw [List.nodup_cons] at hnd_e
            intro e he heq; exact hnd_e.1 (heq ▸ he)
          have haux : ∀ {a b : {x // x < G.n}} (q : (G.adj.induce {x | x < G.n}).Walk a b),
              (∀ e ∈ q.edges, e ≠ s(v, w)) →
              (G'.adj.induce {x | x < G'.n}).Reachable a b := by
            intro a b q hq
            induction q with
            | nil => exact SimpleGraph.Reachable.refl _
            | @cons a b c hab _ ihq =>
              have hne_ab : s(a.1, b.1) ≠ s(v.1, w.1) := fun h => by
                apply hq s(a, b) (by simp)
                rw [Sym2.eq_iff] at h ⊢
                rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
                · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
              have hstep : (G'.adj.induce {x | x < G'.n}).Adj a b := hG'_adj a.1 b.1 hab hne_ab
              exact hstep.reachable.trans (ihq fun e he => hq e (List.mem_cons_of_mem _ he))
          exact haux r hne_edges
        have hG'_conn : (G'.adj.induce {x : ℕ | x < G'.n}).Connected := by
          refine { nonempty := hGc.nonempty, preconnected := fun a b => ?_ }
          obtain ⟨p⟩ := hGc.preconnected a b
          induction p with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons a b c hab _ ihp =>
            by_cases hs : s(a.1, b.1) = s(v.1, w.1)
            · rw [Sym2.eq_iff] at hs
              rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · have ha : a = v := Subtype.ext h1
                have hb : b = w := Subtype.ext h2
                exact (ha.symm ▸ hb.symm ▸ hr_in_G'.symm).trans ihp
              · have ha : a = w := Subtype.ext h1
                have hb : b = v := Subtype.ext h2
                exact (ha.symm ▸ hb.symm ▸ hr_in_G').trans ihp
            · have hstep : (G'.adj.induce {x | x < G'.n}).Adj a b := hG'_adj a.1 b.1 hab hs
              exact hstep.reachable.trans ihp
        exact ih G' hG'_simp hGn hG'_conn hG'_len (fun e he => hsub e (hG'_sub e he))

/-- **Euler bound + spanning tree for simple planar graphs (`3 ≤ H.n`):**
Every simple planar graph `H` on `H.n ≥ 3` vertices has a simple spanning tree `T₀` on `H.n`
vertices and a list `extra` of non-tree edges of `H` of length `extra.length ≤ 2 * H.n - 5`. -/
private lemma exists_planar_spanningTree {H : Graph} (hH : H.IsSimple) (hh : 3 ≤ H.n)
    (hPlanar : H.EmbedsIn 2 True) :
    ∃ (T₀ : Graph) (extra : List (ℕ × ℕ)),
      T₀.IsSimple ∧ T₀.n = H.n ∧ (T₀.adj.induce {v : ℕ | v < T₀.n}).IsTree ∧
      extra.length ≤ 2 * H.n - 5 ∧
      (∀ e ∈ extra, e.1 < H.n ∧ e.2 < H.n ∧ e.1 ≠ e.2) ∧
      (∀ e ∈ H.edges, T₀.adj.Adj e.1 e.2 ∨ e ∈ extra) := by
  classical
  rcases hPlanar with ⟨M₀, hM₀, hχ₀, _, φ₀, ψ₀, hφ₀, hψ₀, hinc₀⟩
  obtain ⟨E, hV_eq, hnl, hnpar⟩ :=
    reduce_to_simple_sphereEmbed hH hh ⟨M₀, hM₀, hχ₀, φ₀, ψ₀, hφ₀, hψ₀, hinc₀⟩
  let M := E.M
  let _ : Fintype (Quot M.vStep) := Fintype.ofFinite _
  let _ : Fintype (Quot M.eStep) := Fintype.ofFinite _
  have hM : M.IsClosed := E.hM
  have hE_le : Nat.card (Quot M.eStep) ≤ 3 * H.n - 6 := by
    have hV3 : 3 ≤ Nat.card (Quot M.vStep) := by change 3 ≤ Nat.card (Quot E.M.vStep); omega
    have h1 := simple_sphere_map_edges_le hM E.hχ hV3 hnl hnpar
    have hVeq : Nat.card (Quot M.vStep) = H.n := hV_eq
    omega
  -- Build the simple connected graph `K` of `M` on `Fin H.n`!
  have hinj_v : Function.Injective (fun u : Fin H.n => Quot.mk M.vStep (E.φ u.1)) :=
    fun u v h => Fin.ext (E.hφ_inj u.1 u.2 v.1 v.2 h)
  have hbij_v : Function.Bijective (fun u : Fin H.n => Quot.mk M.vStep (E.φ u.1)) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj_v, by
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hV_eq]⟩
  let vEquiv : Fin H.n ≃ Quot M.vStep := Equiv.ofBijective _ hbij_v
  let vertOf : Fin M.F → Fin H.n := fun z => vEquiv.symm (Quot.mk M.vStep z)
  have hvertOf_φ : ∀ u : Fin H.n, vertOf (E.φ u.1) = u := fun u => vEquiv.symm_apply_apply u
  have hvertOf_eq_iff : ∀ a b : Fin M.F, vertOf a = vertOf b ↔ M.SameVertex a b := fun a b => by
    constructor
    · intro h; exact vEquiv.symm.injective h
    · intro h; exact congrArg vEquiv.symm h
  -- For each edge `q : Quot M.eStep`, pick a representative flag `repE q` and record `(u, v)`.
  let repE : Quot M.eStep → Fin M.F := fun q => (Quot.exists_rep q).choose
  have hrepE_mk : ∀ q, Quot.mk M.eStep (repE q) = q := fun q => (Quot.exists_rep q).choose_spec
  let Kedges : List (ℕ × ℕ) :=
    (Finset.univ : Finset (Quot M.eStep)).toList.map fun q =>
      ((vertOf (repE q)).1, (vertOf (M.t0 (repE q))).1)
  let K : Graph := { n := H.n, edges := Kedges }
  have hK_len : K.edges.length = Nat.card (Quot M.eStep) := by
    simp [K, Kedges, Nat.card_eq_fintype_card]
  have hK_simp : K.IsSimple := by
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      rcases List.mem_map.mp he with ⟨q, _, rfl⟩
      exact ⟨(vertOf (repE q)).2, (vertOf (M.t0 (repE q))).2⟩
    · intro e he
      rcases List.mem_map.mp he with ⟨q, _, rfl⟩
      intro heq
      exact hnl (repE q) ((hvertOf_eq_iff _ _).mp (Fin.ext heq))
    · dsimp only [K, Kedges]
      rw [List.map_map]
      refine (List.nodup_map_iff_inj_on (Finset.nodup_toList _)).mpr fun q₁ _ q₂ _ hs => ?_
      dsimp only [Function.comp_apply] at hs
      rw [Sym2.eq_iff] at hs
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hse := hnpar (repE q₁) (repE q₂) ((hvertOf_eq_iff _ _).mp (Fin.ext h1))
          ((hvertOf_eq_iff _ _).mp (Fin.ext h2))
        rw [← hrepE_mk q₁, ← hrepE_mk q₂]; exact hse
      · have hse := hnpar (repE q₁) (M.t0 (repE q₂)) ((hvertOf_eq_iff _ _).mp (Fin.ext h1))
          (by rw [hM.t0_t0]; exact (hvertOf_eq_iff _ _).mp (Fin.ext h2))
        rw [← hrepE_mk q₁, ← hrepE_mk q₂]
        exact hse.trans (M.sameEdge_t0 (repE q₂)).symm
  have hK_adj_flag : ∀ x : Fin M.F, K.adj.Adj (vertOf x).1 (vertOf (M.t0 x)).1 := by
    intro x
    let q := Quot.mk M.eStep x
    have hse : M.SameEdge (repE q) x := hrepE_mk q
    have hmem : ((vertOf (repE q)).1, (vertOf (M.t0 (repE q))).1) ∈ K.edges :=
      List.mem_map.mpr ⟨q, Finset.mem_toList.mpr (Finset.mem_univ q), rfl⟩
    have hne : (vertOf x).1 ≠ (vertOf (M.t0 x)).1 := fun h => hnl x ((hvertOf_eq_iff _ _).mp (Fin.ext h))
    refine ⟨hne, ((vertOf (repE q)).1, (vertOf (M.t0 (repE q))).1), hmem, ?_⟩
    rcases (M.sameEdge_iff hM).mp hse with h | h | h | h
    · exact Or.inl ⟨by rw [h], by rw [h]⟩
    · exact Or.inr ⟨by rw [h, hM.t0_t0], by rw [h]⟩
    · exact Or.inl ⟨congrArg Fin.val ((hvertOf_eq_iff _ _).mpr (by rw [h]; exact M.sameVertex_t2 _)),
        congrArg Fin.val ((hvertOf_eq_iff _ _).mpr (by rw [h, hM.t0_t2]; exact M.sameVertex_t2 _))⟩
    · exact Or.inr ⟨congrArg Fin.val ((hvertOf_eq_iff _ _).mpr (by rw [h, hM.t0_t0]; exact M.sameVertex_t2 _)),
        congrArg Fin.val ((hvertOf_eq_iff _ _).mpr (by rw [h, hM.t0_t2]; exact M.sameVertex_t2 _))⟩
  have hK_conn : (K.adj.induce {v : ℕ | v < K.n}).Connected := by
    refine { nonempty := ⟨⟨0, show 0 < K.n by change 0 < H.n; omega⟩⟩, preconnected := fun a b => ?_ }
    have haux : ∀ x y : Fin M.F, Relation.EqvGen M.step x y →
        (K.adj.induce {v : ℕ | v < K.n}).Reachable
          ⟨(vertOf x).1, (vertOf x).2⟩ ⟨(vertOf y).1, (vertOf y).2⟩ := by
      intro x y heqv
      induction heqv with
      | rel x y hs =>
        rcases hs with rfl | rfl | rfl
        · exact SimpleGraph.Adj.reachable (hK_adj_flag x)
        · have heq : vertOf x = vertOf (M.t1 x) := (hvertOf_eq_iff _ _).mpr (M.sameVertex_t1 x)
          have : (⟨(vertOf x).1, (vertOf x).2⟩ : {v // v < K.n}) = ⟨(vertOf (M.t1 x)).1, (vertOf (M.t1 x)).2⟩ :=
            Subtype.ext (congrArg Fin.val heq)
          rw [this]
        · have heq : vertOf x = vertOf (M.t2 x) := (hvertOf_eq_iff _ _).mpr (M.sameVertex_t2 x)
          have : (⟨(vertOf x).1, (vertOf x).2⟩ : {v // v < K.n}) = ⟨(vertOf (M.t2 x)).1, (vertOf (M.t2 x)).2⟩ :=
            Subtype.ext (congrArg Fin.val heq)
          rw [this]
      | refl _ => exact SimpleGraph.Reachable.refl _
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    have hreach := haux (E.φ a.1) (E.φ b.1) (hM.2.2.2.2 _ _)
    have ha : (⟨(vertOf (E.φ a.1)).1, (vertOf (E.φ a.1)).2⟩ : {v // v < K.n}) = a :=
      Subtype.ext (congrArg Fin.val (hvertOf_φ ⟨a.1, a.2⟩))
    have hb : (⟨(vertOf (E.φ b.1)).1, (vertOf (E.φ b.1)).2⟩ : {v // v < K.n}) = b :=
      Subtype.ext (congrArg Fin.val (hvertOf_φ ⟨b.1, b.2⟩))
    rwa [ha, hb] at hreach
  -- Take a spanning tree `T₀` of `K`!
  obtain ⟨T₀, hT₀_simp, hT₀_n, hT₀_tree, hT₀_len, hT₀_sub⟩ :=
    exists_spanningTree_of_connected hK_simp (show 1 ≤ K.n by change 1 ≤ H.n; omega) hK_conn
  -- Every edge of `H` is an undirected edge of `K`!
  let toSym2 : ℕ × ℕ → Sym2 ℕ := fun p => s(p.1, p.2)
  have hH_in_K : ∀ e ∈ H.edges, toSym2 e ∈ K.edges.map toSym2 := by
    intro e he
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
    have hv := hH.1 (H.edge ⟨j, hj⟩) (List.getElem_mem hj)
    have h1 : vertOf (E.ψ ⟨j, hj⟩) = ⟨(H.edge ⟨j, hj⟩).1, hv.1⟩ := by
      rw [← hvertOf_φ ⟨(H.edge ⟨j, hj⟩).1, hv.1⟩]; exact (hvertOf_eq_iff _ _).mpr (E.hψ_inc ⟨j, hj⟩).1
    have h2 : vertOf (M.t0 (E.ψ ⟨j, hj⟩)) = ⟨(H.edge ⟨j, hj⟩).2, hv.2⟩ := by
      rw [← hvertOf_φ ⟨(H.edge ⟨j, hj⟩).2, hv.2⟩]; exact (hvertOf_eq_iff _ _).mpr (E.hψ_inc ⟨j, hj⟩).2
    have hadjK : K.adj.Adj (H.edge ⟨j, hj⟩).1 (H.edge ⟨j, hj⟩).2 := by
      have := hK_adj_flag (E.ψ ⟨j, hj⟩)
      rwa [h1, h2] at this
    rcases hadjK with ⟨_, ek, hek, hd⟩
    refine List.mem_map.mpr ⟨ek, hek, ?_⟩
    dsimp only [toSym2]
    rw [Sym2.eq_iff]
    exact hd
  let extra : List (ℕ × ℕ) := H.edges.filter fun e => decide (toSym2 e ∉ T₀.edges.map toSym2)
  have hextra_len : extra.length ≤ 2 * H.n - 5 := by
    have hnd_H : (H.edges.map toSym2).Nodup := hH.2.2
    have hnd_ex : (extra.map toSym2).Nodup := by
      have hnd_e : H.edges.Nodup := List.Nodup.of_map toSym2 hnd_H
      exact (List.nodup_map_iff_inj_on (hnd_e.filter _)).mpr fun e₁ he₁ e₂ he₂ hs =>
        (List.nodup_map_iff_inj_on hnd_e).mp hnd_H e₁ (List.mem_of_mem_filter he₁)
          e₂ (List.mem_of_mem_filter he₂) hs
    have hsub_fin : (extra.map toSym2).toFinset ⊆
        (K.edges.map toSym2).toFinset \ (T₀.edges.map toSym2).toFinset := by
      intro s hs
      rw [List.mem_toFinset, List.mem_map] at hs
      rcases hs with ⟨e, he, rfl⟩
      have hfilt := List.of_mem_filter he
      simp only [decide_eq_true_eq] at hfilt
      exact Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (hH_in_K e (List.mem_of_mem_filter he)),
        fun h => hfilt (List.mem_toFinset.mp h)⟩
    have hT₀_fin : (T₀.edges.map toSym2).toFinset ⊆ (K.edges.map toSym2).toFinset := by
      intro s hs
      rcases List.mem_map.mp (List.mem_toFinset.mp hs) with ⟨e, he, rfl⟩
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨e, hT₀_sub e he, rfl⟩)
    have hcard_ex : (extra.map toSym2).toFinset.card = extra.length := by
      rw [List.toFinset_card_of_nodup hnd_ex, List.length_map]
    have hcard_K : (K.edges.map toSym2).toFinset.card = K.edges.length := by
      rw [List.toFinset_card_of_nodup hK_simp.2.2, List.length_map]
    have hcard_T : (T₀.edges.map toSym2).toFinset.card = T₀.edges.length := by
      rw [List.toFinset_card_of_nodup hT₀_simp.2.2, List.length_map]
    have hle := Finset.card_le_card hsub_fin
    rw [Finset.card_sdiff_of_subset hT₀_fin, hcard_ex, hcard_K, hcard_T] at hle
    have hKn : K.n = H.n := rfl
    omega
  refine ⟨T₀, extra, hT₀_simp, hT₀_n, hT₀_tree, hextra_len, ?_, ?_⟩
  · intro e he
    have heH := List.mem_of_mem_filter he
    exact ⟨(hH.1 e heH).1, (hH.1 e heH).2, hH.2.1 e heH⟩
  · intro e he
    by_cases hmem : toSym2 e ∈ T₀.edges.map toSym2
    · left
      rcases List.mem_map.mp hmem with ⟨et, het, hs⟩
      dsimp only [toSym2] at hs
      rw [Sym2.eq_iff] at hs
      exact ⟨hH.2.1 e he, et, het, hs⟩
    · right
      exact List.mem_filter.mpr ⟨he, decide_eq_true hmem⟩

/-! ## Section 2: Tree inflation (attaching pendant leaves to endpoints of non-tree edges) -/

/-- Prefix sums of `c : Fin k → ℕ` up to index `i` (exclusive). -/
private def prefSum {k : ℕ} (c : Fin k → ℕ) (i : Fin k) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.1 < i.1), c j

private lemma prefSum_add_le {k : ℕ} (c : Fin k → ℕ) (i : Fin k) :
    prefSum c i + c i ≤ ∑ j : Fin k, c j := by
  have hsub : insert i (Finset.univ.filter fun j : Fin k => j.1 < i.1) ⊆ Finset.univ :=
    Finset.subset_univ _
  have hnot : i ∉ Finset.univ.filter (fun j : Fin k => j.1 < i.1) := by simp
  calc prefSum c i + c i
      = ∑ j ∈ insert i (Finset.univ.filter fun j : Fin k => j.1 < i.1), c j := by
          rw [Finset.sum_insert hnot, Nat.add_comm]; rfl
    _ ≤ ∑ j : Fin k, c j := Finset.sum_le_sum_of_subset hsub

private lemma prefSum_mono_lt {k : ℕ} (c : Fin k → ℕ) {i j : Fin k} (hij : i.1 < j.1) :
    prefSum c i + c i ≤ prefSum c j := by
  have hsub : insert i (Finset.univ.filter fun r : Fin k => r.1 < i.1) ⊆
      Finset.univ.filter fun r : Fin k => r.1 < j.1 := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    rcases hr with rfl | hr <;> omega
  have hnot : i ∉ Finset.univ.filter (fun r : Fin k => r.1 < i.1) := by simp
  calc prefSum c i + c i
      = ∑ r ∈ insert i (Finset.univ.filter fun r : Fin k => r.1 < i.1), c r := by
          rw [Finset.sum_insert hnot, Nat.add_comm]; rfl
    _ ≤ prefSum c j := Finset.sum_le_sum_of_subset hsub

/-- Attach pendant leaves to a tree `T₀`: given `k` pairs `extra : Fin k → ℕ × ℕ` with vertices
in `< T₀.n` and leaf counts `c : Fin k → ℕ`, attach `c i` leaves to `(extra i).1` and `c i`
leaves to `(extra i).2`, yielding a simple tree `T` on `T₀.n + 2 * ∑ i, c i` vertices. -/
private def inflateTree (T₀ : Graph) {k : ℕ} (extra : Fin k → ℕ × ℕ) (c : Fin k → ℕ) : Graph where
  n := T₀.n + 2 * ∑ i : Fin k, c i
  edges :=
    let S := ∑ i : Fin k, c i
    T₀.edges ++
    ((List.finRange k).flatMap fun i =>
      (List.range (c i)).map fun r => ((extra i).1, T₀.n + prefSum c i + r)) ++
    ((List.finRange k).flatMap fun i =>
      (List.range (c i)).map fun r => ((extra i).2, T₀.n + S + prefSum c i + r))

/-- Vertex ID of the `r`-th `A`-leaf of pair `i` in `inflateTree`. -/
private def leafA (h : ℕ) {k : ℕ} (c : Fin k → ℕ) (i : Fin k) (r : Fin (c i)) : ℕ :=
  h + prefSum c i + r.1

/-- Vertex ID of the `r`-th `B`-leaf of pair `i` in `inflateTree`. -/
private def leafB (h : ℕ) {k : ℕ} (c : Fin k → ℕ) (i : Fin k) (r : Fin (c i)) : ℕ :=
  h + (∑ j : Fin k, c j) + prefSum c i + r.1

private lemma leafA_lt (h : ℕ) {k : ℕ} (c : Fin k → ℕ) (i : Fin k) (r : Fin (c i)) :
    leafA h c i r < h + 2 * ∑ j : Fin k, c j := by
  have := prefSum_add_le c i; dsimp [leafA]; omega

private lemma leafB_lt (h : ℕ) {k : ℕ} (c : Fin k → ℕ) (i : Fin k) (r : Fin (c i)) :
    leafB h c i r < h + 2 * ∑ j : Fin k, c j := by
  have := prefSum_add_le c i; dsimp [leafB]; omega

private lemma leafA_ne_leafB (h : ℕ) {k : ℕ} (c : Fin k → ℕ) (i j : Fin k)
    (r : Fin (c i)) (s : Fin (c j)) :
    leafA h c i r ≠ leafB h c j s := by
  have := prefSum_add_le c i; dsimp [leafA, leafB]; omega

private lemma leafA_inj {h k : ℕ} {c : Fin k → ℕ} {i₁ i₂ : Fin k}
    {r₁ : Fin (c i₁)} {r₂ : Fin (c i₂)} (heq : leafA h c i₁ r₁ = leafA h c i₂ r₂) :
    i₁ = i₂ ∧ r₁.1 = r₂.1 := by
  dsimp [leafA] at heq
  rcases lt_trichotomy i₁.1 i₂.1 with hlt | heqi | hgt
  · have := prefSum_mono_lt c hlt; omega
  · have hi : i₁ = i₂ := Fin.ext heqi; subst hi; exact ⟨rfl, by omega⟩
  · have := prefSum_mono_lt c hgt; omega

private lemma leafB_inj {h k : ℕ} {c : Fin k → ℕ} {i₁ i₂ : Fin k}
    {r₁ : Fin (c i₁)} {r₂ : Fin (c i₂)} (heq : leafB h c i₁ r₁ = leafB h c i₂ r₂) :
    i₁ = i₂ ∧ r₁.1 = r₂.1 := by
  dsimp [leafB] at heq
  rcases lt_trichotomy i₁.1 i₂.1 with hlt | heqi | hgt
  · have := prefSum_mono_lt c hlt; omega
  · have hi : i₁ = i₂ := Fin.ext heqi; subst hi; exact ⟨rfl, by omega⟩
  · have := prefSum_mono_lt c hgt; omega

/-- `inflateTree T₀ extra c` is a simple tree whenever `T₀` is a simple tree. -/
private lemma inflateTree_isSimple_and_isTree {T₀ : Graph} (hT₀ : T₀.IsSimple)
    (hT₀_tree : (T₀.adj.induce {v : ℕ | v < T₀.n}).IsTree)
    {k : ℕ} (extra : Fin k → ℕ × ℕ) (hextra : ∀ i, (extra i).1 < T₀.n ∧ (extra i).2 < T₀.n)
    (c : Fin k → ℕ) :
    let T := inflateTree T₀ extra c
    T.IsSimple ∧ (T.adj.induce {v : ℕ | v < T.n}).IsTree := by
  classical
  let T := inflateTree T₀ extra c
  let S := ∑ i : Fin k, c i
  have hmem_T : ∀ e : ℕ × ℕ, e ∈ T.edges ↔
      e ∈ T₀.edges ∨
      (∃ (i : Fin k) (r : Fin (c i)), e = ((extra i).1, leafA T₀.n c i r)) ∨
      (∃ (i : Fin k) (r : Fin (c i)), e = ((extra i).2, leafB T₀.n c i r)) := by
    intro e
    simp only [T, inflateTree, List.mem_append, List.mem_flatMap, List.mem_map,
      List.mem_finRange, List.mem_range, true_and, or_assoc]
    constructor
    · rintro (h | ⟨i, r, hr, rfl⟩ | ⟨i, r, hr, rfl⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨i, ⟨r, hr⟩, rfl⟩)
      · exact Or.inr (Or.inr ⟨i, ⟨r, hr⟩, rfl⟩)
    · rintro (h | ⟨i, r, rfl⟩ | ⟨i, r, rfl⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨i, r.1, r.2, rfl⟩)
      · exact Or.inr (Or.inr ⟨i, r.1, r.2, rfl⟩)
  have hT_valid : T.IsValid := by
    intro e he
    rcases (hmem_T e).mp he with h | ⟨i, r, rfl⟩ | ⟨i, r, rfl⟩
    · have hv := hT₀.1 e h; exact ⟨by show e.1 < T₀.n + 2 * S; omega, by show e.2 < T₀.n + 2 * S; omega⟩
    · exact ⟨by show (extra i).1 < T₀.n + 2 * S; have := (hextra i).1; omega, leafA_lt T₀.n c i r⟩
    · exact ⟨by show (extra i).2 < T₀.n + 2 * S; have := (hextra i).2; omega, leafB_lt T₀.n c i r⟩
  have hT_ll : ∀ e ∈ T.edges, e.1 ≠ e.2 := by
    intro e he
    rcases (hmem_T e).mp he with h | ⟨i, r, rfl⟩ | ⟨i, r, rfl⟩
    · exact hT₀.2.1 e h
    · have := (hextra i).1; dsimp [leafA]; omega
    · have := (hextra i).2; dsimp [leafB]; omega
  have hT_nd : (T.edges.map fun e => s(e.1, e.2)).Nodup := by
    have hnd_e : T.edges.Nodup := by
      dsimp only [T, inflateTree]
      rw [List.nodup_append, List.nodup_append]
      refine ⟨⟨List.Nodup.of_map _ hT₀.2.2, ?_, ?_⟩, ?_, ?_⟩
      · rw [List.nodup_flatMap]
        refine ⟨fun i _ => List.nodup_range.map (fun r₁ r₂ h => by
          have := congrArg Prod.snd h; omega), ?_⟩
        refine List.Pairwise.imp_of_mem (fun {i₁ i₂} _ _ hne e he₁ he₂ => ?_) (List.nodup_finRange k)
        rcases List.mem_map.mp he₁ with ⟨r₁, hr₁, rfl⟩
        rcases List.mem_map.mp he₂ with ⟨r₂, hr₂, heq⟩
        have h1 := leafA_inj (h := T₀.n) (c := c) (r₁ := ⟨r₁, List.mem_range.mp hr₁⟩)
          (r₂ := ⟨r₂, List.mem_range.mp hr₂⟩) (congrArg Prod.snd heq).symm
        exact hne h1.1
      · intro e₁ he₁ e₂ he₂ heq; subst heq
        rcases List.mem_flatMap.mp he₂ with ⟨i, _, hr⟩
        rcases List.mem_map.mp hr with ⟨r, _, hpair⟩
        have := (hT₀.1 e₁ he₁).2; have := congrArg Prod.snd hpair; omega
      · rw [List.nodup_flatMap]
        refine ⟨fun i _ => List.nodup_range.map (fun r₁ r₂ h => by
          have := congrArg Prod.snd h; omega), ?_⟩
        refine List.Pairwise.imp_of_mem (fun {i₁ i₂} _ _ hne e he₁ he₂ => ?_) (List.nodup_finRange k)
        rcases List.mem_map.mp he₁ with ⟨r₁, hr₁, rfl⟩
        rcases List.mem_map.mp he₂ with ⟨r₂, hr₂, heq⟩
        have h1 := leafB_inj (h := T₀.n) (c := c) (r₁ := ⟨r₁, List.mem_range.mp hr₁⟩)
          (r₂ := ⟨r₂, List.mem_range.mp hr₂⟩) (congrArg Prod.snd heq).symm
        exact hne h1.1
      · intro e₁ he₁ e₂ he₂ heq; subst heq
        rcases List.mem_flatMap.mp he₂ with ⟨i, _, hr⟩
        rcases List.mem_map.mp hr with ⟨r, hr_m, hpair⟩
        rcases List.mem_append.mp he₁ with hT0 | hA
        · have := (hT₀.1 e₁ hT0).2; have := congrArg Prod.snd hpair; omega
        · rcases List.mem_flatMap.mp hA with ⟨i₁, _, hr₁⟩
          rcases List.mem_map.mp hr₁ with ⟨r₁, hr₁_m, hpair₁⟩
          exact leafA_ne_leafB T₀.n c i₁ i ⟨r₁, List.mem_range.mp hr₁_m⟩ ⟨r, List.mem_range.mp hr_m⟩
            ((congrArg Prod.snd hpair₁).trans (congrArg Prod.snd hpair).symm)
    refine (List.nodup_map_iff_inj_on hnd_e).mpr fun e₁ he₁ e₂ he₂ hs => ?_
    rw [Sym2.eq_iff] at hs
    rcases (hmem_T e₁).mp he₁ with h1 | ⟨i₁, r₁, rfl⟩ | ⟨i₁, r₁, rfl⟩ <;>
      rcases (hmem_T e₂).mp he₂ with h2 | ⟨i₂, r₂, rfl⟩ | ⟨i₂, r₂, rfl⟩
    · exact (List.nodup_map_iff_inj_on (List.Nodup.of_map _ hT₀.2.2)).mp hT₀.2.2 e₁ h1 e₂ h2
        (Sym2.eq_iff.mpr hs)
    · have := (hT₀.1 e₁ h1); rcases hs with ⟨_, h⟩ | ⟨h, _⟩ <;> (dsimp [leafA] at h; omega)
    · have := (hT₀.1 e₁ h1); rcases hs with ⟨_, h⟩ | ⟨h, _⟩ <;> (dsimp [leafB] at h; omega)
    · have := (hT₀.1 e₂ h2); rcases hs with ⟨_, h⟩ | ⟨_, h⟩ <;> (dsimp [leafA] at h; omega)
    · rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · have := (hextra i₁).1; dsimp [leafA] at h1; omega
    · rcases hs with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact absurd h2 (leafA_ne_leafB T₀.n c i₁ i₂ r₁ r₂)
      · have := (hextra i₁).1; dsimp [leafB] at h1; omega
    · have := (hT₀.1 e₂ h2); rcases hs with ⟨_, h⟩ | ⟨_, h⟩ <;> (dsimp [leafB] at h; omega)
    · rcases hs with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact absurd h2.symm (leafA_ne_leafB T₀.n c i₂ i₁ r₂ r₁)
      · have := (hextra i₁).2; dsimp [leafA] at h1; omega
    · rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · have := (hextra i₁).2; dsimp [leafB] at h1; omega
  have hT_simp : T.IsSimple := ⟨hT_valid, hT_ll, hT_nd⟩
  -- Every vertex `v ≥ T₀.n` in `T` is a leaf attached to a unique core vertex `parent v < T₀.n`!
  have hleaf_parent : ∀ v : ℕ, T₀.n ≤ v → v < T.n →
      ∃ p < T₀.n, T.adj.Adj p v ∧ ∀ q, T.adj.Adj v q → q = p := by
    intro v hv_ge hv_lt
    -- Locate `(i, r)` in either the `A`-block (`< T₀.n + S`) or the `B`-block (`≥ T₀.n + S`)!
    have hlocate : ∀ d < S, ∃ (i : Fin k) (r : Fin (c i)), d = prefSum c i + r.1 := by
      intro d hd
      -- Induct on `m` (smallest `i` with `d < prefSum c i + c i`)!
      have hex_i : ∃ i : Fin k, d < prefSum c i + c i := by
        by_contra hno; push Not at hno
        have hsum_le : ∀ m ≤ k, ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.1 < m), c j ≤ d := by
          intro m
          induction m with
          | zero => intro _; simp
          | succ m ihm =>
            intro hmk
            have hfilt : Finset.univ.filter (fun j : Fin k => j.1 < m + 1) =
                insert ⟨m, hmk⟩ (Finset.univ.filter fun j : Fin k => j.1 < m) := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Fin.ext_iff]; omega
            rw [hfilt, Finset.sum_insert (by simp), Nat.add_comm]
            exact hno ⟨m, hmk⟩
        have hfull : Finset.univ.filter (fun j : Fin k => j.1 < k) = Finset.univ := by
          ext j; simp
        have := hsum_le k le_rfl
        rw [hfull] at this; omega
      have hex_idx : ∃ idx, ∃ h : idx < k, d < prefSum c ⟨idx, h⟩ + c ⟨idx, h⟩ :=
        let ⟨i, hi⟩ := hex_i; ⟨i.1, i.2, hi⟩
      let i0 : ℕ := Nat.find hex_idx
      obtain ⟨hi0, hlt0⟩ := Nat.find_spec hex_idx
      have hge0 : prefSum c ⟨i0, hi0⟩ ≤ d := by
        rcases eq_or_lt_of_le (Nat.zero_le i0) with h0 | hpos
        · simp [prefSum, ← h0]
        · have hprev := Nat.find_min hex_idx (show i0 - 1 < i0 by omega)
          push Not at hprev
          have hle := hprev (by omega)
          have hfilt : Finset.univ.filter (fun j : Fin k => j.1 < i0) =
              insert ⟨i0 - 1, by omega⟩ (Finset.univ.filter fun j : Fin k => j.1 < i0 - 1) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff]; omega
          dsimp [prefSum] at hle ⊢
          rw [hfilt, Finset.sum_insert (by simp), Nat.add_comm]
          exact hle
      have hlt0' : d < prefSum c ⟨i0, hi0⟩ + c ⟨i0, hi0⟩ := hlt0
      exact ⟨⟨i0, hi0⟩, ⟨d - prefSum c ⟨i0, hi0⟩, Nat.sub_lt_left_of_lt_add hge0 hlt0'⟩,
        (Nat.add_sub_of_le hge0).symm⟩
    by_cases hblock : v < T₀.n + S
    · obtain ⟨i, r, hr⟩ := hlocate (v - T₀.n) (by omega)
      have hv_eq : v = leafA T₀.n c i r := by dsimp [leafA]; omega
      refine ⟨(extra i).1, (hextra i).1, ?_, ?_⟩
      · refine ⟨by have := (hextra i).1; omega, ((extra i).1, leafA T₀.n c i r),
          (hmem_T _).mpr (Or.inr (Or.inl ⟨i, r, rfl⟩)), Or.inl ⟨rfl, hv_eq.symm⟩⟩
      · rintro q ⟨_, e, he, hdir⟩
        rcases (hmem_T e).mp he with h0 | ⟨i', r', rfl⟩ | ⟨i', r', rfl⟩
        · have := hT₀.1 e h0; rcases hdir with ⟨h1, _⟩ | ⟨_, h1⟩ <;> omega
        · rcases hdir with ⟨h1, _⟩ | ⟨h1, h2⟩
          · have := (hextra i').1; omega
          · have ⟨hi, _⟩ := leafA_inj (hv_eq.symm.trans h2.symm)
            subst hi; exact h1.symm
        · rcases hdir with ⟨h1, _⟩ | ⟨_, h2⟩
          · have := (hextra i').2; omega
          · exact absurd (hv_eq.symm.trans h2.symm) (leafA_ne_leafB T₀.n c i i' r r')
    · obtain ⟨i, r, hr⟩ := hlocate (v - (T₀.n + S)) (by show v - (T₀.n + S) < S; change v < T₀.n + 2 * S at hv_lt; omega)
      have hv_eq : v = leafB T₀.n c i r := by dsimp [leafB]; omega
      refine ⟨(extra i).2, (hextra i).2, ?_, ?_⟩
      · refine ⟨by have := (hextra i).2; omega, ((extra i).2, leafB T₀.n c i r),
          (hmem_T _).mpr (Or.inr (Or.inr ⟨i, r, rfl⟩)), Or.inl ⟨rfl, hv_eq.symm⟩⟩
      · rintro q ⟨_, e, he, hdir⟩
        rcases (hmem_T e).mp he with h0 | ⟨i', r', rfl⟩ | ⟨i', r', rfl⟩
        · have := hT₀.1 e h0; rcases hdir with ⟨h1, _⟩ | ⟨_, h1⟩ <;> omega
        · rcases hdir with ⟨h1, _⟩ | ⟨_, h2⟩
          · have := (hextra i').1; omega
          · exact absurd (h2.trans hv_eq) (leafA_ne_leafB T₀.n c i' i r' r)
        · rcases hdir with ⟨h1, _⟩ | ⟨h1, h2⟩
          · have := (hextra i').2; omega
          · have ⟨hi, _⟩ := leafB_inj (hv_eq.symm.trans h2.symm)
            subst hi; exact h1.symm
  -- Prove `T` is a tree: connected + acyclic!
  have hT_conn : (T.adj.induce {v : ℕ | v < T.n}).Connected := by
    obtain ⟨⟨r₀, hr₀⟩⟩ := hT₀_tree.connected.nonempty
    let emb : (T₀.adj.induce {v : ℕ | v < T₀.n}) →g (T.adj.induce {v : ℕ | v < T.n}) :=
      ⟨fun x => ⟨x.1, by show x.1 < T₀.n + 2 * S; have hx : x.1 < T₀.n := x.2; omega⟩,
       fun ⟨hne, e, he, hd⟩ => ⟨hne, e, (hmem_T e).mpr (Or.inl he), hd⟩⟩
    have hto_core : ∀ a : {v // v < T.n}, (T.adj.induce {v : ℕ | v < T.n}).Reachable a (emb ⟨r₀, hr₀⟩) := by
      intro a
      by_cases ha : a.1 < T₀.n
      · obtain ⟨w⟩ := hT₀_tree.connected.preconnected ⟨a.1, ha⟩ ⟨r₀, hr₀⟩
        exact ⟨w.map emb⟩
      · obtain ⟨p, hp_lt, hp_adj, _⟩ := hleaf_parent a.1 (by omega) a.2
        obtain ⟨w⟩ := hT₀_tree.connected.preconnected ⟨p, hp_lt⟩ ⟨r₀, hr₀⟩
        have hstep : (T.adj.induce {v : ℕ | v < T.n}).Adj a (emb ⟨p, hp_lt⟩) := hp_adj.symm
        exact hstep.reachable.trans ⟨w.map emb⟩
    refine { nonempty := ⟨emb ⟨r₀, hr₀⟩⟩, preconnected := fun a b => (hto_core a).trans (hto_core b).symm }
  have hT_acyc : (T.adj.induce {v : ℕ | v < T.n}).IsAcyclic := by
    intro v cyc hc
    -- No vertex `w ∈ cyc.support` can have `w.1 ≥ T₀.n` (every such vertex has degree 1 in `T`!)
    have hno_leaf : ∀ x ∈ cyc.support, x.1 < T₀.n := by
      intro x hx
      by_contra hge
      obtain ⟨p, _, _, hp_uniq⟩ := hleaf_parent x.1 (by omega) x.2
      -- Rotate cycle `cyc` to start at `x`: both first and last neighbors on the cycle equal `p`, contradicting `IsCycle`!
      have hc' := hc.rotate hx
      cases hr : cyc.rotate x hx with
      | nil => exact absurd hr hc'.ne_nil
      | @cons _ y _ hxy q =>
        cases hq : q.reverse with
        | nil => exact hxy.ne rfl
        | @cons _ z _ hxz q' =>
          have hy_eq : y.1 = p := hp_uniq y.1 hxy
          have hz_eq : z.1 = p := hp_uniq z.1 hxz
          have hyz : y = z := Subtype.ext (hy_eq.trans hz_eq.symm)
          -- `s(x, y)` appears at head of `(cyc.rotate x hx).edges` AND `s(z, x) = s(x, y)` appears in `q.edges`!
          have hnd_e := hc'.edges_nodup
          rw [hr, SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd_e
          have hmem_q : s(z, x) ∈ q.edges := by
            have h1 : s(x, z) ∈ q.reverse.edges := by rw [hq]; simp
            rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at h1
            rwa [Sym2.eq_swap]
          have hsy : s(x, y) = s(z, x) := by rw [hyz, Sym2.eq_swap]
          exact hnd_e.1 (hsy ▸ hmem_q)
    -- Every edge of `cyc` stays in `< T₀.n`, hence is an edge of `T₀`!
    have hadj_core : ∀ a b : {z // z < T.n}, a.1 < T₀.n → b.1 < T₀.n →
        T.adj.Adj a.1 b.1 → T₀.adj.Adj a.1 b.1 := by
      rintro a b ha hb ⟨hne, e, he, hd⟩
      rcases (hmem_T e).mp he with h0 | ⟨i, r, rfl⟩ | ⟨i, r, rfl⟩
      · exact ⟨hne, e, h0, hd⟩
      · rcases hd with ⟨_, h⟩ | ⟨_, h⟩ <;> (dsimp [leafA] at h; omega)
      · rcases hd with ⟨_, h⟩ | ⟨_, h⟩ <;> (dsimp [leafB] at h; omega)
    have hlift : ∀ {a b : {z // z < T.n}} (q : (T.adj.induce {z | z < T.n}).Walk a b)
        (hq : ∀ x ∈ q.support, x.1 < T₀.n),
        ∃ q₀ : (T₀.adj.induce {z | z < T₀.n}).Walk ⟨a.1, hq a q.start_mem_support⟩
          ⟨b.1, hq b q.end_mem_support⟩,
          q₀.support.map Subtype.val = q.support.map Subtype.val ∧
          q₀.edges.map (Sym2.map Subtype.val) = q.edges.map (Sym2.map Subtype.val) ∧
          q₀.length = q.length := by
      intro a b q hq
      induction q with
      | nil => exact ⟨.nil, rfl, rfl, rfl⟩
      | @cons a b d hab r ihr =>
        obtain ⟨r₀, hsup, hedg, hlen⟩ := ihr (fun x hx => hq x (List.mem_cons_of_mem _ hx))
        have hstep : (T₀.adj.induce {z | z < T₀.n}).Adj
            ⟨a.1, hq a (by simp)⟩ ⟨b.1, hq b (by simp)⟩ :=
          hadj_core a b (hq a (by simp)) (hq b (by simp)) hab
        exact ⟨.cons hstep r₀,
          by simp only [SimpleGraph.Walk.support_cons, List.map_cons, hsup],
          by simp only [SimpleGraph.Walk.edges_cons, List.map_cons, hedg]; rfl,
          by simp [hlen]⟩
    obtain ⟨c₀, hsup₀, hedg₀, hlen₀⟩ := hlift cyc hno_leaf
    have hc₀_cyc : c₀.IsCycle := by
      rw [SimpleGraph.Walk.isCycle_def]
      refine ⟨?_, ?_, ?_⟩
      · rw [SimpleGraph.Walk.isTrail_def]
        have hnd_map : (cyc.edges.map (Sym2.map Subtype.val)).Nodup :=
          hc.edges_nodup.map (Sym2.map.injective Subtype.val_injective)
        exact List.Nodup.of_map (Sym2.map Subtype.val) (hedg₀.symm ▸ hnd_map)
      · intro hnil; rw [hnil, SimpleGraph.Walk.length_nil] at hlen₀; have := hc.three_le_length; omega
      · have hnd_c : (cyc.support.tail.map Subtype.val).Nodup :=
          hc.support_nodup.map (fun _ _ h => Subtype.ext h)
        have htail : c₀.support.tail.map Subtype.val = cyc.support.tail.map Subtype.val := by
          have := congrArg List.tail hsup₀
          simpa [List.map_tail] using this
        exact List.Nodup.of_map Subtype.val (htail ▸ hnd_c)
    exact hT₀_tree.isAcyclic c₀ hc₀_cyc
  exact ⟨hT_simp, ⟨hT_conn, hT_acyc⟩⟩

/-! ## Section 3: Leaf and Seymour `5.1` -/

/-- Helper: every simple graph `H` is a minor of `completeGraph H.n`. -/
private lemma simple_hasMinor_completeGraph {H : Graph} (hH : H.IsSimple) :
    H.HasMinor (completeGraph H.n) := by
  obtain ⟨M, hM, _⟩ := exists_minorModel_of_branches (G := completeGraph H.n) hH.1
    (fun x => [x.1])
    (fun x v hv => by simp at hv; exact hv ▸ x.2)
    (fun x => {
      nonempty := ⟨⟨x.1, by simp⟩⟩
      preconnected := fun ⟨a, ha⟩ ⟨b, hb⟩ => by
        simp at ha hb; subst ha; subst hb; exact SimpleGraph.Reachable.refl _ })
    (fun x y hne => Set.disjoint_left.mpr fun v hvx hvy => by
      simp only [Set.mem_ofPred_eq, List.mem_singleton] at hvx hvy
      exact hne (Fin.ext (hvx.symm.trans hvy)))
    (fun j => by
      have hv := hH.1 (H.edge j) (List.getElem_mem j.2)
      have hll := hH.2.1 (H.edge j) (List.getElem_mem j.2)
      exact ⟨hv.1, hv.2, (H.edge j).1, by simp, (H.edge j).2, by simp,
        completeGraph_adj_iff.mpr ⟨hv.1, hv.2, hll⟩⟩)
  exact ⟨M, hM⟩

/-- Helper: a simple graph `H` whose edges are all edges of `T₀` (`H.n = T₀.n`) is a minor of `T₀`. -/
private lemma hasMinor_of_adj_le {H T₀ : Graph} (hH : H.IsSimple) (hn : H.n = T₀.n)
    (hadj : ∀ e ∈ H.edges, T₀.adj.Adj e.1 e.2) : H.HasMinor T₀ := by
  obtain ⟨M, hM, _⟩ := exists_minorModel_of_branches (G := T₀) hH.1
    (fun x => [x.1])
    (fun x v hv => by simp at hv; rw [hv, ← hn]; exact x.2)
    (fun x => {
      nonempty := ⟨⟨x.1, by simp⟩⟩
      preconnected := fun ⟨a, ha⟩ ⟨b, hb⟩ => by
        simp at ha hb; subst ha; subst hb; exact SimpleGraph.Reachable.refl _ })
    (fun x y hne => Set.disjoint_left.mpr fun v hvx hvy => by
      simp only [Set.mem_ofPred_eq, List.mem_singleton] at hvx hvy
      exact hne (Fin.ext (hvx.symm.trans hvy)))
    (fun j => by
      have hv := hH.1 (H.edge j) (List.getElem_mem j.2)
      exact ⟨hv.1, hv.2, (H.edge j).1, by simp, (H.edge j).2, by simp,
        hadj (H.edge j) (List.getElem_mem j.2)⟩)
  exact ⟨M, hM⟩

/-- Helper: `Graph.TreewidthGt` is antitone in the threshold. -/
private lemma treewidthGt_of_le {G : Graph} {w₁ w₂ : ℕ} (hle : w₁ ≤ w₂)
    (h : G.TreewidthGt w₂) : G.TreewidthGt w₁ := fun D hD => by
  obtain ⟨t, ht⟩ := h D hD
  exact ⟨t, by omega⟩

/-- Core assembly of Leaf and Seymour `5.1`: given `LeftContains A B T` for the inflated tree
`T = inflateTree T₀ exFn (ls15Coeff g H.n m)` and a linkage oracle on `Z = A ∩ B` in
`induceGraph G B`, produces a minor model `MH` of `H` in `G` every branch set of which meets
`A ∩ B`. -/
private lemma ls15_5_1_assemble {H T₀ G : Graph} {g m : ℕ} (hH : H.IsSimple)
    (hT₀ : T₀.IsSimple) (hT₀n : T₀.n = H.n)
    (hT₀_tree : (T₀.adj.induce {v : ℕ | v < T₀.n}).IsTree)
    {exFn : Fin (m + 1) → ℕ × ℕ}
    (hexFn_v : ∀ i, (exFn i).1 < T₀.n ∧ (exFn i).2 < T₀.n)
    (hcover : ∀ e ∈ H.edges, T₀.adj.Adj e.1 e.2 ∨ ∃ i : Fin (m + 1), exFn i = e)
    {A B : Finset ℕ}
    (hLeft : G.LeftContains A B (inflateTree T₀ exFn (ls15Coeff g H.n m)))
    (hQ_ex : ∀ (AA BB : Fin (m + 1) → Finset ℕ),
      (∀ i, AA i ⊆ A ∩ B) → (∀ i, BB i ⊆ A ∩ B) →
      (∀ i, (AA i).card = ls15Coeff g H.n m i) →
      (∀ i, (BB i).card = ls15Coeff g H.n m i) →
      (∀ i, Disjoint (AA i) (BB i)) →
      (∀ i j, i ≠ j → Disjoint (AA i ∪ BB i) (AA j ∪ BB j)) →
      ∃ Q : ∀ i : Fin (m + 1), (induceGraph G B).XYPath (AA i) (BB i),
        (∀ i, (induceGraph G B).IsZProperPath (A ∩ B) (Q i).walk) ∧
        (∀ i j, i ≠ j → ∀ v ∈ (Q i).walk.support, v ∉ (Q j).walk.support)) :
    ∃ MH : MinorModel, MinorModel.IsModel H G MH ∧
      ∀ x < H.n, ∃ z ∈ MH.branchSet x, z ∈ A ∩ B := by
  classical
  let c : Fin (m + 1) → ℕ := ls15Coeff g H.n m
  let S : ℕ := ∑ i : Fin (m + 1), c i
  let T : Graph := inflateTree T₀ exFn c
  have hTn : T.n = H.n + 2 * S := by simp [T, inflateTree, hT₀n, S]
  obtain ⟨hT_simp, _⟩ := inflateTree_isSimple_and_isTree hT₀ hT₀_tree exFn hexFn_v c
  let GB : Graph := induceGraph G B
  let Z : Finset ℕ := A ∩ B
  rcases hLeft with ⟨hsepAB, _, M_T, hMT_model, hMT_inA, hMT_uniq⟩
  have hex_z : ∀ x : Fin T.n, ∃ z, z ∈ M_T.branchSet x.1 ∧ z ∈ Z :=
    fun x => let ⟨z, hz, _⟩ := hMT_uniq x.1 x.2; ⟨z, hz⟩
  choose zOf hzOf_b hzOf_Z using hex_z
  have hzOf_inj : Function.Injective zOf := fun x y heq => by
    by_contra hne
    exact Set.disjoint_left.mp
      (hMT_model.2.2.2.2.1 x.1 x.2 y.1 y.2 (fun h => hne (Fin.ext h)))
      (hzOf_b x) (heq ▸ hzOf_b y)
  let fA : (i : Fin (m + 1)) → Fin (c i) → Fin T.n := fun i r =>
    ⟨leafA H.n c i r, hTn.symm ▸ leafA_lt H.n c i r⟩
  let fB : (i : Fin (m + 1)) → Fin (c i) → Fin T.n := fun i r =>
    ⟨leafB H.n c i r, hTn.symm ▸ leafB_lt H.n c i r⟩
  let AA : Fin (m + 1) → Finset ℕ := fun i => Finset.univ.image fun r => zOf (fA i r)
  let BB : Fin (m + 1) → Finset ℕ := fun i => Finset.univ.image fun r => zOf (fB i r)
  have hAA_sub : ∀ i, AA i ⊆ Z := fun i z hz => by
    rcases Finset.mem_image.mp hz with ⟨r, _, rfl⟩; exact hzOf_Z _
  have hBB_sub : ∀ i, BB i ⊆ Z := fun i z hz => by
    rcases Finset.mem_image.mp hz with ⟨r, _, rfl⟩; exact hzOf_Z _
  have hAA_card : ∀ i, (AA i).card = ls15Coeff g H.n m i := fun i => by
    rw [Finset.card_image_of_injective _ (fun r₁ r₂ h => by
      have := congrArg Fin.val (hzOf_inj h)
      exact Fin.ext (leafA_inj this).2), Finset.card_fin]
  have hBB_card : ∀ i, (BB i).card = ls15Coeff g H.n m i := fun i => by
    rw [Finset.card_image_of_injective _ (fun r₁ r₂ h => by
      have := congrArg Fin.val (hzOf_inj h)
      exact Fin.ext (leafB_inj this).2), Finset.card_fin]
  have hAB_disj : ∀ i j, Disjoint (AA i) (BB j) := fun i j =>
    Finset.disjoint_left.mpr fun z hzA hzB => by
      rcases Finset.mem_image.mp hzA with ⟨r, _, rfl⟩
      rcases Finset.mem_image.mp hzB with ⟨s, _, heq⟩
      exact leafA_ne_leafB H.n c i j r s (congrArg Fin.val (hzOf_inj heq.symm))
  have hAA_disj : ∀ i j, i ≠ j → Disjoint (AA i) (AA j) := fun i j hij =>
    Finset.disjoint_left.mpr fun z h1 h2 => by
      rcases Finset.mem_image.mp h1 with ⟨r₁, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨r₂, _, heq⟩
      exact hij (leafA_inj (congrArg Fin.val (hzOf_inj heq.symm))).1
  have hBB_disj : ∀ i j, i ≠ j → Disjoint (BB i) (BB j) := fun i j hij =>
    Finset.disjoint_left.mpr fun z h1 h2 => by
      rcases Finset.mem_image.mp h1 with ⟨r₁, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨r₂, _, heq⟩
      exact hij (leafB_inj (congrArg Fin.val (hzOf_inj heq.symm))).1
  have hpair_disj : ∀ i j, i ≠ j → Disjoint (AA i ∪ BB i) (AA j ∪ BB j) := fun i j hij => by
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨⟨hAA_disj i j hij, hAB_disj i j⟩, ⟨(hAB_disj j i).symm, hBB_disj i j hij⟩⟩
  obtain ⟨Q, hQ_prop, hQ_disj⟩ :=
    hQ_ex AA BB hAA_sub hBB_sub hAA_card hBB_card (fun i => hAB_disj i i) hpair_disj
  have hkA_ex : ∀ i : Fin (m + 1), ∃ r : Fin (c i), (Q i).start = zOf (fA i r) := fun i => by
    rcases Finset.mem_image.mp (Q i).start_mem with ⟨r, _, hr⟩; exact ⟨r, hr.symm⟩
  have hkB_ex : ∀ i : Fin (m + 1), ∃ s : Fin (c i), (Q i).finish = zOf (fB i s) := fun i => by
    rcases Finset.mem_image.mp (Q i).finish_mem with ⟨s, _, hs⟩; exact ⟨s, hs.symm⟩
  choose kA hkA using hkA_ex
  choose kB hkB using hkB_ex
  have hQ_inB : ∀ i w, w ∈ (Q i).walk.support → w ∈ B := by
    intro i w hw
    have hlen1 : 1 ≤ (Q i).walk.length := (hQ_prop i).2.1
    have haux : ∀ {a b : ℕ} (q : GB.adj.Walk a b), 1 ≤ q.length → ∀ z ∈ q.support, z ∈ B := by
      intro a b q
      induction q with
      | nil => intro hql; simp at hql
      | @cons a c d hac q' ihq =>
        intro _ z hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact (induceGraph_adj_iff.mp hac).2.1
        · cases q' with
          | nil =>
            simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz'
            exact hz' ▸ (induceGraph_adj_iff.mp hac).2.2
          | @cons _ e _ hce q'' =>
            exact ihq (by simp) z hz'
    exact haux (Q i).walk hlen1 w hw
  have hQ_int_notA : ∀ i w, w ∈ (Q i).walk.support → w ≠ (Q i).start → w ≠ (Q i).finish →
      w ∉ A := by
    intro i w hw hns hnf hwA
    have hwZ : w ∈ Z := Finset.mem_inter.mpr ⟨hwA, hQ_inB i w hw⟩
    rcases (hQ_prop i).2.2.2.2 w hw hwZ with rfl | rfl
    · exact hns rfl
    · exact hnf rfl
  let prefixQ : Fin (m + 1) → List ℕ := fun i => (Q i).walk.support.dropLast
  have hQ_sup_eq : ∀ i, (Q i).walk.support = prefixQ i ++ [(Q i).finish] := by
    intro i
    have hne : (Q i).walk.support ≠ [] := SimpleGraph.Walk.support_ne_nil _
    have hlast : (Q i).walk.support.getLast hne = (Q i).finish :=
      SimpleGraph.Walk.getLast_support _
    conv_lhs => rw [← List.dropLast_append_getLast hne, hlast]
  have hprefix_sub : ∀ i w, w ∈ prefixQ i → w ∈ (Q i).walk.support ∧ w ≠ (Q i).finish := by
    intro i w hw
    have hmem : w ∈ (Q i).walk.support := by rw [hQ_sup_eq i]; exact List.mem_append_left _ hw
    have hnd : (Q i).walk.support.Nodup := (hQ_prop i).1.support_nodup
    rw [hQ_sup_eq i, List.nodup_append] at hnd
    exact ⟨hmem, fun heq => hnd.2.2 w hw (Q i).finish (List.mem_singleton.mpr rfl) heq⟩
  have hprefix_start : ∀ i, (Q i).start ∈ prefixQ i := by
    intro i
    have hne_sf : (Q i).start ≠ (Q i).finish := fun h =>
      Finset.disjoint_left.mp (hAB_disj i i) (Q i).start_mem (h ▸ (Q i).finish_mem)
    have hm : (Q i).start ∈ prefixQ i ++ [(Q i).finish] := by
      rw [← hQ_sup_eq i]; exact (Q i).walk.start_mem_support
    exact (List.mem_append.mp hm).resolve_right (by simpa using hne_sf)
  have hprefix_last : ∀ i, ∃ p ∈ prefixQ i, G.adj.Adj p (Q i).finish := by
    intro i
    have haux : ∀ {a b : ℕ} (q : GB.adj.Walk a b), 1 ≤ q.length →
        ∃ p ∈ q.support.dropLast, G.adj.Adj p b := by
      intro a b q hql
      induction q with
      | nil => simp at hql
      | @cons a c d hac q' ihq =>
        cases q' with
        | nil =>
          exact ⟨a, by simp, (induceGraph_adj_iff.mp hac).1⟩
        | @cons _ e _ hce q'' =>
          obtain ⟨p, hp, hadj⟩ := ihq (by simp)
          refine ⟨p, ?_, hadj⟩
          rw [SimpleGraph.Walk.support_cons, List.dropLast_cons_of_ne_nil
            (SimpleGraph.Walk.support_ne_nil _)]
          exact List.mem_cons_of_mem a hp
    exact haux (Q i).walk (hQ_prop i).2.1
  have hprefix_conn : ∀ i, G.IsConnectedSet {w | w ∈ prefixQ i} := by
    intro i
    have haux : ∀ {a b : ℕ} (q : GB.adj.Walk a b) (hq : q.IsPath)
        {w : ℕ} (hw : w ∈ q.support.dropLast),
          (G.adj.induce {z | z ∈ q.support.dropLast}).Reachable
            ⟨a, by
              cases q with
              | nil => simp at hw
              | cons _ r => rw [SimpleGraph.Walk.support_cons,
                  List.dropLast_cons_of_ne_nil (SimpleGraph.Walk.support_ne_nil _)]; simp⟩
            ⟨w, hw⟩ := by
      intro a b q hq w hw
      induction q with
      | nil => simp at hw
      | @cons a c d hac r ihr =>
        rw [SimpleGraph.Walk.support_cons,
          List.dropLast_cons_of_ne_nil (SimpleGraph.Walk.support_ne_nil _)] at hw
        rcases List.mem_cons.mp hw with rfl | hwr
        · exact SimpleGraph.Reachable.refl _
        · have hstep : (G.adj.induce {z | z ∈ (SimpleGraph.Walk.cons hac r).support.dropLast}).Adj
              ⟨a, by rw [SimpleGraph.Walk.support_cons,
                List.dropLast_cons_of_ne_nil (SimpleGraph.Walk.support_ne_nil _)]; simp⟩
              ⟨c, by
                rw [SimpleGraph.Walk.support_cons,
                  List.dropLast_cons_of_ne_nil (SimpleGraph.Walk.support_ne_nil _)]
                refine List.mem_cons_of_mem a ?_
                cases r with
                | nil => simp at hwr
                | cons _ r' =>
                  rw [SimpleGraph.Walk.support_cons,
                    List.dropLast_cons_of_ne_nil (SimpleGraph.Walk.support_ne_nil _)]; simp⟩ :=
            (induceGraph_adj_iff.mp hac).1
          have hr_path : r.IsPath := (SimpleGraph.Walk.cons_isPath_iff _ _).mp hq |>.1
          obtain ⟨p⟩ := ihr hr_path hwr
          let emb : (G.adj.induce {z | z ∈ r.support.dropLast}) →g
              (G.adj.induce {z | z ∈ (SimpleGraph.Walk.cons hac r).support.dropLast}) :=
            ⟨fun z => ⟨z.1, by
              rw [SimpleGraph.Walk.support_cons,
                List.dropLast_cons_of_ne_nil (SimpleGraph.Walk.support_ne_nil _)]
              exact List.mem_cons_of_mem a z.2⟩, fun h => h⟩
          exact hstep.reachable.trans ⟨p.map emb⟩
    refine { nonempty := ⟨⟨(Q i).start, hprefix_start i⟩⟩, preconnected := fun ⟨u, hu⟩ ⟨v, hv⟩ => ?_ }
    exact (haux (Q i).walk (hQ_prop i).1 hu).symm.trans (haux (Q i).walk (hQ_prop i).1 hv)
  let BH : Fin H.n → List ℕ := fun x =>
    M_T.branch.getD x.1 [] ++
    ((List.finRange (m + 1)).flatMap fun i =>
      if (exFn i).1 = x.1 then M_T.branch.getD (fA i (kA i)).1 [] ++ prefixQ i else []) ++
    ((List.finRange (m + 1)).flatMap fun i =>
      if (exFn i).2 = x.1 then M_T.branch.getD (fB i (kB i)).1 [] else [])
  have hmem_BH : ∀ (x : Fin H.n) (w : ℕ), w ∈ BH x ↔
      w ∈ M_T.branchSet x.1 ∨
      (∃ i : Fin (m + 1), (exFn i).1 = x.1 ∧ (w ∈ M_T.branchSet (fA i (kA i)).1 ∨ w ∈ prefixQ i)) ∨
      (∃ i : Fin (m + 1), (exFn i).2 = x.1 ∧ w ∈ M_T.branchSet (fB i (kB i)).1) := by
    intro x w
    simp only [BH, MinorModel.branchSet, List.mem_append, List.mem_flatMap,
      List.mem_finRange, true_and, or_assoc]
    constructor
    · rintro (h | ⟨i, hi⟩ | ⟨i, hi⟩)
      · exact Or.inl h
      · split_ifs at hi with h1
        · exact Or.inr (Or.inl ⟨i, h1, List.mem_append.mp hi⟩)
        · simp at hi
      · split_ifs at hi with h2
        · exact Or.inr (Or.inr ⟨i, h2, hi⟩)
        · simp at hi
    · rintro (h | ⟨i, h1, hi⟩ | ⟨i, h2, hi⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨i, by simp only [h1, ↓reduceIte, List.mem_append]; exact hi⟩)
      · exact Or.inr (Or.inr ⟨i, by simp only [h2, ↓reduceIte]; exact hi⟩)
  have hMT_edge_of_adj : ∀ u v : ℕ, T.adj.Adj u v →
      ∃ a ∈ M_T.branchSet u, ∃ b ∈ M_T.branchSet v, G.adj.Adj a b := by
    rintro u v ⟨hne, e, he, hdir⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
    rcases hMT_model.2.2.2.2.2 ⟨j, hj⟩ with ⟨hk, a, ha, b, hb, hjoins⟩
    have hv := hT_simp.1 (T.edge ⟨j, hj⟩) (List.getElem_mem hj)
    have hll := hT_simp.2.1 (T.edge ⟨j, hj⟩) (List.getElem_mem hj)
    have hab : a ≠ b := fun h => Set.disjoint_left.mp
      (hMT_model.2.2.2.2.1 _ hv.1 _ hv.2 hll) ha (h ▸ hb)
    rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨a, h1 ▸ ha, b, h2 ▸ hb, hab, G.edge ⟨M_T.edge.getD j 0, hk⟩, List.getElem_mem hk, hjoins⟩
    · exact ⟨b, h2 ▸ hb, a, h1 ▸ ha, hab.symm, G.edge ⟨M_T.edge.getD j 0, hk⟩, List.getElem_mem hk,
        by rcases hjoins with ⟨p1, p2⟩ | ⟨p1, p2⟩; exact Or.inr ⟨p1, p2⟩; exact Or.inl ⟨p1, p2⟩⟩
  have hT_adj_leafA : ∀ i r, T.adj.Adj (exFn i).1 (fA i r).1 := fun i r => by
    refine ⟨by have := (hexFn_v i).1; dsimp [fA, leafA]; omega,
      ((exFn i).1, leafA H.n c i r), ?_, Or.inl ⟨rfl, rfl⟩⟩
    simp only [T, inflateTree, List.mem_append, List.mem_flatMap, List.mem_map,
      List.mem_finRange, List.mem_range, true_and, hT₀n]
    exact Or.inl (Or.inr ⟨i, r.1, r.2, rfl⟩)
  have hT_adj_leafB : ∀ i s, T.adj.Adj (exFn i).2 (fB i s).1 := fun i s => by
    refine ⟨by have := (hexFn_v i).2; dsimp [fB, leafB]; omega,
      ((exFn i).2, leafB H.n c i s), ?_, Or.inl ⟨rfl, rfl⟩⟩
    simp only [T, inflateTree, List.mem_append, List.mem_flatMap, List.mem_map,
      List.mem_finRange, List.mem_range, true_and, hT₀n]
    exact Or.inr ⟨i, s.1, s.2, rfl⟩
  have hxT : ∀ z : Fin H.n, z.1 < T.n := fun z => by rw [hTn]; omega
  obtain ⟨MH, hMH_model, hMH_b⟩ := exists_minorModel_of_branches (G := G) hH.1 BH
    (fun x w hw => by
      rcases (hmem_BH x w).mp hw with h | ⟨i, _, h | h⟩ | ⟨i, _, h⟩
      · exact hMT_model.2.2.1 x.1 (hxT x) w h
      · exact hMT_model.2.2.1 (fA i (kA i)).1 (fA i (kA i)).2 w h
      · exact Finset.mem_range.mp (hsepAB.subset_range_right (hQ_inB i w (hprefix_sub i w h).1))
      · exact hMT_model.2.2.1 (fB i (kB i)).1 (fB i (kB i)).2 w h)
    (fun x => by
      have hcore := hMT_model.2.2.2.1 x.1 (hxT x)
      obtain ⟨⟨r₀, hr₀⟩⟩ := hcore.nonempty
      have hr₀_BH : r₀ ∈ BH x := (hmem_BH x r₀).mpr (Or.inl hr₀)
      have hlift_sub : ∀ {U : Set ℕ}, G.IsConnectedSet U → (hsub : ∀ w ∈ U, w ∈ BH x) →
          ∀ {a b : ℕ} (ha : a ∈ U) (hb : b ∈ U),
            (G.adj.induce {w | w ∈ BH x}).Reachable ⟨a, hsub a ha⟩ ⟨b, hsub b hb⟩ := by
        intro U hU hsub a b ha hb
        obtain ⟨p⟩ := hU.preconnected ⟨a, ha⟩ ⟨b, hb⟩
        let emb : (G.adj.induce U) →g (G.adj.induce {w | w ∈ BH x}) :=
          ⟨fun z => ⟨z.1, hsub z.1 z.2⟩, fun h => h⟩
        exact ⟨p.map emb⟩
      have hto_r₀ : ∀ (w : ℕ) (hw : w ∈ BH x),
          (G.adj.induce {z | z ∈ BH x}).Reachable ⟨w, hw⟩ ⟨r₀, hr₀_BH⟩ := by
        intro w hw
        rcases (hmem_BH x w).mp hw with h | ⟨i, h1, h | h⟩ | ⟨i, h2, h⟩
        · exact hlift_sub hcore (fun z hz => (hmem_BH x z).mpr (Or.inl hz)) h hr₀
        · obtain ⟨a, ha, b, hb, hab⟩ := hMT_edge_of_adj _ _ (hT_adj_leafA i (kA i))
          rw [h1] at ha
          have hsubA : ∀ z ∈ M_T.branchSet (fA i (kA i)).1, z ∈ BH x := fun z hz =>
            (hmem_BH x z).mpr (Or.inr (Or.inl ⟨i, h1, Or.inl hz⟩))
          have h1r := hlift_sub (hMT_model.2.2.2.1 _ (fA i (kA i)).2) hsubA h hb
          have hstep : (G.adj.induce {z | z ∈ BH x}).Adj ⟨b, hsubA b hb⟩
              ⟨a, (hmem_BH x a).mpr (Or.inl ha)⟩ := hab.symm
          have h2r := hlift_sub hcore (fun z hz => (hmem_BH x z).mpr (Or.inl hz)) ha hr₀
          exact h1r.trans (hstep.reachable.trans h2r)
        · obtain ⟨a, ha, b, hb, hab⟩ := hMT_edge_of_adj _ _ (hT_adj_leafA i (kA i))
          rw [h1] at ha
          have hsubQ : ∀ z ∈ ({z | z ∈ prefixQ i} : Set ℕ), z ∈ BH x := fun z hz =>
            (hmem_BH x z).mpr (Or.inr (Or.inl ⟨i, h1, Or.inr hz⟩))
          have hsubA : ∀ z ∈ M_T.branchSet (fA i (kA i)).1, z ∈ BH x := fun z hz =>
            (hmem_BH x z).mpr (Or.inr (Or.inl ⟨i, h1, Or.inl hz⟩))
          have hs_inA : (Q i).start ∈ M_T.branchSet (fA i (kA i)).1 := by
            rw [hkA i]; exact hzOf_b _
          have h0r := hlift_sub (hprefix_conn i) hsubQ h (hprefix_start i)
          have h1r := hlift_sub (hMT_model.2.2.2.1 _ (fA i (kA i)).2) hsubA hs_inA hb
          have hstep : (G.adj.induce {z | z ∈ BH x}).Adj ⟨b, hsubA b hb⟩
              ⟨a, (hmem_BH x a).mpr (Or.inl ha)⟩ := hab.symm
          have h2r := hlift_sub hcore (fun z hz => (hmem_BH x z).mpr (Or.inl hz)) ha hr₀
          exact h0r.trans (h1r.trans (hstep.reachable.trans h2r))
        · obtain ⟨a, ha, b, hb, hab⟩ := hMT_edge_of_adj _ _ (hT_adj_leafB i (kB i))
          rw [h2] at ha
          have hsubB : ∀ z ∈ M_T.branchSet (fB i (kB i)).1, z ∈ BH x := fun z hz =>
            (hmem_BH x z).mpr (Or.inr (Or.inr ⟨i, h2, hz⟩))
          have h1r := hlift_sub (hMT_model.2.2.2.1 _ (fB i (kB i)).2) hsubB h hb
          have hstep : (G.adj.induce {z | z ∈ BH x}).Adj ⟨b, hsubB b hb⟩
              ⟨a, (hmem_BH x a).mpr (Or.inl ha)⟩ := hab.symm
          have h2r := hlift_sub hcore (fun z hz => (hmem_BH x z).mpr (Or.inl hz)) ha hr₀
          exact h1r.trans (hstep.reachable.trans h2r)
      refine {
        nonempty := ⟨⟨r₀, hr₀_BH⟩⟩
        preconnected := fun ⟨u, hu⟩ ⟨v, hv⟩ => (hto_r₀ u hu).trans (hto_r₀ v hv).symm })
    (fun x y hne => by
      refine Set.disjoint_left.mpr fun w hwx hwy => ?_
      have hdisj_MT := hMT_model.2.2.2.2.1
      have hnot_A_branch : ∀ {i} {u : ℕ} (hu : u < T.n), w ∈ prefixQ i → w ∈ M_T.branchSet u →
          u = (fA i (kA i)).1 := by
        intro i u hu hwQ hwB
        have hwA : w ∈ A := hMT_inA u hu w hwB
        have hw_sup := hprefix_sub i w hwQ
        have hw_st : w = (Q i).start := by
          by_contra hns; exact hQ_int_notA i w hw_sup.1 hns hw_sup.2 hwA
        rw [hw_st, hkA i] at hwB
        by_contra hne_u
        exact Set.disjoint_left.mp (hdisj_MT u hu (fA i (kA i)).1 (fA i (kA i)).2 hne_u)
          hwB (hzOf_b _)
      have howner : ∀ (z : Fin H.n), w ∈ BH z →
          (w ∈ M_T.branchSet z.1) ∨
          (∃ i, (exFn i).1 = z.1 ∧ w ∈ M_T.branchSet (fA i (kA i)).1) ∨
          (∃ i, (exFn i).2 = z.1 ∧ w ∈ M_T.branchSet (fB i (kB i)).1) ∨
          (w ∉ A ∧ ∃ i, (exFn i).1 = z.1 ∧ w ∈ prefixQ i) := by
        intro z hwz
        rcases (hmem_BH z w).mp hwz with h | ⟨i, h1, h | h⟩ | ⟨i, h2, h⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨i, h1, h⟩)
        · by_cases hwA : w ∈ A
          · have hw_sup := hprefix_sub i w h
            have hw_st : w = (Q i).start := by
              by_contra hns; exact hQ_int_notA i w hw_sup.1 hns hw_sup.2 hwA
            exact Or.inr (Or.inl ⟨i, h1, by rw [hw_st, hkA i]; exact hzOf_b _⟩)
          · exact Or.inr (Or.inr (Or.inr ⟨hwA, i, h1, h⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨i, h2, h⟩))
      rcases howner x hwx with hx | ⟨i₁, h1x, hx⟩ | ⟨i₁, h1x, hx⟩ | ⟨hnA, i₁, h1x, hx⟩ <;>
        rcases howner y hwy with hy | ⟨i₂, h2y, hy⟩ | ⟨i₂, h2y, hy⟩ | ⟨_, i₂, h2y, hy⟩
      · exact Set.disjoint_left.mp (hdisj_MT x.1 (hxT x) y.1 (hxT y) (fun h => hne (Fin.ext h))) hx hy
      · exact Set.disjoint_left.mp (hdisj_MT x.1 (hxT x) _ (fA i₂ (kA i₂)).2 (by dsimp [fA, leafA]; omega)) hx hy
      · exact Set.disjoint_left.mp (hdisj_MT x.1 (hxT x) _ (fB i₂ (kB i₂)).2 (by dsimp [fB, leafB]; omega)) hx hy
      · exact absurd (hnot_A_branch (hxT x) hy hx) (by dsimp [fA, leafA]; omega)
      · exact Set.disjoint_left.mp (hdisj_MT _ (fA i₁ (kA i₁)).2 y.1 (hxT y) (by dsimp [fA, leafA]; omega)) hx hy
      · have heq_u : (fA i₁ (kA i₁)).1 = (fA i₂ (kA i₂)).1 :=
          by_contra fun h => Set.disjoint_left.mp (hdisj_MT _ (fA i₁ (kA i₁)).2 _ (fA i₂ (kA i₂)).2 h) hx hy
        have hi : i₁ = i₂ := (leafA_inj heq_u).1
        exact hne (Fin.ext (h1x.symm.trans (hi ▸ h2y)))
      · exact Set.disjoint_left.mp (hdisj_MT _ (fA i₁ (kA i₁)).2 _ (fB i₂ (kB i₂)).2
          (leafA_ne_leafB H.n c i₁ i₂ _ _)) hx hy
      · have hi : i₁ = i₂ := (leafA_inj (hnot_A_branch (fA i₁ (kA i₁)).2 hy hx)).1
        exact hne (Fin.ext (h1x.symm.trans (hi ▸ h2y)))
      · exact Set.disjoint_left.mp (hdisj_MT _ (fB i₁ (kB i₁)).2 y.1 (hxT y) (by dsimp [fB, leafB]; omega)) hx hy
      · exact Set.disjoint_left.mp (hdisj_MT _ (fB i₁ (kB i₁)).2 _ (fA i₂ (kA i₂)).2
          (leafA_ne_leafB H.n c i₂ i₁ _ _).symm) hx hy
      · have heq_u : (fB i₁ (kB i₁)).1 = (fB i₂ (kB i₂)).1 :=
          by_contra fun h => Set.disjoint_left.mp (hdisj_MT _ (fB i₁ (kB i₁)).2 _ (fB i₂ (kB i₂)).2 h) hx hy
        have hi : i₁ = i₂ := (leafB_inj heq_u).1
        exact hne (Fin.ext (h1x.symm.trans (hi ▸ h2y)))
      · exact absurd (hnot_A_branch (fB i₁ (kB i₁)).2 hy hx) (leafA_ne_leafB H.n c i₂ i₁ _ _).symm
      · exact hnA (hMT_inA y.1 (hxT y) w hy)
      · exact hnA (hMT_inA _ (fA i₂ (kA i₂)).2 w hy)
      · exact hnA (hMT_inA _ (fB i₂ (kB i₂)).2 w hy)
      · have hi : i₁ = i₂ := by
          by_contra hij
          exact hQ_disj i₁ i₂ hij w (hprefix_sub i₁ w hx).1 (hprefix_sub i₂ w hy).1
        exact hne (Fin.ext (h1x.symm.trans (hi ▸ h2y))))
    (fun j => by
      have hv := hH.1 (H.edge j) (List.getElem_mem j.2)
      rcases hcover (H.edge j) (List.getElem_mem j.2) with hT₀_adj | ⟨i, heq⟩
      · have hT_adj : T.adj.Adj (H.edge j).1 (H.edge j).2 := by
          rcases hT₀_adj with ⟨hne, e, he, hd⟩
          exact ⟨hne, e, by simp only [T, inflateTree, List.mem_append]; exact Or.inl (Or.inl he), hd⟩
        obtain ⟨a, ha, b, hb, hab⟩ := hMT_edge_of_adj _ _ hT_adj
        exact ⟨hv.1, hv.2, a, (hmem_BH ⟨_, hv.1⟩ a).mpr (Or.inl ha),
          b, (hmem_BH ⟨_, hv.2⟩ b).mpr (Or.inl hb), hab⟩
      · have h1 : (exFn i).1 = (H.edge j).1 := congrArg Prod.fst heq
        have h2 : (exFn i).2 = (H.edge j).2 := congrArg Prod.snd heq
        obtain ⟨p, hp, hpq⟩ := hprefix_last i
        refine ⟨hv.1, hv.2, p, (hmem_BH ⟨_, hv.1⟩ p).mpr (Or.inr (Or.inl ⟨i, h1, Or.inr hp⟩)),
          (Q i).finish, (hmem_BH ⟨_, hv.2⟩ (Q i).finish).mpr (Or.inr (Or.inr ⟨i, h2, ?_⟩)), hpq⟩
        rw [hkB i]; exact hzOf_b _)
  refine ⟨MH, hMH_model, fun x hx => ?_⟩
  let xt : Fin T.n := ⟨x, hxT ⟨x, hx⟩⟩
  refine ⟨zOf xt, ?_, hzOf_Z xt⟩
  rw [hMH_b ⟨x, hx⟩]
  exact (hmem_BH ⟨x, hx⟩ (zOf xt)).mpr (Or.inl (hzOf_b xt))

public section

/-- **Leaf and Seymour (2015), `5.1`:**
Let `H` be a simple graph on `h = H.n ≥ 3` vertices that is a minor of `grid g g` (`g ≥ 1`), and
suppose `T₀` is a simple spanning tree on `h` vertices such that `extra` covers all edges of `H`
outside `T₀`. Writing `m = extra.length - 1`, every valid graph `G` with
`G.TreewidthGt (3 * (2 * ls15N0 g h * (ls15M0 g h + ls15N0 g h)) ^ m + 3 * h / 2)`
contains `H` as a minor. -/
theorem ls15_5_1 {H T₀ G : Graph} {g : ℕ} (hH : H.IsSimple) (hh : 3 ≤ H.n) (hg : 1 ≤ g)
    (hH_grid : H.HasMinor (grid g g))
    (hT₀ : T₀.IsSimple) (hT₀n : T₀.n = H.n)
    (hT₀_tree : (T₀.adj.induce {v : ℕ | v < T₀.n}).IsTree)
    {extra : List (ℕ × ℕ)}
    (hextra_valid : ∀ e ∈ extra, e.1 < H.n ∧ e.2 < H.n ∧ e.1 ≠ e.2)
    (hcover : ∀ e ∈ H.edges, T₀.adj.Adj e.1 e.2 ∨ e ∈ extra)
    (hG : G.IsValid)
    (htw : G.TreewidthGt (3 * (2 * ls15N0 g H.n * (ls15M0 g H.n + ls15N0 g H.n)) ^ (extra.length - 1) + 3 * H.n / 2)) :
    H.HasMinor G := by
  classical
  cases hlen : extra.length with
  | zero =>
    have hnil : extra = [] := List.eq_nil_of_length_eq_zero hlen
    have htw0 : G.TreewidthGt (3 * T₀.n / 2) :=
      treewidthGt_of_le (by rw [hT₀n]; omega) htw
    obtain ⟨A, B, ⟨_, _, M, hM, _, _⟩, _⟩ := ls15_4_3 hG hT₀ (by omega) hT₀_tree htw0
    have hH_T₀ : H.HasMinor T₀ := hasMinor_of_adj_le hH hT₀n.symm fun e he =>
      (hcover e he).resolve_right (by rw [hnil]; simp)
    exact Graph.HasMinor.trans hH.1 hH_T₀ ⟨M, hM⟩
  | succ m =>
    have hlt_i : ∀ i : Fin (m + 1), i.1 < extra.length := fun i => by omega
    let exFn : Fin (m + 1) → ℕ × ℕ := fun i => extra[i.1]'(hlt_i i)
    have hexFn_v : ∀ i, (exFn i).1 < T₀.n ∧ (exFn i).2 < T₀.n := fun i => by
      have hv := hextra_valid (exFn i) (List.getElem_mem (hlt_i i))
      omega
    let c : Fin (m + 1) → ℕ := ls15Coeff g H.n m
    let S : ℕ := ∑ i : Fin (m + 1), c i
    let T : Graph := inflateTree T₀ exFn c
    have hTn : T.n = H.n + 2 * S := by simp [T, inflateTree, hT₀n, S]
    obtain ⟨hT_simp, hT_tree⟩ := inflateTree_isSimple_and_isTree hT₀ hT₀_tree exFn hexFn_v c
    have hS_le : S ≤ (2 * ls15N0 g H.n * (ls15M0 g H.n + ls15N0 g H.n)) ^ m :=
      ls15Coeff_sum_le hg hh m
    have htw' : G.TreewidthGt (3 * (2 * ls15N0 g H.n * (ls15M0 g H.n + ls15N0 g H.n)) ^ m + 3 * H.n / 2) := by
      simpa [hlen] using htw
    have htwT : G.TreewidthGt (3 * T.n / 2) :=
      treewidthGt_of_le (by rw [hTn]; omega) htw'
    obtain ⟨A, B, hLeft, hZ_linked⟩ := ls15_4_3 hG hT_simp (by rw [hTn]; omega) hT_tree htwT
    let GB : Graph := induceGraph G B
    have hGB_valid : GB.IsValid := induceGraph_isValid hG B
    by_cases hgrid_GB : (grid g g).HasMinor GB
    · exact Graph.HasMinor.trans hH.1 hH_grid (induceGraph_hasMinor hgrid_GB)
    · by_cases hKhh_GB : (completeBipartite H.n H.n).HasMinor GB
      · have hH_Khh : H.HasMinor (completeBipartite H.n H.n) :=
          Graph.HasMinor.trans hH.1 (simple_hasMinor_completeGraph hH)
            (completeGraph_hasMinor_completeBipartite H.n)
        exact Graph.HasMinor.trans hH.1 hH_Khh (induceGraph_hasMinor hKhh_GB)
      · have hcov : ∀ e ∈ H.edges, T₀.adj.Adj e.1 e.2 ∨ ∃ i : Fin (m + 1), exFn i = e := fun e he => by
          rcases hcover e he with h | h
          · exact Or.inl h
          · obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp h
            exact Or.inr ⟨⟨idx, hlen ▸ hidx⟩, rfl⟩
        obtain ⟨MH, hMH, _⟩ := ls15_5_1_assemble hH hT₀ hT₀n hT₀_tree hexFn_v hcov hLeft
          (fun _ _ hAA hBB hAc hBc hAB hpd =>
            ls15_3_5 hg hh hGB_valid hgrid_GB hKhh_GB hZ_linked hAA hBB hAc hBc hAB hpd)
        exact ⟨MH, hMH⟩

/-! ## Section 4: Leaf and Seymour `5.2`, `5.3`, and Theorem 1.2 (`leaf_seymour`) -/

/-- **Leaf and Seymour (2015), `5.2`:**
For every simple planar graph `H` on `h = H.n ≥ 3` vertices, spanning tree `T₀` on `h` vertices,
and list `extra` covering `E(H) \ E(T₀)` (`m = extra.length - 1`), every valid graph `G` with
`G.TreewidthGt (3 * (160 * h ^ 4) ^ m + 3 * h / 2)` contains `H` as a minor. -/
theorem ls15_5_2 {H T₀ G : Graph} (hH : H.IsSimple) (hh : 3 ≤ H.n)
    (hPlanar : H.EmbedsIn 2 True)
    (hT₀ : T₀.IsSimple) (hT₀n : T₀.n = H.n)
    (hT₀_tree : (T₀.adj.induce {v : ℕ | v < T₀.n}).IsTree)
    {extra : List (ℕ × ℕ)}
    (hextra_valid : ∀ e ∈ extra, e.1 < H.n ∧ e.2 < H.n ∧ e.1 ≠ e.2)
    (hcover : ∀ e ∈ H.edges, T₀.adj.Adj e.1 e.2 ∨ e ∈ extra)
    (hG : G.IsValid)
    (htw : G.TreewidthGt (3 * (160 * H.n ^ 4) ^ (extra.length - 1) + 3 * H.n / 2)) :
    H.HasMinor G := by
  have hbase := ls15_base_le_160 hh
  have hpow : (2 * ls15N0 (2 * H.n) H.n * (ls15M0 (2 * H.n) H.n + ls15N0 (2 * H.n) H.n)) ^
      (extra.length - 1) ≤ (160 * H.n ^ 4) ^ (extra.length - 1) :=
    Nat.pow_le_pow_left hbase _
  exact ls15_5_1 hH hh (by omega) (planar_hasMinor_grid hH hPlanar) hT₀ hT₀n hT₀_tree
    hextra_valid hcover hG (treewidthGt_of_le (by omega) htw)

/-- **Leaf and Seymour (2015), `5.3`:**
For every simple planar graph `H` and every valid graph `G` with
`G.TreewidthGt (planarForcingBound H.n)`, `H` is a minor of `G`. -/
theorem ls15_5_3 {H G : Graph} (hH : H.IsSimple) (hPlanar : H.EmbedsIn 2 True)
    (hG : G.IsValid) (htw : G.TreewidthGt (planarForcingBound H.n)) :
    H.HasMinor G := by
  by_cases hh : H.n ≤ 2
  · exact leafSeymour_of_n_le_two hH hG hh htw
  · have hh3 : 3 ≤ H.n := by omega
    obtain ⟨T₀, extra, hT₀_simp, hT₀n, hT₀_tree, hextra_len, hextra_v, hcover⟩ :=
      exists_planar_spanningTree hH hh3 hPlanar
    have hm : (extra.length - 1) + 6 ≤ 2 * H.n := by omega
    have hbd := ls15_5_2_to_5_3 hh3 hm
    exact ls15_5_2 hH hh3 hPlanar hT₀_simp hT₀n hT₀_tree hextra_v hcover hG
      (treewidthGt_of_le (by omega) htw)

/-- **Leaf and Seymour (2015), Theorem 1.2 (`LeafSeymourStatement`):**
For every simple planar graph `H` and every valid graph `G` with
`G.TreewidthGt (planarForcingBound H.n)`, `H` is a minor of `G`. -/
theorem leaf_seymour : LeafSeymourStatement :=
  fun _ _ hH hPlanar hG htw => ls15_5_3 hH hPlanar hG htw

/-! ## Section 5: Derived forms used by the paper -/

/-- Comb spanning tree `T₀` and extra horizontal edges `extra` for `grid a a` (`a ≥ 2`),
together with the treewidth/tangle bound `≤ planarForcingBound (a * a)`. -/
private lemma grid_comb_data {a : ℕ} (ha2 : 2 ≤ a) :
    ∃ (T₀ : Graph) (extra : List (ℕ × ℕ)),
      T₀.IsSimple ∧ T₀.n = (grid a a).n ∧
      (T₀.adj.induce {v : ℕ | v < T₀.n}).IsTree ∧
      extra.length = (a - 1) * (a - 1) ∧
      (∀ e ∈ extra, e.1 < (grid a a).n ∧ e.2 < (grid a a).n ∧ e.1 ≠ e.2) ∧
      (∀ e ∈ (grid a a).edges, T₀.adj.Adj e.1 e.2 ∨ e ∈ extra) ∧
      3 * (2 * ls15N0 a (a * a) * (ls15M0 a (a * a) + ls15N0 a (a * a))) ^ (extra.length - 1) +
        3 * (a * a) / 2 + 2 ≤ planarForcingBound (a * a) := by
  classical
  have hh : 3 ≤ (grid a a).n := by show 3 ≤ a * a; nlinarith
  let T₀ : Graph := {
    n := a * a
    edges :=
      ((List.range (a - 1)).map fun c => (gridVertex a 0 c, gridVertex a 0 (c + 1))) ++
      ((List.range (a - 1)).flatMap fun r =>
        (List.range a).map fun c => (gridVertex a r c, gridVertex a (r + 1) c))
  }
  let extra : List (ℕ × ℕ) :=
    (List.range (a - 1)).flatMap fun r =>
      (List.range (a - 1)).map fun c => (gridVertex a (r + 1) c, gridVertex a (r + 1) (c + 1))
  have hT₀_sub : ∀ e ∈ T₀.edges, e ∈ (grid a a).edges := by
    intro e he
    rw [mem_grid_edges_iff]
    simp only [T₀, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at he
    rcases he with ⟨c, hc, rfl⟩ | ⟨r, hr, c, hc, rfl⟩
    · exact Or.inl ⟨0, by omega, c, by omega, rfl⟩
    · exact Or.inr ⟨r, by omega, c, hc, rfl⟩
  have hT₀_simp : T₀.IsSimple := by
    have hGsimp := grid_isSimple a a
    refine ⟨fun e he => hGsimp.1 e (hT₀_sub e he), fun e he => hGsimp.2.1 e (hT₀_sub e he), ?_⟩
    have hlt : ∀ e ∈ T₀.edges, e.1 < e.2 := by
      intro e he
      simp only [T₀, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at he
      rcases he with ⟨c, _, rfl⟩ | ⟨r, _, c, _, rfl⟩
      · dsimp [gridVertex]; omega
      · dsimp [gridVertex]; rw [Nat.succ_mul]; omega
    have hnd_e : T₀.edges.Nodup := by
      dsimp only [T₀]
      rw [List.nodup_append]
      refine ⟨?_, ?_, ?_⟩
      · exact List.nodup_range.map (fun c₁ c₂ h => by
          have := congrArg Prod.fst h; dsimp [gridVertex] at this; omega)
      · rw [List.nodup_flatMap]
        refine ⟨fun r _ => List.nodup_range.map (fun c₁ c₂ h => by
          have := congrArg Prod.fst h; dsimp [gridVertex] at this; omega), ?_⟩
        refine List.Pairwise.imp_of_mem (fun {r₁ r₂} _ _ hne e he₁ he₂ => ?_) List.nodup_range
        rcases List.mem_map.mp he₁ with ⟨c₁, hc₁, rfl⟩
        rcases List.mem_map.mp he₂ with ⟨c₂, hc₂, heq⟩
        exact hne (gridVertex_inj (List.mem_range.mp hc₁) (List.mem_range.mp hc₂)
          (congrArg Prod.fst heq).symm).1
      · intro e₁ he₁ e₂ he₂ heq; subst heq
        rcases List.mem_map.mp he₁ with ⟨c₁, hc₁, rfl⟩
        rcases List.mem_flatMap.mp he₂ with ⟨r₂, _, hr₂⟩
        rcases List.mem_map.mp hr₂ with ⟨c₂, hc₂, hpair⟩
        have h1 := congrArg Prod.fst hpair
        have h2 := congrArg Prod.snd hpair
        dsimp [gridVertex] at h1 h2
        rw [Nat.succ_mul] at h2; omega
    refine (List.nodup_map_iff_inj_on hnd_e).mpr fun e₁ he₁ e₂ he₂ hs => ?_
    rw [Sym2.eq_iff] at hs
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · have := hlt e₁ he₁; have := hlt e₂ he₂; omega
  have hT₀_conn : (T₀.adj.induce {v : ℕ | v < T₀.n}).Connected := by
    have hadj_r0 : ∀ c, c + 1 < a → T₀.adj.Adj (gridVertex a 0 c) (gridVertex a 0 (c + 1)) := by
      intro c hc
      refine ⟨by dsimp [gridVertex]; omega, (gridVertex a 0 c, gridVertex a 0 (c + 1)), ?_, Or.inl ⟨rfl, rfl⟩⟩
      simp only [T₀, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inl ⟨c, by omega, rfl⟩
    have hadj_v : ∀ r c, r + 1 < a → c < a → T₀.adj.Adj (gridVertex a r c) (gridVertex a (r + 1) c) := by
      intro r c hr hc
      refine ⟨by dsimp [gridVertex]; rw [Nat.succ_mul]; omega, (gridVertex a r c, gridVertex a (r + 1) c),
        ?_, Or.inl ⟨rfl, rfl⟩⟩
      simp only [T₀, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
      exact Or.inr ⟨r, by omega, c, hc, rfl⟩
    have hrow0 : ∀ c (hc : c < a), (T₀.adj.induce {v : ℕ | v < T₀.n}).Reachable
        ⟨gridVertex a 0 0, gridVertex_lt (by omega) (by omega)⟩
        ⟨gridVertex a 0 c, gridVertex_lt (by omega) hc⟩ := by
      intro c
      induction c with
      | zero => intro _; exact SimpleGraph.Reachable.refl _
      | succ c ihc =>
        intro hc
        exact (ihc (by omega)).trans (SimpleGraph.Adj.reachable (hadj_r0 c hc))
    have hcol : ∀ r (hr : r < a) c (hc : c < a), (T₀.adj.induce {v : ℕ | v < T₀.n}).Reachable
        ⟨gridVertex a 0 c, gridVertex_lt (by omega) hc⟩
        ⟨gridVertex a r c, gridVertex_lt hr hc⟩ := by
      intro r
      induction r with
      | zero => intro _ _ _; exact SimpleGraph.Reachable.refl _
      | succ r ihr =>
        intro hr c hc
        exact (ihr (by omega) c hc).trans (SimpleGraph.Adj.reachable (hadj_v r c hr hc))
    have hfrom0 : ∀ x : {v // v < T₀.n}, (T₀.adj.induce {v : ℕ | v < T₀.n}).Reachable
        ⟨gridVertex a 0 0, gridVertex_lt (by omega) (by omega)⟩ x := by
      intro x
      have hx_r : x.1 / a < a := Nat.div_lt_of_lt_mul x.2
      have hx_c : x.1 % a < a := Nat.mod_lt x.1 (by omega)
      have hx_eq : (⟨gridVertex a (x.1 / a) (x.1 % a), gridVertex_lt hx_r hx_c⟩ : {v // v < T₀.n}) = x :=
        Subtype.ext (by dsimp [gridVertex]; rw [Nat.mul_comm]; exact Nat.div_add_mod x.1 a)
      rw [← hx_eq]
      exact (hrow0 (x.1 % a) hx_c).trans (hcol (x.1 / a) hx_r (x.1 % a) hx_c)
    refine {
      nonempty := ⟨⟨gridVertex a 0 0, gridVertex_lt (by omega) (by omega)⟩⟩
      preconnected := fun x y => (hfrom0 x).symm.trans (hfrom0 y) }
  have hT₀_tree : (T₀.adj.induce {v : ℕ | v < T₀.n}).IsTree := by
    let S : SimpleGraph (Fin T₀.n) :=
      { Adj := fun x y => T₀.adj.Adj x.1 y.1
        symm := ⟨fun _ _ h => h.symm⟩
        loopless := ⟨fun _ h => h.ne rfl⟩ }
    let iso : (T₀.adj.induce {v : ℕ | v < T₀.n}) ≃g S :=
      { toEquiv := ⟨fun x => ⟨x.1, x.2⟩, fun x => ⟨x.1, x.2⟩, fun _ => rfl, fun _ => rfl⟩
        map_rel_iff' := Iff.rfl }
    have hS_conn : S.Connected := by
      refine { nonempty := ⟨⟨0, by show 0 < a * a; nlinarith⟩⟩, preconnected := fun x y => ?_ }
      obtain ⟨w⟩ := hT₀_conn.preconnected (iso.symm x) (iso.symm y)
      exact ⟨w.map iso.toHom⟩
    have hT₀_elen : T₀.edges.length = a * a - 1 := by
      simp only [T₀, List.length_append, List.length_map, List.length_flatMap, List.length_range,
        List.map_const', List.sum_replicate, smul_eq_mul]
      have h1 : (a - 1) + (a - 1) * a = (a - 1) * (a + 1) := by ring
      rw [h1]
      have h2 : (a - 1) * (a + 1) + 1 = a * a := by
        zify [show 1 ≤ a by omega]; ring
      omega
    have hS_card : S.edgeFinset.card = T₀.edges.length := by
      let f : Fin T₀.edges.length → Sym2 (Fin T₀.n) := fun i =>
        let e := T₀.edges[i.1]'i.2
        let hv := hT₀_simp.1 e (List.getElem_mem i.2)
        s(⟨e.1, hv.1⟩, ⟨e.2, hv.2⟩)
      have hf_inj : Function.Injective f := fun i j hij => by
        have hsym : s((T₀.edges[i.1]'i.2).1, (T₀.edges[i.1]'i.2).2) =
            s((T₀.edges[j.1]'j.2).1, (T₀.edges[j.1]'j.2).2) := by
          dsimp only [f] at hij; rw [Sym2.eq_iff] at hij ⊢
          rcases hij with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩
          · exact Or.inr ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩
        have hget : (T₀.edges.map fun p => s(p.1, p.2))[i.1]'(by rw [List.length_map]; exact i.2) =
            (T₀.edges.map fun p => s(p.1, p.2))[j.1]'(by rw [List.length_map]; exact j.2) := by
          simp only [List.getElem_map]; exact hsym
        exact Fin.ext ((List.Nodup.getElem_inj_iff hT₀_simp.2.2).mp hget)
      have himg : Finset.univ.image f = S.edgeFinset := by
        ext s
        simp only [Finset.mem_image, Finset.mem_univ, true_and, SimpleGraph.mem_edgeFinset]
        induction s with
        | _ x y =>
          constructor
          · rintro ⟨i, hi⟩; rw [← hi]
            exact ⟨hT₀_simp.2.1 _ (List.getElem_mem i.2), T₀.edges[i.1]'i.2,
              List.getElem_mem i.2, Or.inl ⟨rfl, rfl⟩⟩
          · rintro ⟨_, e, he, hdir⟩
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
            refine ⟨⟨i, hi⟩, ?_⟩; dsimp only [f]; rw [Sym2.eq_iff]
            rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨Fin.ext h1, Fin.ext h2⟩
            · exact Or.inr ⟨Fin.ext h1, Fin.ext h2⟩
      rw [← himg, Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
    have hS_tree : S.IsTree := SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hS_conn, by
      have hce : Nat.card S.edgeSet = S.edgeFinset.card := by
        rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]; rfl
      rw [hce, hS_card, hT₀_elen, Nat.card_eq_fintype_card, Fintype.card_fin]
      have : 1 ≤ a * a := by nlinarith
      show a * a - 1 + 1 = a * a; omega⟩
    refine ⟨hT₀_conn, fun x c hc => ?_⟩
    exact hS_tree.isAcyclic (c.map iso.toHom) (hc.map iso.injective)
  have hextra_len : extra.length = (a - 1) * (a - 1) := by
    simp [extra, List.length_flatMap, List.sum_replicate]
  have hextra_v : ∀ e ∈ extra, e.1 < (grid a a).n ∧ e.2 < (grid a a).n ∧ e.1 ≠ e.2 := by
    intro e he
    simp only [extra, List.mem_flatMap, List.mem_map, List.mem_range] at he
    rcases he with ⟨r, hr, c, hc, rfl⟩
    exact ⟨gridVertex_lt (by omega) (by omega), gridVertex_lt (by omega) (by omega),
      by dsimp [gridVertex]; omega⟩
  have hcover : ∀ e ∈ (grid a a).edges, T₀.adj.Adj e.1 e.2 ∨ e ∈ extra := by
    intro e he
    rw [mem_grid_edges_iff] at he
    rcases he with ⟨r, hr, c, hc, rfl⟩ | ⟨r, hr, c, hc, rfl⟩
    · rcases r with _ | r
      · left
        refine ⟨by dsimp [gridVertex]; omega, (gridVertex a 0 c, gridVertex a 0 (c + 1)), ?_, Or.inl ⟨rfl, rfl⟩⟩
        simp only [T₀, List.mem_append, List.mem_map, List.mem_range]
        exact Or.inl ⟨c, by omega, rfl⟩
      · right
        simp only [extra, List.mem_flatMap, List.mem_map, List.mem_range]
        exact ⟨r, by omega, c, by omega, rfl⟩
    · left
      refine ⟨by dsimp [gridVertex]; rw [Nat.succ_mul]; omega, (gridVertex a r c, gridVertex a (r + 1) c),
        ?_, Or.inl ⟨rfl, rfl⟩⟩
      simp only [T₀, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
      exact Or.inr ⟨r, by omega, c, hc, rfl⟩
  have hbase_le : 2 * ls15N0 a (a * a) * (ls15M0 a (a * a) + ls15N0 a (a * a)) ≤
      160 * (a * a) ^ 4 := by
    have ha_le : a ≤ 2 * (a * a) := by nlinarith
    have hM : ls15M0 a (a * a) ≤ ls15M0 (2 * (a * a)) (a * a) := by
      dsimp [ls15M0]; exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) 2
    have hN : ls15N0 a (a * a) ≤ ls15N0 (2 * (a * a)) (a * a) := by
      dsimp [ls15N0]; exact Nat.mul_le_mul_left _ (by omega)
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hN) (Nat.add_le_add hM hN)).trans
      (ls15_base_le_160 hh)
  have hm_le : (extra.length - 1) + 6 ≤ 2 * (a * a) := by
    rw [hextra_len]
    have : (a - 1) * (a - 1) + 5 ≤ 2 * (a * a) := by zify [show 1 ≤ a by omega]; nlinarith
    omega
  have hbd := ls15_5_2_to_5_3 hh hm_le
  have hpow : (2 * ls15N0 a (a * a) * (ls15M0 a (a * a) + ls15N0 a (a * a))) ^ (extra.length - 1) ≤
      (160 * (a * a) ^ 4) ^ (extra.length - 1) := Nat.pow_le_pow_left hbase_le _
  have hle_tw : 3 * (2 * ls15N0 a (a * a) * (ls15M0 a (a * a) + ls15N0 a (a * a))) ^
      (extra.length - 1) + 3 * (a * a) / 2 + 2 ≤ planarForcingBound (a * a) := by
    change 3 * (160 * (a * a) ^ 4) ^ (extra.length - 1) + 3 * (a * a) / 2 + 2 ≤
      planarForcingBound (a * a) at hbd
    omega
  exact ⟨T₀, extra, hT₀_simp, rfl, hT₀_tree, hextra_len, hextra_v, hcover, hle_tw⟩

/-- **Grid-minor form of Leaf and Seymour (2015), Theorem 1.2 (`f_□(a) ≤ b_pl(a²)`):**
Every valid graph `G` with `G.TreewidthGt (planarForcingBound (a * a))` contains the `a × a`
square grid `grid a a` as a minor. -/
theorem grid_minor_of_treewidthGt {a : ℕ} {G : Graph} (hG : G.IsValid)
    (htw : G.TreewidthGt (planarForcingBound (a * a))) :
    (grid a a).HasMinor G := by
  classical
  by_cases ha : a ≤ 1
  · exact leafSeymour_of_n_le_two (grid_isSimple a a) hG (by show a * a ≤ 2; nlinarith) htw
  · have ha2 : 2 ≤ a := by omega
    have hh : 3 ≤ (grid a a).n := by show 3 ≤ a * a; nlinarith
    obtain ⟨T₀, extra, hT₀_simp, hT₀n, hT₀_tree, _, hextra_v, hcover, hle_tw⟩ :=
      grid_comb_data ha2
    exact ls15_5_1 (grid_isSimple a a) hh (by omega) (Graph.HasMinor.refl (grid_isValid a a))
      hT₀_simp hT₀n hT₀_tree hextra_v hcover hG
      (treewidthGt_of_le (by
        change 3 * (2 * ls15N0 a (a * a) * (ls15M0 a (a * a) + ls15N0 a (a * a))) ^
          (extra.length - 1) + 3 * (a * a) / 2 ≤ planarForcingBound (a * a)
        omega) htw)

/-- **Tangle-anchored form of `grid_minor_of_treewidthGt`:**
Given `2 ≤ N` and a tangle `𝒯` of order `θ ≥ planarForcingBound (N * N)` in `toHypergraph G hG`,
there is a separation `(A, B) ∈ 𝒯` whose boundary `Z = (A ∩ B).vertexSet` is `𝒯`-free and a
`grid N N` minor model in `G` that is either `Z`-anchored (`HasAnchoredGrid`) or meets `Z` in
every branch set. -/
theorem grid_minor_anchored_of_tangle {N θ : ℕ} {G : Graph} (hG : G.IsValid) (hN : 2 ≤ N)
    {𝒯 : Set (GraphMinor.Hypergraph ℕ (Fin G.m) × GraphMinor.Hypergraph ℕ (Fin G.m))}
    (h𝒯 : GraphMinor.GM10.IsTangle (toHypergraph G hG) θ 𝒯)
    (hθ : planarForcingBound (N * N) ≤ θ) :
    ∃ (A B : GraphMinor.Hypergraph ℕ (Fin G.m)),
      (A, B) ∈ 𝒯 ∧
      GraphMinor.GM10.IsFreeSet (toHypergraph G hG) 𝒯 θ (A ∩ B).vertexSet ∧
      let Zf := A.vertexSet_finite.toFinset ∩ B.vertexSet_finite.toFinset
      (G.HasAnchoredGrid Zf N ∨
        ∃ M : MinorModel, MinorModel.IsModel (grid N N) G M ∧
          ∀ x < (grid N N).n, ∃ z ∈ M.branchSet x, z ∈ Zf) := by
  classical
  have hh : 3 ≤ (grid N N).n := by show 3 ≤ N * N; nlinarith
  obtain ⟨T₀, extra, hT₀_simp, hT₀n, hT₀_tree, hextra_len, hextra_v, hcover, hle_tw⟩ :=
    grid_comb_data hN
  have hex_pos : 1 ≤ extra.length := by
    rw [hextra_len]; exact Nat.mul_pos (by omega) (by omega)
  let m : ℕ := extra.length - 1
  have hlen : extra.length = m + 1 := by omega
  let exFn : Fin (m + 1) → ℕ × ℕ := fun i => extra[i.1]'(by omega)
  have hexFn_v : ∀ i, (exFn i).1 < T₀.n ∧ (exFn i).2 < T₀.n := fun i => by
    have hv := hextra_v (exFn i) (List.getElem_mem (by omega))
    omega
  let c : Fin (m + 1) → ℕ := ls15Coeff N (grid N N).n m
  let S : ℕ := ∑ i : Fin (m + 1), c i
  let T : Graph := inflateTree T₀ exFn c
  have hTn : T.n = N * N + 2 * S := by simp [T, inflateTree, hT₀n, S, grid]
  obtain ⟨hT_simp, hT_tree⟩ := inflateTree_isSimple_and_isTree hT₀_simp hT₀_tree exFn hexFn_v c
  have hS_le : S ≤ (2 * ls15N0 N (N * N) * (ls15M0 N (N * N) + ls15N0 N (N * N))) ^ m :=
    ls15Coeff_sum_le (by omega) hh m
  have hTn_lt : T.n + 1 ≤ θ := by
    have h1 : T.n + 1 ≤ 3 * (2 * ls15N0 N (N * N) * (ls15M0 N (N * N) + ls15N0 N (N * N))) ^ m +
        3 * (N * N) / 2 + 2 := by omega
    exact h1.trans (hle_tw.trans hθ)
  obtain ⟨A, B, hAB_mem, _, hAB_free, hLeft⟩ :=
    ls15_4_3_tangle hG h𝒯 T.n T (by rw [hTn]; nlinarith) rfl hTn_lt hT_simp hT_tree
  let Af := A.vertexSet_finite.toFinset
  let Bf := B.vertexSet_finite.toFinset
  let Zf := Af ∩ Bf
  have hZ_linked : (induceGraph G Bf).IsLinkedSet Zf :=
    isLinkedSet_of_free_boundary hG h𝒯 hAB_mem hAB_free
  refine ⟨A, B, hAB_mem, hAB_free, ?_⟩
  by_cases hanc : (induceGraph G Bf).HasAnchoredGrid Zf N
  · exact Or.inl (induceGraph_hasAnchoredGrid hanc)
  · right
    have hcov : ∀ e ∈ (grid N N).edges, T₀.adj.Adj e.1 e.2 ∨ ∃ i : Fin (m + 1), exFn i = e := by
      intro e he
      rcases hcover e he with h | h
      · exact Or.inl h
      · obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp h
        exact Or.inr ⟨⟨idx, hlen ▸ hidx⟩, rfl⟩
    exact ls15_5_1_assemble (grid_isSimple N N) hT₀_simp hT₀n hT₀_tree hexFn_v hcov hLeft
      (fun _ _ hAA hBB hAc hBc hAB hpd =>
        ls15_3_5_anchored hN le_rfl (induceGraph_isValid hG Bf) hZ_linked hanc
          hAA hBB hAc hBc hAB hpd)

/-- **Contrapositive tree-decomposition form of `grid_minor_of_treewidthGt`:**
Every valid graph `G` with no `a × a` grid minor has a tree decomposition of width at most
`planarForcingBound (a * a)`. -/
theorem exists_treeDecomp_of_not_grid_minor {a : ℕ} {G : Graph} (hG : G.IsValid)
    (hno : ¬ (grid a a).HasMinor G) :
    ∃ D : TreeDecomp, D.IsTreeDecomposition G ∧ D.WidthAtMost (planarForcingBound (a * a)) := by
  by_contra hnone
  exact hno (grid_minor_of_treewidthGt hG (Graph.treewidthGt_iff_not_exists_widthAtMost.mpr hnone))

end

end MinorDecomp
