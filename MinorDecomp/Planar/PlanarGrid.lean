module

public import MinorDecomp.Planar.BookGrid
public import MinorDecomp.Planar.OriMap
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Sort
import MinorDecomp.Wram.FastArithHook

/-!
# Planar graphs are minors of `2h × 2h` grids

This file proves the combinatorial planar-graph-in-grid theorem (`[RST94, (1.3)–(1.4)]`, used in
Leaf and Seymour `5.2`):

Every simple planar graph `H` on `h = H.n` vertices (embedded in a closed orientable combinatorial
map of Euler characteristic `2`, `H.EmbedsIn 2 True`) is a minor of the `2h × 2h` square grid
(`planar_hasMinor_grid`).

## Proof overview

For `H.n ≤ 1`, the result is immediate. For `H.n ≥ 2`:

1. **Map reduction (`oriEmbed_of_embedsIn`, `exists_oriEmbed_exact_V`):** Convert the flag map
   witnessing `H.EmbedsIn 2 True` into an orientable combinatorial map `M : OriMap D` via
   `Map.toOriMap`, then repeatedly contract non-loop edges incident to unlabeled vertices until
   `M.V = H.n`.
2. **Spanning tree (`exists_spanningTree`):** Repeatedly delete non-bridge edges until `F = 1`,
   obtaining an `α`-closed subset `T ⊆ D` whose restriction `M_T = M.restrictSub T` is a connected
   1-face tree with `M_T.V = H.n`, `M_T.E = H.n - 1`, and `N = |T| = 2 * H.n - 2` darts ordered
   around its unique face cycle `cyc : Fin N ≃ T`.
3. **Submap planarity (`restrictSub_superset_spec`):** Every `α`-closed subset `S` with `T ⊆ S`
   is connected and has `eulerChar = 2`; every edge in `S \ T` is a non-bridge of `M.restrictSub S`.
4. **Non-crossing exterior chords (`exterior_chords_nonCrossing`):** Attach each non-tree `H`-edge
   `{y, M.α y}` to the face cycle `cyc` at the first `T`-darts `afterT y` and `afterT (M.α y)`
   following `y` and `M.α y` in `M.σ`. Applying `deleteEdge_nonbridge_spec` to `T ∪ e₁ ∪ e₂ → T ∪ e₁`
   proves that no two exterior chords strictly interleave on `Fin N`.
5. **Non-crossing vertex partition (`tree_vertices_nonAlternating`):** By induction on the number of
   edges of a 1-face tree (contracting a degree-1 leaf dart), no four indices `i < j < k < l` on
   `cyc` alternate between two distinct vertices.
6. **Two-page book embedding (`planar_hasMinor_grid`):** Connecting consecutive appearances of each
   vertex on `cyc` in `Eup` (non-crossing by step 5) and placing the cycle edges plus exterior
   chords in `Elo` (non-crossing by step 4) realizes `H` as a minor of `bookGraph N Eup Elo`,
   which is a minor of `grid N N` (`bookGraph_hasMinor_grid`) and hence of `grid (2 * H.n) (2 * H.n)`
   (`grid_hasMinor_of_le`).
-/

namespace MinorDecomp

/-! ## Step 1: Orientable planar embeddings and vertex contraction -/

section OriEmbedSec

/-- An embedding of a simple graph `H` into a connected planar orientable map `M : OriMap D`. -/
private structure OriEmbed (H : Graph) (D : Type) [Fintype D] [DecidableEq D] where
  M : OriMap D
  hconn : M.IsConnected
  hχ : M.eulerChar = 2
  vDart : Fin H.n → D
  vDart_inj : ∀ u v : Fin H.n, M.σ.SameCycle (vDart u) (vDart v) → u = v
  eDart : Fin H.m → D
  eDart_src : ∀ (j : Fin H.m) (h1 : (H.edge j).1 < H.n),
    M.σ.SameCycle (eDart j) (vDart ⟨(H.edge j).1, h1⟩)
  eDart_dst : ∀ (j : Fin H.m) (h2 : (H.edge j).2 < H.n),
    M.σ.SameCycle (M.α (eDart j)) (vDart ⟨(H.edge j).2, h2⟩)

/-- Convert `H.EmbedsIn 2 True` into an `OriEmbed H D`. -/
private lemma oriEmbed_of_embedsIn {H : Graph} (hPlanar : H.EmbedsIn 2 True) :
    ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D), Nonempty (OriEmbed H D) := by
  rcases hPlanar with ⟨M, hM, hχ, hori, φ, ψ, hφ_inj, _, hψ_inc⟩
  obtain ⟨c, hc⟩ := hori.mpr trivial
  let D := {x : Fin M.F // c x = true}
  let O := M.toOriMap hM c hc
  have hspec := M.toOriMap_spec hM c hc
  change O.IsConnected ∧ _ at hspec
  -- Project any flag to a `true`-colored flag at the same vertex using `t2`.
  let projV : Fin M.F → D := fun x =>
    if hx : c x = true then ⟨x, hx⟩
    else ⟨M.t2 x, by have := (hc x).2.2; cases h : c x <;> simp_all⟩
  have hprojV_same : ∀ x : Fin M.F, M.SameVertex (projV x).1 x := by
    intro x
    by_cases hx : c x = true
    · simp only [projV, hx, ↓reduceDIte]; exact rfl
    · simp only [projV, hx]
      exact (Quot.sound (Or.inr rfl) : M.SameVertex x (M.t2 x)).symm
  refine ⟨D, inferInstance, inferInstance, ⟨{
    M := O
    hconn := hspec.1
    hχ := hspec.2.2.2.2.1.trans hχ
    vDart := fun u => projV (φ u.1)
    vDart_inj := fun u v huv => by
      have h1 : M.SameVertex (projV (φ u.1)).1 (projV (φ v.1)).1 :=
        (hspec.2.2.2.2.2.1 _ _).mp huv
      have h2 : M.SameVertex (φ u.1) (φ v.1) :=
        ((hprojV_same (φ u.1)).symm.trans h1).trans (hprojV_same (φ v.1))
      exact Fin.ext (hφ_inj u.1 u.2 v.1 v.2 h2)
    eDart := fun j => projV (ψ j)
    eDart_src := fun j h1 => by
      rw [hspec.2.2.2.2.2.1]
      exact ((hprojV_same (ψ j)).trans (hψ_inc j).1).trans (hprojV_same (φ (H.edge j).1)).symm
    eDart_dst := fun j h2 => by
      rw [hspec.2.2.2.2.2.1]
      have hα_same : M.SameVertex (O.α (projV (ψ j))).1 (M.t0 (ψ j)) := by
        by_cases hx : c (ψ j) = true
        · simp only [projV, hx, ↓reduceDIte]
          change M.SameVertex (M.t0 (M.t2 (ψ j))) (M.t0 (ψ j))
          rw [hM.t0_t2]
          exact (Quot.sound (Or.inr rfl) : M.SameVertex (M.t0 (ψ j)) (M.t2 (M.t0 (ψ j)))).symm
        · simp only [projV, hx, Bool.false_eq_true, ↓reduceDIte]
          change M.SameVertex (M.t0 (M.t2 (M.t2 (ψ j)))) (M.t0 (ψ j))
          rw [hM.t2_t2]; rfl
      exact (hα_same.trans (hψ_inc j).2).trans (hprojV_same (φ (H.edge j).2)).symm
  }⟩⟩

/-- For an `OriEmbed H D`, `H.n ≤ E.M.V`. -/
private lemma oriEmbed_n_le_V {H : Graph} {D : Type} [Fintype D] [DecidableEq D]
    (E : OriEmbed H D) : H.n ≤ E.M.V := by
  classical
  have hinj : Function.Injective (fun u : Fin H.n => Quot.mk (permStep E.M.σ) (E.vDart u)) := by
    intro u v heq
    rw [quot_permStep_eq_iff] at heq
    exact E.vDart_inj u v heq
  have hle := Nat.card_le_card_of_injective _ hinj
  simpa [OriMap.V, numCycles, Nat.card_fin] using hle

/-- If `H.n < E.M.V`, some dart lies at an unlabeled vertex. -/
private lemma exists_unlabeled_dart {H : Graph} {D : Type} [Fintype D] [DecidableEq D]
    (E : OriEmbed H D) (hlt : H.n < E.M.V) :
    ∃ x : D, ∀ u : Fin H.n, ¬ E.M.σ.SameCycle x (E.vDart u) := by
  classical
  by_contra hall
  push Not at hall
  have hsurj : Function.Surjective (fun u : Fin H.n => Quot.mk (permStep E.M.σ) (E.vDart u)) := by
    intro q
    induction q using Quot.ind with
    | _ x =>
      obtain ⟨u, hu⟩ := hall x
      exact ⟨u, quot_permStep_eq_iff.mpr hu.symm⟩
  have hle := Nat.card_le_card_of_surjective _ hsurj
  simp only [Nat.card_fin] at hle
  change E.M.V ≤ H.n at hle
  omega

/-- Contract unlabeled vertices of an `OriEmbed H D` until `M.V = H.n` (for `2 ≤ H.n`). -/
private lemma exists_oriEmbed_exact_V {H : Graph} (hH : H.IsValid) (hn : 2 ≤ H.n)
    {D : Type} [Fintype D] [DecidableEq D] (E : OriEmbed H D) :
    ∃ (D' : Type) (_ : Fintype D') (_ : DecidableEq D') (E' : OriEmbed H D'), E'.M.V = H.n := by
  suffices h : ∀ (k : ℕ) (D : Type) [Fintype D] [DecidableEq D] (E : OriEmbed H D),
      E.M.V - H.n = k →
      ∃ (D' : Type) (_ : Fintype D') (_ : DecidableEq D') (E' : OriEmbed H D'), E'.M.V = H.n by
    exact h (E.M.V - H.n) D E rfl
  intro k
  induction k with
  | zero =>
    intro D _ _ E hk
    have hle := oriEmbed_n_le_V E
    exact ⟨D, inferInstance, inferInstance, E, by omega⟩
  | succ k ih =>
    intro D _ _ E hk
    have hgt : H.n < E.M.V := by omega
    obtain ⟨x₀, hx₀⟩ := exists_unlabeled_dart E hgt
    let isLab : D → Prop := fun x => ∃ u : Fin H.n, E.M.σ.SameCycle x (E.vDart u)
    -- Since `x₀` is unlabeled and `vDart ⟨0, _⟩` is labeled and `E.M` is connected,
    -- some `M.step` crosses between unlabeled and labeled; since `σ` preserves `isLab`,
    -- there is an edge `{d, M.α d}` with `d` unlabeled and `M.α d` labeled!
    have hex_edge : ∃ d : D, ¬ isLab d ∧ isLab (E.M.α d) := by
      by_contra hno
      push Not at hno
      have hpres : ∀ a b : D, Relation.EqvGen E.M.step a b → (isLab a ↔ isLab b) := by
        intro a b hab
        induction hab with
        | refl _ => exact Iff.rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
        | rel a b hstep =>
          rcases hstep with rfl | rfl
          · constructor
            · rintro ⟨u, hu⟩; exact ⟨u, (sameCycle_step E.M.σ a).symm.trans hu⟩
            · rintro ⟨u, hu⟩; exact ⟨u, (sameCycle_step E.M.σ a).trans hu⟩
          · constructor
            · intro ha
              by_contra hb
              exact hno (E.M.α a) hb (by rwa [E.M.α_inv])
            · intro hb
              by_contra ha
              exact hno a ha hb
      have h0 : isLab (E.vDart ⟨0, by omega⟩) :=
        ⟨⟨0, by omega⟩, Equiv.Perm.SameCycle.refl _ _⟩
      have hx₀_lab : isLab x₀ := (hpres x₀ (E.vDart ⟨0, by omega⟩) (E.hconn.2 _ _)).mpr h0
      rcases hx₀_lab with ⟨u, hu⟩
      exact hx₀ u hu
    obtain ⟨d, hd_unlab, hd'_lab⟩ := hex_edge
    obtain ⟨u₀, hu₀⟩ := hd'_lab
    have hnl : ¬ E.M.σ.SameCycle d (E.M.α d) := fun h => hd_unlab ⟨u₀, h.trans hu₀⟩
    have hcard : 2 < Fintype.card D := by
      have hV := OriMap.V_le_E_add_one E.M rfl E.hconn
      have hE := E.M.two_mul_E
      omega
    have hspec := OriMap.contractEdge_nonloop_spec E.hconn hnl hcard
    -- Neither `d` nor `M.α d` can be `eDart j` (since both ends of `eDart j` are labeled).
    have heDart_mem : ∀ j : Fin H.m, E.eDart j ≠ d ∧ E.eDart j ≠ E.M.α d := by
      intro j
      have hvalid := hH (H.edge j) (List.getElem_mem j.2)
      refine ⟨fun h => hd_unlab ⟨⟨(H.edge j).1, hvalid.1⟩, h ▸ E.eDart_src j hvalid.1⟩,
        fun h => hd_unlab ⟨⟨(H.edge j).2, hvalid.2⟩, ?_⟩⟩
      have hdst := E.eDart_dst j hvalid.2
      rw [h, E.M.α_inv] at hdst
      exact hdst
    -- Find a surviving dart in `M.DelDart d` lying in the merged vertex of `d` and `M.α d`.
    have hw_ex : ∃ w : E.M.DelDart d, E.M.σ.SameCycle w.1 d ∨ E.M.σ.SameCycle w.1 (E.M.α d) := by
      by_cases h1 : E.M.σ d ≠ d
      · have h2 : E.M.σ d ≠ E.M.α d := fun h => hnl (h ▸ sameCycle_step E.M.σ d)
        exact ⟨⟨E.M.σ d, h1, h2⟩, Or.inl (sameCycle_step E.M.σ d).symm⟩
      · push Not at h1
        by_cases h2 : E.M.σ (E.M.α d) ≠ E.M.α d
        · have h3 : E.M.σ (E.M.α d) ≠ d := fun h => hnl (h ▸ sameCycle_step E.M.σ (E.M.α d)).symm
          exact ⟨⟨E.M.σ (E.M.α d), h3, h2⟩, Or.inr (sameCycle_step E.M.σ (E.M.α d)).symm⟩
        · push Not at h2
          -- Impossible: `{d, M.α d}` would be a closed connected component of size 2 < |D|.
          exfalso
          have hiff : ∀ a b, Relation.EqvGen E.M.step a b →
              ((a = d ∨ a = E.M.α d) ↔ (b = d ∨ b = E.M.α d)) := by
            intro a b hab
            induction hab with
            | refl _ => exact Iff.rfl
            | symm _ _ _ ih => exact ih.symm
            | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
            | rel a b hst =>
              rcases hst with rfl | rfl
              · constructor
                · rintro (rfl | rfl); exact Or.inl h1; exact Or.inr h2
                · rintro (h | h)
                  · exact Or.inl (E.M.σ.injective (h.trans h1.symm))
                  · exact Or.inr (E.M.σ.injective (h.trans h2.symm))
              · constructor
                · rintro (rfl | rfl); exact Or.inr rfl; exact Or.inl (E.M.α_inv d)
                · rintro (h | h)
                  · exact Or.inr (E.M.α.injective (h.trans (E.M.α_inv d).symm))
                  · exact Or.inl (E.M.α.injective h)
          have hsub : (Finset.univ : Finset D) ⊆ {d, E.M.α d} := fun x _ => by
            simpa using (hiff d x (E.hconn.2 d x)).mp (Or.inl rfl)
          have hle := Finset.card_le_card hsub
          have h2le : ({d, E.M.α d} : Finset D).card ≤ 2 := Finset.card_le_two
          simp only [Finset.card_univ] at hle
          omega
    obtain ⟨w₀, hw₀⟩ := hw_ex
    -- Build the new `vDart'` on `E.M.DelDart d`.
    let vDart' : Fin H.n → E.M.DelDart d := fun u =>
      if hu : u = u₀ then w₀
      else ⟨E.vDart u,
        fun h => hd_unlab ⟨u, h ▸ Equiv.Perm.SameCycle.refl _ _⟩,
        fun h => hu (E.vDart_inj u u₀ (h ▸ hu₀))⟩
    have hvDart'_same : ∀ (a : E.M.DelDart d) (u : Fin H.n),
        E.M.σ.SameCycle a.1 (E.vDart u) → (E.M.contractEdge d).σ.SameCycle a (vDart' u) := by
      intro a u hau
      rw [hspec.2.2.2.2.2.1]
      by_cases hu : u = u₀
      · subst hu
        simp only [vDart', ↓reduceDIte]
        have ha_d' : E.M.σ.SameCycle (E.M.α d) a.1 := hu₀.trans hau.symm
        rcases hw₀ with hw | hw
        · exact Or.inr (Or.inr ⟨ha_d', hw.symm⟩)
        · exact Or.inl (ha_d'.symm.trans hw.symm)
      · simp only [vDart', hu, ↓reduceDIte]
        exact Or.inl hau
    let E' : OriEmbed H (E.M.DelDart d) :=
      { M := E.M.contractEdge d
        hconn := hspec.1
        hχ := hspec.2.2.2.2.1.trans E.hχ
        vDart := vDart'
        vDart_inj := fun u v huv => by
          rw [hspec.2.2.2.2.2.1] at huv
          by_cases hu : u = u₀ <;> by_cases hv : v = u₀
          · exact hu.trans hv.symm
          · exfalso
            simp only [vDart', hu, hv, ↓reduceDIte] at huv
            have hvd_not : ¬ E.M.σ.SameCycle d (E.vDart v) := fun h => hd_unlab ⟨v, h⟩
            have hvd'_not : ¬ E.M.σ.SameCycle (E.M.α d) (E.vDart v) := fun h =>
              hv (E.vDart_inj v u₀ (h.symm.trans hu₀))
            rcases huv with h1 | ⟨_, h2⟩ | ⟨_, h2⟩
            · rcases hw₀ with hw | hw
              · exact hvd_not (hw.symm.trans h1)
              · exact hvd'_not (hw.symm.trans h1)
            · exact hvd'_not h2
            · exact hvd_not h2
          · exfalso
            simp only [vDart', hu, hv, ↓reduceDIte] at huv
            have hud_not : ¬ E.M.σ.SameCycle d (E.vDart u) := fun h => hd_unlab ⟨u, h⟩
            have hud'_not : ¬ E.M.σ.SameCycle (E.M.α d) (E.vDart u) := fun h =>
              hu (E.vDart_inj u u₀ (h.symm.trans hu₀))
            rcases huv with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
            · rcases hw₀ with hw | hw
              · exact hud_not (hw.symm.trans h1.symm)
              · exact hud'_not (hw.symm.trans h1.symm)
            · exact hud_not h1
            · exact hud'_not h1
          · simp only [vDart', hu, hv, ↓reduceDIte] at huv
            have hud_not : ¬ E.M.σ.SameCycle d (E.vDart u) := fun h => hd_unlab ⟨u, h⟩
            have hud'_not : ¬ E.M.σ.SameCycle (E.M.α d) (E.vDart u) := fun h =>
              hu (E.vDart_inj u u₀ (h.symm.trans hu₀))
            rcases huv with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
            · exact E.vDart_inj u v h1
            · exact absurd h1 hud_not
            · exact absurd h1 hud'_not
        eDart := fun j => ⟨E.eDart j, heDart_mem j⟩
        eDart_src := fun j h1 => hvDart'_same _ _ (E.eDart_src j h1)
        eDart_dst := fun j h2 => by
          have hα_val : ((E.M.contractEdge d).α ⟨E.eDart j, heDart_mem j⟩).1 = E.M.α (E.eDart j) := by
            change E.M.delAlphaFull d (E.eDart j) = E.M.α (E.eDart j)
            exact E.M.delAlphaFull_other d (E.eDart j) (heDart_mem j).1 (heDart_mem j).2
          exact hvDart'_same _ _ (hα_val ▸ E.eDart_dst j h2) }
    have hV' : E'.M.V - H.n = k := by
      have h1 : E'.M.V + 1 = E.M.V := hspec.2.1
      omega
    exact ih (E.M.DelDart d) E' hV'

end OriEmbedSec

/-! ## Step 2–3: Spanning tree and planarity of superset submaps -/

section SpanningTree

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- If `S ⊆ D` is `α`-closed and `M_S.V = M.V`, then every `M.σ`-cycle meets `S`. -/
private lemma meets_all_vertices_of_V_eq (M : OriMap D) (S : Finset D)
    (hS : ∀ x ∈ S, M.α x ∈ S) (hV : (M.restrictSub S hS).V = M.V) :
    ∀ x : D, ∃ t ∈ S, M.σ.SameCycle x t := by
  classical
  let f : Quot (permStep (M.restrictSub S hS).σ) → Quot (permStep M.σ) :=
    Quot.lift (fun a : {x : D // x ∈ S} => Quot.mk (permStep M.σ) a.1) (fun a b hab => by
      rw [quot_permStep_eq_iff]
      exact (OriMap.restrictPerm_sameCycle_iff M.σ S a b).mp
        (sameCycle_iff_eqvGen.mpr (Relation.EqvGen.rel _ _ hab)))
  have hinj : Function.Injective f := by
    intro q₁ q₂ heq
    induction q₁ using Quot.ind with
    | _ a =>
      induction q₂ using Quot.ind with
      | _ b =>
        change Quot.mk (permStep M.σ) a.1 = Quot.mk (permStep M.σ) b.1 at heq
        rw [quot_permStep_eq_iff] at heq ⊢
        exact (OriMap.restrictPerm_sameCycle_iff M.σ S a b).mpr heq
  have : Fintype (Quot (permStep (M.restrictSub S hS).σ)) := Fintype.ofFinite _
  have : Fintype (Quot (permStep M.σ)) := Fintype.ofFinite _
  have hcard_eq : Fintype.card (Quot (permStep (M.restrictSub S hS).σ)) =
      Fintype.card (Quot (permStep M.σ)) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]; exact hV
  have hbij := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard_eq⟩
  intro x
  obtain ⟨q, hq⟩ := hbij.2 (Quot.mk (permStep M.σ) x)
  induction q using Quot.ind with
  | _ a =>
    change Quot.mk (permStep M.σ) a.1 = Quot.mk (permStep M.σ) x at hq
    rw [quot_permStep_eq_iff] at hq
    exact ⟨a.1, a.2, hq.symm⟩

/-- Every connected planar `OriMap` with `2 ≤ M.V` has a spanning tree `T ⊆ D` (`F = 1`,
`V = M.V`, `E = M.V - 1`, `|T| = 2 * M.V - 2`). -/
private theorem exists_spanningTree (M : OriMap D) (hconn : M.IsConnected) (hχ : M.eulerChar = 2)
    (hV2 : 2 ≤ M.V) :
    ∃ (T : Finset D) (hT : ∀ x ∈ T, M.α x ∈ T),
      let MT := M.restrictSub T hT
      MT.IsConnected ∧ MT.V = M.V ∧ MT.F = 1 ∧ MT.E + 1 = M.V ∧
      T.card = 2 * M.V - 2 ∧ MT.eulerChar = 2 ∧
      (∀ x : D, ∃ t ∈ T, M.σ.SameCycle x t) := by
  suffices h : ∀ (k : ℕ) (S : Finset D) (hS : ∀ x ∈ S, M.α x ∈ S),
      S.card = k → (M.restrictSub S hS).IsConnected →
      (M.restrictSub S hS).V = M.V → (M.restrictSub S hS).eulerChar = 2 →
      ∃ (T : Finset D) (hT : ∀ x ∈ T, M.α x ∈ T),
        let MT := M.restrictSub T hT
        MT.IsConnected ∧ MT.V = M.V ∧ MT.F = 1 ∧ MT.E + 1 = M.V ∧
        T.card = 2 * M.V - 2 ∧ MT.eulerChar = 2 ∧
        (∀ x : D, ∃ t ∈ T, M.σ.SameCycle x t) by
    have hiso := OriMap.iso_invariants (M₁ := M)
      (M₂ := M.restrictSub Finset.univ (fun _ _ => Finset.mem_univ _))
      M.restrictSubUnivEquiv M.restrictSub_univ_α M.restrictSub_univ_σ
    exact h Finset.univ.card Finset.univ (fun _ _ => Finset.mem_univ _) rfl
      (hiso.1.mp hconn) hiso.2.1.symm (hiso.2.2.2.2.1.symm.trans hχ)
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro S hS hk hS_conn hS_V hS_χ
    let MS := M.restrictSub S hS
    have hF_pos : 0 < MS.F := by
      unfold OriMap.F numCycles
      obtain ⟨x₀⟩ := hS_conn.1
      have : Nonempty (Quot (permStep MS.φ)) := ⟨Quot.mk _ x₀⟩
      exact Nat.card_pos
    by_cases hF1 : MS.F = 1
    · have hE : MS.E + 1 = M.V := by
        have h1 : MS.eulerChar = 2 := hS_χ
        have hV : MS.V = M.V := hS_V
        unfold OriMap.eulerChar at h1
        omega
      have hcard : S.card = 2 * M.V - 2 := by
        have h2 := MS.two_mul_E
        rw [Fintype.card_coe] at h2
        omega
      exact ⟨S, hS, hS_conn, hS_V, hF1, hE, hcard, hS_χ,
        meets_all_vertices_of_V_eq M S hS hS_V⟩
    · have hFgt : 1 < MS.F := by omega
      obtain ⟨dS, hnb⟩ := OriMap.exists_nonbridge_of_one_lt_F hS_conn hFgt
      have hcard_gt2 : 2 < Fintype.card {x : D // x ∈ S} := by
        have h2 := MS.two_mul_E
        have h1 : MS.eulerChar = 2 := hS_χ
        have hV : MS.V = M.V := hS_V
        unfold OriMap.eulerChar at h1
        omega
      have hdel := OriMap.deleteEdge_nonbridge_spec hS_conn hnb hcard_gt2
      let S' := (S.erase dS.1).erase (M.α dS.1)
      have hS' : ∀ x ∈ S', M.α x ∈ S' := M.erase_edge_alpha_closed hS dS.1
      have hiso_raw := M.restrictSub_deleteEdge_iso S hS dS.2
      have hiso := OriMap.iso_invariants (M.restrictSubEraseEquiv S hS dS.2)
        hiso_raw.1 hiso_raw.2.1
      have hcard_lt : S'.card < k := by
        have h1 : M.α dS.1 ∈ S.erase dS.1 := Finset.mem_erase.mpr ⟨M.α_ne dS.1, hS dS.1 dS.2⟩
        have h2 : S'.card + 1 = (S.erase dS.1).card := Finset.card_erase_add_one h1
        have h3 : (S.erase dS.1).card + 1 = S.card := Finset.card_erase_add_one dS.2
        omega
      exact ih S'.card hcard_lt S' hS' rfl
        (hiso.1.mp hdel.1) (hiso.2.1.symm.trans (hdel.2.1.trans hS_V))
        (hiso.2.2.2.2.1.symm.trans (hdel.2.2.2.2.1.trans hS_χ))

/-- Any `α`-closed superset `S ⊇ T` of a spanning tree `T` induces a connected submap. -/
private lemma restrictSub_connected_of_superset (M : OriMap D) {T S : Finset D}
    (hT : ∀ x ∈ T, M.α x ∈ T) (hS : ∀ x ∈ S, M.α x ∈ S) (hTS : T ⊆ S)
    (hT_conn : (M.restrictSub T hT).IsConnected)
    (hT_cov : ∀ x : D, ∃ t ∈ T, M.σ.SameCycle x t) :
    (M.restrictSub S hS).IsConnected := by
  let MT := M.restrictSub T hT
  let MS := M.restrictSub S hS
  obtain ⟨t₀⟩ := hT_conn.1
  refine ⟨⟨⟨t₀.1, hTS t₀.2⟩⟩, fun a b => ?_⟩
  have hσ_path : ∀ u v : {x : D // x ∈ S}, M.σ.SameCycle u.1 v.1 →
      Relation.EqvGen MS.step u v := fun u v huv => by
    have huv' : MS.σ.SameCycle u v := (OriMap.restrictPerm_sameCycle_iff M.σ S u v).mpr huv
    exact eqvGen_map_eqvGen (s := MS.step) id
      (fun _ _ h => Relation.EqvGen.rel _ _ (Or.inl h)) (sameCycle_iff_eqvGen.mp huv')
  let emb : {x : D // x ∈ T} → {x : D // x ∈ S} := fun t => ⟨t.1, hTS t.2⟩
  have hemb_step : ∀ u v : {x : D // x ∈ T}, MT.step u v →
      Relation.EqvGen MS.step (emb u) (emb v) := by
    intro u v huv
    rcases huv with rfl | rfl
    · exact hσ_path (emb u) (emb (MT.σ u))
        ((OriMap.restrictPerm_sameCycle_iff M.σ T u (MT.σ u)).mp (sameCycle_step MT.σ u))
    · exact Relation.EqvGen.rel _ _ (Or.inr rfl)
  obtain ⟨ta, htaT, hta⟩ := hT_cov a.1
  obtain ⟨tb, htbT, htb⟩ := hT_cov b.1
  exact Relation.EqvGen.trans _ (emb ⟨ta, htaT⟩) _ (hσ_path a (emb ⟨ta, htaT⟩) hta)
    (Relation.EqvGen.trans _ (emb ⟨tb, htbT⟩) _
      (eqvGen_map_eqvGen emb hemb_step (hT_conn.2 ⟨ta, htaT⟩ ⟨tb, htbT⟩))
      (hσ_path (emb ⟨tb, htbT⟩) b htb.symm))

/-- Every `α`-closed superset `S ⊇ T` of a spanning tree `T` in a planar map has `eulerChar = 2`
and `V = M.V`, and every edge in `S \ T` is a non-bridge of `M.restrictSub S`. -/
private theorem restrictSub_superset_spec (M : OriMap D) (_hconn : M.IsConnected)
    (hχ : M.eulerChar = 2) {T : Finset D} (hT : ∀ x ∈ T, M.α x ∈ T)
    (hT_conn : (M.restrictSub T hT).IsConnected) (hT_card : 2 ≤ T.card)
    (hT_cov : ∀ x : D, ∃ t ∈ T, M.σ.SameCycle x t) :
    ∀ (S : Finset D) (hS : ∀ x ∈ S, M.α x ∈ S), T ⊆ S →
      (M.restrictSub S hS).IsConnected ∧
      (M.restrictSub S hS).V = M.V ∧
      (M.restrictSub S hS).eulerChar = 2 ∧
      (∀ d (hd : d ∈ S), d ∉ T →
        ¬ (M.restrictSub S hS).φ.SameCycle ⟨d, hd⟩ ((M.restrictSub S hS).α ⟨d, hd⟩)) := by
  -- First prove connectivity, `V = M.V`, and `eulerChar = 2` by induction on `(univ \ S).card`.
  have hmain : ∀ (k : ℕ) (S : Finset D) (hS : ∀ x ∈ S, M.α x ∈ S),
      T ⊆ S → (Finset.univ \ S).card = k →
      (M.restrictSub S hS).V = M.V ∧ (M.restrictSub S hS).eulerChar = 2 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro S hS hTS hk
      by_cases huniv : S = Finset.univ
      · subst huniv
        have hiso := OriMap.iso_invariants (M₁ := M)
          (M₂ := M.restrictSub Finset.univ hS)
          M.restrictSubUnivEquiv M.restrictSub_univ_α M.restrictSub_univ_σ
        exact ⟨hiso.2.1.symm, hiso.2.2.2.2.1.symm.trans hχ⟩
      · have hne : (Finset.univ \ S).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hempty
          rw [Finset.sdiff_eq_empty_iff_subset] at hempty
          exact huniv (Finset.Subset.antisymm (Finset.subset_univ _) hempty)
        obtain ⟨d, hd_diff⟩ := hne
        have hd_notS : d ∉ S := (Finset.mem_sdiff.mp hd_diff).2
        have hd'_notS : M.α d ∉ S := fun h => hd_notS (by simpa [M.α_inv] using hS (M.α d) h)
        let Sup := insert d (insert (M.α d) S)
        have hSup : ∀ x ∈ Sup, M.α x ∈ Sup := by
          intro x hx
          simp only [Sup, Finset.mem_insert] at hx ⊢
          rcases hx with rfl | rfl | hxS
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl (M.α_inv d)
          · exact Or.inr (Or.inr (hS x hxS))
        have hTSup : T ⊆ Sup := hTS.trans (fun x hx => by simp [Sup, hx])
        have hlt : (Finset.univ \ Sup).card < k := by
          rw [← hk]
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
          · intro x hx
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Sup, Finset.mem_insert,
              not_or] at hx ⊢
            exact hx.2.2
          · intro heq
            have hmem : d ∈ Finset.univ \ Sup := heq ▸ hd_diff
            simp [Sup] at hmem
        have ⟨hSup_V, hSup_χ⟩ := ih (Finset.univ \ Sup).card hlt Sup hSup hTSup rfl
        have hSup_conn := restrictSub_connected_of_superset M hT hSup hTSup hT_conn hT_cov
        have hd_Sup : d ∈ Sup := Finset.mem_insert_self d _
        have hcard_Sup : 2 < Fintype.card {x : D // x ∈ Sup} := by
          rw [Fintype.card_coe]
          have hsub : T ⊂ Sup := Finset.ssubset_iff_subset_ne.mpr ⟨hTSup, fun h => hd_notS (hTS (h ▸ hd_Sup))⟩
          have := Finset.card_lt_card hsub
          omega
        have hσ_ne : ∀ z (hz : z ∈ Sup), z ∉ T →
            (M.restrictSub Sup hSup).σ ⟨z, hz⟩ ≠ ⟨z, hz⟩ := by
          intro z hz hz_notT hfix
          obtain ⟨t, htT, hzt⟩ := hT_cov z
          have hsc : (M.restrictSub Sup hSup).σ.SameCycle ⟨z, hz⟩ ⟨t, hTSup htT⟩ :=
            (OriMap.restrictPerm_sameCycle_iff M.σ Sup ⟨z, hz⟩ ⟨t, hTSup htT⟩).mpr hzt
          obtain ⟨n, hn⟩ := sameCycle_nat hsc
          have hiter : ∀ m, ((M.restrictSub Sup hSup).σ)^[m] ⟨z, hz⟩ = ⟨z, hz⟩ := fun m => by
            induction m with
            | zero => rfl
            | succ m ihm => rw [Function.iterate_succ_apply', ihm, hfix]
          rw [hiter] at hn
          have hzt_eq : z = t := congrArg Subtype.val hn
          exact hz_notT (hzt_eq ▸ htT)
        have hSup_erase : (Sup.erase d).erase (M.α d) = S := by
          ext x
          simp only [Finset.mem_erase, Sup, Finset.mem_insert]
          constructor
          · rintro ⟨h1, h2, h3 | h4 | h5⟩
            · exact absurd h3 h2
            · exact absurd h4 h1
            · exact h5
          · intro hx
            exact ⟨fun h => hd'_notS (h ▸ hx), fun h => hd_notS (h ▸ hx), Or.inr (Or.inr hx)⟩
        have hiso_raw := M.restrictSub_deleteEdge_iso Sup hSup hd_Sup
        have hdel_conn : ((M.restrictSub Sup hSup).deleteEdge ⟨d, hd_Sup⟩).IsConnected := by
          have hiso := OriMap.iso_invariants (M.restrictSubEraseEquiv Sup hSup hd_Sup)
            hiso_raw.1 hiso_raw.2.1
          rw [hiso.1]
          have hTS' : T ⊆ (Sup.erase d).erase (M.α d) := hSup_erase ▸ hTS
          exact restrictSub_connected_of_superset M hT _ hTS' hT_conn hT_cov
        have hnb := OriMap.deleteEdge_bridge_impossible hSup_conn hSup_χ hcard_Sup
          (hσ_ne d hd_Sup (fun h => hd_notS (hTS h)))
          (hσ_ne (M.α d) (hSup d hd_Sup) (fun h => hd'_notS (hTS h)))
          hdel_conn
        have hdel := OriMap.deleteEdge_nonbridge_spec hSup_conn hnb hcard_Sup
        have hiso := OriMap.iso_invariants (M.restrictSubEraseEquiv Sup hSup hd_Sup)
          hiso_raw.1 hiso_raw.2.1
        -- Transport from `(Sup.erase d).erase (M.α d)` to `S` using `hSup_erase`.
        have heq_sub : ∀ (hS' : ∀ x ∈ (Sup.erase d).erase (M.α d), M.α x ∈ (Sup.erase d).erase (M.α d)),
            (M.restrictSub ((Sup.erase d).erase (M.α d)) hS').V = (M.restrictSub S hS).V ∧
            (M.restrictSub ((Sup.erase d).erase (M.α d)) hS').eulerChar = (M.restrictSub S hS).eulerChar := by
          intro hS'
          let eEq : {x : D // x ∈ (Sup.erase d).erase (M.α d)} ≃ {x : D // x ∈ S} :=
            { toFun := fun a => ⟨a.1, hSup_erase ▸ a.2⟩
              invFun := fun b => ⟨b.1, hSup_erase.symm ▸ b.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          have hαe : ∀ a, eEq ((M.restrictSub _ hS').α a) = (M.restrictSub S hS).α (eEq a) :=
            fun _ => rfl
          have hσe : ∀ a, eEq ((M.restrictSub _ hS').σ a) = (M.restrictSub S hS).σ (eEq a) := by
            intro a; apply Subtype.ext
            have hstep : OriMap.nextStep M.σ ((Sup.erase d).erase (M.α d)) a =
                OriMap.nextStep M.σ S (eEq a) := by
              refine OriMap.nextStep_eq_of_spec M.σ _ a (OriMap.nextStep_pos M.σ S (eEq a)) ?_ ?_
              · exact (Finset.ext_iff.mp hSup_erase _).mpr (OriMap.nextStep_mem M.σ S (eEq a))
              · intro j hj1 hj2 hmem
                exact OriMap.nextStep_min M.σ S (eEq a) hj1 hj2 ((Finset.ext_iff.mp hSup_erase _).mp hmem)
            change M.σ^[OriMap.nextStep M.σ _ a] a.1 = M.σ^[OriMap.nextStep M.σ S (eEq a)] a.1
            rw [hstep]
          have hi := OriMap.iso_invariants eEq hαe hσe
          exact ⟨hi.2.1, hi.2.2.2.2.1⟩
        have ⟨hVeq, hχeq⟩ := heq_sub (M.erase_edge_alpha_closed hSup d)
        exact ⟨hVeq.symm.trans (hiso.2.1.symm.trans (hdel.2.1.trans hSup_V)),
          hχeq.symm.trans (hiso.2.2.2.2.1.symm.trans (hdel.2.2.2.2.1.trans hSup_χ))⟩
  intro S hS hTS
  have hS_conn := restrictSub_connected_of_superset M hT hS hTS hT_conn hT_cov
  obtain ⟨hS_V, hS_χ⟩ := hmain (Finset.univ \ S).card S hS hTS rfl
  refine ⟨hS_conn, hS_V, hS_χ, fun d hd hd_notT => ?_⟩
  have hd'_notT : M.α d ∉ T := fun h => hd_notT (by simpa [M.α_inv] using hT (M.α d) h)
  have hcard_S : 2 < Fintype.card {x : D // x ∈ S} := by
    rw [Fintype.card_coe]
    have hsub : T ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hTS, fun h => hd_notT (h ▸ hd)⟩
    have := Finset.card_lt_card hsub
    omega
  have hσ_ne : ∀ z (hz : z ∈ S), z ∉ T → (M.restrictSub S hS).σ ⟨z, hz⟩ ≠ ⟨z, hz⟩ := by
    intro z hz hz_notT hfix
    obtain ⟨t, htT, hzt⟩ := hT_cov z
    have hsc : (M.restrictSub S hS).σ.SameCycle ⟨z, hz⟩ ⟨t, hTS htT⟩ :=
      (OriMap.restrictPerm_sameCycle_iff M.σ S ⟨z, hz⟩ ⟨t, hTS htT⟩).mpr hzt
    obtain ⟨n, hn⟩ := sameCycle_nat hsc
    have hiter : ∀ m, ((M.restrictSub S hS).σ)^[m] ⟨z, hz⟩ = ⟨z, hz⟩ := fun m => by
      induction m with
      | zero => rfl
      | succ m ihm => rw [Function.iterate_succ_apply', ihm, hfix]
    rw [hiter] at hn
    have hzt_eq : z = t := congrArg Subtype.val hn
    exact hz_notT (hzt_eq ▸ htT)
  have hTS' : T ⊆ (S.erase d).erase (M.α d) := fun t ht =>
    Finset.mem_erase.mpr ⟨fun h => hd'_notT (h ▸ ht),
      Finset.mem_erase.mpr ⟨fun h => hd_notT (h ▸ ht), hTS ht⟩⟩
  have hiso_raw := M.restrictSub_deleteEdge_iso S hS hd
  have hdel_conn : ((M.restrictSub S hS).deleteEdge ⟨d, hd⟩).IsConnected := by
    have hiso := OriMap.iso_invariants (M.restrictSubEraseEquiv S hS hd) hiso_raw.1 hiso_raw.2.1
    rw [hiso.1]
    exact restrictSub_connected_of_superset M hT _ hTS' hT_conn hT_cov
  exact OriMap.deleteEdge_bridge_impossible hS_conn hS_χ hcard_S
    (hσ_ne d hd hd_notT) (hσ_ne (M.α d) (hS d hd) hd'_notT) hdel_conn

end SpanningTree

/-! ## Step 4: Single-cycle enumeration and non-crossing exterior chords (Lemma A) -/

section SingleCycleAndChords

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Cyclic enumeration of a finite type under a permutation with a single cycle (`numCycles π = 1`). -/
private lemma exists_singleCycleEquiv (π : Equiv.Perm α) (h1 : numCycles π = 1) (x₀ : α) :
    ∃ cyc : Fin (Fintype.card α) ≃ α,
      cyc ⟨0, Fintype.card_pos_iff.mpr ⟨x₀⟩⟩ = x₀ ∧
      ∀ k : Fin (Fintype.card α),
        π (cyc k) = cyc ⟨(k.1 + 1) % Fintype.card α, Nat.mod_lt _ (Fintype.card_pos_iff.mpr ⟨x₀⟩)⟩ := by
  have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨x₀⟩
  have hsub : Subsingleton (Quot (permStep π)) := by
    have hle : Nat.card (Quot (permStep π)) ≤ 1 := by unfold numCycles at h1; omega
    exact Finite.card_le_one_iff_subsingleton.mp hle
  have hall : ∀ y : α, π.SameCycle x₀ y := fun y =>
    quot_permStep_eq_iff.mp (Subsingleton.elim _ _)
  have hfin : ∃ p : ℕ, 0 < p ∧ π^[p] x₀ = x₀ :=
    ⟨orderOf π, orderOf_pos π, by rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]; rfl⟩
  let p := Nat.find hfin
  have hp_spec : 0 < p ∧ π^[p] x₀ = x₀ := Nat.find_spec hfin
  have hp_min : ∀ j, 0 < j → j < p → π^[j] x₀ ≠ x₀ := fun j hj1 hj2 => by
    have := Nat.find_min hfin hj2; push Not at this; exact this hj1
  let f : Fin p → α := fun k => π^[k.1] x₀
  have hf_inj : Function.Injective f := by
    intro a b hab
    by_contra hne
    have hlt : a.1 < b.1 ∨ b.1 < a.1 := by
      have : a.1 ≠ b.1 := fun h => hne (Fin.ext h)
      omega
    have hcancel : ∀ {i j : ℕ}, i < j → j < p → π^[i] x₀ = π^[j] x₀ → False := by
      intro i j hij hjp heq
      have hsub_eq : π^[j - i] x₀ = x₀ := by
        have h1 : π^[i] (π^[j - i] x₀) = π^[i] x₀ := by
          rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hij.le]; exact heq.symm
        exact (Equiv.bijective (π ^ i)).1 (by simpa [Equiv.Perm.coe_pow] using h1)
      exact hp_min (j - i) (by omega) (by omega) hsub_eq
    rcases hlt with h1 | h2
    · exact hcancel h1 b.2 hab
    · exact hcancel h2 a.2 hab.symm
  have hf_surj : Function.Surjective f := by
    intro y
    obtain ⟨n, rfl⟩ := sameCycle_nat (hall y)
    have hmod : π^[n] x₀ = π^[n % p] x₀ := by
      conv_lhs => rw [← Nat.div_add_mod n p, Nat.add_comm]
      rw [Function.iterate_add_apply]
      have hmul : ∀ q, π^[p * q] x₀ = x₀ := fun q => by
        induction q with
        | zero => rfl
        | succ q ih => rw [Nat.mul_succ, Function.iterate_add_apply, hp_spec.2, ih]
      rw [hmul]
    exact ⟨⟨n % p, Nat.mod_lt n hp_spec.1⟩, hmod.symm⟩
  let e : Fin p ≃ α := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  have hp_card : p = Fintype.card α := by
    have := Fintype.card_congr e; simpa using this
  let cyc : Fin (Fintype.card α) ≃ α := (finCongr hp_card.symm).trans e
  refine ⟨cyc, rfl, fun k => ?_⟩
  change π (π^[k.1] x₀) = π^[(k.1 + 1) % Fintype.card α] x₀
  rw [← Function.iterate_succ_apply' π k.1 x₀]
  by_cases hlast : k.1 + 1 < Fintype.card α
  · rw [Nat.mod_eq_of_lt hlast]
  · have heq : k.1.succ = Fintype.card α := by omega
    have heq1 : k.1 + 1 = Fintype.card α := heq
    rw [heq, heq1, Nat.mod_self, Function.iterate_zero_apply]
    have hfin_eq : π^[Fintype.card α] x₀ = x₀ := by
      have : Fintype.card α = p := hp_card.symm
      rw [this]; exact hp_spec.2
    exact hfin_eq

variable {D : Type*} [Fintype D] [DecidableEq D]

omit [DecidableEq D] in
private lemma afterT_ex (M : OriMap D) (T : Finset D)
    (hT_cov : ∀ x : D, ∃ t ∈ T, M.σ.SameCycle x t) (z : D) :
    ∃ k : ℕ, 0 < k ∧ M.σ^[k] z ∈ T := by
  obtain ⟨t, htT, hzt⟩ := hT_cov z
  obtain ⟨n, hn⟩ := sameCycle_nat hzt
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exact ⟨orderOf M.σ, orderOf_pos M.σ, by
      rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]; simpa [← hn] using htT⟩
  · exact ⟨n, hpos, hn ▸ htT⟩

/-- Smallest positive step `k` with `M.σ^[k] z ∈ T`. -/
private noncomputable def afterTStep (M : OriMap D) (T : Finset D)
    (hT_cov : ∀ x : D, ∃ t ∈ T, M.σ.SameCycle x t) (z : D) : ℕ :=
  Nat.find (afterT_ex M T hT_cov z)

private noncomputable def afterT (M : OriMap D) (T : Finset D)
    (hT_cov : ∀ x : D, ∃ t ∈ T, M.σ.SameCycle x t) (z : D) : {x : D // x ∈ T} :=
  ⟨M.σ^[afterTStep M T hT_cov z] z, (Nat.find_spec (afterT_ex M T hT_cov z)).2⟩

private lemma afterTStep_pos (M : OriMap D) (T : Finset D)
    (hT_cov : ∀ x : D, ∃ t ∈ T, M.σ.SameCycle x t) (z : D) :
    0 < afterTStep M T hT_cov z :=
  (Nat.find_spec (afterT_ex M T hT_cov z)).1

private lemma afterTStep_min (M : OriMap D) (T : Finset D)
    (hT_cov : ∀ x : D, ∃ t ∈ T, M.σ.SameCycle x t) (z : D)
    {j : ℕ} (hj1 : 0 < j) (hj2 : j < afterTStep M T hT_cov z) :
    M.σ^[j] z ∉ T := by
  have := Nat.find_min (afterT_ex M T hT_cov z) hj2
  push Not at this
  exact this hj1

private lemma afterT_sameCycle (M : OriMap D) (T : Finset D)
    (hT_cov : ∀ x : D, ∃ t ∈ T, M.σ.SameCycle x t) (z : D) :
    M.σ.SameCycle z (afterT M T hT_cov z).1 :=
  sameCycle_of_iterate rfl

omit [DecidableEq D] in
private lemma beforeT_ex (M : OriMap D) (T : Finset D)
    (hT_cov : ∀ x : D, ∃ t ∈ T, M.σ.SameCycle x t) (z : D) :
    ∃ k : ℕ, 0 < k ∧ (M.σ.symm)^[k] z ∈ T := by
  obtain ⟨t, htT, hzt⟩ := hT_cov z
  have hsc : (M.σ⁻¹ : Equiv.Perm D).SameCycle z t := by
    obtain ⟨i, hi⟩ := hzt
    exact ⟨-i, by simpa [inv_zpow] using hi⟩
  obtain ⟨n, hn⟩ := sameCycle_nat hsc
  have hn' : (M.σ.symm)^[n] z = t := hn
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exact ⟨orderOf (M.σ⁻¹ : Equiv.Perm D), orderOf_pos _, by
      have h1 : (M.σ⁻¹ : Equiv.Perm D)^[orderOf (M.σ⁻¹ : Equiv.Perm D)] z = z := by
        rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]; rfl
      change (M.σ⁻¹ : Equiv.Perm D)^[_] z ∈ T
      rw [h1]
      exact (show z = t from hn') ▸ htT⟩
  · exact ⟨n, hpos, hn' ▸ htT⟩

/-- Smallest positive step `k` with `(M.σ.symm)^[k] z ∈ T`. -/
private noncomputable def beforeTStep (M : OriMap D) (T : Finset D)
    (hT_cov : ∀ x : D, ∃ t ∈ T, M.σ.SameCycle x t) (z : D) : ℕ :=
  Nat.find (beforeT_ex M T hT_cov z)

private noncomputable def beforeT (M : OriMap D) (T : Finset D)
    (hT_cov : ∀ x : D, ∃ t ∈ T, M.σ.SameCycle x t) (z : D) : {x : D // x ∈ T} :=
  ⟨(M.σ.symm)^[beforeTStep M T hT_cov z] z, (Nat.find_spec (beforeT_ex M T hT_cov z)).2⟩

private lemma beforeTStep_pos (M : OriMap D) (T : Finset D)
    (hT_cov : ∀ x : D, ∃ t ∈ T, M.σ.SameCycle x t) (z : D) :
    0 < beforeTStep M T hT_cov z :=
  (Nat.find_spec (beforeT_ex M T hT_cov z)).1

private lemma beforeTStep_min (M : OriMap D) (T : Finset D)
    (hT_cov : ∀ x : D, ∃ t ∈ T, M.σ.SameCycle x t) (z : D)
    {j : ℕ} (hj1 : 0 < j) (hj2 : j < beforeTStep M T hT_cov z) :
    (M.σ.symm)^[j] z ∉ T := by
  have := Nat.find_min (beforeT_ex M T hT_cov z) hj2
  push Not at this
  exact this hj1

omit [Fintype D] [DecidableEq D] in
private lemma σ_iterate_symm_cancel (π : Equiv.Perm D) (x : D) :
    ∀ {k j : ℕ}, j ≤ k → π^[j] ((π.symm)^[k] x) = (π.symm)^[k - j] x := by
  intro k j hjk
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    have hk : k - j = (k - (j + 1)) + 1 := by omega
    rw [hk, Function.iterate_succ_apply', Equiv.apply_symm_apply]

/-- For `z ∉ T`, `M_T.σ (beforeT z) = afterT z`. -/
private lemma restrictSub_σ_beforeT (M : OriMap D) (T : Finset D) (hT : ∀ x ∈ T, M.α x ∈ T)
    (hT_cov : ∀ x : D, ∃ t ∈ T, M.σ.SameCycle x t) {z : D} (hz : z ∉ T) :
    (M.restrictSub T hT).σ (beforeT M T hT_cov z) = afterT M T hT_cov z := by
  apply Subtype.ext
  set kb := beforeTStep M T hT_cov z
  set ka := afterTStep M T hT_cov z
  have hstep : OriMap.nextStep M.σ T (beforeT M T hT_cov z) = kb + ka := by
    refine OriMap.nextStep_eq_of_spec M.σ T (beforeT M T hT_cov z)
      (by have := beforeTStep_pos M T hT_cov z; omega) ?_ ?_
    · rw [Nat.add_comm, Function.iterate_add_apply]
      have h1 : M.σ^[kb] (beforeT M T hT_cov z).1 = z := by
        change M.σ^[kb] ((M.σ.symm)^[kb] z) = z
        rw [σ_iterate_symm_cancel M.σ z le_rfl]; simp
      rw [h1]
      exact (afterT M T hT_cov z).2
    · intro j hj1 hj2
      rcases lt_trichotomy j kb with hlt | rfl | hgt
      · change M.σ^[j] ((M.σ.symm)^[kb] z) ∉ T
        rw [σ_iterate_symm_cancel M.σ z hlt.le]
        exact beforeTStep_min M T hT_cov z (by omega) (by omega)
      · change M.σ^[kb] ((M.σ.symm)^[kb] z) ∉ T
        rw [σ_iterate_symm_cancel M.σ z le_rfl]
        simpa using hz
      · have hshift : M.σ^[j] (beforeT M T hT_cov z).1 = M.σ^[j - kb] z := by
          calc M.σ^[j] (beforeT M T hT_cov z).1
              = M.σ^[(j - kb) + kb] (beforeT M T hT_cov z).1 := by rw [Nat.sub_add_cancel hgt.le]
            _ = M.σ^[j - kb] (M.σ^[kb] ((M.σ.symm)^[kb] z)) := Function.iterate_add_apply _ _ _ _
            _ = M.σ^[j - kb] z := by rw [σ_iterate_symm_cancel M.σ z le_rfl]; simp
        rw [hshift]
        exact afterTStep_min M T hT_cov z (by omega) (by omega)
  change M.σ^[OriMap.nextStep M.σ T (beforeT M T hT_cov z)] (beforeT M T hT_cov z).1 = M.σ^[ka] z
  rw [hstep, Nat.add_comm, Function.iterate_add_apply]
  have h1 : M.σ^[kb] (beforeT M T hT_cov z).1 = z := by
    change M.σ^[kb] ((M.σ.symm)^[kb] z) = z
    rw [σ_iterate_symm_cancel M.σ z le_rfl]; simp
  rw [h1]

/-- For a non-loop chord `e = {y, M.α y}` outside `T`, adding `e` to `T` splits `cyc` into
two `M_{S₁}.φ`-cycles corresponding to the two arcs between `corner y` and `corner (M.α y)`. -/
private lemma single_chord_φ_arcs (M : OriMap D) {T : Finset D} (hT : ∀ x ∈ T, M.α x ∈ T)
    (hT_cov : ∀ x : D, ∃ t ∈ T, M.σ.SameCycle x t)
    (cyc : Fin T.card ≃ {x : D // x ∈ T})
    (hcyc : ∀ k : Fin T.card,
      (M.restrictSub T hT).φ (cyc k) =
        cyc ⟨(k.1 + 1) % T.card, Nat.mod_lt _ (Nat.pos_of_ne_zero (by
          intro h0; exact Fin.elim0 (h0 ▸ k)))⟩)
    {y : D} (hy : y ∉ T) (hnl : ¬ M.σ.SameCycle y (M.α y))
    (S₁ : Finset D) (hS₁_eq : S₁ = insert y (insert (M.α y) T))
    (hS₁ : ∀ x ∈ S₁, M.α x ∈ S₁)
    (hnb : ¬ (M.restrictSub S₁ hS₁).φ.SameCycle
      ⟨y, by rw [hS₁_eq]; simp⟩ ⟨M.α y, by rw [hS₁_eq]; simp⟩) :
    let p₁ := cyc.symm (afterT M T hT_cov y)
    let p₂ := cyc.symm (afterT M T hT_cov (M.α y))
    p₁ ≠ p₂ ∧
    ∀ a b : Fin T.card,
      (p₁.1 < p₂.1 → p₁.1 ≤ a.1 → a.1 < p₂.1 → (b.1 < p₁.1 ∨ p₂.1 ≤ b.1) →
        ¬ (M.restrictSub S₁ hS₁).φ.SameCycle
            ⟨(cyc a).1, by rw [hS₁_eq]; simp [(cyc a).2]⟩
            ⟨(cyc b).1, by rw [hS₁_eq]; simp [(cyc b).2]⟩) := by
  let MT := M.restrictSub T hT
  let M₁ := M.restrictSub S₁ hS₁
  have hy' : M.α y ∉ T := fun h => hy (by simpa [M.α_inv] using hT (M.α y) h)
  have hy_S₁ : y ∈ S₁ := by rw [hS₁_eq]; simp
  have hy'_S₁ : M.α y ∈ S₁ := by rw [hS₁_eq]; simp
  have hTS₁ : T ⊆ S₁ := fun t ht => by rw [hS₁_eq]; simp [ht]
  set p₁ := cyc.symm (afterT M T hT_cov y)
  set p₂ := cyc.symm (afterT M T hT_cov (M.α y))
  have hp_ne : p₁ ≠ p₂ := by
    intro h
    have h1 : afterT M T hT_cov y = afterT M T hT_cov (M.α y) := cyc.symm.injective h
    have h2 : M.σ.SameCycle y (M.α y) :=
      (afterT_sameCycle M T hT_cov y).trans (h1 ▸ (afterT_sameCycle M T hT_cov (M.α y)).symm)
    exact hnl h2
  -- Compute `M₁.σ` on `y`, `M.α y`, and `T \ {beforeT y, beforeT (M.α y)}`.
  have hσ_out : ∀ z (hz : z ∈ S₁), (z = y ∨ z = M.α y) →
      M₁.σ ⟨z, hz⟩ = ⟨(afterT M T hT_cov z).1, hTS₁ (afterT M T hT_cov z).2⟩ := by
    intro z hz hz_or
    apply Subtype.ext
    set ka := afterTStep M T hT_cov z
    have hstep : OriMap.nextStep M.σ S₁ ⟨z, hz⟩ = ka := by
      refine OriMap.nextStep_eq_of_spec M.σ S₁ ⟨z, hz⟩ (afterTStep_pos M T hT_cov z)
        (hTS₁ (afterT M T hT_cov z).2) ?_
      intro j hj1 hj2 hmem
      dsimp only at hmem
      rw [hS₁_eq] at hmem
      simp only [Finset.mem_insert] at hmem
      rcases hmem with hzy | hzy' | hzT
      · rcases hz_or with hzeq | hzeq
        · subst z
          have : M.σ^[ka - j] y ∈ T := by
            have h1 : M.σ^[ka - j] (M.σ^[j] y) = M.σ^[ka] y := by
              rw [← Function.iterate_add_apply, Nat.sub_add_cancel hj2.le]
            rw [hzy] at h1; rw [h1]; exact (afterT M T hT_cov y).2
          exact afterTStep_min M T hT_cov y (by omega) (by omega) this
        · subst z
          exact hnl (sameCycle_of_iterate hzy).symm
      · rcases hz_or with hzeq | hzeq
        · subst z
          exact hnl (sameCycle_of_iterate hzy')
        · subst z
          have : M.σ^[ka - j] (M.α y) ∈ T := by
            have h1 : M.σ^[ka - j] (M.σ^[j] (M.α y)) = M.σ^[ka] (M.α y) := by
              rw [← Function.iterate_add_apply, Nat.sub_add_cancel hj2.le]
            rw [hzy'] at h1; rw [h1]; exact (afterT M T hT_cov (M.α y)).2
          exact afterTStep_min M T hT_cov (M.α y) (by omega) (by omega) this
      · exact afterTStep_min M T hT_cov z hj1 hj2 hzT
    change M.σ^[OriMap.nextStep M.σ S₁ ⟨z, hz⟩] z = M.σ^[ka] z
    rw [hstep]
  have hσ_T_other : ∀ t : {x : D // x ∈ T},
      t ≠ beforeT M T hT_cov y → t ≠ beforeT M T hT_cov (M.α y) →
      M₁.σ ⟨t.1, hTS₁ t.2⟩ = ⟨(MT.σ t).1, hTS₁ (MT.σ t).2⟩ := by
    intro t ht1 ht2
    apply Subtype.ext
    set kt := OriMap.nextStep M.σ T t
    have hstep : OriMap.nextStep M.σ S₁ ⟨t.1, hTS₁ t.2⟩ = kt := by
      refine OriMap.nextStep_eq_of_spec M.σ S₁ ⟨t.1, hTS₁ t.2⟩ (OriMap.nextStep_pos M.σ T t)
        (hTS₁ (OriMap.nextStep_mem M.σ T t)) ?_
      intro j hj1 hj2 hmem
      dsimp only at hmem
      rw [hS₁_eq] at hmem
      simp only [Finset.mem_insert] at hmem
      have hnot_z : ∀ z, z ∉ T → t ≠ beforeT M T hT_cov z → M.σ^[j] t.1 ≠ z := by
        intro z _ htz hEq
        -- Then `(M.σ.symm)^[j] z = t.1 ∈ T`, and no `0 < r < j` has `(M.σ.symm)^[r] z ∈ T`.
        have hback : ∀ r ≤ j, (M.σ.symm)^[r] z = M.σ^[j - r] t.1 := by
          intro r hrj
          rw [← hEq]
          induction r with
          | zero => simp
          | succ r ihr =>
            rw [Function.iterate_succ_apply', ihr (by omega)]
            have : j - r = (j - (r + 1)) + 1 := by omega
            rw [this, Function.iterate_succ_apply', Equiv.symm_apply_apply]
        have hkb : beforeTStep M T hT_cov z = j := by
          have hle1 : beforeTStep M T hT_cov z ≤ j :=
            Nat.find_min' _ ⟨hj1, by rw [hback j le_rfl]; simp [t.2]⟩
          by_contra hne
          have hlt : beforeTStep M T hT_cov z < j := by omega
          have hpos := beforeTStep_pos M T hT_cov z
          have hmemT : (M.σ.symm)^[beforeTStep M T hT_cov z] z ∈ T := (beforeT M T hT_cov z).2
          rw [hback _ hlt.le] at hmemT
          exact OriMap.nextStep_min M.σ T t (by omega) (by omega) hmemT
        apply htz
        apply Subtype.ext
        change t.1 = (M.σ.symm)^[beforeTStep M T hT_cov z] z
        rw [hkb, hback j le_rfl]; simp
      rcases hmem with heq | heq | htT
      · exact hnot_z y hy ht1 heq
      · exact hnot_z (M.α y) hy' ht2 heq
      · exact OriMap.nextStep_min M.σ T t hj1 hj2 htT
    change M.σ^[OriMap.nextStep M.σ S₁ ⟨t.1, hTS₁ t.2⟩] t.1 = M.σ^[kt] t.1
    rw [hstep]
  -- Hence `M₁.φ` sends `M.α y ↦ cyc p₁`, `y ↦ cyc p₂`, and `cyc k ↦ cyc (k + 1)` whenever
  -- `cyc (k + 1) ≠ cyc p₁` and `cyc (k + 1) ≠ cyc p₂`!
  have hφ_y' : M₁.φ ⟨M.α y, hy'_S₁⟩ = ⟨(cyc p₁).1, hTS₁ (cyc p₁).2⟩ := by
    have hα : M₁.α ⟨M.α y, hy'_S₁⟩ = ⟨y, hy_S₁⟩ := Subtype.ext (M.α_inv y)
    change M₁.σ (M₁.α ⟨M.α y, hy'_S₁⟩) = _
    rw [hα, hσ_out y hy_S₁ (Or.inl rfl)]
    simp [p₁]
  have hφ_y : M₁.φ ⟨y, hy_S₁⟩ = ⟨(cyc p₂).1, hTS₁ (cyc p₂).2⟩ := by
    have hα : M₁.α ⟨y, hy_S₁⟩ = ⟨M.α y, hy'_S₁⟩ := rfl
    change M₁.σ (M₁.α ⟨y, hy_S₁⟩) = _
    rw [hα, hσ_out (M.α y) hy'_S₁ (Or.inr rfl)]
    simp [p₂]
  have hφ_step : ∀ k : Fin T.card,
      (k.1 + 1) % T.card ≠ p₁.1 → (k.1 + 1) % T.card ≠ p₂.1 →
      M₁.φ ⟨(cyc k).1, hTS₁ (cyc k).2⟩ =
        ⟨(cyc ⟨(k.1 + 1) % T.card, Nat.mod_lt _ (Nat.pos_of_ne_zero (by
          intro h0; exact Fin.elim0 (h0 ▸ k)))⟩).1, hTS₁ (cyc _).2⟩ := by
    intro k hne1 hne2
    have hα_ne1 : MT.α (cyc k) ≠ beforeT M T hT_cov y := by
      intro h
      have h1 : MT.φ (cyc k) = afterT M T hT_cov y := by
        change MT.σ (MT.α (cyc k)) = _
        rw [h]; exact restrictSub_σ_beforeT M T hT hT_cov hy
      rw [hcyc k] at h1
      have h2 := congrArg (fun u => (cyc.symm u).1) h1
      simp only [Equiv.symm_apply_apply] at h2
      exact hne1 h2
    have hα_ne2 : MT.α (cyc k) ≠ beforeT M T hT_cov (M.α y) := by
      intro h
      have h1 : MT.φ (cyc k) = afterT M T hT_cov (M.α y) := by
        change MT.σ (MT.α (cyc k)) = _
        rw [h]; exact restrictSub_σ_beforeT M T hT hT_cov hy'
      rw [hcyc k] at h1
      have h2 := congrArg (fun u => (cyc.symm u).1) h1
      simp only [Equiv.symm_apply_apply] at h2
      exact hne2 h2
    change M₁.σ (M₁.α ⟨(cyc k).1, hTS₁ (cyc k).2⟩) = _
    have hα : M₁.α ⟨(cyc k).1, hTS₁ (cyc k).2⟩ = ⟨(MT.α (cyc k)).1, hTS₁ (MT.α (cyc k)).2⟩ := rfl
    rw [hα, hσ_T_other (MT.α (cyc k)) hα_ne1 hα_ne2]
    apply Subtype.ext
    exact congrArg (fun u : {x : D // x ∈ T} => u.1) (hcyc k)
  refine ⟨hp_ne, fun a b hlt ha1 ha2 hb => ?_⟩
  have hNpos : 0 < T.card := Nat.pos_of_ne_zero (fun h0 => Fin.elim0 (h0 ▸ a))
  have hp₁ : p₁.1 < T.card := p₁.2
  have hp₂ : p₂.1 < T.card := p₂.2
  have ha_lt : a.1 < T.card := a.2
  have hb_lt : b.1 < T.card := b.2
  -- Show `M₁.φ.SameCycle ⟨M.α y, _⟩ ⟨cyc a, _⟩` by induction on `a.1 - p₁.1`.
  have ha_cyc : M₁.φ.SameCycle ⟨M.α y, hy'_S₁⟩ ⟨(cyc a).1, hTS₁ (cyc a).2⟩ := by
    suffices h : ∀ d (hd : p₁.1 + d < p₂.1),
        M₁.φ.SameCycle ⟨M.α y, hy'_S₁⟩
          ⟨(cyc ⟨p₁.1 + d, by omega⟩).1, hTS₁ (cyc ⟨p₁.1 + d, by omega⟩).2⟩ by
      have := h (a.1 - p₁.1) (by omega)
      have heq : (⟨p₁.1 + (a.1 - p₁.1), by omega⟩ : Fin T.card) = a := Fin.ext (by dsimp; omega)
      simpa [heq] using this
    intro d
    induction d with
    | zero =>
      intro _
      have heq : (⟨p₁.1 + 0, by omega⟩ : Fin T.card) = p₁ := Fin.ext (Nat.add_zero _)
      simpa [heq] using (hφ_y' ▸ sameCycle_step M₁.φ ⟨M.α y, hy'_S₁⟩)
    | succ d ih =>
      intro hd
      let k : Fin T.card := ⟨p₁.1 + d, by omega⟩
      have hk1 : k.1 = p₁.1 + d := rfl
      have hmod : (k.1 + 1) % T.card = p₁.1 + d + 1 := Nat.mod_eq_of_lt (by omega)
      have hst := hφ_step k (by omega) (by omega)
      have hnext : M₁.φ ⟨(cyc k).1, hTS₁ (cyc k).2⟩ =
          ⟨(cyc ⟨p₁.1 + (d + 1), by omega⟩).1, hTS₁ (cyc ⟨p₁.1 + (d + 1), by omega⟩).2⟩ := by
        rw [hst]; apply Subtype.ext; exact congrArg (fun x => (cyc x).1) (Fin.ext hmod)
      exact (ih (by omega)).trans (hnext ▸ sameCycle_step M₁.φ _)
  -- Show `M₁.φ.SameCycle ⟨y, _⟩ ⟨cyc b, _⟩`.
  have hb_cyc : M₁.φ.SameCycle ⟨y, hy_S₁⟩ ⟨(cyc b).1, hTS₁ (cyc b).2⟩ := by
    have hge : ∀ d (hd : p₂.1 + d < T.card),
        M₁.φ.SameCycle ⟨y, hy_S₁⟩
          ⟨(cyc ⟨p₂.1 + d, hd⟩).1, hTS₁ (cyc ⟨p₂.1 + d, hd⟩).2⟩ := by
      intro d
      induction d with
      | zero =>
        intro hd
        have heq : (⟨p₂.1 + 0, hd⟩ : Fin T.card) = p₂ := Fin.ext (Nat.add_zero _)
        simpa [heq] using (hφ_y ▸ sameCycle_step M₁.φ ⟨y, hy_S₁⟩)
      | succ d ih =>
        intro hd
        let k : Fin T.card := ⟨p₂.1 + d, by omega⟩
        have hk1 : k.1 = p₂.1 + d := rfl
        have hmod : (k.1 + 1) % T.card = p₂.1 + d + 1 := Nat.mod_eq_of_lt (by omega)
        have hst := hφ_step k (by omega) (by omega)
        have hnext : M₁.φ ⟨(cyc k).1, hTS₁ (cyc k).2⟩ =
            ⟨(cyc ⟨p₂.1 + (d + 1), hd⟩).1, hTS₁ (cyc ⟨p₂.1 + (d + 1), hd⟩).2⟩ := by
          rw [hst]; apply Subtype.ext; exact congrArg (fun x => (cyc x).1) (Fin.ext hmod)
        exact (ih (by omega)).trans (hnext ▸ sameCycle_step M₁.φ _)
    rcases hb with hblt | hbge
    · -- `b.1 < p₁.1`: first reach `T.card - 1`, wrap to `0`, then step up to `b.1`.
      have hlast := hge (T.card - 1 - p₂.1) (by omega)
      let klast : Fin T.card := ⟨T.card - 1, by omega⟩
      have hklast_eq : (⟨p₂.1 + (T.card - 1 - p₂.1), by omega⟩ : Fin T.card) = klast :=
        Fin.ext (by dsimp [klast]; omega)
      rw [hklast_eq] at hlast
      have hwrap_mod : (klast.1 + 1) % T.card = 0 := by
        show (T.card - 1 + 1) % T.card = 0
        rw [Nat.sub_add_cancel hNpos, Nat.mod_self]
      have hwrap_st := hφ_step klast (by omega) (by omega)
      have h0 : M₁.φ.SameCycle ⟨y, hy_S₁⟩ ⟨(cyc ⟨0, hNpos⟩).1, hTS₁ (cyc ⟨0, hNpos⟩).2⟩ := by
        have hnext : M₁.φ ⟨(cyc klast).1, hTS₁ (cyc klast).2⟩ =
            ⟨(cyc ⟨0, hNpos⟩).1, hTS₁ (cyc ⟨0, hNpos⟩).2⟩ := by
          rw [hwrap_st]; apply Subtype.ext; exact congrArg (fun x => (cyc x).1) (Fin.ext hwrap_mod)
        exact hlast.trans (hnext ▸ sameCycle_step M₁.φ _)
      suffices hlt_ind : ∀ m (hm : m < p₁.1),
          M₁.φ.SameCycle ⟨y, hy_S₁⟩ ⟨(cyc ⟨m, by omega⟩).1, hTS₁ (cyc ⟨m, by omega⟩).2⟩ by
        exact hlt_ind b.1 hblt
      intro m
      induction m with
      | zero => intro _; exact h0
      | succ m ihm =>
        intro hm
        let km : Fin T.card := ⟨m, by omega⟩
        have hkm1 : km.1 = m := rfl
        have hmod : (km.1 + 1) % T.card = m + 1 := Nat.mod_eq_of_lt (by omega)
        have hst := hφ_step km (by omega) (by omega)
        have hnext : M₁.φ ⟨(cyc km).1, hTS₁ (cyc km).2⟩ =
            ⟨(cyc ⟨m + 1, by omega⟩).1, hTS₁ (cyc ⟨m + 1, by omega⟩).2⟩ := by
          rw [hst]; apply Subtype.ext; exact congrArg (fun x => (cyc x).1) (Fin.ext hmod)
        exact (ihm (by omega)).trans (hnext ▸ sameCycle_step M₁.φ _)
    · have := hge (b.1 - p₂.1) (by omega)
      have heq : (⟨p₂.1 + (b.1 - p₂.1), by omega⟩ : Fin T.card) = b := Fin.ext (by dsimp; omega)
      simpa [heq] using this
  intro hab
  exact hnb ((hb_cyc.trans hab.symm).trans ha_cyc.symm)

/-- **Lemma A (Non-crossing exterior chords):** For any two non-loop non-tree edges
`e₁ = {y₁, M.α y₁}` and `e₂ = {y₂, M.α y₂}` of a planar map `M` with spanning tree `T`,
their ordered corner intervals `(a₁, b₁)` and `(a₂, b₂)` on `cyc` do not strictly interleave. -/
private theorem exterior_chords_nonCrossing (M : OriMap D) (hconn : M.IsConnected)
    (hχ : M.eulerChar = 2) {T : Finset D} (hT : ∀ x ∈ T, M.α x ∈ T)
    (hT_conn : (M.restrictSub T hT).IsConnected) (hT_card : 2 ≤ T.card)
    (hT_cov : ∀ x : D, ∃ t ∈ T, M.σ.SameCycle x t)
    (cyc : Fin T.card ≃ {x : D // x ∈ T})
    (hcyc : ∀ k : Fin T.card,
      (M.restrictSub T hT).φ (cyc k) =
        cyc ⟨(k.1 + 1) % T.card, Nat.mod_lt _ (Nat.pos_of_ne_zero (by
          intro h0; exact Fin.elim0 (h0 ▸ k)))⟩)
    {y₁ y₂ : D} (hy₁ : y₁ ∉ T) (hy₂ : y₂ ∉ T)
    (hnl₁ : ¬ M.σ.SameCycle y₁ (M.α y₁)) (hnl₂ : ¬ M.σ.SameCycle y₂ (M.α y₂)) :
    let c1a := (cyc.symm (afterT M T hT_cov y₁)).1
    let c1b := (cyc.symm (afterT M T hT_cov (M.α y₁))).1
    let c2a := (cyc.symm (afterT M T hT_cov y₂)).1
    let c2b := (cyc.symm (afterT M T hT_cov (M.α y₂))).1
    let a₁ := min c1a c1b; let b₁ := max c1a c1b
    let a₂ := min c2a c2b; let b₂ := max c2a c2b
    ¬ (a₁ < a₂ ∧ a₂ < b₁ ∧ b₁ < b₂) := by
  dsimp only
  rintro ⟨h12, h21, h12'⟩
  -- WLOG orient `y₁` so `corner y₁ < corner (M.α y₁)`.
  have hmain : ∀ (z₁ z₂ : D), z₁ ∉ T → z₂ ∉ T →
      ¬ M.σ.SameCycle z₁ (M.α z₁) → ¬ M.σ.SameCycle z₂ (M.α z₂) →
      (cyc.symm (afterT M T hT_cov z₁)).1 < (cyc.symm (afterT M T hT_cov z₂)).1 →
      (cyc.symm (afterT M T hT_cov z₂)).1 < (cyc.symm (afterT M T hT_cov (M.α z₁))).1 →
      (cyc.symm (afterT M T hT_cov (M.α z₁))).1 < (cyc.symm (afterT M T hT_cov (M.α z₂))).1 →
      False := by
    intro z₁ z₂ hz₁ hz₂ hnlz₁ hnlz₂ hlt1 hlt2 hlt3
    have hz₁' : M.α z₁ ∉ T := fun h => hz₁ (by simpa [M.α_inv] using hT (M.α z₁) h)
    have hz₂' : M.α z₂ ∉ T := fun h => hz₂ (by simpa [M.α_inv] using hT (M.α z₂) h)
    -- In particular `{z₂, M.α z₂}` is disjoint from `{z₁, M.α z₁}` because their corners are distinct!
    have hdisj1 : z₂ ≠ z₁ := fun h => by rw [h] at hlt1; omega
    have hdisj2 : z₂ ≠ M.α z₁ := fun h => by rw [h] at hlt2; omega
    have hdisj3 : M.α z₂ ≠ z₁ := fun h => by rw [h] at hlt3; omega
    have hdisj4 : M.α z₂ ≠ M.α z₁ := fun h => by rw [h] at hlt3; omega
    let S₁ : Finset D := insert z₁ (insert (M.α z₁) T)
    let S₂ : Finset D := insert z₂ (insert (M.α z₂) S₁)
    have hS₁ : ∀ x ∈ S₁, M.α x ∈ S₁ := by
      intro x hx; simp only [S₁, Finset.mem_insert] at hx ⊢
      rcases hx with rfl | rfl | hxT
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (M.α_inv z₁)
      · exact Or.inr (Or.inr (hT x hxT))
    have hS₂ : ∀ x ∈ S₂, M.α x ∈ S₂ := by
      intro x hx; simp only [S₂, Finset.mem_insert] at hx ⊢
      rcases hx with rfl | rfl | hxS₁
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (M.α_inv z₂)
      · exact Or.inr (Or.inr (hS₁ x hxS₁))
    have hTS₁ : T ⊆ S₁ := fun t ht => by simp [S₁, ht]
    have hTS₂ : T ⊆ S₂ := hTS₁.trans (fun t ht => by simp [S₂, ht])
    have hsup₁ := restrictSub_superset_spec M hconn hχ hT hT_conn hT_card hT_cov S₁ hS₁ hTS₁
    have hsup₂ := restrictSub_superset_spec M hconn hχ hT hT_conn hT_card hT_cov S₂ hS₂ hTS₂
    -- Apply `single_chord_φ_arcs` to `M₁ := M.restrictSub S₁ hS₁`:
    -- `cyc (corner z₂)` and `cyc (corner (M.α z₂))` are in DIFFERENT `M₁.φ`-cycles!
    have hnb₁ : ¬ (M.restrictSub S₁ hS₁).φ.SameCycle
        ⟨z₁, by simp [S₁]⟩ ⟨M.α z₁, by simp [S₁]⟩ :=
      hsup₁.2.2.2 z₁ (by simp [S₁]) hz₁
    have harcs := single_chord_φ_arcs M hT hT_cov cyc hcyc hz₁ hnlz₁ S₁ rfl hS₁ hnb₁
    have hdiff_M₁ : ¬ (M.restrictSub S₁ hS₁).φ.SameCycle
        ⟨(afterT M T hT_cov z₂).1, hTS₁ (afterT M T hT_cov z₂).2⟩
        ⟨(afterT M T hT_cov (M.α z₂)).1, hTS₁ (afterT M T hT_cov (M.α z₂)).2⟩ := by
      have h := harcs.2 (cyc.symm (afterT M T hT_cov z₂)) (cyc.symm (afterT M T hT_cov (M.α z₂)))
        (by omega) (by omega) hlt2 (Or.inr (by omega))
      simpa using h
    -- On the other hand, in `M₂ := M.restrictSub S₂ hS₂`, `M₂.σ z₂ = afterT z₂` and
    -- `M₂.σ (M.α z₂) = afterT (M.α z₂)` because no corner of `{z₁, M.α z₁}` equals a corner of `{z₂, M.α z₂}`!
    have hσ₂_eq : ∀ w (hw : w ∈ S₂), (w = z₂ ∨ w = M.α z₂) →
        (M.restrictSub S₂ hS₂).σ ⟨w, hw⟩ = ⟨(afterT M T hT_cov w).1, hTS₂ (afterT M T hT_cov w).2⟩ := by
      intro w hw hw_or
      apply Subtype.ext
      set ka := afterTStep M T hT_cov w
      have hstep : OriMap.nextStep M.σ S₂ ⟨w, hw⟩ = ka := by
        refine OriMap.nextStep_eq_of_spec M.σ S₂ ⟨w, hw⟩ (afterTStep_pos M T hT_cov w)
          (hTS₂ (afterT M T hT_cov w).2) ?_
        intro j hj1 hj2 hmem
        -- If `M.σ^[j] w ∈ {z₁, M.α z₁}`, then `afterT (M.σ^[j] w) = afterT w`, contradicting distinct corners!
        have hcorner_eq : ∀ u, M.σ^[j] w = u → afterT M T hT_cov u = afterT M T hT_cov w := by
          intro u hwu
          apply Subtype.ext
          have hstep_u : afterTStep M T hT_cov u = ka - j := by
            have hmem_T : M.σ^[ka - j] u ∈ T := by
              rw [← hwu, ← Function.iterate_add_apply, Nat.sub_add_cancel hj2.le]
              exact (afterT M T hT_cov w).2
            have hle1 : afterTStep M T hT_cov u ≤ ka - j := Nat.find_min' _ ⟨by omega, hmem_T⟩
            by_contra hne
            have hlt_u : afterTStep M T hT_cov u < ka - j := by omega
            have hpos_u := afterTStep_pos M T hT_cov u
            have hmem' : M.σ^[afterTStep M T hT_cov u + j] w ∈ T := by
              rw [Function.iterate_add_apply, hwu]; exact (afterT M T hT_cov u).2
            exact afterTStep_min M T hT_cov w (by omega) (by omega) hmem'
          change M.σ^[afterTStep M T hT_cov u] u = M.σ^[ka] w
          rw [hstep_u, ← hwu, ← Function.iterate_add_apply, Nat.sub_add_cancel hj2.le]
        simp only [S₂, S₁, Finset.mem_insert] at hmem
        rcases hmem with hw2 | hw2' | hw1 | hw1' | hwT
        · rcases hw_or with hweq | hweq
          · subst w
            have : M.σ^[ka - j] z₂ ∈ T := by
              have h1 : M.σ^[ka - j] (M.σ^[j] z₂) = M.σ^[ka] z₂ := by
                rw [← Function.iterate_add_apply, Nat.sub_add_cancel hj2.le]
              rw [hw2] at h1; rw [h1]; exact (afterT M T hT_cov z₂).2
            exact afterTStep_min M T hT_cov z₂ (by omega) (by omega) this
          · subst w
            exact hnlz₂ (sameCycle_of_iterate hw2).symm
        · rcases hw_or with hweq | hweq
          · subst w
            exact hnlz₂ (sameCycle_of_iterate hw2')
          · subst w
            have : M.σ^[ka - j] (M.α z₂) ∈ T := by
              have h1 : M.σ^[ka - j] (M.σ^[j] (M.α z₂)) = M.σ^[ka] (M.α z₂) := by
                rw [← Function.iterate_add_apply, Nat.sub_add_cancel hj2.le]
              rw [hw2'] at h1; rw [h1]; exact (afterT M T hT_cov (M.α z₂)).2
            exact afterTStep_min M T hT_cov (M.α z₂) (by omega) (by omega) this
        · have heq := congrArg (fun t => (cyc.symm t).1) (hcorner_eq z₁ hw1)
          rcases hw_or with hweq | hweq <;> subst w <;> omega
        · have heq := congrArg (fun t => (cyc.symm t).1) (hcorner_eq (M.α z₁) hw1')
          rcases hw_or with hweq | hweq <;> subst w <;> omega
        · exact afterTStep_min M T hT_cov w hj1 hj2 hwT
      change M.σ^[OriMap.nextStep M.σ S₂ ⟨w, hw⟩] w = M.σ^[ka] w
      rw [hstep]
    -- Now delete `z₂` from `M₂` (non-bridge by `hsup₂`) and apply `deleteEdge_nonbridge_spec`!
    have hz₂_S₂ : z₂ ∈ S₂ := by simp [S₂]
    have hz₂'_S₂ : M.α z₂ ∈ S₂ := by simp [S₂]
    have hnb₂ : ¬ (M.restrictSub S₂ hS₂).φ.SameCycle ⟨z₂, hz₂_S₂⟩
        ((M.restrictSub S₂ hS₂).α ⟨z₂, hz₂_S₂⟩) :=
      hsup₂.2.2.2 z₂ hz₂_S₂ hz₂
    have hcard₂ : 2 < Fintype.card {x : D // x ∈ S₂} := by
      rw [Fintype.card_coe]
      have hsub : T ⊂ S₂ := Finset.ssubset_iff_subset_ne.mpr ⟨hTS₂, fun h => hz₂ (h ▸ hz₂_S₂)⟩
      have := Finset.card_lt_card hsub
      omega
    have hdel₂ := OriMap.deleteEdge_nonbridge_spec hsup₂.1 hnb₂ hcard₂
    let u₂ : (M.restrictSub S₂ hS₂).DelDart ⟨z₂, hz₂_S₂⟩ :=
      ⟨⟨(afterT M T hT_cov z₂).1, hTS₂ (afterT M T hT_cov z₂).2⟩,
        fun h => hz₂ ((show (afterT M T hT_cov z₂).1 = z₂ from congrArg Subtype.val h) ▸
          (afterT M T hT_cov z₂).2),
        fun h => hz₂' ((show (afterT M T hT_cov z₂).1 = M.α z₂ from congrArg Subtype.val h) ▸
          (afterT M T hT_cov z₂).2)⟩
    let v₂ : (M.restrictSub S₂ hS₂).DelDart ⟨z₂, hz₂_S₂⟩ :=
      ⟨⟨(afterT M T hT_cov (M.α z₂)).1, hTS₂ (afterT M T hT_cov (M.α z₂)).2⟩,
        fun h => hz₂ ((show (afterT M T hT_cov (M.α z₂)).1 = z₂ from congrArg Subtype.val h) ▸
          (afterT M T hT_cov (M.α z₂)).2),
        fun h => hz₂' ((show (afterT M T hT_cov (M.α z₂)).1 = M.α z₂ from congrArg Subtype.val h) ▸
          (afterT M T hT_cov (M.α z₂)).2)⟩
    have hφ_u₂ : (M.restrictSub S₂ hS₂).φ ((M.restrictSub S₂ hS₂).α ⟨z₂, hz₂_S₂⟩) = u₂.1 := by
      change (M.restrictSub S₂ hS₂).σ ((M.restrictSub S₂ hS₂).α ((M.restrictSub S₂ hS₂).α ⟨z₂, hz₂_S₂⟩)) = _
      rw [(M.restrictSub S₂ hS₂).α_inv]
      exact hσ₂_eq z₂ hz₂_S₂ (Or.inl rfl)
    have hφ_v₂ : (M.restrictSub S₂ hS₂).φ ⟨z₂, hz₂_S₂⟩ = v₂.1 := by
      change (M.restrictSub S₂ hS₂).σ ⟨M.α z₂, hz₂'_S₂⟩ = _
      exact hσ₂_eq (M.α z₂) hz₂'_S₂ (Or.inr rfl)
    have hsame_del : ((M.restrictSub S₂ hS₂).deleteEdge ⟨z₂, hz₂_S₂⟩).φ.SameCycle u₂ v₂ := by
      rw [hdel₂.2.2.2.2.2.2]
      exact Or.inr (Or.inr ⟨hφ_u₂ ▸ sameCycle_step _ _, hφ_v₂ ▸ sameCycle_step _ _⟩)
    -- Transport `hsame_del` along `restrictSub_deleteEdge_iso` and `(S₂.erase z₂).erase (M.α z₂) = S₁`!
    have hS₂_erase : (S₂.erase z₂).erase (M.α z₂) = S₁ := by
      ext x
      simp only [Finset.mem_erase, S₂, Finset.mem_insert]
      constructor
      · rintro ⟨h1, h2, h3 | h4 | h5⟩
        · exact absurd h3 h2
        · exact absurd h4 h1
        · exact h5
      · intro hx
        have hnot1 : z₂ ∉ S₁ := by simp [S₁, hdisj1, hdisj2, hz₂]
        have hnot2 : M.α z₂ ∉ S₁ := by simp [S₁, hdisj3, hdisj4, hz₂']
        exact ⟨fun h => hnot2 (h ▸ hx), fun h => hnot1 (h ▸ hx), Or.inr (Or.inr hx)⟩
    have hiso_raw := M.restrictSub_deleteEdge_iso S₂ hS₂ hz₂_S₂
    have hiso := OriMap.iso_invariants (M.restrictSubEraseEquiv S₂ hS₂ hz₂_S₂)
      hiso_raw.1 hiso_raw.2.1
    have hsame_er := (hiso.2.2.2.2.2.2 u₂ v₂).mp hsame_del
    let eEq : {x : D // x ∈ (S₂.erase z₂).erase (M.α z₂)} ≃ {x : D // x ∈ S₁} :=
      { toFun := fun a => ⟨a.1, hS₂_erase ▸ a.2⟩
        invFun := fun b => ⟨b.1, hS₂_erase.symm ▸ b.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hαe : ∀ a, eEq ((M.restrictSub _ (M.erase_edge_alpha_closed hS₂ z₂)).α a) =
        (M.restrictSub S₁ hS₁).α (eEq a) := fun _ => rfl
    have hσe : ∀ a, eEq ((M.restrictSub _ (M.erase_edge_alpha_closed hS₂ z₂)).σ a) =
        (M.restrictSub S₁ hS₁).σ (eEq a) := by
      intro a; apply Subtype.ext
      have hstep : OriMap.nextStep M.σ ((S₂.erase z₂).erase (M.α z₂)) a =
          OriMap.nextStep M.σ S₁ (eEq a) := by
        refine OriMap.nextStep_eq_of_spec M.σ _ a (OriMap.nextStep_pos M.σ S₁ (eEq a)) ?_ ?_
        · exact (Finset.ext_iff.mp hS₂_erase _).mpr (OriMap.nextStep_mem M.σ S₁ (eEq a))
        · intro j hj1 hj2 hmem
          exact OriMap.nextStep_min M.σ S₁ (eEq a) hj1 hj2 ((Finset.ext_iff.mp hS₂_erase _).mp hmem)
      change M.σ^[OriMap.nextStep M.σ _ a] a.1 = M.σ^[OriMap.nextStep M.σ S₁ (eEq a)] a.1
      rw [hstep]
    have hi := OriMap.iso_invariants eEq hαe hσe
    have hsame_M₁ := (hi.2.2.2.2.2.2 _ _).mp hsame_er
    exact hdiff_M₁ hsame_M₁
  -- Split on the two orientations of `y₁` and `y₂`!
  have hy₁' : M.α y₁ ∉ T := fun h => hy₁ (by simpa [M.α_inv] using hT (M.α y₁) h)
  have hy₂' : M.α y₂ ∉ T := fun h => hy₂ (by simpa [M.α_inv] using hT (M.α y₂) h)
  have hnl₁' : ¬ M.σ.SameCycle (M.α y₁) (M.α (M.α y₁)) := by rw [M.α_inv]; exact fun h => hnl₁ h.symm
  have hnl₂' : ¬ M.σ.SameCycle (M.α y₂) (M.α (M.α y₂)) := by rw [M.α_inv]; exact fun h => hnl₂ h.symm
  rcases le_total (cyc.symm (afterT M T hT_cov y₁)).1 (cyc.symm (afterT M T hT_cov (M.α y₁))).1 with h1 | h1 <;>
  rcases le_total (cyc.symm (afterT M T hT_cov y₂)).1 (cyc.symm (afterT M T hT_cov (M.α y₂))).1 with h2 | h2
  · simp only [min_eq_left h1, max_eq_right h1, min_eq_left h2, max_eq_right h2] at h12 h21 h12'
    exact hmain y₁ y₂ hy₁ hy₂ hnl₁ hnl₂ h12 h21 h12'
  · simp only [min_eq_left h1, max_eq_right h1, min_eq_right h2, max_eq_left h2] at h12 h21 h12'
    exact hmain y₁ (M.α y₂) hy₁ hy₂' hnl₁ hnl₂' h12 h21 (by simpa [M.α_inv] using h12')
  · simp only [min_eq_right h1, max_eq_left h1, min_eq_left h2, max_eq_right h2] at h12 h21 h12'
    exact hmain (M.α y₁) y₂ hy₁' hy₂ hnl₁' hnl₂ h12 (by simpa [M.α_inv] using h21) (by simpa [M.α_inv] using h12')
  · simp only [min_eq_right h1, max_eq_left h1, min_eq_right h2, max_eq_left h2] at h12 h21 h12'
    exact hmain (M.α y₁) (M.α y₂) hy₁' hy₂' hnl₁' hnl₂' h12 (by simpa [M.α_inv] using h21) (by simpa [M.α_inv] using h12')

end SingleCycleAndChords

/-! ## Step 5: Non-alternation of vertices around a 1-face tree (Lemma B) -/

section TreeNonAlternating

/-- Non-alternation of a labeling `f : Fin N → α` is invariant under cyclic shifts. -/
private lemma nonAlternating_shift {N : ℕ} {α : Type*} (f : Fin N → α) (s : ℕ)
    (h : ∀ i j k l : Fin N, i.1 < j.1 → j.1 < k.1 → k.1 < l.1 →
      f i = f k → f j = f l → f i = f j) :
    ∀ i j k l : Fin N, i.1 < j.1 → j.1 < k.1 → k.1 < l.1 →
      f ⟨(i.1 + s) % N, Nat.mod_lt _ (Nat.pos_of_ne_zero (fun h0 => Fin.elim0 (h0 ▸ i)))⟩ =
      f ⟨(k.1 + s) % N, Nat.mod_lt _ (Nat.pos_of_ne_zero (fun h0 => Fin.elim0 (h0 ▸ i)))⟩ →
      f ⟨(j.1 + s) % N, Nat.mod_lt _ (Nat.pos_of_ne_zero (fun h0 => Fin.elim0 (h0 ▸ i)))⟩ =
      f ⟨(l.1 + s) % N, Nat.mod_lt _ (Nat.pos_of_ne_zero (fun h0 => Fin.elim0 (h0 ▸ i)))⟩ →
      f ⟨(i.1 + s) % N, Nat.mod_lt _ (Nat.pos_of_ne_zero (fun h0 => Fin.elim0 (h0 ▸ i)))⟩ =
      f ⟨(j.1 + s) % N, Nat.mod_lt _ (Nat.pos_of_ne_zero (fun h0 => Fin.elim0 (h0 ▸ i)))⟩ := by
  intro i j k l hij hjk hkl hik hjl
  have hN : 0 < N := Nat.pos_of_ne_zero (fun h0 => Fin.elim0 (h0 ▸ i))
  set r := s % N
  have hr : r < N := Nat.mod_lt s hN
  have hmod : ∀ x : ℕ, (x + s) % N = (x + r) % N := fun x => by
    dsimp only [r]; symm; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  let sh : Fin N → Fin N := fun x => ⟨(x.1 + r) % N, Nat.mod_lt _ hN⟩
  have hsh_eq : ∀ x : Fin N, (⟨(x.1 + s) % N, Nat.mod_lt _ hN⟩ : Fin N) = sh x := fun x =>
    Fin.ext (hmod x.1)
  rw [hsh_eq i, hsh_eq k] at hik
  rw [hsh_eq j, hsh_eq l] at hjl
  rw [hsh_eq i, hsh_eq j]
  by_cases hl : l.1 + r < N
  · exact h (sh i) (sh j) (sh k) (sh l)
      (by dsimp [sh]; rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)
      (by dsimp [sh]; rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)
      (by dsimp [sh]; rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)
      hik hjl
  · by_cases hk : k.1 + r < N
    · have hsl : (sh l).1 = l.1 + r - N := by
        dsimp [sh]; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have hsi : (sh i).1 = i.1 + r := Nat.mod_eq_of_lt (by omega)
      have hsj : (sh j).1 = j.1 + r := Nat.mod_eq_of_lt (by omega)
      have hsk : (sh k).1 = k.1 + r := Nat.mod_eq_of_lt (by omega)
      have hli := h (sh l) (sh i) (sh j) (sh k) (by omega) (by omega) (by omega) hjl.symm hik
      exact hli.symm.trans hjl.symm
    · by_cases hj : j.1 + r < N
      · -- `sh k < sh l < sh i < sh j`
        have hsk : (sh k).1 = k.1 + r - N := by
          dsimp [sh]; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have hsl : (sh l).1 = l.1 + r - N := by
          dsimp [sh]; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have hsi : (sh i).1 = i.1 + r := Nat.mod_eq_of_lt (by omega)
        have hsj : (sh j).1 = j.1 + r := Nat.mod_eq_of_lt (by omega)
        have := h (sh k) (sh l) (sh i) (sh j) (by omega) (by omega) (by omega) hik.symm hjl.symm
        exact hik.trans (this.trans hjl.symm)
      · by_cases hi : i.1 + r < N
        · -- `sh j < sh k < sh l < sh i`
          have hsj : (sh j).1 = j.1 + r - N := by
            dsimp [sh]; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          have hsk : (sh k).1 = k.1 + r - N := by
            dsimp [sh]; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          have hsl : (sh l).1 = l.1 + r - N := by
            dsimp [sh]; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          have hsi : (sh i).1 = i.1 + r := Nat.mod_eq_of_lt (by omega)
          have := h (sh j) (sh k) (sh l) (sh i) (by omega) (by omega) (by omega) hjl hik.symm
          exact (this.trans hik.symm).symm
        · -- All four wrap: `sh i < sh j < sh k < sh l`
          have hsi : (sh i).1 = i.1 + r - N := by
            dsimp [sh]; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          have hsj : (sh j).1 = j.1 + r - N := by
            dsimp [sh]; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          have hsk : (sh k).1 = k.1 + r - N := by
            dsimp [sh]; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          have hsl : (sh l).1 = l.1 + r - N := by
            dsimp [sh]; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          exact h (sh i) (sh j) (sh k) (sh l) (by omega) (by omega) (by omega) hik hjl

/-- Every connected orientable tree (`M.V = M.E + 1`) has a leaf dart (`M.σ d = d`). -/
private lemma exists_leaf_of_tree {D : Type*} [Fintype D] [DecidableEq D] (M : OriMap D)
    (hV : M.V = M.E + 1) : ∃ d : D, M.σ d = d := by
  classical
  by_contra hno
  push Not at hno
  have : Fintype (Quot (permStep M.σ)) := Fintype.ofFinite _
  -- Every `M.σ`-cycle has cardinality ≥ 2, so `2 * M.V ≤ |D| = 2 * M.E`, contradicting `M.V = M.E + 1`.
  have hfib : ∀ q : Quot (permStep M.σ),
      2 ≤ (Finset.univ.filter fun x : D => Quot.mk (permStep M.σ) x = q).card := by
    intro q
    induction q using Quot.ind with
    | _ x =>
      have hsub : ({x, M.σ x} : Finset D) ⊆
          Finset.univ.filter fun y : D => Quot.mk (permStep M.σ) y = Quot.mk (permStep M.σ) x := by
        intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, quot_permStep_eq_iff]
        rcases hy with rfl | rfl
        · exact Equiv.Perm.SameCycle.refl _ _
        · exact (sameCycle_step M.σ x).symm
      have := Finset.card_le_card hsub
      rw [Finset.card_pair (hno x).symm] at this
      exact this
  have hsum := Finset.card_eq_sum_card_fiberwise
    (f := fun x : D => Quot.mk (permStep M.σ) x) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)
  simp only [Finset.card_univ] at hsum
  have hge : 2 * Fintype.card (Quot (permStep M.σ)) ≤
      ∑ q : Quot (permStep M.σ),
        (Finset.univ.filter fun x : D => Quot.mk (permStep M.σ) x = q).card := by
    calc 2 * Fintype.card (Quot (permStep M.σ))
        = ∑ _q : Quot (permStep M.σ), 2 := by simp [Finset.sum_const, mul_comm]
      _ ≤ _ := Finset.sum_le_sum (fun q _ => hfib q)
  rw [← hsum, ← Nat.card_eq_fintype_card (α := Quot (permStep M.σ))] at hge
  have h2E := M.two_mul_E
  change 2 * M.V ≤ Fintype.card D at hge
  omega

/-- **Lemma B (Non-alternation around a 1-face tree):** Around the unique face cycle of a
connected 1-face orientable tree (`M.F = 1`, `M.V = M.E + 1`), no four indices `i < j < k < l`
alternate between two distinct vertices. -/
private theorem tree_vertices_nonAlternating :
    ∀ (e : ℕ) {D : Type} [Fintype D] [DecidableEq D] (M : OriMap D),
      M.E = e → (hconn : M.IsConnected) → M.F = 1 → M.V = M.E + 1 →
      ∀ (cyc : Fin (Fintype.card D) ≃ D),
        (∀ k : Fin (Fintype.card D),
          M.φ (cyc k) = cyc ⟨(k.1 + 1) % Fintype.card D,
            Nat.mod_lt _ (Fintype.card_pos_iff.mpr hconn.1)⟩) →
        ∀ i j k l : Fin (Fintype.card D), i.1 < j.1 → j.1 < k.1 → k.1 < l.1 →
          M.σ.SameCycle (cyc i) (cyc k) → M.σ.SameCycle (cyc j) (cyc l) →
          M.σ.SameCycle (cyc i) (cyc j) := by
  intro e
  induction e with
  | zero =>
    intro D _ _ M hE hconn _ _ _ _ i
    have h2 := M.two_mul_E
    omega
  | succ e ih =>
    intro D _ _ M hE hconn hF1 hV cyc hcyc
    have hN : Fintype.card D = 2 * (e + 1) := by have := M.two_mul_E; omega
    rcases Nat.eq_zero_or_pos e with rfl | he_pos
    · -- `E = 1`, so `|D| = 2`, impossible to have `i < j < k < l : Fin 2`!
      intro i j k l hij hjk hkl
      omega
    · -- `E ≥ 2`, so `|D| ≥ 4`. Pick a leaf dart `d` with `M.σ d = d`.
      obtain ⟨d, hσd⟩ := exists_leaf_of_tree M hV
      set d' := M.α d
      have hd_ne : d ≠ d' := (M.α_ne d).symm
      have hnl : ¬ M.σ.SameCycle d d' := by
        intro h
        obtain ⟨n, hn⟩ := sameCycle_nat h
        have hfix : ∀ m, M.σ^[m] d = d := fun m => by
          induction m with | zero => rfl | succ m ihm => rw [Function.iterate_succ_apply', ihm, hσd]
        rw [hfix] at hn
        exact hd_ne hn
      have hσd'_ne : M.σ d' ≠ d' := by
        intro hσd'
        have hiff : ∀ a b, Relation.EqvGen M.step a b → ((a = d ∨ a = d') ↔ (b = d ∨ b = d')) := by
          intro a b hab
          induction hab with
          | refl _ => exact Iff.rfl
          | symm _ _ _ ih => exact ih.symm
          | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
          | rel a b hst =>
            rcases hst with rfl | rfl
            · constructor
              · rintro (rfl | rfl); exact Or.inl hσd; exact Or.inr hσd'
              · rintro (h | h)
                · exact Or.inl (M.σ.injective (h.trans hσd.symm))
                · exact Or.inr (M.σ.injective (h.trans hσd'.symm))
            · constructor
              · rintro (rfl | rfl); exact Or.inr rfl; exact Or.inl (M.α_inv d)
              · rintro (h | h)
                · exact Or.inr (M.α.injective (h.trans (M.α_inv d).symm))
                · exact Or.inl (M.α.injective h)
        have hsub : (Finset.univ : Finset D) ⊆ {d, d'} := fun x _ => by
          simpa using (hiff d x (hconn.2 d x)).mp (Or.inl rfl)
        have hle := Finset.card_le_card hsub
        have h2le : ({d, d'} : Finset D).card ≤ 2 := Finset.card_le_two
        simp only [Finset.card_univ] at hle
        omega
      -- Contract `{d, d'}` to get `M' := M.contractEdge d`.
      have hcard_gt2 : 2 < Fintype.card D := by omega
      have hspec := OriMap.contractEdge_nonloop_spec hconn hnl hcard_gt2
      let M' := M.contractEdge d
      have hE' : M'.E = e := by have h1 : M'.E + 1 = M.E := hspec.2.2.1; omega
      have hF' : M'.F = 1 := hspec.2.2.2.1.trans hF1
      have hV' : M'.V = M'.E + 1 := by have h1 : M'.V + 1 = M.V := hspec.2.1; omega
      have hcard' : Fintype.card (M.DelDart d) = Fintype.card D - 2 := by
        have h1 := M.two_mul_E; have h2 := M'.two_mul_E; omega
      -- On `DelDart d`, `M'.σ.SameCycle a b ↔ M.σ.SameCycle a.1 b.1` because `d` is fixed by `M.σ`.
      have hσ'_iff : ∀ a b : M.DelDart d, M'.σ.SameCycle a b ↔ M.σ.SameCycle a.1 b.1 := by
        intro a b
        rw [hspec.2.2.2.2.2.1]
        have hnot_d : ∀ u : M.DelDart d, ¬ M.σ.SameCycle d u.1 := fun u hu => by
          obtain ⟨n, hn⟩ := sameCycle_nat hu
          have hfix : ∀ m, M.σ^[m] d = d := fun m => by
            induction m with | zero => rfl | succ m ihm => rw [Function.iterate_succ_apply', ihm, hσd]
          rw [hfix] at hn
          exact u.2.1 hn.symm
        simp [hnot_d a, hnot_d b]
      -- Base dart `t₀ := M.σ d' ∈ DelDart d`.
      have ht₀_ne_d : M.σ d' ≠ d := fun h => hd_ne (M.σ.injective (h.trans hσd.symm)).symm
      let t₀ : M.DelDart d := ⟨M.σ d', ht₀_ne_d, hσd'_ne⟩
      have hφ_d' : M.φ d' = d := by change M.σ (M.α (M.α d)) = d; rw [M.α_inv, hσd]
      have hφ_d : M.φ d = t₀.1 := rfl
      -- Construct `cyc₀ : Fin |D| ≃ D` starting at `t₀.1` and `cyc' : Fin (|D| - 2) ≃ DelDart d` starting at `t₀`!
      obtain ⟨cyc', hcyc'0, hcyc'⟩ := exists_singleCycleEquiv M'.φ hF' t₀
      -- Compare `M'.φ` with `M.φ`: for every `u ∈ DelDart d`, if `M.φ u.1 ≠ d'` then `(M'.φ u).1 = M.φ u.1`!
      have hφ'_step : ∀ u : M.DelDart d, M.φ u.1 ≠ d' → (M'.φ u).1 = M.φ u.1 := by
        intro u hu
        have hφ_eq : M'.φ = (M.dual.deleteEdge d).σ := OriMap.dual_φ (M.dual.deleteEdge d)
        rw [hφ_eq]
        change M.dual.delSigmaFull d u.1 = M.φ u.1
        unfold OriMap.delSigmaFull
        have hφ_symm_d : M.dual.σ.symm d = d' := M.φ.injective (by simpa [OriMap.dual] using hφ_d'.symm)
        set σ₁ := M.dual.σ * Equiv.swap d (M.dual.σ.symm d)
        have hσ₁_eq : σ₁ = M.φ * Equiv.swap d d' := by
          dsimp only [σ₁]; rw [hφ_symm_d]; rfl
        have hσ₁_u : σ₁ u.1 = M.φ u.1 := by
          rw [hσ₁_eq, Equiv.Perm.coe_mul, Function.comp_apply,
            Equiv.swap_apply_of_ne_of_ne u.2.1 u.2.2]
        have hu_ne_symm : u.1 ≠ σ₁.symm (M.dual.α d) := by
          intro h
          have := congrArg σ₁ h
          rw [hσ₁_u, Equiv.apply_symm_apply] at this
          exact hu this
        simp only [Equiv.Perm.coe_mul, Function.comp_apply]
        have hu_ne_d' : u.1 ≠ M.dual.α d := u.2.2
        rw [Equiv.swap_apply_of_ne_of_ne hu_ne_d' hu_ne_symm]
        exact hσ₁_u
      -- Build the shifted cyclic order `cyc₀` of `M.φ` starting at `t₀.1`!
      obtain ⟨cyc₀, hcyc₀0, hcyc₀⟩ := exists_singleCycleEquiv M.φ hF1 t₀.1
      -- Show `cyc₀ (|D| - 1) = d` and `cyc₀ (|D| - 2) = d'`!
      have hposD : 0 < Fintype.card D := by omega
      have hcyc₀_last : cyc₀ ⟨Fintype.card D - 1, by omega⟩ = d := by
        apply M.φ.injective
        rw [hcyc₀]
        have hmod : (Fintype.card D - 1 + 1) % Fintype.card D = 0 := by
          rw [Nat.sub_add_cancel hposD, Nat.mod_self]
        have heq : (⟨(Fintype.card D - 1 + 1) % Fintype.card D, Nat.mod_lt _ hposD⟩ :
            Fin (Fintype.card D)) = ⟨0, hposD⟩ := Fin.ext hmod
        rw [heq, hcyc₀0, hφ_d]
      have hcyc₀_penult : cyc₀ ⟨Fintype.card D - 2, by omega⟩ = d' := by
        apply M.φ.injective
        rw [hcyc₀, hφ_d']
        have hmod : (Fintype.card D - 2 + 1) % Fintype.card D = Fintype.card D - 1 := by
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        have heq : (⟨(Fintype.card D - 2 + 1) % Fintype.card D, Nat.mod_lt _ hposD⟩ :
            Fin (Fintype.card D)) = ⟨Fintype.card D - 1, by omega⟩ := Fin.ext hmod
        rw [heq, hcyc₀_last]
      -- Show `(cyc' r).1 = cyc₀ r` for all `r < Fintype.card D - 2`!
      have hagree : ∀ (r : ℕ) (hr : r < Fintype.card (M.DelDart d)),
          (cyc' ⟨r, hr⟩).1 = cyc₀ ⟨r, by omega⟩ := by
        intro r
        induction r with
        | zero =>
          intro hr
          rw [hcyc'0, hcyc₀0]
        | succ r ihr =>
          intro hr
          have hr1 : r < Fintype.card (M.DelDart d) := by omega
          have hstep' := hcyc' ⟨r, hr1⟩
          have hmod' : (r + 1) % Fintype.card (M.DelDart d) = r + 1 := Nat.mod_eq_of_lt hr
          have heq' : (⟨(r + 1) % Fintype.card (M.DelDart d), Nat.mod_lt _ (by omega)⟩ :
              Fin (Fintype.card (M.DelDart d))) = ⟨r + 1, hr⟩ := Fin.ext hmod'
          rw [heq'] at hstep'
          have hne_d' : M.φ (cyc' ⟨r, hr1⟩).1 ≠ d' := by
            rw [ihr hr1, hcyc₀]
            have hmod0 : (r + 1) % Fintype.card D = r + 1 := Nat.mod_eq_of_lt (by omega)
            have heq0 : (⟨(r + 1) % Fintype.card D, Nat.mod_lt _ hposD⟩ :
                Fin (Fintype.card D)) = ⟨r + 1, by omega⟩ := Fin.ext hmod0
            rw [heq0, ← hcyc₀_penult]
            intro h
            have := congrArg Fin.val (cyc₀.injective h)
            dsimp at this; omega
          have hstep0 := hcyc₀ ⟨r, by omega⟩
          have hmod0 : (r + 1) % Fintype.card D = r + 1 := Nat.mod_eq_of_lt (by omega)
          have heq0 : (⟨(r + 1) % Fintype.card D, Nat.mod_lt _ hposD⟩ :
              Fin (Fintype.card D)) = ⟨r + 1, by omega⟩ := Fin.ext hmod0
          rw [heq0] at hstep0
          rw [← congrArg Subtype.val hstep', hφ'_step _ hne_d', ihr hr1, hstep0]
      -- Prove non-alternation for `cyc₀`!
      have hna₀ : ∀ i j k l : Fin (Fintype.card D), i.1 < j.1 → j.1 < k.1 → k.1 < l.1 →
          Quot.mk (permStep M.σ) (cyc₀ i) = Quot.mk (permStep M.σ) (cyc₀ k) →
          Quot.mk (permStep M.σ) (cyc₀ j) = Quot.mk (permStep M.σ) (cyc₀ l) →
          Quot.mk (permStep M.σ) (cyc₀ i) = Quot.mk (permStep M.σ) (cyc₀ j) := by
        intro i j k l hij hjk hkl hik hjl
        rw [quot_permStep_eq_iff] at hik hjl ⊢
        -- First rule out `l = |D| - 1` (since `cyc₀ (|D| - 1) = d` is alone in its `M.σ`-cycle).
        have hl_ne_last : l.1 ≠ Fintype.card D - 1 := by
          intro hlast
          have hl_eq : l = ⟨Fintype.card D - 1, by omega⟩ := Fin.ext hlast
          rw [hl_eq, hcyc₀_last] at hjl
          obtain ⟨n, hn⟩ := sameCycle_nat hjl.symm
          have hfix : ∀ m, M.σ^[m] d = d := fun m => by
            induction m with | zero => rfl | succ m ihm => rw [Function.iterate_succ_apply', ihm, hσd]
          rw [hfix] at hn
          have hjd : j = ⟨Fintype.card D - 1, by omega⟩ := cyc₀.injective (hn.symm.trans hcyc₀_last.symm)
          have := congrArg Fin.val hjd; dsimp at this; omega
        by_cases hl_lt : l.1 < Fintype.card D - 2
        · let i' : Fin (Fintype.card (M.DelDart d)) := ⟨i.1, by omega⟩
          let j' : Fin (Fintype.card (M.DelDart d)) := ⟨j.1, by omega⟩
          let k' : Fin (Fintype.card (M.DelDart d)) := ⟨k.1, by omega⟩
          let l' : Fin (Fintype.card (M.DelDart d)) := ⟨l.1, by omega⟩
          have hih := ih M' hE' hspec.1 hF' hV' cyc' hcyc' i' j' k' l' hij hjk hkl
            ((hσ'_iff (cyc' i') (cyc' k')).mpr (by rw [hagree i.1 i'.2, hagree k.1 k'.2]; exact hik))
            ((hσ'_iff (cyc' j') (cyc' l')).mpr (by rw [hagree j.1 j'.2, hagree l.1 l'.2]; exact hjl))
          have hres := (hσ'_iff (cyc' i') (cyc' j')).mp hih
          rwa [hagree i.1 i'.2, hagree j.1 j'.2] at hres
        · have hl_lt_D : l.1 < Fintype.card D := l.2
          have hl_eq : l = ⟨Fintype.card D - 2, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hl_eq, hcyc₀_penult] at hjl
          have h0_l : M.σ.SameCycle (cyc₀ ⟨0, hposD⟩) d' := by
            rw [hcyc₀0]; exact (sameCycle_step M.σ d').symm
          have h0_j : M.σ.SameCycle (cyc₀ ⟨0, hposD⟩) (cyc₀ j) := h0_l.trans hjl.symm
          by_cases hi0 : i.1 = 0
          · have hi_eq : i = ⟨0, hposD⟩ := Fin.ext hi0
            rw [hi_eq]; exact h0_j
          · let z' : Fin (Fintype.card (M.DelDart d)) := ⟨0, by omega⟩
            let i' : Fin (Fintype.card (M.DelDart d)) := ⟨i.1, by omega⟩
            let j' : Fin (Fintype.card (M.DelDart d)) := ⟨j.1, by omega⟩
            let k' : Fin (Fintype.card (M.DelDart d)) := ⟨k.1, by omega⟩
            have hih := ih M' hE' hspec.1 hF' hV' cyc' hcyc' z' i' j' k'
              (by dsimp [z', i']; omega) hij hjk
              ((hσ'_iff (cyc' z') (cyc' j')).mpr (by rw [hagree 0 z'.2, hagree j.1 j'.2]; exact h0_j))
              ((hσ'_iff (cyc' i') (cyc' k')).mpr (by rw [hagree i.1 i'.2, hagree k.1 k'.2]; exact hik))
            have hres := (hσ'_iff (cyc' z') (cyc' i')).mp hih
            rw [hagree 0 z'.2, hagree i.1 i'.2] at hres
            exact hres.symm.trans h0_j
      -- Relate `cyc` to `cyc₀` by a cyclic shift `s`!
      set s := (cyc₀.symm (cyc ⟨0, hposD⟩)).1
      have hcyc_shift : ∀ r : Fin (Fintype.card D),
          cyc r = cyc₀ ⟨(r.1 + s) % Fintype.card D, Nat.mod_lt _ hposD⟩ := by
        intro r
        have h_ind : ∀ m (hm : m < Fintype.card D),
            cyc ⟨m, hm⟩ = cyc₀ ⟨(m + s) % Fintype.card D, Nat.mod_lt _ hposD⟩ := by
          intro m
          induction m with
          | zero =>
            intro hm
            have hmod : (0 + s) % Fintype.card D = s := by
              rw [Nat.zero_add, Nat.mod_eq_of_lt (cyc₀.symm _).2]
            have heq : (⟨(0 + s) % Fintype.card D, Nat.mod_lt _ hposD⟩ : Fin (Fintype.card D)) =
                cyc₀.symm (cyc ⟨0, hposD⟩) := Fin.ext hmod
            rw [heq, Equiv.apply_symm_apply]
          | succ m ihm =>
            intro hm
            have h1 := hcyc ⟨m, by omega⟩
            have hmod1 : (m + 1) % Fintype.card D = m + 1 := Nat.mod_eq_of_lt hm
            have heq1 : (⟨(m + 1) % Fintype.card D, Nat.mod_lt _ hposD⟩ : Fin (Fintype.card D)) =
                ⟨m + 1, hm⟩ := Fin.ext hmod1
            rw [heq1] at h1
            rw [← h1, ihm (by omega), hcyc₀]
            congr 1; apply Fin.ext
            show ((m + s) % Fintype.card D + 1) % Fintype.card D = (m + 1 + s) % Fintype.card D
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            congr 1; omega
        exact h_ind r.1 r.2
      intro i j k l hij hjk hkl hik hjl
      rw [← quot_permStep_eq_iff] at hik hjl ⊢
      rw [hcyc_shift i, hcyc_shift k] at hik
      rw [hcyc_shift j, hcyc_shift l] at hjl
      rw [hcyc_shift i, hcyc_shift j]
      exact nonAlternating_shift (fun x => Quot.mk (permStep M.σ) (cyc₀ x)) s hna₀
        i j k l hij hjk hkl hik hjl

end TreeNonAlternating

/-! ## Step 6: Consecutive-pair helper and main theorem `planar_hasMinor_grid` -/

section BookAssembly

/-- Consecutive pairs of a list: `[a₀, a₁, a₂, …] ↦ [(a₀, a₁), (a₁, a₂), …]`. -/
private def consecPairs : List ℕ → List (ℕ × ℕ)
  | [] => []
  | [_] => []
  | a :: b :: rest => (a, b) :: consecPairs (b :: rest)

private lemma consecPairs_spec {L : List ℕ} (hsorted : L.Pairwise (· < ·)) :
    (∀ e ∈ consecPairs L, e.1 ∈ L ∧ e.2 ∈ L ∧ e.1 < e.2 ∧
      ∀ x ∈ L, ¬ (e.1 < x ∧ x < e.2)) := by
  induction L with
  | nil => simp [consecPairs]
  | cons a rest ih =>
    cases rest with
    | nil => simp [consecPairs]
    | cons b tail =>
      simp only [List.pairwise_cons] at hsorted
      intro e he
      simp only [consecPairs, List.mem_cons] at he
      rcases he with rfl | he'
      · refine ⟨by simp, by simp, hsorted.1 b (by simp), fun x hx ⟨h1, h2⟩ => ?_⟩
        simp only [List.mem_cons] at hx
        rcases hx with rfl | rfl | hxtail
        · omega
        · omega
        · have hbx := hsorted.2.1 x hxtail
          omega
      · obtain ⟨h1, h2, hlt, hno⟩ := ih (List.pairwise_cons.mpr hsorted.2) e he'
        refine ⟨List.mem_cons_of_mem a h1, List.mem_cons_of_mem a h2, hlt, fun x hx ⟨hx1, hx2⟩ => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hxrest
        · have hae1 := hsorted.1 e.1 h1
          omega
        · exact hno x hxrest ⟨hx1, hx2⟩

/-- In a graph containing every pair of `consecPairs L` as an edge, any two vertices in `L`
are connected by a path inside `L`. -/
private lemma consecPairs_reachable {G : Graph} {L : List ℕ}
    (hsub : ∀ e ∈ consecPairs L, G.adj.Adj e.1 e.2) :
    ∀ a b : ℕ, (ha : a ∈ L) → (hb : b ∈ L) →
      (G.adj.induce {v : ℕ | v ∈ L}).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction L with
  | nil => intro _ _ ha; simp at ha
  | cons x rest ih =>
    cases rest with
    | nil =>
      intro a b ha hb
      simp only [List.mem_singleton] at ha hb
      subst ha; subst hb
      exact SimpleGraph.Reachable.refl _
    | cons y tail =>
      have hxy : G.adj.Adj x y := hsub (x, y) (by simp [consecPairs])
      have hlift : ∀ {u v : {w : ℕ // w ∈ y :: tail}},
          (G.adj.induce {w : ℕ | w ∈ y :: tail}).Walk u v →
          (G.adj.induce {w : ℕ | w ∈ x :: y :: tail}).Reachable
            ⟨u.1, List.mem_cons_of_mem x u.2⟩ ⟨v.1, List.mem_cons_of_mem x v.2⟩ := by
        intro u v w
        induction w with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons u' v' z' huv _ ihw =>
          have hadj : (G.adj.induce {w : ℕ | w ∈ x :: y :: tail}).Adj
              ⟨u'.1, List.mem_cons_of_mem x u'.2⟩ ⟨v'.1, List.mem_cons_of_mem x v'.2⟩ := huv
          exact SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable hadj) ihw
      have hrest : ∀ a b : ℕ, (ha : a ∈ y :: tail) → (hb : b ∈ y :: tail) →
          (G.adj.induce {v : ℕ | v ∈ x :: y :: tail}).Reachable
            ⟨a, List.mem_cons_of_mem x ha⟩ ⟨b, List.mem_cons_of_mem x hb⟩ := by
        intro a b ha hb
        obtain ⟨w⟩ := ih (fun e he => hsub e (by simp [consecPairs, he])) a b ha hb
        exact hlift w
      have hstep_xy : (G.adj.induce {v : ℕ | v ∈ x :: y :: tail}).Reachable
          ⟨x, by simp⟩ ⟨y, by simp⟩ :=
        SimpleGraph.Adj.reachable hxy
      intro a b ha hb
      rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
      · exact SimpleGraph.Reachable.refl _
      · exact hstep_xy.trans (hrest y b (by simp) hb')
      · exact (hrest a y ha' (by simp)).trans hstep_xy.symm
      · exact hrest a b ha' hb'

end BookAssembly

public section

/-- **Planar graphs are minors of `2h × 2h` grids (`[RST94, (1.3)–(1.4)]`):**
Every simple planar graph `H` on `h = H.n` vertices (embedded in a closed orientable combinatorial
map of Euler characteristic `2`) is a minor of the `2h × 2h` square grid `grid (2 * H.n) (2 * H.n)`. -/
theorem planar_hasMinor_grid {H : Graph} (hH : H.IsSimple) (hPlanar : H.EmbedsIn 2 True) :
    H.HasMinor (grid (2 * H.n) (2 * H.n)) := by
  classical
  -- Small cases `H.n = 0` and `H.n = 1`.
  by_cases hn0 : H.n = 0
  · obtain ⟨M_mod, hM_mod, _⟩ := exists_minorModel_of_branches (G := grid (2 * H.n) (2 * H.n))
      hH.1 (fun u : Fin H.n => absurd u.2 (by omega))
      (fun u => absurd u.2 (by omega)) (fun u => absurd u.2 (by omega))
      (fun u => absurd u.2 (by omega))
      (fun j => by have := hH.1 (H.edge j) (List.getElem_mem j.2); omega)
    exact ⟨M_mod, hM_mod⟩
  by_cases hn1 : H.n = 1
  · obtain ⟨M_mod, hM_mod, _⟩ := exists_minorModel_of_branches (G := grid (2 * H.n) (2 * H.n))
      hH.1 (fun _ : Fin H.n => [0])
      (fun _ v hv => by simp at hv; subst hv; simp [grid, hn1])
      (fun _ => {
        preconnected := by
          rintro ⟨a, ha⟩ ⟨b, hb⟩
          change a ∈ ([0] : List ℕ) at ha; change b ∈ ([0] : List ℕ) at hb
          simp at ha hb; subst ha; subst hb
          exact SimpleGraph.Reachable.refl _
        nonempty := ⟨⟨0, by simp⟩⟩ })
      (fun u v huv => absurd (Fin.ext (by have := u.2; have := v.2; omega)) huv)
      (fun j => by
        have hv := hH.1 (H.edge j) (List.getElem_mem j.2)
        have hnl := hH.2.1 (H.edge j) (List.getElem_mem j.2)
        omega)
    exact ⟨M_mod, hM_mod⟩
  -- Main case: `2 ≤ H.n`.
  have hn2 : 2 ≤ H.n := by omega
  obtain ⟨D₀, _, _, ⟨E₀⟩⟩ := oriEmbed_of_embedsIn hPlanar
  obtain ⟨D, _, _, E, hEV⟩ := exists_oriEmbed_exact_V hH.1 hn2 E₀
  have hV2 : 2 ≤ E.M.V := by omega
  obtain ⟨T, hT, hT_conn, hT_V, hT_F, hT_E, hT_card, hT_χ, hT_cov⟩ :=
    exists_spanningTree E.M E.hconn E.hχ hV2
  let MT := E.M.restrictSub T hT
  have hT_card_ge2 : 2 ≤ T.card := by omega
  obtain ⟨t₀⟩ := hT_conn.1
  obtain ⟨cyc_raw, _, hcyc_raw⟩ := exists_singleCycleEquiv MT.φ hT_F t₀
  let cyc : Fin T.card ≃ {x : D // x ∈ T} := (finCongr (Fintype.card_coe T).symm).trans cyc_raw
  have hcyc : ∀ k : Fin T.card,
      MT.φ (cyc k) = cyc ⟨(k.1 + 1) % T.card,
        Nat.mod_lt _ (Nat.pos_of_ne_zero (fun h0 => Fin.elim0 (h0 ▸ k)))⟩ := by
    intro k
    have h := hcyc_raw (finCongr (Fintype.card_coe T).symm k)
    simpa [cyc, Fintype.card_coe] using h
  let N := T.card
  have hN_ge2 : 2 ≤ N := hT_card_ge2
  -- For each `u : Fin H.n`, the sorted list of indices in `Fin N` whose dart lies at vertex `u`.
  let branchList : Fin H.n → List ℕ := fun u =>
    ((List.finRange N).filter (fun k : Fin N => decide (E.M.σ.SameCycle (cyc k).1 (E.vDart u)))).map Fin.val
  have hmem_branchList : ∀ (u : Fin H.n) (x : ℕ),
      x ∈ branchList u ↔ ∃ (hx : x < N), E.M.σ.SameCycle (cyc ⟨x, hx⟩).1 (E.vDart u) := by
    intro u x
    simp only [branchList, List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨y, hy⟩, hsc, rfl⟩; exact ⟨hy, hsc⟩
    · rintro ⟨hx, hsc⟩; exact ⟨⟨x, hx⟩, hsc, rfl⟩
  have hbranch_sorted : ∀ u : Fin H.n, (branchList u).Pairwise (· < ·) := by
    intro u
    have hfr : (List.finRange N).Pairwise (fun a b : Fin N => a.1 < b.1) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simpa using hij
    exact List.pairwise_map.mpr (hfr.filter _)
  have hbranch_nonempty : ∀ u : Fin H.n, ∃ x, x ∈ branchList u := by
    intro u
    obtain ⟨t, htT, htu⟩ := hT_cov (E.vDart u)
    let k := cyc.symm ⟨t, htT⟩
    refine ⟨k.1, (hmem_branchList u k.1).mpr ⟨k.2, ?_⟩⟩
    have : cyc ⟨k.1, k.2⟩ = ⟨t, htT⟩ := by simp [k]
    rw [this]; exact htu.symm
  -- Upper chords `Eup`: consecutive pairs in each `branchList u`.
  let Eup : List (ℕ × ℕ) := (List.finRange H.n).flatMap (fun u => consecPairs (branchList u))
  -- Lower chords `Elo`: cycle edges `(k, k + 1)` and `(0, N - 1)` plus non-tree `H`-edge chords.
  let cycEdges : List (ℕ × ℕ) :=
    (0, N - 1) :: (List.range (N - 1)).map (fun k => (k, k + 1))
  let extChords : List (ℕ × ℕ) :=
    ((List.finRange H.m).filter (fun j => decide (E.eDart j ∉ T))).map (fun j =>
      let p₁ := (cyc.symm (afterT E.M T hT_cov (E.eDart j))).1
      let p₂ := (cyc.symm (afterT E.M T hT_cov (E.M.α (E.eDart j)))).1
      (min p₁ p₂, max p₁ p₂))
  let Elo : List (ℕ × ℕ) := cycEdges ++ extChords
  -- Verify `IsNonCrossing N Eup` using Lemma B (`tree_vertices_nonAlternating`)!
  have hEup_nc : IsNonCrossing N Eup := by
    refine ⟨?_, ?_⟩
    · intro e he
      simp only [Eup, List.mem_flatMap, List.mem_finRange, true_and] at he
      obtain ⟨u, hu⟩ := he
      obtain ⟨_, h2, hlt, _⟩ := consecPairs_spec (hbranch_sorted u) e hu
      obtain ⟨h2lt, _⟩ := (hmem_branchList u e.2).mp h2
      exact ⟨hlt, h2lt⟩
    · intro e₁ he₁ e₂ he₂ ⟨h12, h21, h12'⟩
      simp only [Eup, List.mem_flatMap, List.mem_finRange, true_and] at he₁ he₂
      obtain ⟨u₁, hu₁⟩ := he₁
      obtain ⟨u₂, hu₂⟩ := he₂
      obtain ⟨h1a, h1b, _, h1no⟩ := consecPairs_spec (hbranch_sorted u₁) e₁ hu₁
      obtain ⟨h2a, h2b, _, _⟩ := consecPairs_spec (hbranch_sorted u₂) e₂ hu₂
      by_cases hu : u₁ = u₂
      · subst hu
        exact h1no e₂.1 h2a ⟨h12, h21⟩
      · obtain ⟨he1a, hsc1a⟩ := (hmem_branchList u₁ e₁.1).mp h1a
        obtain ⟨he1b, hsc1b⟩ := (hmem_branchList u₁ e₁.2).mp h1b
        obtain ⟨he2a, hsc2a⟩ := (hmem_branchList u₂ e₂.1).mp h2a
        obtain ⟨he2b, hsc2b⟩ := (hmem_branchList u₂ e₂.2).mp h2b
        have hMT_V : MT.V = MT.E + 1 := by
          have h1 : MT.V = E.M.V := hT_V
          have h2 : MT.E + 1 = E.M.V := hT_E
          omega
        have hcardT : Fintype.card {x : D // x ∈ T} = N := Fintype.card_coe T
        have hna := tree_vertices_nonAlternating MT.E MT rfl hT_conn hT_F hMT_V cyc_raw hcyc_raw
          ⟨e₁.1, by omega⟩ ⟨e₂.1, by omega⟩ ⟨e₁.2, by omega⟩ ⟨e₂.2, by omega⟩ h12 h21 h12'
          ((OriMap.restrictPerm_sameCycle_iff E.M.σ T _ _).mpr (by
            have h1 : (cyc_raw ⟨e₁.1, by omega⟩).1 = (cyc ⟨e₁.1, he1a⟩).1 := rfl
            have h2 : (cyc_raw ⟨e₁.2, by omega⟩).1 = (cyc ⟨e₁.2, he1b⟩).1 := rfl
            rw [h1, h2]; exact hsc1a.trans hsc1b.symm))
          ((OriMap.restrictPerm_sameCycle_iff E.M.σ T _ _).mpr (by
            have h1 : (cyc_raw ⟨e₂.1, by omega⟩).1 = (cyc ⟨e₂.1, he2a⟩).1 := rfl
            have h2 : (cyc_raw ⟨e₂.2, by omega⟩).1 = (cyc ⟨e₂.2, he2b⟩).1 := rfl
            rw [h1, h2]; exact hsc2a.trans hsc2b.symm))
        have hsc12 := (OriMap.restrictPerm_sameCycle_iff E.M.σ T _ _).mp hna
        have h1 : (cyc_raw ⟨e₁.1, by omega⟩).1 = (cyc ⟨e₁.1, he1a⟩).1 := rfl
        have h2 : (cyc_raw ⟨e₂.1, by omega⟩).1 = (cyc ⟨e₂.1, he2a⟩).1 := rfl
        rw [h1, h2] at hsc12
        exact hu (E.vDart_inj u₁ u₂ ((hsc1a.symm.trans hsc12).trans hsc2a))
  -- Helper: every `H`-edge is a non-loop in `E.M` because `H` is simple.
  have heDart_nonloop : ∀ j : Fin H.m, ¬ E.M.σ.SameCycle (E.eDart j) (E.M.α (E.eDart j)) := by
    intro j hsc
    have hval := hH.1 (H.edge j) (List.getElem_mem j.2)
    have hnl := hH.2.1 (H.edge j) (List.getElem_mem j.2)
    have h1 := E.eDart_src j hval.1
    have h2 := E.eDart_dst j hval.2
    have heq := E.vDart_inj ⟨(H.edge j).1, hval.1⟩ ⟨(H.edge j).2, hval.2⟩ ((h1.symm.trans hsc).trans h2)
    exact hnl (congrArg Fin.val heq)
  -- Verify `IsNonCrossing N Elo` using Lemma A (`exterior_chords_nonCrossing`)!
  have hElo_nc : IsNonCrossing N Elo := by
    have hbounds : ∀ e ∈ Elo, e.1 < e.2 ∧ e.2 < N := by
      intro e he
      simp only [Elo, List.mem_append] at he
      rcases he with hc | hx
      · simp only [cycEdges, List.mem_cons, List.mem_map, List.mem_range] at hc
        rcases hc with rfl | ⟨k, hk, rfl⟩ <;> omega
      · simp only [extChords, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
          decide_eq_true_eq] at hx
        obtain ⟨j, _, rfl⟩ := hx
        set p₁ := cyc.symm (afterT E.M T hT_cov (E.eDart j))
        set p₂ := cyc.symm (afterT E.M T hT_cov (E.M.α (E.eDart j)))
        have hne : p₁.1 ≠ p₂.1 := fun h => by
          have heq : afterT E.M T hT_cov (E.eDart j) = afterT E.M T hT_cov (E.M.α (E.eDart j)) :=
            cyc.symm.injective (Fin.ext h)
          exact heDart_nonloop j ((afterT_sameCycle E.M T hT_cov _).trans
            (heq ▸ (afterT_sameCycle E.M T hT_cov _).symm))
        dsimp only
        refine ⟨?_, ?_⟩
        · rcases lt_or_gt_of_ne hne with h | h
          · rw [min_eq_left h.le, max_eq_right h.le]; exact h
          · rw [min_eq_right h.le, max_eq_left h.le]; exact h
        · exact max_lt p₁.2 p₂.2
    refine ⟨hbounds, fun e₁ he₁ e₂ he₂ ⟨h12, h21, h12'⟩ => ?_⟩
    have hb₁ := hbounds e₁ he₁
    have hb₂ := hbounds e₂ he₂
    simp only [Elo, List.mem_append] at he₁ he₂
    have hnot_cyc : ∀ e ∈ cycEdges, ∀ f ∈ Elo,
        ¬ (e.1 < f.1 ∧ f.1 < e.2 ∧ e.2 < f.2) ∧ ¬ (f.1 < e.1 ∧ e.1 < f.2 ∧ f.2 < e.2) := by
      intro e he f hf
      have hbf := hbounds f hf
      simp only [cycEdges, List.mem_cons, List.mem_map, List.mem_range] at he
      rcases he with rfl | ⟨k, hk, rfl⟩ <;> constructor <;> omega
    rcases he₁ with hc₁ | hx₁
    · exact (hnot_cyc e₁ hc₁ e₂ (by simp [Elo, he₂])).1 ⟨h12, h21, h12'⟩
    · rcases he₂ with hc₂ | hx₂
      · exact (hnot_cyc e₂ hc₂ e₁ (by simp [Elo, hx₁])).2 ⟨h12, h21, h12'⟩
      · simp only [extChords, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
          decide_eq_true_eq] at hx₁ hx₂
        obtain ⟨j₁, hj₁, rfl⟩ := hx₁
        obtain ⟨j₂, hj₂, rfl⟩ := hx₂
        exact exterior_chords_nonCrossing E.M E.hconn E.hχ hT hT_conn hT_card_ge2 hT_cov
          cyc hcyc hj₁ hj₂ (heDart_nonloop j₁) (heDart_nonloop j₂) ⟨h12, h21, h12'⟩
  -- Build the minor model of `H` in `bookGraph N Eup Elo`!
  let B := bookGraph N Eup Elo
  have hB_adj : ∀ a b : ℕ, (a, b) ∈ Eup ∨ (a, b) ∈ Elo → B.adj.Adj a b := by
    intro a b hab
    have hlt : a < b ∧ b < N := by
      rcases hab with h | h
      · exact hEup_nc.1 (a, b) h
      · exact hElo_nc.1 (a, b) h
    exact ⟨by omega, (a, b), List.mem_append.mpr hab, Or.inl ⟨rfl, rfl⟩⟩
  have hH_minor_B : H.HasMinor B := by
    obtain ⟨M_mod, hM_mod, _⟩ := exists_minorModel_of_branches (G := B) hH.1 branchList
      (fun u v hv => ((hmem_branchList u v).mp hv).1)
      (fun u => by
        obtain ⟨v₀, hv₀⟩ := hbranch_nonempty u
        refine { preconnected := ?_, nonempty := ⟨⟨v₀, hv₀⟩⟩ }
        rintro ⟨a, ha⟩ ⟨b, hb⟩
        exact consecPairs_reachable (fun e he =>
          hB_adj e.1 e.2 (Or.inl (by
            simp only [Eup, List.mem_flatMap, List.mem_finRange, true_and]
            exact ⟨u, he⟩))) a b ha hb)
      (fun u v huv => by
        refine Set.disjoint_left.mpr fun x hxu hxv => ?_
        obtain ⟨hxN, hscu⟩ := (hmem_branchList u x).mp hxu
        obtain ⟨_, hscv⟩ := (hmem_branchList v x).mp hxv
        exact huv (E.vDart_inj u v (hscu.symm.trans hscv)))
      (fun j => by
        have hval := hH.1 (H.edge j) (List.getElem_mem j.2)
        refine ⟨hval.1, hval.2, ?_⟩
        by_cases hjT : E.eDart j ∈ T
        · -- Tree edge: `k := cyc.symm (eDart j)` and `k + 1 mod N` realize the edge via `cycEdges`!
          let k := cyc.symm ⟨E.eDart j, hjT⟩
          let k' : Fin N := ⟨(k.1 + 1) % N, Nat.mod_lt _ (by omega)⟩
          have hk_val : cyc k = ⟨E.eDart j, hjT⟩ := by simp [k]
          have hk'_val : cyc k' = MT.φ ⟨E.eDart j, hjT⟩ := by rw [← hk_val, hcyc k]
          have hmem1 : k.1 ∈ branchList ⟨(H.edge j).1, hval.1⟩ :=
            (hmem_branchList _ _).mpr ⟨k.2, by rw [hk_val]; exact E.eDart_src j hval.1⟩
          have hmem2 : k'.1 ∈ branchList ⟨(H.edge j).2, hval.2⟩ := by
            refine (hmem_branchList _ _).mpr ⟨k'.2, ?_⟩
            rw [hk'_val]
            have h1 : E.M.σ.SameCycle (MT.φ ⟨E.eDart j, hjT⟩).1 (E.M.α (E.eDart j)) := by
              have hsc := (OriMap.restrictPerm_sameCycle_iff E.M.σ T (MT.α ⟨E.eDart j, hjT⟩)
                (MT.φ ⟨E.eDart j, hjT⟩)).mp (sameCycle_step MT.σ (MT.α ⟨E.eDart j, hjT⟩))
              exact hsc.symm
            exact h1.trans (E.eDart_dst j hval.2)
          refine ⟨k.1, hmem1, k'.1, hmem2, ?_⟩
          by_cases hlast : k.1 + 1 < N
          · have hk'eq : k'.1 = k.1 + 1 := Nat.mod_eq_of_lt hlast
            rw [hk'eq]
            exact hB_adj k.1 (k.1 + 1) (Or.inr (by
              simp only [Elo, cycEdges, List.mem_append, List.mem_cons, List.mem_map, List.mem_range]
              exact Or.inl (Or.inr ⟨k.1, by omega, rfl⟩)))
          · have hkeq : k.1 = N - 1 := by omega
            have hk'eq : k'.1 = 0 := by
              show (k.1 + 1) % N = 0
              rw [hkeq, Nat.sub_add_cancel (by omega), Nat.mod_self]
            rw [hkeq, hk'eq]
            exact (hB_adj 0 (N - 1) (Or.inr
              (List.mem_append_left extChords List.mem_cons_self))).symm
        · -- Non-tree edge: realized by `extChords`!
          let p₁ := cyc.symm (afterT E.M T hT_cov (E.eDart j))
          let p₂ := cyc.symm (afterT E.M T hT_cov (E.M.α (E.eDart j)))
          have hmem1 : p₁.1 ∈ branchList ⟨(H.edge j).1, hval.1⟩ := by
            refine (hmem_branchList _ _).mpr ⟨p₁.2, ?_⟩
            have : cyc ⟨p₁.1, p₁.2⟩ = afterT E.M T hT_cov (E.eDart j) := by simp [p₁]
            rw [this]
            exact (afterT_sameCycle E.M T hT_cov (E.eDart j)).symm.trans (E.eDart_src j hval.1)
          have hmem2 : p₂.1 ∈ branchList ⟨(H.edge j).2, hval.2⟩ := by
            refine (hmem_branchList _ _).mpr ⟨p₂.2, ?_⟩
            have : cyc ⟨p₂.1, p₂.2⟩ = afterT E.M T hT_cov (E.M.α (E.eDart j)) := by simp [p₂]
            rw [this]
            exact (afterT_sameCycle E.M T hT_cov (E.M.α (E.eDart j))).symm.trans (E.eDart_dst j hval.2)
          have hex : (min p₁.1 p₂.1, max p₁.1 p₂.1) ∈ Elo := by
            simp only [Elo, extChords, List.mem_append, List.mem_map, List.mem_filter,
              List.mem_finRange, true_and, decide_eq_true_eq]
            exact Or.inr ⟨j, hjT, rfl⟩
          have hadj := hB_adj _ _ (Or.inr hex)
          refine ⟨p₁.1, hmem1, p₂.1, hmem2, ?_⟩
          rcases le_total p₁.1 p₂.1 with h | h
          · rwa [min_eq_left h, max_eq_right h] at hadj
          · exact (by rwa [min_eq_right h, max_eq_left h] at hadj : B.adj.Adj p₂.1 p₁.1).symm)
    exact ⟨M_mod, hM_mod⟩
  have hB_valid : B.IsValid := by
    intro e he
    simp only [B, bookGraph, List.mem_append] at he
    change e.1 < N ∧ e.2 < N
    rcases he with h | h
    · have := hEup_nc.1 e h; omega
    · have := hElo_nc.1 e h; omega
  have hB_minor_gridN : B.HasMinor (grid N N) := bookGraph_hasMinor_grid hEup_nc hElo_nc
  have hN_le : N ≤ 2 * H.n := by dsimp [N]; omega
  have hgridN_minor_grid2h : (grid N N).HasMinor (grid (2 * H.n) (2 * H.n)) :=
    grid_hasMinor_of_le hN_le hN_le
  exact Graph.HasMinor.trans hH.1 hH_minor_B
    (Graph.HasMinor.trans hB_valid hB_minor_gridN hgridN_minor_grid2h)

end

end MinorDecomp
