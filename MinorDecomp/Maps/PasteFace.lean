module

public import MinorDecomp.Maps.Faces
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Sum
import MinorDecomp.Wram.FastArithHook

/-!
# Pasting a map into a face

This file defines `Map.pasteFace M₁ M₂ x₁ x₂`, which glues two closed maps `M₁` and `M₂` along
the face of `x₁` in `M₁` and the face of `x₂` in `M₂` when both faces have the same length `L`
and the face of `x₂` in `M₂` has a simple boundary (`Map.IsSimpleFace M₂ x₂`: no bridge edges and
`L` distinct vertices around the boundary). This is how a filled disk (a map of the sphere) is
pasted into an opening of another surface map.

We prove:
- `pasteFace_isClosed`: the glued map is closed.
- `eulerChar_pasteFace`: `(M₁.pasteFace M₂ x₁ x₂ hM₁ hM₂ hL hS₂).eulerChar = M₁.eulerChar + M₂.eulerChar - 2`
  (`V' = V₁ + V₂ - L`, `E' = E₁ + E₂ - L`, `F' = F₁ + F₂ - 2`).
- `isOrientable_pasteFace_iff`: the glued map is orientable if and only if both `M₁` and `M₂` are
  orientable.
- Untouched faces of `M₁` (and `M₂`) keep their exact `faceStep` and `faceLength`.
-/

namespace MinorDecomp

public section

namespace Map

/-- The face of `x` has a simple cycle boundary: no edge has both sides in the face (no bridge
edges), and its `faceLength x` corners lie at pairwise distinct vertices. -/
@[expose] def IsSimpleFace (M : Map) (x : Fin M.F) : Prop :=
  (∀ z : Fin M.F, M.SameFace x z → ¬ M.SameFace x (M.t2 z)) ∧
  ∀ i j : Fin (M.faceLength x),
    M.SameVertex (M.faceStep^[i.1] x) (M.faceStep^[j.1] x) → i = j

section PasteFaceHelpers

/-- Bijection between the flags of a face of `M` and `Fin (M.faceLength x) × Bool`:
`(i, false)` corresponds to `M.faceStep^[i] x`, and `(i, true)` to `M.t0 (M.faceStep^[i] x)`. -/
noncomputable def faceFlagsEquiv {M : Map} (hM : M.IsClosed) (x : Fin M.F) :
    Fin (M.faceLength x) × Bool ≃ { z : Fin M.F // M.SameFace x z } := by
  let f : Fin (M.faceLength x) × Bool → { z : Fin M.F // M.SameFace x z } := fun p =>
    match p.2 with
    | false => ⟨M.faceStep^[p.1.1] x, M.sameFace_faceStep_iterate x p.1.1⟩
    | true => ⟨M.t0 (M.faceStep^[p.1.1] x), (M.sameFace_faceStep_iterate x p.1.1).trans (M.sameFace_t0 _)⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨i, b₁⟩ ⟨j, b₂⟩ heq
    have hval : (f (i, b₁)).1 = (f (j, b₂)).1 := congrArg Subtype.val heq
    cases b₁ <;> cases b₂ <;> dsimp only [f] at hval
    · have hij := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod i.2 j.2).mp hval
      exact Prod.ext (Fin.ext hij) rfl
    · exfalso
      have h1 : M.SameFaceOrbit (M.t0 x) (M.t0 (M.faceStep^[j.1] x)) :=
        hM.sameFaceOrbit_t0_iff.mpr (by rw [hM.t0_t0]; exact ⟨j.1, rfl⟩)
      rw [← hval] at h1
      exact hM.sameFaceOrbit_disjoint_t0 x _ ⟨⟨i.1, rfl⟩, h1⟩
    · exfalso
      have h1 : M.SameFaceOrbit (M.t0 x) (M.t0 (M.faceStep^[i.1] x)) :=
        hM.sameFaceOrbit_t0_iff.mpr (by rw [hM.t0_t0]; exact ⟨i.1, rfl⟩)
      rw [hval] at h1
      exact hM.sameFaceOrbit_disjoint_t0 x _ ⟨⟨j.1, rfl⟩, h1⟩
    · have hij := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod i.2 j.2).mp (hM.t0_injective hval)
      exact Prod.ext (Fin.ext hij) rfl
  · rintro ⟨z, hz⟩
    rcases hM.sameFace_iff_orbits.mp hz with ho1 | ho2
    · obtain ⟨j, hj, rfl⟩ := hM.exists_lt_faceLength_of_sameFaceOrbit ho1
      exact ⟨(⟨j, hj⟩, false), Subtype.ext rfl⟩
    · have ho1 : M.SameFaceOrbit x (M.t0 z) := hM.sameFaceOrbit_t0_iff.mp ho2
      obtain ⟨j, hj, hjeq⟩ := hM.exists_lt_faceLength_of_sameFaceOrbit ho1
      exact ⟨(⟨j, hj⟩, true), Subtype.ext (by dsimp only [f]; rw [hjeq, hM.t0_t0])⟩

private theorem card_faceFlags {M : Map} (hM : M.IsClosed) (x : Fin M.F) :
    Nat.card { z : Fin M.F // M.SameFace x z } = 2 * M.faceLength x := by
  rw [← Nat.card_congr (faceFlagsEquiv hM x), Nat.card_prod, Nat.card_fin,
      Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
  omega

private theorem card_nonFaceFlags {M : Map} (hM : M.IsClosed) (x : Fin M.F) :
    Nat.card { z : Fin M.F // ¬ M.SameFace x z } + 2 * M.faceLength x = M.F := by
  classical
  have e : { z : Fin M.F // M.SameFace x z } ⊕ { z : Fin M.F // ¬ M.SameFace x z } ≃ Fin M.F :=
    Equiv.sumCompl (M.SameFace x)
  have hc := Nat.card_congr e
  rw [card_sum_eq, card_faceFlags hM x, Nat.card_fin] at hc
  omega

theorem faceFlagsEquiv_apply_false {M : Map} (hM : M.IsClosed) (x : Fin M.F)
    (i : Fin (M.faceLength x)) :
    (faceFlagsEquiv hM x (i, false)).1 = M.faceStep^[i.1] x := by rfl

theorem faceFlagsEquiv_apply_true {M : Map} (hM : M.IsClosed) (x : Fin M.F)
    (i : Fin (M.faceLength x)) :
    (faceFlagsEquiv hM x (i, true)).1 = M.t0 (M.faceStep^[i.1] x) := by rfl

/-- Bijection between the flags of two faces of the same length `L`, commuting with `τ₀` and `τ₁`. -/
noncomputable def faceBij {M₁ M₂ : Map} (h1 : M₁.IsClosed) (h2 : M₂.IsClosed)
    (x₁ : Fin M₁.F) (x₂ : Fin M₂.F) (hL : M₁.faceLength x₁ = M₂.faceLength x₂) :
    { z : Fin M₁.F // M₁.SameFace x₁ z } ≃ { z : Fin M₂.F // M₂.SameFace x₂ z } :=
  (faceFlagsEquiv h1 x₁).symm.trans
    ((Equiv.prodCongr (finCongr hL) (Equiv.refl Bool)).trans (faceFlagsEquiv h2 x₂))

theorem faceBij_apply_equiv {M₁ M₂ : Map} (h1 : M₁.IsClosed) (h2 : M₂.IsClosed)
    (x₁ : Fin M₁.F) (x₂ : Fin M₂.F) (hL : M₁.faceLength x₁ = M₂.faceLength x₂)
    (i : Fin (M₁.faceLength x₁)) (b : Bool) :
    faceBij h1 h2 x₁ x₂ hL (faceFlagsEquiv h1 x₁ (i, b)) =
      faceFlagsEquiv h2 x₂ (finCongr hL i, b) := by
  simp [faceBij]

theorem faceBij_apply_false {M₁ M₂ : Map} (h1 : M₁.IsClosed) (h2 : M₂.IsClosed)
    (x₁ : Fin M₁.F) (x₂ : Fin M₂.F) (hL : M₁.faceLength x₁ = M₂.faceLength x₂)
    (i : Fin (M₁.faceLength x₁)) :
    (faceBij h1 h2 x₁ x₂ hL ⟨M₁.faceStep^[i.1] x₁, M₁.sameFace_faceStep_iterate x₁ i.1⟩).1 =
      M₂.faceStep^[i.1] x₂ :=
  congrArg Subtype.val (faceBij_apply_equiv h1 h2 x₁ x₂ hL i false)

theorem faceBij_apply_true {M₁ M₂ : Map} (h1 : M₁.IsClosed) (h2 : M₂.IsClosed)
    (x₁ : Fin M₁.F) (x₂ : Fin M₂.F) (hL : M₁.faceLength x₁ = M₂.faceLength x₂)
    (i : Fin (M₁.faceLength x₁)) :
    (faceBij h1 h2 x₁ x₂ hL ⟨M₁.t0 (M₁.faceStep^[i.1] x₁),
      (M₁.sameFace_faceStep_iterate x₁ i.1).trans (M₁.sameFace_t0 _)⟩).1 =
      M₂.t0 (M₂.faceStep^[i.1] x₂) :=
  congrArg Subtype.val (faceBij_apply_equiv h1 h2 x₁ x₂ hL i true)

private theorem faceBij_t0 {M₁ M₂ : Map} (h1 : M₁.IsClosed) (h2 : M₂.IsClosed)
    (x₁ : Fin M₁.F) (x₂ : Fin M₂.F) (hL : M₁.faceLength x₁ = M₂.faceLength x₂)
    (w : { z : Fin M₁.F // M₁.SameFace x₁ z }) :
    (faceBij h1 h2 x₁ x₂ hL ⟨M₁.t0 w.1, w.2.trans (M₁.sameFace_t0 w.1)⟩).1 =
      M₂.t0 (faceBij h1 h2 x₁ x₂ hL w).1 := by
  obtain ⟨⟨i, b⟩, rfl⟩ := (faceFlagsEquiv h1 x₁).surjective w
  rw [faceBij_apply_equiv]
  cases b
  · exact faceBij_apply_true h1 h2 x₁ x₂ hL i
  · have hEq : (⟨M₁.t0 ((faceFlagsEquiv h1 x₁) (i, true)).1,
        ((faceFlagsEquiv h1 x₁) (i, true)).2.trans (M₁.sameFace_t0 _)⟩ :
        { z : Fin M₁.F // M₁.SameFace x₁ z }) =
        ⟨M₁.faceStep^[i.1] x₁, M₁.sameFace_faceStep_iterate x₁ i.1⟩ :=
      Subtype.ext (h1.t0_t0 _)
    rw [hEq, faceBij_apply_false h1 h2 x₁ x₂ hL i]
    exact (h2.t0_t0 _).symm

private theorem faceBij_t1 {M₁ M₂ : Map} (h1 : M₁.IsClosed) (h2 : M₂.IsClosed)
    (x₁ : Fin M₁.F) (x₂ : Fin M₂.F) (hL : M₁.faceLength x₁ = M₂.faceLength x₂)
    (w : { z : Fin M₁.F // M₁.SameFace x₁ z }) :
    (faceBij h1 h2 x₁ x₂ hL ⟨M₁.t1 w.1, w.2.trans (M₁.sameFace_t1 w.1)⟩).1 =
      M₂.t1 (faceBij h1 h2 x₁ x₂ hL w).1 := by
  let L := M₁.faceLength x₁
  have hLpos : 0 < L := h1.faceLength_pos x₁
  obtain ⟨⟨i, b⟩, rfl⟩ := (faceFlagsEquiv h1 x₁).surjective w
  rw [faceBij_apply_equiv]
  cases b
  · let j : Fin L := ⟨if i.1 = 0 then L - 1 else i.1 - 1, by
      split_ifs <;> omega⟩
    have hstep1 : M₁.t1 (M₁.faceStep^[i.1] x₁) = M₁.t0 (M₁.faceStep^[j.1] x₁) := by
      have hsucc : M₁.faceStep^[j.1 + 1] x₁ = M₁.faceStep^[i.1] x₁ := by
        dsimp only [j]
        split_ifs with hi0
        · rw [show L - 1 + 1 = L by omega, hi0]; exact M₁.faceStep_iterate_faceLength x₁
        · rw [show i.1 - 1 + 1 = i.1 by omega]
      rw [← hsucc, Function.iterate_succ_apply']
      exact h1.t1_t1 _
    have hstep2 : M₂.t1 (M₂.faceStep^[i.1] x₂) = M₂.t0 (M₂.faceStep^[j.1] x₂) := by
      have hsucc : M₂.faceStep^[j.1 + 1] x₂ = M₂.faceStep^[i.1] x₂ := by
        dsimp only [j]
        split_ifs with hi0
        · rw [show L - 1 + 1 = M₂.faceLength x₂ by omega, hi0]; exact M₂.faceStep_iterate_faceLength x₂
        · rw [show i.1 - 1 + 1 = i.1 by omega]
      rw [← hsucc, Function.iterate_succ_apply']
      exact h2.t1_t1 _
    have hEq : (⟨M₁.t1 ((faceFlagsEquiv h1 x₁) (i, false)).1,
        ((faceFlagsEquiv h1 x₁) (i, false)).2.trans (M₁.sameFace_t1 _)⟩ :
        { z : Fin M₁.F // M₁.SameFace x₁ z }) =
        ⟨M₁.t0 (M₁.faceStep^[j.1] x₁), (M₁.sameFace_faceStep_iterate x₁ j.1).trans (M₁.sameFace_t0 _)⟩ :=
      Subtype.ext hstep1
    rw [hEq, faceBij_apply_true h1 h2 x₁ x₂ hL j]
    exact hstep2.symm
  · let j : Fin L := ⟨(i.1 + 1) % L, Nat.mod_lt _ hLpos⟩
    have hstep1 : M₁.t1 (M₁.t0 (M₁.faceStep^[i.1] x₁)) = M₁.faceStep^[j.1] x₁ := by
      rw [show M₁.t1 (M₁.t0 (M₁.faceStep^[i.1] x₁)) = M₁.faceStep^[i.1 + 1] x₁ from
        (Function.iterate_succ_apply' M₁.faceStep i.1 x₁).symm]
      exact (M₁.faceStep_iterate_mod_faceLength x₁ (i.1 + 1)).symm
    have hstep2 : M₂.t1 (M₂.t0 (M₂.faceStep^[i.1] x₂)) = M₂.faceStep^[j.1] x₂ := by
      rw [show M₂.t1 (M₂.t0 (M₂.faceStep^[i.1] x₂)) = M₂.faceStep^[i.1 + 1] x₂ from
        (Function.iterate_succ_apply' M₂.faceStep i.1 x₂).symm]
      change M₂.faceStep^[i.1 + 1] x₂ = M₂.faceStep^[(i.1 + 1) % L] x₂
      have hL' : L = M₂.faceLength x₂ := hL
      rw [hL']
      exact (M₂.faceStep_iterate_mod_faceLength x₂ (i.1 + 1)).symm
    have hEq : (⟨M₁.t1 ((faceFlagsEquiv h1 x₁) (i, true)).1,
        ((faceFlagsEquiv h1 x₁) (i, true)).2.trans (M₁.sameFace_t1 _)⟩ :
        { z : Fin M₁.F // M₁.SameFace x₁ z }) =
        ⟨M₁.faceStep^[j.1] x₁, M₁.sameFace_faceStep_iterate x₁ j.1⟩ :=
      Subtype.ext hstep1
    rw [hEq, faceBij_apply_false h1 h2 x₁ x₂ hL j]
    exact hstep2.symm

/-- For a simple face `x` of a closed map `M`, the only flags of the face in the vertex of
corner `i` are `M.faceStep^[i] x` and `M.t1 (M.faceStep^[i] x)`. -/
private theorem simpleFace_vertex_inter {M : Map} (hM : M.IsClosed) {x : Fin M.F}
    (hS : M.IsSimpleFace x) (i : Fin (M.faceLength x)) {z : Fin M.F}
    (hzf : M.SameFace x z) (hzv : M.SameVertex (M.faceStep^[i.1] x) z) :
    z = M.faceStep^[i.1] x ∨ z = M.t1 (M.faceStep^[i.1] x) := by
  rcases hM.corner_orbit_split hzf with ⟨ho1, _⟩ | ⟨_, ho2⟩
  · obtain ⟨j, hj, rfl⟩ := hM.exists_lt_faceLength_of_sameFaceOrbit ho1
    have hij : i = ⟨j, hj⟩ := hS.2 i ⟨j, hj⟩ hzv
    have heq : j = i.1 := (congrArg Fin.val hij).symm
    subst heq; exact Or.inl rfl
  · obtain ⟨j, hj, hj_eq⟩ := hM.exists_lt_faceLength_of_sameFaceOrbit ho2
    have hzv' : M.SameVertex (M.faceStep^[i.1] x) (M.faceStep^[j] x) := by
      rw [hj_eq]; exact hzv.trans (M.sameVertex_t1 z)
    have hij : i = ⟨j, hj⟩ := hS.2 i ⟨j, hj⟩ hzv'
    have heq : j = i.1 := (congrArg Fin.val hij).symm
    subst heq
    exact Or.inr (hM.t1_injective (by rw [hM.t1_t1]; exact hj_eq.symm))

/-- Around a simple-face corner `u = M.faceStep^[i] x`, the flags of the vertex of `u` outside
the face form a single `vStep`-path in `R` from `M.t2 (M.t1 u)` to `M.t2 u`, of odd length (so
any valid 2-coloring of `R` assigns opposite colors to `M.t2 u` and `M.t2 (M.t1 u)`). -/
private theorem simpleCorner_vertex_outside {M : Map} (hM : M.IsClosed) {x : Fin M.F}
    (hS : M.IsSimpleFace x) (i : Fin (M.faceLength x)) :
    let u := M.faceStep^[i.1] x
    let R := { z : Fin M.F // ¬ M.SameFace x z }
    let rStep : R → R → Prop := fun a b => b.1 = M.t1 a.1 ∨ b.1 = M.t2 a.1
    (∀ z : R, M.SameVertex u z.1 →
      Relation.EqvGen rStep z ⟨M.t2 u, hS.1 u (M.sameFace_faceStep_iterate x i.1)⟩) ∧
    (∀ c : R → Bool, (∀ a b : R, rStep a b → c b ≠ c a) →
      c ⟨M.t2 u, hS.1 u (M.sameFace_faceStep_iterate x i.1)⟩ ≠
      c ⟨M.t2 (M.t1 u), hS.1 (M.t1 u) ((M.sameFace_faceStep_iterate x i.1).trans (M.sameFace_t1 _))⟩) := by
  intro u R rStep
  let d := Function.minimalPeriod M.vertexStep u
  have hd_pos : 0 < d := hM.vertexStep_pos_period u
  have huf : M.SameFace x u := M.sameFace_faceStep_iterate x i.1
  have hu2 : ¬ M.SameFace x (M.t2 u) := hS.1 u huf
  have hu12 : ¬ M.SameFace x (M.t2 (M.t1 u)) := hS.1 (M.t1 u) (huf.trans (M.sameFace_t1 u))
  have hd_ge2 : 2 ≤ d := by
    by_contra hlt
    have hd1 : d = 1 := by omega
    have hfix : M.vertexStep u = u := by
      have hper : M.vertexStep^[d] u = u := Function.iterate_minimalPeriod
      rw [hd1, Function.iterate_one] at hper; exact hper
    have ht2u : M.t2 u = M.t1 u :=
      hM.t2_injective (by rw [hM.t2_t2]; exact hfix.symm)
    exact hu2 (by rw [ht2u]; exact huf.trans (M.sameFace_t1 u))
  have hv_iter_same : ∀ j, M.SameVertex u (M.vertexStep^[j] u) := by
    intro j
    induction j with
    | zero => exact M.sameVertex_refl u
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans ((M.sameVertex_t1 _).trans (M.sameVertex_t2 _))
  have hmem_R1 : ∀ j, 1 ≤ j → j < d → ¬ M.SameFace x (M.vertexStep^[j] u) := by
    intro j hj1 hjd hface
    rcases simpleFace_vertex_inter hM hS i hface (hv_iter_same j) with h1 | h2
    · have := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hjd hd_pos).mp h1
      omega
    · exact hM.not_sameVertexOrbit_t1 u ⟨j, h2⟩
  have hmem_R2 : ∀ j, 1 ≤ j → j < d → ¬ M.SameFace x (M.t1 (M.vertexStep^[j] u)) := by
    intro j hj1 hjd hface
    rcases simpleFace_vertex_inter hM hS i hface ((hv_iter_same j).trans (M.sameVertex_t1 _)) with h1 | h2
    · have h1' : M.vertexStep^[j] u = M.t1 u := hM.t1_injective (by rw [h1, hM.t1_t1])
      exact hM.not_sameVertexOrbit_t1 u ⟨j, h1'⟩
    · have h2' : M.vertexStep^[j] u = u := hM.t1_injective h2
      have := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hjd hd_pos).mp h2'
      omega
  have hstart : M.vertexStep^[1] u = M.t2 (M.t1 u) := rfl
  have hend : M.t1 (M.vertexStep^[d - 1] u) = M.t2 u := by
    have hd1 : d - 1 + 1 = d := by omega
    have hper : M.vertexStep^[d - 1 + 1] u = u := by rw [hd1]; exact Function.iterate_minimalPeriod
    rw [Function.iterate_succ_apply'] at hper
    exact hM.t2_injective (by rw [hM.t2_t2]; exact hper)
  have hpath : ∀ j (hj1 : 1 ≤ j) (hjd : j < d),
      Relation.EqvGen rStep ⟨M.vertexStep^[1] u, hmem_R1 1 (le_refl _) (by omega)⟩
        ⟨M.vertexStep^[j] u, hmem_R1 j hj1 hjd⟩ := by
    intro j
    induction j with
    | zero => intro h; omega
    | succ j ih =>
      intro hj1 hjd
      by_cases hj0 : j = 0
      · subst hj0; exact Relation.EqvGen.refl _
      · have hj1' : 1 ≤ j := by omega
        have hstep1 : rStep ⟨M.vertexStep^[j] u, hmem_R1 j hj1' (by omega)⟩
            ⟨M.t1 (M.vertexStep^[j] u), hmem_R2 j hj1' (by omega)⟩ := Or.inl rfl
        have hstep2 : rStep ⟨M.t1 (M.vertexStep^[j] u), hmem_R2 j hj1' (by omega)⟩
            ⟨M.vertexStep^[j + 1] u, hmem_R1 (j + 1) hj1 hjd⟩ :=
          Or.inr (by dsimp only; rw [Function.iterate_succ_apply']; rfl)
        exact Relation.EqvGen.trans _ _ _ (ih hj1' (by omega))
          (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hstep1) (Relation.EqvGen.rel _ _ hstep2))
  have hstart_to_end : Relation.EqvGen rStep
      ⟨M.vertexStep^[1] u, hmem_R1 1 (le_refl _) (by omega)⟩ ⟨M.t2 u, hu2⟩ := by
    refine Relation.EqvGen.trans _ ⟨M.vertexStep^[d - 1] u, hmem_R1 (d - 1) (by omega) (by omega)⟩ _
      (hpath (d - 1) (by omega) (by omega)) ?_
    exact Relation.EqvGen.rel _ _ (Or.inl hend.symm)
  constructor
  · rintro ⟨z, hzR⟩ hzv
    rcases hM.sameVertex_iff_orbits.mp hzv with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · let r := k % d
      have hr : r < d := Nat.mod_lt k hd_pos
      have hmod : M.vertexStep^[r] u = M.vertexStep^[k] u := Function.iterate_mod_minimalPeriod_eq
      have hr1 : 1 ≤ r := by
        by_contra h0; have hr0 : r = 0 := by omega
        rw [hr0] at hmod; exact hzR (by rw [← hmod]; exact huf)
      have hEq : (⟨M.vertexStep^[k] u, hzR⟩ : R) = ⟨M.vertexStep^[r] u, hmem_R1 r hr1 hr⟩ :=
        Subtype.ext hmod.symm
      rw [hEq]
      exact Relation.EqvGen.trans _ _ _ (hpath r hr1 hr).symm hstart_to_end
    · -- `z = vertexStep^[k] (t1 u) = t1 (vertexStepInv^[k] u) = t1 (vertexStep^[j] u)`.
      have h1 : M.t1 (M.vertexStep^[k] (M.t1 u)) = (M.t1 ∘ M.t2)^[k] u := by
        change M.t1 ((M.t2 ∘ M.t1)^[k] (M.t1 u)) = (M.t1 ∘ M.t2)^[k] u
        rw [DihedralPair.left_iterate_comp M.t1 M.t2 k (M.t1 u), hM.t1_t1]
      obtain ⟨m, hm⟩ := DihedralPair.inv_in_orbit hM.t1_involutive hM.t2_involutive u k
      have hz_eq : M.vertexStep^[k] (M.t1 u) = M.t1 (M.vertexStep^[m] u) := by
        have h' : M.t1 (M.vertexStep^[k] (M.t1 u)) = M.vertexStep^[m] u := h1.trans hm.symm
        exact hM.t1_injective (by rw [h', hM.t1_t1])
      let r := m % d
      have hr : r < d := Nat.mod_lt m hd_pos
      have hmod : M.vertexStep^[r] u = M.vertexStep^[m] u := Function.iterate_mod_minimalPeriod_eq
      have hz_eq' : M.vertexStep^[k] (M.t1 u) = M.t1 (M.vertexStep^[r] u) := hz_eq.trans (congrArg M.t1 hmod.symm)
      have hr1 : 1 ≤ r := by
        by_contra h0; have hr0 : r = 0 := by omega
        rw [hr0] at hz_eq'; exact hzR (by rw [hz_eq']; exact huf.trans (M.sameFace_t1 u))
      have hEq : (⟨M.vertexStep^[k] (M.t1 u), hzR⟩ : R) =
          ⟨M.t1 (M.vertexStep^[r] u), hmem_R2 r hr1 hr⟩ := Subtype.ext hz_eq'
      rw [hEq]
      have hstep : rStep ⟨M.vertexStep^[r] u, hmem_R1 r hr1 hr⟩
          ⟨M.t1 (M.vertexStep^[r] u), hmem_R2 r hr1 hr⟩ := Or.inl rfl
      exact Relation.EqvGen.trans _ ⟨M.vertexStep^[r] u, hmem_R1 r hr1 hr⟩ _
        (Relation.EqvGen.rel _ _ hstep).symm
        (Relation.EqvGen.trans _ _ _ (hpath r hr1 hr).symm hstart_to_end)
  · intro c hc
    have hcolor_const : ∀ j (hj1 : 1 ≤ j) (hjd : j < d),
        c ⟨M.vertexStep^[j] u, hmem_R1 j hj1 hjd⟩ =
        c ⟨M.vertexStep^[1] u, hmem_R1 1 (le_refl _) (by omega)⟩ := by
      intro j
      induction j with
      | zero => intro h; omega
      | succ j ih =>
        intro hj1 hjd
        by_cases hj0 : j = 0
        · subst hj0; rfl
        · have hj1' : 1 ≤ j := by omega
          have h1 := hc ⟨M.vertexStep^[j] u, hmem_R1 j hj1' (by omega)⟩
            ⟨M.t1 (M.vertexStep^[j] u), hmem_R2 j hj1' (by omega)⟩ (Or.inl rfl)
          have h2 := hc ⟨M.t1 (M.vertexStep^[j] u), hmem_R2 j hj1' (by omega)⟩
            ⟨M.vertexStep^[j + 1] u, hmem_R1 (j + 1) hj1 hjd⟩
            (Or.inr (by dsimp only; rw [Function.iterate_succ_apply']; rfl))
          exact (bool_ne2 h1 h2).trans (ih hj1' (by omega))
    have hlast : c ⟨M.t2 u, hu2⟩ ≠ c ⟨M.vertexStep^[d - 1] u, hmem_R1 (d - 1) (by omega) (by omega)⟩ :=
      hc _ _ (Or.inl hend.symm)
    rw [hcolor_const (d - 1) (by omega) (by omega)] at hlast
    have hEq : (⟨M.vertexStep^[1] u, hmem_R1 1 (le_refl _) (by omega)⟩ : R) =
        ⟨M.t2 (M.t1 u), hu12⟩ := Subtype.ext hstart
    rwa [hEq] at hlast

end PasteFaceHelpers

/-! ## Definition and properties of `pasteFace` -/

section PasteFace

variable {M₁ M₂ : Map} {x₁ : Fin M₁.F} {x₂ : Fin M₂.F}

/-- Helper type for the flags of the pasted map: flags of `M₁` outside face `x₁`, plus flags of
`M₂` outside face `x₂`. -/
abbrev PasteFlags (M₁ M₂ : Map) (x₁ : Fin M₁.F) (x₂ : Fin M₂.F) :=
  { z : Fin M₁.F // ¬ M₁.SameFace x₁ z } ⊕ { z : Fin M₂.F // ¬ M₂.SameFace x₂ z }

/-- Bijection between `Fin (Nat.card (PasteFlags M₁ M₂ x₁ x₂))` and `PasteFlags M₁ M₂ x₁ x₂`. -/
noncomputable def pasteEquiv (M₁ M₂ : Map) (x₁ : Fin M₁.F) (x₂ : Fin M₂.F) :
    Fin (Nat.card (PasteFlags M₁ M₂ x₁ x₂)) ≃ PasteFlags M₁ M₂ x₁ x₂ :=
  (Finite.equivFinOfCardEq rfl).symm

/-- `τ₀` on the pasted map `pasteFace`. -/
noncomputable def pasteT0 (M₁ M₂ : Map) (x₁ : Fin M₁.F) (x₂ : Fin M₂.F)
    (z : Fin (Nat.card (PasteFlags M₁ M₂ x₁ x₂))) : Fin (Nat.card (PasteFlags M₁ M₂ x₁ x₂)) :=
  let e := pasteEquiv M₁ M₂ x₁ x₂
  e.symm <| match e z with
    | Sum.inl p => Sum.inl ⟨M₁.t0 p.1, fun h => p.2 (h.trans (M₁.sameFace_t0 p.1).symm)⟩
    | Sum.inr p => Sum.inr ⟨M₂.t0 p.1, fun h => p.2 (h.trans (M₂.sameFace_t0 p.1).symm)⟩

/-- `τ₁` on the pasted map `pasteFace`. -/
noncomputable def pasteT1 (M₁ M₂ : Map) (x₁ : Fin M₁.F) (x₂ : Fin M₂.F)
    (z : Fin (Nat.card (PasteFlags M₁ M₂ x₁ x₂))) : Fin (Nat.card (PasteFlags M₁ M₂ x₁ x₂)) :=
  let e := pasteEquiv M₁ M₂ x₁ x₂
  e.symm <| match e z with
    | Sum.inl p => Sum.inl ⟨M₁.t1 p.1, fun h => p.2 (h.trans (M₁.sameFace_t1 p.1).symm)⟩
    | Sum.inr p => Sum.inr ⟨M₂.t1 p.1, fun h => p.2 (h.trans (M₂.sameFace_t1 p.1).symm)⟩

/-- `τ₂` on the pasted map `pasteFace`. -/
noncomputable def pasteT2 (M₁ M₂ : Map) (x₁ : Fin M₁.F) (x₂ : Fin M₂.F)
    (h1 : M₁.IsClosed) (h2 : M₂.IsClosed)
    (hL : M₁.faceLength x₁ = M₂.faceLength x₂) (hS₂ : M₂.IsSimpleFace x₂)
    (z : Fin (Nat.card (PasteFlags M₁ M₂ x₁ x₂))) : Fin (Nat.card (PasteFlags M₁ M₂ x₁ x₂)) :=
  open Classical in
  let ψ := faceBij h1 h2 x₁ x₂ hL
  let e := pasteEquiv M₁ M₂ x₁ x₂
  e.symm <| match e z with
    | Sum.inl p =>
      if h : M₁.SameFace x₁ (M₁.t2 p.1) then
        let u := ψ ⟨M₁.t2 p.1, h⟩
        Sum.inr ⟨M₂.t2 u.1, hS₂.1 u.1 u.2⟩
      else Sum.inl ⟨M₁.t2 p.1, h⟩
    | Sum.inr p =>
      if h : M₂.SameFace x₂ (M₂.t2 p.1) then
        let v := ψ.symm ⟨M₂.t2 p.1, h⟩
        if h' : M₁.SameFace x₁ (M₁.t2 v.1) then
          let u' := ψ ⟨M₁.t2 v.1, h'⟩
          Sum.inr ⟨M₂.t2 u'.1, hS₂.1 u'.1 u'.2⟩
        else Sum.inl ⟨M₁.t2 v.1, h'⟩
      else Sum.inr ⟨M₂.t2 p.1, h⟩

/-- Glue two closed maps `M₁` and `M₂` along the face of `x₁` in `M₁` and the face of `x₂` in
`M₂`, assuming both faces have the same length and the face of `x₂` in `M₂` has a simple boundary. -/
noncomputable abbrev pasteFace (M₁ M₂ : Map) (x₁ : Fin M₁.F) (x₂ : Fin M₂.F)
    (h1 : M₁.IsClosed) (h2 : M₂.IsClosed)
    (hL : M₁.faceLength x₁ = M₂.faceLength x₂) (hS₂ : M₂.IsSimpleFace x₂) : Map where
  F := Nat.card (PasteFlags M₁ M₂ x₁ x₂)
  t0 := pasteT0 M₁ M₂ x₁ x₂
  t1 := pasteT1 M₁ M₂ x₁ x₂
  t2 := pasteT2 M₁ M₂ x₁ x₂ h1 h2 hL hS₂

/-- Embed a flag of `M₁` outside face `x₁` into `pasteFace`. -/
noncomputable def pasteInL (M₁ M₂ : Map) (x₁ : Fin M₁.F) (x₂ : Fin M₂.F)
    (h1 : M₁.IsClosed) (h2 : M₂.IsClosed)
    (hL : M₁.faceLength x₁ = M₂.faceLength x₂) (hS₂ : M₂.IsSimpleFace x₂)
    (z : Fin M₁.F) (hz : ¬ M₁.SameFace x₁ z) :
    Fin (M₁.pasteFace M₂ x₁ x₂ h1 h2 hL hS₂).F :=
  (pasteEquiv M₁ M₂ x₁ x₂).symm (Sum.inl ⟨z, hz⟩)

/-- Embed a flag of `M₂` outside face `x₂` into `pasteFace`. -/
noncomputable def pasteInR (M₁ M₂ : Map) (x₁ : Fin M₁.F) (x₂ : Fin M₂.F)
    (h1 : M₁.IsClosed) (h2 : M₂.IsClosed)
    (hL : M₁.faceLength x₁ = M₂.faceLength x₂) (hS₂ : M₂.IsSimpleFace x₂)
    (z : Fin M₂.F) (hz : ¬ M₂.SameFace x₂ z) :
    Fin (M₁.pasteFace M₂ x₁ x₂ h1 h2 hL hS₂).F :=
  (pasteEquiv M₁ M₂ x₁ x₂).symm (Sum.inr ⟨z, hz⟩)

theorem pasteInL_eq (M₁ M₂ : Map) (x₁ : Fin M₁.F) (x₂ : Fin M₂.F)
    (h1 : M₁.IsClosed) (h2 : M₂.IsClosed)
    (hL : M₁.faceLength x₁ = M₂.faceLength x₂) (hS₂ : M₂.IsSimpleFace x₂)
    (z : Fin M₁.F) (hz : ¬ M₁.SameFace x₁ z) :
    pasteInL M₁ M₂ x₁ x₂ h1 h2 hL hS₂ z hz = (pasteEquiv M₁ M₂ x₁ x₂).symm (Sum.inl ⟨z, hz⟩) := by rfl

theorem pasteInR_eq (M₁ M₂ : Map) (x₁ : Fin M₁.F) (x₂ : Fin M₂.F)
    (h1 : M₁.IsClosed) (h2 : M₂.IsClosed)
    (hL : M₁.faceLength x₁ = M₂.faceLength x₂) (hS₂ : M₂.IsSimpleFace x₂)
    (z : Fin M₂.F) (hz : ¬ M₂.SameFace x₂ z) :
    pasteInR M₁ M₂ x₁ x₂ h1 h2 hL hS₂ z hz = (pasteEquiv M₁ M₂ x₁ x₂).symm (Sum.inr ⟨z, hz⟩) := by rfl

theorem pasteFace_t0_L (h1 : M₁.IsClosed) (h2 : M₂.IsClosed)
    (hL : M₁.faceLength x₁ = M₂.faceLength x₂) (hS₂ : M₂.IsSimpleFace x₂)
    (z : Fin M₁.F) (hz : ¬ M₁.SameFace x₁ z) :
    (M₁.pasteFace M₂ x₁ x₂ h1 h2 hL hS₂).t0 (pasteInL M₁ M₂ x₁ x₂ h1 h2 hL hS₂ z hz) =
      pasteInL M₁ M₂ x₁ x₂ h1 h2 hL hS₂ (M₁.t0 z) (fun h => hz (h.trans (M₁.sameFace_t0 z).symm)) := by
  simp [pasteFace, pasteT0, pasteInL]

theorem pasteFace_t0_R (h1 : M₁.IsClosed) (h2 : M₂.IsClosed)
    (hL : M₁.faceLength x₁ = M₂.faceLength x₂) (hS₂ : M₂.IsSimpleFace x₂)
    (z : Fin M₂.F) (hz : ¬ M₂.SameFace x₂ z) :
    (M₁.pasteFace M₂ x₁ x₂ h1 h2 hL hS₂).t0 (pasteInR M₁ M₂ x₁ x₂ h1 h2 hL hS₂ z hz) =
      pasteInR M₁ M₂ x₁ x₂ h1 h2 hL hS₂ (M₂.t0 z) (fun h => hz (h.trans (M₂.sameFace_t0 z).symm)) := by
  simp [pasteFace, pasteT0, pasteInR]

theorem pasteFace_t1_L (h1 : M₁.IsClosed) (h2 : M₂.IsClosed)
    (hL : M₁.faceLength x₁ = M₂.faceLength x₂) (hS₂ : M₂.IsSimpleFace x₂)
    (z : Fin M₁.F) (hz : ¬ M₁.SameFace x₁ z) :
    (M₁.pasteFace M₂ x₁ x₂ h1 h2 hL hS₂).t1 (pasteInL M₁ M₂ x₁ x₂ h1 h2 hL hS₂ z hz) =
      pasteInL M₁ M₂ x₁ x₂ h1 h2 hL hS₂ (M₁.t1 z) (fun h => hz (h.trans (M₁.sameFace_t1 z).symm)) := by
  simp [pasteFace, pasteT1, pasteInL]

theorem pasteFace_t1_R (h1 : M₁.IsClosed) (h2 : M₂.IsClosed)
    (hL : M₁.faceLength x₁ = M₂.faceLength x₂) (hS₂ : M₂.IsSimpleFace x₂)
    (z : Fin M₂.F) (hz : ¬ M₂.SameFace x₂ z) :
    (M₁.pasteFace M₂ x₁ x₂ h1 h2 hL hS₂).t1 (pasteInR M₁ M₂ x₁ x₂ h1 h2 hL hS₂ z hz) =
      pasteInR M₁ M₂ x₁ x₂ h1 h2 hL hS₂ (M₂.t1 z) (fun h => hz (h.trans (M₂.sameFace_t1 z).symm)) := by
  simp [pasteFace, pasteT1, pasteInR]

theorem pasteFace_t2_L_out (h1 : M₁.IsClosed) (h2 : M₂.IsClosed)
    (hL : M₁.faceLength x₁ = M₂.faceLength x₂) (hS₂ : M₂.IsSimpleFace x₂)
    (z : Fin M₁.F) (hz : ¬ M₁.SameFace x₁ z) (h : ¬ M₁.SameFace x₁ (M₁.t2 z)) :
    (M₁.pasteFace M₂ x₁ x₂ h1 h2 hL hS₂).t2 (pasteInL M₁ M₂ x₁ x₂ h1 h2 hL hS₂ z hz) =
      pasteInL M₁ M₂ x₁ x₂ h1 h2 hL hS₂ (M₁.t2 z) h := by
  simp [pasteFace, pasteT2, pasteInL, h]

theorem pasteFace_t2_L_in (h1 : M₁.IsClosed) (h2 : M₂.IsClosed)
    (hL : M₁.faceLength x₁ = M₂.faceLength x₂) (hS₂ : M₂.IsSimpleFace x₂)
    (z : Fin M₁.F) (hz : ¬ M₁.SameFace x₁ z) (h : M₁.SameFace x₁ (M₁.t2 z)) :
    (M₁.pasteFace M₂ x₁ x₂ h1 h2 hL hS₂).t2 (pasteInL M₁ M₂ x₁ x₂ h1 h2 hL hS₂ z hz) =
      pasteInR M₁ M₂ x₁ x₂ h1 h2 hL hS₂
        (M₂.t2 (faceBij h1 h2 x₁ x₂ hL ⟨M₁.t2 z, h⟩).1)
        (hS₂.1 _ (faceBij h1 h2 x₁ x₂ hL ⟨M₁.t2 z, h⟩).2) := by
  simp [pasteFace, pasteT2, pasteInL, pasteInR, h]

theorem pasteFace_t2_R_out (h1 : M₁.IsClosed) (h2 : M₂.IsClosed)
    (hL : M₁.faceLength x₁ = M₂.faceLength x₂) (hS₂ : M₂.IsSimpleFace x₂)
    (z : Fin M₂.F) (hz : ¬ M₂.SameFace x₂ z) (h : ¬ M₂.SameFace x₂ (M₂.t2 z)) :
    (M₁.pasteFace M₂ x₁ x₂ h1 h2 hL hS₂).t2 (pasteInR M₁ M₂ x₁ x₂ h1 h2 hL hS₂ z hz) =
      pasteInR M₁ M₂ x₁ x₂ h1 h2 hL hS₂ (M₂.t2 z) h := by
  simp [pasteFace, pasteT2, pasteInR, h]

theorem pasteFace_t2_R_toL (h1 : M₁.IsClosed) (h2 : M₂.IsClosed)
    (hL : M₁.faceLength x₁ = M₂.faceLength x₂) (hS₂ : M₂.IsSimpleFace x₂)
    (z : Fin M₂.F) (hz : ¬ M₂.SameFace x₂ z) (h : M₂.SameFace x₂ (M₂.t2 z))
    (h' : ¬ M₁.SameFace x₁ (M₁.t2 ((faceBij h1 h2 x₁ x₂ hL).symm ⟨M₂.t2 z, h⟩).1)) :
    (M₁.pasteFace M₂ x₁ x₂ h1 h2 hL hS₂).t2 (pasteInR M₁ M₂ x₁ x₂ h1 h2 hL hS₂ z hz) =
      pasteInL M₁ M₂ x₁ x₂ h1 h2 hL hS₂
        (M₁.t2 ((faceBij h1 h2 x₁ x₂ hL).symm ⟨M₂.t2 z, h⟩).1) h' := by
  simp [pasteFace, pasteT2, pasteInL, pasteInR, h, h']

/-- All core properties of `pasteFace`: closedness, Euler characteristic `χ₁ + χ₂ - 2`, and
orientability `M₁.IsOrientable ∧ M₂.IsOrientable`. -/
theorem pasteFace_properties (h1 : M₁.IsClosed) (h2 : M₂.IsClosed)
    (hL : M₁.faceLength x₁ = M₂.faceLength x₂) (hS₂ : M₂.IsSimpleFace x₂) :
    let P := M₁.pasteFace M₂ x₁ x₂ h1 h2 hL hS₂
    P.IsClosed ∧
    P.eulerChar = M₁.eulerChar + M₂.eulerChar - 2 ∧
    (P.IsOrientable ↔ M₁.IsOrientable ∧ M₂.IsOrientable) := by
  classical
  intro P
  let ψ := faceBij h1 h2 x₁ x₂ hL
  let e := pasteEquiv M₁ M₂ x₁ x₂
  let R₁ := { z : Fin M₁.F // ¬ M₁.SameFace x₁ z }
  let R₂ := { z : Fin M₂.F // ¬ M₂.SameFace x₂ z }
  let inL : R₁ → Fin P.F := fun p => e.symm (Sum.inl p)
  let inR : R₂ → Fin P.F := fun p => e.symm (Sum.inr p)
  have hcases : ∀ z : Fin P.F, (∃ p : R₁, z = inL p) ∨ (∃ p : R₂, z = inR p) := by
    intro z
    rcases he : e z with p | p
    · exact Or.inl ⟨p, by dsimp only [inL]; rw [← he, Equiv.symm_apply_apply]⟩
    · exact Or.inr ⟨p, by dsimp only [inR]; rw [← he, Equiv.symm_apply_apply]⟩
  have hT0L : ∀ p : R₁, P.t0 (inL p) = inL ⟨M₁.t0 p.1, fun h => p.2 (h.trans (M₁.sameFace_t0 p.1).symm)⟩ := by
    intro p; simp [P, pasteFace, pasteT0, inL, e]
  have hT0R : ∀ p : R₂, P.t0 (inR p) = inR ⟨M₂.t0 p.1, fun h => p.2 (h.trans (M₂.sameFace_t0 p.1).symm)⟩ := by
    intro p; simp [P, pasteFace, pasteT0, inR, e]
  have hT1L : ∀ p : R₁, P.t1 (inL p) = inL ⟨M₁.t1 p.1, fun h => p.2 (h.trans (M₁.sameFace_t1 p.1).symm)⟩ := by
    intro p; simp [P, pasteFace, pasteT1, inL, e]
  have hT1R : ∀ p : R₂, P.t1 (inR p) = inR ⟨M₂.t1 p.1, fun h => p.2 (h.trans (M₂.sameFace_t1 p.1).symm)⟩ := by
    intro p; simp [P, pasteFace, pasteT1, inR, e]
  have hT2L_out : ∀ p : R₁, ∀ h : ¬ M₁.SameFace x₁ (M₁.t2 p.1),
      P.t2 (inL p) = inL ⟨M₁.t2 p.1, h⟩ := by
    intro p h; simp [P, pasteFace, pasteT2, inL, e, h]
  have hT2L_in : ∀ p : R₁, ∀ h : M₁.SameFace x₁ (M₁.t2 p.1),
      P.t2 (inL p) = inR ⟨M₂.t2 (ψ ⟨M₁.t2 p.1, h⟩).1, hS₂.1 _ (ψ ⟨M₁.t2 p.1, h⟩).2⟩ := by
    intro p h; simp [P, pasteFace, pasteT2, inL, inR, e, ψ, h]
  have hT2R_out : ∀ p : R₂, ∀ h : ¬ M₂.SameFace x₂ (M₂.t2 p.1),
      P.t2 (inR p) = inR ⟨M₂.t2 p.1, h⟩ := by
    intro p h; simp [P, pasteFace, pasteT2, inR, e, h]
  have hT2R_toL : ∀ p : R₂, ∀ h : M₂.SameFace x₂ (M₂.t2 p.1),
      ∀ h' : ¬ M₁.SameFace x₁ (M₁.t2 (ψ.symm ⟨M₂.t2 p.1, h⟩).1),
      P.t2 (inR p) = inL ⟨M₁.t2 (ψ.symm ⟨M₂.t2 p.1, h⟩).1, h'⟩ := by
    intro p h h'; simp [P, pasteFace, pasteT2, inL, inR, e, ψ, h, h']
  have hT2R_toR : ∀ p : R₂, ∀ h : M₂.SameFace x₂ (M₂.t2 p.1),
      ∀ h' : M₁.SameFace x₁ (M₁.t2 (ψ.symm ⟨M₂.t2 p.1, h⟩).1),
      P.t2 (inR p) = inR ⟨M₂.t2 (ψ ⟨M₁.t2 (ψ.symm ⟨M₂.t2 p.1, h⟩).1, h'⟩).1,
        hS₂.1 _ (ψ ⟨M₁.t2 (ψ.symm ⟨M₂.t2 p.1, h⟩).1, h'⟩).2⟩ := by
    intro p h h'; simp [P, pasteFace, pasteT2, inR, e, ψ, h, h']
  have hinL_inj : Function.Injective inL := e.symm.injective.comp Sum.inl_injective
  have hinR_inj : Function.Injective inR := e.symm.injective.comp Sum.inr_injective
  have hinL_ne_inR : ∀ a b, inL a ≠ inR b := fun a b h => by cases e.symm.injective h
  -- `ψ` commutes with `t0` and `t1`, and so does `ψ.symm`.
  have hψ_t0 : ∀ w : { z : Fin M₁.F // M₁.SameFace x₁ z },
      ψ ⟨M₁.t0 w.1, w.2.trans (M₁.sameFace_t0 w.1)⟩ = ⟨M₂.t0 (ψ w).1, (ψ w).2.trans (M₂.sameFace_t0 _)⟩ :=
    fun w => Subtype.ext (faceBij_t0 h1 h2 x₁ x₂ hL w)
  have hψ_t1 : ∀ w : { z : Fin M₁.F // M₁.SameFace x₁ z },
      ψ ⟨M₁.t1 w.1, w.2.trans (M₁.sameFace_t1 w.1)⟩ = ⟨M₂.t1 (ψ w).1, (ψ w).2.trans (M₂.sameFace_t1 _)⟩ :=
    fun w => Subtype.ext (faceBij_t1 h1 h2 x₁ x₂ hL w)
  have hψsymm_t0 : ∀ u : { z : Fin M₂.F // M₂.SameFace x₂ z },
      ψ.symm ⟨M₂.t0 u.1, u.2.trans (M₂.sameFace_t0 u.1)⟩ =
        ⟨M₁.t0 (ψ.symm u).1, (ψ.symm u).2.trans (M₁.sameFace_t0 _)⟩ := by
    intro u
    apply ψ.injective
    rw [Equiv.apply_symm_apply, hψ_t0, Equiv.apply_symm_apply]
  -- Embed `M₁` flags into `P` via `hMap`: outside `A₁` goes to `inL`, inside `A₁` goes to `inR (t2 (ψ w))`.
  let hMap : Fin M₁.F → Fin P.F := fun w =>
    if hw : M₁.SameFace x₁ w then inR ⟨M₂.t2 (ψ ⟨w, hw⟩).1, hS₂.1 _ (ψ ⟨w, hw⟩).2⟩
    else inL ⟨w, hw⟩
  -- For any `u ∈ A₂`, `inR (t2 u)` and `inR (t2 (t1 u))` are `P.vStep`-connected in `R₂`!
  have hR2_vStep : ∀ a b : R₂, (b.1 = M₂.t1 a.1 ∨ b.1 = M₂.t2 a.1) → P.vStep (inR a) (inR b) := by
    intro a b hab
    rcases hab with h | h
    · left; rw [hT1R]; exact congrArg inR (Subtype.ext h)
    · right
      have hnb : ¬ M₂.SameFace x₂ (M₂.t2 a.1) := by rw [← h]; exact b.2
      rw [hT2R_out a hnb]; exact congrArg inR (Subtype.ext h)
  have hcorner_vconn : ∀ u : { z : Fin M₂.F // M₂.SameFace x₂ z },
      Relation.EqvGen P.vStep
        (inR ⟨M₂.t2 u.1, hS₂.1 u.1 u.2⟩)
        (inR ⟨M₂.t2 (M₂.t1 u.1), hS₂.1 _ (u.2.trans (M₂.sameFace_t1 _))⟩) := by
    intro u
    rcases h2.corner_orbit_split u.2 with ⟨ho1, _⟩ | ⟨_, ho2⟩
    · obtain ⟨j, hj, hjeq⟩ := h2.exists_lt_faceLength_of_sameFaceOrbit ho1
      have hsc := (simpleCorner_vertex_outside h2 hS₂ ⟨j, hj⟩).1
      have hrel := hsc ⟨M₂.t2 (M₂.t1 u.1), hS₂.1 _ (u.2.trans (M₂.sameFace_t1 _))⟩
        (by rw [hjeq]; exact (M₂.sameVertex_t1 u.1).trans (M₂.sameVertex_t2 _))
      have hmapped := eqvGen_map inR (fun a b hab => hR2_vStep a b hab) hrel
      have hEq : (⟨M₂.t2 (M₂.faceStep^[j] x₂), hS₂.1 _ (M₂.sameFace_faceStep_iterate x₂ j)⟩ : R₂) =
          ⟨M₂.t2 u.1, hS₂.1 u.1 u.2⟩ := Subtype.ext (congrArg M₂.t2 hjeq)
      rw [hEq] at hmapped
      exact hmapped.symm
    · obtain ⟨j, hj, hjeq⟩ := h2.exists_lt_faceLength_of_sameFaceOrbit ho2
      have hsc := (simpleCorner_vertex_outside h2 hS₂ ⟨j, hj⟩).1
      have hrel := hsc ⟨M₂.t2 u.1, hS₂.1 u.1 u.2⟩
        (by rw [hjeq]; exact (M₂.sameVertex_t1 u.1).symm.trans (M₂.sameVertex_t2 _))
      have hmapped := eqvGen_map inR (fun a b hab => hR2_vStep a b hab) hrel
      have hEq : (⟨M₂.t2 (M₂.faceStep^[j] x₂), hS₂.1 _ (M₂.sameFace_faceStep_iterate x₂ j)⟩ : R₂) =
          ⟨M₂.t2 (M₂.t1 u.1), hS₂.1 _ (u.2.trans (M₂.sameFace_t1 _))⟩ := Subtype.ext (congrArg M₂.t2 hjeq)
      rw [hEq] at hmapped
      exact hmapped
  -- `hMap` sends every `M₁.t0`, `M₁.t1`, `M₁.t2` step to `P.step` (and `vStep` to `P.vStep`)!
  have hhMap_t0 : ∀ w : Fin M₁.F, P.t0 (hMap w) = hMap (M₁.t0 w) := by
    intro w
    by_cases hw : M₁.SameFace x₁ w
    · have hw0 : M₁.SameFace x₁ (M₁.t0 w) := hw.trans (M₁.sameFace_t0 w)
      simp only [hMap, hw, hw0, ↓reduceDIte]
      rw [hT0R]
      congr 1; apply Subtype.ext
      dsimp only
      rw [h2.t0_t2, faceBij_t0 h1 h2 x₁ x₂ hL ⟨w, hw⟩]
    · have hw0 : ¬ M₁.SameFace x₁ (M₁.t0 w) := fun h => hw (h.trans (M₁.sameFace_t0 w).symm)
      simp only [hMap, hw, hw0, ↓reduceDIte]
      rw [hT0L]
  have hhMap_t1 : ∀ w : Fin M₁.F, Relation.EqvGen P.vStep (hMap w) (hMap (M₁.t1 w)) := by
    intro w
    by_cases hw : M₁.SameFace x₁ w
    · have hw1 : M₁.SameFace x₁ (M₁.t1 w) := hw.trans (M₁.sameFace_t1 w)
      simp only [hMap, hw, hw1, ↓reduceDIte]
      have hEq : (⟨M₂.t2 (ψ ⟨M₁.t1 w, hw1⟩).1, hS₂.1 _ (ψ ⟨M₁.t1 w, hw1⟩).2⟩ : R₂) =
          ⟨M₂.t2 (M₂.t1 (ψ ⟨w, hw⟩).1), hS₂.1 _ ((ψ ⟨w, hw⟩).2.trans (M₂.sameFace_t1 _))⟩ :=
        Subtype.ext (congrArg M₂.t2 (faceBij_t1 h1 h2 x₁ x₂ hL ⟨w, hw⟩))
      rw [hEq]
      exact hcorner_vconn (ψ ⟨w, hw⟩)
    · have hw1 : ¬ M₁.SameFace x₁ (M₁.t1 w) := fun h => hw (h.trans (M₁.sameFace_t1 w).symm)
      simp only [hMap, hw, hw1, ↓reduceDIte]
      exact Relation.EqvGen.rel _ _ (Or.inl (hT1L ⟨w, hw⟩).symm)
  have hhMap_t2 : ∀ w : Fin M₁.F, P.t2 (hMap w) = hMap (M₁.t2 w) := by
    intro w
    by_cases hw : M₁.SameFace x₁ w <;> by_cases hw2 : M₁.SameFace x₁ (M₁.t2 w)
    · simp only [hMap, hw, hw2, ↓reduceDIte]
      have h2f : M₂.SameFace x₂ (M₂.t2 (M₂.t2 (ψ ⟨w, hw⟩).1)) := by rw [h2.t2_t2]; exact (ψ ⟨w, hw⟩).2
      have hsymm : ψ.symm ⟨M₂.t2 (M₂.t2 (ψ ⟨w, hw⟩).1), h2f⟩ = ⟨w, hw⟩ := by
        have hEq : (⟨M₂.t2 (M₂.t2 (ψ ⟨w, hw⟩).1), h2f⟩ : { z : Fin M₂.F // M₂.SameFace x₂ z }) = ψ ⟨w, hw⟩ :=
          Subtype.ext (h2.t2_t2 _)
        rw [hEq, Equiv.symm_apply_apply]
      have h2f' : M₁.SameFace x₁ (M₁.t2 (ψ.symm ⟨M₂.t2 (M₂.t2 (ψ ⟨w, hw⟩).1), h2f⟩).1) := by
        rw [hsymm]; exact hw2
      rw [hT2R_toR ⟨M₂.t2 (ψ ⟨w, hw⟩).1, hS₂.1 _ (ψ ⟨w, hw⟩).2⟩ h2f h2f']
      congr 1; apply Subtype.ext; dsimp only
      have hEq2 : (⟨M₁.t2 (ψ.symm ⟨M₂.t2 (M₂.t2 (ψ ⟨w, hw⟩).1), h2f⟩).1, h2f'⟩ : { z : Fin M₁.F // M₁.SameFace x₁ z }) =
          ⟨M₁.t2 w, hw2⟩ := Subtype.ext (by dsimp only; rw [hsymm])
      rw [hEq2]
    · simp only [hMap, hw, hw2, ↓reduceDIte]
      have h2f : M₂.SameFace x₂ (M₂.t2 (M₂.t2 (ψ ⟨w, hw⟩).1)) := by rw [h2.t2_t2]; exact (ψ ⟨w, hw⟩).2
      have hsymm : ψ.symm ⟨M₂.t2 (M₂.t2 (ψ ⟨w, hw⟩).1), h2f⟩ = ⟨w, hw⟩ := by
        have hEq : (⟨M₂.t2 (M₂.t2 (ψ ⟨w, hw⟩).1), h2f⟩ : { z : Fin M₂.F // M₂.SameFace x₂ z }) = ψ ⟨w, hw⟩ :=
          Subtype.ext (h2.t2_t2 _)
        rw [hEq, Equiv.symm_apply_apply]
      have h2f' : ¬ M₁.SameFace x₁ (M₁.t2 (ψ.symm ⟨M₂.t2 (M₂.t2 (ψ ⟨w, hw⟩).1), h2f⟩).1) := by
        rw [hsymm]; exact hw2
      rw [hT2R_toL ⟨M₂.t2 (ψ ⟨w, hw⟩).1, hS₂.1 _ (ψ ⟨w, hw⟩).2⟩ h2f h2f']
      congr 1; apply Subtype.ext; dsimp only; rw [hsymm]
    · simp only [hMap, hw, hw2, ↓reduceDIte]
      exact hT2L_in ⟨w, hw⟩ hw2
    · simp only [hMap, hw, hw2, ↓reduceDIte]
      exact hT2L_out ⟨w, hw⟩ hw2
  -- 1. Prove `P.IsClosed`!
  have hP_closed : P.IsClosed := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have : Nonempty (PasteFlags M₁ M₂ x₁ x₂) :=
        ⟨Sum.inr ⟨M₂.t2 x₂, hS₂.1 x₂ (M₂.sameFace_refl x₂)⟩⟩
      exact Nat.card_pos
    · intro z
      refine ⟨?_, ?_, ?_⟩
      · rcases hcases z with ⟨p, rfl⟩ | ⟨p, rfl⟩
        · rw [hT0L, hT0L]; congr 1; exact Subtype.ext (h1.t0_t0 p.1)
        · rw [hT0R, hT0R]; congr 1; exact Subtype.ext (h2.t0_t0 p.1)
      · rcases hcases z with ⟨p, rfl⟩ | ⟨p, rfl⟩
        · rw [hT1L, hT1L]; congr 1; exact Subtype.ext (h1.t1_t1 p.1)
        · rw [hT1R, hT1R]; congr 1; exact Subtype.ext (h2.t1_t1 p.1)
      · rcases hcases z with ⟨p, rfl⟩ | ⟨p, rfl⟩
        · by_cases h : M₁.SameFace x₁ (M₁.t2 p.1)
          · have h2f : M₂.SameFace x₂ (M₂.t2 (M₂.t2 (ψ ⟨M₁.t2 p.1, h⟩).1)) := by
              rw [h2.t2_t2]; exact (ψ ⟨M₁.t2 p.1, h⟩).2
            have hsymm : ψ.symm ⟨M₂.t2 (M₂.t2 (ψ ⟨M₁.t2 p.1, h⟩).1), h2f⟩ = ⟨M₁.t2 p.1, h⟩ := by
              have hEq : (⟨M₂.t2 (M₂.t2 (ψ ⟨M₁.t2 p.1, h⟩).1), h2f⟩ : { z : Fin M₂.F // M₂.SameFace x₂ z }) =
                  ψ ⟨M₁.t2 p.1, h⟩ := Subtype.ext (h2.t2_t2 _)
              rw [hEq, Equiv.symm_apply_apply]
            have h' : ¬ M₁.SameFace x₁ (M₁.t2 (ψ.symm ⟨M₂.t2 (M₂.t2 (ψ ⟨M₁.t2 p.1, h⟩).1), h2f⟩).1) := by
              rw [hsymm]; dsimp only; rw [h1.t2_t2]; exact p.2
            rw [hT2L_in p h, hT2R_toL _ h2f h']
            congr 1; apply Subtype.ext; dsimp only; rw [hsymm]; exact h1.t2_t2 p.1
          · have h' : ¬ M₁.SameFace x₁ (M₁.t2 (M₁.t2 p.1)) := by rw [h1.t2_t2]; exact p.2
            rw [hT2L_out p h, hT2L_out _ h']; congr 1; exact Subtype.ext (h1.t2_t2 p.1)
        · by_cases h : M₂.SameFace x₂ (M₂.t2 p.1)
          · by_cases h' : M₁.SameFace x₁ (M₁.t2 (ψ.symm ⟨M₂.t2 p.1, h⟩).1)
            · set w := ψ.symm ⟨M₂.t2 p.1, h⟩
              set u' := ψ ⟨M₁.t2 w.1, h'⟩
              have h2f : M₂.SameFace x₂ (M₂.t2 (M₂.t2 u'.1)) := by rw [h2.t2_t2]; exact u'.2
              have hsymm : ψ.symm ⟨M₂.t2 (M₂.t2 u'.1), h2f⟩ = ⟨M₁.t2 w.1, h'⟩ := by
                have hEq : (⟨M₂.t2 (M₂.t2 u'.1), h2f⟩ : { z : Fin M₂.F // M₂.SameFace x₂ z }) = u' :=
                  Subtype.ext (h2.t2_t2 _)
                rw [hEq]; exact Equiv.symm_apply_apply ψ _
              have h'' : M₁.SameFace x₁ (M₁.t2 (ψ.symm ⟨M₂.t2 (M₂.t2 u'.1), h2f⟩).1) := by
                rw [hsymm]; dsimp only; rw [h1.t2_t2]; exact w.2
              rw [hT2R_toR p h h', hT2R_toR _ h2f h'']
              congr 1; apply Subtype.ext; dsimp only
              have hEq2 : (⟨M₁.t2 (ψ.symm ⟨M₂.t2 (M₂.t2 u'.1), h2f⟩).1, h''⟩ : { z : Fin M₁.F // M₁.SameFace x₁ z }) = w :=
                Subtype.ext (by dsimp only; rw [hsymm]; exact h1.t2_t2 _)
              rw [hEq2]
              change M₂.t2 (ψ (ψ.symm ⟨M₂.t2 p.1, h⟩)).1 = p.1
              rw [Equiv.apply_symm_apply]; exact h2.t2_t2 p.1
            · have h2f : M₁.SameFace x₁ (M₁.t2 (M₁.t2 (ψ.symm ⟨M₂.t2 p.1, h⟩).1)) := by
                rw [h1.t2_t2]; exact (ψ.symm ⟨M₂.t2 p.1, h⟩).2
              rw [hT2R_toL p h h', hT2L_in _ h2f]
              congr 1; apply Subtype.ext; dsimp only
              have hEq : (⟨M₁.t2 (M₁.t2 (ψ.symm ⟨M₂.t2 p.1, h⟩).1), h2f⟩ : { z : Fin M₁.F // M₁.SameFace x₁ z }) =
                  ψ.symm ⟨M₂.t2 p.1, h⟩ := Subtype.ext (h1.t2_t2 _)
              rw [hEq, Equiv.apply_symm_apply]; exact h2.t2_t2 p.1
          · have h' : ¬ M₂.SameFace x₂ (M₂.t2 (M₂.t2 p.1)) := by rw [h2.t2_t2]; exact p.2
            rw [hT2R_out p h, hT2R_out _ h']; congr 1; exact Subtype.ext (h2.t2_t2 p.1)
    · intro z
      refine ⟨?_, ?_, ?_⟩
      · rcases hcases z with ⟨p, rfl⟩ | ⟨p, rfl⟩
        · rw [hT0L]; intro heq; exact h1.t0_ne p.1 (congrArg Subtype.val (hinL_inj heq))
        · rw [hT0R]; intro heq; exact h2.t0_ne p.1 (congrArg Subtype.val (hinR_inj heq))
      · rcases hcases z with ⟨p, rfl⟩ | ⟨p, rfl⟩
        · rw [hT1L]; intro heq; exact h1.t1_ne p.1 (congrArg Subtype.val (hinL_inj heq))
        · rw [hT1R]; intro heq; exact h2.t1_ne p.1 (congrArg Subtype.val (hinR_inj heq))
      · rcases hcases z with ⟨p, rfl⟩ | ⟨p, rfl⟩
        · by_cases h : M₁.SameFace x₁ (M₁.t2 p.1)
          · rw [hT2L_in p h]; exact (hinL_ne_inR _ _).symm
          · rw [hT2L_out p h]; intro heq; exact h1.t2_ne p.1 (congrArg Subtype.val (hinL_inj heq))
        · by_cases h : M₂.SameFace x₂ (M₂.t2 p.1)
          · by_cases h' : M₁.SameFace x₁ (M₁.t2 (ψ.symm ⟨M₂.t2 p.1, h⟩).1)
            · rw [hT2R_toR p h h']; intro heq
              have hval : (ψ ⟨M₁.t2 (ψ.symm ⟨M₂.t2 p.1, h⟩).1, h'⟩).1 = M₂.t2 p.1 := by
                have h1' : M₂.t2 (ψ ⟨M₁.t2 (ψ.symm ⟨M₂.t2 p.1, h⟩).1, h'⟩).1 = p.1 :=
                  congrArg Subtype.val (hinR_inj heq)
                exact h2.t2_injective (by rw [h1', h2.t2_t2])
              have hsub : ψ ⟨M₁.t2 (ψ.symm ⟨M₂.t2 p.1, h⟩).1, h'⟩ = ⟨M₂.t2 p.1, h⟩ := Subtype.ext hval
              have hsub' : (⟨M₁.t2 (ψ.symm ⟨M₂.t2 p.1, h⟩).1, h'⟩ : { z : Fin M₁.F // M₁.SameFace x₁ z }) =
                  ψ.symm ⟨M₂.t2 p.1, h⟩ := (Equiv.eq_symm_apply ψ).mpr hsub
              exact h1.t2_ne _ (congrArg Subtype.val hsub')
            · rw [hT2R_toL p h h']; exact hinL_ne_inR _ _
          · rw [hT2R_out p h]; intro heq; exact h2.t2_ne p.1 (congrArg Subtype.val (hinR_inj heq))
    · intro z
      refine ⟨?_, ?_⟩
      · rcases hcases z with ⟨p, rfl⟩ | ⟨p, rfl⟩
        · by_cases h : M₁.SameFace x₁ (M₁.t2 p.1)
          · have h0 : M₁.SameFace x₁ (M₁.t2 (M₁.t0 p.1)) := by
              rw [← h1.t0_t2]; exact h.trans (M₁.sameFace_t0 _)
            rw [hT2L_in p h, hT0R, hT0L, hT2L_in _ h0]
            congr 1; apply Subtype.ext; dsimp only
            rw [h2.t0_t2]
            have hEq : (⟨M₁.t2 (M₁.t0 p.1), h0⟩ : { z : Fin M₁.F // M₁.SameFace x₁ z }) =
                ⟨M₁.t0 (M₁.t2 p.1), h.trans (M₁.sameFace_t0 _)⟩ := Subtype.ext (h1.t0_t2 p.1).symm
            rw [hEq, faceBij_t0 h1 h2 x₁ x₂ hL ⟨M₁.t2 p.1, h⟩]
          · have h0 : ¬ M₁.SameFace x₁ (M₁.t2 (M₁.t0 p.1)) := by
              rw [← h1.t0_t2]; exact fun hf => h (hf.trans (M₁.sameFace_t0 _).symm)
            rw [hT2L_out p h, hT0L, hT0L, hT2L_out _ h0]
            congr 1; exact Subtype.ext (h1.t0_t2 p.1)
        · by_cases h : M₂.SameFace x₂ (M₂.t2 p.1)
          · have h0 : M₂.SameFace x₂ (M₂.t2 (M₂.t0 p.1)) := by
              rw [← h2.t0_t2]; exact h.trans (M₂.sameFace_t0 _)
            have hsymm0 : ψ.symm ⟨M₂.t2 (M₂.t0 p.1), h0⟩ =
                ⟨M₁.t0 (ψ.symm ⟨M₂.t2 p.1, h⟩).1, (ψ.symm ⟨M₂.t2 p.1, h⟩).2.trans (M₁.sameFace_t0 _)⟩ := by
              have hEq : (⟨M₂.t2 (M₂.t0 p.1), h0⟩ : { z : Fin M₂.F // M₂.SameFace x₂ z }) =
                  ⟨M₂.t0 (M₂.t2 p.1), h.trans (M₂.sameFace_t0 _)⟩ := Subtype.ext (h2.t0_t2 p.1).symm
              rw [hEq]
              exact hψsymm_t0 ⟨M₂.t2 p.1, h⟩
            by_cases h' : M₁.SameFace x₁ (M₁.t2 (ψ.symm ⟨M₂.t2 p.1, h⟩).1)
            · have h0' : M₁.SameFace x₁ (M₁.t2 (ψ.symm ⟨M₂.t2 (M₂.t0 p.1), h0⟩).1) := by
                rw [hsymm0]; dsimp only; rw [← h1.t0_t2]; exact h'.trans (M₁.sameFace_t0 _)
              let p0 : R₂ := ⟨M₂.t0 p.1, fun hf => p.2 (hf.trans (M₂.sameFace_t0 p.1).symm)⟩
              rw [hT2R_toR p h h', hT0R, hT0R, hT2R_toR p0 h0 h0']
              congr 1; apply Subtype.ext; dsimp only [p0]
              rw [h2.t0_t2]
              have hEq : (⟨M₁.t2 (ψ.symm ⟨M₂.t2 (M₂.t0 p.1), h0⟩).1, h0'⟩ : { z : Fin M₁.F // M₁.SameFace x₁ z }) =
                  ⟨M₁.t0 (M₁.t2 (ψ.symm ⟨M₂.t2 p.1, h⟩).1), h'.trans (M₁.sameFace_t0 _)⟩ :=
                Subtype.ext (by dsimp only; rw [hsymm0]; exact (h1.t0_t2 _).symm)
              rw [hEq, faceBij_t0 h1 h2 x₁ x₂ hL ⟨M₁.t2 (ψ.symm ⟨M₂.t2 p.1, h⟩).1, h'⟩]
            · have h0' : ¬ M₁.SameFace x₁ (M₁.t2 (ψ.symm ⟨M₂.t2 (M₂.t0 p.1), h0⟩).1) := by
                rw [hsymm0]; dsimp only; rw [← h1.t0_t2]
                exact fun hf => h' (hf.trans (M₁.sameFace_t0 _).symm)
              let p0 : R₂ := ⟨M₂.t0 p.1, fun hf => p.2 (hf.trans (M₂.sameFace_t0 p.1).symm)⟩
              rw [hT2R_toL p h h', hT0L, hT0R, hT2R_toL p0 h0 h0']
              congr 1; apply Subtype.ext; dsimp only [p0]; rw [hsymm0]; exact h1.t0_t2 _
          · have h0 : ¬ M₂.SameFace x₂ (M₂.t2 (M₂.t0 p.1)) := by
              rw [← h2.t0_t2]; exact fun hf => h (hf.trans (M₂.sameFace_t0 _).symm)
            rw [hT2R_out p h, hT0R, hT0R, hT2R_out _ h0]
            congr 1; exact Subtype.ext (h2.t0_t2 p.1)
      · rcases hcases z with ⟨p, rfl⟩ | ⟨p, rfl⟩
        · by_cases h : M₁.SameFace x₁ (M₁.t2 p.1)
          · rw [hT0L, hT2L_in p h]; exact hinL_ne_inR _ _
          · rw [hT0L, hT2L_out p h]; intro heq; exact h1.t0_ne_t2 p.1 (congrArg Subtype.val (hinL_inj heq))
        · by_cases h : M₂.SameFace x₂ (M₂.t2 p.1)
          · by_cases h' : M₁.SameFace x₁ (M₁.t2 (ψ.symm ⟨M₂.t2 p.1, h⟩).1)
            · rw [hT0R, hT2R_toR p h h']; intro heq
              have hval : M₂.t0 p.1 = M₂.t2 (ψ ⟨M₁.t2 (ψ.symm ⟨M₂.t2 p.1, h⟩).1, h'⟩).1 :=
                congrArg Subtype.val (hinR_inj heq)
              have hval2 : M₂.t0 (M₂.t2 p.1) = (ψ ⟨M₁.t2 (ψ.symm ⟨M₂.t2 p.1, h⟩).1, h'⟩).1 := by
                rw [h2.t0_t2, hval, h2.t2_t2]
              have hsub : (⟨M₂.t0 (M₂.t2 p.1), h.trans (M₂.sameFace_t0 _)⟩ : { z : Fin M₂.F // M₂.SameFace x₂ z }) =
                  ψ ⟨M₁.t2 (ψ.symm ⟨M₂.t2 p.1, h⟩).1, h'⟩ := Subtype.ext hval2
              have hsub' := congrArg ψ.symm hsub
              rw [Equiv.symm_apply_apply, hψsymm_t0 ⟨M₂.t2 p.1, h⟩] at hsub'
              exact h1.t0_ne_t2 _ (congrArg Subtype.val hsub')
            · rw [hT0R, hT2R_toL p h h']; exact (hinL_ne_inR _ _).symm
          · rw [hT0R, hT2R_out p h]; intro heq; exact h2.t0_ne_t2 p.1 (congrArg Subtype.val (hinR_inj heq))
    · -- Connectedness of `P`.
      have hhMap_step : ∀ w₁ w₂ : Fin M₁.F, Relation.EqvGen P.step (hMap w₁) (hMap w₂) := fun w₁ w₂ =>
        eqvGen_map_eqvGen hMap (fun a b hab => by
          rcases hab with rfl | rfl | rfl
          · exact Relation.EqvGen.rel _ _ (Or.inl (hhMap_t0 a).symm)
          · exact (hhMap_t1 a).mono (fun _ _ hr => by rcases hr with rfl | rfl <;> simp [Map.step])
          · exact Relation.EqvGen.rel _ _ (Or.inr (Or.inr (hhMap_t2 a).symm))) (h1.connected w₁ w₂)
      -- Every `inR p` reaches some `hMap w` by following a path in `M₂` from `p.1` to `x₂` up to its first hit in `A₂`.
      have hR_to_hMap : ∀ p : R₂, ∃ w : Fin M₁.F, Relation.EqvGen P.step (inR p) (hMap w) := by
        let Q (b : Fin M₂.F) : Prop :=
          M₂.SameFace x₂ b ∨ ∃ hb : ¬ M₂.SameFace x₂ b, ∃ w : Fin M₁.F, Relation.EqvGen P.step (inR ⟨b, hb⟩) (hMap w)
        have hrel_one : ∀ u v : Fin M₂.F, M₂.step u v → Q v → Q u := by
          intro u v huv htarget
          by_cases hu : M₂.SameFace x₂ u
          · exact Or.inl hu
          · right; refine ⟨hu, ?_⟩
            rcases huv with rfl | rfl | rfl
            · have hv : ¬ M₂.SameFace x₂ (M₂.t0 u) := fun h => hu (h.trans (M₂.sameFace_t0 u).symm)
              rcases htarget with hf | ⟨_, w, hw⟩
              · exact absurd hf hv
              · exact ⟨w, Relation.EqvGen.trans _ (inR ⟨M₂.t0 u, hv⟩) _
                  (Relation.EqvGen.rel _ _ (Or.inl (hT0R ⟨u, hu⟩).symm)) hw⟩
            · have hv : ¬ M₂.SameFace x₂ (M₂.t1 u) := fun h => hu (h.trans (M₂.sameFace_t1 u).symm)
              rcases htarget with hf | ⟨_, w, hw⟩
              · exact absurd hf hv
              · exact ⟨w, Relation.EqvGen.trans _ (inR ⟨M₂.t1 u, hv⟩) _
                  (Relation.EqvGen.rel _ _ (Or.inr (Or.inl (hT1R ⟨u, hu⟩).symm))) hw⟩
            · by_cases hv : M₂.SameFace x₂ (M₂.t2 u)
              · let w := ψ.symm ⟨M₂.t2 u, hv⟩
                refine ⟨w.1, ?_⟩
                have hEq : (⟨M₂.t2 (ψ w).1, hS₂.1 _ (ψ w).2⟩ : R₂) = ⟨u, hu⟩ := by
                  apply Subtype.ext; dsimp only [w]; rw [Equiv.apply_symm_apply]; exact h2.t2_t2 u
                simp only [hMap, w.2, ↓reduceDIte]
                rw [hEq]; exact Relation.EqvGen.refl _
              · rcases htarget with hf | ⟨_, w, hw⟩
                · exact absurd hf hv
                · exact ⟨w, Relation.EqvGen.trans _ (inR ⟨M₂.t2 u, hv⟩) _
                    (Relation.EqvGen.rel _ _ (Or.inr (Or.inr (hT2R_out ⟨u, hu⟩ hv).symm))) hw⟩
        have hstep_symm : ∀ u v : Fin M₂.F, M₂.step u v → M₂.step v u := by
          rintro u _ (rfl | rfl | rfl)
          · exact Or.inl (h2.t0_t0 u).symm
          · exact Or.inr (Or.inl (h2.t1_t1 u).symm)
          · exact Or.inr (Or.inr (h2.t2_t2 u).symm)
        have hQ_eqv : ∀ a b : Fin M₂.F, Relation.EqvGen M₂.step a b → (Q a ↔ Q b) := by
          intro a b hab
          induction hab with
          | refl _ => exact Iff.rfl
          | symm _ _ _ ih => exact ih.symm
          | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
          | rel u v huv => exact ⟨hrel_one v u (hstep_symm u v huv), hrel_one u v huv⟩
        intro p
        rcases (hQ_eqv p.1 x₂ (h2.connected p.1 x₂)).mpr (Or.inl (M₂.sameFace_refl x₂)) with hf | ⟨_, w, hw⟩
        · exact absurd hf p.2
        · exact ⟨w, hw⟩
      intro z₁ z₂
      have hto : ∀ z : Fin P.F, Relation.EqvGen P.step z (hMap x₁) := by
        intro z
        rcases hcases z with ⟨p, rfl⟩ | ⟨p, rfl⟩
        · have : inL p = hMap p.1 := by simp [hMap, p.2]
          rw [this]; exact hhMap_step p.1 x₁
        · obtain ⟨w, hw⟩ := hR_to_hMap p
          exact Relation.EqvGen.trans _ (hMap w) _ hw (hhMap_step w x₁)
      exact Relation.EqvGen.trans _ (hMap x₁) _ (hto z₁) (hto z₂).symm
  -- 2. Compute `V'`, `E'`, `F'`, and `χ' = χ₁ + χ₂ - 2`!
  have hE' : Nat.card (Quot P.eStep) + M₁.faceLength x₁ =
      Nat.card (Quot M₁.eStep) + Nat.card (Quot M₂.eStep) := by
    have hF1 := M₁.F_eq_four_mul_edges h1
    have hF2 := M₂.F_eq_four_mul_edges h2
    have hFP := P.F_eq_four_mul_edges hP_closed
    have hcardP : P.F = Nat.card R₁ + Nat.card R₂ := by
      change Nat.card (R₁ ⊕ R₂) = _; exact card_sum_eq R₁ R₂
    have hR1 : Nat.card R₁ + 2 * M₁.faceLength x₁ = M₁.F := card_nonFaceFlags h1 x₁
    have hR2 : Nat.card R₂ + 2 * M₂.faceLength x₂ = M₂.F := card_nonFaceFlags h2 x₂
    omega
  have hF' : Nat.card (Quot P.fStep) + 2 =
      Nat.card (Quot M₁.fStep) + Nat.card (Quot M₂.fStep) := by
    let f1 := Quot.mk M₁.fStep x₁
    let f2 := Quot.mk M₂.fStep x₂
    let cls : Fin P.F → { q : Quot M₁.fStep // q ≠ f1 } ⊕ { q : Quot M₂.fStep // q ≠ f2 } := fun z =>
      match e z with
      | Sum.inl p => Sum.inl ⟨Quot.mk M₁.fStep p.1, fun h => p.2 h.symm⟩
      | Sum.inr p => Sum.inr ⟨Quot.mk M₂.fStep p.1, fun h => p.2 h.symm⟩
    have hcls_L : ∀ p : R₁, cls (inL p) = Sum.inl ⟨Quot.mk M₁.fStep p.1, fun h => p.2 h.symm⟩ := fun p => by
      simp [cls, inL, e]
    have hcls_R : ∀ p : R₂, cls (inR p) = Sum.inr ⟨Quot.mk M₂.fStep p.1, fun h => p.2 h.symm⟩ := fun p => by
      simp [cls, inR, e]
    have hsurj : Function.Surjective cls := by
      rintro (⟨q, hq⟩ | ⟨q, hq⟩)
      · obtain ⟨u, rfl⟩ := Quot.exists_rep q
        exact ⟨inL ⟨u, fun h => hq h.symm⟩, hcls_L _⟩
      · obtain ⟨v, rfl⟩ := Quot.exists_rep q
        exact ⟨inR ⟨v, fun h => hq h.symm⟩, hcls_R _⟩
    have hinv : ∀ a b, P.fStep a b → cls a = cls b := by
      intro a b hab
      rcases hab with rfl | rfl
      · rcases hcases a with ⟨p, rfl⟩ | ⟨p, rfl⟩
        · rw [hT0L, hcls_L, hcls_L]; congr 1; exact Subtype.ext (M₁.sameFace_t0 p.1)
        · rw [hT0R, hcls_R, hcls_R]; congr 1; exact Subtype.ext (M₂.sameFace_t0 p.1)
      · rcases hcases a with ⟨p, rfl⟩ | ⟨p, rfl⟩
        · rw [hT1L, hcls_L, hcls_L]; congr 1; exact Subtype.ext (M₁.sameFace_t1 p.1)
        · rw [hT1R, hcls_R, hcls_R]; congr 1; exact Subtype.ext (M₂.sameFace_t1 p.1)
    have hconn : ∀ a b, cls a = cls b → Relation.EqvGen P.fStep a b := by
      intro a b hab
      rcases hcases a with ⟨p₁, rfl⟩ | ⟨p₁, rfl⟩ <;> rcases hcases b with ⟨p₂, rfl⟩ | ⟨p₂, rfl⟩
      · rw [hcls_L, hcls_L] at hab
        have hsf : M₁.SameFace p₁.1 p₂.1 := congrArg Subtype.val (Sum.inl.inj hab)
        have hwalk : ∀ u v : Fin M₁.F, Relation.EqvGen M₁.fStep u v →
            ∀ (hu : ¬ M₁.SameFace x₁ u) (hv : ¬ M₁.SameFace x₁ v),
            Relation.EqvGen P.fStep (inL ⟨u, hu⟩) (inL ⟨v, hv⟩) := by
          intro u v hw
          induction hw with
          | refl _ => intro hu hv; exact Relation.EqvGen.refl _
          | symm c d hcd ih => intro hd hc; exact (ih hc hd).symm
          | trans c d g hcd _ ih1 ih2 =>
            intro hc hg
            have hd : ¬ M₁.SameFace x₁ d := fun h => hc (h.trans (Quot.eqvGen_sound hcd).symm)
            exact Relation.EqvGen.trans _ _ _ (ih1 hc hd) (ih2 hd hg)
          | rel c d hcd =>
            intro hc hd
            rcases hcd with rfl | rfl
            · exact Relation.EqvGen.rel _ _ (Or.inl (hT0L ⟨c, hc⟩).symm)
            · exact Relation.EqvGen.rel _ _ (Or.inr (hT1L ⟨c, hc⟩).symm)
        exact hwalk p₁.1 p₂.1 (sameFace_iff_eqvGen.mp hsf) p₁.2 p₂.2
      · rw [hcls_L, hcls_R] at hab; cases hab
      · rw [hcls_R, hcls_L] at hab; cases hab
      · rw [hcls_R, hcls_R] at hab
        have hsf : M₂.SameFace p₁.1 p₂.1 := congrArg Subtype.val (Sum.inr.inj hab)
        have hwalk : ∀ u v : Fin M₂.F, Relation.EqvGen M₂.fStep u v →
            ∀ (hu : ¬ M₂.SameFace x₂ u) (hv : ¬ M₂.SameFace x₂ v),
            Relation.EqvGen P.fStep (inR ⟨u, hu⟩) (inR ⟨v, hv⟩) := by
          intro u v hw
          induction hw with
          | refl _ => intro hu hv; exact Relation.EqvGen.refl _
          | symm c d hcd ih => intro hd hc; exact (ih hc hd).symm
          | trans c d g hcd _ ih1 ih2 =>
            intro hc hg
            have hd : ¬ M₂.SameFace x₂ d := fun h => hc (h.trans (Quot.eqvGen_sound hcd).symm)
            exact Relation.EqvGen.trans _ _ _ (ih1 hc hd) (ih2 hd hg)
          | rel c d hcd =>
            intro hc hd
            rcases hcd with rfl | rfl
            · exact Relation.EqvGen.rel _ _ (Or.inl (hT0R ⟨c, hc⟩).symm)
            · exact Relation.EqvGen.rel _ _ (Or.inr (hT1R ⟨c, hc⟩).symm)
        exact hwalk p₁.1 p₂.1 (sameFace_iff_eqvGen.mp hsf) p₁.2 p₂.2
    have hcard1 : Nat.card { q : Quot M₁.fStep // q ≠ f1 } + 1 = Nat.card (Quot M₁.fStep) := by
      rw [← card_option_eq { q : Quot M₁.fStep // q ≠ f1 }]
      exact Nat.card_congr (Equiv.optionSubtypeNe f1)
    have hcard2 : Nat.card { q : Quot M₂.fStep // q ≠ f2 } + 1 = Nat.card (Quot M₂.fStep) := by
      rw [← card_option_eq { q : Quot M₂.fStep // q ≠ f2 }]
      exact Nat.card_congr (Equiv.optionSubtypeNe f2)
    rw [card_quot_eq_of_cls cls hsurj hinv hconn, card_sum_eq]
    omega
  -- Vertex count `V' + L = V₁ + V₂`!
  let isBoundaryV2 (q : Quot M₂.vStep) : Prop :=
    ∃ i : Fin (M₂.faceLength x₂), Quot.mk M₂.vStep (M₂.faceStep^[i.1] x₂) = q
  have hcard_intV2 : Nat.card { q : Quot M₂.vStep // ¬ isBoundaryV2 q } + M₂.faceLength x₂ =
      Nat.card (Quot M₂.vStep) := by
    have hb_card : Nat.card { q : Quot M₂.vStep // isBoundaryV2 q } = M₂.faceLength x₂ := by
      let g : Fin (M₂.faceLength x₂) → { q : Quot M₂.vStep // isBoundaryV2 q } :=
        fun i => ⟨Quot.mk M₂.vStep (M₂.faceStep^[i.1] x₂), ⟨i, rfl⟩⟩
      have hbij : Function.Bijective g :=
        ⟨fun i j hij => hS₂.2 i j (congrArg Subtype.val hij),
         fun ⟨q, i, hi⟩ => ⟨i, Subtype.ext hi⟩⟩
      rw [← Nat.card_congr (Equiv.ofBijective g hbij), Nat.card_fin]
    have hsum := Nat.card_congr (Equiv.sumCompl isBoundaryV2)
    rw [card_sum_eq, hb_card] at hsum
    omega
  have hV' : Nat.card (Quot P.vStep) + M₁.faceLength x₁ =
      Nat.card (Quot M₁.vStep) + Nat.card (Quot M₂.vStep) := by
    let cls : Fin P.F → Quot M₁.vStep ⊕ { q : Quot M₂.vStep // ¬ isBoundaryV2 q } := fun z =>
      match e z with
      | Sum.inl p => Sum.inl (Quot.mk M₁.vStep p.1)
      | Sum.inr p =>
        if h : isBoundaryV2 (Quot.mk M₂.vStep p.1) then
          let i := Classical.choose h
          Sum.inl (Quot.mk M₁.vStep (M₁.faceStep^[i.1] x₁))
        else Sum.inr ⟨Quot.mk M₂.vStep p.1, h⟩
    have hcls_L : ∀ p : R₁, cls (inL p) = Sum.inl (Quot.mk M₁.vStep p.1) := fun p => by
      simp [cls, inL, e]
    have hcls_R_bdry : ∀ p : R₂, ∀ i : Fin (M₂.faceLength x₂),
        M₂.SameVertex (M₂.faceStep^[i.1] x₂) p.1 →
        cls (inR p) = Sum.inl (Quot.mk M₁.vStep (M₁.faceStep^[i.1] x₁)) := by
      intro p i hi
      have hb : isBoundaryV2 (Quot.mk M₂.vStep p.1) := ⟨i, hi⟩
      simp only [cls, inR, e, Equiv.apply_symm_apply, hb, ↓reduceDIte]
      have hch := Classical.choose_spec hb
      have heq : Classical.choose hb = i := hS₂.2 _ i (hch.trans hi.symm)
      rw [heq]
    have hcls_R_int : ∀ p : R₂, ∀ h : ¬ isBoundaryV2 (Quot.mk M₂.vStep p.1),
        cls (inR p) = Sum.inr ⟨Quot.mk M₂.vStep p.1, h⟩ := by
      intro p h; simp [cls, inR, e, h]
    -- For any `w ∈ A₁`, `cls (hMap w) = Sum.inl (Quot.mk M₁.vStep w)`!
    have hcls_hMap : ∀ w : Fin M₁.F, cls (hMap w) = Sum.inl (Quot.mk M₁.vStep w) := by
      intro w
      by_cases hw : M₁.SameFace x₁ w
      · simp only [hMap, hw, ↓reduceDIte]
        rcases h1.corner_orbit_split hw with ⟨ho1, _⟩ | ⟨_, ho2⟩
        · obtain ⟨j, hj, hjeq⟩ := h1.exists_lt_faceLength_of_sameFaceOrbit ho1
          have hj2 : j < M₂.faceLength x₂ := hL ▸ hj
          have hψw : (ψ ⟨w, hw⟩).1 = M₂.faceStep^[j] x₂ := by
            have hEq : (⟨w, hw⟩ : { z : Fin M₁.F // M₁.SameFace x₁ z }) =
                ⟨M₁.faceStep^[j] x₁, M₁.sameFace_faceStep_iterate x₁ j⟩ := Subtype.ext hjeq.symm
            rw [hEq]; exact faceBij_apply_false h1 h2 x₁ x₂ hL ⟨j, hj⟩
          rw [hcls_R_bdry _ ⟨j, hj2⟩ (by dsimp only; rw [hψw]; exact M₂.sameVertex_t2 _)]
          rw [hjeq]
        · obtain ⟨j, hj, hjeq⟩ := h1.exists_lt_faceLength_of_sameFaceOrbit ho2
          have hj2 : j < M₂.faceLength x₂ := hL ▸ hj
          have hψw : (ψ ⟨w, hw⟩).1 = M₂.t1 (M₂.faceStep^[j] x₂) := by
            have hEq : (⟨w, hw⟩ : { z : Fin M₁.F // M₁.SameFace x₁ z }) =
                ⟨M₁.t1 (M₁.faceStep^[j] x₁), (M₁.sameFace_faceStep_iterate x₁ j).trans (M₁.sameFace_t1 _)⟩ :=
              Subtype.ext (h1.t1_injective (by rw [h1.t1_t1]; exact hjeq.symm))
            rw [hEq, faceBij_t1 h1 h2 x₁ x₂ hL ⟨M₁.faceStep^[j] x₁, M₁.sameFace_faceStep_iterate x₁ j⟩,
              faceBij_apply_false h1 h2 x₁ x₂ hL ⟨j, hj⟩]
          rw [hcls_R_bdry _ ⟨j, hj2⟩ (by dsimp only; rw [hψw]; exact (M₂.sameVertex_t1 _).trans (M₂.sameVertex_t2 _))]
          rw [hjeq]; exact congrArg Sum.inl (M₁.sameVertex_t1 w).symm
      · simp only [hMap, hw, ↓reduceDIte]; exact hcls_L ⟨w, hw⟩
    have hsurj : Function.Surjective cls := by
      rintro (q | ⟨q, hq⟩)
      · obtain ⟨w, rfl⟩ := Quot.exists_rep q; exact ⟨hMap w, hcls_hMap w⟩
      · obtain ⟨v, rfl⟩ := Quot.exists_rep q
        have hnf : ¬ M₂.SameFace x₂ v := by
          intro hf
          rcases h2.corner_orbit_split hf with ⟨ho1, _⟩ | ⟨_, ho2⟩
          · obtain ⟨j, hj, rfl⟩ := h2.exists_lt_faceLength_of_sameFaceOrbit ho1
            exact hq ⟨⟨j, hj⟩, rfl⟩
          · obtain ⟨j, hj, hj_eq⟩ := h2.exists_lt_faceLength_of_sameFaceOrbit ho2
            exact hq ⟨⟨j, hj⟩, by rw [hj_eq]; exact (M₂.sameVertex_t1 v).symm⟩
        exact ⟨inR ⟨v, hnf⟩, hcls_R_int ⟨v, hnf⟩ hq⟩
    have hinv : ∀ a b, P.vStep a b → cls a = cls b := by
      intro a b hab
      rcases hab with rfl | rfl
      · rcases hcases a with ⟨p, rfl⟩ | ⟨p, rfl⟩
        · rw [hT1L, hcls_L, hcls_L]; exact congrArg Sum.inl (M₁.sameVertex_t1 p.1)
        · rw [hT1R]
          by_cases hb : isBoundaryV2 (Quot.mk M₂.vStep p.1)
          · obtain ⟨i, hi⟩ := hb
            let p1 : R₂ := ⟨M₂.t1 p.1, fun h => p.2 (h.trans (M₂.sameFace_t1 p.1).symm)⟩
            rw [hcls_R_bdry p i hi, hcls_R_bdry p1 i (hi.trans (M₂.sameVertex_t1 p.1))]
          · have hb1 : ¬ isBoundaryV2 (Quot.mk M₂.vStep (M₂.t1 p.1)) := by
              rwa [show Quot.mk M₂.vStep (M₂.t1 p.1) = Quot.mk M₂.vStep p.1 from (M₂.sameVertex_t1 p.1).symm]
            rw [hcls_R_int p hb, hcls_R_int _ hb1]
            congr 1; exact Subtype.ext (M₂.sameVertex_t1 p.1)
      · rcases hcases a with ⟨p, rfl⟩ | ⟨p, rfl⟩
        · have hEq : inL p = hMap p.1 := by simp [hMap, p.2]
          rw [hEq, hhMap_t2, hcls_hMap, hcls_hMap]
          exact congrArg Sum.inl (M₁.sameVertex_t2 p.1)
        · by_cases h : M₂.SameFace x₂ (M₂.t2 p.1)
          · let w := ψ.symm ⟨M₂.t2 p.1, h⟩
            have hEq : inR p = hMap w.1 := by
              simp only [hMap, w.2, ↓reduceDIte]
              congr 1; apply Subtype.ext; dsimp only [w]; rw [Equiv.apply_symm_apply]; exact (h2.t2_t2 p.1).symm
            rw [hEq, hhMap_t2, hcls_hMap, hcls_hMap]
            exact congrArg Sum.inl (M₁.sameVertex_t2 w.1)
          · rw [hT2R_out p h]
            by_cases hb : isBoundaryV2 (Quot.mk M₂.vStep p.1)
            · obtain ⟨i, hi⟩ := hb
              let p2 : R₂ := ⟨M₂.t2 p.1, h⟩
              rw [hcls_R_bdry p i hi, hcls_R_bdry p2 i (hi.trans (M₂.sameVertex_t2 p.1))]
            · have hb2 : ¬ isBoundaryV2 (Quot.mk M₂.vStep (M₂.t2 p.1)) := by
                rwa [show Quot.mk M₂.vStep (M₂.t2 p.1) = Quot.mk M₂.vStep p.1 from (M₂.sameVertex_t2 p.1).symm]
              rw [hcls_R_int p hb, hcls_R_int _ hb2]
              congr 1; exact Subtype.ext (M₂.sameVertex_t2 p.1)
    have hhMap_vconn : ∀ w₁ w₂ : Fin M₁.F, M₁.SameVertex w₁ w₂ →
        Relation.EqvGen P.vStep (hMap w₁) (hMap w₂) := fun w₁ w₂ hv =>
      eqvGen_map_eqvGen hMap (fun a b hab => by
        rcases hab with rfl | rfl
        · exact hhMap_t1 a
        · exact Relation.EqvGen.rel _ _ (Or.inr (hhMap_t2 a).symm)) (sameVertex_iff_eqvGen.mp hv)
    have hto_rep : ∀ z : Fin P.F,
        (∃ w : Fin M₁.F, cls z = Sum.inl (Quot.mk M₁.vStep w) ∧ Relation.EqvGen P.vStep z (hMap w)) ∨
        (∃ p : R₂, ∃ h : ¬ isBoundaryV2 (Quot.mk M₂.vStep p.1),
          cls z = Sum.inr ⟨Quot.mk M₂.vStep p.1, h⟩ ∧ z = inR p) := by
      intro z
      rcases hcases z with ⟨p, rfl⟩ | ⟨p, rfl⟩
      · exact Or.inl ⟨p.1, hcls_L p, by rw [show inL p = hMap p.1 by simp [hMap, p.2]]; exact Relation.EqvGen.refl _⟩
      · by_cases hb : isBoundaryV2 (Quot.mk M₂.vStep p.1)
        · obtain ⟨i, hi⟩ := hb
          have hi1 : i.1 < M₁.faceLength x₁ := by have := i.2; omega
          refine Or.inl ⟨M₁.faceStep^[i.1] x₁, hcls_R_bdry p i hi, ?_⟩
          have hsc := (simpleCorner_vertex_outside h2 hS₂ i).1 p hi
          have hmapped := eqvGen_map inR (fun a b hab => hR2_vStep a b hab) hsc
          have hEq : hMap (M₁.faceStep^[i.1] x₁) =
              inR ⟨M₂.t2 (M₂.faceStep^[i.1] x₂), hS₂.1 _ (M₂.sameFace_faceStep_iterate x₂ i.1)⟩ := by
            simp only [hMap, M₁.sameFace_faceStep_iterate x₁ i.1, ↓reduceDIte]
            congr 1; apply Subtype.ext
            exact congrArg M₂.t2 (faceBij_apply_false h1 h2 x₁ x₂ hL ⟨i.1, hi1⟩)
          rwa [← hEq] at hmapped
        · exact Or.inr ⟨p, hb, hcls_R_int p hb, rfl⟩
    have hconn : ∀ a b, cls a = cls b → Relation.EqvGen P.vStep a b := by
      intro a b hab
      rcases hto_rep a with ⟨w₁, hw₁, ha⟩ | ⟨p₁, hp₁, ha, rfl⟩ <;>
      rcases hto_rep b with ⟨w₂, hw₂, hb⟩ | ⟨p₂, hp₂, hb, rfl⟩
      · rw [hw₁, hw₂] at hab
        exact Relation.EqvGen.trans _ (hMap w₁) _ ha
          (Relation.EqvGen.trans _ (hMap w₂) _ (hhMap_vconn w₁ w₂ (Sum.inl.inj hab)) hb.symm)
      · rw [hw₁, hb] at hab; cases hab
      · rw [ha, hw₂] at hab; cases hab
      · rw [ha, hb] at hab
        have hsv : M₂.SameVertex p₁.1 p₂.1 := congrArg Subtype.val (Sum.inr.inj hab)
        have hwalk : ∀ u v : Fin M₂.F, Relation.EqvGen M₂.vStep u v →
            ∀ (hu : ¬ isBoundaryV2 (Quot.mk M₂.vStep u)) (hv : ¬ isBoundaryV2 (Quot.mk M₂.vStep v)),
            ∀ (hfu : ¬ M₂.SameFace x₂ u) (hfv : ¬ M₂.SameFace x₂ v),
            Relation.EqvGen P.vStep (inR ⟨u, hfu⟩) (inR ⟨v, hfv⟩) := by
          intro u v hw
          induction hw with
          | refl _ => intro _ _ _ _; exact Relation.EqvGen.refl _
          | symm c d hcd ih => intro hd hc hfd hfc; exact (ih hc hd hfc hfd).symm
          | trans c d g hcd _ ih1 ih2 =>
            intro hc hg hfc hfg
            have hd : ¬ isBoundaryV2 (Quot.mk M₂.vStep d) := by
              rwa [show Quot.mk M₂.vStep d = Quot.mk M₂.vStep c from (Quot.eqvGen_sound hcd).symm]
            have hfd : ¬ M₂.SameFace x₂ d := by
              intro hf
              rcases h2.corner_orbit_split hf with ⟨ho1, _⟩ | ⟨_, ho2⟩
              · obtain ⟨j, hj, rfl⟩ := h2.exists_lt_faceLength_of_sameFaceOrbit ho1
                exact hd ⟨⟨j, hj⟩, rfl⟩
              · obtain ⟨j, hj, hj_eq⟩ := h2.exists_lt_faceLength_of_sameFaceOrbit ho2
                exact hd ⟨⟨j, hj⟩, by rw [hj_eq]; exact (M₂.sameVertex_t1 d).symm⟩
            exact Relation.EqvGen.trans _ _ _ (ih1 hc hd hfc hfd) (ih2 hd hg hfd hfg)
          | rel c d hcd =>
            intro _ _ hfc hfd
            exact Relation.EqvGen.rel _ _ (hR2_vStep ⟨c, hfc⟩ ⟨d, hfd⟩ hcd)
        exact hwalk p₁.1 p₂.1 (sameVertex_iff_eqvGen.mp hsv) hp₁ hp₂ p₁.2 p₂.2
    rw [card_quot_eq_of_cls cls hsurj hinv hconn, card_sum_eq, hL]
    omega
  -- 3. Euler characteristic `χ' = χ₁ + χ₂ - 2`.
  have hχ : P.eulerChar = M₁.eulerChar + M₂.eulerChar - 2 := by
    unfold eulerChar; omega
  -- 4. Orientability: `P.IsOrientable ↔ M₁.IsOrientable ∧ M₂.IsOrientable`.
  have horient : P.IsOrientable ↔ M₁.IsOrientable ∧ M₂.IsOrientable := by
    constructor
    · rintro ⟨c, hc⟩
      have hc_R2_flip : ∀ u : { z : Fin M₂.F // M₂.SameFace x₂ z },
          c (inR ⟨M₂.t2 (M₂.t1 u.1), hS₂.1 _ (u.2.trans (M₂.sameFace_t1 _))⟩) ≠
            c (inR ⟨M₂.t2 u.1, hS₂.1 u.1 u.2⟩) := by
        intro u
        rcases h2.corner_orbit_split u.2 with ⟨ho1, _⟩ | ⟨_, ho2⟩
        · obtain ⟨j, hj, hjeq⟩ := h2.exists_lt_faceLength_of_sameFaceOrbit ho1
          have hsc := (simpleCorner_vertex_outside h2 hS₂ ⟨j, hj⟩).2
            (fun r => c (inR r)) (fun a b hab => by
              rcases hR2_vStep a b hab with h1' | h2'
              · rw [h1']; exact (hc (inR a)).2.1
              · rw [h2']; exact (hc (inR a)).2.2)
          have h1' : (⟨M₂.t2 u.1, hS₂.1 u.1 u.2⟩ : R₂) =
              ⟨M₂.t2 (M₂.faceStep^[j] x₂), hS₂.1 _ (M₂.sameFace_faceStep_iterate x₂ j)⟩ :=
            Subtype.ext (congrArg M₂.t2 hjeq.symm)
          have h2' : (⟨M₂.t2 (M₂.t1 u.1), hS₂.1 _ (u.2.trans (M₂.sameFace_t1 _))⟩ : R₂) =
              ⟨M₂.t2 (M₂.t1 (M₂.faceStep^[j] x₂)),
                hS₂.1 _ ((M₂.sameFace_faceStep_iterate x₂ j).trans (M₂.sameFace_t1 _))⟩ :=
            Subtype.ext (congrArg (fun z => M₂.t2 (M₂.t1 z)) hjeq.symm)
          rw [h1', h2']; exact hsc.symm
        · obtain ⟨j, hj, hjeq⟩ := h2.exists_lt_faceLength_of_sameFaceOrbit ho2
          have hsc := (simpleCorner_vertex_outside h2 hS₂ ⟨j, hj⟩).2
            (fun r => c (inR r)) (fun a b hab => by
              rcases hR2_vStep a b hab with h1' | h2'
              · rw [h1']; exact (hc (inR a)).2.1
              · rw [h2']; exact (hc (inR a)).2.2)
          have h1' : (⟨M₂.t2 u.1, hS₂.1 u.1 u.2⟩ : R₂) =
              ⟨M₂.t2 (M₂.t1 (M₂.faceStep^[j] x₂)),
                hS₂.1 _ ((M₂.sameFace_faceStep_iterate x₂ j).trans (M₂.sameFace_t1 _))⟩ :=
            Subtype.ext (congrArg M₂.t2 (h2.t1_injective (by rw [h2.t1_t1]; exact hjeq.symm)))
          have h2' : (⟨M₂.t2 (M₂.t1 u.1), hS₂.1 _ (u.2.trans (M₂.sameFace_t1 _))⟩ : R₂) =
              ⟨M₂.t2 (M₂.faceStep^[j] x₂), hS₂.1 _ (M₂.sameFace_faceStep_iterate x₂ j)⟩ :=
            Subtype.ext (congrArg M₂.t2 hjeq.symm)
          rw [h1', h2']; exact hsc
      refine ⟨⟨fun w => c (hMap w), fun w => ?_⟩, ?_⟩
      · refine ⟨?_, ?_, ?_⟩
        · have h0 := (hc (hMap w)).1; rwa [hhMap_t0] at h0
        · by_cases hw : M₁.SameFace x₁ w
          · have hw1 : M₁.SameFace x₁ (M₁.t1 w) := hw.trans (M₁.sameFace_t1 w)
            simp only [hMap, hw, hw1, ↓reduceDIte]
            have hEq : (⟨M₂.t2 (ψ ⟨M₁.t1 w, hw1⟩).1, hS₂.1 _ (ψ ⟨M₁.t1 w, hw1⟩).2⟩ : R₂) =
                ⟨M₂.t2 (M₂.t1 (ψ ⟨w, hw⟩).1), hS₂.1 _ ((ψ ⟨w, hw⟩).2.trans (M₂.sameFace_t1 _))⟩ :=
              Subtype.ext (congrArg M₂.t2 (faceBij_t1 h1 h2 x₁ x₂ hL ⟨w, hw⟩))
            rw [hEq]
            exact hc_R2_flip (ψ ⟨w, hw⟩)
          · have hw1 : ¬ M₁.SameFace x₁ (M₁.t1 w) := fun h => hw (h.trans (M₁.sameFace_t1 w).symm)
            simp only [hMap, hw, hw1, ↓reduceDIte]
            have h1' := (hc (inL ⟨w, hw⟩)).2.1
            rwa [hT1L] at h1'
        · have h2' := (hc (hMap w)).2.2; rwa [hhMap_t2] at h2'
      · let c₂ : Fin M₂.F → Bool := fun u =>
          if hu : M₂.SameFace x₂ u then !c (inR ⟨M₂.t2 u, hS₂.1 u hu⟩) else c (inR ⟨u, hu⟩)
        refine ⟨c₂, fun u => ?_⟩
        refine ⟨?_, ?_, ?_⟩
        · by_cases hu : M₂.SameFace x₂ u
          · have hu0 : M₂.SameFace x₂ (M₂.t0 u) := hu.trans (M₂.sameFace_t0 u)
            simp only [c₂, hu, hu0, ↓reduceDIte]
            have hEq : inR ⟨M₂.t2 (M₂.t0 u), hS₂.1 _ hu0⟩ = P.t0 (inR ⟨M₂.t2 u, hS₂.1 u hu⟩) := by
              rw [hT0R]; congr 1; exact Subtype.ext (h2.t0_t2 u).symm
            rw [hEq]
            exact fun h => (hc (inR ⟨M₂.t2 u, hS₂.1 u hu⟩)).1 (Bool.not_inj h)
          · have hu0 : ¬ M₂.SameFace x₂ (M₂.t0 u) := fun h => hu (h.trans (M₂.sameFace_t0 u).symm)
            simp only [c₂, hu, hu0, ↓reduceDIte]
            have h0 := (hc (inR ⟨u, hu⟩)).1; rwa [hT0R] at h0
        · by_cases hu : M₂.SameFace x₂ u
          · have hu1 : M₂.SameFace x₂ (M₂.t1 u) := hu.trans (M₂.sameFace_t1 u)
            simp only [c₂, hu, hu1, ↓reduceDIte]
            exact fun h => hc_R2_flip ⟨u, hu⟩ (Bool.not_inj h)
          · have hu1 : ¬ M₂.SameFace x₂ (M₂.t1 u) := fun h => hu (h.trans (M₂.sameFace_t1 u).symm)
            simp only [c₂, hu, hu1, ↓reduceDIte]
            have h1' := (hc (inR ⟨u, hu⟩)).2.1; rwa [hT1R] at h1'
        · by_cases hu : M₂.SameFace x₂ u
          · have hu2 : ¬ M₂.SameFace x₂ (M₂.t2 u) := hS₂.1 u hu
            simp only [c₂, hu, hu2, ↓reduceDIte]
            cases c (inR ⟨M₂.t2 u, hu2⟩) <;> decide
          · by_cases hu2 : M₂.SameFace x₂ (M₂.t2 u)
            · simp only [c₂, hu, hu2, ↓reduceDIte]
              have hEq : (⟨M₂.t2 (M₂.t2 u), hS₂.1 _ hu2⟩ : R₂) = ⟨u, hu⟩ := Subtype.ext (h2.t2_t2 u)
              rw [hEq]
              cases c (inR ⟨u, hu⟩) <;> decide
            · simp only [c₂, hu, hu2, ↓reduceDIte]
              have h2' := (hc (inR ⟨u, hu⟩)).2.2; rwa [hT2R_out ⟨u, hu⟩ hu2] at h2'
    · rintro ⟨⟨c₁, hc₁⟩, ⟨c₂₀, hc₂₀⟩⟩
      let c₂ : Fin M₂.F → Bool := fun u => if c₂₀ x₂ = c₁ x₁ then !c₂₀ u else c₂₀ u
      have hc₂ : ∀ u, c₂ (M₂.t0 u) ≠ c₂ u ∧ c₂ (M₂.t1 u) ≠ c₂ u ∧ c₂ (M₂.t2 u) ≠ c₂ u := by
        intro u
        by_cases hfl : c₂₀ x₂ = c₁ x₁
        · simp only [c₂, hfl, ↓reduceIte]
          exact ⟨fun h => (hc₂₀ u).1 (Bool.not_inj h),
                 fun h => (hc₂₀ u).2.1 (Bool.not_inj h),
                 fun h => (hc₂₀ u).2.2 (Bool.not_inj h)⟩
        · simp only [c₂, hfl, ↓reduceIte]; exact hc₂₀ u
      have hc₂_base : c₂ x₂ = !c₁ x₁ := by
        dsimp only [c₂]
        cases h1x : c₁ x₁ <;> cases h2x : c₂₀ x₂ <;> simp
      have hψ_color : ∀ w : { z : Fin M₁.F // M₁.SameFace x₁ z }, c₂ (ψ w).1 = !c₁ w.1 := by
        let R_prop (a : Fin M₁.F) : Prop := ∀ ha : M₁.SameFace x₁ a, c₂ (ψ ⟨a, ha⟩).1 = !c₁ a
        have hne_not_local : ∀ a b : Bool, a ≠ b → a = !b := by decide
        have hstep_R : ∀ a b : Fin M₁.F, M₁.fStep a b → R_prop a → R_prop b := by
          rintro a _ (rfl | rfl) hRa hb
          · have ha : M₁.SameFace x₁ a := hb.trans (M₁.sameFace_t0 a).symm
            rw [faceBij_t0 h1 h2 x₁ x₂ hL ⟨a, ha⟩]
            rw [hne_not_local _ _ (hc₂ (ψ ⟨a, ha⟩).1).1, hRa ha, hne_not_local _ _ (hc₁ a).1]
          · have ha : M₁.SameFace x₁ a := hb.trans (M₁.sameFace_t1 a).symm
            rw [faceBij_t1 h1 h2 x₁ x₂ hL ⟨a, ha⟩]
            rw [hne_not_local _ _ (hc₂ (ψ ⟨a, ha⟩).1).2.1, hRa ha, hne_not_local _ _ (hc₁ a).2.1]
        have hfstep_symm : ∀ a b : Fin M₁.F, M₁.fStep a b → M₁.fStep b a := by
          rintro a _ (rfl | rfl)
          · exact Or.inl (h1.t0_t0 a).symm
          · exact Or.inr (h1.t1_t1 a).symm
        have hR_eqv : ∀ a b : Fin M₁.F, Relation.EqvGen M₁.fStep a b → (R_prop a ↔ R_prop b) := by
          intro a b hab
          induction hab with
          | refl _ => exact Iff.rfl
          | symm _ _ _ ih => exact ih.symm
          | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
          | rel u v huv => exact ⟨hstep_R u v huv, hstep_R v u (hfstep_symm u v huv)⟩
        have hR_x1 : R_prop x₁ := by
          intro hx
          have h0 : (ψ ⟨x₁, hx⟩).1 = x₂ := faceBij_apply_false h1 h2 x₁ x₂ hL ⟨0, h1.faceLength_pos x₁⟩
          rw [h0]; exact hc₂_base
        intro w
        exact (hR_eqv x₁ w.1 (sameFace_iff_eqvGen.mp w.2)).mp hR_x1 w.2
      let c : Fin P.F → Bool := fun z =>
        match e z with
        | Sum.inl p => c₁ p.1
        | Sum.inr p => c₂ p.1
      have hc_L : ∀ p : R₁, c (inL p) = c₁ p.1 := fun p => by simp [c, inL, e]
      have hc_R : ∀ p : R₂, c (inR p) = c₂ p.1 := fun p => by simp [c, inR, e]
      have hne_not : ∀ a b : Bool, a ≠ b → a = !b := by decide
      refine ⟨c, fun z => ?_⟩
      rcases hcases z with ⟨p, rfl⟩ | ⟨p, rfl⟩
      · refine ⟨?_, ?_, ?_⟩
        · rw [hT0L, hc_L, hc_L]; exact (hc₁ p.1).1
        · rw [hT1L, hc_L, hc_L]; exact (hc₁ p.1).2.1
        · by_cases h : M₁.SameFace x₁ (M₁.t2 p.1)
          · rw [hT2L_in p h, hc_R, hc_L]
            have h1' : c₂ (M₂.t2 (ψ ⟨M₁.t2 p.1, h⟩).1) = !c₂ (ψ ⟨M₁.t2 p.1, h⟩).1 :=
              hne_not _ _ (hc₂ _).2.2
            rw [h1', hψ_color ⟨M₁.t2 p.1, h⟩, Bool.not_not]
            exact (hc₁ p.1).2.2
          · rw [hT2L_out p h, hc_L, hc_L]; exact (hc₁ p.1).2.2
      · refine ⟨?_, ?_, ?_⟩
        · rw [hT0R, hc_R, hc_R]; exact (hc₂ p.1).1
        · rw [hT1R, hc_R, hc_R]; exact (hc₂ p.1).2.1
        · by_cases h : M₂.SameFace x₂ (M₂.t2 p.1)
          · let w := ψ.symm ⟨M₂.t2 p.1, h⟩
            have hcw : c₁ w.1 = c₂ p.1 := by
              have h1' : c₂ (M₂.t2 p.1) = !c₂ p.1 := hne_not _ _ (hc₂ p.1).2.2
              have h2' := hψ_color w
              dsimp only [w] at h2'
              rw [Equiv.apply_symm_apply] at h2'
              rw [h1'] at h2'
              exact (Bool.not_inj h2').symm
            by_cases h' : M₁.SameFace x₁ (M₁.t2 w.1)
            · rw [hT2R_toR p h h', hc_R, hc_R]
              have h1' : c₂ (M₂.t2 (ψ ⟨M₁.t2 w.1, h'⟩).1) = !c₂ (ψ ⟨M₁.t2 w.1, h'⟩).1 :=
                hne_not _ _ (hc₂ _).2.2
              rw [h1', hψ_color ⟨M₁.t2 w.1, h'⟩, Bool.not_not, ← hcw]
              exact (hc₁ w.1).2.2
            · rw [hT2R_toL p h h', hc_L, hc_R, ← hcw]
              exact (hc₁ w.1).2.2
          · rw [hT2R_out p h, hc_R, hc_R]; exact (hc₂ p.1).2.2
  exact ⟨hP_closed, hχ, horient⟩

/-- Pasting two closed maps along a face of equal length (with the second face simple) yields a
closed map. -/
theorem pasteFace_isClosed (h1 : M₁.IsClosed) (h2 : M₂.IsClosed)
    (hL : M₁.faceLength x₁ = M₂.faceLength x₂) (hS₂ : M₂.IsSimpleFace x₂) :
    (M₁.pasteFace M₂ x₁ x₂ h1 h2 hL hS₂).IsClosed :=
  (pasteFace_properties h1 h2 hL hS₂).1

/-- Pasting two closed maps along a face of equal length gives Euler characteristic
`χ₁ + χ₂ - 2`. -/
theorem eulerChar_pasteFace (h1 : M₁.IsClosed) (h2 : M₂.IsClosed)
    (hL : M₁.faceLength x₁ = M₂.faceLength x₂) (hS₂ : M₂.IsSimpleFace x₂) :
    (M₁.pasteFace M₂ x₁ x₂ h1 h2 hL hS₂).eulerChar = M₁.eulerChar + M₂.eulerChar - 2 :=
  (pasteFace_properties h1 h2 hL hS₂).2.1

/-- Pasting two closed maps along a face of equal length is orientable if and only if both
maps are orientable. -/
theorem isOrientable_pasteFace_iff (h1 : M₁.IsClosed) (h2 : M₂.IsClosed)
    (hL : M₁.faceLength x₁ = M₂.faceLength x₂) (hS₂ : M₂.IsSimpleFace x₂) :
    (M₁.pasteFace M₂ x₁ x₂ h1 h2 hL hS₂).IsOrientable ↔ M₁.IsOrientable ∧ M₂.IsOrientable :=
  (pasteFace_properties h1 h2 hL hS₂).2.2

/-- Every face of `M₁` other than `x₁` keeps its `faceStep` under `pasteFace`. -/
theorem pasteFace_faceStep_L (h1 : M₁.IsClosed) (h2 : M₂.IsClosed)
    (hL : M₁.faceLength x₁ = M₂.faceLength x₂) (hS₂ : M₂.IsSimpleFace x₂)
    (z : Fin M₁.F) (hz : ¬ M₁.SameFace x₁ z) :
    (M₁.pasteFace M₂ x₁ x₂ h1 h2 hL hS₂).faceStep (pasteInL M₁ M₂ x₁ x₂ h1 h2 hL hS₂ z hz) =
      pasteInL M₁ M₂ x₁ x₂ h1 h2 hL hS₂ (M₁.faceStep z)
        (fun h => hz (h.trans (M₁.sameFace_faceStep z).symm)) := by
  unfold faceStep
  rw [pasteFace_t0_L, pasteFace_t1_L]

/-- Every face of `M₁` other than `x₁` keeps its `faceLength` under `pasteFace`. -/
theorem pasteFace_faceLength_L (h1 : M₁.IsClosed) (h2 : M₂.IsClosed)
    (hL : M₁.faceLength x₁ = M₂.faceLength x₂) (hS₂ : M₂.IsSimpleFace x₂)
    (z : Fin M₁.F) (hz : ¬ M₁.SameFace x₁ z) :
    (M₁.pasteFace M₂ x₁ x₂ h1 h2 hL hS₂).faceLength (pasteInL M₁ M₂ x₁ x₂ h1 h2 hL hS₂ z hz) =
      M₁.faceLength z := by
  have hiter : ∀ n, (M₁.pasteFace M₂ x₁ x₂ h1 h2 hL hS₂).faceStep^[n]
      (pasteInL M₁ M₂ x₁ x₂ h1 h2 hL hS₂ z hz) =
      pasteInL M₁ M₂ x₁ x₂ h1 h2 hL hS₂ (M₁.faceStep^[n] z)
        (fun h => hz (h.trans (M₁.sameFace_faceStep_iterate z n).symm)) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, pasteFace_faceStep_L]
      have hsucc : M₁.faceStep (M₁.faceStep^[n] z) = M₁.faceStep^[n + 1] z :=
        (Function.iterate_succ_apply' M₁.faceStep n z).symm
      congr 1
  have hinj : ∀ a b ha hb,
      pasteInL M₁ M₂ x₁ x₂ h1 h2 hL hS₂ a ha = pasteInL M₁ M₂ x₁ x₂ h1 h2 hL hS₂ b hb → a = b := by
    intro a b ha hb h
    exact congrArg Subtype.val (Sum.inl.inj ((pasteEquiv M₁ M₂ x₁ x₂).symm.injective h))
  unfold faceLength
  rw [Function.minimalPeriod_eq_minimalPeriod_iff]
  intro n
  change (M₁.pasteFace M₂ x₁ x₂ h1 h2 hL hS₂).faceStep^[n] _ = _ ↔ M₁.faceStep^[n] z = z
  rw [hiter n]
  exact ⟨fun h => hinj _ _ _ _ h, fun h => by congr 1⟩

end PasteFace

end Map

end

end MinorDecomp
