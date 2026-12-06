module

public import MinorDecomp.Maps.ChangeSurface
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Logic.Equiv.Sum

/-!
# Classification of closed surfaces

This file proves the basic invariants and realization theorems for closed surfaces represented by
combinatorial maps:

- `Map.sphere`: a 4-flag single-edge map of the sphere (`IsClosed`, `eulerChar = 2`, `IsOrientable`).
- `Map.eulerChar_le_two`: every closed map has `eulerChar ≤ 2`.
- `Map.even_eulerChar_of_isOrientable`: every orientable closed map has even `eulerChar`.
- `Map.isOrientable_of_eulerChar_eq_two`: every closed map with `eulerChar = 2` is orientable.
-/

namespace MinorDecomp

public section

namespace Map

/-! ## 1. The sphere map and existence of all closed surfaces -/

/-- A 4-flag closed map of the sphere (a single edge joining two vertices of degree 1). -/
abbrev sphere : Map where
  F := 4
  t0 z := match z.1 with
    | 0 => ⟨1, by omega⟩
    | 1 => ⟨0, by omega⟩
    | 2 => ⟨3, by omega⟩
    | _ => ⟨2, by omega⟩
  t1 z := match z.1 with
    | 0 => ⟨2, by omega⟩
    | 1 => ⟨3, by omega⟩
    | 2 => ⟨0, by omega⟩
    | _ => ⟨1, by omega⟩
  t2 z := match z.1 with
    | 0 => ⟨2, by omega⟩
    | 1 => ⟨3, by omega⟩
    | 2 => ⟨0, by omega⟩
    | _ => ⟨1, by omega⟩

/-- `Map.sphere` is a closed map. -/
theorem sphere_isClosed : sphere.IsClosed := by
  refine ⟨by decide, ?_, ?_, ?_, ?_⟩
  · intro z; fin_cases z <;> decide
  · intro z; fin_cases z <;> decide
  · intro z; fin_cases z <;> decide
  · have hto : ∀ z : Fin sphere.F, Relation.EqvGen sphere.step z ⟨0, by decide⟩ := by
      intro z
      fin_cases z
      · exact Relation.EqvGen.refl _
      · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
      · exact Relation.EqvGen.rel _ _ (Or.inr (Or.inl rfl))
      · exact Relation.EqvGen.trans _ ⟨2, by decide⟩ _
          (Relation.EqvGen.rel _ _ (Or.inl rfl))
          (Relation.EqvGen.rel _ _ (Or.inr (Or.inl rfl)))
    intro a b
    exact Relation.EqvGen.trans _ ⟨0, by decide⟩ _ (hto a) (hto b).symm

/-- `Map.sphere` has Euler characteristic `2`. -/
theorem eulerChar_sphere : sphere.eulerChar = 2 := by
  have hV : Nat.card (Quot sphere.vStep) = 2 := by
    let cls : Fin 4 → Fin 2 := fun z => ⟨z.1 % 2, by omega⟩
    refine card_quot_fin_eq cls ?_ ?_ ?_
    · intro k; fin_cases k
      · exact ⟨⟨0, by decide⟩, rfl⟩
      · exact ⟨⟨1, by decide⟩, rfl⟩
    · intro a b hab
      rcases hab with rfl | rfl <;> fin_cases a <;> decide
    · intro a b hab
      fin_cases a <;> fin_cases b <;> simp [cls] at hab
      · exact Relation.EqvGen.refl _
      · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
      · exact Relation.EqvGen.refl _
      · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
      · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
      · exact Relation.EqvGen.refl _
      · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
      · exact Relation.EqvGen.refl _
  have hE : Nat.card (Quot sphere.eStep) = 1 := by
    have hF := sphere.F_eq_four_mul_edges sphere_isClosed
    change 4 = 4 * Nat.card (Quot sphere.eStep) at hF
    omega
  have hF : Nat.card (Quot sphere.fStep) = 1 := by
    let cls : Fin 4 → Fin 1 := fun _ => ⟨0, by decide⟩
    have hto : ∀ z : Fin sphere.F, Relation.EqvGen sphere.fStep z ⟨0, by decide⟩ := by
      intro z
      fin_cases z
      · exact Relation.EqvGen.refl _
      · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
      · exact Relation.EqvGen.rel _ _ (Or.inr rfl)
      · exact Relation.EqvGen.trans _ ⟨2, by decide⟩ _
          (Relation.EqvGen.rel _ _ (Or.inl rfl))
          (Relation.EqvGen.rel _ _ (Or.inr rfl))
    exact card_quot_fin_eq cls (fun k => ⟨⟨0, by decide⟩, Subsingleton.elim _ _⟩)
      (fun _ _ _ => rfl)
      (fun a b _ => Relation.EqvGen.trans _ ⟨0, by decide⟩ _ (hto a) (hto b).symm)
  unfold eulerChar
  rw [hV, hE, hF]
  rfl

/-- `Map.sphere` is orientable. -/
theorem isOrientable_sphere : sphere.IsOrientable :=
  ⟨fun z => z.1 == 1 || z.1 == 2, fun z => by fin_cases z <;> decide⟩

/-! ## 2. Helper lemmas for edge contraction and permutation signs -/

section ContractionHelpers

/-- Deleting the two flags `{x, M.t2 x}` from a vertex of degree `≥ 2` (`M.t1 x ≠ M.t2 x`) leaves
all remaining flags of that vertex connected by `(t1, t2)`-steps inside the complement, and any
valid 2-coloring of the complement assigns opposite colors to `M.t1 x` and `M.t1 (M.t2 x)`. -/
theorem vertex_remove_t2_pair {M : Map} (hM : M.IsClosed) (x : Fin M.F)
    (hne : M.t1 x ≠ M.t2 x) :
    let S := { z : Fin M.F // z ≠ x ∧ z ≠ M.t2 x }
    let sStep : S → S → Prop := fun a b => b.1 = M.t1 a.1 ∨ b.1 = M.t2 a.1
    have h1S : M.t1 x ≠ x ∧ M.t1 x ≠ M.t2 x := ⟨hM.t1_ne x, hne⟩
    have h2S : M.t1 (M.t2 x) ≠ x ∧ M.t1 (M.t2 x) ≠ M.t2 x :=
      ⟨fun h => hne (hM.t1_injective (by rw [hM.t1_t1]; exact h.symm)), hM.t1_ne (M.t2 x)⟩
    (∀ z : S, M.SameVertex x z.1 → Relation.EqvGen sStep z ⟨M.t1 x, h1S⟩) ∧
    (∀ c : S → Bool, (∀ a b : S, sStep a b → c b ≠ c a) →
      c ⟨M.t1 x, h1S⟩ ≠ c ⟨M.t1 (M.t2 x), h2S⟩) := by
  intro S sStep h1S h2S
  let d := Function.minimalPeriod M.vertexStep x
  have hd_pos : 0 < d := hM.vertexStep_pos_period x
  have hd_ge2 : 2 ≤ d := by
    by_contra hlt
    have hd1 : d = 1 := by omega
    have hper : M.vertexStep^[1] x = x := by rw [← hd1]; exact Function.iterate_minimalPeriod
    rw [Function.iterate_one] at hper
    exact hne (hM.t2_injective (by rw [hM.t2_t2]; exact hper))
  have hmem1 : ∀ j, 1 ≤ j → j < d → M.vertexStep^[j] x ≠ x ∧ M.vertexStep^[j] x ≠ M.t2 x := by
    intro j hj1 hjd
    refine ⟨?_, ?_⟩
    · intro h
      have := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hjd hd_pos).mp h
      omega
    · intro h
      have hj_eq : j = (j - 1) + 1 := by omega
      rw [hj_eq, Function.iterate_succ_apply'] at h
      have h' : M.t1 (M.vertexStep^[j - 1] x) = x := hM.t2_injective h
      exact hM.not_sameVertexOrbit_t1 x ⟨j - 1, hM.t1_injective (by rw [h', hM.t1_t1])⟩
  have hmem2 : ∀ j, j < d - 1 → M.t1 (M.vertexStep^[j] x) ≠ x ∧ M.t1 (M.vertexStep^[j] x) ≠ M.t2 x := by
    intro j hj
    refine ⟨?_, ?_⟩
    · intro h
      exact hM.not_sameVertexOrbit_t1 x ⟨j, hM.t1_injective (by rw [h, hM.t1_t1])⟩
    · intro h
      have h1 : M.vertexStep^[j + 1] x = x := by
        rw [Function.iterate_succ_apply']; change M.t2 (M.t1 _) = x; rw [h, hM.t2_t2]
      have := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (by omega : j + 1 < d) hd_pos).mp h1
      omega
  have hend : M.vertexStep^[d - 1] x = M.t1 (M.t2 x) := by
    have hd1 : d - 1 + 1 = d := by omega
    have hper : M.vertexStep^[d - 1 + 1] x = x := by rw [hd1]; exact Function.iterate_minimalPeriod
    rw [Function.iterate_succ_apply'] at hper
    have h1 : M.t1 (M.vertexStep^[d - 1] x) = M.t2 x := hM.t2_injective (by rw [hM.t2_t2]; exact hper)
    exact hM.t1_injective (by rw [h1, hM.t1_t1])
  have hpath : ∀ j (hj1 : 1 ≤ j) (hjd : j < d),
      Relation.EqvGen sStep ⟨M.t1 x, h1S⟩ ⟨M.vertexStep^[j] x, hmem1 j hj1 hjd⟩ := by
    intro j
    induction j with
    | zero => intro h; omega
    | succ j ih =>
      intro hj1 hjd
      by_cases hj0 : j = 0
      · subst hj0
        exact Relation.EqvGen.rel _ _ (Or.inr rfl)
      · have hj1' : 1 ≤ j := by omega
        have hstep1 : sStep ⟨M.vertexStep^[j] x, hmem1 j hj1' (by omega)⟩
            ⟨M.t1 (M.vertexStep^[j] x), hmem2 j (by omega)⟩ := Or.inl rfl
        have hstep2 : sStep ⟨M.t1 (M.vertexStep^[j] x), hmem2 j (by omega)⟩
            ⟨M.vertexStep^[j + 1] x, hmem1 (j + 1) hj1 hjd⟩ :=
          Or.inr (by dsimp only; rw [Function.iterate_succ_apply']; rfl)
        exact Relation.EqvGen.trans _ _ _ (ih hj1' (by omega))
          (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hstep1) (Relation.EqvGen.rel _ _ hstep2))
  constructor
  · rintro ⟨z, hzS⟩ hzv
    rcases hM.sameVertex_iff_orbits.mp hzv with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · let r := k % d
      have hr : r < d := Nat.mod_lt k hd_pos
      have hmod : M.vertexStep^[r] x = M.vertexStep^[k] x := Function.iterate_mod_minimalPeriod_eq
      have hr1 : 1 ≤ r := by
        by_contra h0; have hr0 : r = 0 := by omega
        rw [hr0] at hmod; exact hzS.1 hmod.symm
      have hEq : (⟨M.vertexStep^[k] x, hzS⟩ : S) = ⟨M.vertexStep^[r] x, hmem1 r hr1 hr⟩ :=
        Subtype.ext hmod.symm
      rw [hEq]
      exact (hpath r hr1 hr).symm
    · have h1 : M.t1 (M.vertexStep^[k] (M.t1 x)) = (M.t1 ∘ M.t2)^[k] x := by
        change M.t1 ((M.t2 ∘ M.t1)^[k] (M.t1 x)) = (M.t1 ∘ M.t2)^[k] x
        rw [DihedralPair.left_iterate_comp M.t1 M.t2 k (M.t1 x), hM.t1_t1]
      obtain ⟨m, hm⟩ := DihedralPair.inv_in_orbit hM.t1_involutive hM.t2_involutive x k
      have hz_eq : M.vertexStep^[k] (M.t1 x) = M.t1 (M.vertexStep^[m] x) := by
        have h' : M.t1 (M.vertexStep^[k] (M.t1 x)) = M.vertexStep^[m] x := h1.trans hm.symm
        exact hM.t1_injective (by rw [h', hM.t1_t1])
      let r := m % d
      have hr : r < d := Nat.mod_lt m hd_pos
      have hmod : M.vertexStep^[r] x = M.vertexStep^[m] x := Function.iterate_mod_minimalPeriod_eq
      have hz_eq' : M.vertexStep^[k] (M.t1 x) = M.t1 (M.vertexStep^[r] x) :=
        hz_eq.trans (congrArg M.t1 hmod.symm)
      have hr_lt : r < d - 1 := by
        by_contra hge; have hrd : r = d - 1 := by omega
        rw [hrd, hend, hM.t1_t1] at hz_eq'
        exact hzS.2 hz_eq'
      have hEq : (⟨M.vertexStep^[k] (M.t1 x), hzS⟩ : S) =
          ⟨M.t1 (M.vertexStep^[r] x), hmem2 r hr_lt⟩ := Subtype.ext hz_eq'
      rw [hEq]
      by_cases hr0 : r = 0
      · have hEq0 : (⟨M.t1 (M.vertexStep^[r] x), hmem2 r hr_lt⟩ : S) = ⟨M.t1 x, h1S⟩ :=
          Subtype.ext (by dsimp only; rw [hr0]; rfl)
        rw [hEq0]; exact Relation.EqvGen.refl _
      · have hstep : sStep ⟨M.vertexStep^[r] x, hmem1 r (by omega) hr⟩
            ⟨M.t1 (M.vertexStep^[r] x), hmem2 r hr_lt⟩ := Or.inl rfl
        exact Relation.EqvGen.trans _ ⟨M.vertexStep^[r] x, hmem1 r (by omega) hr⟩ _
          (Relation.EqvGen.rel _ _ hstep).symm (hpath r (by omega) hr).symm
  · intro c hc
    have hcol : ∀ j (hj1 : 1 ≤ j) (hjd : j < d),
        c ⟨M.vertexStep^[j] x, hmem1 j hj1 hjd⟩ ≠ c ⟨M.t1 x, h1S⟩ := by
      intro j
      induction j with
      | zero => intro h; omega
      | succ j ih =>
        intro hj1 hjd
        by_cases hj0 : j = 0
        · subst hj0
          exact hc ⟨M.t1 x, h1S⟩ ⟨M.vertexStep^[1] x, hmem1 1 (le_refl _) hjd⟩ (Or.inr rfl)
        · have hj1' : 1 ≤ j := by omega
          have ha := hc ⟨M.vertexStep^[j] x, hmem1 j hj1' (by omega)⟩
            ⟨M.t1 (M.vertexStep^[j] x), hmem2 j (by omega)⟩ (Or.inl rfl)
          have hb := hc ⟨M.t1 (M.vertexStep^[j] x), hmem2 j (by omega)⟩
            ⟨M.vertexStep^[j + 1] x, hmem1 (j + 1) hj1 hjd⟩
            (Or.inr (by dsimp only; rw [Function.iterate_succ_apply']; rfl))
          rw [bool_ne2 ha hb]
          exact ih hj1' (by omega)
    have hlast := hcol (d - 1) (by omega) (by omega)
    have hEq : (⟨M.vertexStep^[d - 1] x, hmem1 (d - 1) (by omega) (by omega)⟩ : S) =
        ⟨M.t1 (M.t2 x), h2S⟩ := Subtype.ext hend
    rw [hEq] at hlast
    exact hlast.symm

/-- Contracting a pendant non-loop edge `x` (`M.t1 x = M.t2 x`, `¬ M.SameVertex x (M.t0 x)`) in a
closed map with at least 2 edges produces a closed map with `E - 1` edges, the same Euler
characteristic, and the same orientability. -/
private theorem contract_pendant {M : Map} (hM : M.IsClosed) (x : Fin M.F)
    (hnl : ¬ M.SameVertex x (M.t0 x)) (hpend : M.t1 x = M.t2 x)
    (hE2 : 2 ≤ Nat.card (Quot M.eStep)) :
    ∃ M' : Map, M'.IsClosed ∧
      Nat.card (Quot M'.eStep) = Nat.card (Quot M.eStep) - 1 ∧
      M'.eulerChar = M.eulerChar ∧
      (M'.IsOrientable ↔ M.IsOrientable) := by
  classical
  let R := { z : Fin M.F // ¬ M.SameEdge x z }
  have hF_eq : M.F = 4 * Nat.card (Quot M.eStep) := M.F_eq_four_mul_edges hM
  -- The 4 flags of edge `x` are `{x, t0 x, t2 x, t0 (t2 x)}`.
  have hse_x : M.SameEdge x x := M.sameEdge_refl x
  have hse_t0 : M.SameEdge x (M.t0 x) := M.sameEdge_t0 x
  have hse_t2 : M.SameEdge x (M.t2 x) := M.sameEdge_t2 x
  have hse_t02 : M.SameEdge x (M.t0 (M.t2 x)) := (M.sameEdge_t2 x).trans (M.sameEdge_t0 _)
  have hpend2 : M.t1 (M.t2 x) = x := by rw [← hpend, hM.t1_t1]
  have hnot_pend_other : M.t1 (M.t0 x) ≠ M.t0 (M.t2 x) := by
    intro hother
    have hother2 : M.t1 (M.t0 (M.t2 x)) = M.t0 x := by rw [← hother, hM.t1_t1]
    have hclosed : ∀ a b : Fin M.F, M.step a b → (M.SameEdge x a ↔ M.SameEdge x b) := by
      rintro a _ (rfl | rfl | rfl)
      · exact ⟨fun h => h.trans (M.sameEdge_t0 a), fun h => h.trans (M.sameEdge_t0 a).symm⟩
      · constructor
        · intro ha
          rcases (M.sameEdge_iff hM).mp ha with rfl | rfl | rfl | rfl
          · rw [hpend]; exact hse_t2
          · rw [hother]; exact hse_t02
          · rw [hpend2]; exact hse_x
          · rw [hother2]; exact hse_t0
        · intro ha
          rcases (M.sameEdge_iff hM).mp ha with h | h | h | h
          · rw [show a = M.t2 x from hM.t1_injective (by rw [h, hpend2])]; exact hse_t2
          · rw [show a = M.t0 (M.t2 x) from hM.t1_injective (by rw [h, hother2])]; exact hse_t02
          · rw [show a = x from hM.t1_injective (by rw [h, hpend])]; exact hse_x
          · rw [show a = M.t0 x from hM.t1_injective (by rw [h, hother])]; exact hse_t0
      · exact ⟨fun h => h.trans (M.sameEdge_t2 a), fun h => h.trans (M.sameEdge_t2 a).symm⟩
    have hall : ∀ z : Fin M.F, M.SameEdge x z := fun z =>
      (eqvGen_cls_eq (fun w => decide (M.SameEdge x w)) (fun a b hab => by
        simp [hclosed a b hab]) (hM.connected x z) |> fun h => by
          simpa [hse_x] using h.symm)
    have hE1 : Nat.card (Quot M.eStep) = 1 :=
      card_quot_fin_eq (fun _ : Fin M.F => (⟨0, by omega⟩ : Fin 1))
        (fun k => ⟨x, Subsingleton.elim _ _⟩) (fun _ _ _ => rfl)
        (fun a b _ => sameEdge_iff_eqvGen.mp ((hall a).symm.trans (hall b)))
    omega
  -- So `y₁ := M.t1 (M.t0 x)` and `y₃ := M.t1 (M.t0 (M.t2 x))` lie in `R` and are distinct.
  let y₁ := M.t1 (M.t0 x)
  let y₃ := M.t1 (M.t0 (M.t2 x))
  have hy₁R : ¬ M.SameEdge x y₁ := by
    intro h
    rcases (M.sameEdge_iff hM).mp h with h1 | h1 | h1 | h1
    · exact hnl ((M.sameVertex_t1 (M.t0 x)).trans (congrArg (Quot.mk M.vStep) h1)).symm
    · exact hM.t1_ne (M.t0 x) h1
    · exact hnl ((M.sameVertex_t2 x).trans ((M.sameVertex_t1 (M.t0 x)).trans (congrArg (Quot.mk M.vStep) h1)).symm)
    · exact hnot_pend_other h1
  have hy₃R : ¬ M.SameEdge x y₃ := by
    intro h
    rcases (M.sameEdge_iff hM).mp h with h1 | h1 | h1 | h1
    · have h' : M.SameVertex (M.t0 (M.t2 x)) x := (M.sameVertex_t1 _).trans (congrArg (Quot.mk M.vStep) h1)
      exact hnl (h'.symm.trans (by rw [hM.t0_t2]; exact (M.sameVertex_t2 _).symm))
    · exact hnot_pend_other (hM.t1_injective (by rw [hM.t1_t1]; exact h1.symm))
    · have h' : M.SameVertex (M.t0 (M.t2 x)) (M.t2 x) := (M.sameVertex_t1 _).trans (congrArg (Quot.mk M.vStep) h1)
      exact hnl ((M.sameVertex_t2 x).trans (h'.symm.trans (by rw [hM.t0_t2]; exact (M.sameVertex_t2 _).symm)))
    · exact hM.t1_ne (M.t0 (M.t2 x)) h1
  have hy₁_ne_y₃ : y₁ ≠ y₃ := fun h => by
    have h' := hM.t1_injective h
    exact hM.t2_ne x (hM.t0_injective h').symm
  have ht1_R : ∀ z : R, z.1 ≠ y₁ → z.1 ≠ y₃ → ¬ M.SameEdge x (M.t1 z.1) := by
    intro z h1 h3 hs
    rcases (M.sameEdge_iff hM).mp hs with h | h | h | h
    · exact z.2 (by rw [show z.1 = M.t2 x from hM.t1_injective (by rw [h, hpend2])]; exact hse_t2)
    · exact h1 (hM.t1_injective (by rw [h, hM.t1_t1]))
    · exact z.2 (by rw [show z.1 = x from hM.t1_injective (by rw [h, hpend])]; exact hse_x)
    · exact h3 (hM.t1_injective (by rw [h, hM.t1_t1]))
  have hcardR : Nat.card R + 4 = M.F := by
    have he4 : Nat.card { z : Fin M.F // M.SameEdge x z } = 4 := by
      let f : Fin 4 → { z : Fin M.F // M.SameEdge x z } := fun i =>
        match i.1 with
        | 0 => ⟨x, hse_x⟩
        | 1 => ⟨M.t0 x, hse_t0⟩
        | 2 => ⟨M.t2 x, hse_t2⟩
        | _ => ⟨M.t0 (M.t2 x), hse_t02⟩
      have hbij : Function.Bijective f := by
        refine ⟨?_, ?_⟩
        · intro a b hab
          have hval : (f a).1 = (f b).1 := congrArg Subtype.val hab
          fin_cases a <;> fin_cases b <;> dsimp only [f] at hval <;> try rfl
          all_goals exfalso
          · exact hM.t0_ne x hval.symm
          · exact hM.t2_ne x hval.symm
          · exact hM.t0_ne_t2 x (hM.t0_injective (by rw [hM.t0_t0]; exact hval))
          · exact hM.t0_ne x hval
          · exact hM.t0_ne_t2 x hval
          · exact hM.t2_ne x (hM.t0_injective hval).symm
          · exact hM.t2_ne x hval
          · exact hM.t0_ne_t2 x hval.symm
          · exact hM.t0_ne (M.t2 x) hval.symm
          · exact hM.t0_ne_t2 x (hM.t0_injective (by rw [hM.t0_t0]; exact hval.symm))
          · exact hM.t2_ne x (hM.t0_injective hval)
          · exact hM.t0_ne (M.t2 x) hval
        · rintro ⟨z, hz⟩
          rcases (M.sameEdge_iff hM).mp hz with rfl | rfl | rfl | rfl
          · exact ⟨⟨0, by omega⟩, rfl⟩
          · exact ⟨⟨1, by omega⟩, rfl⟩
          · exact ⟨⟨2, by omega⟩, rfl⟩
          · exact ⟨⟨3, by omega⟩, rfl⟩
      rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_fin]
    have hsum := Nat.card_congr (Equiv.sumCompl (M.SameEdge x))
    rw [card_sum_eq, he4, Nat.card_fin] at hsum
    change 4 + Nat.card R = M.F at hsum
    omega
  let e : Fin (Nat.card R) ≃ R := (Finite.equivFinOfCardEq rfl).symm
  let T0 : R → R := fun p => ⟨M.t0 p.1, fun h => p.2 (h.trans (M.sameEdge_t0 p.1).symm)⟩
  let T2 : R → R := fun p => ⟨M.t2 p.1, fun h => p.2 (h.trans (M.sameEdge_t2 p.1).symm)⟩
  let T1 : R → R := fun p =>
    if h1 : p.1 = y₁ then ⟨y₃, hy₃R⟩
    else if h3 : p.1 = y₃ then ⟨y₁, hy₁R⟩
    else ⟨M.t1 p.1, ht1_R p h1 h3⟩
  let M' : Map := ⟨Nat.card R, fun z => e.symm (T0 (e z)), fun z => e.symm (T1 (e z)), fun z => e.symm (T2 (e z))⟩
  let inR : R → Fin M'.F := fun p => e.symm p
  have hinR_surj : Function.Surjective inR := e.symm.surjective
  have hinR_inj : Function.Injective inR := e.symm.injective
  have hT0 : ∀ p : R, M'.t0 (inR p) = inR (T0 p) := fun p => by simp [M', inR]
  have hT1 : ∀ p : R, M'.t1 (inR p) = inR (T1 p) := fun p => by simp [M', inR]
  have hT2 : ∀ p : R, M'.t2 (inR p) = inR (T2 p) := fun p => by simp [M', inR]
  have hT1_y1 : T1 ⟨y₁, hy₁R⟩ = ⟨y₃, hy₃R⟩ := by simp [T1]
  have hT1_y3 : T1 ⟨y₃, hy₃R⟩ = ⟨y₁, hy₁R⟩ := by simp [T1, hy₁_ne_y₃.symm]
  have hT1_other : ∀ p : R, ∀ (h1 : p.1 ≠ y₁) (h3 : p.1 ≠ y₃), T1 p = ⟨M.t1 p.1, ht1_R p h1 h3⟩ :=
    fun p h1 h3 => by simp [T1, h1, h3]
  -- Vertex connectivity of `v(t0 x) \ {t0 x, t0 (t2 x)}` via `vertex_remove_t2_pair`.
  have hnot_pend_t2 : M.t1 (M.t0 x) ≠ M.t2 (M.t0 x) := by
    rw [← hM.t0_t2]; exact hnot_pend_other
  have hvr := vertex_remove_t2_pair hM (M.t0 x) hnot_pend_t2
  have hvr_to_R : ∀ z : Fin M.F, M.SameVertex (M.t0 x) z → z ≠ M.t0 x → z ≠ M.t2 (M.t0 x) → ¬ M.SameEdge x z := by
    intro z hzv h1 h2 hs
    rcases (M.sameEdge_iff hM).mp hs with rfl | rfl | rfl | rfl
    · exact hnl hzv.symm
    · exact h1 rfl
    · exact hnl ((M.sameVertex_t2 x).trans hzv.symm)
    · exact h2 (hM.t0_t2 x)
  have hvr_vStep : ∀ p : R, M.SameVertex (M.t0 x) p.1 →
      Relation.EqvGen M'.vStep (inR p) (inR ⟨y₁, hy₁R⟩) := by
    intro p hp
    have hpS : p.1 ≠ M.t0 x ∧ p.1 ≠ M.t2 (M.t0 x) :=
      ⟨fun h => p.2 (by rw [h]; exact hse_t0), fun h => p.2 (by rw [h, ← hM.t0_t2]; exact hse_t02)⟩
    have hrel := hvr.1 ⟨p.1, hpS⟩ hp
    let f : { z : Fin M.F // z ≠ M.t0 x ∧ z ≠ M.t2 (M.t0 x) } → Fin M'.F := fun q =>
      if hq : M.SameEdge x q.1 then inR ⟨y₁, hy₁R⟩ else inR ⟨q.1, hq⟩
    have hf_R : ∀ q : { z : Fin M.F // z ≠ M.t0 x ∧ z ≠ M.t2 (M.t0 x) },
        ∀ hq : ¬ M.SameEdge x q.1, f q = inR ⟨q.1, hq⟩ := fun q hq => by simp [f, hq]
    have hstep_v : ∀ a b : { z : Fin M.F // z ≠ M.t0 x ∧ z ≠ M.t2 (M.t0 x) },
        Relation.EqvGen (fun u v => v.1 = M.t1 u.1 ∨ v.1 = M.t2 u.1) a b → M.SameVertex a.1 b.1 :=
      fun a b h => eqvGen_cls_eq (fun (q : { z : Fin M.F // z ≠ M.t0 x ∧ z ≠ M.t2 (M.t0 x) }) => Quot.mk M.vStep q.1) (fun c d hcd => by
        rcases hcd with h1 | h1
        · rw [h1]; exact M.sameVertex_t1 c.1
        · rw [h1]; exact M.sameVertex_t2 c.1) h
    have hwalk : ∀ a b : { z : Fin M.F // z ≠ M.t0 x ∧ z ≠ M.t2 (M.t0 x) },
        Relation.EqvGen (fun u v => v.1 = M.t1 u.1 ∨ v.1 = M.t2 u.1) a b →
        M.SameVertex (M.t0 x) a.1 → Relation.EqvGen M'.vStep (f a) (f b) := by
      intro a b hab
      induction hab with
      | refl _ => intro _; exact Relation.EqvGen.refl _
      | symm u v huv ih => intro hv; exact (ih (hv.trans (hstep_v u v huv).symm)).symm
      | trans u v w huv _ ih1 ih2 => intro hu; exact Relation.EqvGen.trans _ _ _ (ih1 hu) (ih2 (hu.trans (hstep_v u v huv)))
      | rel u v huv =>
        intro hu
        have huR : ¬ M.SameEdge x u.1 := hvr_to_R u.1 hu u.2.1 u.2.2
        have hvR : ¬ M.SameEdge x v.1 := by
          rcases huv with h | h
          · exact hvr_to_R v.1 (hu.trans (by rw [h]; exact M.sameVertex_t1 u.1)) v.2.1 v.2.2
          · exact hvr_to_R v.1 (hu.trans (by rw [h]; exact M.sameVertex_t2 u.1)) v.2.1 v.2.2
        rw [hf_R u huR, hf_R v hvR]
        rcases huv with h | h
        · have hu1 : u.1 ≠ y₁ := fun heq => by
            rw [heq, hM.t1_t1] at h; exact v.2.1 h
          have hu3 : u.1 ≠ y₃ := fun heq => by
            rw [heq, hM.t1_t1] at h; exact v.2.2 (h.trans (hM.t0_t2 x))
          refine Relation.EqvGen.rel _ _ (Or.inl ?_)
          rw [hT1, hT1_other ⟨u.1, huR⟩ hu1 hu3]; congr 1; exact Subtype.ext h
        · refine Relation.EqvGen.rel _ _ (Or.inr ?_)
          rw [hT2]; congr 1; exact Subtype.ext h
    have hres := hwalk ⟨p.1, hpS⟩ ⟨y₁, hM.t1_ne (M.t0 x), hnot_pend_t2⟩ hrel hp
    rwa [hf_R _ p.2, hf_R _ hy₁R] at hres
  -- 1. Prove `M'.IsClosed`.
  have hM'_closed : M'.IsClosed := by
    refine ⟨by change 0 < Nat.card R; omega, ?_, ?_, ?_, ?_⟩
    · intro z
      obtain ⟨p, rfl⟩ := hinR_surj z
      refine ⟨?_, ?_, ?_⟩
      · rw [hT0 p, hT0]; congr 1; exact Subtype.ext (hM.t0_t0 p.1)
      · rw [hT1 p, hT1]
        by_cases h1 : p.1 = y₁
        · have hp : p = ⟨y₁, hy₁R⟩ := Subtype.ext h1; subst hp; rw [hT1_y1, hT1_y3]
        · by_cases h3 : p.1 = y₃
          · have hp : p = ⟨y₃, hy₃R⟩ := Subtype.ext h3; subst hp; rw [hT1_y3, hT1_y1]
          · rw [hT1_other p h1 h3,
              hT1_other _ (fun h => p.2 (by rw [hM.t1_injective h]; exact hse_t0))
                (fun h => p.2 (by rw [hM.t1_injective h]; exact hse_t02))]
            congr 1; exact Subtype.ext (hM.t1_t1 p.1)
      · rw [hT2 p, hT2]; congr 1; exact Subtype.ext (hM.t2_t2 p.1)
    · intro z
      obtain ⟨p, rfl⟩ := hinR_surj z
      refine ⟨?_, ?_, ?_⟩
      · rw [hT0]; intro heq; exact hM.t0_ne p.1 (congrArg Subtype.val (hinR_inj heq))
      · rw [hT1]
        by_cases h1 : p.1 = y₁
        · have hp : p = ⟨y₁, hy₁R⟩ := Subtype.ext h1; subst hp; rw [hT1_y1]
          intro heq; exact hy₁_ne_y₃ (congrArg Subtype.val (hinR_inj heq)).symm
        · by_cases h3 : p.1 = y₃
          · have hp : p = ⟨y₃, hy₃R⟩ := Subtype.ext h3; subst hp; rw [hT1_y3]
            intro heq; exact hy₁_ne_y₃ (congrArg Subtype.val (hinR_inj heq))
          · rw [hT1_other p h1 h3]
            intro heq; exact hM.t1_ne p.1 (congrArg Subtype.val (hinR_inj heq))
      · rw [hT2]; intro heq; exact hM.t2_ne p.1 (congrArg Subtype.val (hinR_inj heq))
    · intro z
      obtain ⟨p, rfl⟩ := hinR_surj z
      refine ⟨?_, ?_⟩
      · rw [hT2, hT0, hT0, hT2]; congr 1; exact Subtype.ext (hM.t0_t2 p.1)
      · rw [hT0, hT2]; intro heq; exact hM.t0_ne_t2 p.1 (congrArg Subtype.val (hinR_inj heq))
    · -- Connectedness of `M'`: map `Fin M.F → Fin M'.F` sending `{x, t0 x, t2 x, t0 (t2 x)}` to `inR y₁`.
      let g : Fin M.F → Fin M'.F := fun w =>
        if hw : M.SameEdge x w then inR ⟨y₁, hy₁R⟩ else inR ⟨w, hw⟩
      have hg_R : ∀ p : R, g p.1 = inR p := fun p => by simp [g, p.2]
      have hg_step : ∀ a b : Fin M.F, M.step a b → Relation.EqvGen M'.step (g a) (g b) := by
        rintro a _ (rfl | rfl | rfl)
        · by_cases ha : M.SameEdge x a
          · have ha0 : M.SameEdge x (M.t0 a) := ha.trans (M.sameEdge_t0 a)
            simp only [g, ha, ha0, ↓reduceDIte]; exact Relation.EqvGen.refl _
          · have ha0 : ¬ M.SameEdge x (M.t0 a) := fun h => ha (h.trans (M.sameEdge_t0 a).symm)
            simp only [g, ha, ha0, ↓reduceDIte]
            exact Relation.EqvGen.rel _ _ (Or.inl (hT0 ⟨a, ha⟩).symm)
        · by_cases ha : M.SameEdge x a
          · rcases (M.sameEdge_iff hM).mp ha with ha' | ha' | ha' | ha'
            · rw [ha']; simp only [g, hse_x, hpend, hse_t2, ↓reduceDIte]; exact Relation.EqvGen.refl _
            · rw [ha', show M.t1 (M.t0 x) = y₁ from rfl, hg_R ⟨y₁, hy₁R⟩]
              simp only [g, hse_t0, ↓reduceDIte]; exact Relation.EqvGen.refl _
            · rw [ha']; simp only [g, hse_t2, hpend2, hse_x, ↓reduceDIte]; exact Relation.EqvGen.refl _
            · rw [ha', show M.t1 (M.t0 (M.t2 x)) = y₃ from rfl, hg_R ⟨y₃, hy₃R⟩]
              simp only [g, hse_t02, ↓reduceDIte]
              exact Relation.EqvGen.rel _ _ (Or.inr (Or.inl (by rw [hT1, hT1_y1])))
          · by_cases h1 : a = y₁
            · subst h1; simp only [g, hy₁R, show M.t1 y₁ = M.t0 x from hM.t1_t1 _, hse_t0, ↓reduceDIte]
              exact Relation.EqvGen.refl _
            · by_cases h3 : a = y₃
              · subst h3; simp only [g, hy₃R, show M.t1 y₃ = M.t0 (M.t2 x) from hM.t1_t1 _, hse_t02, ↓reduceDIte]
                exact Relation.EqvGen.rel _ _ (Or.inr (Or.inl (by rw [hT1, hT1_y3])))
              · have ha1 : ¬ M.SameEdge x (M.t1 a) := ht1_R ⟨a, ha⟩ h1 h3
                simp only [g, ha, ha1, ↓reduceDIte]
                exact Relation.EqvGen.rel _ _ (Or.inr (Or.inl (by rw [hT1, hT1_other ⟨a, ha⟩ h1 h3])))
        · by_cases ha : M.SameEdge x a
          · have ha2 : M.SameEdge x (M.t2 a) := ha.trans (M.sameEdge_t2 a)
            simp only [g, ha, ha2, ↓reduceDIte]; exact Relation.EqvGen.refl _
          · have ha2 : ¬ M.SameEdge x (M.t2 a) := fun h => ha (h.trans (M.sameEdge_t2 a).symm)
            simp only [g, ha, ha2, ↓reduceDIte]
            exact Relation.EqvGen.rel _ _ (Or.inr (Or.inr (hT2 ⟨a, ha⟩).symm))
      intro z₁ z₂
      obtain ⟨p₁, rfl⟩ := hinR_surj z₁
      obtain ⟨p₂, rfl⟩ := hinR_surj z₂
      rw [← hg_R p₁, ← hg_R p₂]
      exact eqvGen_map_eqvGen g hg_step (hM.connected p₁.1 p₂.1)
  -- 2. Edge count `E' = E - 1`.
  have hE' : Nat.card (Quot M'.eStep) = Nat.card (Quot M.eStep) - 1 := by
    have hF' := M'.F_eq_four_mul_edges hM'_closed
    change Nat.card R = 4 * Nat.card (Quot M'.eStep) at hF'
    omega
  -- 3. Vertex count `V' = V - 1` (vertex `v(x) = {x, t2 x}` disappears).
  have hV' : Nat.card (Quot M'.vStep) + 1 = Nat.card (Quot M.vStep) := by
    let vx := Quot.mk M.vStep x
    have hvx_only : ∀ z : Fin M.F, M.SameVertex x z → z = x ∨ z = M.t2 x := by
      intro z hz
      have hinv : ∀ a b : Fin M.F, M.vStep a b → ((a = x ∨ a = M.t2 x) ↔ (b = x ∨ b = M.t2 x)) := by
        rintro a _ (rfl | rfl)
        · constructor
          · rintro (rfl | rfl)
            · exact Or.inr hpend
            · exact Or.inl hpend2
          · rintro (h | h)
            · exact Or.inr (hM.t1_injective (by rw [h, hpend2]))
            · exact Or.inl (hM.t1_injective (by rw [h, hpend]))
        · constructor
          · rintro (rfl | rfl)
            · exact Or.inr rfl
            · exact Or.inl (hM.t2_t2 x)
          · rintro (h | h)
            · exact Or.inr (hM.t2_injective (by rw [h, hM.t2_t2]))
            · exact Or.inl (hM.t2_injective h)
      have hres := eqvGen_cls_eq (fun w => decide (w = x ∨ w = M.t2 x))
        (fun a b hab => by simp [hinv a b hab]) (sameVertex_iff_eqvGen.mp hz)
      simpa using hres.symm
    let cls : Fin M'.F → { q : Quot M.vStep // q ≠ vx } := fun z =>
      ⟨Quot.mk M.vStep (e z).1, fun h => by
        rcases hvx_only (e z).1 h.symm with h1 | h2
        · exact (e z).2 (by rw [h1]; exact hse_x)
        · exact (e z).2 (by rw [h2]; exact hse_t2)⟩
    have hcls : ∀ p : R, (cls (inR p)).1 = Quot.mk M.vStep p.1 := fun p => by simp [cls, inR]
    have hsurj : Function.Surjective cls := by
      rintro ⟨q, hq⟩
      obtain ⟨w, rfl⟩ := Quot.exists_rep q
      by_cases hw : M.SameEdge x w
      · rcases (M.sameEdge_iff hM).mp hw with rfl | rfl | rfl | rfl
        · exact absurd rfl hq
        · refine ⟨inR ⟨y₁, hy₁R⟩, Subtype.ext ?_⟩
          rw [hcls]; exact (M.sameVertex_t1 (M.t0 x)).symm
        · exact absurd (M.sameVertex_t2 x).symm hq
        · refine ⟨inR ⟨y₃, hy₃R⟩, Subtype.ext ?_⟩
          rw [hcls]; exact (M.sameVertex_t1 _).symm
      · exact ⟨inR ⟨w, hw⟩, Subtype.ext (hcls ⟨w, hw⟩)⟩
    have hinv : ∀ a b, M'.vStep a b → cls a = cls b := by
      intro a b hab
      obtain ⟨p, rfl⟩ := hinR_surj a
      rcases hab with rfl | rfl
      · rw [hT1]; apply Subtype.ext; rw [hcls, hcls]
        by_cases h1 : p.1 = y₁
        · have hp : p = ⟨y₁, hy₁R⟩ := Subtype.ext h1; subst hp; rw [hT1_y1]
          have h2 : M.SameVertex (M.t0 x) (M.t0 (M.t2 x)) := by
            rw [hM.t0_t2]; exact M.sameVertex_t2 (M.t0 x)
          exact (M.sameVertex_t1 (M.t0 x)).symm.trans (h2.trans (M.sameVertex_t1 _))
        · by_cases h3 : p.1 = y₃
          · have hp : p = ⟨y₃, hy₃R⟩ := Subtype.ext h3; subst hp; rw [hT1_y3]
            have h2 : M.SameVertex (M.t0 (M.t2 x)) (M.t0 x) := by
              rw [hM.t0_t2]; exact (M.sameVertex_t2 (M.t0 x)).symm
            exact (M.sameVertex_t1 _).symm.trans (h2.trans (M.sameVertex_t1 (M.t0 x)))
          · rw [hT1_other p h1 h3]; exact M.sameVertex_t1 p.1
      · rw [hT2]; apply Subtype.ext; rw [hcls, hcls]; exact M.sameVertex_t2 p.1
    have hconn : ∀ a b, cls a = cls b → Relation.EqvGen M'.vStep a b := by
      intro a b hab
      obtain ⟨p₁, rfl⟩ := hinR_surj a
      obtain ⟨p₂, rfl⟩ := hinR_surj b
      have hsv : M.SameVertex p₁.1 p₂.1 := by
        have := congrArg Subtype.val hab; rwa [hcls, hcls] at this
      by_cases hp1 : M.SameVertex (M.t0 x) p₁.1
      · exact Relation.EqvGen.trans _ (inR ⟨y₁, hy₁R⟩) _
          (hvr_vStep p₁ hp1) (hvr_vStep p₂ (hp1.trans hsv)).symm
      · have hwalk : ∀ u v : Fin M.F, Relation.EqvGen M.vStep u v →
            ¬ M.SameVertex x u → ¬ M.SameVertex (M.t0 x) u →
            ∀ (hu : ¬ M.SameEdge x u) (hv : ¬ M.SameEdge x v),
            Relation.EqvGen M'.vStep (inR ⟨u, hu⟩) (inR ⟨v, hv⟩) := by
          intro u v hw
          induction hw with
          | refl _ => intro _ _ _ _; exact Relation.EqvGen.refl _
          | symm c d hcd ih =>
            intro h1 h2 hd hc
            exact (ih (fun h => h1 (h.trans (Quot.eqvGen_sound hcd)))
              (fun h => h2 (h.trans (Quot.eqvGen_sound hcd))) hc hd).symm
          | trans c d g hcd _ ih1 ih2 =>
            intro h1 h2 hc hg
            have hd1 : ¬ M.SameVertex x d := fun h => h1 (h.trans (Quot.eqvGen_sound hcd).symm)
            have hd2 : ¬ M.SameVertex (M.t0 x) d := fun h => h2 (h.trans (Quot.eqvGen_sound hcd).symm)
            have hdR : ¬ M.SameEdge x d := by
              intro hs
              rcases (M.sameEdge_iff hM).mp hs with hd' | hd' | hd' | hd'
              · exact hd1 (by rw [hd']; exact M.sameVertex_refl _)
              · exact hd2 (by rw [hd']; exact M.sameVertex_refl _)
              · exact hd1 (by rw [hd']; exact M.sameVertex_t2 x)
              · exact hd2 (by rw [hd', hM.t0_t2]; exact M.sameVertex_t2 _)
            exact Relation.EqvGen.trans _ _ _ (ih1 h1 h2 hc hdR) (ih2 hd1 hd2 hdR hg)
          | rel c d hcd =>
            intro _ h2 hc hd
            rcases hcd with rfl | rfl
            · have hc1 : c ≠ y₁ := fun h => h2 (by rw [h]; exact M.sameVertex_t1 _)
              have hc3 : c ≠ y₃ := fun h => h2 (by
                rw [h]; exact (M.sameVertex_t2 (M.t0 x)).trans (by rw [← hM.t0_t2]; exact M.sameVertex_t1 _))
              refine Relation.EqvGen.rel _ _ (Or.inl ?_)
              rw [hT1, hT1_other ⟨c, hc⟩ hc1 hc3]
            · refine Relation.EqvGen.rel _ _ (Or.inr ?_)
              rw [hT2]
        have hnx : ¬ M.SameVertex x p₁.1 := fun h => by
          rcases hvx_only p₁.1 h with h1 | h2
          · exact p₁.2 (by rw [h1]; exact hse_x)
          · exact p₁.2 (by rw [h2]; exact hse_t2)
        exact hwalk p₁.1 p₂.1 (sameVertex_iff_eqvGen.mp hsv) hnx hp1 p₁.2 p₂.2
    rw [card_quot_eq_of_cls cls hsurj hinv hconn, ← card_option_eq { q : Quot M.vStep // q ≠ vx }]
    exact Nat.card_congr (Equiv.optionSubtypeNe vx)
  -- 4. Face count `F' = F`.
  have hF' : Nat.card (Quot M'.fStep) = Nat.card (Quot M.fStep) := by
    let cls : Fin M'.F → Quot M.fStep := fun z => Quot.mk M.fStep (e z).1
    have hcls : ∀ p : R, cls (inR p) = Quot.mk M.fStep p.1 := fun p => by simp [cls, inR]
    have hfx_t2 : M.SameFace x (M.t2 x) := by rw [← hpend]; exact M.sameFace_t1 x
    have hf_chain : M.SameFace y₁ y₃ :=
      (M.sameFace_t1 (M.t0 x)).symm.trans
        ((M.sameFace_t0 x).symm.trans
          (hfx_t2.trans ((M.sameFace_t0 (M.t2 x)).trans (M.sameFace_t1 _))))
    have hsurj : Function.Surjective cls := by
      intro q
      obtain ⟨w, rfl⟩ := Quot.exists_rep q
      by_cases hw : M.SameEdge x w
      · refine ⟨inR ⟨y₁, hy₁R⟩, ?_⟩
        rw [hcls]
        rcases (M.sameEdge_iff hM).mp hw with hw' | hw' | hw' | hw'
        · rw [hw']; exact (M.sameFace_t1 (M.t0 x)).symm.trans (M.sameFace_t0 x).symm
        · rw [hw']; exact (M.sameFace_t1 (M.t0 x)).symm
        · rw [hw']; exact (M.sameFace_t1 (M.t0 x)).symm.trans ((M.sameFace_t0 x).symm.trans hfx_t2)
        · rw [hw']; exact hf_chain.trans (M.sameFace_t1 _).symm
      · exact ⟨inR ⟨w, hw⟩, hcls ⟨w, hw⟩⟩
    have hinv : ∀ a b, M'.fStep a b → cls a = cls b := by
      intro a b hab
      obtain ⟨p, rfl⟩ := hinR_surj a
      rcases hab with rfl | rfl
      · rw [hT0, hcls, hcls]; exact M.sameFace_t0 p.1
      · rw [hT1, hcls, hcls]
        by_cases h1 : p.1 = y₁
        · have hp : p = ⟨y₁, hy₁R⟩ := Subtype.ext h1; subst hp; rw [hT1_y1]; exact hf_chain
        · by_cases h3 : p.1 = y₃
          · have hp : p = ⟨y₃, hy₃R⟩ := Subtype.ext h3; subst hp; rw [hT1_y3]; exact hf_chain.symm
          · rw [hT1_other p h1 h3]; exact M.sameFace_t1 p.1
    have hconn : ∀ a b, cls a = cls b → Relation.EqvGen M'.fStep a b := by
      intro a b hab
      obtain ⟨p₁, rfl⟩ := hinR_surj a
      obtain ⟨p₂, rfl⟩ := hinR_surj b
      rw [hcls, hcls] at hab
      let g : Fin M.F → Fin M'.F := fun w =>
        if hw : M.SameEdge x w then inR ⟨y₁, hy₁R⟩ else inR ⟨w, hw⟩
      have hg_R : ∀ p : R, g p.1 = inR p := fun p => by simp [g, p.2]
      rw [← hg_R p₁, ← hg_R p₂]
      exact eqvGen_map_eqvGen g (fun u v huv => by
        rcases huv with rfl | rfl
        · by_cases hu : M.SameEdge x u
          · have hu0 : M.SameEdge x (M.t0 u) := hu.trans (M.sameEdge_t0 u)
            simp only [g, hu, hu0, ↓reduceDIte]; exact Relation.EqvGen.refl _
          · have hu0 : ¬ M.SameEdge x (M.t0 u) := fun h => hu (h.trans (M.sameEdge_t0 u).symm)
            simp only [g, hu, hu0, ↓reduceDIte]
            exact Relation.EqvGen.rel _ _ (Or.inl (hT0 ⟨u, hu⟩).symm)
        · by_cases hu : M.SameEdge x u
          · rcases (M.sameEdge_iff hM).mp hu with hu' | hu' | hu' | hu'
            · rw [hu']; simp only [g, hse_x, hpend, hse_t2, ↓reduceDIte]; exact Relation.EqvGen.refl _
            · rw [hu', show M.t1 (M.t0 x) = y₁ from rfl, hg_R ⟨y₁, hy₁R⟩]
              simp only [g, hse_t0, ↓reduceDIte]; exact Relation.EqvGen.refl _
            · rw [hu']; simp only [g, hse_t2, hpend2, hse_x, ↓reduceDIte]; exact Relation.EqvGen.refl _
            · rw [hu', show M.t1 (M.t0 (M.t2 x)) = y₃ from rfl, hg_R ⟨y₃, hy₃R⟩]
              simp only [g, hse_t02, ↓reduceDIte]
              exact Relation.EqvGen.rel _ _ (Or.inr (by rw [hT1, hT1_y1]))
          · by_cases h1 : u = y₁
            · subst h1; simp only [g, hy₁R, show M.t1 y₁ = M.t0 x from hM.t1_t1 _, hse_t0, ↓reduceDIte]
              exact Relation.EqvGen.refl _
            · by_cases h3 : u = y₃
              · subst h3; simp only [g, hy₃R, show M.t1 y₃ = M.t0 (M.t2 x) from hM.t1_t1 _, hse_t02, ↓reduceDIte]
                exact Relation.EqvGen.rel _ _ (Or.inr (by rw [hT1, hT1_y3]))
              · have hu1 : ¬ M.SameEdge x (M.t1 u) := ht1_R ⟨u, hu⟩ h1 h3
                simp only [g, hu, hu1, ↓reduceDIte]
                exact Relation.EqvGen.rel _ _ (Or.inr (by rw [hT1, hT1_other ⟨u, hu⟩ h1 h3])))
        (sameFace_iff_eqvGen.mp hab)
    exact card_quot_eq_of_cls cls hsurj hinv hconn
  -- 5. Euler characteristic `χ' = χ`.
  have hχ' : M'.eulerChar = M.eulerChar := by
    unfold eulerChar; omega
  -- 6. Orientability `M'.IsOrientable ↔ M.IsOrientable`.
  have horient : M'.IsOrientable ↔ M.IsOrientable := by
    have hne_not : ∀ a b : Bool, a ≠ b → a = !b := by decide
    constructor
    · rintro ⟨c', hc'⟩
      have hcy13 : c' (inR ⟨y₃, hy₃R⟩) ≠ c' (inR ⟨y₁, hy₁R⟩) := by
        have h := (hc' (inR ⟨y₁, hy₁R⟩)).2.1
        rwa [hT1, hT1_y1] at h
      let c0 := c' (inR ⟨y₁, hy₁R⟩)
      let c : Fin M.F → Bool := fun w =>
        if hw : M.SameEdge x w then
          if w = x ∨ w = M.t0 (M.t2 x) then c0 else !c0
        else c' (inR ⟨w, hw⟩)
      have hc_R : ∀ p : R, c p.1 = c' (inR p) := fun p => by simp [c, p.2]
      have hcx : c x = c0 := by simp [c, hse_x]
      have hct0 : c (M.t0 x) = !c0 := by
        simp [c, hse_t0, hM.t0_ne x, show M.t0 x ≠ M.t0 (M.t2 x) from fun h => hM.t2_ne x (hM.t0_injective h).symm]
      have hct2 : c (M.t2 x) = !c0 := by
        simp [c, hse_t2, hM.t2_ne x, hM.t0_ne (M.t2 x) |>.symm]
      have hct02 : c (M.t0 (M.t2 x)) = c0 := by simp [c, hse_t02]
      have hcy3 : c y₃ = !c0 := by
        rw [hc_R ⟨y₃, hy₃R⟩]; exact hne_not _ _ hcy13
      refine ⟨c, fun w => ?_⟩
      by_cases hw : M.SameEdge x w
      · rcases (M.sameEdge_iff hM).mp hw with hw' | hw' | hw' | hw'
        · rw [hw']; refine ⟨?_, ?_, ?_⟩
          · rw [hcx, hct0]; cases c0 <;> decide
          · rw [hpend, hct2, hcx]; cases c0 <;> decide
          · rw [hct2, hcx]; cases c0 <;> decide
        · rw [hw']; refine ⟨?_, ?_, ?_⟩
          · rw [hM.t0_t0, hcx, hct0]; cases c0 <;> decide
          · rw [hct0, show M.t1 (M.t0 x) = y₁ from rfl, hc_R ⟨y₁, hy₁R⟩]
            change c0 ≠ !c0; cases c0 <;> decide
          · rw [← hM.t0_t2, hct02, hct0]; cases c0 <;> decide
        · rw [hw']; refine ⟨?_, ?_, ?_⟩
          · rw [hct02, hct2]; cases c0 <;> decide
          · rw [hpend2, hcx, hct2]; cases c0 <;> decide
          · rw [hM.t2_t2, hcx, hct2]; cases c0 <;> decide
        · rw [hw']; refine ⟨?_, ?_, ?_⟩
          · rw [hM.t0_t0, hct2, hct02]; cases c0 <;> decide
          · rw [hct02, show M.t1 (M.t0 (M.t2 x)) = y₃ from rfl, hcy3]; cases c0 <;> decide
          · rw [show M.t2 (M.t0 (M.t2 x)) = M.t0 x from by rw [hM.t0_t2, hM.t2_t2], hct0, hct02]; cases c0 <;> decide
      · refine ⟨?_, ?_, ?_⟩
        · have h0 := (hc' (inR ⟨w, hw⟩)).1; rw [hT0] at h0
          rwa [hc_R ⟨w, hw⟩, hc_R (T0 ⟨w, hw⟩)]
        · by_cases h1 : w = y₁
          · rw [h1, show M.t1 y₁ = M.t0 x from hM.t1_t1 _, hct0, hc_R ⟨y₁, hy₁R⟩]
            change (!c0) ≠ c0; cases c0 <;> decide
          · by_cases h3 : w = y₃
            · rw [h3, show M.t1 y₃ = M.t0 (M.t2 x) from hM.t1_t1 _, hct02, hcy3]; cases c0 <;> decide
            · have h1' := (hc' (inR ⟨w, hw⟩)).2.1; rw [hT1, hT1_other ⟨w, hw⟩ h1 h3] at h1'
              rwa [hc_R ⟨w, hw⟩, hc_R ⟨M.t1 w, ht1_R ⟨w, hw⟩ h1 h3⟩]
        · have h2 := (hc' (inR ⟨w, hw⟩)).2.2; rw [hT2] at h2
          rwa [hc_R ⟨w, hw⟩, hc_R (T2 ⟨w, hw⟩)]
    · rintro ⟨c, hc⟩
      have hcy13 : c y₃ ≠ c y₁ := by
        have h1 := (hc (M.t0 x)).2.1
        have h2 := (hc (M.t0 x)).2.2
        have h3 := (hc (M.t2 (M.t0 x))).2.1
        rw [← hM.t0_t2] at h2 h3
        exact bool_ne3 h1.symm h2 h3
      refine ⟨fun z => c (e z).1, fun z => ?_⟩
      obtain ⟨p, rfl⟩ := hinR_surj z
      refine ⟨?_, ?_, ?_⟩
      · rw [hT0]; simp only [inR, Equiv.apply_symm_apply]; exact (hc p.1).1
      · rw [hT1]
        by_cases h1 : p.1 = y₁
        · have hp : p = ⟨y₁, hy₁R⟩ := Subtype.ext h1; subst hp
          rw [hT1_y1]; simp only [inR, Equiv.apply_symm_apply]; exact hcy13
        · by_cases h3 : p.1 = y₃
          · have hp : p = ⟨y₃, hy₃R⟩ := Subtype.ext h3; subst hp
            rw [hT1_y3]; simp only [inR, Equiv.apply_symm_apply]; exact hcy13.symm
          · rw [hT1_other p h1 h3]; simp only [inR, Equiv.apply_symm_apply]; exact (hc p.1).2.1
      · rw [hT2]; simp only [inR, Equiv.apply_symm_apply]; exact (hc p.1).2.2
  exact ⟨M', hM'_closed, hE', hχ', horient⟩

/-- Contracting a non-pendant non-loop edge `x` (`¬ M.SameVertex x (M.t0 x)`, `M.t1 x ≠ M.t2 x`,
`M.t1 (M.t0 x) ≠ M.t0 (M.t2 x)`) in a closed map produces a closed map with `E - 1` edges, the
same Euler characteristic, and the same orientability. -/
private theorem contract_nonPendant {M : Map} (hM : M.IsClosed) (x : Fin M.F)
    (hnl : ¬ M.SameVertex x (M.t0 x))
    (hnp0 : M.t1 x ≠ M.t2 x) (hnp1 : M.t1 (M.t0 x) ≠ M.t0 (M.t2 x)) :
    ∃ M' : Map, M'.IsClosed ∧
      Nat.card (Quot M'.eStep) = Nat.card (Quot M.eStep) - 1 ∧
      M'.eulerChar = M.eulerChar ∧
      (M'.IsOrientable ↔ M.IsOrientable) := by
  classical
  let R := { z : Fin M.F // ¬ M.SameEdge x z }
  have hF_eq : M.F = 4 * Nat.card (Quot M.eStep) := M.F_eq_four_mul_edges hM
  have hse_x : M.SameEdge x x := M.sameEdge_refl x
  have hse_t0 : M.SameEdge x (M.t0 x) := M.sameEdge_t0 x
  have hse_t2 : M.SameEdge x (M.t2 x) := M.sameEdge_t2 x
  have hse_t02 : M.SameEdge x (M.t0 (M.t2 x)) := (M.sameEdge_t2 x).trans (M.sameEdge_t0 _)
  let y₀ := M.t1 x
  let y₁ := M.t1 (M.t0 x)
  let y₂ := M.t1 (M.t2 x)
  let y₃ := M.t1 (M.t0 (M.t2 x))
  have hy₀R : ¬ M.SameEdge x y₀ := by
    intro h; rcases (M.sameEdge_iff hM).mp h with h1 | h1 | h1 | h1
    · exact hM.t1_ne x h1
    · exact hnl (h1 ▸ M.sameVertex_t1 x)
    · exact hnp0 h1
    · have : M.SameVertex x (M.t0 (M.t2 x)) := h1 ▸ M.sameVertex_t1 x
      exact hnl (this.trans (by rw [hM.t0_t2]; exact (M.sameVertex_t2 _).symm))
  have hy₁R : ¬ M.SameEdge x y₁ := by
    intro h; rcases (M.sameEdge_iff hM).mp h with h1 | h1 | h1 | h1
    · exact hnl ((M.sameVertex_t1 (M.t0 x)).trans (congrArg (Quot.mk M.vStep) h1)).symm
    · exact hM.t1_ne (M.t0 x) h1
    · exact hnl ((M.sameVertex_t2 x).trans ((M.sameVertex_t1 (M.t0 x)).trans (congrArg (Quot.mk M.vStep) h1)).symm)
    · exact hnp1 h1
  have hy₂R : ¬ M.SameEdge x y₂ := by
    intro h; rcases (M.sameEdge_iff hM).mp h with h1 | h1 | h1 | h1
    · exact hnp0 (hM.t1_injective (by rw [hM.t1_t1]; exact h1.symm))
    · have : M.SameVertex (M.t2 x) (M.t0 x) := (M.sameVertex_t1 _).trans (congrArg (Quot.mk M.vStep) h1)
      exact hnl ((M.sameVertex_t2 x).trans this)
    · exact hM.t1_ne (M.t2 x) h1
    · have : M.SameVertex (M.t2 x) (M.t0 (M.t2 x)) := (M.sameVertex_t1 _).trans (congrArg (Quot.mk M.vStep) h1)
      exact hnl ((M.sameVertex_t2 x).trans (this.trans (by rw [hM.t0_t2]; exact (M.sameVertex_t2 _).symm)))
  have hy₃R : ¬ M.SameEdge x y₃ := by
    intro h; rcases (M.sameEdge_iff hM).mp h with h1 | h1 | h1 | h1
    · have h' : M.SameVertex (M.t0 (M.t2 x)) x := (M.sameVertex_t1 _).trans (congrArg (Quot.mk M.vStep) h1)
      exact hnl (h'.symm.trans (by rw [hM.t0_t2]; exact (M.sameVertex_t2 _).symm))
    · exact hnp1 (hM.t1_injective (by rw [hM.t1_t1]; exact h1.symm))
    · have h' : M.SameVertex (M.t0 (M.t2 x)) (M.t2 x) := (M.sameVertex_t1 _).trans (congrArg (Quot.mk M.vStep) h1)
      exact hnl ((M.sameVertex_t2 x).trans (h'.symm.trans (by rw [hM.t0_t2]; exact (M.sameVertex_t2 _).symm)))
    · exact hM.t1_ne (M.t0 (M.t2 x)) h1
  have h01 : y₀ ≠ y₁ := fun h => hM.t0_ne x (hM.t1_injective h).symm
  have h02 : y₀ ≠ y₂ := fun h => hM.t2_ne x (hM.t1_injective h).symm
  have h03 : y₀ ≠ y₃ := fun h => hM.t0_ne_t2 x (hM.t0_injective (by rw [hM.t0_t0]; exact hM.t1_injective h))
  have h12 : y₁ ≠ y₂ := fun h => hM.t0_ne_t2 x (hM.t1_injective h)
  have h13 : y₁ ≠ y₃ := fun h => hM.t2_ne x (hM.t0_injective (hM.t1_injective h)).symm
  have h23 : y₂ ≠ y₃ := fun h => hM.t0_ne (M.t2 x) (hM.t1_injective h).symm
  have ht1_R : ∀ p : R, p.1 ≠ y₀ → p.1 ≠ y₁ → p.1 ≠ y₂ → p.1 ≠ y₃ → ¬ M.SameEdge x (M.t1 p.1) := by
    intro p h0 h1 h2 h3 hs
    rcases (M.sameEdge_iff hM).mp hs with h | h | h | h
    · exact h0 (hM.t1_injective (by rw [h, hM.t1_t1]))
    · exact h1 (hM.t1_injective (by rw [h, hM.t1_t1]))
    · exact h2 (hM.t1_injective (by rw [h, hM.t1_t1]))
    · exact h3 (hM.t1_injective (by rw [h, hM.t1_t1]))
  have hcardR : Nat.card R + 4 = M.F := by
    have he4 : Nat.card { z : Fin M.F // M.SameEdge x z } = 4 := by
      let f : Fin 4 → { z : Fin M.F // M.SameEdge x z } := fun i =>
        match i.1 with
        | 0 => ⟨x, hse_x⟩
        | 1 => ⟨M.t0 x, hse_t0⟩
        | 2 => ⟨M.t2 x, hse_t2⟩
        | _ => ⟨M.t0 (M.t2 x), hse_t02⟩
      have hbij : Function.Bijective f := by
        refine ⟨?_, ?_⟩
        · intro a b hab
          have hval : (f a).1 = (f b).1 := congrArg Subtype.val hab
          fin_cases a <;> fin_cases b <;> dsimp only [f] at hval <;> try rfl
          all_goals exfalso
          · exact hM.t0_ne x hval.symm
          · exact hM.t2_ne x hval.symm
          · exact hM.t0_ne_t2 x (hM.t0_injective (by rw [hM.t0_t0]; exact hval))
          · exact hM.t0_ne x hval
          · exact hM.t0_ne_t2 x hval
          · exact hM.t2_ne x (hM.t0_injective hval).symm
          · exact hM.t2_ne x hval
          · exact hM.t0_ne_t2 x hval.symm
          · exact hM.t0_ne (M.t2 x) hval.symm
          · exact hM.t0_ne_t2 x (hM.t0_injective (by rw [hM.t0_t0]; exact hval.symm))
          · exact hM.t2_ne x (hM.t0_injective hval)
          · exact hM.t0_ne (M.t2 x) hval
        · rintro ⟨z, hz⟩
          rcases (M.sameEdge_iff hM).mp hz with rfl | rfl | rfl | rfl
          · exact ⟨⟨0, by omega⟩, rfl⟩
          · exact ⟨⟨1, by omega⟩, rfl⟩
          · exact ⟨⟨2, by omega⟩, rfl⟩
          · exact ⟨⟨3, by omega⟩, rfl⟩
      rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_fin]
    have hsum := Nat.card_congr (Equiv.sumCompl (M.SameEdge x))
    rw [card_sum_eq, he4, Nat.card_fin] at hsum
    change 4 + Nat.card R = M.F at hsum
    omega
  have hR_pos : 0 < Nat.card R := by
    have : Nonempty R := ⟨⟨y₀, hy₀R⟩⟩
    exact Nat.card_pos
  let e : Fin (Nat.card R) ≃ R := (Finite.equivFinOfCardEq rfl).symm
  let T0 : R → R := fun p => ⟨M.t0 p.1, fun h => p.2 (h.trans (M.sameEdge_t0 p.1).symm)⟩
  let T2 : R → R := fun p => ⟨M.t2 p.1, fun h => p.2 (h.trans (M.sameEdge_t2 p.1).symm)⟩
  let T1 : R → R := fun p =>
    if h0 : p.1 = y₀ then ⟨y₁, hy₁R⟩
    else if h1 : p.1 = y₁ then ⟨y₀, hy₀R⟩
    else if h2 : p.1 = y₂ then ⟨y₃, hy₃R⟩
    else if h3 : p.1 = y₃ then ⟨y₂, hy₂R⟩
    else ⟨M.t1 p.1, ht1_R p h0 h1 h2 h3⟩
  let M' : Map := ⟨Nat.card R, fun z => e.symm (T0 (e z)), fun z => e.symm (T1 (e z)), fun z => e.symm (T2 (e z))⟩
  let inR : R → Fin M'.F := fun p => e.symm p
  have hinR_surj : Function.Surjective inR := e.symm.surjective
  have hinR_inj : Function.Injective inR := e.symm.injective
  have hT0 : ∀ p : R, M'.t0 (inR p) = inR (T0 p) := fun p => by simp [M', inR]
  have hT1 : ∀ p : R, M'.t1 (inR p) = inR (T1 p) := fun p => by simp [M', inR]
  have hT2 : ∀ p : R, M'.t2 (inR p) = inR (T2 p) := fun p => by simp [M', inR]
  have hT1_y0 : T1 ⟨y₀, hy₀R⟩ = ⟨y₁, hy₁R⟩ := by simp [T1]
  have hT1_y1 : T1 ⟨y₁, hy₁R⟩ = ⟨y₀, hy₀R⟩ := by simp [T1, h01.symm]
  have hT1_y2 : T1 ⟨y₂, hy₂R⟩ = ⟨y₃, hy₃R⟩ := by simp [T1, h02.symm, h12.symm]
  have hT1_y3 : T1 ⟨y₃, hy₃R⟩ = ⟨y₂, hy₂R⟩ := by simp [T1, h03.symm, h13.symm, h23.symm]
  have hT1_other : ∀ p : R, ∀ (h0 : p.1 ≠ y₀) (h1 : p.1 ≠ y₁) (h2 : p.1 ≠ y₂) (h3 : p.1 ≠ y₃),
      T1 p = ⟨M.t1 p.1, ht1_R p h0 h1 h2 h3⟩ :=
    fun p h0 h1 h2 h3 => by simp [T1, h0, h1, h2, h3]
  -- Helper: lift `vertex_remove_t2_pair` for both ends `x` and `M.t0 x` into `M'.vStep`!
  have hvr0 := vertex_remove_t2_pair hM x hnp0
  have hnp1' : M.t1 (M.t0 x) ≠ M.t2 (M.t0 x) := by rw [← hM.t0_t2]; exact hnp1
  have hvr1 := vertex_remove_t2_pair hM (M.t0 x) hnp1'
  have hnot_se_of_v0 : ∀ z : Fin M.F, M.SameVertex x z → z ≠ x → z ≠ M.t2 x → ¬ M.SameEdge x z := by
    intro z hz h1 h2 hs
    rcases (M.sameEdge_iff hM).mp hs with rfl | rfl | rfl | rfl
    · exact h1 rfl
    · exact hnl hz
    · exact h2 rfl
    · exact hnl (hz.trans (by rw [hM.t0_t2]; exact (M.sameVertex_t2 _).symm))
  have hnot_se_of_v1 : ∀ z : Fin M.F, M.SameVertex (M.t0 x) z → z ≠ M.t0 x → z ≠ M.t2 (M.t0 x) → ¬ M.SameEdge x z := by
    intro z hz h1 h2 hs
    rcases (M.sameEdge_iff hM).mp hs with rfl | rfl | rfl | rfl
    · exact hnl hz.symm
    · exact h1 rfl
    · exact hnl ((M.sameVertex_t2 x).trans hz.symm)
    · exact h2 (hM.t0_t2 x)
  have hv0_to_y0 : ∀ p : R, M.SameVertex x p.1 → Relation.EqvGen M'.vStep (inR p) (inR ⟨y₀, hy₀R⟩) := by
    intro p hp
    have hpS : p.1 ≠ x ∧ p.1 ≠ M.t2 x :=
      ⟨fun h => p.2 (by rw [h]; exact hse_x), fun h => p.2 (by rw [h]; exact hse_t2)⟩
    have hrel := hvr0.1 ⟨p.1, hpS⟩ hp
    let f : { z : Fin M.F // z ≠ x ∧ z ≠ M.t2 x } → Fin M'.F := fun q =>
      if hq : M.SameEdge x q.1 then inR ⟨y₀, hy₀R⟩ else inR ⟨q.1, hq⟩
    have hf_R : ∀ q : { z : Fin M.F // z ≠ x ∧ z ≠ M.t2 x },
        ∀ hq : ¬ M.SameEdge x q.1, f q = inR ⟨q.1, hq⟩ := fun q hq => by simp [f, hq]
    have hstep_v : ∀ a b : { z : Fin M.F // z ≠ x ∧ z ≠ M.t2 x },
        Relation.EqvGen (fun u v => v.1 = M.t1 u.1 ∨ v.1 = M.t2 u.1) a b → M.SameVertex a.1 b.1 :=
      fun a b h => eqvGen_cls_eq (fun (q : { z : Fin M.F // z ≠ x ∧ z ≠ M.t2 x }) => Quot.mk M.vStep q.1) (fun c d hcd => by
        rcases hcd with h1 | h1
        · rw [h1]; exact M.sameVertex_t1 c.1
        · rw [h1]; exact M.sameVertex_t2 c.1) h
    have hwalk : ∀ a b : { z : Fin M.F // z ≠ x ∧ z ≠ M.t2 x },
        Relation.EqvGen (fun u v => v.1 = M.t1 u.1 ∨ v.1 = M.t2 u.1) a b →
        M.SameVertex x a.1 → Relation.EqvGen M'.vStep (f a) (f b) := by
      intro a b hab
      induction hab with
      | refl _ => intro _; exact Relation.EqvGen.refl _
      | symm u v huv ih => intro hv; exact (ih (hv.trans (hstep_v u v huv).symm)).symm
      | trans u v w huv _ ih1 ih2 => intro hu; exact Relation.EqvGen.trans _ _ _ (ih1 hu) (ih2 (hu.trans (hstep_v u v huv)))
      | rel u v huv =>
        intro hu
        have huR : ¬ M.SameEdge x u.1 := hnot_se_of_v0 u.1 hu u.2.1 u.2.2
        have hvR : ¬ M.SameEdge x v.1 := by
          rcases huv with h | h
          · exact hnot_se_of_v0 v.1 (hu.trans (by rw [h]; exact M.sameVertex_t1 u.1)) v.2.1 v.2.2
          · exact hnot_se_of_v0 v.1 (hu.trans (by rw [h]; exact M.sameVertex_t2 u.1)) v.2.1 v.2.2
        rw [hf_R u huR, hf_R v hvR]
        rcases huv with h | h
        · have hu0 : u.1 ≠ y₀ := fun heq => v.2.1 (by rw [heq, hM.t1_t1] at h; exact h)
          have hu1 : u.1 ≠ y₁ := fun heq => hnl (hu.trans (by rw [heq]; exact (M.sameVertex_t1 _).symm))
          have hu2 : u.1 ≠ y₂ := fun heq => v.2.2 (by rw [heq, hM.t1_t1] at h; exact h)
          have hu3 : u.1 ≠ y₃ := fun heq => hnl (hu.trans (by
            rw [heq]; exact (M.sameVertex_t1 _).symm.trans (by rw [hM.t0_t2]; exact (M.sameVertex_t2 _).symm)))
          refine Relation.EqvGen.rel _ _ (Or.inl ?_)
          rw [hT1, hT1_other ⟨u.1, huR⟩ hu0 hu1 hu2 hu3]; congr 1; exact Subtype.ext h
        · refine Relation.EqvGen.rel _ _ (Or.inr ?_)
          rw [hT2]; congr 1; exact Subtype.ext h
    have hres := hwalk ⟨p.1, hpS⟩ ⟨y₀, hM.t1_ne x, hnp0⟩ hrel hp
    rwa [hf_R _ p.2, hf_R _ hy₀R] at hres
  have hv1_to_y1 : ∀ p : R, M.SameVertex (M.t0 x) p.1 → Relation.EqvGen M'.vStep (inR p) (inR ⟨y₁, hy₁R⟩) := by
    intro p hp
    have hpS : p.1 ≠ M.t0 x ∧ p.1 ≠ M.t2 (M.t0 x) :=
      ⟨fun h => p.2 (by rw [h]; exact hse_t0), fun h => p.2 (by rw [h, ← hM.t0_t2]; exact hse_t02)⟩
    have hrel := hvr1.1 ⟨p.1, hpS⟩ hp
    let f : { z : Fin M.F // z ≠ M.t0 x ∧ z ≠ M.t2 (M.t0 x) } → Fin M'.F := fun q =>
      if hq : M.SameEdge x q.1 then inR ⟨y₁, hy₁R⟩ else inR ⟨q.1, hq⟩
    have hf_R : ∀ q : { z : Fin M.F // z ≠ M.t0 x ∧ z ≠ M.t2 (M.t0 x) },
        ∀ hq : ¬ M.SameEdge x q.1, f q = inR ⟨q.1, hq⟩ := fun q hq => by simp [f, hq]
    have hstep_v : ∀ a b : { z : Fin M.F // z ≠ M.t0 x ∧ z ≠ M.t2 (M.t0 x) },
        Relation.EqvGen (fun u v => v.1 = M.t1 u.1 ∨ v.1 = M.t2 u.1) a b → M.SameVertex a.1 b.1 :=
      fun a b h => eqvGen_cls_eq (fun (q : { z : Fin M.F // z ≠ M.t0 x ∧ z ≠ M.t2 (M.t0 x) }) => Quot.mk M.vStep q.1) (fun c d hcd => by
        rcases hcd with h1 | h1
        · rw [h1]; exact M.sameVertex_t1 c.1
        · rw [h1]; exact M.sameVertex_t2 c.1) h
    have hwalk : ∀ a b : { z : Fin M.F // z ≠ M.t0 x ∧ z ≠ M.t2 (M.t0 x) },
        Relation.EqvGen (fun u v => v.1 = M.t1 u.1 ∨ v.1 = M.t2 u.1) a b →
        M.SameVertex (M.t0 x) a.1 → Relation.EqvGen M'.vStep (f a) (f b) := by
      intro a b hab
      induction hab with
      | refl _ => intro _; exact Relation.EqvGen.refl _
      | symm u v huv ih => intro hv; exact (ih (hv.trans (hstep_v u v huv).symm)).symm
      | trans u v w huv _ ih1 ih2 => intro hu; exact Relation.EqvGen.trans _ _ _ (ih1 hu) (ih2 (hu.trans (hstep_v u v huv)))
      | rel u v huv =>
        intro hu
        have huR : ¬ M.SameEdge x u.1 := hnot_se_of_v1 u.1 hu u.2.1 u.2.2
        have hvR : ¬ M.SameEdge x v.1 := by
          rcases huv with h | h
          · exact hnot_se_of_v1 v.1 (hu.trans (by rw [h]; exact M.sameVertex_t1 u.1)) v.2.1 v.2.2
          · exact hnot_se_of_v1 v.1 (hu.trans (by rw [h]; exact M.sameVertex_t2 u.1)) v.2.1 v.2.2
        rw [hf_R u huR, hf_R v hvR]
        rcases huv with h | h
        · have hu0 : u.1 ≠ y₀ := fun heq => hnl ((M.sameVertex_t1 x).trans ((heq ▸ hu).symm))
          have hu1 : u.1 ≠ y₁ := fun heq => v.2.1 (by rw [heq, hM.t1_t1] at h; exact h)
          have hu2 : u.1 ≠ y₂ := fun heq => hnl ((M.sameVertex_t2 x).trans ((M.sameVertex_t1 _).trans ((heq ▸ hu).symm)))
          have hu3 : u.1 ≠ y₃ := fun heq => v.2.2 (by rw [heq, hM.t1_t1] at h; exact h.trans (hM.t0_t2 x))
          refine Relation.EqvGen.rel _ _ (Or.inl ?_)
          rw [hT1, hT1_other ⟨u.1, huR⟩ hu0 hu1 hu2 hu3]; congr 1; exact Subtype.ext h
        · refine Relation.EqvGen.rel _ _ (Or.inr ?_)
          rw [hT2]; congr 1; exact Subtype.ext h
    have hres := hwalk ⟨p.1, hpS⟩ ⟨y₁, hM.t1_ne _, hnp1'⟩ hrel hp
    rwa [hf_R _ p.2, hf_R _ hy₁R] at hres
  have hy0_y1_vStep : Relation.EqvGen M'.vStep (inR ⟨y₀, hy₀R⟩) (inR ⟨y₁, hy₁R⟩) :=
    Relation.EqvGen.rel _ _ (Or.inl (by rw [hT1, hT1_y0]))
  -- 1. Prove `M'.IsClosed`.
  have hM'_closed : M'.IsClosed := by
    refine ⟨hR_pos, ?_, ?_, ?_, ?_⟩
    · intro z
      obtain ⟨p, rfl⟩ := hinR_surj z
      refine ⟨?_, ?_, ?_⟩
      · rw [hT0 p, hT0]; congr 1; exact Subtype.ext (hM.t0_t0 p.1)
      · rw [hT1 p, hT1]
        by_cases h0 : p.1 = y₀
        · have hp : p = ⟨y₀, hy₀R⟩ := Subtype.ext h0; subst hp; rw [hT1_y0, hT1_y1]
        · by_cases h1 : p.1 = y₁
          · have hp : p = ⟨y₁, hy₁R⟩ := Subtype.ext h1; subst hp; rw [hT1_y1, hT1_y0]
          · by_cases h2 : p.1 = y₂
            · have hp : p = ⟨y₂, hy₂R⟩ := Subtype.ext h2; subst hp; rw [hT1_y2, hT1_y3]
            · by_cases h3 : p.1 = y₃
              · have hp : p = ⟨y₃, hy₃R⟩ := Subtype.ext h3; subst hp; rw [hT1_y3, hT1_y2]
              · rw [hT1_other p h0 h1 h2 h3,
                  hT1_other _ (fun h => p.2 (by rw [hM.t1_injective h]; exact hse_x))
                    (fun h => p.2 (by rw [hM.t1_injective h]; exact hse_t0))
                    (fun h => p.2 (by rw [hM.t1_injective h]; exact hse_t2))
                    (fun h => p.2 (by rw [hM.t1_injective h]; exact hse_t02))]
                congr 1; exact Subtype.ext (hM.t1_t1 p.1)
      · rw [hT2 p, hT2]; congr 1; exact Subtype.ext (hM.t2_t2 p.1)
    · intro z
      obtain ⟨p, rfl⟩ := hinR_surj z
      refine ⟨?_, ?_, ?_⟩
      · rw [hT0]; intro heq; exact hM.t0_ne p.1 (congrArg Subtype.val (hinR_inj heq))
      · rw [hT1]
        by_cases h0 : p.1 = y₀
        · have hp : p = ⟨y₀, hy₀R⟩ := Subtype.ext h0; subst hp; rw [hT1_y0]
          intro heq; exact h01 (congrArg Subtype.val (hinR_inj heq)).symm
        · by_cases h1 : p.1 = y₁
          · have hp : p = ⟨y₁, hy₁R⟩ := Subtype.ext h1; subst hp; rw [hT1_y1]
            intro heq; exact h01 (congrArg Subtype.val (hinR_inj heq))
          · by_cases h2 : p.1 = y₂
            · have hp : p = ⟨y₂, hy₂R⟩ := Subtype.ext h2; subst hp; rw [hT1_y2]
              intro heq; exact h23 (congrArg Subtype.val (hinR_inj heq)).symm
            · by_cases h3 : p.1 = y₃
              · have hp : p = ⟨y₃, hy₃R⟩ := Subtype.ext h3; subst hp; rw [hT1_y3]
                intro heq; exact h23 (congrArg Subtype.val (hinR_inj heq))
              · rw [hT1_other p h0 h1 h2 h3]
                intro heq; exact hM.t1_ne p.1 (congrArg Subtype.val (hinR_inj heq))
      · rw [hT2]; intro heq; exact hM.t2_ne p.1 (congrArg Subtype.val (hinR_inj heq))
    · intro z
      obtain ⟨p, rfl⟩ := hinR_surj z
      refine ⟨?_, ?_⟩
      · rw [hT2, hT0, hT0, hT2]; congr 1; exact Subtype.ext (hM.t0_t2 p.1)
      · rw [hT0, hT2]; intro heq; exact hM.t0_ne_t2 p.1 (congrArg Subtype.val (hinR_inj heq))
    · -- Connectedness of `M'`: map `x, t0 x, t2 x, t0 (t2 x)` to `inR y₀`.
      let g : Fin M.F → Fin M'.F := fun w =>
        if hw : M.SameEdge x w then inR ⟨y₀, hy₀R⟩ else inR ⟨w, hw⟩
      have hg_R : ∀ p : R, g p.1 = inR p := fun p => by simp [g, p.2]
      have hy2_step : Relation.EqvGen M'.step (inR ⟨y₀, hy₀R⟩) (inR ⟨y₂, hy₂R⟩) :=
        (hv0_to_y0 ⟨y₂, hy₂R⟩ ((M.sameVertex_t2 x).trans (M.sameVertex_t1 _))).symm.mono
          (fun _ _ hr => by rcases hr with rfl | rfl <;> simp [Map.step])
      have hy3_step : Relation.EqvGen M'.step (inR ⟨y₀, hy₀R⟩) (inR ⟨y₃, hy₃R⟩) :=
        Relation.EqvGen.trans _ (inR ⟨y₂, hy₂R⟩) _ hy2_step
          (Relation.EqvGen.rel _ _ (Or.inr (Or.inl (by rw [hT1, hT1_y2]))))
      have hy1_step : Relation.EqvGen M'.step (inR ⟨y₀, hy₀R⟩) (inR ⟨y₁, hy₁R⟩) :=
        hy0_y1_vStep.mono (fun _ _ hr => by rcases hr with rfl | rfl <;> simp [Map.step])
      have hg_step : ∀ a b : Fin M.F, M.step a b → Relation.EqvGen M'.step (g a) (g b) := by
        rintro a _ (rfl | rfl | rfl)
        · by_cases ha : M.SameEdge x a
          · have ha0 : M.SameEdge x (M.t0 a) := ha.trans (M.sameEdge_t0 a)
            simp only [g, ha, ha0, ↓reduceDIte]; exact Relation.EqvGen.refl _
          · have ha0 : ¬ M.SameEdge x (M.t0 a) := fun h => ha (h.trans (M.sameEdge_t0 a).symm)
            simp only [g, ha, ha0, ↓reduceDIte]
            exact Relation.EqvGen.rel _ _ (Or.inl (hT0 ⟨a, ha⟩).symm)
        · by_cases ha : M.SameEdge x a
          · rcases (M.sameEdge_iff hM).mp ha with ha' | ha' | ha' | ha'
            · rw [ha', show M.t1 x = y₀ from rfl, hg_R ⟨y₀, hy₀R⟩]
              simp only [g, hse_x, ↓reduceDIte]; exact Relation.EqvGen.refl _
            · rw [ha', show M.t1 (M.t0 x) = y₁ from rfl, hg_R ⟨y₁, hy₁R⟩]
              simp only [g, hse_t0, ↓reduceDIte]; exact hy1_step
            · rw [ha', show M.t1 (M.t2 x) = y₂ from rfl, hg_R ⟨y₂, hy₂R⟩]
              simp only [g, hse_t2, ↓reduceDIte]; exact hy2_step
            · rw [ha', show M.t1 (M.t0 (M.t2 x)) = y₃ from rfl, hg_R ⟨y₃, hy₃R⟩]
              simp only [g, hse_t02, ↓reduceDIte]; exact hy3_step
          · by_cases h0 : a = y₀
            · subst h0; simp only [g, hy₀R, show M.t1 y₀ = x from hM.t1_t1 _, hse_x, ↓reduceDIte]
              exact Relation.EqvGen.refl _
            · by_cases h1 : a = y₁
              · subst h1; simp only [g, hy₁R, show M.t1 y₁ = M.t0 x from hM.t1_t1 _, hse_t0, ↓reduceDIte]
                exact hy1_step.symm
              · by_cases h2 : a = y₂
                · subst h2; simp only [g, hy₂R, show M.t1 y₂ = M.t2 x from hM.t1_t1 _, hse_t2, ↓reduceDIte]
                  exact hy2_step.symm
                · by_cases h3 : a = y₃
                  · subst h3; simp only [g, hy₃R, show M.t1 y₃ = M.t0 (M.t2 x) from hM.t1_t1 _, hse_t02, ↓reduceDIte]
                    exact hy3_step.symm
                  · have ha1 : ¬ M.SameEdge x (M.t1 a) := ht1_R ⟨a, ha⟩ h0 h1 h2 h3
                    simp only [g, ha, ha1, ↓reduceDIte]
                    exact Relation.EqvGen.rel _ _ (Or.inr (Or.inl (by rw [hT1, hT1_other ⟨a, ha⟩ h0 h1 h2 h3])))
        · by_cases ha : M.SameEdge x a
          · have ha2 : M.SameEdge x (M.t2 a) := ha.trans (M.sameEdge_t2 a)
            simp only [g, ha, ha2, ↓reduceDIte]; exact Relation.EqvGen.refl _
          · have ha2 : ¬ M.SameEdge x (M.t2 a) := fun h => ha (h.trans (M.sameEdge_t2 a).symm)
            simp only [g, ha, ha2, ↓reduceDIte]
            exact Relation.EqvGen.rel _ _ (Or.inr (Or.inr (hT2 ⟨a, ha⟩).symm))
      intro z₁ z₂
      obtain ⟨p₁, rfl⟩ := hinR_surj z₁
      obtain ⟨p₂, rfl⟩ := hinR_surj z₂
      rw [← hg_R p₁, ← hg_R p₂]
      exact eqvGen_map_eqvGen g hg_step (hM.connected p₁.1 p₂.1)
  -- 2. Edge count `E' = E - 1`.
  have hE' : Nat.card (Quot M'.eStep) = Nat.card (Quot M.eStep) - 1 := by
    have hF' := M'.F_eq_four_mul_edges hM'_closed
    change Nat.card R = 4 * Nat.card (Quot M'.eStep) at hF'
    omega
  -- 3. Vertex count `V' = V - 1` (`v(x)` and `v(t0 x)` merge!).
  have hV' : Nat.card (Quot M'.vStep) + 1 = Nat.card (Quot M.vStep) := by
    let v0 := Quot.mk M.vStep x
    let v1 := Quot.mk M.vStep (M.t0 x)
    have hv0_ne_v1 : v0 ≠ v1 := hnl
    let cls : Fin M'.F → { q : Quot M.vStep // q ≠ v1 } := fun z =>
      if h : Quot.mk M.vStep (e z).1 = v1 then ⟨v0, hv0_ne_v1⟩
      else ⟨Quot.mk M.vStep (e z).1, h⟩
    have hcls_v1 : ∀ p : R, M.SameVertex (M.t0 x) p.1 → (cls (inR p)).1 = v0 := fun p hp => by
      simp [cls, inR, show Quot.mk M.vStep p.1 = v1 from hp.symm]
    have hcls_ne : ∀ p : R, ¬ M.SameVertex (M.t0 x) p.1 → (cls (inR p)).1 = Quot.mk M.vStep p.1 :=
      fun p hp => by simp [cls, inR, show Quot.mk M.vStep p.1 ≠ v1 from fun h => hp h.symm]
    have hsurj : Function.Surjective cls := by
      rintro ⟨q, hq⟩
      obtain ⟨w, rfl⟩ := Quot.exists_rep q
      by_cases hw : M.SameEdge x w
      · rcases (M.sameEdge_iff hM).mp hw with hw' | hw' | hw' | hw'
        · exact ⟨inR ⟨y₀, hy₀R⟩, Subtype.ext (by
            dsimp only; rw [hw', hcls_ne ⟨y₀, hy₀R⟩ (fun h => hnl ((M.sameVertex_t1 x).trans h.symm))]; exact (M.sameVertex_t1 x).symm)⟩
        · rw [hw'] at hq; exact absurd rfl hq
        · exact ⟨inR ⟨y₀, hy₀R⟩, Subtype.ext (by
            dsimp only; rw [hw', hcls_ne ⟨y₀, hy₀R⟩ (fun h => hnl ((M.sameVertex_t1 x).trans h.symm))]
            exact (M.sameVertex_t1 x).symm.trans (M.sameVertex_t2 x))⟩
        · rw [hw'] at hq; exact absurd (by rw [hM.t0_t2]; exact (M.sameVertex_t2 (M.t0 x)).symm) hq
      · exact ⟨inR ⟨w, hw⟩, Subtype.ext (hcls_ne ⟨w, hw⟩ (fun h => hq h.symm))⟩
    have hinv : ∀ a b, M'.vStep a b → cls a = cls b := by
      intro a b hab
      obtain ⟨p, rfl⟩ := hinR_surj a
      rcases hab with rfl | rfl
      · rw [hT1]; apply Subtype.ext
        by_cases h0 : p.1 = y₀
        · have hp : p = ⟨y₀, hy₀R⟩ := Subtype.ext h0; subst hp; rw [hT1_y0]
          rw [hcls_ne _ (fun h => hnl ((M.sameVertex_t1 x).trans h.symm)),
              hcls_v1 _ (M.sameVertex_t1 (M.t0 x))]
          exact (M.sameVertex_t1 x).symm
        · by_cases h1 : p.1 = y₁
          · have hp : p = ⟨y₁, hy₁R⟩ := Subtype.ext h1; subst hp; rw [hT1_y1]
            rw [hcls_v1 _ (M.sameVertex_t1 (M.t0 x)),
                hcls_ne _ (fun h => hnl ((M.sameVertex_t1 x).trans h.symm))]
            exact M.sameVertex_t1 x
          · by_cases h2 : p.1 = y₂
            · have hp : p = ⟨y₂, hy₂R⟩ := Subtype.ext h2; subst hp; rw [hT1_y2]
              rw [hcls_ne _ (fun h => hnl ((M.sameVertex_t2 x).trans ((M.sameVertex_t1 _).trans h.symm))),
                  hcls_v1 _ ((M.sameVertex_t2 (M.t0 x)).trans (by rw [← hM.t0_t2]; exact M.sameVertex_t1 _))]
              exact (M.sameVertex_t1 _).symm.trans (M.sameVertex_t2 x).symm
            · by_cases h3 : p.1 = y₃
              · have hp : p = ⟨y₃, hy₃R⟩ := Subtype.ext h3; subst hp; rw [hT1_y3]
                rw [hcls_v1 _ ((M.sameVertex_t2 (M.t0 x)).trans (by rw [← hM.t0_t2]; exact M.sameVertex_t1 _)),
                    hcls_ne _ (fun h => hnl ((M.sameVertex_t2 x).trans ((M.sameVertex_t1 _).trans h.symm)))]
                exact (M.sameVertex_t2 x).trans (M.sameVertex_t1 _)
              · rw [hT1_other p h0 h1 h2 h3]
                by_cases hv : M.SameVertex (M.t0 x) p.1
                · rw [hcls_v1 p hv, hcls_v1 ⟨M.t1 p.1, ht1_R p h0 h1 h2 h3⟩ (hv.trans (M.sameVertex_t1 p.1))]
                · rw [hcls_ne p hv, hcls_ne ⟨M.t1 p.1, ht1_R p h0 h1 h2 h3⟩ (fun h => hv (h.trans (M.sameVertex_t1 p.1).symm))]
                  exact M.sameVertex_t1 p.1
      · rw [hT2]; apply Subtype.ext
        by_cases hv : M.SameVertex (M.t0 x) p.1
        · rw [hcls_v1 p hv, hcls_v1 (T2 p) (hv.trans (M.sameVertex_t2 p.1))]
        · rw [hcls_ne p hv, hcls_ne (T2 p) (fun h => hv (h.trans (M.sameVertex_t2 p.1).symm))]
          exact M.sameVertex_t2 p.1
    have hconn : ∀ a b, cls a = cls b → Relation.EqvGen M'.vStep a b := by
      intro a b hab
      obtain ⟨p₁, rfl⟩ := hinR_surj a
      obtain ⟨p₂, rfl⟩ := hinR_surj b
      have hto_y0 : ∀ p : R, (cls (inR p)).1 = v0 → Relation.EqvGen M'.vStep (inR p) (inR ⟨y₀, hy₀R⟩) := by
        intro p hp
        by_cases hv : M.SameVertex (M.t0 x) p.1
        · exact Relation.EqvGen.trans _ (inR ⟨y₁, hy₁R⟩) _ (hv1_to_y1 p hv) hy0_y1_vStep.symm
        · rw [hcls_ne p hv] at hp
          exact hv0_to_y0 p hp.symm
      by_cases h0 : (cls (inR p₁)).1 = v0
      · exact Relation.EqvGen.trans _ (inR ⟨y₀, hy₀R⟩) _
          (hto_y0 p₁ h0) (hto_y0 p₂ ((congrArg Subtype.val hab).symm.trans h0)).symm
      · have hnv1₁ : ¬ M.SameVertex (M.t0 x) p₁.1 := fun h => h0 (hcls_v1 p₁ h)
        have hnv1₂ : ¬ M.SameVertex (M.t0 x) p₂.1 := fun h => h0 ((congrArg Subtype.val hab).trans (hcls_v1 p₂ h))
        have hsv : M.SameVertex p₁.1 p₂.1 := by
          have := congrArg Subtype.val hab; rwa [hcls_ne p₁ hnv1₁, hcls_ne p₂ hnv1₂] at this
        have hnv0₁ : ¬ M.SameVertex x p₁.1 := fun h => h0 (by rw [hcls_ne p₁ hnv1₁]; exact h.symm)
        have hwalk : ∀ u v : Fin M.F, Relation.EqvGen M.vStep u v →
            ¬ M.SameVertex x u → ¬ M.SameVertex (M.t0 x) u →
            ∀ (hu : ¬ M.SameEdge x u) (hv : ¬ M.SameEdge x v),
            Relation.EqvGen M'.vStep (inR ⟨u, hu⟩) (inR ⟨v, hv⟩) := by
          intro u v hw
          induction hw with
          | refl _ => intro _ _ _ _; exact Relation.EqvGen.refl _
          | symm c d hcd ih =>
            intro h1 h2 hd hc
            exact (ih (fun h => h1 (h.trans (Quot.eqvGen_sound hcd)))
              (fun h => h2 (h.trans (Quot.eqvGen_sound hcd))) hc hd).symm
          | trans c d g hcd _ ih1 ih2 =>
            intro h1 h2 hc hg
            have hd1 : ¬ M.SameVertex x d := fun h => h1 (h.trans (Quot.eqvGen_sound hcd).symm)
            have hd2 : ¬ M.SameVertex (M.t0 x) d := fun h => h2 (h.trans (Quot.eqvGen_sound hcd).symm)
            have hdR : ¬ M.SameEdge x d := by
              intro hs
              rcases (M.sameEdge_iff hM).mp hs with hd' | hd' | hd' | hd'
              · exact hd1 (by rw [hd']; exact M.sameVertex_refl _)
              · exact hd2 (by rw [hd']; exact M.sameVertex_refl _)
              · exact hd1 (by rw [hd']; exact M.sameVertex_t2 x)
              · exact hd2 (by rw [hd', hM.t0_t2]; exact M.sameVertex_t2 _)
            exact Relation.EqvGen.trans _ _ _ (ih1 h1 h2 hc hdR) (ih2 hd1 hd2 hdR hg)
          | rel c d hcd =>
            intro h1 h2 hc hd
            rcases hcd with rfl | rfl
            · have hc0 : c ≠ y₀ := fun h => h1 (by rw [h]; exact M.sameVertex_t1 x)
              have hc1 : c ≠ y₁ := fun h => h2 (by rw [h]; exact M.sameVertex_t1 _)
              have hc2 : c ≠ y₂ := fun h => h1 ((M.sameVertex_t2 x).trans (by rw [h]; exact M.sameVertex_t1 _))
              have hc3 : c ≠ y₃ := fun h => h2 ((M.sameVertex_t2 (M.t0 x)).trans (by rw [← hM.t0_t2, h]; exact M.sameVertex_t1 _))
              refine Relation.EqvGen.rel _ _ (Or.inl ?_)
              rw [hT1, hT1_other ⟨c, hc⟩ hc0 hc1 hc2 hc3]
            · refine Relation.EqvGen.rel _ _ (Or.inr ?_)
              rw [hT2]
        exact hwalk p₁.1 p₂.1 (sameVertex_iff_eqvGen.mp hsv) hnv0₁ hnv1₁ p₁.2 p₂.2
    rw [card_quot_eq_of_cls cls hsurj hinv hconn, ← card_option_eq { q : Quot M.vStep // q ≠ v1 }]
    exact Nat.card_congr (Equiv.optionSubtypeNe v1)
  -- 4. Face count `F' = F`.
  have hF' : Nat.card (Quot M'.fStep) = Nat.card (Quot M.fStep) := by
    let cls : Fin M'.F → Quot M.fStep := fun z => Quot.mk M.fStep (e z).1
    have hcls : ∀ p : R, cls (inR p) = Quot.mk M.fStep p.1 := fun p => by simp [cls, inR]
    have hf01 : M.SameFace y₀ y₁ :=
      (M.sameFace_t1 x).symm.trans ((M.sameFace_t0 x).trans (M.sameFace_t1 _))
    have hf23 : M.SameFace y₂ y₃ :=
      (M.sameFace_t1 (M.t2 x)).symm.trans ((M.sameFace_t0 (M.t2 x)).trans (M.sameFace_t1 _))
    have hsurj : Function.Surjective cls := by
      intro q
      obtain ⟨w, rfl⟩ := Quot.exists_rep q
      by_cases hw : M.SameEdge x w
      · rcases (M.sameEdge_iff hM).mp hw with hw' | hw' | hw' | hw'
        · rw [hw']; exact ⟨inR ⟨y₀, hy₀R⟩, by rw [hcls]; exact (M.sameFace_t1 x).symm⟩
        · rw [hw']; exact ⟨inR ⟨y₁, hy₁R⟩, by rw [hcls]; exact (M.sameFace_t1 _).symm⟩
        · rw [hw']; exact ⟨inR ⟨y₂, hy₂R⟩, by rw [hcls]; exact (M.sameFace_t1 _).symm⟩
        · rw [hw']; exact ⟨inR ⟨y₃, hy₃R⟩, by rw [hcls]; exact (M.sameFace_t1 _).symm⟩
      · exact ⟨inR ⟨w, hw⟩, hcls ⟨w, hw⟩⟩
    have hinv : ∀ a b, M'.fStep a b → cls a = cls b := by
      intro a b hab
      obtain ⟨p, rfl⟩ := hinR_surj a
      rcases hab with rfl | rfl
      · rw [hT0, hcls, hcls]; exact M.sameFace_t0 p.1
      · rw [hT1, hcls, hcls]
        by_cases h0 : p.1 = y₀
        · have hp : p = ⟨y₀, hy₀R⟩ := Subtype.ext h0; subst hp; rw [hT1_y0]; exact hf01
        · by_cases h1 : p.1 = y₁
          · have hp : p = ⟨y₁, hy₁R⟩ := Subtype.ext h1; subst hp; rw [hT1_y1]; exact hf01.symm
          · by_cases h2 : p.1 = y₂
            · have hp : p = ⟨y₂, hy₂R⟩ := Subtype.ext h2; subst hp; rw [hT1_y2]; exact hf23
            · by_cases h3 : p.1 = y₃
              · have hp : p = ⟨y₃, hy₃R⟩ := Subtype.ext h3; subst hp; rw [hT1_y3]; exact hf23.symm
              · rw [hT1_other p h0 h1 h2 h3]; exact M.sameFace_t1 p.1
    have hconn : ∀ a b, cls a = cls b → Relation.EqvGen M'.fStep a b := by
      intro a b hab
      obtain ⟨p₁, rfl⟩ := hinR_surj a
      obtain ⟨p₂, rfl⟩ := hinR_surj b
      rw [hcls, hcls] at hab
      let g : Fin M.F → Fin M'.F := fun w =>
        if hw : M.SameEdge x w then
          if w = x ∨ w = M.t0 x then inR ⟨y₀, hy₀R⟩ else inR ⟨y₂, hy₂R⟩
        else inR ⟨w, hw⟩
      have hg_R : ∀ p : R, g p.1 = inR p := fun p => by simp [g, p.2]
      have hg_x : g x = inR ⟨y₀, hy₀R⟩ := by simp [g, hse_x]
      have hg_t0 : g (M.t0 x) = inR ⟨y₀, hy₀R⟩ := by simp [g, hse_t0]
      have hg_t2 : g (M.t2 x) = inR ⟨y₂, hy₂R⟩ := by
        simp [g, hse_t2, hM.t2_ne x, hM.t0_ne_t2 x |>.symm]
      have hg_t02 : g (M.t0 (M.t2 x)) = inR ⟨y₂, hy₂R⟩ := by
        simp [g, hse_t02,
          show M.t0 (M.t2 x) ≠ x from fun h => hM.t0_ne_t2 x (hM.t0_injective (by rw [hM.t0_t0]; exact h.symm)),
          show M.t0 (M.t2 x) ≠ M.t0 x from fun h => hM.t2_ne x (hM.t0_injective h)]
      rw [← hg_R p₁, ← hg_R p₂]
      exact eqvGen_map_eqvGen g (fun u v huv => by
        rcases huv with rfl | rfl
        · by_cases hu : M.SameEdge x u
          · rcases (M.sameEdge_iff hM).mp hu with hu' | hu' | hu' | hu'
            · rw [hu', hg_x, hg_t0]; exact Relation.EqvGen.refl _
            · rw [hu', hg_t0, hM.t0_t0, hg_x]; exact Relation.EqvGen.refl _
            · rw [hu', hg_t2, hg_t02]; exact Relation.EqvGen.refl _
            · rw [hu', hg_t02, hM.t0_t0, hg_t2]; exact Relation.EqvGen.refl _
          · have hu0 : ¬ M.SameEdge x (M.t0 u) := fun h => hu (h.trans (M.sameEdge_t0 u).symm)
            rw [hg_R ⟨u, hu⟩, hg_R ⟨M.t0 u, hu0⟩]
            exact Relation.EqvGen.rel _ _ (Or.inl (hT0 ⟨u, hu⟩).symm)
        · by_cases hu : M.SameEdge x u
          · rcases (M.sameEdge_iff hM).mp hu with hu' | hu' | hu' | hu'
            · rw [hu', hg_x, show M.t1 x = y₀ from rfl, hg_R ⟨y₀, hy₀R⟩]; exact Relation.EqvGen.refl _
            · rw [hu', hg_t0, show M.t1 (M.t0 x) = y₁ from rfl, hg_R ⟨y₁, hy₁R⟩]
              exact Relation.EqvGen.rel _ _ (Or.inr (by rw [hT1, hT1_y0]))
            · rw [hu', hg_t2, show M.t1 (M.t2 x) = y₂ from rfl, hg_R ⟨y₂, hy₂R⟩]; exact Relation.EqvGen.refl _
            · rw [hu', hg_t02, show M.t1 (M.t0 (M.t2 x)) = y₃ from rfl, hg_R ⟨y₃, hy₃R⟩]
              exact Relation.EqvGen.rel _ _ (Or.inr (by rw [hT1, hT1_y2]))
          · by_cases h0 : u = y₀
            · subst h0; rw [hg_R ⟨y₀, hy₀R⟩, show M.t1 y₀ = x from hM.t1_t1 _, hg_x]; exact Relation.EqvGen.refl _
            · by_cases h1 : u = y₁
              · subst h1; rw [hg_R ⟨y₁, hy₁R⟩, show M.t1 y₁ = M.t0 x from hM.t1_t1 _, hg_t0]
                exact Relation.EqvGen.rel _ _ (Or.inr (by rw [hT1, hT1_y1]))
              · by_cases h2 : u = y₂
                · subst h2; rw [hg_R ⟨y₂, hy₂R⟩, show M.t1 y₂ = M.t2 x from hM.t1_t1 _, hg_t2]; exact Relation.EqvGen.refl _
                · by_cases h3 : u = y₃
                  · subst h3; rw [hg_R ⟨y₃, hy₃R⟩, show M.t1 y₃ = M.t0 (M.t2 x) from hM.t1_t1 _, hg_t02]
                    exact Relation.EqvGen.rel _ _ (Or.inr (by rw [hT1, hT1_y3]))
                  · have hu1 : ¬ M.SameEdge x (M.t1 u) := ht1_R ⟨u, hu⟩ h0 h1 h2 h3
                    rw [hg_R ⟨u, hu⟩, hg_R ⟨M.t1 u, hu1⟩]
                    exact Relation.EqvGen.rel _ _ (Or.inr (by rw [hT1, hT1_other ⟨u, hu⟩ h0 h1 h2 h3])))
        (sameFace_iff_eqvGen.mp hab)
    exact card_quot_eq_of_cls cls hsurj hinv hconn
  -- 5. Euler characteristic `χ' = χ`.
  have hχ' : M'.eulerChar = M.eulerChar := by
    unfold eulerChar; omega
  -- 6. Orientability `M'.IsOrientable ↔ M.IsOrientable`.
  have horient : M'.IsOrientable ↔ M.IsOrientable := by
    have hne_not : ∀ a b : Bool, a ≠ b → a = !b := by decide
    constructor
    · rintro ⟨c', hc'⟩
      have hcy01 : c' (inR ⟨y₁, hy₁R⟩) ≠ c' (inR ⟨y₀, hy₀R⟩) := by
        have h := (hc' (inR ⟨y₀, hy₀R⟩)).2.1; rwa [hT1, hT1_y0] at h
      have hcy23 : c' (inR ⟨y₃, hy₃R⟩) ≠ c' (inR ⟨y₂, hy₂R⟩) := by
        have h := (hc' (inR ⟨y₂, hy₂R⟩)).2.1; rwa [hT1, hT1_y2] at h
      have hcy02 : c' (inR ⟨y₀, hy₀R⟩) ≠ c' (inR ⟨y₂, hy₂R⟩) := by
        let d := Function.minimalPeriod M.vertexStep x
        have hd_pos : 0 < d := hM.vertexStep_pos_period x
        have hd_ge2 : 2 ≤ d := by
          by_contra hlt; have hd1 : d = 1 := by omega
          have hper : M.vertexStep^[1] x = x := by rw [← hd1]; exact Function.iterate_minimalPeriod
          rw [Function.iterate_one] at hper
          exact hnp0 (hM.t2_injective (by rw [hM.t2_t2]; exact hper))
        have hv_same : ∀ j, M.SameVertex x (M.vertexStep^[j] x) := fun j => by
          induction j with
          | zero => exact M.sameVertex_refl x
          | succ j ih => rw [Function.iterate_succ_apply']; exact ih.trans ((M.sameVertex_t1 _).trans (M.sameVertex_t2 _))
        have hm1 : ∀ j, 1 ≤ j → j < d → ¬ M.SameEdge x (M.vertexStep^[j] x) := fun j hj1 hjd =>
          hnot_se_of_v0 _ (hv_same j)
            (fun h => by have := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hjd hd_pos).mp h; omega)
            (fun h => by
              have hje : j = (j - 1) + 1 := by omega
              rw [hje, Function.iterate_succ_apply'] at h
              exact hM.not_sameVertexOrbit_t1 x ⟨j - 1, hM.t1_injective (by rw [hM.t2_injective h, hM.t1_t1])⟩)
        have hm2 : ∀ j, j < d - 1 → ¬ M.SameEdge x (M.t1 (M.vertexStep^[j] x)) := fun j hj =>
          hnot_se_of_v0 _ ((hv_same j).trans (M.sameVertex_t1 _))
            (fun h => hM.not_sameVertexOrbit_t1 x ⟨j, hM.t1_injective (by rw [h, hM.t1_t1])⟩)
            (fun h => by
              have h1 : M.vertexStep^[j + 1] x = x := by
                rw [Function.iterate_succ_apply']; change M.t2 (M.t1 _) = x; rw [h, hM.t2_t2]
              have := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (by omega : j + 1 < d) hd_pos).mp h1
              omega)
        have hcol : ∀ j (hj1 : 1 ≤ j) (hjd : j < d),
            c' (inR ⟨M.vertexStep^[j] x, hm1 j hj1 hjd⟩) ≠ c' (inR ⟨y₀, hy₀R⟩) := by
          intro j
          induction j with
          | zero => intro h; omega
          | succ j ih =>
            intro hj1 hjd
            by_cases hj0 : j = 0
            · subst hj0
              have h2 := (hc' (inR ⟨y₀, hy₀R⟩)).2.2; rw [hT2] at h2
              exact h2
            · have hj1' : 1 ≤ j := by omega
              have hne0 : M.vertexStep^[j] x ≠ y₀ := fun h => hM.not_sameVertexOrbit_t1 x ⟨j, h⟩
              have hne1 : M.vertexStep^[j] x ≠ y₁ := fun h =>
                hnl ((hv_same j).trans (by rw [h]; exact (M.sameVertex_t1 _).symm))
              have hne2 : M.vertexStep^[j] x ≠ y₂ := fun h => by
                have h1 : M.vertexStep^[j + 1] x = x := by
                  rw [Function.iterate_succ_apply']; change M.t2 (M.t1 _) = x; rw [h, hM.t1_t1, hM.t2_t2]
                have := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hjd hd_pos).mp h1
                omega
              have hne3 : M.vertexStep^[j] x ≠ y₃ := fun h =>
                hnl ((hv_same j).trans (by
                  rw [h]; exact (M.sameVertex_t1 _).symm.trans (by rw [hM.t0_t2]; exact (M.sameVertex_t2 _).symm)))
              have ha := (hc' (inR ⟨M.vertexStep^[j] x, hm1 j hj1' (by omega)⟩)).2.1
              rw [hT1, hT1_other _ hne0 hne1 hne2 hne3] at ha
              have hb := (hc' (inR ⟨M.t1 (M.vertexStep^[j] x), hm2 j (by omega)⟩)).2.2
              rw [hT2] at hb
              have hEq : (T2 ⟨M.t1 (M.vertexStep^[j] x), hm2 j (by omega)⟩ : R) =
                  ⟨M.vertexStep^[j + 1] x, hm1 (j + 1) hj1 hjd⟩ :=
                Subtype.ext (by dsimp only [T2]; rw [Function.iterate_succ_apply']; rfl)
              rw [hEq] at hb
              rw [bool_ne2 ha hb]
              exact ih hj1' (by omega)
        have hend : M.vertexStep^[d - 1] x = y₂ := by
          have hd1 : d - 1 + 1 = d := by omega
          have hper : M.vertexStep^[d - 1 + 1] x = x := by rw [hd1]; exact Function.iterate_minimalPeriod
          rw [Function.iterate_succ_apply'] at hper
          have h1 : M.t1 (M.vertexStep^[d - 1] x) = M.t2 x := hM.t2_injective (by rw [hM.t2_t2]; exact hper)
          exact hM.t1_injective (by rw [h1, hM.t1_t1])
        have hlast := hcol (d - 1) (by omega) (by omega)
        have hEq : (⟨M.vertexStep^[d - 1] x, hm1 (d - 1) (by omega) (by omega)⟩ : R) = ⟨y₂, hy₂R⟩ :=
          Subtype.ext hend
        rw [hEq] at hlast
        exact hlast.symm
      let c0 := c' (inR ⟨y₀, hy₀R⟩)
      have hcy1 : c' (inR ⟨y₁, hy₁R⟩) = !c0 := hne_not _ _ hcy01
      have hcy2 : c' (inR ⟨y₂, hy₂R⟩) = !c0 := hne_not _ _ hcy02.symm
      have hcy3 : c' (inR ⟨y₃, hy₃R⟩) = c0 := by
        have := hne_not _ _ hcy23; rw [hcy2, Bool.not_not] at this; exact this
      let c : Fin M.F → Bool := fun w =>
        if hw : M.SameEdge x w then
          if w = M.t0 x ∨ w = M.t2 x then c0 else !c0
        else c' (inR ⟨w, hw⟩)
      have hc_R : ∀ p : R, c p.1 = c' (inR p) := fun p => by simp [c, p.2]
      have hcx : c x = !c0 := by simp [c, hse_x, hM.t0_ne x |>.symm, hM.t2_ne x |>.symm]
      have hct0 : c (M.t0 x) = c0 := by simp [c, hse_t0]
      have hct2 : c (M.t2 x) = c0 := by simp [c, hse_t2]
      have hct02 : c (M.t0 (M.t2 x)) = !c0 := by
        simp [c, hse_t02,
          show M.t0 (M.t2 x) ≠ M.t0 x from fun h => hM.t2_ne x (hM.t0_injective h),
          hM.t0_ne (M.t2 x)]
      refine ⟨c, fun w => ?_⟩
      by_cases hw : M.SameEdge x w
      · rcases (M.sameEdge_iff hM).mp hw with hw' | hw' | hw' | hw'
        · rw [hw']; refine ⟨?_, ?_, ?_⟩
          · rw [hcx, hct0]; cases c0 <;> decide
          · rw [hcx, show M.t1 x = y₀ from rfl, hc_R ⟨y₀, hy₀R⟩]
            change c0 ≠ !c0; cases c0 <;> decide
          · rw [hcx, hct2]; cases c0 <;> decide
        · rw [hw']; refine ⟨?_, ?_, ?_⟩
          · rw [hM.t0_t0, hcx, hct0]; cases c0 <;> decide
          · rw [hct0, show M.t1 (M.t0 x) = y₁ from rfl, hc_R ⟨y₁, hy₁R⟩, hcy1]; cases c0 <;> decide
          · rw [← hM.t0_t2, hct02, hct0]; cases c0 <;> decide
        · rw [hw']; refine ⟨?_, ?_, ?_⟩
          · rw [hct02, hct2]; cases c0 <;> decide
          · rw [hct2, show M.t1 (M.t2 x) = y₂ from rfl, hc_R ⟨y₂, hy₂R⟩, hcy2]; cases c0 <;> decide
          · rw [hM.t2_t2, hcx, hct2]; cases c0 <;> decide
        · rw [hw']; refine ⟨?_, ?_, ?_⟩
          · rw [hM.t0_t0, hct2, hct02]; cases c0 <;> decide
          · rw [hct02, show M.t1 (M.t0 (M.t2 x)) = y₃ from rfl, hc_R ⟨y₃, hy₃R⟩, hcy3]; cases c0 <;> decide
          · rw [show M.t2 (M.t0 (M.t2 x)) = M.t0 x from by rw [hM.t0_t2, hM.t2_t2], hct0, hct02]; cases c0 <;> decide
      · refine ⟨?_, ?_, ?_⟩
        · have h0 := (hc' (inR ⟨w, hw⟩)).1; rw [hT0] at h0
          rwa [hc_R ⟨w, hw⟩, hc_R (T0 ⟨w, hw⟩)]
        · by_cases h0 : w = y₀
          · subst h0; rw [show M.t1 y₀ = x from hM.t1_t1 _, hcx, hc_R ⟨y₀, hy₀R⟩]
            change (!c0) ≠ c0; cases c0 <;> decide
          · by_cases h1 : w = y₁
            · subst h1; rw [show M.t1 y₁ = M.t0 x from hM.t1_t1 _, hct0, hc_R ⟨y₁, hy₁R⟩, hcy1]; cases c0 <;> decide
            · by_cases h2 : w = y₂
              · subst h2; rw [show M.t1 y₂ = M.t2 x from hM.t1_t1 _, hct2, hc_R ⟨y₂, hy₂R⟩, hcy2]; cases c0 <;> decide
              · by_cases h3 : w = y₃
                · subst h3; rw [show M.t1 y₃ = M.t0 (M.t2 x) from hM.t1_t1 _, hct02, hc_R ⟨y₃, hy₃R⟩, hcy3]; cases c0 <;> decide
                · have h1' := (hc' (inR ⟨w, hw⟩)).2.1; rw [hT1, hT1_other ⟨w, hw⟩ h0 h1 h2 h3] at h1'
                  rwa [hc_R ⟨w, hw⟩, hc_R ⟨M.t1 w, ht1_R ⟨w, hw⟩ h0 h1 h2 h3⟩]
        · have h2 := (hc' (inR ⟨w, hw⟩)).2.2; rw [hT2] at h2
          rwa [hc_R ⟨w, hw⟩, hc_R (T2 ⟨w, hw⟩)]
    · rintro ⟨c, hc⟩
      have hcy01 : c y₁ ≠ c y₀ :=
        bool_ne3 (hc x).2.1.symm (hc x).1 (hc (M.t0 x)).2.1
      have hcy23 : c y₃ ≠ c y₂ :=
        bool_ne3 (hc (M.t2 x)).2.1.symm (hc (M.t2 x)).1 (hc (M.t0 (M.t2 x))).2.1
      refine ⟨fun z => c (e z).1, fun z => ?_⟩
      obtain ⟨p, rfl⟩ := hinR_surj z
      refine ⟨?_, ?_, ?_⟩
      · rw [hT0]; simp only [inR, Equiv.apply_symm_apply]; exact (hc p.1).1
      · rw [hT1]
        by_cases h0 : p.1 = y₀
        · have hp : p = ⟨y₀, hy₀R⟩ := Subtype.ext h0; subst hp
          rw [hT1_y0]; simp only [inR, Equiv.apply_symm_apply]; exact hcy01
        · by_cases h1 : p.1 = y₁
          · have hp : p = ⟨y₁, hy₁R⟩ := Subtype.ext h1; subst hp
            rw [hT1_y1]; simp only [inR, Equiv.apply_symm_apply]; exact hcy01.symm
          · by_cases h2 : p.1 = y₂
            · have hp : p = ⟨y₂, hy₂R⟩ := Subtype.ext h2; subst hp
              rw [hT1_y2]; simp only [inR, Equiv.apply_symm_apply]; exact hcy23
            · by_cases h3 : p.1 = y₃
              · have hp : p = ⟨y₃, hy₃R⟩ := Subtype.ext h3; subst hp
                rw [hT1_y3]; simp only [inR, Equiv.apply_symm_apply]; exact hcy23.symm
              · rw [hT1_other p h0 h1 h2 h3]; simp only [inR, Equiv.apply_symm_apply]; exact (hc p.1).2.1
      · rw [hT2]; simp only [inR, Equiv.apply_symm_apply]; exact (hc p.1).2.2
  exact ⟨M', hM'_closed, hE', hχ', horient⟩

/-- Contracting any non-loop edge in a closed map with at least 2 edges lowers the edge count by 1
while preserving closedness, Euler characteristic, and orientability. -/
private theorem contract_nonLoop {M : Map} (hM : M.IsClosed) (x : Fin M.F)
    (hnl : ¬ M.SameVertex x (M.t0 x)) (hE2 : 2 ≤ Nat.card (Quot M.eStep)) :
    ∃ M' : Map, M'.IsClosed ∧
      Nat.card (Quot M'.eStep) = Nat.card (Quot M.eStep) - 1 ∧
      M'.eulerChar = M.eulerChar ∧
      (M'.IsOrientable ↔ M.IsOrientable) := by
  by_cases h1 : M.t1 x = M.t2 x
  · exact contract_pendant hM x hnl h1 hE2
  · by_cases h2 : M.t1 (M.t0 x) = M.t0 (M.t2 x)
    · have hnl' : ¬ M.SameVertex (M.t0 x) (M.t0 (M.t0 x)) := by
        rw [hM.t0_t0]; exact fun h => hnl h.symm
      have h2' : M.t1 (M.t0 x) = M.t2 (M.t0 x) := by rw [← hM.t0_t2]; exact h2
      exact contract_pendant hM (M.t0 x) hnl' h2' hE2
    · exact contract_nonPendant hM x hnl h1 h2

/-- The sign of any involution `β : Equiv.Perm α` on a finite type is `(-1) ^ (#β.support / 2)`,
and `#β.support` is even. -/
private theorem sign_of_involution {α : Type*} [Fintype α] [DecidableEq α]
    (β : Equiv.Perm α) (hβ : ∀ x, β (β x) = x) :
    Even β.support.card ∧ Equiv.Perm.sign β = (-1 : ℤˣ) ^ (β.support.card / 2) := by
  suffices h : ∀ n (β : Equiv.Perm α), β.support.card = n → (∀ x, β (β x) = x) →
      Even n ∧ Equiv.Perm.sign β = (-1 : ℤˣ) ^ (n / 2) from h β.support.card β rfl hβ
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro β hcard hinv
    by_cases h0 : n = 0
    · subst h0
      have hβ1 : β = 1 := Equiv.Perm.support_eq_empty_iff.mp (Finset.card_eq_zero.mp hcard)
      subst hβ1
      exact ⟨Even.zero, by simp⟩
    · have hne : β.support.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨x, hx⟩ := hne
      have hβx : β x ≠ x := Equiv.Perm.mem_support.mp hx
      let σ : Equiv.Perm α := Equiv.swap x (β x)
      let β' : Equiv.Perm α := σ * β
      have hβ'_inv : ∀ y, β' (β' y) = y := by
        intro y
        change σ (β (σ (β y))) = y
        by_cases hy1 : y = x
        · subst hy1; simp [σ, Equiv.swap_apply_right]
        · by_cases hy2 : y = β x
          · subst hy2; simp [σ, Equiv.swap_apply_left, hinv]
          · have hβy1 : β y ≠ x := fun h => hy2 (by rw [← h, hinv])
            have hβy2 : β y ≠ β x := fun h => hy1 (by rw [← hinv y, h, hinv])
            simp [σ, Equiv.swap_apply_of_ne_of_ne hβy1 hβy2, hinv,
              Equiv.swap_apply_of_ne_of_ne hy1 hy2]
      have hsupp : β'.support = (β.support.erase x).erase (β x) := by
        ext y
        simp only [Equiv.Perm.mem_support, Finset.mem_erase, β', Equiv.Perm.mul_apply]
        by_cases hy1 : y = x
        · subst hy1; simp [σ, Equiv.swap_apply_right]
        · by_cases hy2 : y = β x
          · subst hy2; simp [σ, Equiv.swap_apply_left, hinv]
          · have hβy1 : β y ≠ x := fun h => hy2 (by rw [← h, hinv])
            have hβy2 : β y ≠ β x := fun h => hy1 (by rw [← hinv y, h, hinv])
            simp [σ, hy1, hy2, Equiv.swap_apply_of_ne_of_ne hβy1 hβy2]
      have hβx_mem : β x ∈ β.support.erase x :=
        Finset.mem_erase.mpr ⟨hβx, Equiv.Perm.mem_support.mpr (by rw [hinv]; exact hβx.symm)⟩
      have hcard' : β'.support.card + 2 = n := by
        rw [hsupp, Finset.card_erase_of_mem hβx_mem, Finset.card_erase_of_mem hx]
        have h1 : 1 ≤ β.support.card := Finset.card_pos.mpr ⟨x, hx⟩
        have h2 : 2 ≤ β.support.card := by
          have := Finset.card_pos.mpr ⟨β x, hβx_mem⟩
          rw [Finset.card_erase_of_mem hx] at this
          omega
        omega
      obtain ⟨heven', hsign'⟩ := ih β'.support.card (by omega) β' rfl hβ'_inv
      have hβ_eq : β = σ * β' := by
        simp [β', ← mul_assoc, σ]
      refine ⟨?_, ?_⟩
      · obtain ⟨k, hk⟩ := heven'
        exact ⟨k + 1, by omega⟩
      · rw [hβ_eq, map_mul, Equiv.Perm.sign_swap hβx.symm, hsign']
        have hdiv : n / 2 = β'.support.card / 2 + 1 := by omega
        rw [hdiv, pow_succ']

/-- If an orientable closed map has a single vertex, a single face, and `E ≥ 2` edges, then `E`
is even. (Proof: on the `2E` flags of one color, the face cycle `γ = τ₁τ₀` is the product of the
vertex cycle `α = τ₁τ₂` and the fixed-point-free involution `β = τ₀τ₂`; comparing permutation
signs gives `-1 = (-1) · (-1)^E`.) -/
private theorem even_edges_of_single_vertex_face_orientable {M : Map} (hM : M.IsClosed)
    (ho : M.IsOrientable)
    (hV1 : Nat.card (Quot M.vStep) = 1) (hF1 : Nat.card (Quot M.fStep) = 1)
    (hE2 : 2 ≤ Nat.card (Quot M.eStep)) :
    Even (Nat.card (Quot M.eStep)) := by
  classical
  obtain ⟨c, hc⟩ := ho
  have hne_not : ∀ a b : Bool, a ≠ b → a = !b := by decide
  let S := { z : Fin M.F // c z = false }
  -- `|S| = 2 * E` because `M.t0` gives a bijection between `S` and `{ z // c z = true }`.
  have hcardS : Fintype.card S = 2 * Nat.card (Quot M.eStep) := by
    let e0 : S ≃ { z : Fin M.F // c z ≠ false } :=
      { toFun := fun q => ⟨M.t0 q.1, by have h := (hc q.1).1; rw [q.2] at h; exact h⟩
        invFun := fun q => ⟨M.t0 q.1, by
          have h := (hc q.1).1
          have hq : c q.1 = true := by cases hc1 : c q.1 with | false => exact absurd hc1 q.2 | true => rfl
          rw [hq] at h; cases hc2 : c (M.t0 q.1) with | false => rfl | true => exact absurd hc2 h⟩
        left_inv := fun q => Subtype.ext (hM.t0_t0 q.1)
        right_inv := fun q => Subtype.ext (hM.t0_t0 q.1) }
    have hsum := Fintype.card_congr (Equiv.sumCompl (fun z : Fin M.F => c z = false))
    rw [Fintype.card_sum, Fintype.card_fin] at hsum
    have hcompl : Fintype.card { z : Fin M.F // ¬ c z = false } = Fintype.card S :=
      (Fintype.card_congr e0).symm
    rw [hcompl] at hsum
    change Fintype.card S + Fintype.card S = M.F at hsum
    have hF := M.F_eq_four_mul_edges hM
    omega
  have hflip2 : ∀ (f g : Fin M.F → Fin M.F),
      (∀ z, c (f z) ≠ c z) → (∀ z, c (g z) ≠ c z) → ∀ z, c z = false → c (f (g z)) = false := by
    intro f g hf hg z hz
    rw [bool_ne2 (hg z) (hf (g z)), hz]
  -- Define `α = t1 ∘ t2`, `γ = t1 ∘ t0`, `β = t0 ∘ t2` as permutations of `S`.
  let α : Equiv.Perm S :=
    { toFun := fun q => ⟨M.t1 (M.t2 q.1), hflip2 M.t1 M.t2 (fun z => (hc z).2.1) (fun z => (hc z).2.2) q.1 q.2⟩
      invFun := fun q => ⟨M.t2 (M.t1 q.1), hflip2 M.t2 M.t1 (fun z => (hc z).2.2) (fun z => (hc z).2.1) q.1 q.2⟩
      left_inv := fun q => Subtype.ext (by simp [hM.t1_t1, hM.t2_t2])
      right_inv := fun q => Subtype.ext (by simp [hM.t1_t1, hM.t2_t2]) }
  let γ : Equiv.Perm S :=
    { toFun := fun q => ⟨M.t1 (M.t0 q.1), hflip2 M.t1 M.t0 (fun z => (hc z).2.1) (fun z => (hc z).1) q.1 q.2⟩
      invFun := fun q => ⟨M.t0 (M.t1 q.1), hflip2 M.t0 M.t1 (fun z => (hc z).1) (fun z => (hc z).2.1) q.1 q.2⟩
      left_inv := fun q => Subtype.ext (by simp [hM.t1_t1, hM.t0_t0])
      right_inv := fun q => Subtype.ext (by simp [hM.t1_t1, hM.t0_t0]) }
  let β : Equiv.Perm S :=
    { toFun := fun q => ⟨M.t0 (M.t2 q.1), hflip2 M.t0 M.t2 (fun z => (hc z).1) (fun z => (hc z).2.2) q.1 q.2⟩
      invFun := fun q => ⟨M.t0 (M.t2 q.1), hflip2 M.t0 M.t2 (fun z => (hc z).1) (fun z => (hc z).2.2) q.1 q.2⟩
      left_inv := fun q => Subtype.ext (by dsimp only; rw [hM.t0_t2, hM.t0_t0, hM.t2_t2])
      right_inv := fun q => Subtype.ext (by dsimp only; rw [hM.t0_t2, hM.t0_t0, hM.t2_t2]) }
  have hprod : γ = α * β := by
    apply Equiv.ext; intro q; apply Subtype.ext
    change M.t1 (M.t0 q.1) = M.t1 (M.t2 (M.t0 (M.t2 q.1)))
    rw [← hM.t0_t2, hM.t2_t2]
  have hS_nonempty : Nonempty S := by
    have hpos : 0 < Fintype.card S := by omega
    exact Fintype.card_pos_iff.mp hpos
  obtain ⟨q0⟩ := hS_nonempty
  -- Every two elements of `S` are in the same `α`-orbit (since `V = 1` and `c` is constant on orbits).
  have hα_same : ∀ q : S, Equiv.Perm.SameCycle α q0 q := by
    intro q
    have hsv : M.SameVertex q0.1 q.1 := by
      have : Subsingleton (Quot M.vStep) := Finite.card_le_one_iff_subsingleton.mp (by omega)
      exact Subsingleton.elim _ _
    rcases hM.sameVertex_iff_orbits.mp hsv with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨-(k : ℤ), ?_⟩
      apply Subtype.ext
      have hiter : ∀ m : ℕ, ((α⁻¹ ^ m) q0).1 = M.vertexStep^[m] q0.1 := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih =>
          rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply']
          change M.t2 (M.t1 ((α⁻¹ ^ m) q0).1) = M.t2 (M.t1 (M.vertexStep^[m] q0.1))
          rw [ih]
      rw [zpow_neg, zpow_natCast, ← inv_pow, hiter k]
      exact hk
    · exfalso
      have hcol : ∀ m : ℕ, c (M.vertexStep^[m] (M.t1 q0.1)) = true := by
        intro m
        induction m with
        | zero =>
          have h := (hc q0.1).2.1; rw [q0.2] at h
          cases hc1 : c (M.t1 q0.1) with | false => exact absurd hc1 h | true => simpa using hc1
        | succ m ih =>
          rw [Function.iterate_succ_apply']
          change c (M.t2 (M.t1 _)) = true
          rw [bool_ne2 (hc _).2.1 (hc _).2.2, ih]
      have h1 := hcol k
      rw [hk, q.2] at h1
      exact Bool.noConfusion h1
  -- Same for `γ`: every two elements of `S` are in the same `γ`-orbit (since `F = 1`).
  have hγ_same : ∀ q : S, Equiv.Perm.SameCycle γ q0 q := by
    intro q
    have hsf : M.SameFace q0.1 q.1 := by
      have : Subsingleton (Quot M.fStep) := Finite.card_le_one_iff_subsingleton.mp (by omega)
      exact Subsingleton.elim _ _
    rcases hM.sameFace_iff_orbits.mp hsf with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨(k : ℤ), ?_⟩
      apply Subtype.ext
      have hiter : ∀ m : ℕ, ((γ ^ m) q0).1 = M.faceStep^[m] q0.1 := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih =>
          rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply']
          change M.t1 (M.t0 ((γ ^ m) q0).1) = M.t1 (M.t0 (M.faceStep^[m] q0.1))
          rw [ih]
      rw [zpow_natCast, hiter k]
      exact hk
    · exfalso
      have hcol : ∀ m : ℕ, c (M.faceStep^[m] (M.t0 q0.1)) = true := by
        intro m
        induction m with
        | zero =>
          have h := (hc q0.1).1; rw [q0.2] at h
          cases hc1 : c (M.t0 q0.1) with | false => exact absurd hc1 h | true => simpa using hc1
        | succ m ih =>
          rw [Function.iterate_succ_apply']
          change c (M.t1 (M.t0 _)) = true
          rw [bool_ne2 (hc _).1 (hc _).2.1, ih]
      have h1 := hcol k
      rw [hk, q.2] at h1
      exact Bool.noConfusion h1
  -- Neither `α` nor `γ` has any fixed point (since `|S| = 2E ≥ 4` and each is a single orbit).
  have hα_nofix : ∀ q : S, α q ≠ q := by
    intro q hfix
    have hq : ∀ r : S, r = q := fun r => by
      obtain ⟨i, hi⟩ := (hα_same q).symm.trans (hα_same r)
      have hpow : (α ^ i) q = q := by
        have h1 : ∀ n : ℕ, (α ^ n) q = q := fun n => by
          induction n with | zero => rfl | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hfix]
        cases i with
        | ofNat n => exact h1 n
        | negSucc n =>
          rw [zpow_negSucc]
          exact Equiv.Perm.inv_eq_iff_eq.mpr (h1 (n + 1)).symm
      rw [← hi, hpow]
    have hle1 : Fintype.card S ≤ 1 := Fintype.card_le_one_iff.mpr fun a b => by rw [hq a, hq b]
    omega
  have hγ_nofix : ∀ q : S, γ q ≠ q := by
    intro q hfix
    have hq : ∀ r : S, r = q := fun r => by
      obtain ⟨i, hi⟩ := (hγ_same q).symm.trans (hγ_same r)
      have hpow : (γ ^ i) q = q := by
        have h1 : ∀ n : ℕ, (γ ^ n) q = q := fun n => by
          induction n with | zero => rfl | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hfix]
        cases i with
        | ofNat n => exact h1 n
        | negSucc n =>
          rw [zpow_negSucc]
          exact Equiv.Perm.inv_eq_iff_eq.mpr (h1 (n + 1)).symm
      rw [← hi, hpow]
    have hle1 : Fintype.card S ≤ 1 := Fintype.card_le_one_iff.mpr fun a b => by rw [hq a, hq b]
    omega
  have hβ_nofix : ∀ q : S, β q ≠ q := by
    intro q hfix
    have hval : M.t0 (M.t2 q.1) = q.1 := congrArg Subtype.val hfix
    exact hM.t0_ne_t2 q.1 (hM.t0_injective (by rw [hM.t0_t0]; exact hval.symm))
  have hα_cyc : α.IsCycle := ⟨q0, hα_nofix q0, fun q _ => hα_same q⟩
  have hγ_cyc : γ.IsCycle := ⟨q0, hγ_nofix q0, fun q _ => hγ_same q⟩
  have hα_supp : α.support.card = 2 * Nat.card (Quot M.eStep) := by
    rw [show α.support = Finset.univ from Finset.eq_univ_of_forall fun q => Equiv.Perm.mem_support.mpr (hα_nofix q),
        Finset.card_univ, hcardS]
  have hγ_supp : γ.support.card = 2 * Nat.card (Quot M.eStep) := by
    rw [show γ.support = Finset.univ from Finset.eq_univ_of_forall fun q => Equiv.Perm.mem_support.mpr (hγ_nofix q),
        Finset.card_univ, hcardS]
  have hβ_supp : β.support.card = 2 * Nat.card (Quot M.eStep) := by
    rw [show β.support = Finset.univ from Finset.eq_univ_of_forall fun q => Equiv.Perm.mem_support.mpr (hβ_nofix q),
        Finset.card_univ, hcardS]
  have hsign_α : Equiv.Perm.sign α = -1 := by
    rw [hα_cyc.sign, hα_supp, pow_mul]; norm_num
  have hsign_γ : Equiv.Perm.sign γ = -1 := by
    rw [hγ_cyc.sign, hγ_supp, pow_mul]; norm_num
  have hsign_β : Equiv.Perm.sign β = (-1 : ℤˣ) ^ (Nat.card (Quot M.eStep)) := by
    have h := (sign_of_involution β (fun q => Subtype.ext (by
      change M.t0 (M.t2 (M.t0 (M.t2 q.1))) = q.1
      rw [hM.t0_t2, hM.t0_t0, hM.t2_t2]))).2
    rw [hβ_supp, Nat.mul_div_right _ (by omega)] at h
    exact h
  have hsign_eq : (-1 : ℤˣ) ^ (Nat.card (Quot M.eStep)) = 1 := by
    have hmul : Equiv.Perm.sign γ = Equiv.Perm.sign α * Equiv.Perm.sign β := by
      rw [hprod, map_mul]
    rw [hsign_γ, hsign_α, hsign_β] at hmul
    have h1 := congrArg (fun u : ℤˣ => (-1 : ℤˣ) * u) hmul
    simpa [← mul_assoc] using h1.symm
  -- `(-1 : ℤˣ) ^ E = 1` implies `Even E`.
  by_contra hodd
  have hodd' : Odd (Nat.card (Quot M.eStep)) := Nat.not_even_iff_odd.mp hodd
  rw [hodd'.neg_one_pow] at hsign_eq
  exact absurd (congrArg Units.val hsign_eq) (by decide)

end ContractionHelpers

/-! ## 3. Euler characteristic upper bound and orientable parity -/

/-- Joint induction proving for every closed map `M`:
1. `M.eulerChar ≤ 2`,
2. if `M.IsOrientable` then `Even M.eulerChar`,
3. if `M.eulerChar = 2` then `M.IsOrientable`. -/
private theorem closed_surface_invariants :
    ∀ E (M : Map), M.IsClosed → Nat.card (Quot M.eStep) = E →
      M.eulerChar ≤ 2 ∧ (M.IsOrientable → Even M.eulerChar) ∧ (M.eulerChar = 2 → M.IsOrientable) := by
  intro E
  induction E using Nat.strong_induction_on with
  | ind E ih =>
    intro M hM hE
    have hF_eq : M.F = 4 * E := by rw [← hE]; exact M.F_eq_four_mul_edges hM
    have hE_pos : 0 < E := by have := hM.F_pos; omega
    by_cases hE1 : E = 1
    · -- Base case: `E = 1`, `M.F = 4`. Pick `x : Fin M.F`; its 4 flags are `x, t0 x, t2 x, t0 (t2 x)`.
      subst hE1
      let x : Fin M.F := ⟨0, hM.F_pos⟩
      have hall : ∀ z : Fin M.F, M.SameEdge x z := by
        have : Subsingleton (Quot M.eStep) := Finite.card_le_one_iff_subsingleton.mp (by omega)
        intro z; exact Subsingleton.elim _ _
      -- Check the 3 possibilities for `M.t1 x ∈ {M.t0 x, M.t2 x, M.t0 (M.t2 x)}`.
      rcases (M.sameEdge_iff hM).mp (hall (M.t1 x)) with h1 | h1 | h1 | h1
      · exact absurd h1 (hM.t1_ne x)
      · -- Case `t1 x = t0 x`: `t1 (t2 x) = t0 (t2 x)` (single loop on the sphere: `V = 1, E = 1, F = 2, χ = 2`).
        have ht1_t0 : M.t1 (M.t0 x) = x := by rw [← h1, hM.t1_t1]
        have ht1_t2 : M.t1 (M.t2 x) = M.t0 (M.t2 x) := by
          rcases (M.sameEdge_iff hM).mp (hall (M.t1 (M.t2 x))) with h2 | h2 | h2 | h2
          · exact absurd (hM.t1_injective (h2.trans ht1_t0.symm)) (hM.t0_ne_t2 x).symm
          · exact absurd (hM.t1_injective (h2.trans h1.symm)) (hM.t2_ne x)
          · exact absurd h2 (hM.t1_ne (M.t2 x))
          · exact h2
        have ht1_t02 : M.t1 (M.t0 (M.t2 x)) = M.t2 x := by rw [← ht1_t2, hM.t1_t1]
        have hV1 : Nat.card (Quot M.vStep) = 1 := by
          have hto : ∀ z : Fin M.F, M.SameVertex x z := fun z => by
            rcases (M.sameEdge_iff hM).mp (hall z) with hz | hz | hz | hz
            · rw [hz]; exact M.sameVertex_refl x
            · rw [hz, ← h1]; exact M.sameVertex_t1 x
            · rw [hz]; exact M.sameVertex_t2 x
            · rw [hz, ← ht1_t2]; exact (M.sameVertex_t2 x).trans (M.sameVertex_t1 _)
          exact card_quot_fin_eq (fun _ : Fin M.F => (⟨0, by omega⟩ : Fin 1))
            (fun k => ⟨x, Subsingleton.elim _ _⟩) (fun _ _ _ => rfl)
            (fun a b _ => sameVertex_iff_eqvGen.mp ((hto a).symm.trans (hto b)))
        have hF2_eq : Nat.card (Quot M.fStep) = 2 := by
          let cls : Fin M.F → Fin 2 := fun z =>
            if z = x ∨ z = M.t0 x then ⟨0, by omega⟩ else ⟨1, by omega⟩
          have hinv : ∀ a b, M.fStep a b → cls a = cls b := by
            rintro a _ (rfl | rfl)
            · rcases (M.sameEdge_iff hM).mp (hall a) with ha | ha | ha | ha <;> rw [ha]
              · simp [cls]
              · simp [cls, hM.t0_t0]
              · simp [cls, hM.t2_ne x, hM.t0_ne_t2 x |>.symm,
                  show M.t0 (M.t2 x) ≠ x from fun h => hM.t0_ne_t2 x (hM.t0_injective (by rw [hM.t0_t0]; exact h.symm)),
                  show M.t0 (M.t2 x) ≠ M.t0 x from fun h => hM.t2_ne x (hM.t0_injective h)]
              · simp [cls, hM.t0_t0, hM.t2_ne x, hM.t0_ne_t2 x |>.symm,
                  show M.t0 (M.t2 x) ≠ x from fun h => hM.t0_ne_t2 x (hM.t0_injective (by rw [hM.t0_t0]; exact h.symm)),
                  show M.t0 (M.t2 x) ≠ M.t0 x from fun h => hM.t2_ne x (hM.t0_injective h)]
            · rcases (M.sameEdge_iff hM).mp (hall a) with ha | ha | ha | ha <;> rw [ha]
              · simp [cls, h1]
              · simp [cls, ht1_t0]
              · simp [cls, ht1_t2, hM.t2_ne x, hM.t0_ne_t2 x |>.symm,
                  show M.t0 (M.t2 x) ≠ x from fun h => hM.t0_ne_t2 x (hM.t0_injective (by rw [hM.t0_t0]; exact h.symm)),
                  show M.t0 (M.t2 x) ≠ M.t0 x from fun h => hM.t2_ne x (hM.t0_injective h)]
              · simp [cls, ht1_t02, hM.t2_ne x, hM.t0_ne_t2 x |>.symm,
                  show M.t0 (M.t2 x) ≠ x from fun h => hM.t0_ne_t2 x (hM.t0_injective (by rw [hM.t0_t0]; exact h.symm)),
                  show M.t0 (M.t2 x) ≠ M.t0 x from fun h => hM.t2_ne x (hM.t0_injective h)]
          have hconn : ∀ a b, cls a = cls b → Relation.EqvGen M.fStep a b := by
            intro a b hab
            rcases (M.sameEdge_iff hM).mp (hall a) with ha | ha | ha | ha <;>
            rcases (M.sameEdge_iff hM).mp (hall b) with hb | hb | hb | hb <;> rw [ha, hb] at hab ⊢
            all_goals try exact Relation.EqvGen.refl _
            all_goals try exact Relation.EqvGen.rel _ _ (Or.inl rfl)
            all_goals try exact Relation.EqvGen.rel _ _ (Or.inl (hM.t0_t0 _).symm)
            all_goals exfalso; simp [cls, hM.t2_ne x, hM.t0_ne_t2 x |>.symm,
              show M.t0 (M.t2 x) ≠ x from fun h => hM.t0_ne_t2 x (hM.t0_injective (by rw [hM.t0_t0]; exact h.symm)),
              show M.t0 (M.t2 x) ≠ M.t0 x from fun h => hM.t2_ne x (hM.t0_injective h)] at hab
          have hsurj : Function.Surjective cls := by
            intro k; fin_cases k
            · exact ⟨x, by simp [cls]⟩
            · exact ⟨M.t2 x, by simp [cls, hM.t2_ne x, hM.t0_ne_t2 x |>.symm]⟩
          exact card_quot_fin_eq cls hsurj hinv hconn
        have hχ2 : M.eulerChar = 2 := by unfold eulerChar; rw [hV1, hE, hF2_eq]; rfl
        have ho : M.IsOrientable := by
          refine ⟨fun z => decide (z = M.t0 x ∨ z = M.t2 x), fun z => ?_⟩
          rcases (M.sameEdge_iff hM).mp (hall z) with hz | hz | hz | hz <;> rw [hz]
          · simp [h1, hM.t0_ne x |>.symm, hM.t2_ne x |>.symm]
          · simp [hM.t0_t0, hM.t0_ne x |>.symm, hM.t2_ne x |>.symm, ht1_t0, ← hM.t0_t2,
              show M.t0 (M.t2 x) ≠ M.t0 x from fun h => hM.t2_ne x (hM.t0_injective h),
              hM.t0_ne (M.t2 x)]
          · simp [hM.t2_t2, hM.t0_ne x |>.symm, hM.t2_ne x |>.symm, ht1_t2,
              show M.t0 (M.t2 x) ≠ M.t0 x from fun h => hM.t2_ne x (hM.t0_injective h),
              hM.t0_ne (M.t2 x)]
          · rw [hM.t0_t0, ht1_t02, show M.t2 (M.t0 (M.t2 x)) = M.t0 x from by rw [hM.t0_t2, hM.t2_t2]]
            simp [show M.t0 (M.t2 x) ≠ M.t0 x from fun h => hM.t2_ne x (hM.t0_injective h),
              hM.t0_ne (M.t2 x)]
        exact ⟨by omega, fun _ => by rw [hχ2]; exact even_two, fun _ => ho⟩
      · -- Case `t1 x = t2 x`: dual of previous case (`V = 2, E = 1, F = 1, χ = 2`).
        have ht1_t2 : M.t1 (M.t2 x) = x := by rw [← h1, hM.t1_t1]
        have ht1_t0 : M.t1 (M.t0 x) = M.t0 (M.t2 x) := by
          rcases (M.sameEdge_iff hM).mp (hall (M.t1 (M.t0 x))) with h2 | h2 | h2 | h2
          · exact absurd (hM.t1_injective (h2.trans ht1_t2.symm)) (hM.t0_ne_t2 x)
          · exact absurd h2 (hM.t1_ne (M.t0 x))
          · exact absurd (hM.t1_injective (h2.trans h1.symm)) (hM.t0_ne x)
          · exact h2
        have ht1_t02 : M.t1 (M.t0 (M.t2 x)) = M.t0 x := by rw [← ht1_t0, hM.t1_t1]
        have hF1 : Nat.card (Quot M.fStep) = 1 := by
          have hto : ∀ z : Fin M.F, M.SameFace x z := fun z => by
            rcases (M.sameEdge_iff hM).mp (hall z) with hz | hz | hz | hz <;> rw [hz]
            · exact M.sameFace_refl x
            · exact M.sameFace_t0 x
            · rw [← h1]; exact M.sameFace_t1 x
            · rw [← ht1_t0]; exact (M.sameFace_t0 x).trans (M.sameFace_t1 _)
          exact card_quot_fin_eq (fun _ : Fin M.F => (⟨0, by omega⟩ : Fin 1))
            (fun k => ⟨x, Subsingleton.elim _ _⟩) (fun _ _ _ => rfl)
            (fun a b _ => sameFace_iff_eqvGen.mp ((hto a).symm.trans (hto b)))
        have hV2 : Nat.card (Quot M.vStep) = 2 := by
          let cls : Fin M.F → Fin 2 := fun z =>
            if z = x ∨ z = M.t2 x then ⟨0, by omega⟩ else ⟨1, by omega⟩
          have hinv : ∀ a b, M.vStep a b → cls a = cls b := by
            rintro a _ (rfl | rfl)
            · rcases (M.sameEdge_iff hM).mp (hall a) with ha | ha | ha | ha <;> rw [ha]
              · simp [cls, h1]
              · simp [cls, ht1_t0, hM.t0_ne x, hM.t0_ne_t2 x,
                  show M.t0 (M.t2 x) ≠ x from fun h => hM.t0_ne_t2 x (hM.t0_injective (by rw [hM.t0_t0]; exact h.symm)),
                  hM.t0_ne (M.t2 x)]
              · simp [cls, ht1_t2]
              · simp [cls, ht1_t02, hM.t0_ne x, hM.t0_ne_t2 x,
                  show M.t0 (M.t2 x) ≠ x from fun h => hM.t0_ne_t2 x (hM.t0_injective (by rw [hM.t0_t0]; exact h.symm)),
                  hM.t0_ne (M.t2 x)]
            · rcases (M.sameEdge_iff hM).mp (hall a) with ha | ha | ha | ha <;> rw [ha]
              · simp [cls]
              · simp [cls, ← hM.t0_t2, hM.t0_ne x, hM.t0_ne_t2 x,
                  show M.t0 (M.t2 x) ≠ x from fun h => hM.t0_ne_t2 x (hM.t0_injective (by rw [hM.t0_t0]; exact h.symm)),
                  hM.t0_ne (M.t2 x)]
              · simp [cls, hM.t2_t2]
              · rw [show M.t2 (M.t0 (M.t2 x)) = M.t0 x from by rw [hM.t0_t2, hM.t2_t2]]
                simp [cls, hM.t0_ne x, hM.t0_ne_t2 x,
                  show M.t0 (M.t2 x) ≠ x from fun h => hM.t0_ne_t2 x (hM.t0_injective (by rw [hM.t0_t0]; exact h.symm)),
                  hM.t0_ne (M.t2 x)]
          have hconn : ∀ a b, cls a = cls b → Relation.EqvGen M.vStep a b := by
            intro a b hab
            rcases (M.sameEdge_iff hM).mp (hall a) with ha | ha | ha | ha <;>
            rcases (M.sameEdge_iff hM).mp (hall b) with hb | hb | hb | hb <;> rw [ha, hb] at hab ⊢
            all_goals try exact Relation.EqvGen.refl _
            all_goals try exact Relation.EqvGen.rel _ _ (Or.inr rfl)
            all_goals try exact Relation.EqvGen.rel _ _ (Or.inr (hM.t2_t2 _).symm)
            all_goals try exact Relation.EqvGen.rel _ _ (Or.inr (hM.t0_t2 x))
            all_goals try exact Relation.EqvGen.rel _ _ (Or.inr (show M.t0 x = M.t2 (M.t0 (M.t2 x)) from by rw [hM.t0_t2, hM.t2_t2]))
            all_goals exfalso; simp [cls, hM.t0_ne x, hM.t0_ne_t2 x,
              show M.t0 (M.t2 x) ≠ x from fun h => hM.t0_ne_t2 x (hM.t0_injective (by rw [hM.t0_t0]; exact h.symm)),
              hM.t0_ne (M.t2 x)] at hab
          have hsurj : Function.Surjective cls := by
            intro k; fin_cases k
            · exact ⟨x, by simp [cls]⟩
            · exact ⟨M.t0 x, by simp [cls, hM.t0_ne x, hM.t0_ne_t2 x]⟩
          exact card_quot_fin_eq cls hsurj hinv hconn
        have hχ2 : M.eulerChar = 2 := by unfold eulerChar; rw [hV2, hE, hF1]; rfl
        have ho : M.IsOrientable := by
          refine ⟨fun z => decide (z = M.t0 x ∨ z = M.t2 x), fun z => ?_⟩
          rcases (M.sameEdge_iff hM).mp (hall z) with hz | hz | hz | hz <;> rw [hz]
          · simp [h1, hM.t0_ne x |>.symm, hM.t2_ne x |>.symm]
          · simp [hM.t0_t0, hM.t0_ne x |>.symm, hM.t2_ne x |>.symm, ht1_t0, ← hM.t0_t2,
              show M.t0 (M.t2 x) ≠ M.t0 x from fun h => hM.t2_ne x (hM.t0_injective h),
              hM.t0_ne (M.t2 x)]
          · simp [hM.t2_t2, hM.t0_ne x |>.symm, hM.t2_ne x |>.symm, ht1_t2,
              show M.t0 (M.t2 x) ≠ M.t0 x from fun h => hM.t2_ne x (hM.t0_injective h),
              hM.t0_ne (M.t2 x)]
          · rw [hM.t0_t0, ht1_t02, show M.t2 (M.t0 (M.t2 x)) = M.t0 x from by rw [hM.t0_t2, hM.t2_t2]]
            simp [show M.t0 (M.t2 x) ≠ M.t0 x from fun h => hM.t2_ne x (hM.t0_injective h),
              hM.t0_ne (M.t2 x)]
        exact ⟨by omega, fun _ => by rw [hχ2]; exact even_two, fun _ => ho⟩
      · -- Case `t1 x = t0 (t2 x)`: projective plane (`V = 1, E = 1, F = 1, χ = 1`, NOT orientable).
        have ht1_t02 : M.t1 (M.t0 (M.t2 x)) = x := by rw [← h1, hM.t1_t1]
        have ht1_t0 : M.t1 (M.t0 x) = M.t2 x := by
          rcases (M.sameEdge_iff hM).mp (hall (M.t1 (M.t0 x))) with h2 | h2 | h2 | h2
          · exact absurd (hM.t0_injective (hM.t1_injective (h2.trans ht1_t02.symm))) (hM.t2_ne x).symm
          · exact absurd h2 (hM.t1_ne (M.t0 x))
          · exact h2
          · exact absurd (hM.t1_injective (h2.trans h1.symm)) (hM.t0_ne x)
        have hV1 : Nat.card (Quot M.vStep) = 1 := by
          have hto : ∀ z : Fin M.F, M.SameVertex x z := fun z => by
            rcases (M.sameEdge_iff hM).mp (hall z) with hz | hz | hz | hz <;> rw [hz]
            · exact M.sameVertex_refl x
            · exact (M.sameVertex_t2 x).trans (by rw [← ht1_t0]; exact (M.sameVertex_t1 (M.t0 x)).symm)
            · exact M.sameVertex_t2 x
            · rw [← h1]; exact M.sameVertex_t1 x
          exact card_quot_fin_eq (fun _ : Fin M.F => (⟨0, by omega⟩ : Fin 1))
            (fun k => ⟨x, Subsingleton.elim _ _⟩) (fun _ _ _ => rfl)
            (fun a b _ => sameVertex_iff_eqvGen.mp ((hto a).symm.trans (hto b)))
        have hF1 : Nat.card (Quot M.fStep) = 1 := by
          have hto : ∀ z : Fin M.F, M.SameFace x z := fun z => by
            rcases (M.sameEdge_iff hM).mp (hall z) with hz | hz | hz | hz <;> rw [hz]
            · exact M.sameFace_refl x
            · exact M.sameFace_t0 x
            · rw [← ht1_t0]; exact (M.sameFace_t0 x).trans (M.sameFace_t1 _)
            · rw [← h1]; exact M.sameFace_t1 x
          exact card_quot_fin_eq (fun _ : Fin M.F => (⟨0, by omega⟩ : Fin 1))
            (fun k => ⟨x, Subsingleton.elim _ _⟩) (fun _ _ _ => rfl)
            (fun a b _ => sameFace_iff_eqvGen.mp ((hto a).symm.trans (hto b)))
        have hχ1 : M.eulerChar = 1 := by unfold eulerChar; rw [hV1, hE, hF1]; rfl
        have hno : ¬ M.IsOrientable := by
          rintro ⟨c, hc⟩
          have ha := (hc x).2.2
          have hb := (hc (M.t2 x)).1
          have hd := (hc x).2.1
          rw [h1] at hd
          exact hd (bool_ne2 ha hb)
        exact ⟨by omega, fun ho => absurd ho hno, fun h2 => by omega⟩
    · -- Inductive step: `E ≥ 2`.
      have hE2 : 2 ≤ Nat.card (Quot M.eStep) := by omega
      by_cases hnl : ∃ x : Fin M.F, ¬ M.SameVertex x (M.t0 x)
      · obtain ⟨x, hx⟩ := hnl
        obtain ⟨M', hM', hE', hχ', ho'⟩ := contract_nonLoop hM x hx hE2
        obtain ⟨h1, h2, h3⟩ := ih (E - 1) (by omega) M' hM' (by omega)
        exact ⟨by omega, fun ho => by rw [← hχ']; exact h2 (ho'.mpr ho), fun hχ => ho'.mp (h3 (by omega))⟩
      · push Not at hnl
        by_cases hnf : ∃ x : Fin M.F, ¬ M.SameFace x (M.t2 x)
        · -- Dual has a non-loop edge!
          obtain ⟨x, hx⟩ := hnf
          have hdual_nl : ¬ M.dual.SameVertex x (M.dual.t0 x) :=
            fun h => hx (dual_sameVertex_iff.mp h)
          have hM_dual : M.dual.IsClosed := dual_isClosed_iff.mpr hM
          have hE_dual : Nat.card (Quot M.dual.eStep) = E := by
            have h1 := M.dual.F_eq_four_mul_edges hM_dual
            change M.F = 4 * Nat.card (Quot M.dual.eStep) at h1
            omega
          obtain ⟨M', hM', hE', hχ', ho'⟩ := contract_nonLoop hM_dual x hdual_nl (by omega)
          obtain ⟨h1, h2, h3⟩ := ih (E - 1) (by omega) M' hM' (by omega)
          rw [dual_eulerChar] at hχ'
          rw [dual_isOrientable_iff] at ho'
          exact ⟨by omega, fun ho => by rw [← hχ']; exact h2 (ho'.mpr ho), fun hχ => ho'.mp (h3 (by omega))⟩
        · push Not at hnf
          -- Every `t0` keeps vertex (`V = 1`) and every `t2` keeps face (`F = 1`).
          let x : Fin M.F := ⟨0, hM.F_pos⟩
          have hV1 : Nat.card (Quot M.vStep) = 1 := by
            have hall : ∀ z : Fin M.F, M.SameVertex x z := fun z =>
              eqvGen_cls_eq (Quot.mk M.vStep) (fun a b hab => by
                rcases hab with rfl | rfl | rfl
                · exact hnl a
                · exact M.sameVertex_t1 a
                · exact M.sameVertex_t2 a) (hM.connected x z)
            exact card_quot_fin_eq (fun _ : Fin M.F => (⟨0, by omega⟩ : Fin 1))
              (fun k => ⟨x, Subsingleton.elim _ _⟩) (fun _ _ _ => rfl)
              (fun a b _ => sameVertex_iff_eqvGen.mp ((hall a).symm.trans (hall b)))
          have hF1 : Nat.card (Quot M.fStep) = 1 := by
            have hall : ∀ z : Fin M.F, M.SameFace x z := fun z =>
              eqvGen_cls_eq (Quot.mk M.fStep) (fun a b hab => by
                rcases hab with rfl | rfl | rfl
                · exact M.sameFace_t0 a
                · exact M.sameFace_t1 a
                · exact hnf a) (hM.connected x z)
            exact card_quot_fin_eq (fun _ : Fin M.F => (⟨0, by omega⟩ : Fin 1))
              (fun k => ⟨x, Subsingleton.elim _ _⟩) (fun _ _ _ => rfl)
              (fun a b _ => sameFace_iff_eqvGen.mp ((hall a).symm.trans (hall b)))
          have hχ_eq : M.eulerChar = 2 - (E : ℤ) := by
            unfold eulerChar; rw [hV1, hE, hF1]; omega
          refine ⟨by omega, ?_, fun h2 => by omega⟩
          intro ho
          obtain ⟨k, hk⟩ := even_edges_of_single_vertex_face_orientable hM ho hV1 hF1 hE2
          rw [hE] at hk
          exact ⟨1 - (k : ℤ), by omega⟩

/-- Every closed map has Euler characteristic at most `2`. -/
theorem eulerChar_le_two {M : Map} (hM : M.IsClosed) : M.eulerChar ≤ 2 :=
  (closed_surface_invariants (Nat.card (Quot M.eStep)) M hM rfl).1

/-- Every orientable closed map has even Euler characteristic. -/
theorem even_eulerChar_of_isOrientable {M : Map} (hM : M.IsClosed) (ho : M.IsOrientable) :
    Even M.eulerChar :=
  (closed_surface_invariants (Nat.card (Quot M.eStep)) M hM rfl).2.1 ho

/-- Every closed map with Euler characteristic `2` is orientable (the sphere). -/
theorem isOrientable_of_eulerChar_eq_two {M : Map} (hM : M.IsClosed) (hχ : M.eulerChar = 2) :
    M.IsOrientable :=
  (closed_surface_invariants (Nat.card (Quot M.eStep)) M hM rfl).2.2 hχ

end Map

end

end MinorDecomp
