module

public import MinorDecomp.Maps.Surfaces
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Sum

/-!
# Deleting and contracting one edge in a closed map

This file defines single-edge deletion (`Map.deleteEdge`) and single-edge contraction
(`Map.contractEdge`, defined as deletion in the dual: `(M.dual.deleteEdge x).dual`) on
combinatorial maps (`MinorDecomp/Statement/Surface.lean`), and proves how they affect closedness,
vertices, edges, faces, Euler characteristic, and orientability.

## Main definitions

* `Map.deleteEdge M x`: deletes the 4-flag edge of `x` from `M`, keeping `τ₀` and `τ₂` on the
  remaining flags and rerouting `τ₁` past the deleted edge along vertex rotations (`τ₁`, `τ₁τ₂τ₁`,
  or `τ₁τ₂τ₁τ₂τ₁`).
* `Map.contractEdge M x`: `(M.dual.deleteEdge x).dual`, contracting the edge of `x`.
* `Map.deleteEdgeEquiv` and `Map.contractEdgeEquiv`: canonical bijections between the flags of the
  new map and `{z : Fin M.F // ¬ M.SameEdge x z}`.

## Main results

For a closed map `M` with at least two edges (`2 ≤ Nat.card (Quot M.eStep)`):

* **Deletion (`deleteEdge M x`)**:
  - Vertex orbits of remaining flags are always unchanged (`deleteEdge_sameVertex_iff`). The vertex
    count drops by 1 when `x` is pendant (`M.t1 x = M.t2 x ∨ M.t1 (M.t0 x) = M.t0 (M.t2 x)`), and
    stays unchanged otherwise (`card_vStep_deleteEdge_of_pendant`,
    `card_vStep_deleteEdge_of_not_pendant`).
  - Orientation always restricts (`isOrientable_deleteEdge_of_isOrientable`).
  - **Two distinct faces (`¬ M.SameFace x (M.t2 x)`)**: `deleteEdge M x` is always closed, merges
    the two faces (`F' = F - 1`, `V' = V`, `E' = E - 1`, `χ' = χ`), and preserves orientability
    (`deleteEdge_isClosed_of_not_sameFace`, `deleteEdge_sameFace_iff_of_not_sameFace`,
    `eulerChar_deleteEdge_of_not_sameFace`, `isOrientable_deleteEdge_iff_of_not_sameFace`).
  - **Pendant edge (`M.t1 x = M.t2 x ∨ M.t1 (M.t0 x) = M.t0 (M.t2 x)`)**: `deleteEdge M x` is
    always closed, preserves all faces (`F' = F`, `V' = V - 1`, `E' = E - 1`, `χ' = χ`), and
    preserves orientability (`deleteEdge_isClosed_of_pendant`, `deleteEdge_sameFace_iff_of_pendant`,
    `eulerChar_deleteEdge_of_pendant`, `isOrientable_deleteEdge_iff_of_pendant`).
  - **Same face, non-pendant, untwisted (`M.SameFaceOrbit (M.t0 x) (M.t2 x)`), connected**:
    `deleteEdge M x` is closed, splits the face into two (`F' = F + 1`, `V' = V`, `E' = E - 1`),
    and increases Euler characteristic by 2 (`eulerChar_deleteEdge_of_sameFaceOrbit_t0`).
  - **Same face, non-pendant, twisted (`M.SameFaceOrbit x (M.t2 x)`), connected**:
    `M` is non-orientable (`not_isOrientable_of_sameFaceOrbit_t2`), `deleteEdge M x` is closed,
    preserves faces (`F' = F`, `V' = V`, `E' = E - 1`), and increases Euler characteristic by 1
    (`eulerChar_deleteEdge_of_sameFaceOrbit`).
* **Contraction (`contractEdge M x`)** for any non-loop edge (`¬ M.SameVertex x (M.t0 x)`), proved
  by duality from the distinct-face deletion case:
  `contractEdge_isClosed`, `card_vStep_contractEdge`, `card_eStep_contractEdge`,
  `card_fStep_contractEdge`, `contractEdge_sameFace_iff`, `contractEdge_sameVertex_iff`,
  `eulerChar_contractEdge`, `isOrientable_contractEdge_iff`.
-/

namespace MinorDecomp

namespace Map

/-! ## Edge-complement helpers and definitions -/

/-- Remaining flags after removing the edge of `x`. -/
public abbrev EdgeCompl (M : Map) (x : Fin M.F) : Type :=
  { z : Fin M.F // ¬ M.SameEdge x z }

/-- In a closed map, the edge of `x` has cardinality `4`. -/
public theorem card_sameEdge_eq_four {M : Map} (hM : M.IsClosed) (x : Fin M.F) :
    Nat.card { z : Fin M.F // M.SameEdge x z } = 4 := by
  let f : Fin 4 → { z : Fin M.F // M.SameEdge x z } := fun i =>
    match i.1 with
    | 0 => ⟨x, M.sameEdge_refl x⟩
    | 1 => ⟨M.t0 x, M.sameEdge_t0 x⟩
    | 2 => ⟨M.t2 x, M.sameEdge_t2 x⟩
    | _ => ⟨M.t0 (M.t2 x), (M.sameEdge_t2 x).trans (M.sameEdge_t0 _)⟩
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

/-- In a closed map, the edge complement has `M.F - 4` flags. -/
public theorem card_edgeCompl_add_four {M : Map} (hM : M.IsClosed) (x : Fin M.F) :
    Nat.card (M.EdgeCompl x) + 4 = M.F := by
  classical
  have hsum := Nat.card_congr (Equiv.sumCompl (M.SameEdge x))
  rw [card_sum_eq, card_sameEdge_eq_four hM x, Nat.card_fin] at hsum
  change 4 + Nat.card (M.EdgeCompl x) = M.F at hsum
  omega

/-- Auxiliary rerouted `τ₁` on `M.EdgeCompl x` for edge deletion. -/
noncomputable def delT1Aux (M : Map) (x : Fin M.F) (p : M.EdgeCompl x) : M.EdgeCompl x := by
  classical
  exact
    if h1 : ¬ M.SameEdge x (M.t1 p.1) then ⟨M.t1 p.1, h1⟩
    else if h2 : ¬ M.SameEdge x (M.t1 (M.t2 (M.t1 p.1))) then ⟨M.t1 (M.t2 (M.t1 p.1)), h2⟩
    else if h3 : ¬ M.SameEdge x (M.t1 (M.t2 (M.t1 (M.t2 (M.t1 p.1))))) then
      ⟨M.t1 (M.t2 (M.t1 (M.t2 (M.t1 p.1)))), h3⟩
    else p

/-- Canonical bijection between `Fin (Nat.card (M.EdgeCompl x))` and `M.EdgeCompl x`. -/
noncomputable def edgeComplEquiv (M : Map) (x : Fin M.F) :
    Fin (Nat.card (M.EdgeCompl x)) ≃ M.EdgeCompl x :=
  (Finite.equivFinOfCardEq rfl).symm

/-- Delete the edge of flag `x` from `M`: keep `τ₀` and `τ₂` on the remaining flags, and skip over
the deleted edge along vertex rotations (`τ₁`, `τ₁τ₂τ₁`, or `τ₁τ₂τ₁τ₂τ₁`) for `τ₁`. -/
public noncomputable def deleteEdge (M : Map) (x : Fin M.F) : Map where
  F := Nat.card (M.EdgeCompl x)
  t0 z :=
    let p := M.edgeComplEquiv x z
    (M.edgeComplEquiv x).symm ⟨M.t0 p.1, fun h => p.2 (h.trans (M.sameEdge_t0 p.1).symm)⟩
  t1 z := (M.edgeComplEquiv x).symm (M.delT1Aux x (M.edgeComplEquiv x z))
  t2 z :=
    let p := M.edgeComplEquiv x z
    (M.edgeComplEquiv x).symm ⟨M.t2 p.1, fun h => p.2 (h.trans (M.sameEdge_t2 p.1).symm)⟩

/-- Contract the edge of flag `x` in `M`, defined as deleting `x` in the dual map and dualizing
back. -/
@[expose] public noncomputable def contractEdge (M : Map) (x : Fin M.F) : Map :=
  (M.dual.deleteEdge x).dual

/-- Canonical bijection between the flags of `M.deleteEdge x` and `{z : Fin M.F // ¬ M.SameEdge x z}`. -/
public noncomputable def deleteEdgeEquiv (M : Map) (x : Fin M.F) :
    Fin (M.deleteEdge x).F ≃ { z : Fin M.F // ¬ M.SameEdge x z } :=
  M.edgeComplEquiv x

/-- Canonical bijection between the flags of `M.contractEdge x` and
`{z : Fin M.F // ¬ M.SameEdge x z}`. -/
public noncomputable def contractEdgeEquiv (M : Map) (x : Fin M.F) :
    Fin (M.contractEdge x).F ≃ { z : Fin M.F // ¬ M.SameEdge x z } :=
  (M.dual.deleteEdgeEquiv x).trans (Equiv.subtypeEquivRight fun _ => not_congr M.dual_sameEdge_iff)

public section

theorem deleteEdge_F_add_four {M : Map} (hM : M.IsClosed) (x : Fin M.F) :
    (M.deleteEdge x).F + 4 = M.F :=
  card_edgeCompl_add_four hM x

theorem contractEdge_F_add_four {M : Map} (hM : M.IsClosed) (x : Fin M.F) :
    (M.contractEdge x).F + 4 = M.F :=
  card_edgeCompl_add_four (dual_isClosed_iff.mpr hM) x

theorem deleteEdgeEquiv_t0 (M : Map) (x : Fin M.F) (z : Fin (M.deleteEdge x).F) :
    (M.deleteEdgeEquiv x ((M.deleteEdge x).t0 z)).1 = M.t0 (M.deleteEdgeEquiv x z).1 :=
  congrArg Subtype.val (Equiv.apply_symm_apply (M.edgeComplEquiv x) _)

theorem deleteEdgeEquiv_t2 (M : Map) (x : Fin M.F) (z : Fin (M.deleteEdge x).F) :
    (M.deleteEdgeEquiv x ((M.deleteEdge x).t2 z)).1 = M.t2 (M.deleteEdgeEquiv x z).1 :=
  congrArg Subtype.val (Equiv.apply_symm_apply (M.edgeComplEquiv x) _)

theorem contractEdgeEquiv_t0 (M : Map) (x : Fin M.F) (z : Fin (M.contractEdge x).F) :
    (M.contractEdgeEquiv x ((M.contractEdge x).t0 z)).1 = M.t0 (M.contractEdgeEquiv x z).1 := by
  exact deleteEdgeEquiv_t2 M.dual x z

theorem contractEdgeEquiv_t2 (M : Map) (x : Fin M.F) (z : Fin (M.contractEdge x).F) :
    (M.contractEdgeEquiv x ((M.contractEdge x).t2 z)).1 = M.t2 (M.contractEdgeEquiv x z).1 := by
  exact deleteEdgeEquiv_t0 M.dual x z

end

private theorem deleteEdgeEquiv_t1 (M : Map) (x : Fin M.F) (z : Fin (M.deleteEdge x).F) :
    M.deleteEdgeEquiv x ((M.deleteEdge x).t1 z) = M.delT1Aux x (M.deleteEdgeEquiv x z) := by
  dsimp only [deleteEdge, deleteEdgeEquiv]
  exact Equiv.apply_symm_apply _ _

/-- When `M.t1 z` does not lie on the deleted edge `x`, `deleteEdge` leaves `t1` unchanged at `z`. -/
public theorem deleteEdgeEquiv_t1_of_not_sameEdge (M : Map) (x : Fin M.F)
    (z : Fin (M.deleteEdge x).F)
    (h : ¬ M.SameEdge x (M.t1 (M.deleteEdgeEquiv x z).1)) :
    (M.deleteEdgeEquiv x ((M.deleteEdge x).t1 z)).1 = M.t1 (M.deleteEdgeEquiv x z).1 := by
  rw [deleteEdgeEquiv_t1]
  simp [delT1Aux, h]

/-! ## Core properties of `delT1Aux` -/

private theorem delT1_exit_step3 {M : Map} (hM : M.IsClosed) (x : Fin M.F) {z : Fin M.F}
    (hz : ¬ M.SameEdge x z)
    (h1 : M.SameEdge x (M.t1 z))
    (h2 : M.SameEdge x (M.t1 (M.t2 (M.t1 z)))) :
    ¬ M.SameEdge x (M.t1 (M.t2 (M.t1 (M.t2 (M.t1 z))))) := by
  set a₁ := M.t1 z
  set a₂ := M.t1 (M.t2 a₁)
  set a₃ := M.t1 (M.t2 a₂)
  have ha₁_se : M.SameEdge a₁ a₂ := h1.symm.trans h2
  have ha₂_ne_a₁ : a₂ ≠ a₁ := fun h => by
    have ht2 : M.t2 a₁ = z := by
      have := congrArg M.t1 h
      rw [hM.t1_t1, show M.t1 a₁ = z from hM.t1_t1 z] at this
      exact this
    exact hz (ht2 ▸ h1.trans (M.sameEdge_t2 a₁))
  have ha₂_ne_t2a₁ : a₂ ≠ M.t2 a₁ := hM.t1_ne (M.t2 a₁)
  have ha₂_cases : a₂ = M.t0 a₁ ∨ a₂ = M.t0 (M.t2 a₁) := by
    rcases (M.sameEdge_iff hM).mp ha₁_se with h | h | h | h
    · exact absurd h ha₂_ne_a₁
    · exact Or.inl h
    · exact absurd h ha₂_ne_t2a₁
    · exact Or.inr h
  intro h3
  have ha₃_se : M.SameEdge a₁ a₃ := h1.symm.trans h3
  have hmem : a₃ = a₁ ∨ a₃ = M.t2 a₁ ∨ a₃ = a₂ ∨ a₃ = M.t2 a₂ := by
    rcases (M.sameEdge_iff hM).mp ha₃_se with h | h | h | h
    · exact Or.inl h
    · rcases ha₂_cases with h2' | h2'
      · exact Or.inr (Or.inr (Or.inl (h.trans h2'.symm)))
      · exact Or.inr (Or.inr (Or.inr (by rw [h, h2', hM.t0_t2, hM.t2_t2])))
    · exact Or.inr (Or.inl h)
    · rcases ha₂_cases with h2' | h2'
      · exact Or.inr (Or.inr (Or.inr (by rw [h, h2', hM.t0_t2])))
      · exact Or.inr (Or.inr (Or.inl (h.trans h2'.symm)))
  rcases hmem with h | h | h | h
  · have ht2 : M.t2 a₂ = z := by
      have := congrArg M.t1 h
      rw [hM.t1_t1, show M.t1 a₁ = z from hM.t1_t1 z] at this
      exact this
    exact hz (ht2 ▸ h2.trans (M.sameEdge_t2 a₂))
  · have ht2 : M.t2 a₂ = a₂ := by
      have := congrArg M.t1 h
      rwa [hM.t1_t1] at this
    exact hM.t2_ne a₂ ht2
  · have ht2 : M.t2 a₂ = M.t2 a₁ := by
      have := congrArg M.t1 h
      rwa [hM.t1_t1, hM.t1_t1] at this
    exact ha₂_ne_a₁ (hM.t2_injective ht2)
  · exact hM.t1_ne (M.t2 a₂) h

private theorem delT1Aux_cases {M : Map} (hM : M.IsClosed) (x : Fin M.F) (p : M.EdgeCompl x) :
    (¬ M.SameEdge x (M.t1 p.1) ∧ (M.delT1Aux x p).1 = M.t1 p.1) ∨
    (M.SameEdge x (M.t1 p.1) ∧ ¬ M.SameEdge x (M.t1 (M.t2 (M.t1 p.1))) ∧
      (M.delT1Aux x p).1 = M.t1 (M.t2 (M.t1 p.1))) ∨
    (M.SameEdge x (M.t1 p.1) ∧ M.SameEdge x (M.t1 (M.t2 (M.t1 p.1))) ∧
      ¬ M.SameEdge x (M.t1 (M.t2 (M.t1 (M.t2 (M.t1 p.1))))) ∧
      (M.delT1Aux x p).1 = M.t1 (M.t2 (M.t1 (M.t2 (M.t1 p.1))))) := by
  classical
  unfold delT1Aux
  by_cases h1 : ¬ M.SameEdge x (M.t1 p.1)
  · left; exact ⟨h1, by simp [h1]⟩
  · push Not at h1
    by_cases h2 : ¬ M.SameEdge x (M.t1 (M.t2 (M.t1 p.1)))
    · right; left; exact ⟨h1, h2, by simp [h1, h2]⟩
    · push Not at h2
      have h3 := delT1_exit_step3 hM x p.2 h1 h2
      right; right; exact ⟨h1, h2, h3, by simp [h1, h2, h3]⟩

/-- Explicit vertex-rotation cases for `(M.deleteEdge x).t1 z`: it skips 0, 1, or 2 flags of the
deleted edge `x` along the vertex rotation `M.t1 ∘ M.t2`. -/
public theorem deleteEdgeEquiv_t1_cases {M : Map} (hM : M.IsClosed) (x : Fin M.F)
    (z : Fin (M.deleteEdge x).F) :
    let u := (M.deleteEdgeEquiv x z).1
    let v := (M.deleteEdgeEquiv x ((M.deleteEdge x).t1 z)).1
    (¬ M.SameEdge x (M.t1 u) ∧ v = M.t1 u) ∨
    (M.SameEdge x (M.t1 u) ∧ ¬ M.SameEdge x (M.t1 (M.t2 (M.t1 u))) ∧
      v = M.t1 (M.t2 (M.t1 u))) ∨
    (M.SameEdge x (M.t1 u) ∧ M.SameEdge x (M.t1 (M.t2 (M.t1 u))) ∧
      ¬ M.SameEdge x (M.t1 (M.t2 (M.t1 (M.t2 (M.t1 u))))) ∧
      v = M.t1 (M.t2 (M.t1 (M.t2 (M.t1 u))))) := by
  dsimp only
  rw [deleteEdgeEquiv_t1]
  exact delT1Aux_cases hM x (M.deleteEdgeEquiv x z)

private theorem delT1Aux_eq_step1 {M : Map} (x : Fin M.F) (p : M.EdgeCompl x)
    (h1 : ¬ M.SameEdge x (M.t1 p.1)) :
    (M.delT1Aux x p).1 = M.t1 p.1 := by
  classical
  simp [delT1Aux, h1]

private theorem delT1Aux_eq_step2 {M : Map} (x : Fin M.F) (p : M.EdgeCompl x)
    (h1 : M.SameEdge x (M.t1 p.1)) (h2 : ¬ M.SameEdge x (M.t1 (M.t2 (M.t1 p.1)))) :
    (M.delT1Aux x p).1 = M.t1 (M.t2 (M.t1 p.1)) := by
  classical
  simp [delT1Aux, h1, h2]

private theorem delT1Aux_eq_step3 {M : Map} (hM : M.IsClosed) (x : Fin M.F) (p : M.EdgeCompl x)
    (h1 : M.SameEdge x (M.t1 p.1)) (h2 : M.SameEdge x (M.t1 (M.t2 (M.t1 p.1)))) :
    (M.delT1Aux x p).1 = M.t1 (M.t2 (M.t1 (M.t2 (M.t1 p.1)))) := by
  classical
  have h3 := delT1_exit_step3 hM x p.2 h1 h2
  simp [delT1Aux, h1, h2, h3]

private theorem delT1Aux_involutive {M : Map} (hM : M.IsClosed) (x : Fin M.F) (p : M.EdgeCompl x) :
    M.delT1Aux x (M.delT1Aux x p) = p := by
  apply Subtype.ext
  rcases delT1Aux_cases hM x p with ⟨h1, heq⟩ | ⟨h1, h2, heq⟩ | ⟨h1, h2, h3, heq⟩
  · have hq1 : ¬ M.SameEdge x (M.t1 (M.delT1Aux x p).1) := by
      rw [heq, hM.t1_t1]; exact p.2
    rw [delT1Aux_eq_step1 x _ hq1, heq, hM.t1_t1]
  · have hq1 : M.SameEdge x (M.t1 (M.delT1Aux x p).1) := by
      rw [heq, hM.t1_t1]; exact h1.trans (M.sameEdge_t2 _)
    have hq2 : ¬ M.SameEdge x (M.t1 (M.t2 (M.t1 (M.delT1Aux x p).1))) := by
      rw [heq, hM.t1_t1, hM.t2_t2, hM.t1_t1]; exact p.2
    rw [delT1Aux_eq_step2 x _ hq1 hq2, heq, hM.t1_t1, hM.t2_t2, hM.t1_t1]
  · have hq1 : M.SameEdge x (M.t1 (M.delT1Aux x p).1) := by
      rw [heq, hM.t1_t1]; exact h2.trans (M.sameEdge_t2 _)
    have hq2 : M.SameEdge x (M.t1 (M.t2 (M.t1 (M.delT1Aux x p).1))) := by
      rw [heq, hM.t1_t1, hM.t2_t2, hM.t1_t1]; exact h1.trans (M.sameEdge_t2 _)
    rw [delT1Aux_eq_step3 hM x _ hq1 hq2, heq, hM.t1_t1, hM.t2_t2, hM.t1_t1, hM.t2_t2, hM.t1_t1]

private theorem delT1Aux_ne {M : Map} (hM : M.IsClosed) (x : Fin M.F) (p : M.EdgeCompl x) :
    M.delT1Aux x p ≠ p := by
  intro heq
  have hval : (M.delT1Aux x p).1 = p.1 := congrArg Subtype.val heq
  rcases delT1Aux_cases hM x p with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩
  · rw [h] at hval; exact hM.t1_ne p.1 hval
  · rw [h] at hval
    have := congrArg M.t1 hval
    rw [hM.t1_t1] at this
    exact hM.t2_ne (M.t1 p.1) this
  · rw [h] at hval
    have h1 := congrArg M.t1 hval
    rw [hM.t1_t1] at h1
    have h2 := congrArg M.t2 h1
    rw [hM.t2_t2] at h2
    exact hM.t1_ne (M.t2 (M.t1 p.1)) h2

private theorem delT1Aux_sameVertex {M : Map} (hM : M.IsClosed) (x : Fin M.F) (p : M.EdgeCompl x) :
    M.SameVertex p.1 (M.delT1Aux x p).1 := by
  rcases delT1Aux_cases hM x p with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩
  · rw [h]; exact M.sameVertex_t1 p.1
  · rw [h]
    exact (M.sameVertex_t1 p.1).trans ((M.sameVertex_t2 _).trans (M.sameVertex_t1 _))
  · rw [h]
    exact (M.sameVertex_t1 p.1).trans ((M.sameVertex_t2 _).trans
      ((M.sameVertex_t1 _).trans ((M.sameVertex_t2 _).trans (M.sameVertex_t1 _))))

/-- `vertexStep` on `M.deleteEdge x` is the first-return map of `M.vertexStep` on `EdgeCompl x`. -/
private theorem deleteEdge_vertexStep_eq {M : Map} (hM : M.IsClosed) (x : Fin M.F)
    (z : Fin (M.deleteEdge x).F) :
    let u := (M.deleteEdgeEquiv x z).1
    (¬ M.SameEdge x (M.vertexStep u) ∧
      (M.deleteEdgeEquiv x ((M.deleteEdge x).vertexStep z)).1 = M.vertexStep u) ∨
    (M.SameEdge x (M.vertexStep u) ∧ ¬ M.SameEdge x (M.vertexStep^[2] u) ∧
      (M.deleteEdgeEquiv x ((M.deleteEdge x).vertexStep z)).1 = M.vertexStep^[2] u) ∨
    (M.SameEdge x (M.vertexStep u) ∧ M.SameEdge x (M.vertexStep^[2] u) ∧
      ¬ M.SameEdge x (M.vertexStep^[3] u) ∧
      (M.deleteEdgeEquiv x ((M.deleteEdge x).vertexStep z)).1 = M.vertexStep^[3] u) := by
  intro u
  have hv : (M.deleteEdgeEquiv x ((M.deleteEdge x).vertexStep z)).1 =
      M.t2 (M.delT1Aux x (M.deleteEdgeEquiv x z)).1 := by
    unfold vertexStep
    rw [deleteEdgeEquiv_t2, congrArg Subtype.val (deleteEdgeEquiv_t1 M x z)]
  have hse_t2 : ∀ w, M.SameEdge x (M.t2 w) ↔ M.SameEdge x w := fun w =>
    ⟨fun h => h.trans (M.sameEdge_t2 w).symm, fun h => h.trans (M.sameEdge_t2 w)⟩
  rcases delT1Aux_cases hM x (M.deleteEdgeEquiv x z) with ⟨h1, h⟩ | ⟨h1, h2, h⟩ | ⟨h1, h2, h3, h⟩
  · left
    refine ⟨?_, ?_⟩
    · simpa [vertexStep, hse_t2] using h1
    · rw [hv, h]; rfl
  · right; left
    refine ⟨?_, ?_, ?_⟩
    · simpa [vertexStep, hse_t2] using h1
    · simpa [vertexStep, Function.iterate_succ_apply', hse_t2] using h2
    · rw [hv, h]; rfl
  · right; right
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [vertexStep, hse_t2] using h1
    · simpa [vertexStep, Function.iterate_succ_apply', hse_t2] using h2
    · simpa [vertexStep, Function.iterate_succ_apply', hse_t2] using h3
    · rw [hv, h]; rfl

/-! ## Local axioms, edges, vertices, and orientation restriction for `deleteEdge` -/

public section

/-- `M.deleteEdge x` satisfies all closed-map axioms except connectedness whenever `M` is closed and
has at least 2 edges. -/
theorem deleteEdge_axioms {M : Map} (hM : M.IsClosed) (x : Fin M.F)
    (hE2 : 2 ≤ Nat.card (Quot M.eStep)) :
    0 < (M.deleteEdge x).F ∧
    (∀ z, (M.deleteEdge x).t0 ((M.deleteEdge x).t0 z) = z ∧
          (M.deleteEdge x).t1 ((M.deleteEdge x).t1 z) = z ∧
          (M.deleteEdge x).t2 ((M.deleteEdge x).t2 z) = z) ∧
    (∀ z, (M.deleteEdge x).t0 z ≠ z ∧
          (M.deleteEdge x).t1 z ≠ z ∧
          (M.deleteEdge x).t2 z ≠ z) ∧
    (∀ z, (M.deleteEdge x).t0 ((M.deleteEdge x).t2 z) = (M.deleteEdge x).t2 ((M.deleteEdge x).t0 z) ∧
          (M.deleteEdge x).t0 z ≠ (M.deleteEdge x).t2 z) := by
  have hF_eq := M.F_eq_four_mul_edges hM
  have hF_del := deleteEdge_F_add_four hM x
  let e := M.deleteEdgeEquiv x
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro z
    refine ⟨?_, ?_, ?_⟩
    · apply e.injective; apply Subtype.ext
      rw [deleteEdgeEquiv_t0, deleteEdgeEquiv_t0, hM.t0_t0]
    · apply e.injective
      rw [deleteEdgeEquiv_t1, deleteEdgeEquiv_t1, delT1Aux_involutive hM x]
    · apply e.injective; apply Subtype.ext
      rw [deleteEdgeEquiv_t2, deleteEdgeEquiv_t2, hM.t2_t2]
  · intro z
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have h1 := congrArg (fun w => (e w).1) h
      dsimp only [e] at h1
      rw [deleteEdgeEquiv_t0] at h1
      exact hM.t0_ne _ h1
    · intro h
      have h1 := congrArg e h
      dsimp only [e] at h1
      rw [deleteEdgeEquiv_t1] at h1
      exact delT1Aux_ne hM x _ h1
    · intro h
      have h1 := congrArg (fun w => (e w).1) h
      dsimp only [e] at h1
      rw [deleteEdgeEquiv_t2] at h1
      exact hM.t2_ne _ h1
  · intro z
    refine ⟨?_, ?_⟩
    · apply e.injective; apply Subtype.ext
      rw [deleteEdgeEquiv_t0, deleteEdgeEquiv_t2, deleteEdgeEquiv_t2, deleteEdgeEquiv_t0, hM.t0_t2]
    · intro h
      have h1 := congrArg (fun w => (e w).1) h
      rw [deleteEdgeEquiv_t0, deleteEdgeEquiv_t2] at h1
      exact hM.t0_ne_t2 _ h1

/-- `M.deleteEdge x` is closed iff it is connected (for a closed map `M` with `2 ≤ E`). -/
theorem deleteEdge_isClosed_iff_connected {M : Map} (hM : M.IsClosed) (x : Fin M.F)
    (hE2 : 2 ≤ Nat.card (Quot M.eStep)) :
    (M.deleteEdge x).IsClosed ↔ ∀ a b, Relation.EqvGen (M.deleteEdge x).step a b := by
  have hax := deleteEdge_axioms hM x hE2
  exact ⟨fun h => h.2.2.2.2, fun h => ⟨hax.1, hax.2.1, hax.2.2.1, hax.2.2.2, h⟩⟩

/-- Remaining flags belong to the same edge in `M.deleteEdge x` iff they belong to the same edge
in `M`. -/
theorem deleteEdge_sameEdge_iff {M : Map} (hM : M.IsClosed) (x : Fin M.F)
    (a b : Fin (M.deleteEdge x).F) :
    (M.deleteEdge x).SameEdge a b ↔
      M.SameEdge (M.deleteEdgeEquiv x a).1 (M.deleteEdgeEquiv x b).1 := by
  rw [sameEdge_iff_eqvGen, sameEdge_iff_eqvGen]
  constructor
  · intro h
    exact eqvGen_map (fun w => (M.deleteEdgeEquiv x w).1) (fun u v huv => by
      rcases huv with rfl | rfl
      · exact Or.inl (deleteEdgeEquiv_t0 M x u)
      · exact Or.inr (deleteEdgeEquiv_t2 M x u)) h
  · intro h
    have hse := (M.sameEdge_iff hM).mp (sameEdge_iff_eqvGen.mpr h)
    let e := M.deleteEdgeEquiv x
    rcases hse with h1 | h1 | h1 | h1
    · have : b = a := e.injective (Subtype.ext h1)
      rw [this]; exact Relation.EqvGen.refl _
    · have : b = (M.deleteEdge x).t0 a := e.injective (Subtype.ext (by rw [deleteEdgeEquiv_t0, h1]))
      rw [this]; exact Relation.EqvGen.rel _ _ (Or.inl rfl)
    · have : b = (M.deleteEdge x).t2 a := e.injective (Subtype.ext (by rw [deleteEdgeEquiv_t2, h1]))
      rw [this]; exact Relation.EqvGen.rel _ _ (Or.inr rfl)
    · have : b = (M.deleteEdge x).t0 ((M.deleteEdge x).t2 a) :=
        e.injective (Subtype.ext (by rw [deleteEdgeEquiv_t0, deleteEdgeEquiv_t2, h1]))
      rw [this]
      exact Relation.EqvGen.trans _ ((M.deleteEdge x).t2 a) _
        (Relation.EqvGen.rel _ _ (Or.inr rfl)) (Relation.EqvGen.rel _ _ (Or.inl rfl))

/-- Deleting an edge reduces the edge count by `1`. -/
theorem card_eStep_deleteEdge {M : Map} (hM : M.IsClosed) (x : Fin M.F)
    (hE2 : 2 ≤ Nat.card (Quot M.eStep)) :
    Nat.card (Quot (M.deleteEdge x).eStep) = Nat.card (Quot M.eStep) - 1 := by
  classical
  let e := M.deleteEdgeEquiv x
  let ex := Quot.mk M.eStep x
  let cls : Fin (M.deleteEdge x).F → { q : Quot M.eStep // q ≠ ex } := fun z =>
    ⟨Quot.mk M.eStep (e z).1, fun h => (e z).2 h.symm⟩
  have hsurj : Function.Surjective cls := by
    rintro ⟨q, hq⟩
    obtain ⟨w, rfl⟩ := Quot.exists_rep q
    have hw : ¬ M.SameEdge x w := fun h => hq h.symm
    exact ⟨e.symm ⟨w, hw⟩, Subtype.ext (by simp [cls])⟩
  have hinv : ∀ a b, (M.deleteEdge x).eStep a b → cls a = cls b := by
    rintro a _ (rfl | rfl)
    · apply Subtype.ext; dsimp only [cls]; rw [deleteEdgeEquiv_t0]; exact M.sameEdge_t0 _
    · apply Subtype.ext; dsimp only [cls]; rw [deleteEdgeEquiv_t2]; exact M.sameEdge_t2 _
  have hconn : ∀ a b, cls a = cls b → Relation.EqvGen (M.deleteEdge x).eStep a b := by
    intro a b hab
    have hse : M.SameEdge (e a).1 (e b).1 := congrArg Subtype.val hab
    exact sameEdge_iff_eqvGen.mp ((deleteEdge_sameEdge_iff hM x a b).mpr hse)
  have h1 := card_quot_eq_of_cls cls hsurj hinv hconn
  have h2 : Nat.card { q : Quot M.eStep // q ≠ ex } + 1 = Nat.card (Quot M.eStep) := by
    rw [← card_option_eq { q : Quot M.eStep // q ≠ ex }]
    exact Nat.card_congr (Equiv.optionSubtypeNe ex)
  omega

/-- Remaining flags belong to the same vertex in `M.deleteEdge x` iff they belong to the same
vertex in `M`. This holds unconditionally for every edge `x` (loop or non-loop, pendant or not). -/
theorem deleteEdge_sameVertex_iff {M : Map} (hM : M.IsClosed) (x : Fin M.F)
    (a b : Fin (M.deleteEdge x).F) :
    (M.deleteEdge x).SameVertex a b ↔
      M.SameVertex (M.deleteEdgeEquiv x a).1 (M.deleteEdgeEquiv x b).1 := by
  let M' := M.deleteEdge x
  let e := M.deleteEdgeEquiv x
  constructor
  · intro h
    rw [sameVertex_iff_eqvGen] at h
    exact eqvGen_cls_eq (fun z => Quot.mk M.vStep (e z).1) (fun u v huv => by
      rcases huv with rfl | rfl
      · change M.SameVertex (e u).1 (e (M'.t1 u)).1
        rw [show (e (M'.t1 u)).1 = (M.delT1Aux x (e u)).1 from congrArg Subtype.val (deleteEdgeEquiv_t1 M x u)]
        exact delT1Aux_sameVertex hM x (e u)
      · change M.SameVertex (e u).1 (e (M'.t2 u)).1
        rw [deleteEdgeEquiv_t2]
        exact M.sameVertex_t2 _) h
  · intro hsv
    -- First-return helper: any `M.vertexStep`-iterate landing in `EdgeCompl x` is a `M'.vStep`-path.
    have hret : ∀ k (u : Fin M'.F) (v : Fin M'.F),
        M.vertexStep^[k] (e u).1 = (e v).1 → M'.SameVertex u v := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro u v hk
        cases k with
        | zero =>
          have : u = v := e.injective (Subtype.ext hk)
          rw [this]; exact M'.sameVertex_refl _
        | succ k' =>
          have hvStep : M'.SameVertex u (M'.vertexStep u) :=
            (M'.sameVertex_t1 u).trans (M'.sameVertex_t2 _)
          rcases deleteEdge_vertexStep_eq hM x u with ⟨_, h1⟩ | ⟨hs1, _, h2⟩ | ⟨hs1, hs2, _, h3⟩
          · have hk' : M.vertexStep^[k'] (e (M'.vertexStep u)).1 = (e v).1 := by
              rw [h1, ← Function.iterate_succ_apply]; exact hk
            exact hvStep.trans (ih k' (by omega) (M'.vertexStep u) v hk')
          · cases k' with
            | zero =>
              rw [Function.iterate_one] at hk
              exact absurd (hk ▸ hs1) (e v).2
            | succ k'' =>
              have hk'' : M.vertexStep^[k''] (e (M'.vertexStep u)).1 = (e v).1 := by
                rw [h2, ← Function.iterate_add_apply, show k'' + 2 = k'' + 1 + 1 by omega]
                exact hk
              exact hvStep.trans (ih k'' (by omega) (M'.vertexStep u) v hk'')
          · cases k' with
            | zero =>
              rw [Function.iterate_one] at hk
              exact absurd (hk ▸ hs1) (e v).2
            | succ k'' =>
              cases k'' with
              | zero =>
                exact absurd (hk ▸ hs2) (e v).2
              | succ k''' =>
                have hk''' : M.vertexStep^[k'''] (e (M'.vertexStep u)).1 = (e v).1 := by
                  rw [h3, ← Function.iterate_add_apply, show k''' + 3 = k''' + 1 + 1 + 1 by omega]
                  exact hk
                exact hvStep.trans (ih k''' (by omega) (M'.vertexStep u) v hk''')
    rcases hM.sameVertex_iff_orbits.mp hsv with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact hret k a b hk
    · obtain ⟨m, hm⟩ := hM.sameVertexOrbit_symm (hM.sameVertexOrbit_t1_t2 (e a).1)
      have h2 : M.SameVertexOrbit (M.t2 (e a).1) (e b).1 :=
        sameVertexOrbit_trans ⟨m, hm⟩ ⟨k, hk⟩
      obtain ⟨r, hr⟩ := h2
      have ht2a : M.t2 (e a).1 = (e (M'.t2 a)).1 := (deleteEdgeEquiv_t2 M x a).symm
      rw [ht2a] at hr
      exact (M'.sameVertex_t2 a).trans (hret r (M'.t2 a) b hr)

/-- Any orientation 2-coloring of `M` restricts directly to an orientation 2-coloring of
`M.deleteEdge x`. -/
theorem isOrientable_deleteEdge_of_isOrientable {M : Map} (hM : M.IsClosed) (x : Fin M.F)
    (ho : M.IsOrientable) : (M.deleteEdge x).IsOrientable := by
  obtain ⟨c, hc⟩ := ho
  let e := M.deleteEdgeEquiv x
  refine ⟨fun z => c (e z).1, fun z => ⟨?_, ?_, ?_⟩⟩
  · dsimp only; rw [deleteEdgeEquiv_t0]; exact (hc _).1
  · dsimp only
    rw [show (e ((M.deleteEdge x).t1 z)).1 = (M.delT1Aux x (e z)).1 from
      congrArg Subtype.val (deleteEdgeEquiv_t1 M x z)]
    rcases delT1Aux_cases hM x (e z) with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩
    · rw [h]; exact (hc _).2.1
    · rw [h]; exact bool_ne3 (hc _).2.1 (hc _).2.2 (hc _).2.1
    · rw [h]
      have h3 := bool_ne3 (hc (e z).1).2.1 (hc _).2.2 (hc _).2.1
      have h4 : c (M.t2 (M.t1 (M.t2 (M.t1 (e z).1)))) = c (e z).1 :=
        bool_ne2 h3 (hc _).2.2
      rw [← h4]
      exact (hc _).2.1
  · dsimp only; rw [deleteEdgeEquiv_t2]; exact (hc _).2.2

/-- A pendant vertex `{x, M.t2 x}` (when `M.t1 x = M.t2 x`) contains only those two flags. -/
theorem sameVertex_of_t1_eq_t2 {M : Map} (hM : M.IsClosed) {x z : Fin M.F}
    (hpend : M.t1 x = M.t2 x) (hz : M.SameVertex x z) : z = x ∨ z = M.t2 x := by
  have hpend2 : M.t1 (M.t2 x) = x := by rw [← hpend, hM.t1_t1]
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

/-- In a closed map with at least 2 edges, an edge cannot be pendant at both ends. -/
theorem not_both_pendant {M : Map} (hM : M.IsClosed) (x : Fin M.F)
    (hE2 : 2 ≤ Nat.card (Quot M.eStep)) (h1 : M.t1 x = M.t2 x) :
    M.t1 (M.t0 x) ≠ M.t0 (M.t2 x) := by
  classical
  intro h2
  have h1' : M.t1 (M.t2 x) = x := by rw [← h1, hM.t1_t1]
  have h2' : M.t1 (M.t0 (M.t2 x)) = M.t0 x := by rw [← h2, hM.t1_t1]
  have hclosed : ∀ a b : Fin M.F, M.step a b → (M.SameEdge x a ↔ M.SameEdge x b) := by
    rintro a _ (rfl | rfl | rfl)
    · exact ⟨fun h => h.trans (M.sameEdge_t0 a), fun h => h.trans (M.sameEdge_t0 a).symm⟩
    · constructor
      · intro ha
        rcases (M.sameEdge_iff hM).mp ha with ha' | ha' | ha' | ha'
        · rw [ha', h1]; exact M.sameEdge_t2 x
        · rw [ha', h2]; exact (M.sameEdge_t2 x).trans (M.sameEdge_t0 _)
        · rw [ha', h1']; exact M.sameEdge_refl x
        · rw [ha', h2']; exact M.sameEdge_t0 x
      · intro ha
        rcases (M.sameEdge_iff hM).mp ha with h | h | h | h
        · rw [show a = M.t2 x from hM.t1_injective (by rw [h, h1'])]; exact M.sameEdge_t2 x
        · rw [show a = M.t0 (M.t2 x) from hM.t1_injective (by rw [h, h2'])]
          exact (M.sameEdge_t2 x).trans (M.sameEdge_t0 _)
        · rw [show a = x from hM.t1_injective (by rw [h, h1])]; exact M.sameEdge_refl x
        · rw [show a = M.t0 x from hM.t1_injective (by rw [h, h2])]; exact M.sameEdge_t0 x
    · exact ⟨fun h => h.trans (M.sameEdge_t2 a), fun h => h.trans (M.sameEdge_t2 a).symm⟩
  have hall : ∀ z : Fin M.F, M.SameEdge x z := fun z =>
    (eqvGen_cls_eq (fun w => decide (M.SameEdge x w)) (fun a b hab => by
      simp [hclosed a b hab]) (hM.connected x z) |> fun h => by
        simpa [M.sameEdge_refl x] using h.symm)
  have hE1 : Nat.card (Quot M.eStep) = 1 :=
    card_quot_fin_eq (fun _ : Fin M.F => (⟨0, by omega⟩ : Fin 1))
      (fun k => ⟨x, Subsingleton.elim _ _⟩) (fun _ _ _ => rfl)
      (fun a b _ => sameEdge_iff_eqvGen.mp ((hall a).symm.trans (hall b)))
  omega

/-- Deleting a non-pendant edge preserves the vertex count (`V' = V`). -/
theorem card_vStep_deleteEdge_of_not_pendant {M : Map} (hM : M.IsClosed) (x : Fin M.F)
    (hE2 : 2 ≤ Nat.card (Quot M.eStep))
    (hnp0 : M.t1 x ≠ M.t2 x) (hnp1 : M.t1 (M.t0 x) ≠ M.t0 (M.t2 x)) :
    Nat.card (Quot (M.deleteEdge x).vStep) = Nat.card (Quot M.vStep) := by
  classical
  let e := M.deleteEdgeEquiv x
  let cls : Fin (M.deleteEdge x).F → Quot M.vStep := fun z => Quot.mk M.vStep (e z).1
  -- Every vertex meets `EdgeCompl x`: we check `v(x)` and `v(t0 x)` explicitly.
  have hex_v : ∀ w : Fin M.F, ∃ u : Fin M.F, ¬ M.SameEdge x u ∧ M.SameVertex w u := by
    intro w
    by_cases hw : M.SameEdge x w
    · -- Walk along `M.t1` from the 4 flags of `e_x`; since `E ≥ 2`, `e_x` cannot be closed under `vStep`.
      have hnot_closed : ∃ a : Fin M.F, M.SameVertex w a ∧ ¬ M.SameEdge x a := by
        by_contra hall
        push Not at hall
        -- Then the entire vertex of `w` lies in `e_x`. Since neither end is pendant, `w`'s vertex
        -- must contain ALL 4 flags of `e_x` (a loop of degree 2).
        have hstep_in : ∀ a, M.SameVertex w a → M.SameEdge x a := hall
        -- Show `e_x` is closed under `M.step`:
        have hv_w : ∀ a, M.SameEdge x a → M.SameVertex w a := by
          -- First show `x` and `t0 x` are both in `v(w)`:
          have h1 : M.SameVertex w (M.t1 w) := M.sameVertex_t1 w
          have hw_se : M.SameEdge x (M.t1 w) := hstep_in _ h1
          have hw_ne_t2 : M.t1 w ≠ M.t2 w := by
            rcases (M.sameEdge_iff hM).mp hw with hw' | hw' | hw' | hw'
            · rw [hw']; exact hnp0
            · rw [hw', ← hM.t0_t2]; exact hnp1
            · rw [hw']; intro h; rw [hM.t2_t2] at h
              exact hnp0 (hM.t1_injective (by rw [hM.t1_t1]; exact h.symm))
            · rw [hw']; intro h
              have ht2 : M.t2 (M.t0 (M.t2 x)) = M.t0 x := by rw [hM.t0_t2, hM.t2_t2]
              rw [ht2] at h
              exact hnp1 (hM.t1_injective (by rw [hM.t1_t1]; exact h.symm))
          have h0 : M.SameVertex w (M.t0 w) := by
            rcases (M.sameEdge_iff hM).mp (hw.symm.trans hw_se) with h | h | h | h
            · exact absurd h (hM.t1_ne w)
            · exact h ▸ h1
            · exact absurd h hw_ne_t2
            · exact (h ▸ h1).trans (by rw [hM.t0_t2]; exact (M.sameVertex_t2 _).symm)
          intro a ha
          rcases (M.sameEdge_iff hM).mp (hw.symm.trans ha) with ha' | ha' | ha' | ha'
          · rw [ha']; exact M.sameVertex_refl w
          · rw [ha']; exact h0
          · rw [ha']; exact M.sameVertex_t2 w
          · rw [ha']; exact h0.trans (by rw [hM.t0_t2]; exact M.sameVertex_t2 _)
        have hclosed : ∀ a b : Fin M.F, M.step a b → (M.SameEdge x a ↔ M.SameEdge x b) := by
          rintro a _ (rfl | rfl | rfl)
          · exact ⟨fun h => h.trans (M.sameEdge_t0 a), fun h => h.trans (M.sameEdge_t0 a).symm⟩
          · exact ⟨fun h => hstep_in _ ((hv_w a h).trans (M.sameVertex_t1 a)),
              fun h => hstep_in _ ((hv_w _ h).trans (by rw [← hM.t1_t1 a]; exact (M.sameVertex_t1 _).symm))⟩
          · exact ⟨fun h => h.trans (M.sameEdge_t2 a), fun h => h.trans (M.sameEdge_t2 a).symm⟩
        have hall_e : ∀ z : Fin M.F, M.SameEdge x z := fun z =>
          (eqvGen_cls_eq (fun u => decide (M.SameEdge x u)) (fun a b hab => by
            simp [hclosed a b hab]) (hM.connected x z) |> fun h => by
              simpa [M.sameEdge_refl x] using h.symm)
        have hE1 : Nat.card (Quot M.eStep) = 1 :=
          card_quot_fin_eq (fun _ : Fin M.F => (⟨0, by omega⟩ : Fin 1))
            (fun k => ⟨x, Subsingleton.elim _ _⟩) (fun _ _ _ => rfl)
            (fun a b _ => sameEdge_iff_eqvGen.mp ((hall_e a).symm.trans (hall_e b)))
        omega
      obtain ⟨a, ha1, ha2⟩ := hnot_closed
      exact ⟨a, ha2, ha1⟩
    · exact ⟨w, hw, M.sameVertex_refl w⟩
  have hsurj : Function.Surjective cls := by
    intro q
    obtain ⟨w, rfl⟩ := Quot.exists_rep q
    obtain ⟨u, hu, hwu⟩ := hex_v w
    exact ⟨e.symm ⟨u, hu⟩, by simp [cls, hwu.symm]⟩
  have hinv : ∀ a b, (M.deleteEdge x).vStep a b → cls a = cls b := by
    intro a b hab
    exact (deleteEdge_sameVertex_iff hM x a b).mp (Quot.sound hab)
  have hconn : ∀ a b, cls a = cls b → Relation.EqvGen (M.deleteEdge x).vStep a b := by
    intro a b hab
    exact sameVertex_iff_eqvGen.mp ((deleteEdge_sameVertex_iff hM x a b).mpr hab)
  exact card_quot_eq_of_cls cls hsurj hinv hconn

/-- Deleting a pendant edge (`M.t1 x = M.t2 x`) reduces the vertex count by `1`. -/
theorem card_vStep_deleteEdge_of_t1_eq_t2 {M : Map} (hM : M.IsClosed) (x : Fin M.F)
    (hE2 : 2 ≤ Nat.card (Quot M.eStep)) (hpend : M.t1 x = M.t2 x) :
    Nat.card (Quot (M.deleteEdge x).vStep) + 1 = Nat.card (Quot M.vStep) := by
  classical
  let e := M.deleteEdgeEquiv x
  let vx := Quot.mk M.vStep x
  have hnp1 := not_both_pendant hM x hE2 hpend
  have hpend2 : M.t1 (M.t2 x) = x := by rw [← hpend, hM.t1_t1]
  have hy1R : ¬ M.SameEdge x (M.t1 (M.t0 x)) := by
    intro h
    rcases (M.sameEdge_iff hM).mp h with h1 | h1 | h1 | h1
    · have := hM.t1_injective (h1.trans hpend2.symm)
      exact hM.t0_ne_t2 x this
    · exact hM.t1_ne (M.t0 x) h1
    · have := hM.t1_injective (h1.trans hpend.symm)
      exact hM.t0_ne x this
    · exact hnp1 h1
  let cls : Fin (M.deleteEdge x).F → { q : Quot M.vStep // q ≠ vx } := fun z =>
    ⟨Quot.mk M.vStep (e z).1, fun h => by
      rcases sameVertex_of_t1_eq_t2 hM hpend h.symm with h1 | h2
      · exact (e z).2 (by rw [h1]; exact M.sameEdge_refl x)
      · exact (e z).2 (by rw [h2]; exact M.sameEdge_t2 x)⟩
  have hsurj : Function.Surjective cls := by
    rintro ⟨q, hq⟩
    obtain ⟨w, rfl⟩ := Quot.exists_rep q
    by_cases hw : M.SameEdge x w
    · rcases (M.sameEdge_iff hM).mp hw with rfl | rfl | rfl | rfl
      · exact absurd rfl hq
      · refine ⟨e.symm ⟨M.t1 (M.t0 x), hy1R⟩, Subtype.ext ?_⟩
        simp only [cls, Equiv.apply_symm_apply]
        exact (M.sameVertex_t1 (M.t0 x)).symm
      · exact absurd (M.sameVertex_t2 x).symm hq
      · refine ⟨e.symm ⟨M.t1 (M.t0 x), hy1R⟩, Subtype.ext ?_⟩
        simp only [cls, Equiv.apply_symm_apply]
        exact ((M.sameVertex_t1 (M.t0 x)).symm.trans (by rw [hM.t0_t2]; exact M.sameVertex_t2 _))
    · exact ⟨e.symm ⟨w, hw⟩, Subtype.ext (by simp [cls])⟩
  have hinv : ∀ a b, (M.deleteEdge x).vStep a b → cls a = cls b := by
    intro a b hab
    exact Subtype.ext ((deleteEdge_sameVertex_iff hM x a b).mp (Quot.sound hab))
  have hconn : ∀ a b, cls a = cls b → Relation.EqvGen (M.deleteEdge x).vStep a b := by
    intro a b hab
    exact sameVertex_iff_eqvGen.mp ((deleteEdge_sameVertex_iff hM x a b).mpr (congrArg Subtype.val hab))
  rw [card_quot_eq_of_cls cls hsurj hinv hconn, ← card_option_eq { q : Quot M.vStep // q ≠ vx }]
  exact Nat.card_congr (Equiv.optionSubtypeNe vx)

end

/-! ## Case 1: Deleting a pendant edge -/

private theorem deleteEdge_pendant_core {M : Map} (hM : M.IsClosed) (x : Fin M.F)
    (hE2 : 2 ≤ Nat.card (Quot M.eStep)) (hpend : M.t1 x = M.t2 x) :
    (M.deleteEdge x).IsClosed ∧
    (∀ a b : Fin (M.deleteEdge x).F,
      (M.deleteEdge x).SameFace a b ↔
        M.SameFace (M.deleteEdgeEquiv x a).1 (M.deleteEdgeEquiv x b).1) ∧
    Nat.card (Quot (M.deleteEdge x).fStep) = Nat.card (Quot M.fStep) ∧
    (M.deleteEdge x).eulerChar = M.eulerChar ∧
    ((M.deleteEdge x).IsOrientable ↔ M.IsOrientable) := by
  classical
  let M' := M.deleteEdge x
  let e := M.deleteEdgeEquiv x
  have hnp1 := not_both_pendant hM x hE2 hpend
  have hpend2 : M.t1 (M.t2 x) = x := by rw [← hpend, hM.t1_t1]
  let y₁ := M.t1 (M.t0 x)
  let y₃ := M.t1 (M.t0 (M.t2 x))
  have hy1R : ¬ M.SameEdge x y₁ := by
    intro h
    rcases (M.sameEdge_iff hM).mp h with h1 | h1 | h1 | h1
    · exact hM.t0_ne_t2 x (hM.t1_injective (h1.trans hpend2.symm))
    · exact hM.t1_ne (M.t0 x) h1
    · exact hM.t0_ne x (hM.t1_injective (h1.trans hpend.symm))
    · exact hnp1 h1
  have hy3R : ¬ M.SameEdge x y₃ := by
    intro h
    rcases (M.sameEdge_iff hM).mp h with h1 | h1 | h1 | h1
    · exact hM.t0_ne (M.t2 x) (hM.t1_injective (h1.trans hpend2.symm))
    · exact hnp1 (hM.t1_injective (by rw [hM.t1_t1]; exact h1.symm))
    · exact hM.t0_ne_t2 x (hM.t0_injective (by
        rw [hM.t0_t0]; exact (hM.t1_injective (h1.trans hpend.symm)).symm))
    · exact hM.t1_ne (M.t0 (M.t2 x)) h1
  have hy1_t1 : (M.delT1Aux x ⟨y₁, hy1R⟩).1 = y₃ := by
    have h1 : M.SameEdge x (M.t1 y₁) := by rw [show M.t1 y₁ = M.t0 x from hM.t1_t1 _]; exact M.sameEdge_t0 x
    have h2 : ¬ M.SameEdge x (M.t1 (M.t2 (M.t1 y₁))) := by
      rw [show M.t1 y₁ = M.t0 x from hM.t1_t1 _, ← hM.t0_t2]; exact hy3R
    rw [delT1Aux_eq_step2 x ⟨y₁, hy1R⟩ h1 h2, show M.t1 y₁ = M.t0 x from hM.t1_t1 _, ← hM.t0_t2]
  have hy3_t1 : (M.delT1Aux x ⟨y₃, hy3R⟩).1 = y₁ := by
    have h1 : M.SameEdge x (M.t1 y₃) := by
      rw [show M.t1 y₃ = M.t0 (M.t2 x) from hM.t1_t1 _]
      exact (M.sameEdge_t2 x).trans (M.sameEdge_t0 _)
    have h2 : ¬ M.SameEdge x (M.t1 (M.t2 (M.t1 y₃))) := by
      rw [show M.t1 y₃ = M.t0 (M.t2 x) from hM.t1_t1 _, hM.t0_t2, hM.t2_t2]; exact hy1R
    rw [delT1Aux_eq_step2 x ⟨y₃, hy3R⟩ h1 h2, show M.t1 y₃ = M.t0 (M.t2 x) from hM.t1_t1 _,
        hM.t0_t2, hM.t2_t2]
  have ht1_other : ∀ p : M.EdgeCompl x, p.1 ≠ y₁ → p.1 ≠ y₃ → ¬ M.SameEdge x (M.t1 p.1) := by
    intro p h1 h3 hs
    rcases (M.sameEdge_iff hM).mp hs with h | h | h | h
    · exact p.2 (by rw [show p.1 = M.t2 x from hM.t1_injective (h.trans hpend2.symm)]; exact M.sameEdge_t2 x)
    · exact h1 (hM.t1_injective (by rw [h, hM.t1_t1]))
    · exact p.2 (by rw [show p.1 = x from hM.t1_injective (h.trans hpend.symm)]; exact M.sameEdge_refl x)
    · exact h3 (hM.t1_injective (by rw [h, hM.t1_t1]))
  have hdel_other : ∀ p : M.EdgeCompl x, p.1 ≠ y₁ → p.1 ≠ y₃ → (M.delT1Aux x p).1 = M.t1 p.1 :=
    fun p h1 h3 => delT1Aux_eq_step1 x p (ht1_other p h1 h3)
  -- Helper map sending `e_x` to `e.symm y₁` preserving `M.fStep` and `M.step`:
  let g : Fin M.F → Fin M'.F := fun w =>
    if hw : M.SameEdge x w then e.symm ⟨y₁, hy1R⟩ else e.symm ⟨w, hw⟩
  have hg_R : ∀ z : Fin M'.F, g (e z).1 = z := fun z => by
    simp [g, (e z).2]
  have hg_se : ∀ w, M.SameEdge x w → g w = e.symm ⟨y₁, hy1R⟩ := fun w hw => by
    simp only [g, hw, ↓reduceDIte]
  have hg_not_se : ∀ w (hw : ¬ M.SameEdge x w), g w = e.symm ⟨w, hw⟩ := fun w hw => by
    simp only [g, hw, ↓reduceDIte]
  have hy1_y3_t1 : M'.t1 (e.symm ⟨y₁, hy1R⟩) = e.symm ⟨y₃, hy3R⟩ := by
    apply e.injective; apply Subtype.ext
    rw [deleteEdgeEquiv_t1]; simp only [e, Equiv.apply_symm_apply]; exact hy1_t1
  have hy3_y1_t1 : M'.t1 (e.symm ⟨y₃, hy3R⟩) = e.symm ⟨y₁, hy1R⟩ := by
    apply e.injective; apply Subtype.ext
    rw [deleteEdgeEquiv_t1]; simp only [e, Equiv.apply_symm_apply]; exact hy3_t1
  have hg_fStep : ∀ u v : Fin M.F, M.fStep u v → Relation.EqvGen M'.fStep (g u) (g v) := by
    rintro u _ (rfl | rfl)
    · by_cases hu : M.SameEdge x u
      · rw [hg_se u hu, hg_se _ (hu.trans (M.sameEdge_t0 u))]; exact Relation.EqvGen.refl _
      · have hu0 : ¬ M.SameEdge x (M.t0 u) := fun h => hu (h.trans (M.sameEdge_t0 u).symm)
        rw [hg_not_se u hu, hg_not_se _ hu0]
        have hEq : M'.t0 (e.symm ⟨u, hu⟩) = e.symm ⟨M.t0 u, hu0⟩ := by
          apply e.injective; apply Subtype.ext; rw [deleteEdgeEquiv_t0]; simp [e]
        exact Relation.EqvGen.rel _ _ (Or.inl hEq.symm)
    · by_cases hu : M.SameEdge x u
      · rcases (M.sameEdge_iff hM).mp hu with hu' | hu' | hu' | hu'
        · rw [hu', hg_se x (M.sameEdge_refl x), hpend, hg_se _ (M.sameEdge_t2 x)]
          exact Relation.EqvGen.refl _
        · rw [hu', hg_se _ (M.sameEdge_t0 x), hg_not_se _ hy1R]
          exact Relation.EqvGen.refl _
        · rw [hu', hg_se _ (M.sameEdge_t2 x), hpend2, hg_se _ (M.sameEdge_refl x)]
          exact Relation.EqvGen.refl _
        · rw [hu', hg_se _ ((M.sameEdge_t2 x).trans (M.sameEdge_t0 _)), hg_not_se _ hy3R]
          exact Relation.EqvGen.rel _ _ (Or.inr hy1_y3_t1.symm)
      · by_cases h1 : u = y₁
        · subst h1
          rw [hg_not_se _ hy1R, show M.t1 y₁ = M.t0 x from hM.t1_t1 _, hg_se _ (M.sameEdge_t0 x)]
          exact Relation.EqvGen.refl _
        · by_cases h3 : u = y₃
          · subst h3
            rw [hg_not_se _ hy3R, show M.t1 y₃ = M.t0 (M.t2 x) from hM.t1_t1 _,
              hg_se _ ((M.sameEdge_t2 x).trans (M.sameEdge_t0 _))]
            exact Relation.EqvGen.rel _ _ (Or.inr hy3_y1_t1.symm)
          · have hu1 : ¬ M.SameEdge x (M.t1 u) := ht1_other ⟨u, hu⟩ h1 h3
            rw [hg_not_se u hu, hg_not_se _ hu1]
            have hEq : M'.t1 (e.symm ⟨u, hu⟩) = e.symm ⟨M.t1 u, hu1⟩ := by
              apply e.injective; apply Subtype.ext
              rw [deleteEdgeEquiv_t1]; simp only [e, Equiv.apply_symm_apply]
              exact hdel_other ⟨u, hu⟩ h1 h3
            exact Relation.EqvGen.rel _ _ (Or.inr hEq.symm)
  -- 1. Connectedness → `M'.IsClosed`.
  have hM'_closed : M'.IsClosed := by
    rw [deleteEdge_isClosed_iff_connected hM x hE2]
    intro a b
    rw [← hg_R a, ← hg_R b]
    exact eqvGen_map_eqvGen g (fun u v huv => by
      rcases huv with rfl | rfl | rfl
      · exact (hg_fStep u (M.t0 u) (Or.inl rfl)).mono (fun _ _ h => by
          rcases h with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl))
      · exact (hg_fStep u (M.t1 u) (Or.inr rfl)).mono (fun _ _ h => by
          rcases h with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl))
      · by_cases hu : M.SameEdge x u
        · rw [hg_se u hu, hg_se _ (hu.trans (M.sameEdge_t2 u))]; exact Relation.EqvGen.refl _
        · have hu2 : ¬ M.SameEdge x (M.t2 u) := fun h => hu (h.trans (M.sameEdge_t2 u).symm)
          rw [hg_not_se u hu, hg_not_se _ hu2]
          have hEq : M'.t2 (e.symm ⟨u, hu⟩) = e.symm ⟨M.t2 u, hu2⟩ := by
            apply e.injective; apply Subtype.ext; rw [deleteEdgeEquiv_t2]; simp [e]
          exact Relation.EqvGen.rel _ _ (Or.inr (Or.inr hEq.symm))) (hM.connected (e a).1 (e b).1)
  -- 2. SameFace preservation.
  have hfx_t2 : M.SameFace x (M.t2 x) := by rw [← hpend]; exact M.sameFace_t1 x
  have hf13 : M.SameFace y₁ y₃ :=
    (M.sameFace_t1 (M.t0 x)).symm.trans ((M.sameFace_t0 x).symm.trans
      (hfx_t2.trans ((M.sameFace_t0 (M.t2 x)).trans (M.sameFace_t1 _))))
  have hsameFace : ∀ a b : Fin M'.F, M'.SameFace a b ↔ M.SameFace (e a).1 (e b).1 := by
    intro a b
    constructor
    · intro h
      exact eqvGen_cls_eq (fun z => Quot.mk M.fStep (e z).1) (fun u v huv => by
        rcases huv with rfl | rfl
        · change M.SameFace (e u).1 (e (M'.t0 u)).1; rw [deleteEdgeEquiv_t0]; exact M.sameFace_t0 _
        · change M.SameFace (e u).1 (e (M'.t1 u)).1
          rw [show (e (M'.t1 u)).1 = (M.delT1Aux x (e u)).1 from congrArg Subtype.val (deleteEdgeEquiv_t1 M x u)]
          by_cases h1 : (e u).1 = y₁
          · have : e u = ⟨y₁, hy1R⟩ := Subtype.ext h1; rw [this, hy1_t1]; exact hf13
          · by_cases h3 : (e u).1 = y₃
            · have : e u = ⟨y₃, hy3R⟩ := Subtype.ext h3; rw [this, hy3_t1]; exact hf13.symm
            · rw [hdel_other (e u) h1 h3]; exact M.sameFace_t1 _) (sameFace_iff_eqvGen.mp h)
    · intro h
      rw [sameFace_iff_eqvGen, ← hg_R a, ← hg_R b]
      exact eqvGen_map_eqvGen g hg_fStep (sameFace_iff_eqvGen.mp h)
  -- 3. Face count `F' = F`.
  have hF' : Nat.card (Quot M'.fStep) = Nat.card (Quot M.fStep) := by
    let cls : Fin M'.F → Quot M.fStep := fun z => Quot.mk M.fStep (e z).1
    have hsurj : Function.Surjective cls := by
      intro q
      obtain ⟨w, rfl⟩ := Quot.exists_rep q
      by_cases hw : M.SameEdge x w
      · refine ⟨e.symm ⟨y₁, hy1R⟩, ?_⟩
        simp only [cls, Equiv.apply_symm_apply]
        rcases (M.sameEdge_iff hM).mp hw with hw' | hw' | hw' | hw'
        · rw [hw']; exact (M.sameFace_t1 (M.t0 x)).symm.trans (M.sameFace_t0 x).symm
        · rw [hw']; exact (M.sameFace_t1 (M.t0 x)).symm
        · rw [hw']; exact (M.sameFace_t1 (M.t0 x)).symm.trans ((M.sameFace_t0 x).symm.trans hfx_t2)
        · rw [hw']; exact hf13.trans (M.sameFace_t1 _).symm
      · exact ⟨e.symm ⟨w, hw⟩, by simp [cls]⟩
    exact card_quot_eq_of_cls cls hsurj
      (fun a b hab => (hsameFace a b).mp (Quot.sound hab))
      (fun a b hab => sameFace_iff_eqvGen.mp ((hsameFace a b).mpr hab))
  -- 4. Euler characteristic `χ' = χ`.
  have hV' := card_vStep_deleteEdge_of_t1_eq_t2 hM x hE2 hpend
  have hE' := card_eStep_deleteEdge hM x hE2
  have hχ' : M'.eulerChar = M.eulerChar := by
    dsimp only [M'] at hF' ⊢; unfold eulerChar; omega
  -- 5. Orientability `M'.IsOrientable ↔ M.IsOrientable`.
  have horient : M'.IsOrientable ↔ M.IsOrientable := by
    refine ⟨?_, isOrientable_deleteEdge_of_isOrientable hM x⟩
    rintro ⟨c', hc'⟩
    have hne_not : ∀ a b : Bool, a ≠ b → a = !b := by decide
    have hcy13 : c' (e.symm ⟨y₃, hy3R⟩) ≠ c' (e.symm ⟨y₁, hy1R⟩) := by
      have h := (hc' (e.symm ⟨y₁, hy1R⟩)).2.1
      rwa [hy1_y3_t1] at h
    let c0 := c' (e.symm ⟨y₁, hy1R⟩)
    let c : Fin M.F → Bool := fun w =>
      if hw : M.SameEdge x w then
        if w = x ∨ w = M.t0 (M.t2 x) then c0 else !c0
      else c' (e.symm ⟨w, hw⟩)
    have hc_R : ∀ p : M.EdgeCompl x, c p.1 = c' (e.symm p) := fun p => by simp only [c, p.2, ↓reduceDIte]
    have hcx : c x = c0 := by simp only [c, M.sameEdge_refl x, ↓reduceDIte, true_or, ↓reduceIte]
    have hct0 : c (M.t0 x) = !c0 := by
      simp only [c, M.sameEdge_t0 x, ↓reduceDIte, hM.t0_ne x,
        show M.t0 x ≠ M.t0 (M.t2 x) from fun h => hM.t2_ne x (hM.t0_injective h).symm, or_self, ↓reduceIte]
    have hct2 : c (M.t2 x) = !c0 := by
      simp only [c, M.sameEdge_t2 x, ↓reduceDIte, hM.t2_ne x, (hM.t0_ne (M.t2 x)).symm, or_self, ↓reduceIte]
    have hct02 : c (M.t0 (M.t2 x)) = c0 := by
      have hse02 : M.SameEdge x (M.t0 (M.t2 x)) := (M.sameEdge_t2 x).trans (M.sameEdge_t0 _)
      simp only [c, hse02, ↓reduceDIte, or_true, ↓reduceIte]
    have hcy3 : c y₃ = !c0 := by rw [hc_R ⟨y₃, hy3R⟩]; exact hne_not _ _ hcy13
    refine ⟨c, fun w => ?_⟩
    by_cases hw : M.SameEdge x w
    · rcases (M.sameEdge_iff hM).mp hw with rfl | rfl | rfl | rfl
      · refine ⟨?_, ?_, ?_⟩
        · rw [hcx, hct0]; cases c0 <;> decide
        · rw [hpend, hct2, hcx]; cases c0 <;> decide
        · rw [hct2, hcx]; cases c0 <;> decide
      · refine ⟨?_, ?_, ?_⟩
        · rw [hM.t0_t0, hcx, hct0]; cases c0 <;> decide
        · rw [hct0, show M.t1 (M.t0 x) = y₁ from rfl, hc_R ⟨y₁, hy1R⟩]
          change c0 ≠ !c0; cases c0 <;> decide
        · rw [← hM.t0_t2, hct02, hct0]; cases c0 <;> decide
      · refine ⟨?_, ?_, ?_⟩
        · rw [hct02, hct2]; cases c0 <;> decide
        · rw [hpend2, hcx, hct2]; cases c0 <;> decide
        · rw [hM.t2_t2, hcx, hct2]; cases c0 <;> decide
      · refine ⟨?_, ?_, ?_⟩
        · rw [hM.t0_t0, hct2, hct02]; cases c0 <;> decide
        · rw [hct02, show M.t1 (M.t0 (M.t2 x)) = y₃ from rfl, hcy3]; cases c0 <;> decide
        · rw [show M.t2 (M.t0 (M.t2 x)) = M.t0 x from by rw [hM.t0_t2, hM.t2_t2], hct0, hct02]
          cases c0 <;> decide
    · refine ⟨?_, ?_, ?_⟩
      · have hw0 : ¬ M.SameEdge x (M.t0 w) := fun h => hw (h.trans (M.sameEdge_t0 w).symm)
        have h0 := (hc' (e.symm ⟨w, hw⟩)).1
        have hEq : M'.t0 (e.symm ⟨w, hw⟩) = e.symm ⟨M.t0 w, hw0⟩ := by
          apply e.injective; apply Subtype.ext; rw [deleteEdgeEquiv_t0]; simp [e]
        rw [hEq] at h0
        rwa [hc_R ⟨w, hw⟩, hc_R ⟨M.t0 w, hw0⟩]
      · by_cases h1 : w = y₁
        · rw [h1, show M.t1 y₁ = M.t0 x from hM.t1_t1 _, hct0, hc_R ⟨y₁, hy1R⟩]
          change (!c0) ≠ c0; cases c0 <;> decide
        · by_cases h3 : w = y₃
          · rw [h3, show M.t1 y₃ = M.t0 (M.t2 x) from hM.t1_t1 _, hct02, hcy3]
            cases c0 <;> decide
          · have hw1 : ¬ M.SameEdge x (M.t1 w) := ht1_other ⟨w, hw⟩ h1 h3
            have h1' := (hc' (e.symm ⟨w, hw⟩)).2.1
            have hEq : M'.t1 (e.symm ⟨w, hw⟩) = e.symm ⟨M.t1 w, hw1⟩ := by
              apply e.injective; apply Subtype.ext
              rw [deleteEdgeEquiv_t1]; simp only [e, Equiv.apply_symm_apply]
              exact hdel_other ⟨w, hw⟩ h1 h3
            rw [hEq] at h1'
            rwa [hc_R ⟨w, hw⟩, hc_R ⟨M.t1 w, hw1⟩]
      · have hw2 : ¬ M.SameEdge x (M.t2 w) := fun h => hw (h.trans (M.sameEdge_t2 w).symm)
        have h2 := (hc' (e.symm ⟨w, hw⟩)).2.2
        have hEq : M'.t2 (e.symm ⟨w, hw⟩) = e.symm ⟨M.t2 w, hw2⟩ := by
          apply e.injective; apply Subtype.ext; rw [deleteEdgeEquiv_t2]; simp [e]
        rw [hEq] at h2
        rwa [hc_R ⟨w, hw⟩, hc_R ⟨M.t2 w, hw2⟩]
  exact ⟨hM'_closed, hsameFace, hF', hχ', horient⟩

/-- Helper: `deleteEdge M (M.t0 x)` and `deleteEdge M (M.t2 x)` are isomorphic to `deleteEdge M x`
(identical up to the choice of flag on the same edge). -/
private noncomputable def deleteEdgeIsoOfSameEdge {M : Map} {x y : Fin M.F} (h : M.SameEdge x y) :
    Iso (M.deleteEdge x) (M.deleteEdge y) := by
  let eqv : M.EdgeCompl x ≃ M.EdgeCompl y :=
    Equiv.subtypeEquivRight fun z => not_congr ⟨fun hx => h.symm.trans hx, fun hy => h.trans hy⟩
  have hdel : ∀ p : M.EdgeCompl x, (M.delT1Aux y (eqv p)).1 = (M.delT1Aux x p).1 := by
    classical
    intro p
    have hiff : ∀ w, M.SameEdge y w ↔ M.SameEdge x w :=
      fun w => ⟨fun hy => h.trans hy, fun hx => h.symm.trans hx⟩
    simp only [delT1Aux, eqv, Equiv.subtypeEquivRight_apply_coe, hiff]
    split_ifs <;> rfl
  let f : Fin (M.deleteEdge x).F ≃ Fin (M.deleteEdge y).F :=
    (M.deleteEdgeEquiv x).trans (eqv.trans (M.deleteEdgeEquiv y).symm)
  refine ⟨f, ?_, ?_, ?_⟩
  · intro z
    apply (M.deleteEdgeEquiv y).injective; apply Subtype.ext
    rw [deleteEdgeEquiv_t0]
    simp only [f, Equiv.trans_apply, Equiv.apply_symm_apply, eqv,
      Equiv.subtypeEquivRight_apply_coe, deleteEdgeEquiv_t0]
  · intro z
    apply (M.deleteEdgeEquiv y).injective; apply Subtype.ext
    rw [deleteEdgeEquiv_t1]
    simp only [f, Equiv.trans_apply, Equiv.apply_symm_apply]
    rw [hdel, ← deleteEdgeEquiv_t1]
    rfl
  · intro z
    apply (M.deleteEdgeEquiv y).injective; apply Subtype.ext
    rw [deleteEdgeEquiv_t2]
    simp only [f, Equiv.trans_apply, Equiv.apply_symm_apply, eqv,
      Equiv.subtypeEquivRight_apply_coe, deleteEdgeEquiv_t2]

private theorem deleteEdgeIsoOfSameEdge_coe {M : Map} {x y : Fin M.F} (h : M.SameEdge x y)
    (z : Fin (M.deleteEdge x).F) :
    (M.deleteEdgeEquiv y ((deleteEdgeIsoOfSameEdge h).equiv z)).1 = (M.deleteEdgeEquiv x z).1 := by
  simp [deleteEdgeIsoOfSameEdge]

public section

/-- Deleting a pendant edge (`M.t1 x = M.t2 x ∨ M.t1 (M.t0 x) = M.t0 (M.t2 x)`) in a closed map
with at least 2 edges yields a closed map with `V' = V - 1`, `E' = E - 1`, `F' = F`, `χ' = χ`,
the same face classes, and the same orientability. -/
theorem deleteEdge_of_pendant {M : Map} (hM : M.IsClosed) (x : Fin M.F)
    (hE2 : 2 ≤ Nat.card (Quot M.eStep))
    (hpend : M.t1 x = M.t2 x ∨ M.t1 (M.t0 x) = M.t0 (M.t2 x)) :
    (M.deleteEdge x).IsClosed ∧
    Nat.card (Quot (M.deleteEdge x).vStep) + 1 = Nat.card (Quot M.vStep) ∧
    (∀ a b : Fin (M.deleteEdge x).F,
      (M.deleteEdge x).SameFace a b ↔
        M.SameFace (M.deleteEdgeEquiv x a).1 (M.deleteEdgeEquiv x b).1) ∧
    Nat.card (Quot (M.deleteEdge x).fStep) = Nat.card (Quot M.fStep) ∧
    (M.deleteEdge x).eulerChar = M.eulerChar ∧
    ((M.deleteEdge x).IsOrientable ↔ M.IsOrientable) := by
  rcases hpend with h1 | h2
  · obtain ⟨hc, hsf, hF, hχ, ho⟩ := deleteEdge_pendant_core hM x hE2 h1
    exact ⟨hc, card_vStep_deleteEdge_of_t1_eq_t2 hM x hE2 h1, hsf, hF, hχ, ho⟩
  · have h2' : M.t1 (M.t0 x) = M.t2 (M.t0 x) := by rw [← hM.t0_t2]; exact h2
    obtain ⟨hc, hsf, hF, hχ, ho⟩ := deleteEdge_pendant_core hM (M.t0 x) hE2 h2'
    have hV := card_vStep_deleteEdge_of_t1_eq_t2 hM (M.t0 x) hE2 h2'
    let iso := deleteEdgeIsoOfSameEdge (M.sameEdge_t0 x)
    refine ⟨iso.isClosed_iff.mpr hc, ?_, ?_, ?_, ?_, iso.isOrientable_iff.trans ho⟩
    · have hv : Nat.card (Quot (M.deleteEdge x).vStep) = Nat.card (Quot (M.deleteEdge (M.t0 x)).vStep) :=
        card_quot_eq_of_cls (fun z => Quot.mk _ (iso.equiv z))
          (fun q => by induction q using Quot.ind with | _ y => exact ⟨iso.equiv.symm y, by simp⟩)
          (fun _ _ h => Quot.sound (iso.map_vStep h))
          (fun _ _ h => sameVertex_iff_eqvGen.mp (iso.sameVertex_iff.mpr h))
      omega
    · intro a b
      rw [iso.sameFace_iff, hsf, deleteEdgeIsoOfSameEdge_coe, deleteEdgeIsoOfSameEdge_coe]
    · have hf : Nat.card (Quot (M.deleteEdge x).fStep) = Nat.card (Quot (M.deleteEdge (M.t0 x)).fStep) :=
        card_quot_eq_of_cls (fun z => Quot.mk _ (iso.equiv z))
          (fun q => by induction q using Quot.ind with | _ y => exact ⟨iso.equiv.symm y, by simp⟩)
          (fun _ _ h => Quot.sound (iso.map_fStep h))
          (fun _ _ h => sameFace_iff_eqvGen.mp (iso.sameFace_iff.mpr h))
      omega
    · rw [iso.eulerChar_eq, hχ]

end

/-! ## Case 2: Deleting an edge between two distinct faces (and contracting a non-loop edge) -/

/-- Dual of `vertex_remove_t2_pair`: removing `{x, M.t0 x}` from a face of length `≥ 2`
(`M.t1 x ≠ M.t0 x`) leaves all remaining flags of that face connected by `(t0, t1)`-steps inside
the complement, and any valid 2-coloring assigns opposite colors to `M.t1 x` and `M.t1 (M.t0 x)`. -/
private theorem face_remove_t0_pair {M : Map} (hM : M.IsClosed) (x : Fin M.F)
    (hne : M.t1 x ≠ M.t0 x) :
    let S := { z : Fin M.F // z ≠ x ∧ z ≠ M.t0 x }
    let sStep : S → S → Prop := fun a b => b.1 = M.t1 a.1 ∨ b.1 = M.t0 a.1
    have h1S : M.t1 x ≠ x ∧ M.t1 x ≠ M.t0 x := ⟨hM.t1_ne x, hne⟩
    have h2S : M.t1 (M.t0 x) ≠ x ∧ M.t1 (M.t0 x) ≠ M.t0 x :=
      ⟨fun h => hne (hM.t1_injective (by rw [hM.t1_t1]; exact h.symm)), hM.t1_ne (M.t0 x)⟩
    (∀ z : S, M.SameFace x z.1 → Relation.EqvGen sStep z ⟨M.t1 x, h1S⟩) ∧
    (∀ c : S → Bool, (∀ a b : S, sStep a b → c b ≠ c a) →
      c ⟨M.t1 x, h1S⟩ ≠ c ⟨M.t1 (M.t0 x), h2S⟩) := by
  have hd := vertex_remove_t2_pair (M := M.dual) (dual_isClosed_iff.mpr hM) x hne
  intro S sStep h1S h2S
  refine ⟨fun z hz => hd.1 z (dual_sameVertex_iff.mpr hz), hd.2⟩

/-- Deleting an edge whose two sides lie in distinct faces (`¬ M.SameFace x (M.t2 x)`), when
`M.t1 x = M.t0 x` (monogon face on the `x`-side). -/
private theorem deleteEdge_monogon_core {M : Map} (hM : M.IsClosed) (x : Fin M.F)
    (hE2 : 2 ≤ Nat.card (Quot M.eStep))
    (hnf : ¬ M.SameFace x (M.t2 x)) (hmono : M.t1 x = M.t0 x) :
    (M.deleteEdge x).IsClosed ∧
    (∀ a b : Fin (M.deleteEdge x).F,
      (M.deleteEdge x).SameFace a b ↔
        M.SameFace (M.deleteEdgeEquiv x a).1 (M.deleteEdgeEquiv x b).1 ∨
        (M.SameFace x (M.deleteEdgeEquiv x a).1 ∧ M.SameFace (M.t2 x) (M.deleteEdgeEquiv x b).1) ∨
        (M.SameFace (M.t2 x) (M.deleteEdgeEquiv x a).1 ∧ M.SameFace x (M.deleteEdgeEquiv x b).1)) ∧
    Nat.card (Quot (M.deleteEdge x).fStep) + 1 = Nat.card (Quot M.fStep) ∧
    (M.deleteEdge x).eulerChar = M.eulerChar ∧
    ((M.deleteEdge x).IsOrientable ↔ M.IsOrientable) := by
  classical
  let M' := M.deleteEdge x
  let e := M.deleteEdgeEquiv x
  have hmono2 : M.t1 (M.t0 x) = x := by rw [← hmono, hM.t1_t1]
  have hnot_mono2 : M.t1 (M.t2 x) ≠ M.t0 (M.t2 x) := by
    have hdual_np := not_both_pendant (M := M.dual) (dual_isClosed_iff.mpr hM) x
      (by
        have h1 := M.F_eq_four_mul_edges hM
        have h2 := M.dual.F_eq_four_mul_edges (dual_isClosed_iff.mpr hM)
        change M.F = 4 * Nat.card (Quot M.dual.eStep) at h2; omega) hmono
    change M.t1 (M.t2 x) ≠ M.t2 (M.t0 x) at hdual_np
    rwa [← hM.t0_t2] at hdual_np
  let y₂ := M.t1 (M.t2 x)
  let y₃ := M.t1 (M.t0 (M.t2 x))
  have hy2R : ¬ M.SameEdge x y₂ := by
    intro h
    rcases (M.sameEdge_iff hM).mp h with h1 | h1 | h1 | h1
    · exact hnf ((M.sameFace_t1 (M.t2 x)).trans (by rw [show M.t1 (M.t2 x) = y₂ from rfl, h1])).symm
    · exact hnf ((M.sameFace_t0 x).trans ((M.sameFace_t1 (M.t2 x)).trans (by rw [show M.t1 (M.t2 x) = y₂ from rfl, h1])).symm)
    · exact hM.t1_ne (M.t2 x) h1
    · exact hnot_mono2 h1
  have hy3R : ¬ M.SameEdge x y₃ := by
    intro h
    rcases (M.sameEdge_iff hM).mp h with h1 | h1 | h1 | h1
    · have : M.SameFace (M.t2 x) x :=
        (M.sameFace_t0 (M.t2 x)).trans ((M.sameFace_t1 _).trans (by rw [show M.t1 (M.t0 (M.t2 x)) = y₃ from rfl, h1]))
      exact hnf this.symm
    · have : M.SameFace (M.t2 x) (M.t0 x) :=
        (M.sameFace_t0 (M.t2 x)).trans ((M.sameFace_t1 _).trans (by rw [show M.t1 (M.t0 (M.t2 x)) = y₃ from rfl, h1]))
      exact hnf ((M.sameFace_t0 x).trans this.symm)
    · exact hnot_mono2 (hM.t1_injective (by rw [hM.t1_t1]; exact h1.symm))
    · exact hM.t1_ne (M.t0 (M.t2 x)) h1
  have hnp0 : M.t1 x ≠ M.t2 x := fun h => hnf (h ▸ M.sameFace_t1 x)
  have hnp1 : M.t1 (M.t0 x) ≠ M.t0 (M.t2 x) := fun h =>
    hnf ((M.sameFace_t0 x).trans ((h ▸ M.sameFace_t1 (M.t0 x)).trans (M.sameFace_t0 (M.t2 x)).symm))
  have hy2_t1 : (M.delT1Aux x ⟨y₂, hy2R⟩).1 = y₃ := by
    have h1 : M.SameEdge x (M.t1 y₂) := by rw [show M.t1 y₂ = M.t2 x from hM.t1_t1 _]; exact M.sameEdge_t2 x
    have h2 : M.SameEdge x (M.t1 (M.t2 (M.t1 y₂))) := by
      rw [show M.t1 y₂ = M.t2 x from hM.t1_t1 _, hM.t2_t2, hmono]; exact M.sameEdge_t0 x
    rw [delT1Aux_eq_step3 hM x ⟨y₂, hy2R⟩ h1 h2,
        show M.t1 y₂ = M.t2 x from hM.t1_t1 _, hM.t2_t2, hmono, ← hM.t0_t2]
  have hy3_t1 : (M.delT1Aux x ⟨y₃, hy3R⟩).1 = y₂ := by
    have h1 : M.SameEdge x (M.t1 y₃) := by
      rw [show M.t1 y₃ = M.t0 (M.t2 x) from hM.t1_t1 _]
      exact (M.sameEdge_t2 x).trans (M.sameEdge_t0 _)
    have h2 : M.SameEdge x (M.t1 (M.t2 (M.t1 y₃))) := by
      rw [show M.t1 y₃ = M.t0 (M.t2 x) from hM.t1_t1 _, hM.t0_t2, hM.t2_t2, hmono2]
      exact M.sameEdge_refl x
    rw [delT1Aux_eq_step3 hM x ⟨y₃, hy3R⟩ h1 h2,
        show M.t1 y₃ = M.t0 (M.t2 x) from hM.t1_t1 _, hM.t0_t2, hM.t2_t2, hmono2]
  have ht1_other : ∀ p : M.EdgeCompl x, p.1 ≠ y₂ → p.1 ≠ y₃ → ¬ M.SameEdge x (M.t1 p.1) := by
    intro p h2 h3 hs
    rcases (M.sameEdge_iff hM).mp hs with h | h | h | h
    · exact p.2 (by rw [show p.1 = M.t0 x from hM.t1_injective (h.trans hmono2.symm)]; exact M.sameEdge_t0 x)
    · exact p.2 (by rw [show p.1 = x from hM.t1_injective (h.trans hmono.symm)]; exact M.sameEdge_refl x)
    · exact h2 (hM.t1_injective (by rw [h, hM.t1_t1]))
    · exact h3 (hM.t1_injective (by rw [h, hM.t1_t1]))
  have hdel_other : ∀ p : M.EdgeCompl x, p.1 ≠ y₂ → p.1 ≠ y₃ → (M.delT1Aux x p).1 = M.t1 p.1 :=
    fun p h2 h3 => delT1Aux_eq_step1 x p (ht1_other p h2 h3)
  have hy2_y3_t1 : M'.t1 (e.symm ⟨y₂, hy2R⟩) = e.symm ⟨y₃, hy3R⟩ := by
    apply e.injective; apply Subtype.ext; rw [deleteEdgeEquiv_t1]; simp only [e, Equiv.apply_symm_apply]; exact hy2_t1
  have hy3_y2_t1 : M'.t1 (e.symm ⟨y₃, hy3R⟩) = e.symm ⟨y₂, hy2R⟩ := by
    apply e.injective; apply Subtype.ext; rw [deleteEdgeEquiv_t1]; simp only [e, Equiv.apply_symm_apply]; exact hy3_t1
  -- The monogon face `f(x) = {x, t0 x}` has NO flags in `EdgeCompl x`:
  have hfx_only : ∀ z : Fin M.F, M.SameFace x z → z = x ∨ z = M.t0 x := by
    intro z hz
    have := sameVertex_of_t1_eq_t2 (M := M.dual) (dual_isClosed_iff.mpr hM) hmono (dual_sameVertex_iff.mpr hz)
    exact this
  have hnot_fx : ∀ p : M.EdgeCompl x, ¬ M.SameFace x p.1 := fun p h => by
    rcases hfx_only p.1 h with h1 | h2
    · exact p.2 (by rw [h1]; exact M.sameEdge_refl x)
    · exact p.2 (by rw [h2]; exact M.sameEdge_t0 x)
  -- Helper: `face_remove_t0_pair` on `M.t2 x` connects all of `f(t2 x) ∩ R` to `y₂` in `M'.fStep`!
  have hfr := face_remove_t0_pair hM (M.t2 x) hnot_mono2
  have hft2_to_R : ∀ z : Fin M.F, M.SameFace (M.t2 x) z → z ≠ M.t2 x → z ≠ M.t0 (M.t2 x) → ¬ M.SameEdge x z := by
    intro z hz h1 h2 hs
    rcases (M.sameEdge_iff hM).mp hs with rfl | rfl | rfl | rfl
    · exact hnf hz.symm
    · exact hnf ((M.sameFace_t0 x).trans hz.symm)
    · exact h1 rfl
    · exact h2 rfl
  have hft2_conn : ∀ p : M.EdgeCompl x, M.SameFace (M.t2 x) p.1 →
      Relation.EqvGen M'.fStep (e.symm p) (e.symm ⟨y₂, hy2R⟩) := by
    intro p hp
    have hpS : p.1 ≠ M.t2 x ∧ p.1 ≠ M.t0 (M.t2 x) :=
      ⟨fun h => p.2 (h ▸ M.sameEdge_t2 x), fun h => p.2 (h ▸ (M.sameEdge_t2 x).trans (M.sameEdge_t0 _))⟩
    have hrel := hfr.1 ⟨p.1, hpS⟩ hp
    let f : { z : Fin M.F // z ≠ M.t2 x ∧ z ≠ M.t0 (M.t2 x) } → Fin M'.F := fun q =>
      if hq : M.SameEdge x q.1 then e.symm ⟨y₂, hy2R⟩ else e.symm ⟨q.1, hq⟩
    have hf_R : ∀ q : { z : Fin M.F // z ≠ M.t2 x ∧ z ≠ M.t0 (M.t2 x) },
        ∀ hq : ¬ M.SameEdge x q.1, f q = e.symm ⟨q.1, hq⟩ := fun q hq => by simp [f, hq]
    have hstep_f : ∀ a b : { z : Fin M.F // z ≠ M.t2 x ∧ z ≠ M.t0 (M.t2 x) },
        Relation.EqvGen (fun u v => v.1 = M.t1 u.1 ∨ v.1 = M.t0 u.1) a b → M.SameFace a.1 b.1 :=
      fun a b h => eqvGen_cls_eq (fun (q : { z : Fin M.F // z ≠ M.t2 x ∧ z ≠ M.t0 (M.t2 x) }) => Quot.mk M.fStep q.1)
        (fun c d hcd => by rcases hcd with h1 | h1 <;> rw [h1]; exact M.sameFace_t1 c.1; exact M.sameFace_t0 c.1) h
    have hwalk : ∀ a b : { z : Fin M.F // z ≠ M.t2 x ∧ z ≠ M.t0 (M.t2 x) },
        Relation.EqvGen (fun u v => v.1 = M.t1 u.1 ∨ v.1 = M.t0 u.1) a b →
        M.SameFace (M.t2 x) a.1 → Relation.EqvGen M'.fStep (f a) (f b) := by
      intro a b hab
      induction hab with
      | refl _ => intro _; exact Relation.EqvGen.refl _
      | symm u v huv ih => intro hv; exact (ih (hv.trans (hstep_f u v huv).symm)).symm
      | trans u v w huv _ ih1 ih2 => intro hu; exact Relation.EqvGen.trans _ _ _ (ih1 hu) (ih2 (hu.trans (hstep_f u v huv)))
      | rel u v huv =>
        intro hu
        have huR := hft2_to_R u.1 hu u.2.1 u.2.2
        have hvR : ¬ M.SameEdge x v.1 := by
          rcases huv with h | h
          · exact hft2_to_R v.1 (hu.trans (h ▸ M.sameFace_t1 u.1)) v.2.1 v.2.2
          · exact hft2_to_R v.1 (hu.trans (h ▸ M.sameFace_t0 u.1)) v.2.1 v.2.2
        rw [hf_R u huR, hf_R v hvR]
        rcases huv with h | h
        · have hu2 : u.1 ≠ y₂ := fun heq => v.2.1 (by rw [heq, hM.t1_t1] at h; exact h)
          have hu3 : u.1 ≠ y₃ := fun heq => v.2.2 (by rw [heq, hM.t1_t1] at h; exact h)
          have hEq : M'.t1 (e.symm ⟨u.1, huR⟩) = e.symm ⟨v.1, hvR⟩ := by
            apply e.injective; apply Subtype.ext
            rw [deleteEdgeEquiv_t1]; simp only [e, Equiv.apply_symm_apply]
            rw [hdel_other ⟨u.1, huR⟩ hu2 hu3, h]
          exact Relation.EqvGen.rel _ _ (Or.inr hEq.symm)
        · have hEq : M'.t0 (e.symm ⟨u.1, huR⟩) = e.symm ⟨v.1, hvR⟩ := by
            apply e.injective; apply Subtype.ext
            rw [deleteEdgeEquiv_t0]; simp only [e, Equiv.apply_symm_apply, h]
          exact Relation.EqvGen.rel _ _ (Or.inl hEq.symm)
    have hres := hwalk ⟨p.1, hpS⟩ ⟨y₂, hM.t1_ne _, hnot_mono2⟩ hrel hp
    rwa [hf_R _ p.2, hf_R _ hy2R] at hres
  -- 1. Connectedness → `M'.IsClosed`.
  have hM'_closed : M'.IsClosed := by
    rw [deleteEdge_isClosed_iff_connected hM x hE2]
    let g : Fin M.F → Fin M'.F := fun w =>
      if hw : M.SameEdge x w then e.symm ⟨y₂, hy2R⟩ else e.symm ⟨w, hw⟩
    have hg_R : ∀ z : Fin M'.F, g (e z).1 = z := fun z => by simp [g, (e z).2]
    have hg_se : ∀ w, M.SameEdge x w → g w = e.symm ⟨y₂, hy2R⟩ := fun w hw => by
      simp only [g, hw, ↓reduceDIte]
    have hg_not_se : ∀ w (hw : ¬ M.SameEdge x w), g w = e.symm ⟨w, hw⟩ := fun w hw => by
      simp only [g, hw, ↓reduceDIte]
    have hg_step : ∀ u v : Fin M.F, M.step u v → Relation.EqvGen M'.step (g u) (g v) := by
      rintro u _ (rfl | rfl | rfl)
      · by_cases hu : M.SameEdge x u
        · rw [hg_se u hu, hg_se _ (hu.trans (M.sameEdge_t0 u))]; exact Relation.EqvGen.refl _
        · have hu0 : ¬ M.SameEdge x (M.t0 u) := fun h => hu (h.trans (M.sameEdge_t0 u).symm)
          rw [hg_not_se u hu, hg_not_se _ hu0]
          have hEq : M'.t0 (e.symm ⟨u, hu⟩) = e.symm ⟨M.t0 u, hu0⟩ := by
            apply e.injective; apply Subtype.ext; rw [deleteEdgeEquiv_t0]; simp [e]
          exact Relation.EqvGen.rel _ _ (Or.inl hEq.symm)
      · by_cases hu : M.SameEdge x u
        · rcases (M.sameEdge_iff hM).mp hu with hu' | hu' | hu' | hu'
          · rw [hu', hg_se x (M.sameEdge_refl x), hmono, hg_se _ (M.sameEdge_t0 x)]; exact Relation.EqvGen.refl _
          · rw [hu', hg_se _ (M.sameEdge_t0 x), hmono2, hg_se _ (M.sameEdge_refl x)]; exact Relation.EqvGen.refl _
          · rw [hu', hg_se _ (M.sameEdge_t2 x), hg_not_se _ hy2R]; exact Relation.EqvGen.refl _
          · rw [hu', hg_se _ ((M.sameEdge_t2 x).trans (M.sameEdge_t0 _)), hg_not_se _ hy3R]
            exact Relation.EqvGen.rel _ _ (Or.inr (Or.inl hy2_y3_t1.symm))
        · by_cases h2 : u = y₂
          · subst h2; rw [hg_not_se _ hy2R, show M.t1 y₂ = M.t2 x from hM.t1_t1 _, hg_se _ (M.sameEdge_t2 x)]
            exact Relation.EqvGen.refl _
          · by_cases h3 : u = y₃
            · subst h3
              rw [hg_not_se _ hy3R, show M.t1 y₃ = M.t0 (M.t2 x) from hM.t1_t1 _,
                hg_se _ ((M.sameEdge_t2 x).trans (M.sameEdge_t0 _))]
              exact Relation.EqvGen.rel _ _ (Or.inr (Or.inl hy3_y2_t1.symm))
            · have hu1 := ht1_other ⟨u, hu⟩ h2 h3
              rw [hg_not_se u hu, hg_not_se _ hu1]
              have hEq : M'.t1 (e.symm ⟨u, hu⟩) = e.symm ⟨M.t1 u, hu1⟩ := by
                apply e.injective; apply Subtype.ext
                rw [deleteEdgeEquiv_t1]; simp only [e, Equiv.apply_symm_apply]
                exact hdel_other ⟨u, hu⟩ h2 h3
              exact Relation.EqvGen.rel _ _ (Or.inr (Or.inl hEq.symm))
      · by_cases hu : M.SameEdge x u
        · rw [hg_se u hu, hg_se _ (hu.trans (M.sameEdge_t2 u))]; exact Relation.EqvGen.refl _
        · have hu2 : ¬ M.SameEdge x (M.t2 u) := fun h => hu (h.trans (M.sameEdge_t2 u).symm)
          rw [hg_not_se u hu, hg_not_se _ hu2]
          have hEq : M'.t2 (e.symm ⟨u, hu⟩) = e.symm ⟨M.t2 u, hu2⟩ := by
            apply e.injective; apply Subtype.ext; rw [deleteEdgeEquiv_t2]; simp [e]
          exact Relation.EqvGen.rel _ _ (Or.inr (Or.inr hEq.symm))
    intro a b
    rw [← hg_R a, ← hg_R b]
    exact eqvGen_map_eqvGen g hg_step (hM.connected (e a).1 (e b).1)
  -- 2. SameFace characterization (actually `M'.SameFace a b ↔ M.SameFace (e a).1 (e b).1` since `f(x)` has no flags in `R`).
  have hf23 : M.SameFace y₂ y₃ :=
    (M.sameFace_t1 (M.t2 x)).symm.trans ((M.sameFace_t0 (M.t2 x)).trans (M.sameFace_t1 _))
  have hsameFace_raw : ∀ a b : Fin M'.F, M'.SameFace a b ↔ M.SameFace (e a).1 (e b).1 := by
    intro a b
    constructor
    · intro h
      exact eqvGen_cls_eq (fun z => Quot.mk M.fStep (e z).1) (fun u v huv => by
        rcases huv with rfl | rfl
        · change M.SameFace (e u).1 (e (M'.t0 u)).1; rw [deleteEdgeEquiv_t0]; exact M.sameFace_t0 _
        · change M.SameFace (e u).1 (e (M'.t1 u)).1
          rw [show (e (M'.t1 u)).1 = (M.delT1Aux x (e u)).1 from congrArg Subtype.val (deleteEdgeEquiv_t1 M x u)]
          by_cases h2 : (e u).1 = y₂
          · have : e u = ⟨y₂, hy2R⟩ := Subtype.ext h2; rw [this, hy2_t1]; exact hf23
          · by_cases h3 : (e u).1 = y₃
            · have : e u = ⟨y₃, hy3R⟩ := Subtype.ext h3; rw [this, hy3_t1]; exact hf23.symm
            · rw [hdel_other (e u) h2 h3]; exact M.sameFace_t1 _) (sameFace_iff_eqvGen.mp h)
    · intro h
      by_cases hft2 : M.SameFace (M.t2 x) (e a).1
      · have ha' : Relation.EqvGen M'.fStep a (e.symm ⟨y₂, hy2R⟩) := by simpa [e] using hft2_conn (e a) hft2
        have hb' : Relation.EqvGen M'.fStep b (e.symm ⟨y₂, hy2R⟩) := by simpa [e] using hft2_conn (e b) (hft2.trans h)
        exact Quot.eqvGen_sound (Relation.EqvGen.trans _ _ _ ha' hb'.symm)
      · have hwalk : ∀ u v : Fin M.F, Relation.EqvGen M.fStep u v →
            ¬ M.SameFace x u → ¬ M.SameFace (M.t2 x) u →
            ∀ (hu : ¬ M.SameEdge x u) (hv : ¬ M.SameEdge x v),
            Relation.EqvGen M'.fStep (e.symm ⟨u, hu⟩) (e.symm ⟨v, hv⟩) := by
          intro u v hw
          induction hw with
          | refl _ => intro _ _ _ _; exact Relation.EqvGen.refl _
          | symm c d hcd ih =>
            intro h1 h2 hd hc
            exact (ih (fun h => h1 (h.trans (Quot.eqvGen_sound hcd)))
              (fun h => h2 (h.trans (Quot.eqvGen_sound hcd))) hc hd).symm
          | trans c d g hcd _ ih1 ih2 =>
            intro h1 h2 hc hg
            have hd1 : ¬ M.SameFace x d := fun h => h1 (h.trans (Quot.eqvGen_sound hcd).symm)
            have hd2 : ¬ M.SameFace (M.t2 x) d := fun h => h2 (h.trans (Quot.eqvGen_sound hcd).symm)
            have hdR : ¬ M.SameEdge x d := by
              intro hs
              rcases (M.sameEdge_iff hM).mp hs with hd' | hd' | hd' | hd'
              · rw [hd'] at hd1; exact hd1 (M.sameFace_refl x)
              · rw [hd'] at hd1; exact hd1 (M.sameFace_t0 x)
              · rw [hd'] at hd2; exact hd2 (M.sameFace_refl _)
              · rw [hd'] at hd2; exact hd2 (M.sameFace_t0 _)
            exact Relation.EqvGen.trans _ _ _ (ih1 h1 h2 hc hdR) (ih2 hd1 hd2 hdR hg)
          | rel c d hcd =>
            intro _ h2 hc hd
            rcases hcd with rfl | rfl
            · have hEq : M'.t0 (e.symm ⟨c, hc⟩) = e.symm ⟨M.t0 c, hd⟩ := by
                apply e.injective; apply Subtype.ext; rw [deleteEdgeEquiv_t0]; simp [e]
              exact Relation.EqvGen.rel _ _ (Or.inl hEq.symm)
            · have hc2 : c ≠ y₂ := fun h => h2 (h ▸ M.sameFace_t1 (M.t2 x))
              have hc3 : c ≠ y₃ := fun h => h2 ((M.sameFace_t0 (M.t2 x)).trans (h ▸ M.sameFace_t1 _))
              have hEq : M'.t1 (e.symm ⟨c, hc⟩) = e.symm ⟨M.t1 c, hd⟩ := by
                apply e.injective; apply Subtype.ext
                rw [deleteEdgeEquiv_t1]; simp only [e, Equiv.apply_symm_apply]
                exact hdel_other ⟨c, hc⟩ hc2 hc3
              exact Relation.EqvGen.rel _ _ (Or.inr hEq.symm)
        have hres := hwalk (e a).1 (e b).1 (sameFace_iff_eqvGen.mp h) (hnot_fx (e a)) hft2 (e a).2 (e b).2
        have hres' : Relation.EqvGen M'.fStep a b := by simpa [e] using hres
        exact Quot.eqvGen_sound hres'
  have hsameFace : ∀ a b : Fin M'.F,
      M'.SameFace a b ↔
        M.SameFace (e a).1 (e b).1 ∨
        (M.SameFace x (e a).1 ∧ M.SameFace (M.t2 x) (e b).1) ∨
        (M.SameFace (M.t2 x) (e a).1 ∧ M.SameFace x (e b).1) := by
    intro a b
    rw [hsameFace_raw a b]
    exact ⟨Or.inl, fun h => h.elim id fun h' => h'.elim (fun h1 => absurd h1.1 (hnot_fx (e a)))
      (fun h2 => absurd h2.2 (hnot_fx (e b)))⟩
  -- 3. Face count `F' + 1 = F`.
  have hF' : Nat.card (Quot M'.fStep) + 1 = Nat.card (Quot M.fStep) := by
    let fx := Quot.mk M.fStep x
    let cls : Fin M'.F → { q : Quot M.fStep // q ≠ fx } := fun z =>
      ⟨Quot.mk M.fStep (e z).1, fun h => hnot_fx (e z) h.symm⟩
    have hsurj : Function.Surjective cls := by
      rintro ⟨q, hq⟩
      obtain ⟨w, rfl⟩ := Quot.exists_rep q
      by_cases hw : M.SameEdge x w
      · rcases (M.sameEdge_iff hM).mp hw with rfl | rfl | rfl | rfl
        · exact absurd rfl hq
        · exact absurd (M.sameFace_t0 x).symm hq
        · refine ⟨e.symm ⟨y₂, hy2R⟩, Subtype.ext ?_⟩
          simp only [cls, Equiv.apply_symm_apply]; exact (M.sameFace_t1 (M.t2 x)).symm
        · refine ⟨e.symm ⟨y₃, hy3R⟩, Subtype.ext ?_⟩
          simp only [cls, Equiv.apply_symm_apply]; exact (M.sameFace_t1 _).symm
      · exact ⟨e.symm ⟨w, hw⟩, Subtype.ext (by simp [cls])⟩
    rw [card_quot_eq_of_cls cls hsurj
        (fun a b hab => Subtype.ext ((hsameFace_raw a b).mp (Quot.sound hab)))
        (fun a b hab => sameFace_iff_eqvGen.mp ((hsameFace_raw a b).mpr (congrArg Subtype.val hab))),
      ← card_option_eq { q : Quot M.fStep // q ≠ fx }]
    exact Nat.card_congr (Equiv.optionSubtypeNe fx)
  -- 4. Euler characteristic `χ' = χ`.
  have hV' := card_vStep_deleteEdge_of_not_pendant hM x hE2 hnp0 hnp1
  have hE' := card_eStep_deleteEdge hM x hE2
  have hχ' : M'.eulerChar = M.eulerChar := by dsimp only [M'] at hF' ⊢; unfold eulerChar; omega
  -- 5. Orientability `M'.IsOrientable ↔ M.IsOrientable`.
  have horient : M'.IsOrientable ↔ M.IsOrientable := by
    refine ⟨?_, isOrientable_deleteEdge_of_isOrientable hM x⟩
    rintro ⟨c', hc'⟩
    have hne_not : ∀ a b : Bool, a ≠ b → a = !b := by decide
    have hcy23 : c' (e.symm ⟨y₃, hy3R⟩) ≠ c' (e.symm ⟨y₂, hy2R⟩) := by
      have h := (hc' (e.symm ⟨y₂, hy2R⟩)).2.1; rwa [hy2_y3_t1] at h
    let c0 := c' (e.symm ⟨y₂, hy2R⟩)
    let c : Fin M.F → Bool := fun w =>
      if hw : M.SameEdge x w then
        if w = x ∨ w = M.t0 (M.t2 x) then c0 else !c0
      else c' (e.symm ⟨w, hw⟩)
    have hc_R : ∀ p : M.EdgeCompl x, c p.1 = c' (e.symm p) := fun p => by simp only [c, p.2, ↓reduceDIte]
    have hcx : c x = c0 := by simp only [c, M.sameEdge_refl x, ↓reduceDIte, true_or, ↓reduceIte]
    have hct0 : c (M.t0 x) = !c0 := by
      simp only [c, M.sameEdge_t0 x, ↓reduceDIte, hM.t0_ne x,
        show M.t0 x ≠ M.t0 (M.t2 x) from fun h => hM.t2_ne x (hM.t0_injective h).symm, or_self, ↓reduceIte]
    have hct2 : c (M.t2 x) = !c0 := by
      simp only [c, M.sameEdge_t2 x, ↓reduceDIte, hM.t2_ne x, (hM.t0_ne (M.t2 x)).symm, or_self, ↓reduceIte]
    have hct02 : c (M.t0 (M.t2 x)) = c0 := by
      have hse02 : M.SameEdge x (M.t0 (M.t2 x)) := (M.sameEdge_t2 x).trans (M.sameEdge_t0 _)
      simp only [c, hse02, ↓reduceDIte, or_true, ↓reduceIte]
    have hcy3 : c y₃ = !c0 := by rw [hc_R ⟨y₃, hy3R⟩]; exact hne_not _ _ hcy23
    refine ⟨c, fun w => ?_⟩
    by_cases hw : M.SameEdge x w
    · rcases (M.sameEdge_iff hM).mp hw with rfl | rfl | rfl | rfl
      · refine ⟨?_, ?_, ?_⟩
        · rw [hcx, hct0]; cases c0 <;> decide
        · rw [hmono, hct0, hcx]; cases c0 <;> decide
        · rw [hct2, hcx]; cases c0 <;> decide
      · refine ⟨?_, ?_, ?_⟩
        · rw [hM.t0_t0, hcx, hct0]; cases c0 <;> decide
        · rw [hmono2, hcx, hct0]; cases c0 <;> decide
        · rw [← hM.t0_t2, hct02, hct0]; cases c0 <;> decide
      · refine ⟨?_, ?_, ?_⟩
        · rw [hct02, hct2]; cases c0 <;> decide
        · rw [hct2, show M.t1 (M.t2 x) = y₂ from rfl, hc_R ⟨y₂, hy2R⟩]
          change c0 ≠ !c0; cases c0 <;> decide
        · rw [hM.t2_t2, hcx, hct2]; cases c0 <;> decide
      · refine ⟨?_, ?_, ?_⟩
        · rw [hM.t0_t0, hct2, hct02]; cases c0 <;> decide
        · rw [hct02, show M.t1 (M.t0 (M.t2 x)) = y₃ from rfl, hcy3]; cases c0 <;> decide
        · rw [show M.t2 (M.t0 (M.t2 x)) = M.t0 x from by rw [hM.t0_t2, hM.t2_t2], hct0, hct02]
          cases c0 <;> decide
    · refine ⟨?_, ?_, ?_⟩
      · have hw0 : ¬ M.SameEdge x (M.t0 w) := fun h => hw (h.trans (M.sameEdge_t0 w).symm)
        have h0 := (hc' (e.symm ⟨w, hw⟩)).1
        have hEq : M'.t0 (e.symm ⟨w, hw⟩) = e.symm ⟨M.t0 w, hw0⟩ := by
          apply e.injective; apply Subtype.ext; rw [deleteEdgeEquiv_t0]; simp [e]
        rw [hEq] at h0; rwa [hc_R ⟨w, hw⟩, hc_R ⟨M.t0 w, hw0⟩]
      · by_cases h2 : w = y₂
        · rw [h2, show M.t1 y₂ = M.t2 x from hM.t1_t1 _, hct2, hc_R ⟨y₂, hy2R⟩]
          change (!c0) ≠ c0; cases c0 <;> decide
        · by_cases h3 : w = y₃
          · rw [h3, show M.t1 y₃ = M.t0 (M.t2 x) from hM.t1_t1 _, hct02, hcy3]
            cases c0 <;> decide
          · have hw1 := ht1_other ⟨w, hw⟩ h2 h3
            have h1' := (hc' (e.symm ⟨w, hw⟩)).2.1
            have hEq : M'.t1 (e.symm ⟨w, hw⟩) = e.symm ⟨M.t1 w, hw1⟩ := by
              apply e.injective; apply Subtype.ext
              rw [deleteEdgeEquiv_t1]; simp only [e, Equiv.apply_symm_apply]
              exact hdel_other ⟨w, hw⟩ h2 h3
            rw [hEq] at h1'; rwa [hc_R ⟨w, hw⟩, hc_R ⟨M.t1 w, hw1⟩]
      · have hw2 : ¬ M.SameEdge x (M.t2 w) := fun h => hw (h.trans (M.sameEdge_t2 w).symm)
        have h2 := (hc' (e.symm ⟨w, hw⟩)).2.2
        have hEq : M'.t2 (e.symm ⟨w, hw⟩) = e.symm ⟨M.t2 w, hw2⟩ := by
          apply e.injective; apply Subtype.ext; rw [deleteEdgeEquiv_t2]; simp [e]
        rw [hEq] at h2; rwa [hc_R ⟨w, hw⟩, hc_R ⟨M.t2 w, hw2⟩]
  exact ⟨hM'_closed, hsameFace, hF', hχ', horient⟩

/-- Deleting an edge between two distinct non-monogon faces (`¬ M.SameFace x (M.t2 x)`,
`M.t1 x ≠ M.t0 x`, `M.t1 (M.t2 x) ≠ M.t0 (M.t2 x)`). -/
private theorem deleteEdge_twoFaces_nonMono {M : Map} (hM : M.IsClosed) (x : Fin M.F)
    (hE2 : 2 ≤ Nat.card (Quot M.eStep))
    (hnf : ¬ M.SameFace x (M.t2 x))
    (hnm0 : M.t1 x ≠ M.t0 x) (hnm2 : M.t1 (M.t2 x) ≠ M.t0 (M.t2 x)) :
    (M.deleteEdge x).IsClosed ∧
    (∀ a b : Fin (M.deleteEdge x).F,
      (M.deleteEdge x).SameFace a b ↔
        M.SameFace (M.deleteEdgeEquiv x a).1 (M.deleteEdgeEquiv x b).1 ∨
        (M.SameFace x (M.deleteEdgeEquiv x a).1 ∧ M.SameFace (M.t2 x) (M.deleteEdgeEquiv x b).1) ∨
        (M.SameFace (M.t2 x) (M.deleteEdgeEquiv x a).1 ∧ M.SameFace x (M.deleteEdgeEquiv x b).1)) ∧
    Nat.card (Quot (M.deleteEdge x).fStep) + 1 = Nat.card (Quot M.fStep) ∧
    (M.deleteEdge x).eulerChar = M.eulerChar ∧
    ((M.deleteEdge x).IsOrientable ↔ M.IsOrientable) := by
  classical
  let M' := M.deleteEdge x
  let e := M.deleteEdgeEquiv x
  have hnp0 : M.t1 x ≠ M.t2 x := fun h => hnf (h ▸ M.sameFace_t1 x)
  have hnp1 : M.t1 (M.t0 x) ≠ M.t0 (M.t2 x) := fun h =>
    hnf ((M.sameFace_t0 x).trans ((h ▸ M.sameFace_t1 (M.t0 x)).trans (M.sameFace_t0 (M.t2 x)).symm))
  let y₀ := M.t1 x
  let y₁ := M.t1 (M.t0 x)
  let y₂ := M.t1 (M.t2 x)
  let y₃ := M.t1 (M.t0 (M.t2 x))
  have hy0R : ¬ M.SameEdge x y₀ := by
    intro h; rcases (M.sameEdge_iff hM).mp h with h1 | h1 | h1 | h1
    · exact hM.t1_ne x h1
    · exact hnm0 h1
    · exact hnf (by rw [← h1]; exact M.sameFace_t1 x)
    · exact hnf ((by rw [← h1]; exact M.sameFace_t1 x : M.SameFace x (M.t0 (M.t2 x))).trans (M.sameFace_t0 (M.t2 x)).symm)
  have hy1R : ¬ M.SameEdge x y₁ := by
    intro h; rcases (M.sameEdge_iff hM).mp h with h1 | h1 | h1 | h1
    · exact hnm0 (hM.t1_injective (by rw [hM.t1_t1]; exact h1.symm))
    · exact hM.t1_ne (M.t0 x) h1
    · exact hnf ((M.sameFace_t0 x).trans (by rw [← h1]; exact M.sameFace_t1 (M.t0 x)))
    · exact hnp1 h1
  have hy2R : ¬ M.SameEdge x y₂ := by
    intro h; rcases (M.sameEdge_iff hM).mp h with h1 | h1 | h1 | h1
    · exact hnf ((M.sameFace_t1 (M.t2 x)).trans (by rw [show M.t1 (M.t2 x) = y₂ from rfl, h1])).symm
    · exact hnf ((M.sameFace_t0 x).trans ((M.sameFace_t1 (M.t2 x)).trans (by rw [show M.t1 (M.t2 x) = y₂ from rfl, h1])).symm)
    · exact hM.t1_ne (M.t2 x) h1
    · exact hnm2 h1
  have hy3R : ¬ M.SameEdge x y₃ := by
    intro h; rcases (M.sameEdge_iff hM).mp h with h1 | h1 | h1 | h1
    · exact hnf ((M.sameFace_t0 (M.t2 x)).trans ((M.sameFace_t1 _).trans (by rw [show M.t1 (M.t0 (M.t2 x)) = y₃ from rfl, h1]))).symm
    · exact hnf ((M.sameFace_t0 x).trans ((M.sameFace_t0 (M.t2 x)).trans ((M.sameFace_t1 _).trans (by rw [show M.t1 (M.t0 (M.t2 x)) = y₃ from rfl, h1]))).symm)
    · exact hnm2 (hM.t1_injective (by rw [hM.t1_t1]; exact h1.symm))
    · exact hM.t1_ne (M.t0 (M.t2 x)) h1
  have hy0_t1 : (M.delT1Aux x ⟨y₀, hy0R⟩).1 = y₂ := by
    have h1 : M.SameEdge x (M.t1 y₀) := by rw [show M.t1 y₀ = x from hM.t1_t1 x]; exact M.sameEdge_refl x
    have h2 : ¬ M.SameEdge x (M.t1 (M.t2 (M.t1 y₀))) := by rw [show M.t1 y₀ = x from hM.t1_t1 x]; exact hy2R
    rw [delT1Aux_eq_step2 x ⟨y₀, hy0R⟩ h1 h2, show M.t1 y₀ = x from hM.t1_t1 x]
  have hy2_t1 : (M.delT1Aux x ⟨y₂, hy2R⟩).1 = y₀ := by
    have h1 : M.SameEdge x (M.t1 y₂) := by rw [show M.t1 y₂ = M.t2 x from hM.t1_t1 _]; exact M.sameEdge_t2 x
    have h2 : ¬ M.SameEdge x (M.t1 (M.t2 (M.t1 y₂))) := by
      rw [show M.t1 y₂ = M.t2 x from hM.t1_t1 _, hM.t2_t2]; exact hy0R
    rw [delT1Aux_eq_step2 x ⟨y₂, hy2R⟩ h1 h2, show M.t1 y₂ = M.t2 x from hM.t1_t1 _, hM.t2_t2]
  have hy1_t1 : (M.delT1Aux x ⟨y₁, hy1R⟩).1 = y₃ := by
    have h1 : M.SameEdge x (M.t1 y₁) := by rw [show M.t1 y₁ = M.t0 x from hM.t1_t1 _]; exact M.sameEdge_t0 x
    have h2 : ¬ M.SameEdge x (M.t1 (M.t2 (M.t1 y₁))) := by
      rw [show M.t1 y₁ = M.t0 x from hM.t1_t1 _, ← hM.t0_t2]; exact hy3R
    rw [delT1Aux_eq_step2 x ⟨y₁, hy1R⟩ h1 h2, show M.t1 y₁ = M.t0 x from hM.t1_t1 _, ← hM.t0_t2]
  have hy3_t1 : (M.delT1Aux x ⟨y₃, hy3R⟩).1 = y₁ := by
    have h1 : M.SameEdge x (M.t1 y₃) := by
      rw [show M.t1 y₃ = M.t0 (M.t2 x) from hM.t1_t1 _]; exact (M.sameEdge_t2 x).trans (M.sameEdge_t0 _)
    have h2 : ¬ M.SameEdge x (M.t1 (M.t2 (M.t1 y₃))) := by
      rw [show M.t1 y₃ = M.t0 (M.t2 x) from hM.t1_t1 _, hM.t0_t2, hM.t2_t2]; exact hy1R
    rw [delT1Aux_eq_step2 x ⟨y₃, hy3R⟩ h1 h2, show M.t1 y₃ = M.t0 (M.t2 x) from hM.t1_t1 _,
        hM.t0_t2, hM.t2_t2]
  have ht1_other : ∀ p : M.EdgeCompl x, p.1 ≠ y₀ → p.1 ≠ y₁ → p.1 ≠ y₂ → p.1 ≠ y₃ → ¬ M.SameEdge x (M.t1 p.1) := by
    intro p h0 h1 h2 h3 hs
    rcases (M.sameEdge_iff hM).mp hs with h | h | h | h
    · exact h0 (hM.t1_injective (by rw [h, hM.t1_t1]))
    · exact h1 (hM.t1_injective (by rw [h, hM.t1_t1]))
    · exact h2 (hM.t1_injective (by rw [h, hM.t1_t1]))
    · exact h3 (hM.t1_injective (by rw [h, hM.t1_t1]))
  have hdel_other : ∀ p : M.EdgeCompl x, p.1 ≠ y₀ → p.1 ≠ y₁ → p.1 ≠ y₂ → p.1 ≠ y₃ → (M.delT1Aux x p).1 = M.t1 p.1 :=
    fun p h0 h1 h2 h3 => delT1Aux_eq_step1 x p (ht1_other p h0 h1 h2 h3)
  have hy0_y2_t1 : M'.t1 (e.symm ⟨y₀, hy0R⟩) = e.symm ⟨y₂, hy2R⟩ := by
    apply e.injective; apply Subtype.ext; rw [deleteEdgeEquiv_t1]; simp only [e, Equiv.apply_symm_apply]; exact hy0_t1
  have hy2_y0_t1 : M'.t1 (e.symm ⟨y₂, hy2R⟩) = e.symm ⟨y₀, hy0R⟩ := by
    apply e.injective; apply Subtype.ext; rw [deleteEdgeEquiv_t1]; simp only [e, Equiv.apply_symm_apply]; exact hy2_t1
  have hy1_y3_t1 : M'.t1 (e.symm ⟨y₁, hy1R⟩) = e.symm ⟨y₃, hy3R⟩ := by
    apply e.injective; apply Subtype.ext; rw [deleteEdgeEquiv_t1]; simp only [e, Equiv.apply_symm_apply]; exact hy1_t1
  have hy3_y1_t1 : M'.t1 (e.symm ⟨y₃, hy3R⟩) = e.symm ⟨y₁, hy1R⟩ := by
    apply e.injective; apply Subtype.ext; rw [deleteEdgeEquiv_t1]; simp only [e, Equiv.apply_symm_apply]; exact hy3_t1
  -- Lift `face_remove_t0_pair` on `x` and `M.t2 x` into `M'.fStep`!
  have hfr0 := face_remove_t0_pair hM x hnm0
  have hfr2 := face_remove_t0_pair hM (M.t2 x) hnm2
  have hnot_se_f0 : ∀ z : Fin M.F, M.SameFace x z → z ≠ x → z ≠ M.t0 x → ¬ M.SameEdge x z := by
    intro z hz h1 h2 hs
    rcases (M.sameEdge_iff hM).mp hs with rfl | rfl | rfl | rfl
    · exact h1 rfl
    · exact h2 rfl
    · exact hnf hz
    · exact hnf (hz.trans (M.sameFace_t0 (M.t2 x)).symm)
  have hnot_se_f2 : ∀ z : Fin M.F, M.SameFace (M.t2 x) z → z ≠ M.t2 x → z ≠ M.t0 (M.t2 x) → ¬ M.SameEdge x z := by
    intro z hz h1 h2 hs
    rcases (M.sameEdge_iff hM).mp hs with rfl | rfl | rfl | rfl
    · exact hnf hz.symm
    · exact hnf ((M.sameFace_t0 x).trans hz.symm)
    · exact h1 rfl
    · exact h2 rfl
  have hf0_to_y0 : ∀ p : M.EdgeCompl x, M.SameFace x p.1 →
      Relation.EqvGen M'.fStep (e.symm p) (e.symm ⟨y₀, hy0R⟩) := by
    intro p hp
    have hpS : p.1 ≠ x ∧ p.1 ≠ M.t0 x :=
      ⟨fun h => p.2 (by rw [h]; exact M.sameEdge_refl x), fun h => p.2 (by rw [h]; exact M.sameEdge_t0 x)⟩
    have hrel := hfr0.1 ⟨p.1, hpS⟩ hp
    let f : { z : Fin M.F // z ≠ x ∧ z ≠ M.t0 x } → Fin M'.F := fun q =>
      if hq : M.SameEdge x q.1 then e.symm ⟨y₀, hy0R⟩ else e.symm ⟨q.1, hq⟩
    have hf_R : ∀ q : { z : Fin M.F // z ≠ x ∧ z ≠ M.t0 x }, ∀ hq : ¬ M.SameEdge x q.1, f q = e.symm ⟨q.1, hq⟩ :=
      fun q hq => by simp [f, hq]
    have hstep_f : ∀ a b : { z : Fin M.F // z ≠ x ∧ z ≠ M.t0 x },
        Relation.EqvGen (fun u v => v.1 = M.t1 u.1 ∨ v.1 = M.t0 u.1) a b → M.SameFace a.1 b.1 :=
      fun a b h => eqvGen_cls_eq (fun (q : { z : Fin M.F // z ≠ x ∧ z ≠ M.t0 x }) => Quot.mk M.fStep q.1)
        (fun c d hcd => by rcases hcd with h1 | h1 <;> rw [h1]; exact M.sameFace_t1 c.1; exact M.sameFace_t0 c.1) h
    have hwalk : ∀ a b : { z : Fin M.F // z ≠ x ∧ z ≠ M.t0 x },
        Relation.EqvGen (fun u v => v.1 = M.t1 u.1 ∨ v.1 = M.t0 u.1) a b →
        M.SameFace x a.1 → Relation.EqvGen M'.fStep (f a) (f b) := by
      intro a b hab
      induction hab with
      | refl _ => intro _; exact Relation.EqvGen.refl _
      | symm u v huv ih => intro hv; exact (ih (hv.trans (hstep_f u v huv).symm)).symm
      | trans u v w huv _ ih1 ih2 => intro hu; exact Relation.EqvGen.trans _ _ _ (ih1 hu) (ih2 (hu.trans (hstep_f u v huv)))
      | rel u v huv =>
        intro hu
        have huR := hnot_se_f0 u.1 hu u.2.1 u.2.2
        have hvR : ¬ M.SameEdge x v.1 := by
          rcases huv with h | h
          · exact hnot_se_f0 v.1 (hu.trans (h ▸ M.sameFace_t1 u.1)) v.2.1 v.2.2
          · exact hnot_se_f0 v.1 (hu.trans (h ▸ M.sameFace_t0 u.1)) v.2.1 v.2.2
        rw [hf_R u huR, hf_R v hvR]
        rcases huv with h | h
        · have hu0 : u.1 ≠ y₀ := fun heq => v.2.1 (by rw [heq, hM.t1_t1] at h; exact h)
          have hu1 : u.1 ≠ y₁ := fun heq => v.2.2 (by rw [heq, hM.t1_t1] at h; exact h)
          have hu2 : u.1 ≠ y₂ := fun heq => hnf (hu.trans (by rw [heq]; exact (M.sameFace_t1 (M.t2 x)).symm))
          have hu3 : u.1 ≠ y₃ := fun heq => by
            have h3 : M.SameFace u.1 (M.t0 (M.t2 x)) := by rw [heq]; exact (M.sameFace_t1 (M.t0 (M.t2 x))).symm
            exact hnf (hu.trans (h3.trans (M.sameFace_t0 (M.t2 x)).symm))
          have hEq : M'.t1 (e.symm ⟨u.1, huR⟩) = e.symm ⟨v.1, hvR⟩ := by
            apply e.injective; apply Subtype.ext
            rw [deleteEdgeEquiv_t1]; simp only [e, Equiv.apply_symm_apply]
            rw [hdel_other ⟨u.1, huR⟩ hu0 hu1 hu2 hu3, h]
          exact Relation.EqvGen.rel _ _ (Or.inr hEq.symm)
        · have hEq : M'.t0 (e.symm ⟨u.1, huR⟩) = e.symm ⟨v.1, hvR⟩ := by
            apply e.injective; apply Subtype.ext
            rw [deleteEdgeEquiv_t0]; simp only [e, Equiv.apply_symm_apply, h]
          exact Relation.EqvGen.rel _ _ (Or.inl hEq.symm)
    have hres := hwalk ⟨p.1, hpS⟩ ⟨y₀, hM.t1_ne x, hnm0⟩ hrel hp
    rwa [hf_R _ p.2, hf_R _ hy0R] at hres
  have hf2_to_y2 : ∀ p : M.EdgeCompl x, M.SameFace (M.t2 x) p.1 →
      Relation.EqvGen M'.fStep (e.symm p) (e.symm ⟨y₂, hy2R⟩) := by
    intro p hp
    have hpS : p.1 ≠ M.t2 x ∧ p.1 ≠ M.t0 (M.t2 x) :=
      ⟨fun h => p.2 (h ▸ M.sameEdge_t2 x), fun h => p.2 (h ▸ (M.sameEdge_t2 x).trans (M.sameEdge_t0 _))⟩
    have hrel := hfr2.1 ⟨p.1, hpS⟩ hp
    let f : { z : Fin M.F // z ≠ M.t2 x ∧ z ≠ M.t0 (M.t2 x) } → Fin M'.F := fun q =>
      if hq : M.SameEdge x q.1 then e.symm ⟨y₂, hy2R⟩ else e.symm ⟨q.1, hq⟩
    have hf_R : ∀ q : { z : Fin M.F // z ≠ M.t2 x ∧ z ≠ M.t0 (M.t2 x) }, ∀ hq : ¬ M.SameEdge x q.1, f q = e.symm ⟨q.1, hq⟩ :=
      fun q hq => by simp [f, hq]
    have hstep_f : ∀ a b : { z : Fin M.F // z ≠ M.t2 x ∧ z ≠ M.t0 (M.t2 x) },
        Relation.EqvGen (fun u v => v.1 = M.t1 u.1 ∨ v.1 = M.t0 u.1) a b → M.SameFace a.1 b.1 :=
      fun a b h => eqvGen_cls_eq (fun (q : { z : Fin M.F // z ≠ M.t2 x ∧ z ≠ M.t0 (M.t2 x) }) => Quot.mk M.fStep q.1)
        (fun c d hcd => by rcases hcd with h1 | h1 <;> rw [h1]; exact M.sameFace_t1 c.1; exact M.sameFace_t0 c.1) h
    have hwalk : ∀ a b : { z : Fin M.F // z ≠ M.t2 x ∧ z ≠ M.t0 (M.t2 x) },
        Relation.EqvGen (fun u v => v.1 = M.t1 u.1 ∨ v.1 = M.t0 u.1) a b →
        M.SameFace (M.t2 x) a.1 → Relation.EqvGen M'.fStep (f a) (f b) := by
      intro a b hab
      induction hab with
      | refl _ => intro _; exact Relation.EqvGen.refl _
      | symm u v huv ih => intro hv; exact (ih (hv.trans (hstep_f u v huv).symm)).symm
      | trans u v w huv _ ih1 ih2 => intro hu; exact Relation.EqvGen.trans _ _ _ (ih1 hu) (ih2 (hu.trans (hstep_f u v huv)))
      | rel u v huv =>
        intro hu
        have huR := hnot_se_f2 u.1 hu u.2.1 u.2.2
        have hvR : ¬ M.SameEdge x v.1 := by
          rcases huv with h | h
          · exact hnot_se_f2 v.1 (hu.trans (h ▸ M.sameFace_t1 u.1)) v.2.1 v.2.2
          · exact hnot_se_f2 v.1 (hu.trans (h ▸ M.sameFace_t0 u.1)) v.2.1 v.2.2
        rw [hf_R u huR, hf_R v hvR]
        rcases huv with h | h
        · have hu0 : u.1 ≠ y₀ := fun heq => hnf ((M.sameFace_t1 x).trans ((heq ▸ hu).symm))
          have hu1 : u.1 ≠ y₁ := fun heq => hnf ((M.sameFace_t0 x).trans ((M.sameFace_t1 _).trans ((heq ▸ hu).symm)))
          have hu2 : u.1 ≠ y₂ := fun heq => v.2.1 (by rw [heq, hM.t1_t1] at h; exact h)
          have hu3 : u.1 ≠ y₃ := fun heq => v.2.2 (by rw [heq, hM.t1_t1] at h; exact h)
          have hEq : M'.t1 (e.symm ⟨u.1, huR⟩) = e.symm ⟨v.1, hvR⟩ := by
            apply e.injective; apply Subtype.ext
            rw [deleteEdgeEquiv_t1]; simp only [e, Equiv.apply_symm_apply]
            rw [hdel_other ⟨u.1, huR⟩ hu0 hu1 hu2 hu3, h]
          exact Relation.EqvGen.rel _ _ (Or.inr hEq.symm)
        · have hEq : M'.t0 (e.symm ⟨u.1, huR⟩) = e.symm ⟨v.1, hvR⟩ := by
            apply e.injective; apply Subtype.ext
            rw [deleteEdgeEquiv_t0]; simp only [e, Equiv.apply_symm_apply, h]
          exact Relation.EqvGen.rel _ _ (Or.inl hEq.symm)
    have hres := hwalk ⟨p.1, hpS⟩ ⟨y₂, hM.t1_ne _, hnm2⟩ hrel hp
    rwa [hf_R _ p.2, hf_R _ hy2R] at hres
  have hy0_y2_fStep : Relation.EqvGen M'.fStep (e.symm ⟨y₀, hy0R⟩) (e.symm ⟨y₂, hy2R⟩) :=
    Relation.EqvGen.rel _ _ (Or.inr hy0_y2_t1.symm)
  -- 1. Connectedness → `M'.IsClosed`.
  have hM'_closed : M'.IsClosed := by
    rw [deleteEdge_isClosed_iff_connected hM x hE2]
    let g : Fin M.F → Fin M'.F := fun w =>
      if hw : M.SameEdge x w then e.symm ⟨y₀, hy0R⟩ else e.symm ⟨w, hw⟩
    have hg_R : ∀ z : Fin M'.F, g (e z).1 = z := fun z => by simp [g, (e z).2]
    have hg_se : ∀ w, M.SameEdge x w → g w = e.symm ⟨y₀, hy0R⟩ := fun w hw => by
      simp only [g, hw, ↓reduceDIte]
    have hg_not_se : ∀ w (hw : ¬ M.SameEdge x w), g w = e.symm ⟨w, hw⟩ := fun w hw => by
      simp only [g, hw, ↓reduceDIte]
    have hy1_step : Relation.EqvGen M'.step (e.symm ⟨y₀, hy0R⟩) (e.symm ⟨y₁, hy1R⟩) :=
      (hf0_to_y0 ⟨y₁, hy1R⟩ ((M.sameFace_t0 x).trans (M.sameFace_t1 _))).symm.mono
        (fun _ _ hr => by rcases hr with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl))
    have hy2_step : Relation.EqvGen M'.step (e.symm ⟨y₀, hy0R⟩) (e.symm ⟨y₂, hy2R⟩) :=
      hy0_y2_fStep.mono (fun _ _ hr => by rcases hr with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl))
    have hy3_step : Relation.EqvGen M'.step (e.symm ⟨y₀, hy0R⟩) (e.symm ⟨y₃, hy3R⟩) :=
      Relation.EqvGen.trans _ (e.symm ⟨y₁, hy1R⟩) _ hy1_step
        (Relation.EqvGen.rel _ _ (Or.inr (Or.inl hy1_y3_t1.symm)))
    have hg_step : ∀ u v : Fin M.F, M.step u v → Relation.EqvGen M'.step (g u) (g v) := by
      rintro u _ (rfl | rfl | rfl)
      · by_cases hu : M.SameEdge x u
        · rw [hg_se u hu, hg_se _ (hu.trans (M.sameEdge_t0 u))]; exact Relation.EqvGen.refl _
        · have hu0 : ¬ M.SameEdge x (M.t0 u) := fun h => hu (h.trans (M.sameEdge_t0 u).symm)
          rw [hg_not_se u hu, hg_not_se _ hu0]
          have hEq : M'.t0 (e.symm ⟨u, hu⟩) = e.symm ⟨M.t0 u, hu0⟩ := by
            apply e.injective; apply Subtype.ext; rw [deleteEdgeEquiv_t0]; simp [e]
          exact Relation.EqvGen.rel _ _ (Or.inl hEq.symm)
      · by_cases hu : M.SameEdge x u
        · rcases (M.sameEdge_iff hM).mp hu with hu' | hu' | hu' | hu'
          · rw [hu', hg_se x (M.sameEdge_refl x), hg_not_se _ hy0R]; exact Relation.EqvGen.refl _
          · rw [hu', hg_se _ (M.sameEdge_t0 x), hg_not_se _ hy1R]; exact hy1_step
          · rw [hu', hg_se _ (M.sameEdge_t2 x), hg_not_se _ hy2R]; exact hy2_step
          · rw [hu', hg_se _ ((M.sameEdge_t2 x).trans (M.sameEdge_t0 _)), hg_not_se _ hy3R]; exact hy3_step
        · by_cases h0 : u = y₀
          · subst h0; rw [hg_not_se _ hy0R, show M.t1 y₀ = x from hM.t1_t1 _, hg_se _ (M.sameEdge_refl x)]
            exact Relation.EqvGen.refl _
          · by_cases h1 : u = y₁
            · subst h1; rw [hg_not_se _ hy1R, show M.t1 y₁ = M.t0 x from hM.t1_t1 _, hg_se _ (M.sameEdge_t0 x)]
              exact hy1_step.symm
            · by_cases h2 : u = y₂
              · subst h2; rw [hg_not_se _ hy2R, show M.t1 y₂ = M.t2 x from hM.t1_t1 _, hg_se _ (M.sameEdge_t2 x)]
                exact hy2_step.symm
              · by_cases h3 : u = y₃
                · subst h3
                  rw [hg_not_se _ hy3R, show M.t1 y₃ = M.t0 (M.t2 x) from hM.t1_t1 _,
                    hg_se _ ((M.sameEdge_t2 x).trans (M.sameEdge_t0 _))]
                  exact hy3_step.symm
                · have hu1 := ht1_other ⟨u, hu⟩ h0 h1 h2 h3
                  rw [hg_not_se u hu, hg_not_se _ hu1]
                  have hEq : M'.t1 (e.symm ⟨u, hu⟩) = e.symm ⟨M.t1 u, hu1⟩ := by
                    apply e.injective; apply Subtype.ext
                    rw [deleteEdgeEquiv_t1]; simp only [e, Equiv.apply_symm_apply]
                    exact hdel_other ⟨u, hu⟩ h0 h1 h2 h3
                  exact Relation.EqvGen.rel _ _ (Or.inr (Or.inl hEq.symm))
      · by_cases hu : M.SameEdge x u
        · rw [hg_se u hu, hg_se _ (hu.trans (M.sameEdge_t2 u))]; exact Relation.EqvGen.refl _
        · have hu2 : ¬ M.SameEdge x (M.t2 u) := fun h => hu (h.trans (M.sameEdge_t2 u).symm)
          rw [hg_not_se u hu, hg_not_se _ hu2]
          have hEq : M'.t2 (e.symm ⟨u, hu⟩) = e.symm ⟨M.t2 u, hu2⟩ := by
            apply e.injective; apply Subtype.ext; rw [deleteEdgeEquiv_t2]; simp [e]
          exact Relation.EqvGen.rel _ _ (Or.inr (Or.inr hEq.symm))
    intro a b
    rw [← hg_R a, ← hg_R b]
    exact eqvGen_map_eqvGen g hg_step (hM.connected (e a).1 (e b).1)
  -- 2 & 3. Face classifier merging `f(x)` and `f(t2 x)` → `SameFace` and `F' + 1 = F`.
  let f0 := Quot.mk M.fStep x
  let f2 := Quot.mk M.fStep (M.t2 x)
  have hf0_ne_f2 : f0 ≠ f2 := hnf
  let cls : Fin M'.F → { q : Quot M.fStep // q ≠ f2 } := fun z =>
    if h : Quot.mk M.fStep (e z).1 = f2 then ⟨f0, hf0_ne_f2⟩
    else ⟨Quot.mk M.fStep (e z).1, h⟩
  have hcls_f2 : ∀ z : Fin M'.F, M.SameFace (M.t2 x) (e z).1 → (cls z).1 = f0 := fun z hz => by
    simp [cls, show Quot.mk M.fStep (e z).1 = f2 from hz.symm]
  have hcls_ne : ∀ z : Fin M'.F, ¬ M.SameFace (M.t2 x) (e z).1 → (cls z).1 = Quot.mk M.fStep (e z).1 :=
    fun z hz => by simp [cls, show Quot.mk M.fStep (e z).1 ≠ f2 from fun h => hz h.symm]
  have hsurj : Function.Surjective cls := by
    rintro ⟨q, hq⟩
    obtain ⟨w, rfl⟩ := Quot.exists_rep q
    by_cases hw : M.SameEdge x w
    · rcases (M.sameEdge_iff hM).mp hw with hw' | hw' | hw' | hw'
      · refine ⟨e.symm ⟨y₀, hy0R⟩, Subtype.ext ?_⟩
        rw [hcls_ne _ (by simp only [e, Equiv.apply_symm_apply]; exact fun h => hnf ((M.sameFace_t1 x).trans h.symm))]
        simp only [e, Equiv.apply_symm_apply]; rw [hw']; exact (M.sameFace_t1 x).symm
      · refine ⟨e.symm ⟨y₀, hy0R⟩, Subtype.ext ?_⟩
        rw [hcls_ne _ (by simp only [e, Equiv.apply_symm_apply]; exact fun h => hnf ((M.sameFace_t1 x).trans h.symm))]
        simp only [e, Equiv.apply_symm_apply]; rw [hw']; exact (M.sameFace_t1 x).symm.trans (M.sameFace_t0 x)
      · rw [hw'] at hq; exact absurd rfl hq
      · rw [hw'] at hq; exact absurd (M.sameFace_t0 (M.t2 x)).symm hq
    · exact ⟨e.symm ⟨w, hw⟩, Subtype.ext (by
        rw [hcls_ne _ (by simp only [e, Equiv.apply_symm_apply]; exact fun h => hq h.symm)]; simp [e])⟩
  have hinv : ∀ a b, M'.fStep a b → cls a = cls b := by
    rintro a _ (rfl | rfl)
    · apply Subtype.ext
      by_cases hf : M.SameFace (M.t2 x) (e a).1
      · rw [hcls_f2 a hf, hcls_f2 (M'.t0 a) (by rw [deleteEdgeEquiv_t0]; exact hf.trans (M.sameFace_t0 _))]
      · rw [hcls_ne a hf, hcls_ne (M'.t0 a) (by
            rw [deleteEdgeEquiv_t0]; exact fun h => hf (h.trans (M.sameFace_t0 _).symm)),
          deleteEdgeEquiv_t0]; exact M.sameFace_t0 _
    · apply Subtype.ext
      have ht1_eq : (e (M'.t1 a)).1 = (M.delT1Aux x (e a)).1 := congrArg Subtype.val (deleteEdgeEquiv_t1 M x a)
      by_cases h0 : (e a).1 = y₀
      · have hne2 : ¬ M.SameFace (M.t2 x) (e a).1 := fun h => hnf ((M.sameFace_t1 x).trans ((h0 ▸ h).symm))
        have h2' : M.SameFace (M.t2 x) (e (M'.t1 a)).1 := by
          rw [ht1_eq, show e a = ⟨y₀, hy0R⟩ from Subtype.ext h0, hy0_t1]; exact M.sameFace_t1 (M.t2 x)
        rw [hcls_ne a hne2, hcls_f2 (M'.t1 a) h2', h0]; exact (M.sameFace_t1 x).symm
      · by_cases h1 : (e a).1 = y₁
        · have hne2 : ¬ M.SameFace (M.t2 x) (e a).1 := fun h =>
            hnf ((M.sameFace_t0 x).trans ((M.sameFace_t1 _).trans ((h1 ▸ h).symm)))
          have h2' : M.SameFace (M.t2 x) (e (M'.t1 a)).1 := by
            rw [ht1_eq, show e a = ⟨y₁, hy1R⟩ from Subtype.ext h1, hy1_t1]
            exact (M.sameFace_t0 (M.t2 x)).trans (M.sameFace_t1 _)
          rw [hcls_ne a hne2, hcls_f2 (M'.t1 a) h2', h1]
          exact (M.sameFace_t1 (M.t0 x)).symm.trans (M.sameFace_t0 x).symm
        · by_cases h2 : (e a).1 = y₂
          · have h2a : M.SameFace (M.t2 x) (e a).1 := h2 ▸ M.sameFace_t1 (M.t2 x)
            have hne2' : ¬ M.SameFace (M.t2 x) (e (M'.t1 a)).1 := by
              rw [ht1_eq, show e a = ⟨y₂, hy2R⟩ from Subtype.ext h2, hy2_t1]
              exact fun h => hnf ((M.sameFace_t1 x).trans h.symm)
            rw [hcls_f2 a h2a, hcls_ne (M'.t1 a) hne2', ht1_eq,
              show e a = ⟨y₂, hy2R⟩ from Subtype.ext h2, hy2_t1]
            exact M.sameFace_t1 x
          · by_cases h3 : (e a).1 = y₃
            · have h2a : M.SameFace (M.t2 x) (e a).1 :=
                h3 ▸ (M.sameFace_t0 (M.t2 x)).trans (M.sameFace_t1 _)
              have hne2' : ¬ M.SameFace (M.t2 x) (e (M'.t1 a)).1 := by
                rw [ht1_eq, show e a = ⟨y₃, hy3R⟩ from Subtype.ext h3, hy3_t1]
                exact fun h => hnf ((M.sameFace_t0 x).trans ((M.sameFace_t1 _).trans h.symm))
              rw [hcls_f2 a h2a, hcls_ne (M'.t1 a) hne2', ht1_eq,
                show e a = ⟨y₃, hy3R⟩ from Subtype.ext h3, hy3_t1]
              exact (M.sameFace_t0 x).trans (M.sameFace_t1 _)
            · have hEq : (e (M'.t1 a)).1 = M.t1 (e a).1 := ht1_eq.trans (hdel_other (e a) h0 h1 h2 h3)
              by_cases hf : M.SameFace (M.t2 x) (e a).1
              · rw [hcls_f2 a hf, hcls_f2 (M'.t1 a) (hEq ▸ hf.trans (M.sameFace_t1 _))]
              · rw [hcls_ne a hf, hcls_ne (M'.t1 a) (by rw [hEq]; exact fun h => hf (h.trans (M.sameFace_t1 _).symm)),
                  hEq]; exact M.sameFace_t1 _
  have hconn : ∀ a b, cls a = cls b → Relation.EqvGen M'.fStep a b := by
    intro a b hab
    have hto_y0 : ∀ z : Fin M'.F, (cls z).1 = f0 → Relation.EqvGen M'.fStep z (e.symm ⟨y₀, hy0R⟩) := by
      intro z hz
      by_cases hf : M.SameFace (M.t2 x) (e z).1
      · exact Relation.EqvGen.trans _ (e.symm ⟨y₂, hy2R⟩) _
          (by simpa using hf2_to_y2 (e z) hf) hy0_y2_fStep.symm
      · rw [hcls_ne z hf] at hz
        simpa using hf0_to_y0 (e z) hz.symm
    by_cases h0 : (cls a).1 = f0
    · exact Relation.EqvGen.trans _ (e.symm ⟨y₀, hy0R⟩) _
        (hto_y0 a h0) (hto_y0 b ((congrArg Subtype.val hab).symm.trans h0)).symm
    · have hnf2a : ¬ M.SameFace (M.t2 x) (e a).1 := fun h => h0 (hcls_f2 a h)
      have hnf2b : ¬ M.SameFace (M.t2 x) (e b).1 := fun h => h0 ((congrArg Subtype.val hab).trans (hcls_f2 b h))
      have hsf : M.SameFace (e a).1 (e b).1 := by
        have := congrArg Subtype.val hab; rwa [hcls_ne a hnf2a, hcls_ne b hnf2b] at this
      have hnf0a : ¬ M.SameFace x (e a).1 := fun h => h0 (by rw [hcls_ne a hnf2a]; exact h.symm)
      have hwalk : ∀ u v : Fin M.F, Relation.EqvGen M.fStep u v →
          ¬ M.SameFace x u → ¬ M.SameFace (M.t2 x) u →
          ∀ (hu : ¬ M.SameEdge x u) (hv : ¬ M.SameEdge x v),
          Relation.EqvGen M'.fStep (e.symm ⟨u, hu⟩) (e.symm ⟨v, hv⟩) := by
        intro u v hw
        induction hw with
        | refl _ => intro _ _ _ _; exact Relation.EqvGen.refl _
        | symm c d hcd ih =>
          intro h1 h2 hd hc
          exact (ih (fun h => h1 (h.trans (Quot.eqvGen_sound hcd)))
            (fun h => h2 (h.trans (Quot.eqvGen_sound hcd))) hc hd).symm
        | trans c d g hcd _ ih1 ih2 =>
          intro h1 h2 hc hg
          have hd1 : ¬ M.SameFace x d := fun h => h1 (h.trans (Quot.eqvGen_sound hcd).symm)
          have hd2 : ¬ M.SameFace (M.t2 x) d := fun h => h2 (h.trans (Quot.eqvGen_sound hcd).symm)
          have hdR : ¬ M.SameEdge x d := by
            intro hs; rcases (M.sameEdge_iff hM).mp hs with hd' | hd' | hd' | hd'
            · rw [hd'] at hd1; exact hd1 (M.sameFace_refl x)
            · rw [hd'] at hd1; exact hd1 (M.sameFace_t0 x)
            · rw [hd'] at hd2; exact hd2 (M.sameFace_refl _)
            · rw [hd'] at hd2; exact hd2 (M.sameFace_t0 _)
          exact Relation.EqvGen.trans _ _ _ (ih1 h1 h2 hc hdR) (ih2 hd1 hd2 hdR hg)
        | rel c d hcd =>
          intro h1 h2 hc hd
          rcases hcd with rfl | rfl
          · have hEq : M'.t0 (e.symm ⟨c, hc⟩) = e.symm ⟨M.t0 c, hd⟩ := by
              apply e.injective; apply Subtype.ext; rw [deleteEdgeEquiv_t0]; simp [e]
            exact Relation.EqvGen.rel _ _ (Or.inl hEq.symm)
          · have hc0 : c ≠ y₀ := fun h => h1 (h ▸ M.sameFace_t1 x)
            have hc1 : c ≠ y₁ := fun h => h1 ((M.sameFace_t0 x).trans (h ▸ M.sameFace_t1 _))
            have hc2 : c ≠ y₂ := fun h => h2 (h ▸ M.sameFace_t1 (M.t2 x))
            have hc3 : c ≠ y₃ := fun h => h2 ((M.sameFace_t0 (M.t2 x)).trans (h ▸ M.sameFace_t1 _))
            have hEq : M'.t1 (e.symm ⟨c, hc⟩) = e.symm ⟨M.t1 c, hd⟩ := by
              apply e.injective; apply Subtype.ext
              rw [deleteEdgeEquiv_t1]; simp only [e, Equiv.apply_symm_apply]
              exact hdel_other ⟨c, hc⟩ hc0 hc1 hc2 hc3
            exact Relation.EqvGen.rel _ _ (Or.inr hEq.symm)
      simpa [e] using hwalk (e a).1 (e b).1 (sameFace_iff_eqvGen.mp hsf) hnf0a hnf2a (e a).2 (e b).2
  have hsameFace : ∀ a b : Fin M'.F,
      M'.SameFace a b ↔
        M.SameFace (e a).1 (e b).1 ∨
        (M.SameFace x (e a).1 ∧ M.SameFace (M.t2 x) (e b).1) ∨
        (M.SameFace (M.t2 x) (e a).1 ∧ M.SameFace x (e b).1) := by
    intro a b
    have hiff : M'.SameFace a b ↔ cls a = cls b :=
      ⟨fun h => eqvGen_cls_eq cls hinv (sameFace_iff_eqvGen.mp h),
       fun h => Quot.eqvGen_sound (hconn a b h)⟩
    rw [hiff, Subtype.ext_iff]
    by_cases ha : M.SameFace (M.t2 x) (e a).1 <;> by_cases hb : M.SameFace (M.t2 x) (e b).1
    · rw [hcls_f2 a ha, hcls_f2 b hb]
      exact ⟨fun _ => Or.inl (ha.symm.trans hb), fun _ => rfl⟩
    · rw [hcls_f2 a ha, hcls_ne b hb]
      constructor
      · intro h; exact Or.inr (Or.inr ⟨ha, h⟩)
      · rintro (h | ⟨_, h2⟩ | ⟨_, h2⟩)
        · exact absurd (ha.trans h) hb
        · exact absurd h2 hb
        · exact h2
    · rw [hcls_ne a ha, hcls_f2 b hb]
      constructor
      · intro h; exact Or.inr (Or.inl ⟨h.symm, hb⟩)
      · rintro (h | ⟨h1, _⟩ | ⟨h1, _⟩)
        · exact absurd (hb.trans h.symm) ha
        · exact h1.symm
        · exact absurd h1 ha
    · rw [hcls_ne a ha, hcls_ne b hb]
      constructor
      · intro h; exact Or.inl h
      · rintro (h | ⟨_, h2⟩ | ⟨h1, _⟩)
        · exact h
        · exact absurd h2 hb
        · exact absurd h1 ha
  have hF' : Nat.card (Quot M'.fStep) + 1 = Nat.card (Quot M.fStep) := by
    rw [card_quot_eq_of_cls cls hsurj hinv hconn, ← card_option_eq { q : Quot M.fStep // q ≠ f2 }]
    exact Nat.card_congr (Equiv.optionSubtypeNe f2)
  have hV' := card_vStep_deleteEdge_of_not_pendant hM x hE2 hnp0 hnp1
  have hE' := card_eStep_deleteEdge hM x hE2
  have hχ' : M'.eulerChar = M.eulerChar := by dsimp only [M'] at hF' ⊢; unfold eulerChar; omega
  -- 5. Orientability `M'.IsOrientable ↔ M.IsOrientable`.
  have horient : M'.IsOrientable ↔ M.IsOrientable := by
    refine ⟨?_, isOrientable_deleteEdge_of_isOrientable hM x⟩
    rintro ⟨c', hc'⟩
    have hne_not : ∀ a b : Bool, a ≠ b → a = !b := by decide
    have hcy02 : c' (e.symm ⟨y₂, hy2R⟩) ≠ c' (e.symm ⟨y₀, hy0R⟩) := by
      have h := (hc' (e.symm ⟨y₀, hy0R⟩)).2.1; rwa [hy0_y2_t1] at h
    have hcy13 : c' (e.symm ⟨y₃, hy3R⟩) ≠ c' (e.symm ⟨y₁, hy1R⟩) := by
      have h := (hc' (e.symm ⟨y₁, hy1R⟩)).2.1; rwa [hy1_y3_t1] at h
    have hcy01 : c' (e.symm ⟨y₀, hy0R⟩) ≠ c' (e.symm ⟨y₁, hy1R⟩) := by
      let L := M.faceLength x
      have hL_pos : 0 < L := hM.faceLength_pos x
      have hL_ge2 : 2 ≤ L := by
        by_contra hlt; have hL1 : L = 1 := by omega
        have hper : M.faceStep^[1] x = x := by rw [← hL1]; exact M.faceStep_iterate_faceLength x
        rw [Function.iterate_one] at hper
        exact hnm0 (hM.t1_injective (by rw [hM.t1_t1]; exact hper.symm))
      have hf_same : ∀ j, M.SameFace x (M.faceStep^[j] x) := fun j => M.sameFace_faceStep_iterate x j
      have hm1 : ∀ j, 1 ≤ j → j < L → ¬ M.SameEdge x (M.faceStep^[j] x) := fun j hj1 hjL =>
        hnot_se_f0 _ (hf_same j)
          (fun h => by have := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hjL hL_pos).mp h; omega)
          (fun h => hM.not_sameFaceOrbit_t0 x ⟨j, h⟩)
      have hcol : ∀ j (hj1 : 1 ≤ j) (hjL : j < L),
          c' (e.symm ⟨M.faceStep^[j] x, hm1 j hj1 hjL⟩) = c' (e.symm ⟨y₁, hy1R⟩) := by
        intro j
        induction j with
        | zero => intro h; omega
        | succ j ih =>
          intro hj1 hjL
          by_cases hj0 : j = 0
          · subst hj0; rfl
          · have hj1' : 1 ≤ j := by omega
            have hm0 : ¬ M.SameEdge x (M.t0 (M.faceStep^[j] x)) :=
              hnot_se_f0 _ ((hf_same j).trans (M.sameFace_t0 _))
                (fun h => hM.not_sameFaceOrbit_t0 x ⟨j, hM.t0_injective (by rw [h, hM.t0_t0])⟩)
                (fun h => by
                  have := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (by omega : j < L) hL_pos).mp
                    (hM.t0_injective h)
                  omega)
            have hne0 : M.t0 (M.faceStep^[j] x) ≠ y₀ := fun h => by
              have hper : M.faceStep^[j + 1] x = x := by
                rw [Function.iterate_succ_apply']; change M.t1 (M.t0 _) = x; rw [h, hM.t1_t1]
              have := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hjL hL_pos).mp hper; omega
            have hne1 : M.t0 (M.faceStep^[j] x) ≠ y₁ := fun h => by
              have hper : M.faceStep^[j + 1] x = M.t0 x := by
                rw [Function.iterate_succ_apply']; change M.t1 (M.t0 _) = M.t0 x; rw [h, hM.t1_t1]
              exact hM.not_sameFaceOrbit_t0 x ⟨j + 1, hper⟩
            have hne2 : M.t0 (M.faceStep^[j] x) ≠ y₂ := fun h =>
              hnf (((hf_same j).trans (M.sameFace_t0 _)).trans (by rw [h]; exact (M.sameFace_t1 (M.t2 x)).symm))
            have hne3 : M.t0 (M.faceStep^[j] x) ≠ y₃ := fun h => by
              have h3 : M.SameFace (M.t0 (M.faceStep^[j] x)) (M.t0 (M.t2 x)) := by
                rw [h]; exact (M.sameFace_t1 (M.t0 (M.t2 x))).symm
              exact hnf (((hf_same j).trans (M.sameFace_t0 _)).trans (h3.trans (M.sameFace_t0 (M.t2 x)).symm))
            have ha := (hc' (e.symm ⟨M.faceStep^[j] x, hm1 j hj1' (by omega)⟩)).1
            have hEq0 : M'.t0 (e.symm ⟨M.faceStep^[j] x, hm1 j hj1' (by omega)⟩) =
                e.symm ⟨M.t0 (M.faceStep^[j] x), hm0⟩ := by
              apply e.injective; apply Subtype.ext; rw [deleteEdgeEquiv_t0]; simp [e]
            rw [hEq0] at ha
            have hb := (hc' (e.symm ⟨M.t0 (M.faceStep^[j] x), hm0⟩)).2.1
            have hEq1 : M'.t1 (e.symm ⟨M.t0 (M.faceStep^[j] x), hm0⟩) =
                e.symm ⟨M.faceStep^[j + 1] x, hm1 (j + 1) hj1 hjL⟩ := by
              apply e.injective; apply Subtype.ext
              rw [deleteEdgeEquiv_t1]; simp only [e, Equiv.apply_symm_apply]
              rw [hdel_other _ hne0 hne1 hne2 hne3, Function.iterate_succ_apply']; rfl
            rw [hEq1] at hb
            rw [bool_ne2 ha hb, ih hj1' (by omega)]
      have hend : M.t0 (M.faceStep^[L - 1] x) = y₀ := by
        have hL1 : L - 1 + 1 = L := by omega
        have hper : M.faceStep^[L - 1 + 1] x = x := by rw [hL1]; exact M.faceStep_iterate_faceLength x
        rw [Function.iterate_succ_apply'] at hper
        exact hM.t1_injective (by rw [hM.t1_t1]; exact hper)
      have hlast := hcol (L - 1) (by omega) (by omega)
      have hflip := (hc' (e.symm ⟨M.faceStep^[L - 1] x, hm1 (L - 1) (by omega) (by omega)⟩)).1
      have hEq0 : M'.t0 (e.symm ⟨M.faceStep^[L - 1] x, hm1 (L - 1) (by omega) (by omega)⟩) =
          e.symm ⟨y₀, hy0R⟩ := by
        apply e.injective; apply Subtype.ext; rw [deleteEdgeEquiv_t0]; simp only [e, Equiv.apply_symm_apply]; exact hend
      rw [hEq0, hlast] at hflip
      exact hflip
    let c0 := c' (e.symm ⟨y₀, hy0R⟩)
    have hcy1 : c' (e.symm ⟨y₁, hy1R⟩) = !c0 := hne_not _ _ hcy01.symm
    have hcy2 : c' (e.symm ⟨y₂, hy2R⟩) = !c0 := hne_not _ _ hcy02
    have hcy3 : c' (e.symm ⟨y₃, hy3R⟩) = c0 := bool_ne2 hcy01.symm hcy13
    let c : Fin M.F → Bool := fun w =>
      if hw : M.SameEdge x w then
        if w = x ∨ w = M.t0 (M.t2 x) then !c0 else c0
      else c' (e.symm ⟨w, hw⟩)
    have hc_R : ∀ p : M.EdgeCompl x, c p.1 = c' (e.symm p) := fun p => by simp only [c, p.2, ↓reduceDIte]
    have hcx : c x = !c0 := by simp only [c, M.sameEdge_refl x, ↓reduceDIte, true_or, ↓reduceIte]
    have hct0 : c (M.t0 x) = c0 := by
      simp only [c, M.sameEdge_t0 x, ↓reduceDIte, hM.t0_ne x,
        show M.t0 x ≠ M.t0 (M.t2 x) from fun h => hM.t2_ne x (hM.t0_injective h).symm, or_self, ↓reduceIte]
    have hct2 : c (M.t2 x) = c0 := by
      simp only [c, M.sameEdge_t2 x, ↓reduceDIte, hM.t2_ne x, (hM.t0_ne (M.t2 x)).symm, or_self, ↓reduceIte]
    have hct02 : c (M.t0 (M.t2 x)) = !c0 := by
      have hse02 : M.SameEdge x (M.t0 (M.t2 x)) := (M.sameEdge_t2 x).trans (M.sameEdge_t0 _)
      simp only [c, hse02, ↓reduceDIte, or_true, ↓reduceIte]
    refine ⟨c, fun w => ?_⟩
    by_cases hw : M.SameEdge x w
    · rcases (M.sameEdge_iff hM).mp hw with hw' | hw' | hw' | hw'
      · rw [hw']; refine ⟨?_, ?_, ?_⟩
        · rw [hcx, hct0]; cases c0 <;> decide
        · rw [hcx, show M.t1 x = y₀ from rfl, hc_R ⟨y₀, hy0R⟩]; change c0 ≠ !c0; cases c0 <;> decide
        · rw [hct2, hcx]; cases c0 <;> decide
      · rw [hw']; refine ⟨?_, ?_, ?_⟩
        · rw [hM.t0_t0, hcx, hct0]; cases c0 <;> decide
        · rw [hct0, show M.t1 (M.t0 x) = y₁ from rfl, hc_R ⟨y₁, hy1R⟩, hcy1]; cases c0 <;> decide
        · rw [← hM.t0_t2, hct02, hct0]; cases c0 <;> decide
      · rw [hw']; refine ⟨?_, ?_, ?_⟩
        · rw [hct02, hct2]; cases c0 <;> decide
        · rw [hct2, show M.t1 (M.t2 x) = y₂ from rfl, hc_R ⟨y₂, hy2R⟩, hcy2]; cases c0 <;> decide
        · rw [hM.t2_t2, hcx, hct2]; cases c0 <;> decide
      · rw [hw']; refine ⟨?_, ?_, ?_⟩
        · rw [hM.t0_t0, hct2, hct02]; cases c0 <;> decide
        · rw [hct02, show M.t1 (M.t0 (M.t2 x)) = y₃ from rfl, hc_R ⟨y₃, hy3R⟩, hcy3]; cases c0 <;> decide
        · rw [show M.t2 (M.t0 (M.t2 x)) = M.t0 x from by rw [hM.t0_t2, hM.t2_t2], hct0, hct02]
          cases c0 <;> decide
    · refine ⟨?_, ?_, ?_⟩
      · have hw0 : ¬ M.SameEdge x (M.t0 w) := fun h => hw (h.trans (M.sameEdge_t0 w).symm)
        have h0 := (hc' (e.symm ⟨w, hw⟩)).1
        have hEq : M'.t0 (e.symm ⟨w, hw⟩) = e.symm ⟨M.t0 w, hw0⟩ := by
          apply e.injective; apply Subtype.ext; rw [deleteEdgeEquiv_t0]; simp [e]
        rw [hEq] at h0; rwa [hc_R ⟨w, hw⟩, hc_R ⟨M.t0 w, hw0⟩]
      · by_cases h0 : w = y₀
        · rw [h0, show M.t1 y₀ = x from hM.t1_t1 _, hcx, hc_R ⟨y₀, hy0R⟩]; change (!c0) ≠ c0; cases c0 <;> decide
        · by_cases h1 : w = y₁
          · rw [h1, show M.t1 y₁ = M.t0 x from hM.t1_t1 _, hct0, hc_R ⟨y₁, hy1R⟩, hcy1]; cases c0 <;> decide
          · by_cases h2 : w = y₂
            · rw [h2, show M.t1 y₂ = M.t2 x from hM.t1_t1 _, hct2, hc_R ⟨y₂, hy2R⟩, hcy2]; cases c0 <;> decide
            · by_cases h3 : w = y₃
              · rw [h3, show M.t1 y₃ = M.t0 (M.t2 x) from hM.t1_t1 _, hct02, hc_R ⟨y₃, hy3R⟩, hcy3]
                cases c0 <;> decide
              · have hw1 := ht1_other ⟨w, hw⟩ h0 h1 h2 h3
                have h1' := (hc' (e.symm ⟨w, hw⟩)).2.1
                have hEq : M'.t1 (e.symm ⟨w, hw⟩) = e.symm ⟨M.t1 w, hw1⟩ := by
                  apply e.injective; apply Subtype.ext
                  rw [deleteEdgeEquiv_t1]; simp only [e, Equiv.apply_symm_apply]
                  exact hdel_other ⟨w, hw⟩ h0 h1 h2 h3
                rw [hEq] at h1'; rwa [hc_R ⟨w, hw⟩, hc_R ⟨M.t1 w, hw1⟩]
      · have hw2 : ¬ M.SameEdge x (M.t2 w) := fun h => hw (h.trans (M.sameEdge_t2 w).symm)
        have h2 := (hc' (e.symm ⟨w, hw⟩)).2.2
        have hEq : M'.t2 (e.symm ⟨w, hw⟩) = e.symm ⟨M.t2 w, hw2⟩ := by
          apply e.injective; apply Subtype.ext; rw [deleteEdgeEquiv_t2]; simp [e]
        rw [hEq] at h2; rwa [hc_R ⟨w, hw⟩, hc_R ⟨M.t2 w, hw2⟩]
  exact ⟨hM'_closed, hsameFace, hF', hχ', horient⟩

public section

/-- Deleting an edge with two distinct faces on its two sides (`¬ M.SameFace x (M.t2 x)`) in a
closed map with at least 2 edges yields a closed map with `V' = V`, `E' = E - 1`, `F' = F - 1`
(merging the two faces), `χ' = χ`, and the same orientability. -/
theorem deleteEdge_of_not_sameFace {M : Map} (hM : M.IsClosed) (x : Fin M.F)
    (hE2 : 2 ≤ Nat.card (Quot M.eStep)) (hnf : ¬ M.SameFace x (M.t2 x)) :
    (M.deleteEdge x).IsClosed ∧
    Nat.card (Quot (M.deleteEdge x).vStep) = Nat.card (Quot M.vStep) ∧
    (∀ a b : Fin (M.deleteEdge x).F,
      (M.deleteEdge x).SameFace a b ↔
        M.SameFace (M.deleteEdgeEquiv x a).1 (M.deleteEdgeEquiv x b).1 ∨
        (M.SameFace x (M.deleteEdgeEquiv x a).1 ∧ M.SameFace (M.t2 x) (M.deleteEdgeEquiv x b).1) ∨
        (M.SameFace (M.t2 x) (M.deleteEdgeEquiv x a).1 ∧ M.SameFace x (M.deleteEdgeEquiv x b).1)) ∧
    Nat.card (Quot (M.deleteEdge x).fStep) + 1 = Nat.card (Quot M.fStep) ∧
    (M.deleteEdge x).eulerChar = M.eulerChar ∧
    ((M.deleteEdge x).IsOrientable ↔ M.IsOrientable) := by
  have hnp0 : M.t1 x ≠ M.t2 x := fun h => hnf (h ▸ M.sameFace_t1 x)
  have hnp1 : M.t1 (M.t0 x) ≠ M.t0 (M.t2 x) := fun h =>
    hnf ((M.sameFace_t0 x).trans ((h ▸ M.sameFace_t1 (M.t0 x)).trans (M.sameFace_t0 (M.t2 x)).symm))
  have hV := card_vStep_deleteEdge_of_not_pendant hM x hE2 hnp0 hnp1
  by_cases h1 : M.t1 x = M.t0 x
  · obtain ⟨hc, hsf, hF, hχ, ho⟩ := deleteEdge_monogon_core hM x hE2 hnf h1
    exact ⟨hc, hV, hsf, hF, hχ, ho⟩
  · by_cases h2 : M.t1 (M.t2 x) = M.t0 (M.t2 x)
    · have hnf' : ¬ M.SameFace (M.t2 x) (M.t2 (M.t2 x)) := by rw [hM.t2_t2]; exact fun h => hnf h.symm
      obtain ⟨hc, hsf, hF, hχ, ho⟩ := deleteEdge_monogon_core hM (M.t2 x) hE2 hnf' h2
      let iso := deleteEdgeIsoOfSameEdge (M.sameEdge_t2 x)
      refine ⟨iso.isClosed_iff.mpr hc, hV, ?_, ?_, ?_, iso.isOrientable_iff.trans ho⟩
      · intro a b
        rw [iso.sameFace_iff, hsf, deleteEdgeIsoOfSameEdge_coe, deleteEdgeIsoOfSameEdge_coe, hM.t2_t2]
        tauto
      · have hf : Nat.card (Quot (M.deleteEdge x).fStep) = Nat.card (Quot (M.deleteEdge (M.t2 x)).fStep) :=
          card_quot_eq_of_cls (fun z => Quot.mk _ (iso.equiv z))
            (fun q => by induction q using Quot.ind with | _ y => exact ⟨iso.equiv.symm y, by simp⟩)
            (fun _ _ h => Quot.sound (iso.map_fStep h))
            (fun _ _ h => sameFace_iff_eqvGen.mp (iso.sameFace_iff.mpr h))
        omega
      · rw [iso.eulerChar_eq, hχ]
    · obtain ⟨hc, hsf, hF, hχ, ho⟩ := deleteEdge_twoFaces_nonMono hM x hE2 hnf h1 h2
      exact ⟨hc, hV, hsf, hF, hχ, ho⟩

end

/-! ## Cases 3 and 4: Deleting a non-pendant edge with the same face on both sides -/

public section

/-- If `x` and `M.t2 x` lie in the same `faceStep`-orbit, then `M` is not orientable (since
`faceStep = τ₁ ∘ τ₀` preserves any 2-coloring while `τ₂` flips it). -/
theorem not_isOrientable_of_sameFaceOrbit_t2 {M : Map} {x : Fin M.F}
    (h : M.SameFaceOrbit x (M.t2 x)) : ¬ M.IsOrientable := by
  rintro ⟨c, hc⟩
  obtain ⟨k, hk⟩ := h
  have hconst : ∀ j, c (M.faceStep^[j] x) = c x := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact (bool_ne2 (hc _).1 (hc _).2.1).trans ih
  have := hconst k
  rw [hk] at this
  exact (hc x).2.2 this

/-- Deleting a non-pendant edge whose two sides lie in the same face, untwisted
(`M.SameFaceOrbit (M.t0 x) (M.t2 x)`), assuming the resulting map is connected: `M.deleteEdge x`
is closed, splits that face into two (`F' = F + 1`), keeps `V' = V`, drops `E' = E - 1`, and
increases the Euler characteristic by `2` (`χ' = χ + 2`). -/
theorem deleteEdge_of_sameFaceOrbit_t0 {M : Map} (hM : M.IsClosed) (x : Fin M.F)
    (hE2 : 2 ≤ Nat.card (Quot M.eStep))
    (hnp0 : M.t1 x ≠ M.t2 x) (hnp1 : M.t1 (M.t0 x) ≠ M.t0 (M.t2 x))
    (horb : M.SameFaceOrbit (M.t0 x) (M.t2 x))
    (hconn : ∀ a b, Relation.EqvGen (M.deleteEdge x).step a b) :
    (M.deleteEdge x).IsClosed ∧
    Nat.card (Quot (M.deleteEdge x).vStep) = Nat.card (Quot M.vStep) ∧
    Nat.card (Quot (M.deleteEdge x).fStep) = Nat.card (Quot M.fStep) + 1 ∧
    (M.deleteEdge x).eulerChar = M.eulerChar + 2 := by
  classical
  let M' := M.deleteEdge x
  let e := M.deleteEdgeEquiv x
  have hM'_closed : M'.IsClosed := (deleteEdge_isClosed_iff_connected hM x hE2).mpr hconn
  have hV' := card_vStep_deleteEdge_of_not_pendant hM x hE2 hnp0 hnp1
  have hE' := card_eStep_deleteEdge hM x hE2
  -- First, `M.t0 (M.t2 x)` lies in the `faceStep`-orbit of `x` at some `0 < k < L`.
  have horb02 : M.SameFaceOrbit x (M.t0 (M.t2 x)) := hM.sameFaceOrbit_t0_iff.mp horb
  let L := M.faceLength x
  have hLpos : 0 < L := hM.faceLength_pos x
  obtain ⟨k, hkL, hk_eq⟩ := hM.exists_lt_faceLength_of_sameFaceOrbit horb02
  have hk_pos : 0 < k := Nat.pos_of_ne_zero fun h0 => by
    rw [h0] at hk_eq; exact hM.t0_t2_ne x hk_eq.symm
  -- Check that `y₀, y₁, y₂, y₃` are all in `EdgeCompl x`.
  let y₀ := M.t1 x
  let y₁ := M.t1 (M.t0 x)
  let y₂ := M.t1 (M.t2 x)
  let y₃ := M.t1 (M.t0 (M.t2 x))
  have hnot_orb_t2 : ¬ M.SameFaceOrbit x (M.t2 x) := fun h =>
    hM.sameFaceOrbit_disjoint_t0 x (M.t2 x) ⟨h, horb⟩
  have hnm0 : M.t1 x ≠ M.t0 x := fun h => by
    have : M.t2 x = x ∨ M.t2 x = M.t0 x :=
      sameVertex_of_t1_eq_t2 (M := M.dual) (dual_isClosed_iff.mpr hM) h
        (dual_sameVertex_iff.mpr (IsClosed.sameFace_of_sameFaceOrbit horb02 |>.trans (M.sameFace_t0 _).symm))
    rcases this with h' | h'
    · exact hM.t2_ne x h'
    · exact hM.t2_ne_t0 x h'
  have hnm2 : M.t1 (M.t2 x) ≠ M.t0 (M.t2 x) := fun h => by
    have hsf : M.SameFace (M.t2 x) x := (IsClosed.sameFace_of_sameFaceOrbit horb02 |>.trans (M.sameFace_t0 _).symm).symm
    have : x = M.t2 x ∨ x = M.t0 (M.t2 x) :=
      sameVertex_of_t1_eq_t2 (M := M.dual) (dual_isClosed_iff.mpr hM) h (dual_sameVertex_iff.mpr hsf)
    rcases this with h' | h'
    · exact hM.t2_ne x h'.symm
    · exact hM.t0_t2_ne x h'.symm
  have hntw1 : M.t1 x ≠ M.t0 (M.t2 x) := fun h => by
    have : M.faceStep (M.t2 x) = x := by unfold faceStep; rw [← h, hM.t1_t1]
    exact hnot_orb_t2 (hM.sameFaceOrbit_symm ⟨1, this⟩)
  have hntw2 : M.t1 (M.t0 x) ≠ M.t2 x := fun h => hnot_orb_t2 ⟨1, h⟩
  have hy0R : ¬ M.SameEdge x y₀ := by
    intro h; rcases (M.sameEdge_iff hM).mp h with h1 | h1 | h1 | h1
    · exact hM.t1_ne x h1
    · exact hnm0 h1
    · exact hnp0 h1
    · exact hntw1 h1
  have hy1R : ¬ M.SameEdge x y₁ := by
    intro h; rcases (M.sameEdge_iff hM).mp h with h1 | h1 | h1 | h1
    · exact hnm0 (hM.t1_injective (by rw [hM.t1_t1]; exact h1.symm))
    · exact hM.t1_ne (M.t0 x) h1
    · exact hntw2 h1
    · exact hnp1 h1
  have hy2R : ¬ M.SameEdge x y₂ := by
    intro h; rcases (M.sameEdge_iff hM).mp h with h1 | h1 | h1 | h1
    · exact hnp0 (hM.t1_injective (by rw [hM.t1_t1]; exact h1.symm))
    · exact hntw2 (hM.t1_injective (by rw [hM.t1_t1]; exact h1.symm))
    · exact hM.t1_ne (M.t2 x) h1
    · exact hnm2 h1
  have hy3R : ¬ M.SameEdge x y₃ := by
    intro h; rcases (M.sameEdge_iff hM).mp h with h1 | h1 | h1 | h1
    · exact hntw1 (hM.t1_injective (by rw [hM.t1_t1]; exact h1.symm))
    · exact hnp1 (hM.t1_injective (by rw [hM.t1_t1]; exact h1.symm))
    · exact hnm2 (hM.t1_injective (by rw [hM.t1_t1]; exact h1.symm))
    · exact hM.t1_ne (M.t0 (M.t2 x)) h1
  have hy0_t1 : (M.delT1Aux x ⟨y₀, hy0R⟩).1 = y₂ := by
    rw [delT1Aux_eq_step2 x ⟨y₀, hy0R⟩ (by rw [show M.t1 y₀ = x from hM.t1_t1 x]; exact M.sameEdge_refl x)
      (by rw [show M.t1 y₀ = x from hM.t1_t1 x]; exact hy2R), show M.t1 y₀ = x from hM.t1_t1 x]
  have hy2_t1 : (M.delT1Aux x ⟨y₂, hy2R⟩).1 = y₀ := by
    rw [delT1Aux_eq_step2 x ⟨y₂, hy2R⟩ (by rw [show M.t1 y₂ = M.t2 x from hM.t1_t1 _]; exact M.sameEdge_t2 x)
      (by rw [show M.t1 y₂ = M.t2 x from hM.t1_t1 _, hM.t2_t2]; exact hy0R),
      show M.t1 y₂ = M.t2 x from hM.t1_t1 _, hM.t2_t2]
  have hy1_t1 : (M.delT1Aux x ⟨y₁, hy1R⟩).1 = y₃ := by
    rw [delT1Aux_eq_step2 x ⟨y₁, hy1R⟩ (by rw [show M.t1 y₁ = M.t0 x from hM.t1_t1 _]; exact M.sameEdge_t0 x)
      (by rw [show M.t1 y₁ = M.t0 x from hM.t1_t1 _, ← hM.t0_t2]; exact hy3R),
      show M.t1 y₁ = M.t0 x from hM.t1_t1 _, ← hM.t0_t2]
  have hy3_t1 : (M.delT1Aux x ⟨y₃, hy3R⟩).1 = y₁ := by
    rw [delT1Aux_eq_step2 x ⟨y₃, hy3R⟩
      (by rw [show M.t1 y₃ = M.t0 (M.t2 x) from hM.t1_t1 _]; exact (M.sameEdge_t2 x).trans (M.sameEdge_t0 _))
      (by rw [show M.t1 y₃ = M.t0 (M.t2 x) from hM.t1_t1 _, hM.t0_t2, hM.t2_t2]; exact hy1R),
      show M.t1 y₃ = M.t0 (M.t2 x) from hM.t1_t1 _, hM.t0_t2, hM.t2_t2]
  have ht1_other : ∀ p : M.EdgeCompl x, p.1 ≠ y₀ → p.1 ≠ y₁ → p.1 ≠ y₂ → p.1 ≠ y₃ → ¬ M.SameEdge x (M.t1 p.1) := by
    intro p h0 h1 h2 h3 hs
    rcases (M.sameEdge_iff hM).mp hs with h | h | h | h
    · exact h0 (hM.t1_injective (by rw [h, hM.t1_t1]))
    · exact h1 (hM.t1_injective (by rw [h, hM.t1_t1]))
    · exact h2 (hM.t1_injective (by rw [h, hM.t1_t1]))
    · exact h3 (hM.t1_injective (by rw [h, hM.t1_t1]))
  have hdel_other : ∀ p : M.EdgeCompl x, p.1 ≠ y₀ → p.1 ≠ y₁ → p.1 ≠ y₂ → p.1 ≠ y₃ → (M.delT1Aux x p).1 = M.t1 p.1 :=
    fun p h0 h1 h2 h3 => delT1Aux_eq_step1 x p (ht1_other p h0 h1 h2 h3)
  have hk_ge2 : 2 ≤ k := by
    by_contra hlt; have hk1 : k = 1 := by omega
    rw [hk1, Function.iterate_one] at hk_eq
    exact hy1R (by rw [show y₁ = M.faceStep x from rfl, hk_eq]; exact (M.sameEdge_t2 x).trans (M.sameEdge_t0 _))
  have hk_lt_L1 : k + 1 < L := by
    by_contra hge; have hk1 : k + 1 = L := by omega
    have h1 : M.faceStep (M.t0 (M.t2 x)) = x := by
      rw [← hk_eq, ← Function.iterate_succ_apply' M.faceStep k x, Nat.succ_eq_add_one, hk1]
      exact M.faceStep_iterate_faceLength x
    unfold faceStep at h1; rw [hM.t0_t0] at h1
    exact hy2R (by rw [show y₂ = M.t1 (M.t2 x) from rfl, h1]; exact M.sameEdge_refl x)
  -- Define the two arcs `inA1` (`1 ≤ j < k`) and `inA2` (`k < j < L`) of `f(x) ∩ R`.
  let inA1 (w : Fin M.F) : Prop :=
    ∃ j, 1 ≤ j ∧ j < k ∧ (w = M.faceStep^[j] x ∨ w = M.t0 (M.faceStep^[j] x))
  let inA2 (w : Fin M.F) : Prop :=
    ∃ j, k < j ∧ j < L ∧ (w = M.faceStep^[j] x ∨ w = M.t0 (M.faceStep^[j] x))
  have hiter_inj : ∀ i j, i < L → j < L → M.faceStep^[i] x = M.faceStep^[j] x → i = j :=
    fun i j hi hj h => (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hi hj).mp h
  have hiter_ne_t0 : ∀ i j, M.faceStep^[i] x ≠ M.t0 (M.faceStep^[j] x) := fun i j h => by
    have h2 : M.SameFaceOrbit (M.t0 x) (M.t0 (M.faceStep^[j] x)) :=
      hM.sameFaceOrbit_t0_iff.mpr (by rw [hM.t0_t0]; exact ⟨j, rfl⟩)
    exact hM.sameFaceOrbit_disjoint_t0 x _ ⟨⟨i, rfl⟩, h ▸ h2⟩
  have hA1_R : ∀ j, 1 ≤ j → j < k → ¬ M.SameEdge x (M.faceStep^[j] x) := fun j hj1 hjk hs => by
    rcases (M.sameEdge_iff hM).mp hs with h | h | h | h
    · have := hiter_inj j 0 (by omega) hLpos h; omega
    · exact hiter_ne_t0 j 0 h
    · exact hnot_orb_t2 ⟨j, h⟩
    · have := hiter_inj j k (by omega) hkL (h.trans hk_eq.symm); omega
  have hA2_R : ∀ j, k < j → j < L → ¬ M.SameEdge x (M.faceStep^[j] x) := fun j hjk hjL hs => by
    rcases (M.sameEdge_iff hM).mp hs with h | h | h | h
    · have := hiter_inj j 0 hjL hLpos h; omega
    · exact hiter_ne_t0 j 0 h
    · exact hnot_orb_t2 ⟨j, h⟩
    · have := hiter_inj j k hjL hkL (h.trans hk_eq.symm); omega
  have hy1_eq : M.faceStep^[1] x = y₁ := rfl
  have hy3_eq : M.t0 (M.faceStep^[k - 1] x) = y₃ := by
    have h1 : M.faceStep^[k - 1 + 1] x = M.t0 (M.t2 x) := by rw [show k - 1 + 1 = k by omega]; exact hk_eq
    rw [Function.iterate_succ_apply'] at h1
    exact hM.t1_injective (by rw [hM.t1_t1]; exact h1)
  have hy2_eq : M.faceStep^[k + 1] x = y₂ := by
    rw [Function.iterate_succ_apply', hk_eq]; unfold faceStep; rw [hM.t0_t0]
  have hy0_eq : M.t0 (M.faceStep^[L - 1] x) = y₀ := by
    have h1 : M.faceStep^[L - 1 + 1] x = x := by rw [show L - 1 + 1 = L by omega]; exact M.faceStep_iterate_faceLength x
    rw [Function.iterate_succ_apply'] at h1
    exact hM.t1_injective (by rw [hM.t1_t1]; exact h1)
  have hdisj : ∀ w, ¬ (inA1 w ∧ inA2 w) := by
    rintro w ⟨⟨j₁, _, hj₁k, h1 | h1⟩, ⟨j₂, hj₂k, hj₂L, h2 | h2⟩⟩
    · have := hiter_inj j₁ j₂ (by omega) hj₂L (h1.symm.trans h2); omega
    · exact hiter_ne_t0 j₁ j₂ (h1.symm.trans h2)
    · exact hiter_ne_t0 j₂ j₁ (h2.symm.trans h1)
    · have := hiter_inj j₁ j₂ (by omega) hj₂L (hM.t0_injective (h1.symm.trans h2)); omega
  have hcover : ∀ p : M.EdgeCompl x, M.SameFace x p.1 → inA1 p.1 ∨ inA2 p.1 := by
    intro p hp
    rcases hM.sameFace_iff_orbits.mp hp with ho | ho
    · obtain ⟨j, hjL, hj_eq⟩ := hM.exists_lt_faceLength_of_sameFaceOrbit ho
      have hj0 : j ≠ 0 := fun h0 => p.2 (by rw [← hj_eq, h0]; exact M.sameEdge_refl x)
      have hjk : j ≠ k := fun h => p.2 (by rw [← hj_eq, h, hk_eq]; exact (M.sameEdge_t2 x).trans (M.sameEdge_t0 _))
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · exact Or.inl ⟨j, by omega, hlt, Or.inl hj_eq.symm⟩
      · exact Or.inr ⟨j, hgt, hjL, Or.inl hj_eq.symm⟩
    · have ho' := hM.sameFaceOrbit_t0_iff.mp ho
      obtain ⟨j, hjL, hj_eq⟩ := hM.exists_lt_faceLength_of_sameFaceOrbit ho'
      have hp_eq : p.1 = M.t0 (M.faceStep^[j] x) := by rw [hj_eq, hM.t0_t0]
      have hj0 : j ≠ 0 := fun h0 => p.2 (by rw [hp_eq, h0]; exact M.sameEdge_t0 x)
      have hjk : j ≠ k := fun h => p.2 (by rw [hp_eq, h, hk_eq, hM.t0_t0]; exact M.sameEdge_t2 x)
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · exact Or.inl ⟨j, by omega, hlt, Or.inr hp_eq⟩
      · exact Or.inr ⟨j, hgt, hjL, Or.inr hp_eq⟩
  -- `inA1` is invariant under `M'.fStep`!
  have hA1_t1 : ∀ p : M.EdgeCompl x, inA1 p.1 → inA1 (M.delT1Aux x p).1 := by
    rintro p ⟨j, hj1, hjk, h | h⟩
    · by_cases hj_one : j = 1
      · have hp1 : p = ⟨y₁, hy1R⟩ := Subtype.ext (by rw [h, hj_one]; rfl)
        rw [hp1, hy1_t1]
        exact ⟨k - 1, by omega, by omega, Or.inr hy3_eq.symm⟩
      · have hne0 : p.1 ≠ y₀ := fun heq => hiter_ne_t0 j (L - 1) (h.symm.trans (heq.trans hy0_eq.symm))
        have hne1 : p.1 ≠ y₁ := fun heq => by
          have := hiter_inj j 1 (by omega) (by omega) (h.symm.trans heq); omega
        have hne2 : p.1 ≠ y₂ := fun heq => by
          have := hiter_inj j (k + 1) (by omega) hk_lt_L1 (h.symm.trans (heq.trans hy2_eq.symm)); omega
        have hne3 : p.1 ≠ y₃ := fun heq => hiter_ne_t0 j (k - 1) (h.symm.trans (heq.trans hy3_eq.symm))
        rw [hdel_other p hne0 hne1 hne2 hne3, h]
        have hprev : M.t1 (M.faceStep^[j] x) = M.t0 (M.faceStep^[j - 1] x) := by
          have : M.faceStep^[j - 1 + 1] x = M.faceStep^[j] x := by rw [Nat.sub_add_cancel hj1]
          rw [← this, Function.iterate_succ_apply']; exact hM.t1_t1 _
        rw [hprev]; exact ⟨j - 1, by omega, by omega, Or.inr rfl⟩
    · by_cases hjk1 : j = k - 1
      · have hp3 : p = ⟨y₃, hy3R⟩ := Subtype.ext (by rw [h, hjk1]; exact hy3_eq)
        rw [hp3, hy3_t1]
        exact ⟨1, by omega, by omega, Or.inl rfl⟩
      · have hne0 : p.1 ≠ y₀ := fun heq => by
          have := hiter_inj j (L - 1) (by omega) (by omega) (hM.t0_injective (h.symm.trans (heq.trans hy0_eq.symm))); omega
        have hne1 : p.1 ≠ y₁ := fun heq => hiter_ne_t0 1 j (heq.symm.trans h)
        have hne2 : p.1 ≠ y₂ := fun heq => hiter_ne_t0 (k + 1) j (hy2_eq.trans (heq.symm.trans h))
        have hne3 : p.1 ≠ y₃ := fun heq => by
          have := hiter_inj j (k - 1) (by omega) (by omega) (hM.t0_injective (h.symm.trans (heq.trans hy3_eq.symm))); omega
        rw [hdel_other p hne0 hne1 hne2 hne3, h]
        refine ⟨j + 1, by omega, by omega, Or.inl ?_⟩
        rw [Function.iterate_succ_apply']; rfl
  -- Every flag in `A1` is `M'.fStep`-connected to `y₁`, and every flag in `A2` is `M'.fStep`-connected to `y₂`!
  have hstep_arc : ∀ j, (1 ≤ j ∧ j + 1 < k) ∨ (k < j ∧ j + 1 < L) →
      ∀ (h1 : ¬ M.SameEdge x (M.faceStep^[j] x)) (h2 : ¬ M.SameEdge x (M.faceStep^[j + 1] x)),
      Relation.EqvGen M'.fStep (e.symm ⟨M.faceStep^[j] x, h1⟩) (e.symm ⟨M.faceStep^[j + 1] x, h2⟩) := by
    intro j hj h1 h2
    have hm0 : ¬ M.SameEdge x (M.t0 (M.faceStep^[j] x)) := fun hs => h1 (hs.trans (M.sameEdge_t0 _).symm)
    have hne0 : M.t0 (M.faceStep^[j] x) ≠ y₀ := fun heq => by
      have := hiter_inj j (L - 1) (by omega) (by omega) (hM.t0_injective (heq.trans hy0_eq.symm)); omega
    have hne1 : M.t0 (M.faceStep^[j] x) ≠ y₁ := fun heq => hiter_ne_t0 1 j heq.symm
    have hne2 : M.t0 (M.faceStep^[j] x) ≠ y₂ := fun heq => hiter_ne_t0 (k + 1) j (hy2_eq.trans heq.symm)
    have hne3 : M.t0 (M.faceStep^[j] x) ≠ y₃ := fun heq => by
      have := hiter_inj j (k - 1) (by omega) (by omega) (hM.t0_injective (heq.trans hy3_eq.symm)); omega
    have hEq0 : M'.t0 (e.symm ⟨M.faceStep^[j] x, h1⟩) = e.symm ⟨M.t0 (M.faceStep^[j] x), hm0⟩ := by
      apply e.injective; apply Subtype.ext; rw [deleteEdgeEquiv_t0]; simp [e]
    have hEq1 : M'.t1 (e.symm ⟨M.t0 (M.faceStep^[j] x), hm0⟩) = e.symm ⟨M.faceStep^[j + 1] x, h2⟩ := by
      apply e.injective; apply Subtype.ext
      rw [deleteEdgeEquiv_t1]; simp only [e, Equiv.apply_symm_apply]
      rw [hdel_other _ hne0 hne1 hne2 hne3, Function.iterate_succ_apply']; rfl
    exact Relation.EqvGen.trans _ (e.symm ⟨M.t0 (M.faceStep^[j] x), hm0⟩) _
      (Relation.EqvGen.rel _ _ (Or.inl hEq0.symm)) (Relation.EqvGen.rel _ _ (Or.inr hEq1.symm))
  have hA1_conn : ∀ j (hj1 : 1 ≤ j) (hjk : j < k),
      Relation.EqvGen M'.fStep (e.symm ⟨M.faceStep^[j] x, hA1_R j hj1 hjk⟩) (e.symm ⟨y₁, hy1R⟩) := by
    intro j
    induction j with
    | zero => intro h; omega
    | succ j ih =>
      intro hj1 hjk
      by_cases hj0 : j = 0
      · subst hj0; exact Relation.EqvGen.refl _
      · exact Relation.EqvGen.trans _ (e.symm ⟨M.faceStep^[j] x, hA1_R j (by omega) (by omega)⟩) _
          (hstep_arc j (Or.inl ⟨by omega, hjk⟩) (hA1_R j (by omega) (by omega)) (hA1_R (j + 1) hj1 hjk)).symm
          (ih (by omega) (by omega))
  have hA2_conn : ∀ j (hjk : k < j) (hjL : j < L),
      Relation.EqvGen M'.fStep (e.symm ⟨M.faceStep^[j] x, hA2_R j hjk hjL⟩) (e.symm ⟨y₂, hy2R⟩) := by
    intro j
    induction j with
    | zero => intro h; omega
    | succ j ih =>
      intro hjk hjL
      by_cases hjk0 : j = k
      · have hEq : (⟨M.faceStep^[j + 1] x, hA2_R (j + 1) hjk hjL⟩ : M.EdgeCompl x) = ⟨y₂, hy2R⟩ :=
          Subtype.ext (by dsimp only; rw [hjk0]; exact hy2_eq)
        rw [hEq]; exact Relation.EqvGen.refl _
      · exact Relation.EqvGen.trans _ (e.symm ⟨M.faceStep^[j] x, hA2_R j (by omega) (by omega)⟩) _
          (hstep_arc j (Or.inr ⟨by omega, hjL⟩) (hA2_R j (by omega) (by omega)) (hA2_R (j + 1) hjk hjL)).symm
          (ih (by omega) (by omega))
  -- Build classifier `cls : Fin M'.F → Option (Quot M.fStep)`:
  -- `none` for `inA1`, `some (Quot.mk M.fStep (e z).1)` otherwise!
  let cls : Fin M'.F → Option (Quot M.fStep) := fun z =>
    if inA1 (e z).1 then none else some (Quot.mk M.fStep (e z).1)
  have hsurj : Function.Surjective cls := by
    intro q
    cases q with
    | none =>
      refine ⟨e.symm ⟨y₁, hy1R⟩, ?_⟩
      have h1 : inA1 (e (e.symm ⟨y₁, hy1R⟩)).1 := by
        simp only [Equiv.apply_symm_apply]; exact ⟨1, le_refl _, by omega, Or.inl rfl⟩
      dsimp only [cls]; simp only [h1, ↓reduceIte]
    | some fq =>
      obtain ⟨w, rfl⟩ := Quot.exists_rep fq
      by_cases hfw : M.SameFace x w
      · refine ⟨e.symm ⟨y₂, hy2R⟩, ?_⟩
        have hnot1 : ¬ inA1 y₂ := fun h => hdisj y₂ ⟨h, ⟨k + 1, by omega, hk_lt_L1, Or.inl hy2_eq.symm⟩⟩
        dsimp only [cls]
        rw [Equiv.apply_symm_apply]
        simp only [hnot1, ↓reduceIte, Option.some.injEq]
        have hfx_t2 : M.SameFace x (M.t2 x) :=
          (IsClosed.sameFace_of_sameFaceOrbit horb02).trans (M.sameFace_t0 (M.t2 x)).symm
        exact ((M.sameFace_t1 (M.t2 x)).symm.trans hfx_t2.symm).trans hfw
      · have hwR : ¬ M.SameEdge x w := by
          intro hs
          rcases (M.sameEdge_iff hM).mp hs with hw' | hw' | hw' | hw'
          · rw [hw'] at hfw; exact hfw (M.sameFace_refl x)
          · rw [hw'] at hfw; exact hfw (M.sameFace_t0 x)
          · rw [hw'] at hfw; exact hfw ((IsClosed.sameFace_of_sameFaceOrbit horb02).trans (M.sameFace_t0 _).symm)
          · rw [hw'] at hfw; exact hfw (IsClosed.sameFace_of_sameFaceOrbit horb02)
        have hnot1 : ¬ inA1 w := by
          rintro ⟨j, _, _, rfl | rfl⟩
          · exact hfw (M.sameFace_faceStep_iterate x j)
          · exact hfw ((M.sameFace_faceStep_iterate x j).trans (M.sameFace_t0 _))
        refine ⟨e.symm ⟨w, hwR⟩, ?_⟩
        simp [cls, hnot1]
  have hinv : ∀ a b, M'.fStep a b → cls a = cls b := by
    rintro a _ (rfl | rfl)
    · have hiff : inA1 (e (M'.t0 a)).1 ↔ inA1 (e a).1 := by
        rw [deleteEdgeEquiv_t0]
        constructor <;> rintro ⟨j, hj1, hjk, h | h⟩
        · exact ⟨j, hj1, hjk, Or.inr (by rw [← h, hM.t0_t0])⟩
        · exact ⟨j, hj1, hjk, Or.inl (hM.t0_injective h)⟩
        · exact ⟨j, hj1, hjk, Or.inr (congrArg M.t0 h)⟩
        · exact ⟨j, hj1, hjk, Or.inl (by rw [h, hM.t0_t0])⟩
      by_cases h1 : inA1 (e a).1
      · simp [cls, h1, hiff.mpr h1]
      · have h1' : ¬ inA1 (e (M'.t0 a)).1 := fun h => h1 (hiff.mp h)
        simp only [cls, h1, h1', ↓reduceIte, Option.some.injEq]
        rw [deleteEdgeEquiv_t0]; exact M.sameFace_t0 _
    · have hiff : inA1 (e (M'.t1 a)).1 ↔ inA1 (e a).1 := by
        constructor
        · intro h
          have := hA1_t1 (e (M'.t1 a)) h
          rw [deleteEdgeEquiv_t1, delT1Aux_involutive hM x] at this
          exact this
        · intro h
          rw [show (e (M'.t1 a)).1 = (M.delT1Aux x (e a)).1 from congrArg Subtype.val (deleteEdgeEquiv_t1 M x a)]
          exact hA1_t1 (e a) h
      by_cases h1 : inA1 (e a).1
      · simp [cls, h1, hiff.mpr h1]
      · have h1' : ¬ inA1 (e (M'.t1 a)).1 := fun h => h1 (hiff.mp h)
        simp only [cls, h1, h1', ↓reduceIte, Option.some.injEq]
        -- Since `¬ inA1 (e a).1`, `e a` is neither `y₁` nor `y₃`.
        have hne1 : (e a).1 ≠ y₁ := fun heq => h1 ⟨1, le_refl _, by omega, Or.inl heq⟩
        have hne3 : (e a).1 ≠ y₃ := fun heq => h1 ⟨k - 1, by omega, by omega, Or.inr (heq.trans hy3_eq.symm)⟩
        rw [show (e (M'.t1 a)).1 = (M.delT1Aux x (e a)).1 from congrArg Subtype.val (deleteEdgeEquiv_t1 M x a)]
        by_cases h0 : (e a).1 = y₀
        · have hea : e a = ⟨y₀, hy0R⟩ := Subtype.ext h0
          rw [hea, hy0_t1]
          exact (M.sameFace_t1 x).symm.trans
            (((IsClosed.sameFace_of_sameFaceOrbit horb02).trans (M.sameFace_t0 _).symm).trans (M.sameFace_t1 _))
        · by_cases h2 : (e a).1 = y₂
          · have hea : e a = ⟨y₂, hy2R⟩ := Subtype.ext h2
            rw [hea, hy2_t1]
            exact (M.sameFace_t1 (M.t2 x)).symm.trans
              (((IsClosed.sameFace_of_sameFaceOrbit horb02).trans (M.sameFace_t0 _).symm).symm.trans (M.sameFace_t1 x))
          · rw [hdel_other (e a) h0 hne1 h2 hne3]; exact M.sameFace_t1 _
  have hconn_cls : ∀ a b, cls a = cls b → Relation.EqvGen M'.fStep a b := by
    intro a b hab
    have hA1_to_y1 : ∀ z : Fin M'.F, inA1 (e z).1 → Relation.EqvGen M'.fStep z (e.symm ⟨y₁, hy1R⟩) := by
      rintro z ⟨j, hj1, hjk, h | h⟩
      · have : z = e.symm ⟨M.faceStep^[j] x, hA1_R j hj1 hjk⟩ := e.injective (Subtype.ext (by simp [e, h]))
        rw [this]; exact hA1_conn j hj1 hjk
      · have hEq : M'.t0 z = e.symm ⟨M.faceStep^[j] x, hA1_R j hj1 hjk⟩ := by
          apply e.injective; apply Subtype.ext; rw [deleteEdgeEquiv_t0, h, hM.t0_t0]; simp [e]
        exact Relation.EqvGen.trans _ (M'.t0 z) _ (Relation.EqvGen.rel _ _ (Or.inl rfl))
          (hEq ▸ hA1_conn j hj1 hjk)
    have hA2_to_y2 : ∀ z : Fin M'.F, inA2 (e z).1 → Relation.EqvGen M'.fStep z (e.symm ⟨y₂, hy2R⟩) := by
      rintro z ⟨j, hjk, hjL, h | h⟩
      · have : z = e.symm ⟨M.faceStep^[j] x, hA2_R j hjk hjL⟩ := e.injective (Subtype.ext (by simp [e, h]))
        rw [this]; exact hA2_conn j hjk hjL
      · have hEq : M'.t0 z = e.symm ⟨M.faceStep^[j] x, hA2_R j hjk hjL⟩ := by
          apply e.injective; apply Subtype.ext; rw [deleteEdgeEquiv_t0, h, hM.t0_t0]; simp [e]
        exact Relation.EqvGen.trans _ (M'.t0 z) _ (Relation.EqvGen.rel _ _ (Or.inl rfl))
          (hEq ▸ hA2_conn j hjk hjL)
    by_cases ha : inA1 (e a).1
    · have hb : inA1 (e b).1 := by
        by_contra hnb
        simp [cls, ha, hnb] at hab
      exact Relation.EqvGen.trans _ (e.symm ⟨y₁, hy1R⟩) _ (hA1_to_y1 a ha) (hA1_to_y1 b hb).symm
    · have hb : ¬ inA1 (e b).1 := by
        intro hbb; simp [cls, ha, hbb] at hab
      have hsf : M.SameFace (e a).1 (e b).1 := by
        simp only [cls, ha, hb, ↓reduceIte, Option.some.injEq] at hab
        exact hab
      by_cases hfx : M.SameFace x (e a).1
      · have ha2 : inA2 (e a).1 := (hcover (e a) hfx).resolve_left ha
        have hb2 : inA2 (e b).1 := (hcover (e b) (hfx.trans hsf)).resolve_left hb
        exact Relation.EqvGen.trans _ (e.symm ⟨y₂, hy2R⟩) _ (hA2_to_y2 a ha2) (hA2_to_y2 b hb2).symm
      · have hwalk : ∀ u v : Fin M.F, Relation.EqvGen M.fStep u v →
            ¬ M.SameFace x u →
            ∀ (hu : ¬ M.SameEdge x u) (hv : ¬ M.SameEdge x v),
            Relation.EqvGen M'.fStep (e.symm ⟨u, hu⟩) (e.symm ⟨v, hv⟩) := by
          intro u v hw
          induction hw with
          | refl _ => intro _ _ _; exact Relation.EqvGen.refl _
          | symm c d hcd ih =>
            intro h1 hd hc
            exact (ih (fun h => h1 (h.trans (Quot.eqvGen_sound hcd))) hc hd).symm
          | trans c d g hcd _ ih1 ih2 =>
            intro h1 hc hg
            have hd1 : ¬ M.SameFace x d := fun h => h1 (h.trans (Quot.eqvGen_sound hcd).symm)
            have hdR : ¬ M.SameEdge x d := by
              intro hs; rcases (M.sameEdge_iff hM).mp hs with hd' | hd' | hd' | hd'
              · rw [hd'] at hd1; exact hd1 (M.sameFace_refl x)
              · rw [hd'] at hd1; exact hd1 (M.sameFace_t0 x)
              · rw [hd'] at hd1; exact hd1 ((IsClosed.sameFace_of_sameFaceOrbit horb02).trans (M.sameFace_t0 _).symm)
              · rw [hd'] at hd1; exact hd1 (IsClosed.sameFace_of_sameFaceOrbit horb02)
            exact Relation.EqvGen.trans _ _ _ (ih1 h1 hc hdR) (ih2 hd1 hdR hg)
          | rel c d hcd =>
            intro h1 hc hd
            rcases hcd with rfl | rfl
            · have hEq : M'.t0 (e.symm ⟨c, hc⟩) = e.symm ⟨M.t0 c, hd⟩ := by
                apply e.injective; apply Subtype.ext; rw [deleteEdgeEquiv_t0]; simp [e]
              exact Relation.EqvGen.rel _ _ (Or.inl hEq.symm)
            · have hfx_t2 : M.SameFace x (M.t2 x) :=
                IsClosed.sameFace_of_sameFaceOrbit horb02 |>.trans (M.sameFace_t0 _).symm
              have hc0 : c ≠ y₀ := fun h => h1 (h ▸ M.sameFace_t1 x)
              have hc1 : c ≠ y₁ := fun h => h1 ((M.sameFace_t0 x).trans (h ▸ M.sameFace_t1 _))
              have hc2 : c ≠ y₂ := fun h => h1 (hfx_t2.trans (h ▸ M.sameFace_t1 _))
              have hc3 : c ≠ y₃ := fun h => h1 (hfx_t2.trans ((M.sameFace_t0 _).trans (h ▸ M.sameFace_t1 _)))
              have hEq : M'.t1 (e.symm ⟨c, hc⟩) = e.symm ⟨M.t1 c, hd⟩ := by
                apply e.injective; apply Subtype.ext
                rw [deleteEdgeEquiv_t1]; simp only [e, Equiv.apply_symm_apply]
                exact hdel_other ⟨c, hc⟩ hc0 hc1 hc2 hc3
              exact Relation.EqvGen.rel _ _ (Or.inr hEq.symm)
        simpa [e] using hwalk (e a).1 (e b).1 (sameFace_iff_eqvGen.mp hsf) hfx (e a).2 (e b).2
  have hF' : Nat.card (Quot M'.fStep) = Nat.card (Quot M.fStep) + 1 := by
    rw [card_quot_eq_of_cls cls hsurj hinv hconn_cls, card_option_eq]
  have hχ' : M'.eulerChar = M.eulerChar + 2 := by dsimp only [M'] at hF' ⊢; unfold eulerChar; omega
  exact ⟨hM'_closed, hV', hF', hχ'⟩

/-- Deleting a non-pendant edge whose two sides lie in the same face, twisted
(`M.SameFaceOrbit x (M.t2 x)`), assuming the resulting map is connected: `M` is not orientable,
`M.deleteEdge x` is closed, preserves face count (`F' = F`), keeps `V' = V`, drops `E' = E - 1`,
and increases the Euler characteristic by `1` (`χ' = χ + 1`). -/
theorem deleteEdge_of_sameFaceOrbit {M : Map} (hM : M.IsClosed) (x : Fin M.F)
    (hE2 : 2 ≤ Nat.card (Quot M.eStep))
    (hnp0 : M.t1 x ≠ M.t2 x) (hnp1 : M.t1 (M.t0 x) ≠ M.t0 (M.t2 x))
    (horb : M.SameFaceOrbit x (M.t2 x))
    (hconn : ∀ a b, Relation.EqvGen (M.deleteEdge x).step a b) :
    (M.deleteEdge x).IsClosed ∧
    ¬ M.IsOrientable ∧
    Nat.card (Quot (M.deleteEdge x).vStep) = Nat.card (Quot M.vStep) ∧
    Nat.card (Quot (M.deleteEdge x).fStep) = Nat.card (Quot M.fStep) ∧
    (M.deleteEdge x).eulerChar = M.eulerChar + 1 := by
  classical
  let M' := M.deleteEdge x
  let e := M.deleteEdgeEquiv x
  have hM'_closed : M'.IsClosed := (deleteEdge_isClosed_iff_connected hM x hE2).mpr hconn
  have hno : ¬ M.IsOrientable := not_isOrientable_of_sameFaceOrbit_t2 horb
  have hV' := card_vStep_deleteEdge_of_not_pendant hM x hE2 hnp0 hnp1
  have hE' := card_eStep_deleteEdge hM x hE2
  let L := M.faceLength x
  have hLpos : 0 < L := hM.faceLength_pos x
  obtain ⟨k, hkL, hk_eq⟩ := hM.exists_lt_faceLength_of_sameFaceOrbit horb
  have hk_pos : 0 < k := Nat.pos_of_ne_zero fun h0 => by
    rw [h0] at hk_eq; exact hM.t2_ne x hk_eq.symm
  have hiter_inj : ∀ i j, i < L → j < L → M.faceStep^[i] x = M.faceStep^[j] x → i = j :=
    fun i j hi hj h => (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hi hj).mp h
  have hiter_ne_t0 : ∀ i j, M.faceStep^[i] x ≠ M.t0 (M.faceStep^[j] x) := fun i j h => by
    have h2 : M.SameFaceOrbit (M.t0 x) (M.t0 (M.faceStep^[j] x)) :=
      hM.sameFaceOrbit_t0_iff.mpr (by rw [hM.t0_t0]; exact ⟨j, rfl⟩)
    exact hM.sameFaceOrbit_disjoint_t0 x _ ⟨⟨i, rfl⟩, h ▸ h2⟩
  have hnot_orb_02 : ¬ M.SameFaceOrbit x (M.t0 (M.t2 x)) := fun h => by
    have h1 : M.SameFaceOrbit (M.t0 x) (M.t0 (M.t2 x)) :=
      hM.sameFaceOrbit_t0_iff.mpr (by rw [hM.t0_t0]; exact horb)
    exact hM.sameFaceOrbit_disjoint_t0 x _ ⟨h, h1⟩
  have hA_R : ∀ j, 0 < j → j < L → j ≠ k → ¬ M.SameEdge x (M.faceStep^[j] x) := fun j hj0 hjL hjk hs => by
    rcases (M.sameEdge_iff hM).mp hs with h | h | h | h
    · have := hiter_inj j 0 hjL hLpos h; omega
    · exact hiter_ne_t0 j 0 h
    · exact hjk (hiter_inj j k hjL hkL (h.trans hk_eq.symm))
    · exact hnot_orb_02 ⟨j, h⟩
  -- For `M.SameFace`, show every `delT1Aux` preserves `M.SameFace` and `f(x) ∩ R` is a single `M'.fStep`-class!
  have hfx_t2 : M.SameFace x (M.t2 x) := IsClosed.sameFace_of_sameFaceOrbit horb
  have hse_fx : ∀ w, M.SameEdge x w → M.SameFace x w := fun w hw => by
    rcases (M.sameEdge_iff hM).mp hw with hw' | hw' | hw' | hw'
    · rw [hw']; exact M.sameFace_refl x
    · rw [hw']; exact M.sameFace_t0 x
    · rw [hw']; exact hfx_t2
    · rw [hw']; exact hfx_t2.trans (M.sameFace_t0 _)
  have hdel_sameFace : ∀ p : M.EdgeCompl x, M.SameFace p.1 (M.delT1Aux x p).1 := by
    intro p
    rcases delT1Aux_cases hM x p with ⟨_, h⟩ | ⟨h1, _, h⟩ | ⟨h1, h2, _, h⟩
    · rw [h]; exact M.sameFace_t1 p.1
    · rw [h]
      exact (M.sameFace_t1 p.1).trans
        ((hse_fx _ h1).symm.trans ((hse_fx _ (h1.trans (M.sameEdge_t2 _))).trans (M.sameFace_t1 _)))
    · rw [h]
      exact (M.sameFace_t1 p.1).trans
        ((hse_fx _ h1).symm.trans ((hse_fx _ (h2.trans (M.sameEdge_t2 _))).trans (M.sameFace_t1 _)))
  -- Step along `M.faceStep` when `j` and `j + 1` are both in `R \ {0, k}`:
  have hstep_arc : ∀ j, (1 ≤ j ∧ j + 1 < k) ∨ (k < j ∧ j + 1 < L) →
      ∀ (h1 : ¬ M.SameEdge x (M.faceStep^[j] x)) (h2 : ¬ M.SameEdge x (M.faceStep^[j + 1] x)),
      Relation.EqvGen M'.fStep (e.symm ⟨M.faceStep^[j] x, h1⟩) (e.symm ⟨M.faceStep^[j + 1] x, h2⟩) := by
    intro j hj h1 h2
    have hm0 : ¬ M.SameEdge x (M.t0 (M.faceStep^[j] x)) := fun hs => h1 (hs.trans (M.sameEdge_t0 _).symm)
    have hEq0 : M'.t0 (e.symm ⟨M.faceStep^[j] x, h1⟩) = e.symm ⟨M.t0 (M.faceStep^[j] x), hm0⟩ := by
      apply e.injective; apply Subtype.ext; rw [deleteEdgeEquiv_t0]; simp [e]
    have hEq1 : M'.t1 (e.symm ⟨M.t0 (M.faceStep^[j] x), hm0⟩) = e.symm ⟨M.faceStep^[j + 1] x, h2⟩ := by
      apply e.injective; apply Subtype.ext
      rw [deleteEdgeEquiv_t1]; simp only [e, Equiv.apply_symm_apply]
      have ht1_eq : M.t1 (M.t0 (M.faceStep^[j] x)) = M.faceStep^[j + 1] x := by
        rw [Function.iterate_succ_apply']; rfl
      rw [delT1Aux_eq_step1 x _ (ht1_eq ▸ h2), ht1_eq]
    exact Relation.EqvGen.trans _ (e.symm ⟨M.t0 (M.faceStep^[j] x), hm0⟩) _
      (Relation.EqvGen.rel _ _ (Or.inl hEq0.symm)) (Relation.EqvGen.rel _ _ (Or.inr hEq1.symm))
  have hA1_conn : ∀ j (hj1 : 1 ≤ j) (hjk : j < k),
      Relation.EqvGen M'.fStep (e.symm ⟨M.faceStep^[j] x, hA_R j (by omega) (by omega) (by omega)⟩)
        (e.symm ⟨M.faceStep^[1] x, hA_R 1 (by omega) (by omega) (by omega)⟩) := by
    intro j
    induction j with
    | zero => intro h; omega
    | succ j ih =>
      intro hj1 hjk
      by_cases hj0 : j = 0
      · subst hj0; exact Relation.EqvGen.refl _
      · exact Relation.EqvGen.trans _
          (e.symm ⟨M.faceStep^[j] x, hA_R j (by omega) (by omega) (by omega)⟩) _
          (hstep_arc j (Or.inl ⟨by omega, hjk⟩) _ _).symm
          (ih (by omega) (by omega))
  have hA2_conn : ∀ j (hjk : k < j) (hjL : j < L),
      Relation.EqvGen M'.fStep (e.symm ⟨M.faceStep^[j] x, hA_R j (by omega) hjL (by omega)⟩)
        (e.symm ⟨M.faceStep^[k + 1] x, hA_R (k + 1) (by omega) (by omega) (by omega)⟩) := by
    intro j
    induction j with
    | zero => intro h; omega
    | succ j ih =>
      intro hjk hjL
      by_cases hjk0 : j = k
      · subst hjk0; exact Relation.EqvGen.refl _
      · exact Relation.EqvGen.trans _
          (e.symm ⟨M.faceStep^[j] x, hA_R j (by omega) (by omega) (by omega)⟩) _
          (hstep_arc j (Or.inr ⟨by omega, hjL⟩) _ _).symm
          (ih (by omega) (by omega))
  -- Also `L ≥ 3` because `2 ≤ E`, so at least one flag of `f(x)` is in `R`!
  have hL_ge3 : 3 ≤ L := by
    by_contra hlt
    have hL2 : L = 2 := by omega
    have hk1 : k = 1 := by omega
    have h1 : M.t1 (M.t0 x) = M.t2 x := by rw [← hk_eq, hk1, Function.iterate_one]; rfl
    have h2 : M.t1 (M.t0 (M.t2 x)) = x := by
      have : M.faceStep^[2] x = x := hL2 ▸ M.faceStep_iterate_faceLength x
      rw [Function.iterate_succ_apply', Function.iterate_one, show M.faceStep x = M.t2 x from h1] at this
      exact this
    have h1' : M.t1 (M.t2 x) = M.t0 x := by rw [← h1, hM.t1_t1]
    have h2' : M.t1 x = M.t0 (M.t2 x) := by conv_lhs => rw [← h2]; exact hM.t1_t1 _
    have hclosed : ∀ a b : Fin M.F, M.step a b → (M.SameEdge x a ↔ M.SameEdge x b) := by
      rintro a _ (rfl | rfl | rfl)
      · exact ⟨fun h => h.trans (M.sameEdge_t0 a), fun h => h.trans (M.sameEdge_t0 a).symm⟩
      · constructor
        · intro ha; rcases (M.sameEdge_iff hM).mp ha with ha' | ha' | ha' | ha'
          · rw [ha', h2']; exact (M.sameEdge_t2 x).trans (M.sameEdge_t0 _)
          · rw [ha', h1]; exact M.sameEdge_t2 x
          · rw [ha', h1']; exact M.sameEdge_t0 x
          · rw [ha', h2]; exact M.sameEdge_refl x
        · intro ha; rcases (M.sameEdge_iff hM).mp ha with h | h | h | h
          · rw [show a = M.t0 (M.t2 x) from hM.t1_injective (h.trans h2.symm)]
            exact (M.sameEdge_t2 x).trans (M.sameEdge_t0 _)
          · rw [show a = M.t2 x from hM.t1_injective (h.trans h1'.symm)]; exact M.sameEdge_t2 x
          · rw [show a = M.t0 x from hM.t1_injective (h.trans h1.symm)]; exact M.sameEdge_t0 x
          · rw [show a = x from hM.t1_injective (h.trans h2'.symm)]; exact M.sameEdge_refl x
      · exact ⟨fun h => h.trans (M.sameEdge_t2 a), fun h => h.trans (M.sameEdge_t2 a).symm⟩
    have hall : ∀ z : Fin M.F, M.SameEdge x z := fun z =>
      (eqvGen_cls_eq (fun u => decide (M.SameEdge x u)) (fun a b hab => by simp [hclosed a b hab])
        (hM.connected x z) |> fun h => by simpa [M.sameEdge_refl x] using h.symm)
    have hE1 : Nat.card (Quot M.eStep) = 1 :=
      card_quot_fin_eq (fun _ : Fin M.F => (⟨0, by omega⟩ : Fin 1))
        (fun k => ⟨x, Subsingleton.elim _ _⟩) (fun _ _ _ => rfl)
        (fun a b _ => sameEdge_iff_eqvGen.mp ((hall a).symm.trans (hall b)))
    omega
  -- Pick a base flag `r₀` in `f(x) ∩ R` and show EVERY flag in `f(x) ∩ R` reaches it in `M'.fStep`!
  have hfx_conn : ∀ a b : Fin M'.F, M.SameFace x (e a).1 → M.SameFace x (e b).1 →
      Relation.EqvGen M'.fStep a b := by
    -- Helper: reduce any `z` with `M.SameFace x (e z).1` to its `faceStep^[j] x` with `j ≠ 0, j ≠ k`.
    have hto_iter : ∀ z : Fin M'.F, M.SameFace x (e z).1 →
        ∃ j, ∃ (hj0 : 0 < j) (hjL : j < L) (hjk : j ≠ k),
          Relation.EqvGen M'.fStep z (e.symm ⟨M.faceStep^[j] x, hA_R j hj0 hjL hjk⟩) := by
      intro z hz
      rcases hM.sameFace_iff_orbits.mp hz with ho | ho
      · obtain ⟨j, hjL, hj_eq⟩ := hM.exists_lt_faceLength_of_sameFaceOrbit ho
        have hj0 : 0 < j := Nat.pos_of_ne_zero fun h0 => (e z).2 (by rw [← hj_eq, h0]; exact M.sameEdge_refl x)
        have hjk : j ≠ k := fun h => (e z).2 (by rw [← hj_eq, h, hk_eq]; exact M.sameEdge_t2 x)
        refine ⟨j, hj0, hjL, hjk, ?_⟩
        have : z = e.symm ⟨M.faceStep^[j] x, hA_R j hj0 hjL hjk⟩ :=
          e.injective (Subtype.ext (by simp [e, hj_eq]))
        rw [this]; exact Relation.EqvGen.refl _
      · have ho' := hM.sameFaceOrbit_t0_iff.mp ho
        obtain ⟨j, hjL, hj_eq⟩ := hM.exists_lt_faceLength_of_sameFaceOrbit ho'
        have hz_eq : (e z).1 = M.t0 (M.faceStep^[j] x) := by rw [hj_eq, hM.t0_t0]
        have hj0 : 0 < j := Nat.pos_of_ne_zero fun h0 => (e z).2 (by rw [hz_eq, h0]; exact M.sameEdge_t0 x)
        have hjk : j ≠ k := fun h =>
          (e z).2 (by rw [hz_eq, h, hk_eq]; exact (M.sameEdge_t2 x).trans (M.sameEdge_t0 _))
        refine ⟨j, hj0, hjL, hjk, ?_⟩
        have hEq : M'.t0 z = e.symm ⟨M.faceStep^[j] x, hA_R j hj0 hjL hjk⟩ := by
          apply e.injective; apply Subtype.ext; rw [deleteEdgeEquiv_t0, hz_eq, hM.t0_t0]; simp [e]
        exact hEq ▸ Relation.EqvGen.rel _ _ (Or.inl rfl)
    -- If BOTH arcs are nonempty (`1 < k` and `k + 1 < L`), `M'.t1` links `faceStep^[1] x` to `faceStep^[k + 1] x`!
    have hbridge : ∀ (h1k : 1 < k) (hk1L : k + 1 < L),
        Relation.EqvGen M'.fStep
          (e.symm ⟨M.faceStep^[1] x, hA_R 1 (by omega) (by omega) (by omega)⟩)
          (e.symm ⟨M.faceStep^[k + 1] x, hA_R (k + 1) (by omega) hk1L (by omega)⟩) := by
      intro h1k hk1L
      have h1 : M.SameEdge x (M.t1 (M.faceStep^[1] x)) := by
        rw [Function.iterate_one]; unfold faceStep; rw [hM.t1_t1]; exact M.sameEdge_t0 x
      have hstep : M.t1 (M.t2 (M.t1 (M.faceStep^[1] x))) = M.faceStep^[k + 1] x := by
        rw [Function.iterate_succ_apply' M.faceStep k x, hk_eq, Function.iterate_one]
        unfold faceStep; rw [hM.t1_t1, ← hM.t0_t2]
      have h2 : ¬ M.SameEdge x (M.t1 (M.t2 (M.t1 (M.faceStep^[1] x)))) := by
        rw [hstep]; exact hA_R (k + 1) (by omega) hk1L (by omega)
      have hEq : M'.t1 (e.symm ⟨M.faceStep^[1] x, hA_R 1 (by omega) (by omega) (by omega)⟩) =
          e.symm ⟨M.faceStep^[k + 1] x, hA_R (k + 1) (by omega) hk1L (by omega)⟩ := by
        apply e.injective; apply Subtype.ext
        rw [deleteEdgeEquiv_t1]; simp only [e, Equiv.apply_symm_apply]
        rw [delT1Aux_eq_step2 x _ h1 h2, hstep]
      exact Relation.EqvGen.rel _ _ (Or.inr hEq.symm)
    intro a b ha hb
    obtain ⟨ja, hja0, hjaL, hjak, ha_rel⟩ := hto_iter a ha
    obtain ⟨jb, hjb0, hjbL, hjbk, hb_rel⟩ := hto_iter b hb
    rcases lt_or_gt_of_ne hjak with hja_lt | hja_gt <;>
    rcases lt_or_gt_of_ne hjbk with hjb_lt | hjb_gt
    · exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ ha_rel (hA1_conn ja hja0 hja_lt))
        (Relation.EqvGen.trans _ _ _ hb_rel (hA1_conn jb hjb0 hjb_lt)).symm
    · exact Relation.EqvGen.trans _ _ _
        (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ ha_rel (hA1_conn ja hja0 hja_lt))
          (hbridge (by omega) (by omega)))
        (Relation.EqvGen.trans _ _ _ hb_rel (hA2_conn jb hjb_gt hjbL)).symm
    · exact Relation.EqvGen.trans _ _ _
        (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ ha_rel (hA2_conn ja hja_gt hjaL))
          (hbridge (by omega) (by omega)).symm)
        (Relation.EqvGen.trans _ _ _ hb_rel (hA1_conn jb hjb0 hjb_lt)).symm
    · exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ ha_rel (hA2_conn ja hja_gt hjaL))
        (Relation.EqvGen.trans _ _ _ hb_rel (hA2_conn jb hjb_gt hjbL)).symm
  -- Face count `F' = F` via `cls z = Quot.mk M.fStep (e z).1`.
  have hF' : Nat.card (Quot M'.fStep) = Nat.card (Quot M.fStep) := by
    let cls : Fin M'.F → Quot M.fStep := fun z => Quot.mk M.fStep (e z).1
    have hsurj : Function.Surjective cls := by
      intro q
      obtain ⟨w, rfl⟩ := Quot.exists_rep q
      by_cases hfw : M.SameFace x w
      · have hex : ∃ j, 0 < j ∧ j < L ∧ j ≠ k := by
          by_cases hk1 : k = 1
          · exact ⟨2, by omega, by omega, by omega⟩
          · exact ⟨1, by omega, by omega, by omega⟩
        obtain ⟨j, hj0, hjL, hjk⟩ := hex
        refine ⟨e.symm ⟨M.faceStep^[j] x, hA_R j hj0 hjL hjk⟩, ?_⟩
        simp only [cls, Equiv.apply_symm_apply]
        exact (M.sameFace_faceStep_iterate x j).symm.trans hfw
      · have hwR : ¬ M.SameEdge x w := fun hs => hfw (hse_fx w hs)
        exact ⟨e.symm ⟨w, hwR⟩, by simp [cls]⟩
    have hinv : ∀ a b, M'.fStep a b → cls a = cls b := by
      rintro a _ (rfl | rfl)
      · dsimp only [cls]; rw [deleteEdgeEquiv_t0]; exact M.sameFace_t0 _
      · dsimp only [cls]
        rw [show (e (M'.t1 a)).1 = (M.delT1Aux x (e a)).1 from congrArg Subtype.val (deleteEdgeEquiv_t1 M x a)]
        exact hdel_sameFace (e a)
    have hconn_cls : ∀ a b, cls a = cls b → Relation.EqvGen M'.fStep a b := by
      intro a b hab
      by_cases hfx : M.SameFace x (e a).1
      · exact hfx_conn a b hfx (hfx.trans hab)
      · have hwalk : ∀ u v : Fin M.F, Relation.EqvGen M.fStep u v →
            ¬ M.SameFace x u →
            ∀ (hu : ¬ M.SameEdge x u) (hv : ¬ M.SameEdge x v),
            Relation.EqvGen M'.fStep (e.symm ⟨u, hu⟩) (e.symm ⟨v, hv⟩) := by
          intro u v hw
          induction hw with
          | refl _ => intro _ _ _; exact Relation.EqvGen.refl _
          | symm c d hcd ih =>
            intro h1 hd hc
            exact (ih (fun h => h1 (h.trans (Quot.eqvGen_sound hcd))) hc hd).symm
          | trans c d g hcd _ ih1 ih2 =>
            intro h1 hc hg
            have hd1 : ¬ M.SameFace x d := fun h => h1 (h.trans (Quot.eqvGen_sound hcd).symm)
            have hdR : ¬ M.SameEdge x d := fun hs => hd1 (hse_fx d hs)
            exact Relation.EqvGen.trans _ _ _ (ih1 h1 hc hdR) (ih2 hd1 hdR hg)
          | rel c d hcd =>
            intro h1 hc hd
            rcases hcd with rfl | rfl
            · have hEq : M'.t0 (e.symm ⟨c, hc⟩) = e.symm ⟨M.t0 c, hd⟩ := by
                apply e.injective; apply Subtype.ext; rw [deleteEdgeEquiv_t0]; simp [e]
              exact Relation.EqvGen.rel _ _ (Or.inl hEq.symm)
            · have hEq : M'.t1 (e.symm ⟨c, hc⟩) = e.symm ⟨M.t1 c, hd⟩ := by
                apply e.injective; apply Subtype.ext
                rw [deleteEdgeEquiv_t1]; simp only [e, Equiv.apply_symm_apply]
                exact delT1Aux_eq_step1 x ⟨c, hc⟩ hd
              exact Relation.EqvGen.rel _ _ (Or.inr hEq.symm)
        simpa [e] using hwalk (e a).1 (e b).1 (sameFace_iff_eqvGen.mp hab) hfx (e a).2 (e b).2
    exact card_quot_eq_of_cls cls hsurj hinv hconn_cls
  have hχ' : M'.eulerChar = M.eulerChar + 1 := by dsimp only [M'] at hF' ⊢; unfold eulerChar; omega
  exact ⟨hM'_closed, hno, hV', hF', hχ'⟩

end

/-! ## Edge contraction (`contractEdge`) via duality -/

private theorem card_vStep_dual (M : Map) :
    Nat.card (Quot M.dual.vStep) = Nat.card (Quot M.fStep) :=
  card_quot_eq_of_cls (Quot.mk M.fStep) Quot.exists_rep
    (fun _ _ h => Quot.sound h.symm)
    (fun _ _ h => sameVertex_iff_eqvGen.mp (dual_sameVertex_iff.mpr h))

private theorem card_eStep_dual (M : Map) :
    Nat.card (Quot M.dual.eStep) = Nat.card (Quot M.eStep) :=
  card_quot_eq_of_cls (Quot.mk M.eStep) Quot.exists_rep
    (fun _ _ h => Quot.sound h.symm)
    (fun _ _ h => sameEdge_iff_eqvGen.mp (dual_sameEdge_iff.mpr h))

private theorem card_fStep_dual (M : Map) :
    Nat.card (Quot M.dual.fStep) = Nat.card (Quot M.vStep) :=
  card_quot_eq_of_cls (Quot.mk M.vStep) Quot.exists_rep
    (fun _ _ h => Quot.sound h.symm)
    (fun _ _ h => sameFace_iff_eqvGen.mp (dual_sameFace_iff.mpr h))

public section

/-- Remaining flags belong to the same edge in `M.contractEdge x` iff they belong to the same edge
in `M`. -/
theorem contractEdge_sameEdge_iff {M : Map} (hM : M.IsClosed) (x : Fin M.F)
    (a b : Fin (M.contractEdge x).F) :
    (M.contractEdge x).SameEdge a b ↔
      M.SameEdge (M.contractEdgeEquiv x a).1 (M.contractEdgeEquiv x b).1 :=
  (dual_sameEdge_iff (M := M.dual.deleteEdge x)).trans
    ((deleteEdge_sameEdge_iff (dual_isClosed_iff.mpr hM) x a b).trans M.dual_sameEdge_iff)

/-- Contracting an edge reduces the edge count by `1`. -/
theorem card_eStep_contractEdge {M : Map} (hM : M.IsClosed) (x : Fin M.F)
    (hE2 : 2 ≤ Nat.card (Quot M.eStep)) :
    Nat.card (Quot (M.contractEdge x).eStep) = Nat.card (Quot M.eStep) - 1 := by
  have h := card_eStep_deleteEdge (dual_isClosed_iff.mpr hM) x (by rw [card_eStep_dual]; exact hE2)
  simpa [contractEdge, card_eStep_dual] using h

/-- Remaining flags belong to the same face in `M.contractEdge x` iff they belong to the same face
in `M`. This holds unconditionally for every edge `x`. -/
theorem contractEdge_sameFace_iff {M : Map} (hM : M.IsClosed) (x : Fin M.F)
    (a b : Fin (M.contractEdge x).F) :
    (M.contractEdge x).SameFace a b ↔
      M.SameFace (M.contractEdgeEquiv x a).1 (M.contractEdgeEquiv x b).1 :=
  (dual_sameFace_iff (M := M.dual.deleteEdge x)).trans
    ((deleteEdge_sameVertex_iff (dual_isClosed_iff.mpr hM) x a b).trans M.dual_sameVertex_iff)

/-- Contracting a non-loop edge (`¬ M.SameVertex x (M.t0 x)`) in a closed map with at least 2 edges
yields a closed map with `V' = V - 1` (merging the two endpoints of `x`), `E' = E - 1`, `F' = F`
(preserving all faces), `χ' = χ`, and the same orientability. Proved directly by duality from
`deleteEdge_of_not_sameFace`. -/
theorem contractEdge_of_nonLoop {M : Map} (hM : M.IsClosed) (x : Fin M.F)
    (hE2 : 2 ≤ Nat.card (Quot M.eStep)) (hnl : ¬ M.SameVertex x (M.t0 x)) :
    (M.contractEdge x).IsClosed ∧
    Nat.card (Quot (M.contractEdge x).vStep) + 1 = Nat.card (Quot M.vStep) ∧
    (∀ a b : Fin (M.contractEdge x).F,
      (M.contractEdge x).SameVertex a b ↔
        M.SameVertex (M.contractEdgeEquiv x a).1 (M.contractEdgeEquiv x b).1 ∨
        (M.SameVertex x (M.contractEdgeEquiv x a).1 ∧ M.SameVertex (M.t0 x) (M.contractEdgeEquiv x b).1) ∨
        (M.SameVertex (M.t0 x) (M.contractEdgeEquiv x a).1 ∧ M.SameVertex x (M.contractEdgeEquiv x b).1)) ∧
    Nat.card (Quot (M.contractEdge x).fStep) = Nat.card (Quot M.fStep) ∧
    (M.contractEdge x).eulerChar = M.eulerChar ∧
    ((M.contractEdge x).IsOrientable ↔ M.IsOrientable) := by
  have hdual_M : M.dual.IsClosed := dual_isClosed_iff.mpr hM
  have hdual_E2 : 2 ≤ Nat.card (Quot M.dual.eStep) := by rw [card_eStep_dual]; exact hE2
  have hdual_nf : ¬ M.dual.SameFace x (M.dual.t2 x) := fun h => hnl (dual_sameFace_iff.mp h)
  obtain ⟨hc, hV, hsf, hF, hχ, ho⟩ := deleteEdge_of_not_sameFace hdual_M x hdual_E2 hdual_nf
  refine ⟨dual_isClosed_iff.mpr hc, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [contractEdge, card_vStep_dual, card_fStep_dual] using hF
  · intro a b
    have h1 : (M.contractEdge x).SameVertex a b ↔ (M.dual.deleteEdge x).SameFace a b :=
      dual_sameVertex_iff (M := M.dual.deleteEdge x)
    rw [h1, hsf a b]
    exact or_congr M.dual_sameFace_iff
      (or_congr (and_congr M.dual_sameFace_iff M.dual_sameFace_iff)
        (and_congr M.dual_sameFace_iff M.dual_sameFace_iff))
  · simpa [contractEdge, card_fStep_dual, card_vStep_dual] using hV
  · simpa [contractEdge, dual_eulerChar] using hχ
  · simpa [contractEdge, dual_isOrientable_iff] using ho

end

end Map

end MinorDecomp
