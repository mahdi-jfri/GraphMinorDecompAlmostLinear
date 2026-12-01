module

public import MinorDecomp.Maps.Faces
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin

/-!
# Edge contraction on closed maps and node maps

This file defines `Map.contractSimpleEdge M x` (contracting a non-loop edge whose two endpoints have
degree at least two) and its lift `NodeMap.contractSimpleEdge M x` (contracting an edge whose `τ₀ x`
endpoint is unlabeled into the vertex of `x`).

For a closed map `M` and a flag `x` with `¬ M.SameVertex x (M.t0 x)`, `M.t1 x ≠ M.t2 x`, and
`M.t1 (M.t0 x) ≠ M.t2 (M.t0 x)`:

- The four flags `{x, τ₀ x, τ₂ x, τ₀ (τ₂ x)}` of the edge are removed (`F' = F - 4`).
- `τ₀` and `τ₂` are restricted to the surviving flags, while `τ₁` splices `τ₁ x ↔ τ₁ (τ₀ x)` and
  `τ₁ (τ₂ x) ↔ τ₁ (τ₀ (τ₂ x))`.
- The contracted map is closed, has the same Euler characteristic (`V' = V - 1`, `E' = E - 1`,
  `F' = F`), preserves the minimum-degree-2 property (`∀ z, τ₁ z ≠ τ₂ z`), merges only the two
  endpoint vertices, and leaves every face not incident to the contracted edge completely unchanged
  (including `NodeMap.AppearsAround`).
-/

namespace MinorDecomp

public section

namespace Map

/-- The surviving flags after removing the edge of `x`. -/
abbrev SurvFlag (M : Map) (x : Fin M.F) : Type :=
  {z : Fin M.F // ¬ M.SameEdge x z}

/-- Choice of bijection between `Fin (M.F - 4)` and the flags not on the edge of `x`. -/
noncomputable def contractEquiv (M : Map) (hM : M.IsClosed) (x : Fin M.F) :
    Fin (M.F - 4) ≃ M.SurvFlag x := by
  classical
  refine (Fintype.equivFinOfCardEq ?_).symm
  have hEdgeCard : Fintype.card {z : Fin M.F // M.SameEdge x z} = 4 := by
    let e4 : Fin 4 → {z : Fin M.F // M.SameEdge x z} := fun i =>
      match i.1 with
      | 0 => ⟨x, M.sameEdge_refl x⟩
      | 1 => ⟨M.t0 x, M.sameEdge_t0 x⟩
      | 2 => ⟨M.t2 x, M.sameEdge_t2 x⟩
      | _ => ⟨M.t0 (M.t2 x), (M.sameEdge_t2 x).trans (M.sameEdge_t0 _)⟩
    have hbij : Function.Bijective e4 := by
      refine ⟨?_, ?_⟩
      · intro i j hij
        have hval := congrArg Subtype.val hij
        fin_cases i <;> fin_cases j <;> simp [e4] at hval ⊢
        · exact absurd hval.symm (hM.t0_ne x)
        · exact absurd hval.symm (hM.t2_ne x)
        · exact absurd hval.symm (hM.t0_t2_ne x)
        · exact absurd hval (hM.t0_ne x)
        · exact absurd hval (hM.t0_ne_t2 x)
        · exact absurd (hM.t0_injective hval).symm (hM.t2_ne x)
        · exact absurd hval (hM.t2_ne x)
        · exact absurd hval.symm (hM.t0_ne_t2 x)
        · exact absurd hval.symm (hM.t0_ne (M.t2 x))
        · exact absurd hval (hM.t0_t2_ne x)
        · exact absurd (hM.t0_injective hval) (hM.t2_ne x)
        · exact absurd hval (hM.t0_ne (M.t2 x))
      · rintro ⟨z, hz⟩
        rw [sameEdge_iff hM] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact ⟨⟨0, by decide⟩, rfl⟩
        · exact ⟨⟨1, by decide⟩, rfl⟩
        · exact ⟨⟨2, by decide⟩, rfl⟩
        · exact ⟨⟨3, by decide⟩, rfl⟩
    rw [← Fintype.card_fin 4]
    exact (Fintype.card_of_bijective hbij).symm
  have hsum := Fintype.card_subtype_compl (p := fun z : Fin M.F => M.SameEdge x z)
  rw [Fintype.card_fin, hEdgeCard] at hsum
  exact hsum

section ContractEdge

variable {M : Map} {x : Fin M.F}

theorem not_sameEdge_t1_of_deg (hM : M.IsClosed)
    (hnonloop : ¬ M.SameVertex x (M.t0 x))
    (hdeg1 : M.t1 x ≠ M.t2 x) (hdeg2 : M.t1 (M.t0 x) ≠ M.t2 (M.t0 x)) :
    ¬ M.SameEdge x (M.t1 x) ∧
    ¬ M.SameEdge x (M.t1 (M.t0 x)) ∧
    ¬ M.SameEdge x (M.t1 (M.t2 x)) ∧
    ¬ M.SameEdge x (M.t1 (M.t0 (M.t2 x))) := by
  have hsameV_t0_t02 : M.SameVertex (M.t0 x) (M.t0 (M.t2 x)) := by
    rw [hM.t0_t2]; exact M.sameVertex_t2 (M.t0 x)
  have hnotV_x_t02 : ¬ M.SameVertex x (M.t0 (M.t2 x)) := fun h =>
    hnonloop (h.trans hsameV_t0_t02.symm)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sameEdge_iff hM]
    rintro (h | h | h | h)
    · exact hM.t1_ne x h
    · exact hnonloop ((M.sameVertex_t1 x).trans (by rw [h]))
    · exact hdeg1 h
    · exact hnotV_x_t02 ((M.sameVertex_t1 x).trans (by rw [h]))
  · rw [sameEdge_iff hM]
    rintro (h | h | h | h)
    · have hv := (M.sameVertex_t1 (M.t0 x)).symm; rw [h] at hv; exact hnonloop hv
    · exact hM.t1_ne (M.t0 x) h
    · have hv := (M.sameVertex_t1 (M.t0 x)).symm; rw [h] at hv; exact hnonloop ((M.sameVertex_t2 x).trans hv)
    · rw [hM.t0_t2] at h; exact hdeg2 h
  · rw [sameEdge_iff hM]
    rintro (h | h | h | h)
    · exact hdeg1 (hM.t1_injective (by rw [hM.t1_t1, h]))
    · exact hnonloop (((M.sameVertex_t2 x).trans (M.sameVertex_t1 (M.t2 x))).trans (by rw [h]))
    · exact hM.t1_ne (M.t2 x) h
    · exact hnotV_x_t02 (((M.sameVertex_t2 x).trans (M.sameVertex_t1 (M.t2 x))).trans (by rw [h]))
  · rw [sameEdge_iff hM]
    rintro (h | h | h | h)
    · have hv := (M.sameVertex_t1 (M.t0 (M.t2 x))).symm; rw [h] at hv; exact hnotV_x_t02 hv
    · apply hdeg2
      have h' : M.t1 (M.t0 x) = M.t0 (M.t2 x) := hM.t1_injective (by rw [hM.t1_t1, h])
      rw [hM.t0_t2] at h'; exact h'
    · have hv := (M.sameVertex_t1 (M.t0 (M.t2 x))).symm; rw [h] at hv; exact hnotV_x_t02 ((M.sameVertex_t2 x).trans hv)
    · exact hM.t1_ne (M.t0 (M.t2 x)) h

/-- Raw `τ₁` map on `Fin M.F` used for edge contraction: swaps `τ₁ x ↔ τ₁ (τ₀ x)` and
`τ₁ (τ₂ x) ↔ τ₁ (τ₀ (τ₂ x))`, and agrees with `M.t1` elsewhere. -/
@[expose] def contractT1Raw (M : Map) (x z : Fin M.F) : Fin M.F :=
  if z = M.t1 x then M.t1 (M.t0 x)
  else if z = M.t1 (M.t0 x) then M.t1 x
  else if z = M.t1 (M.t2 x) then M.t1 (M.t0 (M.t2 x))
  else if z = M.t1 (M.t0 (M.t2 x)) then M.t1 (M.t2 x)
  else M.t1 z

theorem contractT1Raw_mem (hM : M.IsClosed)
    (hnonloop : ¬ M.SameVertex x (M.t0 x))
    (hdeg1 : M.t1 x ≠ M.t2 x) (hdeg2 : M.t1 (M.t0 x) ≠ M.t2 (M.t0 x))
    {z : Fin M.F} (_hz : ¬ M.SameEdge x z) :
    ¬ M.SameEdge x (contractT1Raw M x z) := by
  have ⟨ha, hb, hc, hd⟩ := not_sameEdge_t1_of_deg hM hnonloop hdeg1 hdeg2
  unfold contractT1Raw
  split_ifs with h1 h2 h3 h4
  · exact hb
  · exact ha
  · exact hd
  · exact hc
  · intro hse
    rw [sameEdge_iff hM] at hse
    rcases hse with h | h | h | h
    · exact h1 (hM.t1_injective (by rw [h, hM.t1_t1]))
    · exact h2 (hM.t1_injective (by rw [h, hM.t1_t1]))
    · exact h3 (hM.t1_injective (by rw [h, hM.t1_t1]))
    · exact h4 (hM.t1_injective (by rw [h, hM.t1_t1]))

private theorem contractT1Raw_four_distinct (hM : M.IsClosed) :
    M.t1 x ≠ M.t1 (M.t0 x) ∧
    M.t1 x ≠ M.t1 (M.t2 x) ∧
    M.t1 x ≠ M.t1 (M.t0 (M.t2 x)) ∧
    M.t1 (M.t0 x) ≠ M.t1 (M.t2 x) ∧
    M.t1 (M.t0 x) ≠ M.t1 (M.t0 (M.t2 x)) ∧
    M.t1 (M.t2 x) ≠ M.t1 (M.t0 (M.t2 x)) := by
  refine ⟨fun h => hM.t0_ne x (hM.t1_injective h).symm,
          fun h => hM.t2_ne x (hM.t1_injective h).symm,
          fun h => hM.t0_t2_ne x (hM.t1_injective h).symm,
          fun h => hM.t0_ne_t2 x (hM.t1_injective h),
          fun h => hM.t2_ne x (hM.t0_injective (hM.t1_injective h)).symm,
          fun h => hM.t0_ne (M.t2 x) (hM.t1_injective h).symm⟩

private theorem contractT1Raw_invol (hM : M.IsClosed)
    {z : Fin M.F} (hz : ¬ M.SameEdge x z) :
    contractT1Raw M x (contractT1Raw M x z) = z := by
  have ⟨h12, h13, h14, h23, h24, h34⟩ := contractT1Raw_four_distinct hM (x := x)
  unfold contractT1Raw
  by_cases c1 : z = M.t1 x
  · subst c1; simp [h12.symm]
  · by_cases c2 : z = M.t1 (M.t0 x)
    · subst c2; simp [h12.symm]
    · by_cases c3 : z = M.t1 (M.t2 x)
      · subst c3; simp [h14.symm, h24.symm, h34.symm, h13.symm, h23.symm]
      · by_cases c4 : z = M.t1 (M.t0 (M.t2 x))
        · subst c4; simp [h13.symm, h23.symm, h34.symm, h14.symm, h24.symm]
        · have hm1 : M.t1 z ≠ M.t1 x := fun h => hz (by rw [hM.t1_injective h]; exact M.sameEdge_refl x)
          have hm2 : M.t1 z ≠ M.t1 (M.t0 x) := fun h => hz (by rw [hM.t1_injective h]; exact M.sameEdge_t0 x)
          have hm3 : M.t1 z ≠ M.t1 (M.t2 x) := fun h => hz (by rw [hM.t1_injective h]; exact M.sameEdge_t2 x)
          have hm4 : M.t1 z ≠ M.t1 (M.t0 (M.t2 x)) := fun h =>
            hz (by rw [hM.t1_injective h]; exact (M.sameEdge_t2 x).trans (M.sameEdge_t0 _))
          simp [c1, c2, c3, c4, hm1, hm2, hm3, hm4, hM.t1_t1]

private theorem contractT1Raw_ne (hM : M.IsClosed) (z : Fin M.F) :
    contractT1Raw M x z ≠ z := by
  have ⟨h12, h13, h14, h23, h24, h34⟩ := contractT1Raw_four_distinct hM (x := x)
  unfold contractT1Raw
  split_ifs with h1 h2 h3 h4
  · rw [h1]; exact h12.symm
  · rw [h2]; exact h12
  · rw [h3]; exact h34.symm
  · rw [h4]; exact h34
  · exact hM.t1_ne z

/-- Contract the non-loop edge of `x` (whose endpoints have degree at least two) in a closed
map `M`, deleting its four flags and splicing `τ₁` across the contracted edge. -/
noncomputable abbrev contractSimpleEdge (M : Map) (hM : M.IsClosed) (x : Fin M.F)
    (hnonloop : ¬ M.SameVertex x (M.t0 x))
    (hdeg1 : M.t1 x ≠ M.t2 x) (hdeg2 : M.t1 (M.t0 x) ≠ M.t2 (M.t0 x)) : Map where
  F := M.F - 4
  t0 i :=
    let z := M.contractEquiv hM x i
    (M.contractEquiv hM x).symm ⟨M.t0 z.1, fun h => z.2 (h.trans (M.sameEdge_t0 z.1).symm)⟩
  t1 i :=
    let z := M.contractEquiv hM x i
    (M.contractEquiv hM x).symm ⟨contractT1Raw M x z.1,
      contractT1Raw_mem hM hnonloop hdeg1 hdeg2 z.2⟩
  t2 i :=
    let z := M.contractEquiv hM x i
    (M.contractEquiv hM x).symm ⟨M.t2 z.1, fun h => z.2 (h.trans (M.sameEdge_t2 z.1).symm)⟩

/-- Embed a surviving flag of `M` into `Fin (M.contractSimpleEdge ...).F`. -/
@[expose] noncomputable def contractFlag (M : Map) (hM : M.IsClosed) (x : Fin M.F)
    (z : Fin M.F) (hz : ¬ M.SameEdge x z) : Fin (M.F - 4) :=
  (M.contractEquiv hM x).symm ⟨z, hz⟩

/-- Underlying flag of `M` for a flag of `M.contractSimpleEdge`. -/
@[expose] noncomputable def contractVal (M : Map) (hM : M.IsClosed) (x : Fin M.F)
    (i : Fin (M.F - 4)) : Fin M.F :=
  (M.contractEquiv hM x i).1

theorem contractVal_not_sameEdge (hM : M.IsClosed) (x : Fin M.F) (i : Fin (M.F - 4)) :
    ¬ M.SameEdge x (M.contractVal hM x i) :=
  (M.contractEquiv hM x i).2

theorem contractVal_injective (hM : M.IsClosed) (x : Fin M.F) :
    Function.Injective (M.contractVal hM x) := fun _ _ h =>
  (M.contractEquiv hM x).injective (Subtype.ext h)

@[simp] theorem contractVal_contractFlag (hM : M.IsClosed) (x z : Fin M.F) (hz : ¬ M.SameEdge x z) :
    M.contractVal hM x (M.contractFlag hM x z hz) = z := by
  simp [contractVal, contractFlag]

@[simp] theorem contractFlag_contractVal (hM : M.IsClosed) (x : Fin M.F) (i : Fin (M.F - 4)) :
    M.contractFlag hM x (M.contractVal hM x i) (M.contractVal_not_sameEdge hM x i) = i := by
  simp [contractVal, contractFlag]

theorem contractSimpleEdge_val_t0 (hM : M.IsClosed) (hnonloop : ¬ M.SameVertex x (M.t0 x))
    (hdeg1 : M.t1 x ≠ M.t2 x) (hdeg2 : M.t1 (M.t0 x) ≠ M.t2 (M.t0 x))
    (i : Fin (M.contractSimpleEdge hM x hnonloop hdeg1 hdeg2).F) :
    M.contractVal hM x ((M.contractSimpleEdge hM x hnonloop hdeg1 hdeg2).t0 i) =
      M.t0 (M.contractVal hM x i) := by
  simp [contractVal]

theorem contractSimpleEdge_val_t2 (hM : M.IsClosed) (hnonloop : ¬ M.SameVertex x (M.t0 x))
    (hdeg1 : M.t1 x ≠ M.t2 x) (hdeg2 : M.t1 (M.t0 x) ≠ M.t2 (M.t0 x))
    (i : Fin (M.contractSimpleEdge hM x hnonloop hdeg1 hdeg2).F) :
    M.contractVal hM x ((M.contractSimpleEdge hM x hnonloop hdeg1 hdeg2).t2 i) =
      M.t2 (M.contractVal hM x i) := by
  simp [contractVal]

private theorem contractSimpleEdge_val_t1 (hM : M.IsClosed) (hnonloop : ¬ M.SameVertex x (M.t0 x))
    (hdeg1 : M.t1 x ≠ M.t2 x) (hdeg2 : M.t1 (M.t0 x) ≠ M.t2 (M.t0 x))
    (i : Fin (M.contractSimpleEdge hM x hnonloop hdeg1 hdeg2).F) :
    M.contractVal hM x ((M.contractSimpleEdge hM x hnonloop hdeg1 hdeg2).t1 i) =
      contractT1Raw M x (M.contractVal hM x i) := by
  simp [contractVal]

/-- Around one endpoint `u` of the contracted edge (with `u = x` or `u = M.t0 x`), every surviving
flag in the vertex of `u` is connected in `M'.vStep` to `M.t1 u`. -/
private theorem contractSimpleEdge_sameVertex_endpoint (hM : M.IsClosed)
    (hnonloop : ¬ M.SameVertex x (M.t0 x))
    (hdeg1 : M.t1 x ≠ M.t2 x) (hdeg2 : M.t1 (M.t0 x) ≠ M.t2 (M.t0 x))
    (u : Fin M.F) (hu : u = x ∨ u = M.t0 x) :
    let M' := M.contractSimpleEdge hM x hnonloop hdeg1 hdeg2
    ∀ i : Fin M'.F, M.SameVertex u (M.contractVal hM x i) →
      ∀ (ha : ¬ M.SameEdge x (M.t1 u)),
        M'.SameVertex i (M.contractFlag hM x (M.t1 u) ha) := by
  intro M' i hvi ha
  have hdegU : M.t1 u ≠ M.t2 u := by
    rcases hu with rfl | rfl
    · exact hdeg1
    · exact hdeg2
  have hnonloopU : ¬ M.SameVertex u (M.t0 u) := by
    rcases hu with rfl | rfl
    · exact hnonloop
    · intro h; rw [hM.t0_t0] at h; exact hnonloop h.symm
  have hsameEdgeU : ∀ z, M.SameEdge u z ↔ M.SameEdge x z := by
    intro z
    rcases hu with rfl | rfl
    · exact Iff.rfl
    · exact ⟨fun h => (M.sameEdge_t0 x).trans h, fun h => (M.sameEdge_t0 x).symm.trans h⟩
  let L := Function.minimalPeriod M.vertexStep u
  have hLpos : 0 < L := hM.vertexStep_pos_period u
  have hLge2 : 2 ≤ L := by
    by_contra hlt
    have hL1 : L = 1 := by omega
    have hfix : M.vertexStep u = u := by
      have hper : M.vertexStep^[L] u = u := Function.iterate_minimalPeriod
      rwa [hL1, Function.iterate_one] at hper
    exact hdegU (hM.t2_injective (by rw [hM.t2_t2]; exact hfix))
  have hstep_inj : ∀ k₁ k₂, k₁ < L → k₂ < L →
      M.vertexStep^[k₁] u = M.vertexStep^[k₂] u → k₁ = k₂ := fun k₁ k₂ h1 h2 heq =>
    Function.iterate_injOn_Iio_minimalPeriod h1 h2 heq
  -- Helper: for `1 ≤ k < L`, `M.vertexStep^[k] u` is not on the edge of `x`.
  have hOrbit_surv : ∀ k, 1 ≤ k → k < L → ¬ M.SameEdge x (M.vertexStep^[k] u) := by
    intro k hk1 hkL hse
    rw [← hsameEdgeU, sameEdge_iff hM] at hse
    rcases hse with h | h | h | h
    · exact absurd (hstep_inj k 0 hkL hLpos h) (by omega)
    · exact hnonloopU (by
        have hsv : M.SameVertex u (M.vertexStep^[k] u) :=
          hM.sameVertex_iff_orbits.mpr (Or.inl ⟨k, rfl⟩)
        rwa [h] at hsv)
    · exact hM.not_sameVertexOrbit_t2 u ⟨k, h⟩
    · exact hnonloopU (by
        have hsv : M.SameVertex u (M.vertexStep^[k] u) :=
          hM.sameVertex_iff_orbits.mpr (Or.inl ⟨k, rfl⟩)
        rw [h, hM.t0_t2] at hsv
        exact hsv.trans (M.sameVertex_t2 (M.t0 u)).symm)
  -- `M.vertexStep^[1] u = M.t2 (M.t1 u)`.
  have h1_eq : M.vertexStep^[1] u = M.t2 (M.t1 u) := rfl
  -- `M.vertexStep^[L - 1] u = M.t1 (M.t2 u)`.
  have hLast_eq : M.vertexStep^[L - 1] u = M.t1 (M.t2 u) := by
    have hper : M.vertexStep^[L] u = u := Function.iterate_minimalPeriod
    have hsplit : M.vertexStep (M.vertexStep^[L - 1] u) = u := by
      have h1 := Function.iterate_succ_apply' M.vertexStep (L - 1) u
      rw [show (L - 1).succ = L by omega] at h1
      exact h1.symm.trans hper
    have h1 := congrArg M.t2 hsplit
    simp only [vertexStep, hM.t2_t2] at h1
    have h2 := congrArg M.t1 h1
    simp only [hM.t1_t1] at h2
    exact h2
  -- For `1 ≤ k < L - 1`, `M.vertexStep^[k] u` is untouched by `contractT1Raw`.
  have hOrbit_t1 : ∀ k, 1 ≤ k → k < L - 1 →
      contractT1Raw M x (M.vertexStep^[k] u) = M.t1 (M.vertexStep^[k] u) := by
    intro k hk1 hkL
    have hsvU : M.SameVertex u (M.vertexStep^[k] u) :=
      hM.sameVertex_iff_orbits.mpr (Or.inl ⟨k, rfl⟩)
    have hne1 : M.vertexStep^[k] u ≠ M.t1 u := fun h => hM.not_sameVertexOrbit_t1 u ⟨k, h⟩
    have hne2 : M.vertexStep^[k] u ≠ M.t1 (M.t0 u) := fun h =>
      hnonloopU (hsvU.trans (by rw [h]; exact (M.sameVertex_t1 (M.t0 u)).symm))
    have hne3 : M.vertexStep^[k] u ≠ M.t1 (M.t2 u) := fun h =>
      absurd (hstep_inj k (L - 1) (by omega) (by omega) (h.trans hLast_eq.symm)) (by omega)
    have hne4 : M.vertexStep^[k] u ≠ M.t1 (M.t0 (M.t2 u)) := fun h => by
      have hsv1 : M.SameVertex (M.t0 u) (M.t1 (M.t0 (M.t2 u))) := by
        rw [hM.t0_t2]; exact (M.sameVertex_t2 (M.t0 u)).trans (M.sameVertex_t1 _)
      exact hnonloopU (hsvU.trans (by rw [h]; exact hsv1.symm))
    rcases hu with rfl | rfl
    · simp [contractT1Raw, hne1, hne2, hne3, hne4]
    · simp only [hM.t0_t0] at hne2
      have hne4' : M.vertexStep^[k] (M.t0 x) ≠ M.t1 (M.t2 x) := by
        rw [hM.t0_t2, hM.t0_t0] at hne4; exact hne4
      have hne3' : M.vertexStep^[k] (M.t0 x) ≠ M.t1 (M.t0 (M.t2 x)) := by
        rw [← hM.t0_t2] at hne3; exact hne3
      simp [contractT1Raw, hne2, hne1, hne4', hne3']
  -- By induction, every `M.vertexStep^[k] u` for `1 ≤ k < L` is `M'.SameVertex` to `M.t1 u`.
  have hOrbit_conn : ∀ k, (hk1 : 1 ≤ k) → (hkL : k < L) →
      M'.SameVertex (M.contractFlag hM x (M.vertexStep^[k] u) (hOrbit_surv k hk1 hkL))
        (M.contractFlag hM x (M.t1 u) ha) := by
    intro k hk1 hkL
    induction k with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · have ht2 : M'.t2 (M.contractFlag hM x (M.t1 u) ha) =
            M.contractFlag hM x (M.vertexStep^[1] u) (hOrbit_surv 1 (le_refl 1) hkL) := by
          apply M.contractVal_injective hM x
          rw [contractSimpleEdge_val_t2, contractVal_contractFlag, contractVal_contractFlag, h1_eq]
        exact (by rw [← ht2]; exact (M'.sameVertex_t2 _).symm)
      · have hprev := ih hkpos (by omega)
        let f_k := M.contractFlag hM x (M.vertexStep^[k] u) (hOrbit_surv k hkpos (by omega))
        have hstep_eq : M'.t2 (M'.t1 f_k) =
            M.contractFlag hM x (M.vertexStep^[k + 1] u) (hOrbit_surv (k + 1) (by omega) hkL) := by
          apply M.contractVal_injective hM x
          rw [contractSimpleEdge_val_t2, contractSimpleEdge_val_t1, contractVal_contractFlag,
              contractVal_contractFlag, hOrbit_t1 k hkpos (by omega), Function.iterate_succ_apply']
          rfl
        have hstep_v : M'.SameVertex f_k
            (M.contractFlag hM x (M.vertexStep^[k + 1] u) (hOrbit_surv (k + 1) (by omega) hkL)) := by
          rw [← hstep_eq]
          exact (M'.sameVertex_t1 f_k).trans (M'.sameVertex_t2 _)
        exact hstep_v.symm.trans hprev
  -- Now classify `z := M.contractVal hM x i`.
  let z := M.contractVal hM x i
  have hz_surv : ¬ M.SameEdge x z := M.contractVal_not_sameEdge hM x i
  rw [hM.sameVertex_iff_orbits] at hvi
  rcases hvi with ⟨k, hk⟩ | ⟨k, hk⟩
  · let r := k % L
    have hrL : r < L := Nat.mod_lt k hLpos
    have hzr : M.vertexStep^[r] u = z := by
      dsimp only [r]; rw [Function.iterate_mod_minimalPeriod_eq]; exact hk
    have hrpos : 1 ≤ r := by
      by_contra h0
      have hr0 : r = 0 := by omega
      rw [hr0, Function.iterate_zero_apply] at hzr
      exact hz_surv ((hsameEdgeU z).mp (by rw [← hzr]; exact M.sameEdge_refl u))
    have hi_eq : i = M.contractFlag hM x (M.vertexStep^[r] u) (hOrbit_surv r hrpos hrL) := by
      apply M.contractVal_injective hM x
      rw [contractVal_contractFlag]; exact hzr.symm
    rw [hi_eq]
    exact hOrbit_conn r hrpos hrL
  · -- `z` is in the `vertexStep`-orbit of `M.t1 u`, so `M.t1 z` is in the `vertexStep`-orbit of `u`.
    have htz_orb : M.SameVertexOrbit u (M.t1 z) := by
      have h1 : M.t1 z = (M.t1 ∘ M.t2)^[k] u := by
        have hk' : z = (M.t2 ∘ M.t1)^[k] (M.t1 u) := hk.symm
        rw [hk', DihedralPair.left_iterate_comp M.t1 M.t2 k (M.t1 u), hM.t1_t1]
      rw [h1]
      exact DihedralPair.inv_in_orbit hM.t1_involutive hM.t2_involutive u k
    obtain ⟨m, hm⟩ := htz_orb
    let r := m % L
    have hrL : r < L := Nat.mod_lt m hLpos
    have htzr : M.vertexStep^[r] u = M.t1 z := by
      dsimp only [r]; rw [Function.iterate_mod_minimalPeriod_eq]; exact hm
    by_cases hr0 : r = 0
    · rw [hr0, Function.iterate_zero_apply] at htzr
      have hza : z = M.t1 u := hM.t1_injective (by rw [hM.t1_t1]; exact htzr.symm)
      have hi_eq : i = M.contractFlag hM x (M.t1 u) ha := by
        apply M.contractVal_injective hM x
        rw [contractVal_contractFlag]; exact hza
      rw [hi_eq]; exact M'.sameVertex_refl _
    · by_cases hrLast : r = L - 1
      · rw [hrLast, hLast_eq] at htzr
        have hze2 : z = M.t2 u := hM.t1_injective htzr.symm
        exact absurd ((hsameEdgeU z).mp (by rw [hze2]; exact M.sameEdge_t2 u)) hz_surv
      · have hr1 : 1 ≤ r := by omega
        have hrlt : r < L - 1 := by omega
        let f_r := M.contractFlag hM x (M.vertexStep^[r] u) (hOrbit_surv r hr1 hrL)
        have ht1_eq : M'.t1 f_r = i := by
          apply M.contractVal_injective hM x
          rw [contractSimpleEdge_val_t1, contractVal_contractFlag, hOrbit_t1 r hr1 hrlt, htzr, hM.t1_t1]
        rw [← ht1_eq]
        exact (M'.sameVertex_t1 f_r).symm.trans (hOrbit_conn r hr1 hrL)

/-- In `M.contractSimpleEdge`, `M.t1 x` and `M.t1 (M.t2 x)` lie in the same vertex; likewise
`M.t1 (M.t0 x)` and `M.t1 (M.t0 (M.t2 x))`. -/
private theorem contractSimpleEdge_sameVertex_ac (hM : M.IsClosed)
    (hnonloop : ¬ M.SameVertex x (M.t0 x))
    (hdeg1 : M.t1 x ≠ M.t2 x) (hdeg2 : M.t1 (M.t0 x) ≠ M.t2 (M.t0 x)) :
    let M' := M.contractSimpleEdge hM x hnonloop hdeg1 hdeg2
    have hns := not_sameEdge_t1_of_deg hM hnonloop hdeg1 hdeg2
    M'.SameVertex (M.contractFlag hM x (M.t1 x) hns.1)
      (M.contractFlag hM x (M.t1 (M.t2 x)) hns.2.2.1) ∧
    M'.SameVertex (M.contractFlag hM x (M.t1 (M.t0 x)) hns.2.1)
      (M.contractFlag hM x (M.t1 (M.t0 (M.t2 x))) hns.2.2.2) := by
  intro M' hns
  refine ⟨?_, ?_⟩
  · exact (contractSimpleEdge_sameVertex_endpoint hM hnonloop hdeg1 hdeg2 x (Or.inl rfl)
      (M.contractFlag hM x (M.t1 (M.t2 x)) hns.2.2.1)
      (by rw [contractVal_contractFlag]; exact (M.sameVertex_t2 x).trans (M.sameVertex_t1 _))
      hns.1).symm
  · exact (contractSimpleEdge_sameVertex_endpoint hM hnonloop hdeg1 hdeg2 (M.t0 x) (Or.inr rfl)
      (M.contractFlag hM x (M.t1 (M.t0 (M.t2 x))) hns.2.2.2)
      (by
        rw [contractVal_contractFlag, hM.t0_t2]
        exact (M.sameVertex_t2 (M.t0 x)).trans (M.sameVertex_t1 _))
      hns.2.1).symm

/-- Retraction `π_f : Fin M.F → Fin M'.F` sending the 4 deleted flags to `a, b, c, d`. -/
private noncomputable def contractRetract (M : Map) (hM : M.IsClosed) (x : Fin M.F)
    (hnonloop : ¬ M.SameVertex x (M.t0 x))
    (hdeg1 : M.t1 x ≠ M.t2 x) (hdeg2 : M.t1 (M.t0 x) ≠ M.t2 (M.t0 x))
    (z : Fin M.F) : Fin (M.F - 4) := by
  classical
  let hns := not_sameEdge_t1_of_deg hM hnonloop hdeg1 hdeg2
  exact
    if hz : ¬ M.SameEdge x z then M.contractFlag hM x z hz
    else if z = x then M.contractFlag hM x (M.t1 x) hns.1
    else if z = M.t0 x then M.contractFlag hM x (M.t1 (M.t0 x)) hns.2.1
    else if z = M.t2 x then M.contractFlag hM x (M.t1 (M.t2 x)) hns.2.2.1
    else M.contractFlag hM x (M.t1 (M.t0 (M.t2 x))) hns.2.2.2

private theorem contractRetract_of_not_sameEdge (hM : M.IsClosed)
    (hnonloop : ¬ M.SameVertex x (M.t0 x))
    (hdeg1 : M.t1 x ≠ M.t2 x) (hdeg2 : M.t1 (M.t0 x) ≠ M.t2 (M.t0 x))
    {z : Fin M.F} (hz : ¬ M.SameEdge x z) :
    contractRetract M hM x hnonloop hdeg1 hdeg2 z = M.contractFlag hM x z hz := by
  simp [contractRetract, hz]

private theorem contractRetract_surv (hM : M.IsClosed)
    (hnonloop : ¬ M.SameVertex x (M.t0 x))
    (hdeg1 : M.t1 x ≠ M.t2 x) (hdeg2 : M.t1 (M.t0 x) ≠ M.t2 (M.t0 x))
    (i : Fin (M.F - 4)) :
    contractRetract M hM x hnonloop hdeg1 hdeg2 (M.contractVal hM x i) = i := by
  rw [contractRetract_of_not_sameEdge hM hnonloop hdeg1 hdeg2 (M.contractVal_not_sameEdge hM x i),
      contractFlag_contractVal]

private theorem contractRetract_eq_of_edge (hM : M.IsClosed)
    (hnonloop : ¬ M.SameVertex x (M.t0 x))
    (hdeg1 : M.t1 x ≠ M.t2 x) (hdeg2 : M.t1 (M.t0 x) ≠ M.t2 (M.t0 x)) :
    let hns := not_sameEdge_t1_of_deg hM hnonloop hdeg1 hdeg2
    let π := contractRetract M hM x hnonloop hdeg1 hdeg2
    π x = M.contractFlag hM x (M.t1 x) hns.1 ∧
    π (M.t0 x) = M.contractFlag hM x (M.t1 (M.t0 x)) hns.2.1 ∧
    π (M.t2 x) = M.contractFlag hM x (M.t1 (M.t2 x)) hns.2.2.1 ∧
    π (M.t0 (M.t2 x)) = M.contractFlag hM x (M.t1 (M.t0 (M.t2 x))) hns.2.2.2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [contractRetract, M.sameEdge_refl x]
  · simp [contractRetract, M.sameEdge_t0 x, hM.t0_ne x]
  · simp [contractRetract, M.sameEdge_t2 x, hM.t2_ne x, hM.t2_ne_t0 x]
  · have hse : M.SameEdge x (M.t0 (M.t2 x)) := (M.sameEdge_t2 x).trans (M.sameEdge_t0 _)
    have h1 : M.t0 (M.t2 x) ≠ x := hM.t0_t2_ne x
    have h2 : M.t0 (M.t2 x) ≠ M.t0 x := fun h => hM.t2_ne x (hM.t0_injective h)
    have h3 : M.t0 (M.t2 x) ≠ M.t2 x := hM.t0_ne (M.t2 x)
    simp [contractRetract, hse, h1, h2, h3]

private theorem contractRetract_fStep (hM : M.IsClosed)
    (hnonloop : ¬ M.SameVertex x (M.t0 x))
    (hdeg1 : M.t1 x ≠ M.t2 x) (hdeg2 : M.t1 (M.t0 x) ≠ M.t2 (M.t0 x))
    {u v : Fin M.F} (huv : M.fStep u v) :
    Relation.EqvGen (M.contractSimpleEdge hM x hnonloop hdeg1 hdeg2).fStep
      (contractRetract M hM x hnonloop hdeg1 hdeg2 u)
      (contractRetract M hM x hnonloop hdeg1 hdeg2 v) := by
  let M' := M.contractSimpleEdge hM x hnonloop hdeg1 hdeg2
  let hns := not_sameEdge_t1_of_deg hM hnonloop hdeg1 hdeg2
  have ⟨hπ0, hπ1, hπ2, hπ3⟩ := contractRetract_eq_of_edge hM hnonloop hdeg1 hdeg2
  have hπ_s := fun {z} hz => contractRetract_of_not_sameEdge hM hnonloop hdeg1 hdeg2 (z := z) hz
  have ⟨h12, h13, h14, h23, h24, h34⟩ := contractT1Raw_four_distinct hM (x := x)
  have ht1_ab : M'.t1 (M.contractFlag hM x (M.t1 x) hns.1) =
      M.contractFlag hM x (M.t1 (M.t0 x)) hns.2.1 := by
    apply M.contractVal_injective hM x
    rw [contractSimpleEdge_val_t1, contractVal_contractFlag, contractVal_contractFlag]
    simp [contractT1Raw]
  have ht1_cd : M'.t1 (M.contractFlag hM x (M.t1 (M.t2 x)) hns.2.2.1) =
      M.contractFlag hM x (M.t1 (M.t0 (M.t2 x))) hns.2.2.2 := by
    apply M.contractVal_injective hM x
    rw [contractSimpleEdge_val_t1, contractVal_contractFlag, contractVal_contractFlag]
    simp [contractT1Raw, h13.symm, h23.symm]
  rcases huv with rfl | rfl
  · by_cases hu : ¬ M.SameEdge x u
    · have hu0 : ¬ M.SameEdge x (M.t0 u) := fun h => hu (h.trans (M.sameEdge_t0 u).symm)
      have h0 : M'.t0 (M.contractFlag hM x u hu) = M.contractFlag hM x (M.t0 u) hu0 := by
        apply M.contractVal_injective hM x
        rw [contractSimpleEdge_val_t0, contractVal_contractFlag, contractVal_contractFlag]
      rw [hπ_s hu, hπ_s hu0]
      exact Relation.EqvGen.rel _ _ (Or.inl h0.symm)
    · push Not at hu
      rw [sameEdge_iff hM] at hu
      rcases hu with hu' | hu' | hu' | hu'
      · rw [hu', hπ0, hπ1]; exact Relation.EqvGen.rel _ _ (Or.inr ht1_ab.symm)
      · rw [hu', hπ1, hM.t0_t0, hπ0]; exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ht1_ab.symm))
      · rw [hu', hπ2, hπ3]; exact Relation.EqvGen.rel _ _ (Or.inr ht1_cd.symm)
      · rw [hu', hπ3, hM.t0_t0, hπ2]; exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ht1_cd.symm))
  · by_cases hu : ¬ M.SameEdge x u
    · by_cases h1 : u = M.t1 x
      · subst h1; rw [hπ_s hu, hM.t1_t1, hπ0]; exact Relation.EqvGen.refl _
      · by_cases h2 : u = M.t1 (M.t0 x)
        · subst h2; rw [hπ_s hu, hM.t1_t1, hπ1]; exact Relation.EqvGen.refl _
        · by_cases h3 : u = M.t1 (M.t2 x)
          · subst h3; rw [hπ_s hu, hM.t1_t1, hπ2]; exact Relation.EqvGen.refl _
          · by_cases h4 : u = M.t1 (M.t0 (M.t2 x))
            · subst h4; rw [hπ_s hu, hM.t1_t1, hπ3]; exact Relation.EqvGen.refl _
            · have hraw : contractT1Raw M x u = M.t1 u := by simp [contractT1Raw, h1, h2, h3, h4]
              have hu1 : ¬ M.SameEdge x (M.t1 u) := by
                rw [← hraw]; exact contractT1Raw_mem hM hnonloop hdeg1 hdeg2 hu
              have ht1 : M'.t1 (M.contractFlag hM x u hu) = M.contractFlag hM x (M.t1 u) hu1 := by
                apply M.contractVal_injective hM x
                rw [contractSimpleEdge_val_t1, contractVal_contractFlag, contractVal_contractFlag, hraw]
              rw [hπ_s hu, hπ_s hu1]
              exact Relation.EqvGen.rel _ _ (Or.inr ht1.symm)
    · push Not at hu
      rw [sameEdge_iff hM] at hu
      rcases hu with hu' | hu' | hu' | hu'
      · rw [hu', hπ0, hπ_s hns.1]; exact Relation.EqvGen.refl _
      · rw [hu', hπ1, hπ_s hns.2.1]; exact Relation.EqvGen.refl _
      · rw [hu', hπ2, hπ_s hns.2.2.1]; exact Relation.EqvGen.refl _
      · rw [hu', hπ3, hπ_s hns.2.2.2]; exact Relation.EqvGen.refl _

theorem contractSimpleEdge_isClosed (hM : M.IsClosed)
    (hnonloop : ¬ M.SameVertex x (M.t0 x))
    (hdeg1 : M.t1 x ≠ M.t2 x) (hdeg2 : M.t1 (M.t0 x) ≠ M.t2 (M.t0 x)) :
    (M.contractSimpleEdge hM x hnonloop hdeg1 hdeg2).IsClosed := by
  let M' := M.contractSimpleEdge hM x hnonloop hdeg1 hdeg2
  have hns := not_sameEdge_t1_of_deg hM hnonloop hdeg1 hdeg2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact Nat.pos_of_ne_zero fun h0 =>
      Fin.elim0 (h0 ▸ M.contractFlag hM x (M.t1 x) hns.1)
  · intro i
    refine ⟨?_, ?_, ?_⟩
    · apply M.contractVal_injective hM x
      rw [contractSimpleEdge_val_t0, contractSimpleEdge_val_t0, hM.t0_t0]
    · apply M.contractVal_injective hM x
      rw [contractSimpleEdge_val_t1, contractSimpleEdge_val_t1,
          contractT1Raw_invol hM (M.contractVal_not_sameEdge hM x i)]
    · apply M.contractVal_injective hM x
      rw [contractSimpleEdge_val_t2, contractSimpleEdge_val_t2, hM.t2_t2]
  · intro i
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have hv := congrArg (M.contractVal hM x) h
      rw [contractSimpleEdge_val_t0] at hv
      exact hM.t0_ne _ hv
    · intro h
      have hv := congrArg (M.contractVal hM x) h
      rw [contractSimpleEdge_val_t1] at hv
      exact contractT1Raw_ne hM _ hv
    · intro h
      have hv := congrArg (M.contractVal hM x) h
      rw [contractSimpleEdge_val_t2] at hv
      exact hM.t2_ne _ hv
  · intro i
    refine ⟨?_, ?_⟩
    · apply M.contractVal_injective hM x
      rw [contractSimpleEdge_val_t0, contractSimpleEdge_val_t2, contractSimpleEdge_val_t2, contractSimpleEdge_val_t0,
          hM.t0_t2]
    · intro h
      have hv := congrArg (M.contractVal hM x) h
      rw [contractSimpleEdge_val_t0, contractSimpleEdge_val_t2] at hv
      exact hM.t0_ne_t2 _ hv
  · -- Connectedness via `contractRetract`
    intro i j
    have hstep_to : ∀ u v, M.step u v →
        Relation.EqvGen M'.step
          (contractRetract M hM x hnonloop hdeg1 hdeg2 u)
          (contractRetract M hM x hnonloop hdeg1 hdeg2 v) := by
      intro u v huv
      rcases huv with rfl | rfl | rfl
      · exact (contractRetract_fStep hM hnonloop hdeg1 hdeg2 (Or.inl rfl)).mono
          fun _ _ h => h.elim Or.inl (fun h' => Or.inr (Or.inl h'))
      · exact (contractRetract_fStep hM hnonloop hdeg1 hdeg2 (Or.inr rfl)).mono
          fun _ _ h => h.elim Or.inl (fun h' => Or.inr (Or.inl h'))
      · by_cases hu : ¬ M.SameEdge x u
        · have hu2 : ¬ M.SameEdge x (M.t2 u) := fun h => hu (h.trans (M.sameEdge_t2 u).symm)
          have h2 : M'.t2 (M.contractFlag hM x u hu) = M.contractFlag hM x (M.t2 u) hu2 := by
            apply M.contractVal_injective hM x
            rw [contractSimpleEdge_val_t2, contractVal_contractFlag, contractVal_contractFlag]
          rw [contractRetract_of_not_sameEdge hM hnonloop hdeg1 hdeg2 hu,
              contractRetract_of_not_sameEdge hM hnonloop hdeg1 hdeg2 hu2]
          exact Relation.EqvGen.rel _ _ (Or.inr (Or.inr h2.symm))
        · push Not at hu
          have ⟨hπ0, hπ1, hπ2, hπ3⟩ := contractRetract_eq_of_edge hM hnonloop hdeg1 hdeg2
          have ⟨hac, hbd⟩ := contractSimpleEdge_sameVertex_ac hM hnonloop hdeg1 hdeg2
          have hv2s : ∀ a b, M'.SameVertex a b → Relation.EqvGen M'.step a b := fun a b h =>
            (sameVertex_iff_eqvGen.mp h).mono fun _ _ h' => Or.inr h'
          have h202 : M.t2 (M.t0 (M.t2 x)) = M.t0 x := by rw [hM.t0_t2, hM.t2_t2]
          rw [sameEdge_iff hM] at hu
          rcases hu with hu' | hu' | hu' | hu'
          · rw [hu', hπ0, hπ2]; exact hv2s _ _ hac
          · rw [hu', hπ1, ← hM.t0_t2, hπ3]; exact hv2s _ _ hbd
          · rw [hu', hπ2, hM.t2_t2, hπ0]; exact (hv2s _ _ hac).symm
          · rw [hu', hπ3, h202, hπ1]; exact (hv2s _ _ hbd).symm
    have hconn := eqvGen_map_eqvGen (contractRetract M hM x hnonloop hdeg1 hdeg2) hstep_to
      (hM.connected (M.contractVal hM x i) (M.contractVal hM x j))
    rwa [contractRetract_surv, contractRetract_surv] at hconn

/-- Every face relation on surviving flags is preserved identically by `contractSimpleEdge`. -/
theorem contractSimpleEdge_sameFace_iff (hM : M.IsClosed)
    (hnonloop : ¬ M.SameVertex x (M.t0 x))
    (hdeg1 : M.t1 x ≠ M.t2 x) (hdeg2 : M.t1 (M.t0 x) ≠ M.t2 (M.t0 x))
    (i j : Fin (M.contractSimpleEdge hM x hnonloop hdeg1 hdeg2).F) :
    (M.contractSimpleEdge hM x hnonloop hdeg1 hdeg2).SameFace i j ↔
      M.SameFace (M.contractVal hM x i) (M.contractVal hM x j) := by
  let M' := M.contractSimpleEdge hM x hnonloop hdeg1 hdeg2
  constructor
  · intro h
    rw [sameFace_iff_eqvGen] at h ⊢
    refine eqvGen_map_eqvGen (M.contractVal hM x) (fun a b hab => ?_) h
    rcases hab with rfl | rfl
    · rw [contractSimpleEdge_val_t0]; exact Relation.EqvGen.rel _ _ (Or.inl rfl)
    · rw [contractSimpleEdge_val_t1]
      unfold contractT1Raw
      split_ifs with h1 h2 h3 h4
      · rw [h1]; exact sameFace_iff_eqvGen.mp
          (((M.sameFace_t1 x).symm.trans (M.sameFace_t0 x)).trans (M.sameFace_t1 (M.t0 x)))
      · rw [h2]; exact sameFace_iff_eqvGen.mp
          (((M.sameFace_t1 (M.t0 x)).symm.trans (M.sameFace_t0 x).symm).trans (M.sameFace_t1 x))
      · rw [h3]; exact sameFace_iff_eqvGen.mp
          (((M.sameFace_t1 (M.t2 x)).symm.trans (M.sameFace_t0 (M.t2 x))).trans (M.sameFace_t1 _))
      · rw [h4]; exact sameFace_iff_eqvGen.mp
          (((M.sameFace_t1 (M.t0 (M.t2 x))).symm.trans (M.sameFace_t0 (M.t2 x)).symm).trans (M.sameFace_t1 (M.t2 x)))
      · exact Relation.EqvGen.rel _ _ (Or.inr rfl)
  · intro h
    rw [sameFace_iff_eqvGen] at h ⊢
    have h' := eqvGen_map_eqvGen (contractRetract M hM x hnonloop hdeg1 hdeg2)
      (fun _ _ huv => contractRetract_fStep hM hnonloop hdeg1 hdeg2 huv) h
    rwa [contractRetract_surv, contractRetract_surv] at h'

/-- Vertex equivalence in `M.contractSimpleEdge`: two surviving flags are at the same vertex iff they
were at the same vertex in `M`, or both belonged to `{V(x), V(τ₀ x)}`. -/
theorem contractSimpleEdge_sameVertex_iff (hM : M.IsClosed)
    (hnonloop : ¬ M.SameVertex x (M.t0 x))
    (hdeg1 : M.t1 x ≠ M.t2 x) (hdeg2 : M.t1 (M.t0 x) ≠ M.t2 (M.t0 x))
    (i j : Fin (M.contractSimpleEdge hM x hnonloop hdeg1 hdeg2).F) :
    (M.contractSimpleEdge hM x hnonloop hdeg1 hdeg2).SameVertex i j ↔
      M.SameVertex (M.contractVal hM x i) (M.contractVal hM x j) ∨
      ((M.SameVertex x (M.contractVal hM x i) ∨ M.SameVertex (M.t0 x) (M.contractVal hM x i)) ∧
       (M.SameVertex x (M.contractVal hM x j) ∨ M.SameVertex (M.t0 x) (M.contractVal hM x j))) := by
  classical
  let M' := M.contractSimpleEdge hM x hnonloop hdeg1 hdeg2
  have hns := not_sameEdge_t1_of_deg hM hnonloop hdeg1 hdeg2
  let cls : Fin M'.F → Quot M.vStep := fun k =>
    let z := M.contractVal hM x k
    if M.SameVertex (M.t0 x) z then Quot.mk M.vStep x else Quot.mk M.vStep z
  have hcls_inv : ∀ a b, M'.vStep a b → cls a = cls b := by
    intro a b hab
    rcases hab with rfl | rfl
    · dsimp only [cls]
      rw [contractSimpleEdge_val_t1]
      unfold contractT1Raw
      by_cases h1 : M.contractVal hM x a = M.t1 x
      · rw [h1]
        have hv1 : ¬ M.SameVertex (M.t0 x) (M.t1 x) := fun h =>
          hnonloop ((M.sameVertex_t1 x).trans h.symm)
        have hv2 : M.SameVertex (M.t0 x) (M.t1 (M.t0 x)) := M.sameVertex_t1 (M.t0 x)
        simp only [↓reduceIte, hv1, hv2]; exact (M.sameVertex_t1 x).symm
      · by_cases h2 : M.contractVal hM x a = M.t1 (M.t0 x)
        · have hne1 : M.t1 (M.t0 x) ≠ M.t1 x := fun h => h1 (h2.trans h)
          rw [h2]
          have hv1 : M.SameVertex (M.t0 x) (M.t1 (M.t0 x)) := M.sameVertex_t1 (M.t0 x)
          have hv2 : ¬ M.SameVertex (M.t0 x) (M.t1 x) := fun h =>
            hnonloop ((M.sameVertex_t1 x).trans h.symm)
          simp only [hne1, ↓reduceIte, hv1, hv2]; exact M.sameVertex_t1 x
        · by_cases h3 : M.contractVal hM x a = M.t1 (M.t2 x)
          · have hne1 : M.t1 (M.t2 x) ≠ M.t1 x := fun h => h1 (h3.trans h)
            have hne2 : M.t1 (M.t2 x) ≠ M.t1 (M.t0 x) := fun h => h2 (h3.trans h)
            rw [h3]
            have hv1 : ¬ M.SameVertex (M.t0 x) (M.t1 (M.t2 x)) := fun h =>
              hnonloop (((M.sameVertex_t2 x).trans (M.sameVertex_t1 (M.t2 x))).trans h.symm)
            have hv2 : M.SameVertex (M.t0 x) (M.t1 (M.t0 (M.t2 x))) := by
              rw [hM.t0_t2]; exact (M.sameVertex_t2 (M.t0 x)).trans (M.sameVertex_t1 _)
            simp only [hne1, hne2, ↓reduceIte, hv1, hv2]
            exact ((M.sameVertex_t2 x).trans (M.sameVertex_t1 _)).symm
          · by_cases h4 : M.contractVal hM x a = M.t1 (M.t0 (M.t2 x))
            · have hne1 : M.t1 (M.t0 (M.t2 x)) ≠ M.t1 x := fun h => h1 (h4.trans h)
              have hne2 : M.t1 (M.t0 (M.t2 x)) ≠ M.t1 (M.t0 x) := fun h => h2 (h4.trans h)
              have hne3 : M.t1 (M.t0 (M.t2 x)) ≠ M.t1 (M.t2 x) := fun h => h3 (h4.trans h)
              rw [h4]
              have hv1 : M.SameVertex (M.t0 x) (M.t1 (M.t0 (M.t2 x))) := by
                rw [hM.t0_t2]; exact (M.sameVertex_t2 (M.t0 x)).trans (M.sameVertex_t1 _)
              have hv2 : ¬ M.SameVertex (M.t0 x) (M.t1 (M.t2 x)) := fun h =>
                hnonloop (((M.sameVertex_t2 x).trans (M.sameVertex_t1 (M.t2 x))).trans h.symm)
              simp only [hne1, hne2, hne3, ↓reduceIte, hv1, hv2]
              exact (M.sameVertex_t2 x).trans (M.sameVertex_t1 _)
            · have hsv : M.SameVertex (M.contractVal hM x a) (M.t1 (M.contractVal hM x a)) :=
                M.sameVertex_t1 _
              simp only [h1, h2, h3, h4, ↓reduceIte]
              by_cases h0 : M.SameVertex (M.t0 x) (M.contractVal hM x a)
              · have h0' : M.SameVertex (M.t0 x) (M.t1 (M.contractVal hM x a)) := h0.trans hsv
                simp [h0, h0']
              · have h0' : ¬ M.SameVertex (M.t0 x) (M.t1 (M.contractVal hM x a)) := fun h =>
                  h0 (h.trans hsv.symm)
                simp only [h0, h0', ↓reduceIte]; exact hsv
    · dsimp only [cls]
      rw [contractSimpleEdge_val_t2]
      have hsv : M.SameVertex (M.contractVal hM x a) (M.t2 (M.contractVal hM x a)) :=
        M.sameVertex_t2 _
      by_cases h0 : M.SameVertex (M.t0 x) (M.contractVal hM x a)
      · have h0' : M.SameVertex (M.t0 x) (M.t2 (M.contractVal hM x a)) := h0.trans hsv
        simp [h0, h0']
      · have h0' : ¬ M.SameVertex (M.t0 x) (M.t2 (M.contractVal hM x a)) := fun h =>
          h0 (h.trans hsv.symm)
        simp only [h0, h0', ↓reduceIte]; exact hsv
  constructor
  · intro hij
    have hcl := eqvGen_cls_eq cls hcls_inv (sameVertex_iff_eqvGen.mp hij)
    dsimp only [cls] at hcl
    split_ifs at hcl with hi hj hj
    · exact Or.inr ⟨Or.inr hi, Or.inr hj⟩
    · exact Or.inr ⟨Or.inr hi, Or.inl hcl⟩
    · exact Or.inr ⟨Or.inl hcl.symm, Or.inr hj⟩
    · exact Or.inl hcl
  · have ht1_ab : M'.SameVertex (M.contractFlag hM x (M.t1 x) hns.1)
        (M.contractFlag hM x (M.t1 (M.t0 x)) hns.2.1) := by
      have h : M'.t1 (M.contractFlag hM x (M.t1 x) hns.1) =
          M.contractFlag hM x (M.t1 (M.t0 x)) hns.2.1 := by
        apply M.contractVal_injective hM x
        rw [contractSimpleEdge_val_t1, contractVal_contractFlag, contractVal_contractFlag]
        simp [contractT1Raw]
      rw [← h]; exact M'.sameVertex_t1 _
    rintro (hsv | ⟨hi, hj⟩)
    · by_cases hix : M.SameVertex x (M.contractVal hM x i)
      · exact (contractSimpleEdge_sameVertex_endpoint hM hnonloop hdeg1 hdeg2 x (Or.inl rfl) i hix hns.1).trans
          (contractSimpleEdge_sameVertex_endpoint hM hnonloop hdeg1 hdeg2 x (Or.inl rfl) j (hix.trans hsv) hns.1).symm
      · by_cases hit0 : M.SameVertex (M.t0 x) (M.contractVal hM x i)
        · exact (contractSimpleEdge_sameVertex_endpoint hM hnonloop hdeg1 hdeg2 (M.t0 x) (Or.inr rfl) i hit0 hns.2.1).trans
            (contractSimpleEdge_sameVertex_endpoint hM hnonloop hdeg1 hdeg2 (M.t0 x) (Or.inr rfl) j (hit0.trans hsv) hns.2.1).symm
        · -- Neither `i` nor `j` is in `V(x)` or `V(t0 x)`, so `vStep` is unchanged on their vertex.
          have hwalk : ∀ u w : Fin M.F, Relation.EqvGen M.vStep u w →
              ¬ M.SameVertex x u → ¬ M.SameVertex (M.t0 x) u →
              ∀ (hu : ¬ M.SameEdge x u) (hw : ¬ M.SameEdge x w),
                Relation.EqvGen M'.vStep (M.contractFlag hM x u hu) (M.contractFlag hM x w hw) := by
            intro u w hw
            induction hw with
            | refl _ => intro _ _ _ _; exact Relation.EqvGen.refl _
            | symm a b hab ih =>
              intro hb1 hb2 hb ha
              have hvb : M.SameVertex a b := Quot.eqvGen_sound hab
              exact (ih (fun h => hb1 (h.trans hvb)) (fun h => hb2 (h.trans hvb)) ha hb).symm
            | trans a b c hab _ ih1 ih2 =>
              intro ha1 ha2 ha hc
              have hvb : M.SameVertex a b := Quot.eqvGen_sound hab
              have hb1 : ¬ M.SameVertex x b := fun h => ha1 (h.trans hvb.symm)
              have hb2 : ¬ M.SameVertex (M.t0 x) b := fun h => ha2 (h.trans hvb.symm)
              have hb : ¬ M.SameEdge x b := by
                rw [sameEdge_iff hM]
                rintro (hb' | hb' | hb' | hb')
                · exact hb1 (by rw [hb']; exact M.sameVertex_refl x)
                · exact hb2 (by rw [hb']; exact M.sameVertex_refl _)
                · exact hb1 (by rw [hb']; exact M.sameVertex_t2 x)
                · exact hb2 (by rw [hb', hM.t0_t2]; exact M.sameVertex_t2 (M.t0 x))
              exact Relation.EqvGen.trans _ _ _ (ih1 ha1 ha2 ha hb) (ih2 hb1 hb2 hb hc)
            | rel a b hab =>
              intro ha1 ha2 ha hb
              rcases hab with rfl | rfl
              · have h1 : a ≠ M.t1 x := fun h => ha1 (by rw [h]; exact M.sameVertex_t1 x)
                have h2 : a ≠ M.t1 (M.t0 x) := fun h => ha2 (by rw [h]; exact M.sameVertex_t1 _)
                have h3 : a ≠ M.t1 (M.t2 x) := fun h => ha1 (by rw [h]; exact (M.sameVertex_t2 x).trans (M.sameVertex_t1 _))
                have h4 : a ≠ M.t1 (M.t0 (M.t2 x)) := fun h => ha2 (by
                  rw [h, hM.t0_t2]; exact (M.sameVertex_t2 (M.t0 x)).trans (M.sameVertex_t1 _))
                have ht1 : M'.t1 (M.contractFlag hM x a ha) = M.contractFlag hM x (M.t1 a) hb := by
                  apply M.contractVal_injective hM x
                  rw [contractSimpleEdge_val_t1, contractVal_contractFlag, contractVal_contractFlag]
                  simp [contractT1Raw, h1, h2, h3, h4]
                exact Relation.EqvGen.rel _ _ (Or.inl ht1.symm)
              · have ht2 : M'.t2 (M.contractFlag hM x a ha) = M.contractFlag hM x (M.t2 a) hb := by
                  apply M.contractVal_injective hM x
                  rw [contractSimpleEdge_val_t2, contractVal_contractFlag, contractVal_contractFlag]
                exact Relation.EqvGen.rel _ _ (Or.inr ht2.symm)
          have hres := hwalk _ _ (sameVertex_iff_eqvGen.mp hsv) hix hit0
            (M.contractVal_not_sameEdge hM x i) (M.contractVal_not_sameEdge hM x j)
          rw [contractFlag_contractVal, contractFlag_contractVal] at hres
          exact sameVertex_iff_eqvGen.mpr hres
    · have hci : M'.SameVertex i (M.contractFlag hM x (M.t1 x) hns.1) := by
        rcases hi with h1 | h2
        · exact contractSimpleEdge_sameVertex_endpoint hM hnonloop hdeg1 hdeg2 x (Or.inl rfl) i h1 hns.1
        · exact (contractSimpleEdge_sameVertex_endpoint hM hnonloop hdeg1 hdeg2 (M.t0 x) (Or.inr rfl) i h2 hns.2.1).trans ht1_ab.symm
      have hcj : M'.SameVertex j (M.contractFlag hM x (M.t1 x) hns.1) := by
        rcases hj with h1 | h2
        · exact contractSimpleEdge_sameVertex_endpoint hM hnonloop hdeg1 hdeg2 x (Or.inl rfl) j h1 hns.1
        · exact (contractSimpleEdge_sameVertex_endpoint hM hnonloop hdeg1 hdeg2 (M.t0 x) (Or.inr rfl) j h2 hns.2.1).trans ht1_ab.symm
      exact hci.trans hcj.symm

/-- `contractSimpleEdge` preserves the Euler characteristic (`V' = V - 1`, `E' = E - 1`, `F' = F`). -/
theorem contractSimpleEdge_eulerChar (hM : M.IsClosed)
    (hnonloop : ¬ M.SameVertex x (M.t0 x))
    (hdeg1 : M.t1 x ≠ M.t2 x) (hdeg2 : M.t1 (M.t0 x) ≠ M.t2 (M.t0 x)) :
    (M.contractSimpleEdge hM x hnonloop hdeg1 hdeg2).eulerChar = M.eulerChar := by
  classical
  let M' := M.contractSimpleEdge hM x hnonloop hdeg1 hdeg2
  have hM' := contractSimpleEdge_isClosed hM hnonloop hdeg1 hdeg2
  have hns := not_sameEdge_t1_of_deg hM hnonloop hdeg1 hdeg2
  -- Edges: `E' + 1 = E`.
  have hE : Nat.card (Quot M'.eStep) + 1 = Nat.card (Quot M.eStep) := by
    have h1 := M.F_eq_four_mul_edges hM
    have h2 := M'.F_eq_four_mul_edges hM'
    have hF : M'.F = M.F - 4 := rfl
    have hFge : 4 ≤ M.F := by
      have : 0 < M'.F := hM'.F_pos; omega
    omega
  -- Faces: `F' = F`.
  have hF : Nat.card (Quot M'.fStep) = Nat.card (Quot M.fStep) := by
    refine card_quot_eq_of_cls (fun i => Quot.mk M.fStep (M.contractVal hM x i)) ?_ ?_ ?_
    · intro q
      obtain ⟨z, rfl⟩ := Quot.exists_rep q
      by_cases hz : ¬ M.SameEdge x z
      · exact ⟨M.contractFlag hM x z hz, by dsimp only; rw [contractVal_contractFlag]⟩
      · push Not at hz
        rw [sameEdge_iff hM] at hz
        rcases hz with hz' | hz' | hz' | hz'
        · exact ⟨M.contractFlag hM x (M.t1 x) hns.1, by dsimp only; rw [contractVal_contractFlag, hz']; exact (M.sameFace_t1 x).symm⟩
        · exact ⟨M.contractFlag hM x (M.t1 (M.t0 x)) hns.2.1, by dsimp only; rw [contractVal_contractFlag, hz']; exact (M.sameFace_t1 _).symm⟩
        · exact ⟨M.contractFlag hM x (M.t1 (M.t2 x)) hns.2.2.1, by dsimp only; rw [contractVal_contractFlag, hz']; exact (M.sameFace_t1 _).symm⟩
        · exact ⟨M.contractFlag hM x (M.t1 (M.t0 (M.t2 x))) hns.2.2.2, by dsimp only; rw [contractVal_contractFlag, hz']; exact (M.sameFace_t1 _).symm⟩
    · intro a b hab
      exact (contractSimpleEdge_sameFace_iff hM hnonloop hdeg1 hdeg2 a b).mp (Quot.sound hab)
    · intro a b hab
      exact sameFace_iff_eqvGen.mp ((contractSimpleEdge_sameFace_iff hM hnonloop hdeg1 hdeg2 a b).mpr hab)
  -- Vertices: `V' + 1 = V`.
  have hV : Nat.card (Quot M'.vStep) + 1 = Nat.card (Quot M.vStep) := by
    let cls : Fin M'.F → {q : Quot M.vStep // q ≠ Quot.mk M.vStep (M.t0 x)} := fun i =>
      let z := M.contractVal hM x i
      if h : M.SameVertex (M.t0 x) z then ⟨Quot.mk M.vStep x, hnonloop⟩
      else ⟨Quot.mk M.vStep z, fun heq => h heq.symm⟩
    have hV' : Nat.card (Quot M'.vStep) =
        Nat.card {q : Quot M.vStep // q ≠ Quot.mk M.vStep (M.t0 x)} := by
      refine card_quot_eq_of_cls cls ?_ ?_ ?_
      · rintro ⟨q, hq⟩
        obtain ⟨z, rfl⟩ := Quot.exists_rep q
        by_cases hz : ¬ M.SameEdge x z
        · refine ⟨M.contractFlag hM x z hz, Subtype.ext ?_⟩
          have hne : ¬ M.SameVertex (M.t0 x) z := fun h => hq h.symm
          simp [cls, hne]
        · push Not at hz
          rw [sameEdge_iff hM] at hz
          rcases hz with hz' | hz' | hz' | hz'
          · refine ⟨M.contractFlag hM x (M.t1 x) hns.1, Subtype.ext ?_⟩
            have hne : ¬ M.SameVertex (M.t0 x) (M.t1 x) := fun h =>
              hnonloop ((M.sameVertex_t1 x).trans h.symm)
            simp only [cls, contractVal_contractFlag, hne, ↓reduceDIte, hz']
            exact (M.sameVertex_t1 x).symm
          · exact absurd (by rw [hz']) hq
          · refine ⟨M.contractFlag hM x (M.t1 x) hns.1, Subtype.ext ?_⟩
            have hne : ¬ M.SameVertex (M.t0 x) (M.t1 x) := fun h =>
              hnonloop ((M.sameVertex_t1 x).trans h.symm)
            simp only [cls, contractVal_contractFlag, hne, ↓reduceDIte, hz']
            exact (M.sameVertex_t1 x).symm.trans (M.sameVertex_t2 x)
          · exfalso; apply hq; rw [hz', hM.t0_t2]; exact (M.sameVertex_t2 (M.t0 x)).symm
      · intro a b hab
        have hsv := (contractSimpleEdge_sameVertex_iff hM hnonloop hdeg1 hdeg2 a b).mp (Quot.sound hab)
        apply Subtype.ext
        dsimp only [cls]
        split_ifs with ha hb hb
        · rfl
        · rcases hsv with h | ⟨_, h1 | h2⟩
          · exact absurd (ha.trans h) hb
          · exact h1
          · exact absurd h2 hb
        · rcases hsv with h | ⟨h1 | h2, _⟩
          · exact absurd (hb.trans h.symm) ha
          · exact h1.symm
          · exact absurd h2 ha
        · rcases hsv with h | ⟨h1 | h2, h3 | h4⟩
          · exact h
          · exact h1.symm.trans h3
          · exact absurd h4 hb
          · exact absurd h2 ha
          · exact absurd h2 ha
      · intro a b hab
        have hval := congrArg Subtype.val hab
        dsimp only [cls] at hval
        refine sameVertex_iff_eqvGen.mp
          ((contractSimpleEdge_sameVertex_iff hM hnonloop hdeg1 hdeg2 a b).mpr ?_)
        split_ifs at hval with ha hb hb
        · exact Or.inr ⟨Or.inr ha, Or.inr hb⟩
        · exact Or.inr ⟨Or.inr ha, Or.inl hval⟩
        · exact Or.inr ⟨Or.inl hval.symm, Or.inr hb⟩
        · exact Or.inl hval
    have : Fintype (Quot M.vStep) := Fintype.ofFinite _
    have hsum := Fintype.card_subtype_compl (p := fun q : Quot M.vStep => q = Quot.mk M.vStep (M.t0 x))
    have hone : Fintype.card {q : Quot M.vStep // q = Quot.mk M.vStep (M.t0 x)} = 1 :=
      Fintype.card_unique
    rw [hV', Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hsum, hone]
    have hpos : 0 < Fintype.card (Quot M.vStep) :=
      Fintype.card_pos_iff.mpr ⟨Quot.mk M.vStep x⟩
    omega
  unfold eulerChar
  dsimp only [M'] at hV hE hF
  omega

/-- Contracting a non-loop edge preserves the minimum-degree-2 condition `∀ z, τ₁ z ≠ τ₂ z`. -/
theorem contractSimpleEdge_deg_ge_two (hM : M.IsClosed)
    (hnonloop : ¬ M.SameVertex x (M.t0 x))
    (hdeg1 : M.t1 x ≠ M.t2 x) (hdeg2 : M.t1 (M.t0 x) ≠ M.t2 (M.t0 x))
    (hdeg : ∀ z, M.t1 z ≠ M.t2 z)
    (i : Fin (M.contractSimpleEdge hM x hnonloop hdeg1 hdeg2).F) :
    (M.contractSimpleEdge hM x hnonloop hdeg1 hdeg2).t1 i ≠
      (M.contractSimpleEdge hM x hnonloop hdeg1 hdeg2).t2 i := by
  intro heq
  have hv := congrArg (M.contractVal hM x) heq
  rw [contractSimpleEdge_val_t1, contractSimpleEdge_val_t2] at hv
  unfold contractT1Raw at hv
  split_ifs at hv with h1 h2 h3 h4
  · rw [h1] at hv
    exact hnonloop (((M.sameVertex_t1 x).trans (M.sameVertex_t2 _)).trans (by rw [← hv]; exact (M.sameVertex_t1 _).symm))
  · rw [h2] at hv
    exact hnonloop ((M.sameVertex_t1 x).trans (by rw [hv]; exact ((M.sameVertex_t1 (M.t0 x)).trans (M.sameVertex_t2 _)).symm))
  · rw [h3] at hv
    have hsv1 : M.SameVertex x (M.t2 (M.t1 (M.t2 x))) :=
      ((M.sameVertex_t2 x).trans (M.sameVertex_t1 _)).trans (M.sameVertex_t2 _)
    have hsv2 : M.SameVertex (M.t0 x) (M.t1 (M.t0 (M.t2 x))) := by
      rw [hM.t0_t2]; exact (M.sameVertex_t2 (M.t0 x)).trans (M.sameVertex_t1 _)
    exact hnonloop (hsv1.trans (by rw [← hv]; exact hsv2.symm))
  · rw [h4] at hv
    have hsv1 : M.SameVertex x (M.t1 (M.t2 x)) :=
      (M.sameVertex_t2 x).trans (M.sameVertex_t1 _)
    have hsv2 : M.SameVertex (M.t0 x) (M.t2 (M.t1 (M.t0 (M.t2 x)))) := by
      rw [hM.t0_t2]; exact ((M.sameVertex_t2 (M.t0 x)).trans (M.sameVertex_t1 _)).trans (M.sameVertex_t2 _)
    exact hnonloop (hsv1.trans (by rw [hv]; exact hsv2.symm))
  · exact hdeg _ hv

/-- On a face not containing the contracted edge, `faceStep` is completely unchanged. -/
theorem contractSimpleEdge_faceStep_untouched (hM : M.IsClosed)
    (hnonloop : ¬ M.SameVertex x (M.t0 x))
    (hdeg1 : M.t1 x ≠ M.t2 x) (hdeg2 : M.t1 (M.t0 x) ≠ M.t2 (M.t0 x))
    {i : Fin (M.contractSimpleEdge hM x hnonloop hdeg1 hdeg2).F}
    (hf1 : ¬ M.SameFace x (M.contractVal hM x i))
    (hf2 : ¬ M.SameFace (M.t2 x) (M.contractVal hM x i)) :
    M.contractVal hM x ((M.contractSimpleEdge hM x hnonloop hdeg1 hdeg2).faceStep i) =
      M.faceStep (M.contractVal hM x i) := by
  let z := M.contractVal hM x i
  have h1 : M.t0 z ≠ M.t1 x := fun h => hf1 ((M.sameFace_t1 x).trans (by rw [← h]; exact (M.sameFace_t0 z).symm))
  have h2 : M.t0 z ≠ M.t1 (M.t0 x) := fun h =>
    hf1 (((M.sameFace_t0 x).trans (M.sameFace_t1 (M.t0 x))).trans (by rw [← h]; exact (M.sameFace_t0 z).symm))
  have h3 : M.t0 z ≠ M.t1 (M.t2 x) := fun h =>
    hf2 ((M.sameFace_t1 (M.t2 x)).trans (by rw [← h]; exact (M.sameFace_t0 z).symm))
  have h4 : M.t0 z ≠ M.t1 (M.t0 (M.t2 x)) := fun h =>
    hf2 (((M.sameFace_t0 (M.t2 x)).trans (M.sameFace_t1 _)).trans (by rw [← h]; exact (M.sameFace_t0 z).symm))
  change M.contractVal hM x ((M.contractSimpleEdge hM x hnonloop hdeg1 hdeg2).t1
    ((M.contractSimpleEdge hM x hnonloop hdeg1 hdeg2).t0 i)) = M.t1 (M.t0 z)
  rw [contractSimpleEdge_val_t1, contractSimpleEdge_val_t0]
  dsimp only [z] at h1 h2 h3 h4 ⊢
  simp [contractT1Raw, h1, h2, h3, h4]

/-- On a face not containing the contracted edge, `faceStep^[n]` commutes with `contractVal`. -/
theorem contractSimpleEdge_faceStep_iterate_untouched (hM : M.IsClosed)
    (hnonloop : ¬ M.SameVertex x (M.t0 x))
    (hdeg1 : M.t1 x ≠ M.t2 x) (hdeg2 : M.t1 (M.t0 x) ≠ M.t2 (M.t0 x))
    {i : Fin (M.contractSimpleEdge hM x hnonloop hdeg1 hdeg2).F}
    (hf1 : ¬ M.SameFace x (M.contractVal hM x i))
    (hf2 : ¬ M.SameFace (M.t2 x) (M.contractVal hM x i)) (n : ℕ) :
    M.contractVal hM x ((M.contractSimpleEdge hM x hnonloop hdeg1 hdeg2).faceStep^[n] i) =
      M.faceStep^[n] (M.contractVal hM x i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hsf := M.sameFace_faceStep_iterate (M.contractVal hM x i) n
    rw [contractSimpleEdge_faceStep_untouched hM hnonloop hdeg1 hdeg2
        (by rw [ih]; exact fun h => hf1 (h.trans hsf.symm))
        (by rw [ih]; exact fun h => hf2 (h.trans hsf.symm)), ih]

/-- On a face not containing the contracted edge, `faceLength` is unchanged. -/
theorem contractSimpleEdge_faceLength_untouched (hM : M.IsClosed)
    (hnonloop : ¬ M.SameVertex x (M.t0 x))
    (hdeg1 : M.t1 x ≠ M.t2 x) (hdeg2 : M.t1 (M.t0 x) ≠ M.t2 (M.t0 x))
    {i : Fin (M.contractSimpleEdge hM x hnonloop hdeg1 hdeg2).F}
    (hf1 : ¬ M.SameFace x (M.contractVal hM x i))
    (hf2 : ¬ M.SameFace (M.t2 x) (M.contractVal hM x i)) :
    (M.contractSimpleEdge hM x hnonloop hdeg1 hdeg2).faceLength i =
      M.faceLength (M.contractVal hM x i) := by
  unfold faceLength
  rw [Function.minimalPeriod_eq_minimalPeriod_iff]
  intro n
  change (M.contractSimpleEdge hM x hnonloop hdeg1 hdeg2).faceStep^[n] i = i ↔
    M.faceStep^[n] (M.contractVal hM x i) = M.contractVal hM x i
  rw [← (M.contractVal_injective hM x).eq_iff,
      contractSimpleEdge_faceStep_iterate_untouched hM hnonloop hdeg1 hdeg2 hf1 hf2 n]

end ContractEdge

end Map

/-! ## Lifting `contractSimpleEdge` to `NodeMap` -/

namespace NodeMap

/-- Contract a non-loop edge of `x` whose `τ₀ x` endpoint is unlabeled (`M.lab (M.t0 x) = none`),
keeping the label of `x` on the merged vertex. -/
noncomputable abbrev contractSimpleEdge (M : NodeMap) (hM : M.IsClosed) (x : Fin M.F)
    (hnonloop : ¬ M.SameVertex x (M.t0 x))
    (hdeg1 : M.t1 x ≠ M.t2 x) (hdeg2 : M.t1 (M.t0 x) ≠ M.t2 (M.t0 x)) : NodeMap where
  toMap := M.toMap.contractSimpleEdge hM x hnonloop hdeg1 hdeg2
  lab i :=
    let z := M.toMap.contractVal hM x i
    if Classical.dec (M.SameVertex (M.t0 x) z) |>.decide then M.lab x else M.lab z

private theorem lab_eq_of_sameVertex_nm {M : NodeMap} (hM : M.IsValid) {a b : Fin M.F}
    (h : M.SameVertex a b) : M.lab a = M.lab b := by
  rw [Map.sameVertex_iff_eqvGen] at h
  induction h with
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  | rel u v huv =>
    rcases huv with rfl | rfl
    · exact (hM.2.1 u).1.symm
    · exact (hM.2.1 u).2.symm

theorem contractSimpleEdge_isValid {M : NodeMap} (hM : M.IsValid) {x : Fin M.F}
    (hnonloop : ¬ M.SameVertex x (M.t0 x))
    (hdeg1 : M.t1 x ≠ M.t2 x) (hdeg2 : M.t1 (M.t0 x) ≠ M.t2 (M.t0 x)) :
    (M.contractSimpleEdge hM.1 x hnonloop hdeg1 hdeg2).IsValid := by
  classical
  let M' := M.contractSimpleEdge hM.1 x hnonloop hdeg1 hdeg2
  have hlab_eval : ∀ i : Fin M'.F, M'.lab i =
      if M.SameVertex (M.t0 x) (M.toMap.contractVal hM.1 x i) then M.lab x
      else M.lab (M.toMap.contractVal hM.1 x i) := by
    intro i; simp [M']
  have hlab_inv : ∀ a b : Fin M'.F, M'.SameVertex a b → M'.lab a = M'.lab b := by
    intro a b hab
    rw [hlab_eval, hlab_eval]
    have hsv := (Map.contractSimpleEdge_sameVertex_iff hM.1 hnonloop hdeg1 hdeg2 a b).mp hab
    split_ifs with ha hb hb
    · rfl
    · rcases hsv with h | ⟨_, h1 | h2⟩
      · exact absurd (ha.trans h) hb
      · exact lab_eq_of_sameVertex_nm hM h1
      · exact absurd h2 hb
    · rcases hsv with h | ⟨h1 | h2, _⟩
      · exact absurd (hb.trans h.symm) ha
      · exact (lab_eq_of_sameVertex_nm hM h1).symm
      · exact absurd h2 ha
    · rcases hsv with h | ⟨h1 | h2, h3 | h4⟩
      · exact lab_eq_of_sameVertex_nm hM h
      · exact (lab_eq_of_sameVertex_nm hM h1).symm.trans (lab_eq_of_sameVertex_nm hM h3)
      · exact absurd h4 hb
      · exact absurd h2 ha
      · exact absurd h2 ha
  refine ⟨Map.contractSimpleEdge_isClosed hM.1 hnonloop hdeg1 hdeg2, ?_, ?_⟩
  · intro i
    exact ⟨hlab_inv _ _ (M'.toMap.sameVertex_t1 i).symm,
           hlab_inv _ _ (M'.toMap.sameVertex_t2 i).symm⟩
  · intro a b v ha hb
    rw [hlab_eval] at ha hb
    refine (Map.contractSimpleEdge_sameVertex_iff hM.1 hnonloop hdeg1 hdeg2 a b).mpr ?_
    split_ifs at ha hb with h1 h2 h2
    · exact Or.inr ⟨Or.inr h1, Or.inr h2⟩
    · exact Or.inr ⟨Or.inr h1, Or.inl (hM.2.2 x _ v ha hb)⟩
    · exact Or.inr ⟨Or.inl (hM.2.2 x _ v hb ha), Or.inr h2⟩
    · exact Or.inl (hM.2.2 _ _ v ha hb)

theorem contractSimpleEdge_isNode_iff {M : NodeMap} (hM : M.IsValid) {x : Fin M.F}
    (hnonloop : ¬ M.SameVertex x (M.t0 x))
    (hdeg1 : M.t1 x ≠ M.t2 x) (hdeg2 : M.t1 (M.t0 x) ≠ M.t2 (M.t0 x))
    (hunlab : M.lab (M.t0 x) = none) (v : ℕ) :
    (M.contractSimpleEdge hM.1 x hnonloop hdeg1 hdeg2).IsNode v ↔ M.IsNode v := by
  classical
  have hns := Map.not_sameEdge_t1_of_deg hM.1 hnonloop hdeg1 hdeg2
  constructor
  · rintro ⟨i, hi⟩
    simp only [decide_eq_true_eq] at hi
    split_ifs at hi with h
    · exact ⟨x, hi⟩
    · exact ⟨M.toMap.contractVal hM.1 x i, hi⟩
  · rintro ⟨z, hz⟩
    by_cases hse : ¬ M.SameEdge x z
    · refine ⟨M.toMap.contractFlag hM.1 x z hse, ?_⟩
      simp only [Map.contractVal_contractFlag, decide_eq_true_eq]
      split_ifs with ht0
      · exfalso
        have := (lab_eq_of_sameVertex_nm hM ht0).symm.trans hunlab
        rw [hz] at this; cases this
      · exact hz
    · push Not at hse
      rw [Map.sameEdge_iff hM.1] at hse
      rcases hse with hz' | hz' | hz' | hz'
      · refine ⟨M.toMap.contractFlag hM.1 x (M.t1 x) hns.1, ?_⟩
        have hnot : ¬ M.SameVertex (M.t0 x) (M.t1 x) := fun h =>
          hnonloop ((M.toMap.sameVertex_t1 x).trans h.symm)
        simp only [Map.contractVal_contractFlag, decide_eq_true_eq, hnot, ↓reduceIte]
        rw [(hM.2.1 x).1, ← hz', hz]
      · rw [hz', hunlab] at hz; cases hz
      · refine ⟨M.toMap.contractFlag hM.1 x (M.t1 x) hns.1, ?_⟩
        have hnot : ¬ M.SameVertex (M.t0 x) (M.t1 x) := fun h =>
          hnonloop ((M.toMap.sameVertex_t1 x).trans h.symm)
        simp only [Map.contractVal_contractFlag, decide_eq_true_eq, hnot, ↓reduceIte]
        rw [(hM.2.1 x).1, ← (hM.2.1 x).2, ← hz', hz]
      · exfalso
        have hsv : M.SameVertex (M.t0 x) (M.t0 (M.t2 x)) := by
          rw [hM.1.t0_t2]; exact M.toMap.sameVertex_t2 (M.t0 x)
        have := (lab_eq_of_sameVertex_nm hM hsv).symm.trans hunlab
        rw [hz'] at hz; rw [hz] at this; cases this

/-- `AppearsAround` is preserved on every face not containing the contracted edge, provided the
absorbed endpoint `τ₀ x` is unlabeled. -/
theorem contractSimpleEdge_appearsAround_untouched {M : NodeMap} (hM : M.IsValid) {x : Fin M.F}
    (hnonloop : ¬ M.SameVertex x (M.t0 x))
    (hdeg1 : M.t1 x ≠ M.t2 x) (hdeg2 : M.t1 (M.t0 x) ≠ M.t2 (M.t0 x))
    (hunlab : M.lab (M.t0 x) = none)
    {f₀ : Fin (M.contractSimpleEdge hM.1 x hnonloop hdeg1 hdeg2).F}
    (hf1 : ¬ M.SameFace x (M.toMap.contractVal hM.1 x f₀))
    (hf2 : ¬ M.SameFace (M.t2 x) (M.toMap.contractVal hM.1 x f₀))
    {ω : List ℕ} (ha : M.AppearsAround (M.toMap.contractVal hM.1 x f₀) ω) :
    (M.contractSimpleEdge hM.1 x hnonloop hdeg1 hdeg2).AppearsAround f₀ ω := by
  classical
  let M' := M.contractSimpleEdge hM.1 x hnonloop hdeg1 hdeg2
  obtain ⟨f, hff, pos, hmono, hlt, hlab⟩ := ha
  have hnf1 : ¬ M.SameFace x f := fun h => hf1 (h.trans hff.symm)
  have hnf2 : ¬ M.SameFace (M.t2 x) f := fun h => hf2 (h.trans hff.symm)
  have hf_surv : ¬ M.SameEdge x f := by
    rw [Map.sameEdge_iff hM.1]
    rintro (hf | hf | hf | hf)
    · exact hnf1 (by rw [hf]; exact M.toMap.sameFace_refl x)
    · exact hnf1 (by rw [hf]; exact M.toMap.sameFace_t0 x)
    · exact hnf2 (by rw [hf]; exact M.toMap.sameFace_refl _)
    · exact hnf2 (by rw [hf]; exact M.toMap.sameFace_t0 _)
  let f' := M.toMap.contractFlag hM.1 x f hf_surv
  have hsf' : M'.SameFace f₀ f' := by
    refine (Map.contractSimpleEdge_sameFace_iff hM.1 hnonloop hdeg1 hdeg2 f₀ f').mpr ?_
    simpa [f'] using hff
  refine ⟨f', hsf', pos, hmono, ?_, ?_⟩
  · intro i
    have hfl := Map.contractSimpleEdge_faceLength_untouched hM.1 hnonloop hdeg1 hdeg2 (i := f')
      (by simpa [f'] using hnf1) (by simpa [f'] using hnf2)
    simpa [f', hfl] using hlt i
  · intro i
    have hiter := Map.contractSimpleEdge_faceStep_iterate_untouched hM.1 hnonloop hdeg1 hdeg2
      (i := f') (by simpa [f'] using hnf1) (by simpa [f'] using hnf2) (pos i)
    simp only [f', Map.contractVal_contractFlag] at hiter
    have hlab_i : M.lab (M.toMap.contractVal hM.1 x
        ((M.toMap.contractSimpleEdge hM.1 x hnonloop hdeg1 hdeg2).faceStep^[pos i] f')) = some ω[i] := by
      dsimp only [f']; rw [hiter]; exact hlab i
    have hnot_t0 : ¬ M.SameVertex (M.t0 x) (M.toMap.contractVal hM.1 x
        ((M.toMap.contractSimpleEdge hM.1 x hnonloop hdeg1 hdeg2).faceStep^[pos i] f')) := by
      intro hsv
      have heq := (lab_eq_of_sameVertex_nm hM hsv).symm.trans hunlab
      rw [hlab_i] at heq
      cases heq
    change (if (Classical.dec (M.SameVertex (M.t0 x) _)).decide then M.lab x else M.lab _) = some ω[i]
    rw [decide_eq_false hnot_t0]
    exact hlab_i

end NodeMap

end

end MinorDecomp
