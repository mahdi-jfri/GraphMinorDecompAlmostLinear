module

public import MinorDecomp.Maps.Basic
import Mathlib.Data.List.Rotate
import MinorDecomp.Wram.FastArithHook

/-!
# Faces, corners, vertex orbits, and cyclic order around faces

This file specializes `DihedralPair` (`MinorDecomp/Maps/Basic.lean`) to the faces (`τ₀, τ₁`) and
vertices (`τ₁, τ₂`) of a closed map:

- In a closed map, every face splits into exactly two disjoint orbits of `faceStep = τ₁ ∘ τ₀`,
  each of length `faceLength`, running in opposite directions and swapped by `τ₀` and `τ₁`.
- Every corner `{y, τ₁ y}` of the face has exactly one flag in each orbit.
- `faceLength` is positive and constant across all flags of a face.
- Analogously, every vertex splits into two disjoint orbits of `vertexStep = τ₂ ∘ τ₁`, swapped by
  `τ₁` and `τ₂`.
- `NodeMap.AppearsAround` is invariant under replacing the base flag by any flag of the same face,
  under rotating the list (`List.rotate`), and under reversing the list (`List.reverse`).
-/

namespace MinorDecomp

public section

namespace Map

/-- One corner backward along the boundary of a face: `τ₀ ∘ τ₁`. -/
@[expose] def faceStepInv (M : Map) (x : Fin M.F) : Fin M.F :=
  M.t0 (M.t1 x)

/-- Flags `x` and `y` lie in the same directed `faceStep`-orbit of a face. -/
@[expose] def SameFaceOrbit (M : Map) (x y : Fin M.F) : Prop :=
  ∃ k : ℕ, M.faceStep^[k] x = y

/-- One edge forward around a vertex: `τ₂ ∘ τ₁`. -/
@[expose] def vertexStep (M : Map) (x : Fin M.F) : Fin M.F :=
  M.t2 (M.t1 x)

/-- Flags `x` and `y` lie in the same directed `vertexStep`-orbit of a vertex. -/
@[expose] def SameVertexOrbit (M : Map) (x y : Fin M.F) : Prop :=
  ∃ k : ℕ, M.vertexStep^[k] x = y

/-! ## Face orbits and `faceLength` -/

theorem IsClosed.faceStep_faceStepInv {M : Map} (hM : M.IsClosed) (x : Fin M.F) :
    M.faceStep (M.faceStepInv x) = x := by
  simp [faceStep, faceStepInv, hM.t0_t0, hM.t1_t1]

theorem IsClosed.faceStep_bijective {M : Map} (hM : M.IsClosed) :
    Function.Bijective M.faceStep :=
  hM.t1_bijective.comp hM.t0_bijective

theorem IsClosed.faceStepInv_iterate_faceStep {M : Map} (hM : M.IsClosed) (k : ℕ) (x : Fin M.F) :
    M.faceStepInv^[k] (M.faceStep^[k] x) = x :=
  DihedralPair.iterate_inv_comp hM.t0_involutive hM.t1_involutive k x

theorem IsClosed.faceStep_iterate_faceStepInv {M : Map} (hM : M.IsClosed) (k : ℕ) (x : Fin M.F) :
    M.faceStep^[k] (M.faceStepInv^[k] x) = x :=
  DihedralPair.iterate_comp_inv hM.t0_involutive hM.t1_involutive k x

theorem IsClosed.t0_faceStep_iterate {M : Map} (_hM : M.IsClosed) (k : ℕ) (x : Fin M.F) :
    M.t0 (M.faceStep^[k] x) = M.faceStepInv^[k] (M.t0 x) :=
  DihedralPair.left_iterate_comp M.t0 M.t1 k x

theorem IsClosed.t1_faceStep_iterate {M : Map} (hM : M.IsClosed) (k : ℕ) (x : Fin M.F) :
    M.t1 (M.faceStep^[k] x) = M.faceStepInv^[k] (M.t1 x) :=
  DihedralPair.right_iterate_comp hM.t1_involutive k x

theorem IsClosed.faceStep_iterate_t1 {M : Map} (_hM : M.IsClosed) (k : ℕ) (x : Fin M.F) :
    M.faceStep^[k] (M.t1 x) = M.t1 (M.faceStepInv^[k] x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    rfl

theorem IsClosed.faceLength_pos {M : Map} (hM : M.IsClosed) (x : Fin M.F) :
    0 < M.faceLength x :=
  DihedralPair.minimalPeriod_pos hM.t0_involutive hM.t1_involutive x

theorem faceStep_iterate_faceLength (M : Map) (x : Fin M.F) :
    M.faceStep^[M.faceLength x] x = x :=
  Function.iterate_minimalPeriod

theorem faceStep_iterate_mod_faceLength (M : Map) (x : Fin M.F) (k : ℕ) :
    M.faceStep^[k % M.faceLength x] x = M.faceStep^[k] x :=
  Function.iterate_mod_minimalPeriod_eq

theorem sameFaceOrbit_refl (M : Map) (x : Fin M.F) : M.SameFaceOrbit x x :=
  ⟨0, rfl⟩

theorem IsClosed.sameFaceOrbit_symm {M : Map} (hM : M.IsClosed) {x y : Fin M.F}
    (h : M.SameFaceOrbit x y) : M.SameFaceOrbit y x :=
  DihedralPair.orbit_symm hM.t0_involutive hM.t1_involutive h

theorem sameFaceOrbit_trans {M : Map} {x y z : Fin M.F}
    (h1 : M.SameFaceOrbit x y) (h2 : M.SameFaceOrbit y z) : M.SameFaceOrbit x z := by
  obtain ⟨k₁, rfl⟩ := h1
  obtain ⟨k₂, rfl⟩ := h2
  exact ⟨k₂ + k₁, Function.iterate_add_apply M.faceStep k₂ k₁ x⟩

theorem IsClosed.sameFace_of_sameFaceOrbit {M : Map} {x y : Fin M.F}
    (h : M.SameFaceOrbit x y) : M.SameFace x y := by
  obtain ⟨k, rfl⟩ := h
  exact M.sameFace_faceStep_iterate x k

/-- In a closed map, the flags of a face split into the two `faceStep`-orbits of `x` and `τ₀ x`. -/
theorem IsClosed.sameFace_iff_orbits {M : Map} (hM : M.IsClosed) {x y : Fin M.F} :
    M.SameFace x y ↔ M.SameFaceOrbit x y ∨ M.SameFaceOrbit (M.t0 x) y := by
  rw [sameFace_iff_eqvGen]
  exact DihedralPair.eqvGen_iff_orbits hM.t0_involutive hM.t1_involutive x y

/-- In a closed map, `τ₀ x` is not in the `faceStep`-orbit of `x`. -/
theorem IsClosed.not_sameFaceOrbit_t0 {M : Map} (hM : M.IsClosed) (x : Fin M.F) :
    ¬ M.SameFaceOrbit x (M.t0 x) := by
  rintro ⟨k, hk⟩
  exact DihedralPair.not_orbit_apply_left hM.t0_involutive hM.t1_involutive hM.t0_ne hM.t1_ne x k hk

/-- In a closed map, `τ₁ x` is not in the `faceStep`-orbit of `x`. -/
theorem IsClosed.not_sameFaceOrbit_t1 {M : Map} (hM : M.IsClosed) (x : Fin M.F) :
    ¬ M.SameFaceOrbit x (M.t1 x) := by
  rintro ⟨k, hk⟩
  exact DihedralPair.not_orbit_apply_right hM.t0_involutive hM.t1_involutive hM.t0_ne hM.t1_ne x k hk

/-- The two `faceStep`-orbits of a face are disjoint. -/
theorem IsClosed.sameFaceOrbit_disjoint_t0 {M : Map} (hM : M.IsClosed) (x y : Fin M.F) :
    ¬ (M.SameFaceOrbit x y ∧ M.SameFaceOrbit (M.t0 x) y) := by
  rintro ⟨h1, h2⟩
  exact hM.not_sameFaceOrbit_t0 x (sameFaceOrbit_trans h1 (hM.sameFaceOrbit_symm h2))

/-- `τ₀` sends the `faceStep`-orbit of `x` onto the `faceStep`-orbit of `τ₀ x`. -/
theorem IsClosed.sameFaceOrbit_t0_iff {M : Map} (hM : M.IsClosed) {x y : Fin M.F} :
    M.SameFaceOrbit (M.t0 x) y ↔ M.SameFaceOrbit x (M.t0 y) := by
  constructor
  · rintro ⟨k, rfl⟩
    rw [hM.t0_faceStep_iterate, hM.t0_t0]
    exact DihedralPair.inv_in_orbit hM.t0_involutive hM.t1_involutive x k
  · rintro ⟨k, hk⟩
    have h := congrArg M.t0 hk
    rw [hM.t0_t0, hM.t0_faceStep_iterate] at h
    rw [← h]
    exact DihedralPair.inv_in_orbit hM.t0_involutive hM.t1_involutive (M.t0 x) k

/-- `τ₁ x` lies in the `faceStep`-orbit of `τ₀ x`. -/
theorem IsClosed.sameFaceOrbit_t0_t1 {M : Map} (hM : M.IsClosed) (x : Fin M.F) :
    M.SameFaceOrbit (M.t0 x) (M.t1 x) :=
  ⟨1, by simp [faceStep, hM.t0_t0]⟩

/-- Every corner `{y, τ₁ y}` of the face of `x` has exactly one flag in the `faceStep`-orbit of `x`
and one flag in the `faceStep`-orbit of `τ₀ x`. -/
theorem IsClosed.corner_orbit_split {M : Map} (hM : M.IsClosed) {x y : Fin M.F}
    (hf : M.SameFace x y) :
    (M.SameFaceOrbit x y ∧ M.SameFaceOrbit (M.t0 x) (M.t1 y)) ∨
    (M.SameFaceOrbit (M.t0 x) y ∧ M.SameFaceOrbit x (M.t1 y)) := by
  rw [hM.sameFace_iff_orbits] at hf
  rcases hf with h1 | h2
  · left
    refine ⟨h1, ?_⟩
    have ht1 : M.SameFaceOrbit (M.t0 y) (M.t1 y) := hM.sameFaceOrbit_t0_t1 y
    have ht0 : M.SameFaceOrbit (M.t0 x) (M.t0 y) :=
      hM.sameFaceOrbit_t0_iff.mpr (by rw [hM.t0_t0]; exact h1)
    exact sameFaceOrbit_trans ht0 ht1
  · right
    refine ⟨h2, ?_⟩
    have ht1 : M.SameFaceOrbit (M.t0 y) (M.t1 y) := hM.sameFaceOrbit_t0_t1 y
    have ht0 : M.SameFaceOrbit x (M.t0 y) := hM.sameFaceOrbit_t0_iff.mp h2
    exact sameFaceOrbit_trans ht0 ht1

/-- `faceLength` is the same for all flags of a face (across both orbits). -/
theorem IsClosed.faceLength_eq_of_sameFace {M : Map} (hM : M.IsClosed) {x y : Fin M.F}
    (h : M.SameFace x y) : M.faceLength y = M.faceLength x :=
  DihedralPair.minimalPeriod_eq_of_eqvGen hM.t0_involutive hM.t1_involutive
    (sameFace_iff_eqvGen.mp h)

/-- Each `faceStep`-orbit of a face has cardinality equal to `faceLength`. -/
theorem IsClosed.card_faceOrbit_eq_faceLength {M : Map} (hM : M.IsClosed) (x : Fin M.F) :
    Nat.card {y : Fin M.F // M.SameFaceOrbit x y} = M.faceLength x :=
  DihedralPair.card_orbit_eq_minimalPeriod hM.t0_involutive hM.t1_involutive x

/-- Every flag in the `faceStep`-orbit of `x` is reached in strictly fewer than `faceLength x`
steps. -/
theorem IsClosed.exists_lt_faceLength_of_sameFaceOrbit {M : Map} (hM : M.IsClosed) {x y : Fin M.F}
    (h : M.SameFaceOrbit x y) : ∃ k < M.faceLength x, M.faceStep^[k] x = y := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨k % M.faceLength x, Nat.mod_lt k (hM.faceLength_pos x),
    M.faceStep_iterate_mod_faceLength x k⟩

/-! ## Vertex orbits -/

theorem IsClosed.sameVertex_iff_orbits {M : Map} (hM : M.IsClosed) {x y : Fin M.F} :
    M.SameVertex x y ↔ M.SameVertexOrbit x y ∨ M.SameVertexOrbit (M.t1 x) y := by
  rw [sameVertex_iff_eqvGen]
  exact DihedralPair.eqvGen_iff_orbits hM.t1_involutive hM.t2_involutive x y

theorem IsClosed.not_sameVertexOrbit_t1 {M : Map} (hM : M.IsClosed) (x : Fin M.F) :
    ¬ M.SameVertexOrbit x (M.t1 x) := by
  rintro ⟨k, hk⟩
  exact DihedralPair.not_orbit_apply_left hM.t1_involutive hM.t2_involutive hM.t1_ne hM.t2_ne x k hk

theorem IsClosed.not_sameVertexOrbit_t2 {M : Map} (hM : M.IsClosed) (x : Fin M.F) :
    ¬ M.SameVertexOrbit x (M.t2 x) := by
  rintro ⟨k, hk⟩
  exact DihedralPair.not_orbit_apply_right hM.t1_involutive hM.t2_involutive hM.t1_ne hM.t2_ne x k hk

theorem IsClosed.sameVertexOrbit_symm {M : Map} (hM : M.IsClosed) {x y : Fin M.F}
    (h : M.SameVertexOrbit x y) : M.SameVertexOrbit y x :=
  DihedralPair.orbit_symm hM.t1_involutive hM.t2_involutive h

theorem sameVertexOrbit_trans {M : Map} {x y z : Fin M.F}
    (h1 : M.SameVertexOrbit x y) (h2 : M.SameVertexOrbit y z) : M.SameVertexOrbit x z := by
  obtain ⟨k₁, rfl⟩ := h1
  obtain ⟨k₂, rfl⟩ := h2
  exact ⟨k₂ + k₁, Function.iterate_add_apply M.vertexStep k₂ k₁ x⟩

theorem IsClosed.sameVertexOrbit_t1_t2 {M : Map} (hM : M.IsClosed) (x : Fin M.F) :
    M.SameVertexOrbit (M.t1 x) (M.t2 x) :=
  ⟨1, by simp [vertexStep, hM.t1_t1]⟩

theorem IsClosed.vertexStep_pos_period {M : Map} (hM : M.IsClosed) (x : Fin M.F) :
    0 < Function.minimalPeriod M.vertexStep x :=
  DihedralPair.minimalPeriod_pos hM.t1_involutive hM.t2_involutive x

end Map

/-! ## `NodeMap.AppearsAround` invariance -/

namespace NodeMap

/-- `AppearsAround` depends only on the face, not on the representative flag. -/
theorem appearsAround_of_sameFace {M : NodeMap} {x₀ y₀ : Fin M.F} {ω : List ℕ}
    (h : M.SameFace x₀ y₀) (ha : M.AppearsAround x₀ ω) : M.AppearsAround y₀ ω := by
  obtain ⟨x, hfx, rest⟩ := ha
  exact ⟨x, h.symm.trans hfx, rest⟩

/-- Choosing another starting flag in the same `faceStep`-orbit rotates the list `ω`. -/
theorem appearsAround_rotate {M : NodeMap} (hM : M.IsClosed) {x₀ : Fin M.F} {ω : List ℕ}
    (k : ℕ) (ha : M.AppearsAround x₀ ω) : M.AppearsAround x₀ (ω.rotate k) := by
  by_cases hlen : ω.length = 0
  · have hω : ω = [] := List.eq_nil_of_length_eq_zero hlen
    subst hω
    simpa only [List.rotate_nil] using ha
  obtain ⟨x, hfx, pos, hmono, hlt, hlab⟩ := ha
  have hnpos : 0 < ω.length := Nat.pos_of_ne_zero hlen
  let r := k % ω.length
  have hr : r < ω.length := Nat.mod_lt k hnpos
  let s := pos ⟨r, hr⟩
  let L := M.faceLength x
  have hsL : s < L := hlt ⟨r, hr⟩
  let x' := M.faceStep^[s] x
  have hfx' : M.SameFace x₀ x' := hfx.trans (M.toMap.sameFace_faceStep_iterate x s)
  have hL' : M.faceLength x' = L := hM.faceLength_eq_of_sameFace (M.toMap.sameFace_faceStep_iterate x s)
  let pos' : Fin (ω.rotate k).length → ℕ := fun i =>
    let idx : ℕ := i.1
    if h : idx + r < ω.length then
      pos ⟨idx + r, h⟩ - s
    else
      L - s + pos ⟨idx + r - ω.length, by
        have hi : i.1 < ω.length := by simpa [List.length_rotate] using i.2
        omega⟩
  refine ⟨x', hfx', pos', ?_, ?_, ?_⟩
  · intro i j hij
    have hi2 : i.1 < ω.length := by simpa [List.length_rotate] using i.2
    have hj2 : j.1 < ω.length := by simpa [List.length_rotate] using j.2
    have hij' : i.1 < j.1 := hij
    dsimp only [pos']
    split_ifs with h1 h2 h2
    · have hlt_ij : pos ⟨i.1 + r, h1⟩ < pos ⟨j.1 + r, h2⟩ :=
        hmono (Fin.mk_lt_mk.mpr (by omega))
      have hge : s ≤ pos ⟨i.1 + r, h1⟩ := by
        rcases Nat.eq_or_lt_of_le (Nat.zero_le i.1) with hi0 | hipos
        · simp [s, ← hi0]
        · exact le_of_lt (hmono (Fin.mk_lt_mk.mpr (by omega)))
      omega
    · have hlt_i : pos ⟨i.1 + r, h1⟩ < L := hlt ⟨i.1 + r, h1⟩
      omega
    · omega
    · have hlt_ij : pos ⟨i.1 + r - ω.length, by omega⟩ < pos ⟨j.1 + r - ω.length, by omega⟩ :=
        hmono (Fin.mk_lt_mk.mpr (by omega))
      omega
  · intro i
    rw [hL']
    have hi2 : i.1 < ω.length := by simpa [List.length_rotate] using i.2
    dsimp only [pos']
    split_ifs with h1
    · have := hlt ⟨i.1 + r, h1⟩; omega
    · have hlt_s : pos ⟨i.1 + r - ω.length, by omega⟩ < s :=
        hmono (Fin.mk_lt_mk.mpr (by omega))
      omega
  · intro i
    have hi2 : i.1 < ω.length := by simpa [List.length_rotate] using i.2
    have hrot : (ω.rotate k)[i] = ω[(i.1 + k) % ω.length]'(Nat.mod_lt _ hnpos) := by
      simp [List.getElem_rotate]
    rw [hrot]
    have hmod : (i.1 + k) % ω.length = (i.1 + r) % ω.length := by
      dsimp only [r]
      rw [Nat.add_mod, Nat.mod_eq_of_lt hi2]
    dsimp only [pos', x']
    split_ifs with h1
    · have hge : s ≤ pos ⟨i.1 + r, h1⟩ := by
        rcases Nat.eq_or_lt_of_le (Nat.zero_le i.1) with hi0 | hipos
        · simp [s, ← hi0]
        · exact le_of_lt (hmono (Fin.mk_lt_mk.mpr (by omega)))
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hge]
      have hmod1 : (i.1 + k) % ω.length = i.1 + r := by rw [hmod, Nat.mod_eq_of_lt h1]
      convert hlab ⟨i.1 + r, h1⟩ using 2
      simp [hmod1]
    · have hlt2 : i.1 + r - ω.length < ω.length := by omega
      have hmod2 : (i.1 + k) % ω.length = i.1 + r - ω.length := by
        rw [hmod]
        have hstep : (i.1 + r) % ω.length = ((i.1 + r - ω.length) + ω.length) % ω.length := by
          congr 1; omega
        rw [hstep, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
      have hadd : L - s + pos ⟨i.1 + r - ω.length, hlt2⟩ + s =
          pos ⟨i.1 + r - ω.length, hlt2⟩ + L := by omega
      rw [← Function.iterate_add_apply, hadd, Function.iterate_add_apply,
          M.toMap.faceStep_iterate_faceLength]
      convert hlab ⟨i.1 + r - ω.length, hlt2⟩ using 2
      simp [hmod2]

theorem appearsAround_rotate_iff {M : NodeMap} (hM : M.IsClosed) {x₀ : Fin M.F} {ω : List ℕ}
    (k : ℕ) : M.AppearsAround x₀ (ω.rotate k) ↔ M.AppearsAround x₀ ω := by
  constructor
  · intro ha
    by_cases hlen : ω.length = 0
    · have hω : ω = [] := List.eq_nil_of_length_eq_zero hlen
      subst hω; simpa using ha
    · have hrot := appearsAround_rotate hM (ω.length - k % ω.length) ha
      rw [List.rotate_rotate] at hrot
      have hlt := Nat.mod_lt k (Nat.pos_of_ne_zero hlen)
      have h1 : k = ω.length * (k / ω.length) + k % ω.length := (Nat.div_add_mod k ω.length).symm
      have hq : k + (ω.length - k % ω.length) = ω.length * (k / ω.length + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      rw [← List.rotate_mod, hq, Nat.mul_mod_right, List.rotate_zero] at hrot
      exact hrot
  · exact appearsAround_rotate hM k

/-- Choosing the opposite `faceStep`-orbit of the face reverses the list `ω`. -/
theorem appearsAround_reverse {M : NodeMap} (hM : M.IsClosed)
    (ht1 : ∀ x, M.lab (M.t1 x) = M.lab x) {x₀ : Fin M.F} {ω : List ℕ}
    (ha : M.AppearsAround x₀ ω) : M.AppearsAround x₀ ω.reverse := by
  obtain ⟨x, hfx, pos, hmono, hlt, hlab⟩ := ha
  let L := M.faceLength x
  have hLpos : 0 < L := hM.faceLength_pos x
  let x' := M.t1 (M.faceStep^[L - 1] x)
  have hfx' : M.SameFace x₀ x' :=
    hfx.trans ((M.toMap.sameFace_faceStep_iterate x (L - 1)).trans (M.toMap.sameFace_t1 _))
  have hL' : M.faceLength x' = L :=
    hM.faceLength_eq_of_sameFace
      ((M.toMap.sameFace_faceStep_iterate x (L - 1)).trans (M.toMap.sameFace_t1 _))
  let pos' : Fin ω.reverse.length → ℕ := fun i =>
    L - 1 - pos ⟨ω.length - 1 - i.1, by
      have hi : i.1 < ω.length := by simpa [List.length_reverse] using i.2
      omega⟩
  refine ⟨x', hfx', pos', ?_, ?_, ?_⟩
  · intro i j hij
    have hi : i.1 < ω.length := by simpa [List.length_reverse] using i.2
    have hj : j.1 < ω.length := by simpa [List.length_reverse] using j.2
    have hij' : i.1 < j.1 := hij
    have hlt_ji : pos ⟨ω.length - 1 - j.1, by omega⟩ < pos ⟨ω.length - 1 - i.1, by omega⟩ :=
      hmono (Fin.mk_lt_mk.mpr (by omega))
    have hle_i : pos ⟨ω.length - 1 - i.1, by omega⟩ ≤ L - 1 := by
      have := hlt ⟨ω.length - 1 - i.1, by omega⟩; omega
    dsimp only [pos']
    omega
  · intro i
    rw [hL']
    dsimp only [pos']
    omega
  · intro i
    have hi : i.1 < ω.length := by simpa [List.length_reverse] using i.2
    let idx : Fin ω.length := ⟨ω.length - 1 - i.1, by omega⟩
    have hle : pos idx ≤ L - 1 := by have := hlt idx; omega
    have hstep : M.faceStep^[L - 1 - pos idx] x' = M.t1 (M.faceStep^[pos idx] x) := by
      dsimp only [x']
      rw [hM.faceStep_iterate_t1]
      congr 1
      have h2 : M.faceStep^[L - 1] x = M.faceStep^[L - 1 - pos idx] (M.faceStep^[pos idx] x) := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle]
      rw [h2, hM.faceStepInv_iterate_faceStep]
    dsimp only [pos']
    rw [hstep, ht1, hlab idx]
    simp [idx, List.getElem_reverse]

theorem appearsAround_reverse_iff {M : NodeMap} (hM : M.IsClosed)
    (ht1 : ∀ x, M.lab (M.t1 x) = M.lab x) {x₀ : Fin M.F} {ω : List ℕ} :
    M.AppearsAround x₀ ω.reverse ↔ M.AppearsAround x₀ ω :=
  ⟨fun h => by simpa [List.reverse_reverse] using appearsAround_reverse hM ht1 h,
   appearsAround_reverse hM ht1⟩

theorem IsValid.appearsAround_reverse_iff {M : NodeMap} (hM : M.IsValid) {x₀ : Fin M.F}
    {ω : List ℕ} : M.AppearsAround x₀ ω.reverse ↔ M.AppearsAround x₀ ω :=
  NodeMap.appearsAround_reverse_iff hM.1 (fun x => (hM.2.1 x).1)

end NodeMap

end

end MinorDecomp
