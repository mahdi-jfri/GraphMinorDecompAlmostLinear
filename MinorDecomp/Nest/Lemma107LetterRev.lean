module

public import MinorDecomp.Nest.Lemma107PlanarCore
import MinorDecomp.Wram.FastArithHook

/-!
# Reading a face backwards

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) glues a crosscap strip to `C_g`
with a twist: the two gaps of `Ω_g` are walked in opposite directions around the opening. So one
piece of the child sphere must be read against the direction of the face it came from.

A face of a map can be read from either side. Read from `τ₁ x`, the face of `x` gives its labels
backwards, starting at the same corner (`letterFaceLabs_t1`), and a simple face stays simple
(`letterSimpleFace_t1`).
-/

namespace MinorDecomp

public section

/-- Walking `k` corners forward from `τ₁ x` is `τ₁` of walking `L - k` corners forward from `x`,
where `L` is the number of corners of the face. -/
theorem letterFaceStep_iterate_t1 {M : NodeMap} (hM : M.IsValid) (x : Fin M.F) {k : ℕ}
    (hk : k ≤ M.faceLength x) :
    M.faceStep^[k] (M.t1 x) = M.t1 (M.faceStep^[M.faceLength x - k] x) := by
  rw [hM.1.faceStep_iterate_t1]
  congr 1
  have h := hM.1.faceStepInv_iterate_faceStep k (M.faceStep^[M.faceLength x - k] x)
  rw [← Function.iterate_add_apply, show k + (M.faceLength x - k) = M.faceLength x by omega,
    M.toMap.faceStep_iterate_faceLength] at h
  exact h

/-- The corner `L - k` of a face, read modulo `L`. -/
theorem letterFaceStep_sub_mod {M : NodeMap} (x : Fin M.F) {k : ℕ} :
    M.faceStep^[(M.faceLength x - k) % M.faceLength x] x =
      M.faceStep^[M.faceLength x - k] x :=
  M.toMap.faceStep_iterate_mod_faceLength x _

/-- **A face read backwards.** Read from `τ₁ x`, the face of `x` has the same corners in the
opposite order, starting at the corner of `x`: its labels are those of `x` turned by one and
reversed. -/
theorem letterFaceLabs_t1 {M : NodeMap} (hM : M.IsValid) (x : Fin M.F) :
    M.faceLabs (M.t1 x) = ((M.faceLabs x).rotate 1).reverse := by
  have hfl : M.faceLength (M.t1 x) = M.faceLength x :=
    hM.1.faceLength_eq_of_sameFace (M.toMap.sameFace_t1 x)
  have hpos : 0 < M.faceLength x := hM.1.faceLength_pos x
  apply List.ext_getElem (by simp [NodeMap.faceLabs, Map.faceFlags, hfl])
  intro k hk1 hk2
  have hk : k < M.faceLength x := by
    simpa [NodeMap.faceLabs, Map.faceFlags, hfl] using hk1
  simp only [NodeMap.faceLabs, Map.faceFlags, List.getElem_map, List.getElem_ofFn,
    List.getElem_reverse, List.getElem_rotate, List.length_rotate, List.length_map,
    List.length_ofFn]
  rw [letterFaceStep_iterate_t1 hM x hk.le, (hM.2.1 _).1, ← letterFaceStep_sub_mod x]
  congr 3
  omega

/-- The number of corners does not depend on the side the face is read from. -/
theorem letterFaceLength_t1 {M : NodeMap} (hM : M.IsValid) (x : Fin M.F) :
    M.faceLength (M.t1 x) = M.faceLength x :=
  hM.1.faceLength_eq_of_sameFace (M.toMap.sameFace_t1 x)

/-- **A simple face read backwards is simple.** The corners are the same, in the opposite
order. -/
theorem letterSimpleFace_t1 {M : NodeMap} (hM : M.IsValid) {x : Fin M.F}
    (hS : M.IsSimpleFace x) : M.IsSimpleFace (M.t1 x) := by
  have hsf : M.SameFace x (M.t1 x) := M.toMap.sameFace_t1 x
  have hfl := letterFaceLength_t1 hM x
  have hpos : 0 < M.faceLength x := hM.1.faceLength_pos x
  refine ⟨fun z hzf hzt2 => hS.1 z (hsf.trans hzf) (hsf.trans hzt2), fun i j hij => ?_⟩
  have hi : i.1 < M.faceLength x := hfl ▸ i.2
  have hj : j.1 < M.faceLength x := hfl ▸ j.2
  rw [letterFaceStep_iterate_t1 hM x hi.le, letterFaceStep_iterate_t1 hM x hj.le,
    ← letterFaceStep_sub_mod x, ← letterFaceStep_sub_mod x (k := j.1)] at hij
  have hv := (M.toMap.sameVertex_t1 _).trans
    (hij.trans (Map.sameVertex_symm (M.toMap.sameVertex_t1 _)))
  have heq := hS.2 ⟨_, Nat.mod_lt _ hpos⟩ ⟨_, Nat.mod_lt _ hpos⟩ hv
  have hm := congrArg Fin.val heq
  simp only at hm
  apply Fin.ext
  rcases Nat.eq_zero_or_pos i.1 with h0 | h0 <;> rcases Nat.eq_zero_or_pos j.1 with h1 | h1
  · omega
  · rw [h0, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hm; omega
  · rw [h1, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hm; omega
  · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hm; omega

end

end MinorDecomp
