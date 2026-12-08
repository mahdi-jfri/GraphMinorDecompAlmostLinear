module

public import MinorDecomp.Drivers.SmallSocietyMapShrink
public import MinorDecomp.Maps.BaseOps
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Arbitrary-surface `BaseMap` compression (`MapCompress`)

This file proves the mathematical foundations of linear-time, linear-size map compression on
arbitrary closed surfaces (orientable or non-orientable, any Euler genus `2 - χ ≤ σ`), used by
`Lemma71Algo` to ensure that the almost embedding `E'` returned by `Split` (Lemma 5.1) satisfies
the linear-size bound
`E'.encode.length ≤ L(H) * (|P| + edges.length + 1)`
required by `splitSpec` (`MinorDecomp/Drivers/DecomposeContracts.lean`).

## Contents
1. **Single-step `BaseMap` reductions (`BaseMap.conEdge`, `BaseMap.delEdge`):**
   Lift `NodeMap.conEdge` and `NodeMap.delEdge` (`SmallSocietyMapShrink.lean`) to `BaseMap` when
   the contracted/deleted edge is non-real (`M.real x = false`), preserving `BaseMap.IsValid`,
   `IsNode`, `BaseAdj`, `eulerChar`, `IsOrientable`, `SameFace`, and `AppearsAround`.
2. **Map isomorphism lift to `BaseMap` (`BaseMap.Iso`):**
   Used to identify the compacted array map at the end of each pass with the abstract `BaseMap`.
3. **In-place array splice lemmas (`spliceStep`, `liveGeom_splice_delEdge`,
   `liveGeom_splice_conEdge`):**
   Show that the `O(1)` in-place `t1`-splice (`cur := t1[u]; while dead[cur] ≠ 0 do cur := t1[tA[cur]]`,
   with `tA = t2` for deletion and `tA = t0` for contraction) maintains exact flag-level
   isomorphism with `Map.deleteEdge` and `Map.contractEdge`.
4. **BFS forest completeness and Euler size bound (`primal_forest_complete`,
   `dual_forest_complete`, `compressed_F_le`):**
   Show that Pass 1 (primal multi-source BFS forest of non-real edges from labeled vertices) leaves
   `V ≤ |P| + 1`, Pass 2 (dual multi-source BFS forest of non-real edges from vortex and
   real-incident faces) leaves `F_face ≤ b + 2 * E_real + 1`, and Euler's formula gives
   `M'.F ≤ 4 * (|P| + 2 * E_real + 2 * σ + 1)`.
-/

namespace MinorDecomp

/-! ## 1. `BaseMap` isomorphisms -/

public section

namespace BaseMap

/-- A flag-level isomorphism between two `BaseMap`s preserving `τ₀, τ₁, τ₂, lab, real`. -/
structure Iso (M₁ M₂ : BaseMap) extends Map.Iso M₁.toMap M₂.toMap where
  map_lab : ∀ x, M₂.lab (equiv x) = M₁.lab x
  map_real : ∀ x, M₂.real (equiv x) = M₁.real x

namespace Iso

theorem isValid_iff {M₁ M₂ : BaseMap} (e : Iso M₁ M₂) : M₁.IsValid ↔ M₂.IsValid := by
  suffices ∀ {A B : BaseMap} (f : Iso A B), A.IsValid → B.IsValid from
    ⟨this e, this ⟨e.toIso.symm,
      fun y => (e.map_lab (e.equiv.symm y)).symm.trans (by simp),
      fun y => (e.map_real (e.equiv.symm y)).symm.trans (by simp)⟩⟩
  intro A B f hA
  refine ⟨⟨f.toIso.isClosed_iff.mp hA.1.1, fun y => ?_, fun y₁ y₂ v h1 h2 => ?_⟩,
    fun y => ?_, fun y hy => ?_, fun y₁ y₂ h1 h2 hp => ?_⟩
  · obtain ⟨x, rfl⟩ := f.equiv.surjective y
    refine ⟨?_, ?_⟩
    · rw [← f.map_t1, f.map_lab, f.map_lab]; exact (hA.1.2.1 x).1
    · rw [← f.map_t2, f.map_lab, f.map_lab]; exact (hA.1.2.1 x).2
  · obtain ⟨x₁, rfl⟩ := f.equiv.surjective y₁
    obtain ⟨x₂, rfl⟩ := f.equiv.surjective y₂
    rw [f.map_lab] at h1 h2
    exact f.toIso.sameVertex_iff.mp (hA.1.2.2 x₁ x₂ v h1 h2)
  · obtain ⟨x, rfl⟩ := f.equiv.surjective y
    refine ⟨?_, ?_⟩
    · rw [← f.map_t0, f.map_real, f.map_real]; exact (hA.2.1 x).1
    · rw [← f.map_t2, f.map_real, f.map_real]; exact (hA.2.1 x).2
  · obtain ⟨x, rfl⟩ := f.equiv.surjective y
    rw [f.map_real] at hy
    rw [← f.map_t0, f.map_lab, f.map_lab]
    exact hA.2.2.1 x hy
  · obtain ⟨x₁, rfl⟩ := f.equiv.surjective y₁
    obtain ⟨x₂, rfl⟩ := f.equiv.surjective y₂
    rw [f.map_real] at h1 h2
    rw [← f.map_t0, ← f.map_t0, f.map_lab, f.map_lab, f.map_lab, f.map_lab] at hp
    exact f.toIso.sameEdge_iff.mp (hA.2.2.2 x₁ x₂ h1 h2 hp)

theorem isNode_iff {M₁ M₂ : BaseMap} (e : Iso M₁ M₂) (v : ℕ) : M₁.IsNode v ↔ M₂.IsNode v := by
  constructor
  · rintro ⟨x, hx⟩; exact ⟨e.equiv x, (e.map_lab x).trans hx⟩
  · rintro ⟨y, hy⟩; obtain ⟨x, rfl⟩ := e.equiv.surjective y; exact ⟨x, (e.map_lab x).symm.trans hy⟩

theorem baseAdj_iff {M₁ M₂ : BaseMap} (e : Iso M₁ M₂) (u v : ℕ) :
    M₁.BaseAdj u v ↔ M₂.BaseAdj u v := by
  constructor
  · rintro ⟨x, hr, h1, h2⟩
    refine ⟨e.equiv x, (e.map_real x).trans hr, (e.map_lab x).trans h1, ?_⟩
    rw [← e.map_t0, e.map_lab]; exact h2
  · rintro ⟨y, hr, h1, h2⟩
    obtain ⟨x, rfl⟩ := e.equiv.surjective y
    rw [e.map_real] at hr; rw [e.map_lab] at h1; rw [← e.map_t0, e.map_lab] at h2
    exact ⟨x, hr, h1, h2⟩

theorem appearsAround_iff {M₁ M₂ : BaseMap} (e : Iso M₁ M₂) (x₀ : Fin M₁.F) (ω : List ℕ) :
    M₁.AppearsAround x₀ ω ↔ M₂.AppearsAround (e.equiv x₀) ω := by
  have hstep : ∀ (a : Fin M₁.F) (k : ℕ),
      e.equiv (M₁.faceStep^[k] a) = M₂.faceStep^[k] (e.equiv a) := by
    intro a k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
      change e.equiv (M₁.t1 (M₁.t0 _)) = M₂.t1 (M₂.t0 _)
      rw [e.map_t1, e.map_t0]
  have hlen : ∀ a : Fin M₁.F, M₂.faceLength (e.equiv a) = M₁.faceLength a := by
    intro a
    unfold Map.faceLength
    rw [Function.minimalPeriod_eq_minimalPeriod_iff]
    intro n
    change M₂.faceStep^[n] (e.equiv a) = e.equiv a ↔ M₁.faceStep^[n] a = a
    rw [← hstep a n, e.equiv.apply_eq_iff_eq]
  constructor
  · rintro ⟨x, hfx, pos, hmono, hlt, hlab⟩
    refine ⟨e.equiv x, e.toIso.sameFace_iff.mp hfx, pos, hmono,
      fun i => (hlen x).symm ▸ hlt i, fun i => ?_⟩
    rw [← hstep x (pos i), e.map_lab]; exact hlab i
  · rintro ⟨y, hfy, pos, hmono, hlt, hlab⟩
    obtain ⟨x, rfl⟩ := e.equiv.surjective y
    refine ⟨x, e.toIso.sameFace_iff.mpr hfy, pos, hmono,
      fun i => (hlen x) ▸ hlt i, fun i => ?_⟩
    have := hlab i; rw [← hstep x (pos i), e.map_lab] at this; exact this

end Iso

/-! ## 2. Single-step `BaseMap` contraction and deletion of non-real edges -/

/-- Contract a non-real non-loop edge `x` whose `τ₀ x` endpoint is unlabeled. -/
noncomputable abbrev conEdge (M : BaseMap) (x : Fin M.F) : BaseMap where
  toNodeMap := M.toNodeMap.conEdge x
  real z := M.real (M.toMap.dual.deleteEdgeEquiv x z).1

/-- Delete a non-real edge `x` between two distinct faces. -/
noncomputable abbrev delEdge (M : BaseMap) (x : Fin M.F) : BaseMap where
  toNodeMap := M.toNodeMap.delEdge x
  real z := M.real (M.toMap.deleteEdgeEquiv x z).1

theorem conEdge_isValid {M : BaseMap} (hM : M.IsValid) (x : Fin M.F)
    (hE2 : 2 ≤ Nat.card (Quot M.eStep)) (hnl : ¬ M.SameVertex x (M.t0 x))
    (hunlab : M.lab (M.t0 x) = none) (_hnonreal : M.real x = false) :
    (M.conEdge x).IsValid := by
  classical
  let e := M.toMap.dual.deleteEdgeEquiv x
  have hM_cl := hM.1.1
  have het0 : ∀ z : Fin (M.conEdge x).F, (e ((M.conEdge x).t0 z)).1 = M.t0 (e z).1 := fun z =>
    Map.deleteEdgeEquiv_t2 M.toMap.dual x z
  have het2 : ∀ z : Fin (M.conEdge x).F, (e ((M.conEdge x).t2 z)).1 = M.t2 (e z).1 := fun z =>
    Map.deleteEdgeEquiv_t0 M.toMap.dual x z
  have hreal_not_t0 : ∀ z : Fin M.F, M.real z = true → ¬ M.SameVertex (M.t0 x) z := by
    intro z hrz hsv
    have hlab := (hM.lab_eq_of_sameVertex hsv).symm.trans hunlab
    exact (hM.2.2.1 z hrz).1 hlab
  have hlab_real : ∀ z : Fin (M.conEdge x).F, (M.conEdge x).real z = true →
      (M.conEdge x).lab z = M.lab (e z).1 := by
    intro z hrz
    change (if (Classical.propDecidable (M.SameVertex (M.t0 x) (e z).1)).decide
      then M.lab x else M.lab (e z).1) = M.lab (e z).1
    rw [decide_eq_false (hreal_not_t0 (e z).1 hrz)]
    rfl
  refine ⟨NodeMap.conEdge_isValid hM.1 x hE2 hnl hunlab, fun z => ⟨?_, ?_⟩,
    fun z hrz => ?_, fun a b ha hb hpair => ?_⟩
  · change M.real (e ((M.conEdge x).t0 z)).1 = M.real (e z).1
    rw [het0]; exact (hM.2.1 _).1
  · change M.real (e ((M.conEdge x).t2 z)).1 = M.real (e z).1
    rw [het2]; exact (hM.2.1 _).2
  · have hrt0 : (M.conEdge x).real ((M.conEdge x).t0 z) = true := by
      change M.real (e ((M.conEdge x).t0 z)).1 = true
      rw [het0 z]; exact (hM.2.1 (e z).1).1.trans hrz
    have h1 := hlab_real z hrz
    have h2 : (M.conEdge x).lab ((M.conEdge x).t0 z) = M.lab (M.t0 (e z).1) :=
      (hlab_real _ hrt0).trans (congrArg M.lab (het0 z))
    rw [h1, h2]; exact hM.2.2.1 (e z).1 hrz
  · have ha0 : (M.conEdge x).real ((M.conEdge x).t0 a) = true := by
      change M.real (e ((M.conEdge x).t0 a)).1 = true
      rw [het0 a]; exact (hM.2.1 (e a).1).1.trans ha
    have hb0 : (M.conEdge x).real ((M.conEdge x).t0 b) = true := by
      change M.real (e ((M.conEdge x).t0 b)).1 = true
      rw [het0 b]; exact (hM.2.1 (e b).1).1.trans hb
    have ha2 : (M.conEdge x).lab ((M.conEdge x).t0 a) = M.lab (M.t0 (e a).1) :=
      (hlab_real _ ha0).trans (congrArg M.lab (het0 a))
    have hb2 : (M.conEdge x).lab ((M.conEdge x).t0 b) = M.lab (M.t0 (e b).1) :=
      (hlab_real _ hb0).trans (congrArg M.lab (het0 b))
    rw [hlab_real a ha, hlab_real b hb, ha2, hb2] at hpair
    have hse : M.SameEdge (e a).1 (e b).1 := hM.2.2.2 (e a).1 (e b).1 ha hb hpair
    exact Map.dual_sameEdge_iff.mp
      ((Map.deleteEdge_sameEdge_iff (Map.dual_isClosed_iff.mpr hM_cl) x a b).mpr
        (Map.dual_sameEdge_iff.mpr hse))

theorem conEdge_baseAdj_iff {M : BaseMap} (hM : M.IsValid) (x : Fin M.F)
    (_hE2 : 2 ≤ Nat.card (Quot M.eStep)) (_hnl : ¬ M.SameVertex x (M.t0 x))
    (hunlab : M.lab (M.t0 x) = none) (hnonreal : M.real x = false) (u v : ℕ) :
    (M.conEdge x).BaseAdj u v ↔ M.BaseAdj u v := by
  classical
  let e := M.toMap.dual.deleteEdgeEquiv x
  have het0 : ∀ z : Fin (M.conEdge x).F, (e ((M.conEdge x).t0 z)).1 = M.t0 (e z).1 := fun z =>
    Map.deleteEdgeEquiv_t2 M.toMap.dual x z
  have hreal_not_t0 : ∀ z : Fin M.F, M.real z = true → ¬ M.SameVertex (M.t0 x) z := fun z hrz hsv =>
    (hM.2.2.1 z hrz).1 ((hM.lab_eq_of_sameVertex hsv).symm.trans hunlab)
  have hreal_not_se : ∀ z : Fin M.F, M.real z = true → ¬ M.SameEdge x z := fun z hrz hse => by
    rcases (M.toMap.sameEdge_iff hM.1.1).mp hse with rfl | rfl | rfl | rfl
    · rw [hnonreal] at hrz; cases hrz
    · rw [(hM.2.1 x).1, hnonreal] at hrz; cases hrz
    · rw [(hM.2.1 x).2, hnonreal] at hrz; cases hrz
    · rw [(hM.2.1 _).1, (hM.2.1 x).2, hnonreal] at hrz; cases hrz
  have hlab_real : ∀ z : Fin (M.conEdge x).F, (M.conEdge x).real z = true →
      (M.conEdge x).lab z = M.lab (e z).1 := fun z hrz => by
    change (if (Classical.propDecidable (M.SameVertex (M.t0 x) (e z).1)).decide
      then M.lab x else M.lab (e z).1) = M.lab (e z).1
    rw [decide_eq_false (hreal_not_t0 (e z).1 hrz)]; rfl
  constructor
  · rintro ⟨z, hrz, h1, h2⟩
    have hrt0 : (M.conEdge x).real ((M.conEdge x).t0 z) = true := by
      change M.real (e ((M.conEdge x).t0 z)).1 = true
      rw [het0 z]; exact (hM.2.1 (e z).1).1.trans hrz
    have hz2 : (M.conEdge x).lab ((M.conEdge x).t0 z) = M.lab (M.t0 (e z).1) :=
      (hlab_real _ hrt0).trans (congrArg M.lab (het0 z))
    rw [hlab_real z hrz] at h1
    rw [hz2] at h2
    exact ⟨(e z).1, hrz, h1, h2⟩
  · rintro ⟨z, hrz, h1, h2⟩
    have hns : ¬ M.toMap.dual.SameEdge x z := fun h => hreal_not_se z hrz (Map.dual_sameEdge_iff.mp h)
    let z' : Fin (M.conEdge x).F := e.symm ⟨z, hns⟩
    have hz'_coe : (e z').1 = z := by dsimp [z']; rw [e.apply_symm_apply]
    have hrz' : (M.conEdge x).real z' = true := by change M.real (e z').1 = true; rw [hz'_coe]; exact hrz
    have hrt0' : (M.conEdge x).real ((M.conEdge x).t0 z') = true := by
      change M.real (e ((M.conEdge x).t0 z')).1 = true
      rw [het0 z']; exact (hM.2.1 (e z').1).1.trans hrz'
    refine ⟨z', hrz', by rw [hlab_real z' hrz', hz'_coe]; exact h1, ?_⟩
    exact ((hlab_real _ hrt0').trans (congrArg M.lab (het0 z'))).trans (by rw [hz'_coe]; exact h2)

theorem delEdge_isValid {M : BaseMap} (hM : M.IsValid) (x : Fin M.F)
    (hE2 : 2 ≤ Nat.card (Quot M.eStep)) (hnf : ¬ M.SameFace x (M.t2 x)) :
    (M.delEdge x).IsValid := by
  obtain ⟨hcl, _, _, _, _, _⟩ := Map.deleteEdge_of_not_sameFace hM.1.1 x hE2 hnf
  refine ⟨NodeMap.delEdge_isValid hM.1 x hcl, fun z => ⟨?_, ?_⟩, fun z hrz => ?_, fun a b ha hb hp => ?_⟩
  · change M.real (M.toMap.deleteEdgeEquiv x ((M.toMap.deleteEdge x).t0 z)).1 = _
    rw [Map.deleteEdgeEquiv_t0]; exact (hM.2.1 _).1
  · change M.real (M.toMap.deleteEdgeEquiv x ((M.toMap.deleteEdge x).t2 z)).1 = _
    rw [Map.deleteEdgeEquiv_t2]; exact (hM.2.1 _).2
  · change M.lab (M.toMap.deleteEdgeEquiv x z).1 ≠ none ∧
        M.lab (M.toMap.deleteEdgeEquiv x ((M.toMap.deleteEdge x).t0 z)).1 ≠ none ∧
        M.lab (M.toMap.deleteEdgeEquiv x z).1 ≠ M.lab (M.toMap.deleteEdgeEquiv x ((M.toMap.deleteEdge x).t0 z)).1
    rw [Map.deleteEdgeEquiv_t0]; exact hM.2.2.1 _ hrz
  · change s(M.lab (M.toMap.deleteEdgeEquiv x a).1,
        M.lab (M.toMap.deleteEdgeEquiv x ((M.toMap.deleteEdge x).t0 a)).1) =
        s(M.lab (M.toMap.deleteEdgeEquiv x b).1,
        M.lab (M.toMap.deleteEdgeEquiv x ((M.toMap.deleteEdge x).t0 b)).1) at hp
    rw [Map.deleteEdgeEquiv_t0, Map.deleteEdgeEquiv_t0] at hp
    exact (Map.deleteEdge_sameEdge_iff hM.1.1 x a b).mpr (hM.2.2.2 _ _ ha hb hp)

theorem delEdge_baseAdj_iff {M : BaseMap} (hM : M.IsValid) (x : Fin M.F)
    (hnonreal : M.real x = false) (u v : ℕ) :
    (M.delEdge x).BaseAdj u v ↔ M.BaseAdj u v := by
  let e := M.toMap.deleteEdgeEquiv x
  have hreal_not_se : ∀ z : Fin M.F, M.real z = true → ¬ M.SameEdge x z := fun z hrz hse => by
    rcases (M.toMap.sameEdge_iff hM.1.1).mp hse with rfl | rfl | rfl | rfl
    · rw [hnonreal] at hrz; cases hrz
    · rw [(hM.2.1 x).1, hnonreal] at hrz; cases hrz
    · rw [(hM.2.1 x).2, hnonreal] at hrz; cases hrz
    · rw [(hM.2.1 _).1, (hM.2.1 x).2, hnonreal] at hrz; cases hrz
  constructor
  · rintro ⟨z, hrz, h1, h2⟩
    change M.lab (M.toMap.deleteEdgeEquiv x ((M.toMap.deleteEdge x).t0 z)).1 = some v at h2
    rw [Map.deleteEdgeEquiv_t0] at h2
    exact ⟨(e z).1, hrz, h1, h2⟩
  · rintro ⟨z, hrz, h1, h2⟩
    let z' : Fin (M.delEdge x).F := e.symm ⟨z, hreal_not_se z hrz⟩
    have hz'_coe : (e z').1 = z := by simp [z', e]
    refine ⟨z', by change M.real (e z').1 = true; rw [hz'_coe]; exact hrz,
      by change M.lab (e z').1 = some u; rw [hz'_coe]; exact h1, ?_⟩
    change M.lab (M.toMap.deleteEdgeEquiv x ((M.toMap.deleteEdge x).t0 z')).1 = some v
    rw [Map.deleteEdgeEquiv_t0]; change M.lab (M.t0 (e z').1) = some v; rw [hz'_coe]; exact h2

end BaseMap

/-! ## 3. In-place array splice correspondence (`LiveGeom`) -/

/-- The Word-RAM mutable-array representation of an intermediate map during Pass 1 or Pass 2:
`t0, t1, t2, real, dead` all have length `F`, and there is a bijection `e : Fin M.F ≃ {z : Fin F // dead[z] = 0}`
transporting `M.t0, M.t1, M.t2, M.real` to the array entries on living flags. -/
structure LiveGeom (F : ℕ) (t0 t1 t2 real dead : List ℕ) (M : BaseMap) where
  len_t0 : t0.length = F
  len_t1 : t1.length = F
  len_t2 : t2.length = F
  len_real : real.length = F
  len_dead : dead.length = F
  equiv : Fin M.F ≃ {z : Fin F // dead.getD z.1 0 = 0}
  map_t0 : ∀ i : Fin M.F, (equiv (M.t0 i)).1.1 = t0.getD (equiv i).1.1 0
  map_t1 : ∀ i : Fin M.F, (equiv (M.t1 i)).1.1 = t1.getD (equiv i).1.1 0
  map_t2 : ∀ i : Fin M.F, (equiv (M.t2 i)).1.1 = t2.getD (equiv i).1.1 0
  map_real : ∀ i : Fin M.F, (M.real i).toNat = real.getD (equiv i).1.1 0

/-- One 3-step skip along `t1 ∘ tA` past flags marked dead (`dead'[cur] ≠ 0`), matching the
Word-RAM splice loop for both edge deletion (`tA = t2`) and edge contraction (`tA = t0`). -/
@[expose] def skipDead (tA t1 dead' : List ℕ) (u : ℕ) : ℕ :=
  let c1 := t1.getD u 0
  if dead'.getD c1 0 == 0 then c1
  else
    let c2 := t1.getD (tA.getD c1 0) 0
    if dead'.getD c2 0 == 0 then c2
    else t1.getD (tA.getD c2 0) 0

/-- Array-level dead marking of the 4 flags of edge `x` (`{x, t0[x], t2[x], t0[t2[x]]}`). -/
@[expose] def markEdgeDead (t0 t2 dead : List ℕ) (zx : ℕ) : List ℕ :=
  let z0 := t0.getD zx 0
  let z2 := t2.getD zx 0
  let z02 := t0.getD z2 0
  (((dead.set zx 1).set z0 1).set z2 1).set z02 1

private lemma getD_set_eq {l : List ℕ} {i v : ℕ} (hi : i < l.length) :
    (l.set i v).getD i 0 = v := by
  rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_set_self]

private lemma getD_set_ne {l : List ℕ} {i j v : ℕ} (hne : j ≠ i) :
    (l.set i v).getD j 0 = l.getD j 0 := by
  by_cases hj : j < l.length
  · rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getD_eq_getElem _ _ hj,
      List.getElem_set_ne (Ne.symm hne)]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

/-- Marking the 4 flags of edge `x` dead preserves length and sets `dead'[z] = 0 ↔ dead[z] = 0 ∧ ¬ SameEdge x`. -/
theorem markEdgeDead_spec {F : ℕ} {t0 t1 t2 real dead : List ℕ} {M : BaseMap}
    (hM : M.IsClosed) (lg : LiveGeom F t0 t1 t2 real dead M) (x : Fin M.F) :
    let zx := (lg.equiv x).1.1
    let dead' := markEdgeDead t0 t2 dead zx
    dead'.length = F ∧
    (∀ z : Fin F, dead'.getD z.1 0 = 0 ↔
      ∃ (hd : dead.getD z.1 0 = 0), ¬ M.SameEdge x (lg.equiv.symm ⟨z, hd⟩)) ∧
    (∀ i : Fin M.F, dead'.getD (lg.equiv i).1.1 0 = 0 ↔ ¬ M.SameEdge x i) := by
  intro zx dead'
  have hlen : dead'.length = F := by simp [dead', markEdgeDead, lg.len_dead]
  have hz0 : t0.getD zx 0 = (lg.equiv (M.t0 x)).1.1 := (lg.map_t0 x).symm
  have hz2 : t2.getD zx 0 = (lg.equiv (M.t2 x)).1.1 := (lg.map_t2 x).symm
  have hz02 : t0.getD (lg.equiv (M.t2 x)).1.1 0 = (lg.equiv (M.t0 (M.t2 x))).1.1 :=
    (lg.map_t0 (M.t2 x)).symm
  have hdead_iff : ∀ z : Fin F, dead'.getD z.1 0 = 0 ↔
      dead.getD z.1 0 = 0 ∧
      z.1 ≠ zx ∧ z.1 ≠ (lg.equiv (M.t0 x)).1.1 ∧
      z.1 ≠ (lg.equiv (M.t2 x)).1.1 ∧ z.1 ≠ (lg.equiv (M.t0 (M.t2 x))).1.1 := by
    intro z
    have hlt0 : zx < dead.length := lg.len_dead ▸ (lg.equiv x).1.2
    have hlt1 : (lg.equiv (M.t0 x)).1.1 < dead.length := lg.len_dead ▸ (lg.equiv (M.t0 x)).1.2
    have hlt2 : (lg.equiv (M.t2 x)).1.1 < dead.length := lg.len_dead ▸ (lg.equiv (M.t2 x)).1.2
    have hlt3 : (lg.equiv (M.t0 (M.t2 x))).1.1 < dead.length := lg.len_dead ▸ (lg.equiv (M.t0 (M.t2 x))).1.2
    dsimp only [dead', markEdgeDead]
    rw [hz0, hz2, hz02]
    by_cases c3 : z.1 = (lg.equiv (M.t0 (M.t2 x))).1.1
    · rw [c3, getD_set_eq (by simp [hlt3])]; simp
    · rw [getD_set_ne c3]
      by_cases c2 : z.1 = (lg.equiv (M.t2 x)).1.1
      · rw [c2, getD_set_eq (by simp [hlt2])]; simp
      · rw [getD_set_ne c2]
        by_cases c1 : z.1 = (lg.equiv (M.t0 x)).1.1
        · rw [c1, getD_set_eq (by simp [hlt1])]; simp
        · rw [getD_set_ne c1]
          by_cases c0 : z.1 = zx
          · rw [c0, getD_set_eq hlt0]; simp
          · rw [getD_set_ne c0]; simp [c0, c1, c2, c3]
  have hi_iff : ∀ i : Fin M.F, dead'.getD (lg.equiv i).1.1 0 = 0 ↔ ¬ M.SameEdge x i := by
    intro i
    rw [hdead_iff (lg.equiv i).1, M.toMap.sameEdge_iff hM]
    have h0 : dead.getD (lg.equiv i).1.1 0 = 0 := (lg.equiv i).2
    have hinj : ∀ a b : Fin M.F, (lg.equiv a).1.1 = (lg.equiv b).1.1 ↔ a = b := fun a b =>
      ⟨fun h => lg.equiv.injective (Subtype.ext (Fin.ext h)), fun h => by rw [h]⟩
    simp only [h0, true_and, zx, ne_eq, hinj, not_or]
  refine ⟨hlen, fun z => ?_, hi_iff⟩
  constructor
  · intro h0
    have hd : dead.getD z.1 0 = 0 := ((hdead_iff z).mp h0).1
    refine ⟨hd, ?_⟩
    have := (hi_iff (lg.equiv.symm ⟨z, hd⟩)).mp (by simpa using h0)
    exact this
  · rintro ⟨hd, hnse⟩
    have := (hi_iff (lg.equiv.symm ⟨z, hd⟩)).mpr hnse
    simpa using this

/-- **In-place edge deletion splice lemma (`liveGeom_splice_delEdge`):**
If `dead' = markEdgeDead t0 t2 dead (lg.equiv x)` and `t1'` agrees with `skipDead t2 t1 dead'` on
every surviving flag `u`, then `(t0, t1', t2, real, dead')` is a `LiveGeom` for `M.delEdge x`
whose flag equivalence composes `lg.equiv` with `M.toMap.deleteEdgeEquiv x`. -/
theorem liveGeom_splice_delEdge {F : ℕ} {t0 t1 t1' t2 real dead : List ℕ} {M : BaseMap}
    (hM : M.IsClosed) (lg : LiveGeom F t0 t1 t2 real dead M) (x : Fin M.F)
    (ht1'_len : t1'.length = F)
    (ht1'_eq : ∀ z : Fin F, (markEdgeDead t0 t2 dead (lg.equiv x).1.1).getD z.1 0 = 0 →
      t1'.getD z.1 0 = skipDead t2 t1 (markEdgeDead t0 t2 dead (lg.equiv x).1.1) z.1) :
    let dead' := markEdgeDead t0 t2 dead (lg.equiv x).1.1
    ∃ lg' : LiveGeom F t0 t1' t2 real dead' (M.delEdge x),
      ∀ i : Fin (M.delEdge x).F, (lg'.equiv i).1.1 = (lg.equiv (M.toMap.deleteEdgeEquiv x i).1).1.1 := by
  intro dead'
  obtain ⟨hdead'_len, hdead'_z, hdead'_i⟩ := markEdgeDead_spec hM lg x
  let eDel := M.toMap.deleteEdgeEquiv x
  let toFun : Fin (M.delEdge x).F → {z : Fin F // dead'.getD z.1 0 = 0} := fun i =>
    ⟨(lg.equiv (eDel i).1).1, (hdead'_i (eDel i).1).mpr (eDel i).2⟩
  let invFun : {z : Fin F // dead'.getD z.1 0 = 0} → Fin (M.delEdge x).F := fun z =>
    let h := (hdead'_z z.1).mp z.2
    eDel.symm ⟨lg.equiv.symm ⟨z.1, h.1⟩, h.2⟩
  let eqv : Fin (M.delEdge x).F ≃ {z : Fin F // dead'.getD z.1 0 = 0} :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun i => by
        dsimp only [toFun, invFun]
        exact (Equiv.symm_apply_eq eDel).mpr (Subtype.ext (lg.equiv.symm_apply_apply (eDel i).1))
      right_inv := fun z => by
        dsimp only [toFun, invFun]
        apply Subtype.ext; simp }
  refine ⟨⟨lg.len_t0, ht1'_len, lg.len_t2, lg.len_real, hdead'_len, eqv, ?_, ?_, ?_, ?_⟩, fun _ => rfl⟩
  · intro i
    change (lg.equiv (eDel ((M.toMap.deleteEdge x).t0 i)).1).1.1 = t0.getD (lg.equiv (eDel i).1).1.1 0
    rw [Map.deleteEdgeEquiv_t0]; exact lg.map_t0 (eDel i).1
  · intro i
    change (lg.equiv (eDel ((M.toMap.deleteEdge x).t1 i)).1).1.1 = t1'.getD (lg.equiv (eDel i).1).1.1 0
    rw [ht1'_eq _ ((hdead'_i (eDel i).1).mpr (eDel i).2)]
    unfold skipDead
    set u := (eDel i).1
    have hc1 : t1.getD (lg.equiv u).1.1 0 = (lg.equiv (M.t1 u)).1.1 := (lg.map_t1 u).symm
    have hc2 : t1.getD (t2.getD (lg.equiv (M.t1 u)).1.1 0) 0 = (lg.equiv (M.t1 (M.t2 (M.t1 u)))).1.1 := by
      rw [← lg.map_t2, ← lg.map_t1]
    have hc3 : t1.getD (t2.getD (lg.equiv (M.t1 (M.t2 (M.t1 u)))).1.1 0) 0 =
        (lg.equiv (M.t1 (M.t2 (M.t1 (M.t2 (M.t1 u)))))).1.1 := by
      rw [← lg.map_t2, ← lg.map_t1]
    rw [hc1]
    rcases Map.deleteEdgeEquiv_t1_cases hM x i with ⟨h1, hv⟩ | ⟨h1, h2, hv⟩ | ⟨h1, h2, h3, hv⟩
    · have hd1 : dead'.getD (lg.equiv (M.t1 u)).1.1 0 = 0 := (hdead'_i _).mpr h1
      rw [ite_eq_left (beq_iff_eq.mpr hd1)]
      exact congrArg (fun w => (lg.equiv w).1.1) hv
    · have hd1 : dead'.getD (lg.equiv (M.t1 u)).1.1 0 ≠ 0 := fun h => ((hdead'_i _).mp h) h1
      have hd2 : dead'.getD (lg.equiv (M.t1 (M.t2 (M.t1 u)))).1.1 0 = 0 := (hdead'_i _).mpr h2
      rw [ite_eq_right (by simpa using hd1)]; dsimp only; rw [hc2, ite_eq_left (beq_iff_eq.mpr hd2)]
      exact congrArg (fun w => (lg.equiv w).1.1) hv
    · have hd1 : dead'.getD (lg.equiv (M.t1 u)).1.1 0 ≠ 0 := fun h => ((hdead'_i _).mp h) h1
      have hd2 : dead'.getD (lg.equiv (M.t1 (M.t2 (M.t1 u)))).1.1 0 ≠ 0 := fun h => ((hdead'_i _).mp h) h2
      rw [ite_eq_right (by simpa using hd1)]; dsimp only; rw [hc2, ite_eq_right (by simpa using hd2), hc3]
      exact congrArg (fun w => (lg.equiv w).1.1) hv
  · intro i
    change (lg.equiv (eDel ((M.toMap.deleteEdge x).t2 i)).1).1.1 = t2.getD (lg.equiv (eDel i).1).1.1 0
    rw [Map.deleteEdgeEquiv_t2]; exact lg.map_t2 (eDel i).1
  · intro i; exact lg.map_real (eDel i).1

/-- **In-place edge contraction splice lemma (`liveGeom_splice_conEdge`):**
Exact dual of `liveGeom_splice_delEdge` (using `skipDead t0 t1 dead'` instead of `skipDead t2 t1 dead'`). -/
theorem liveGeom_splice_conEdge {F : ℕ} {t0 t1 t1' t2 real dead : List ℕ} {M : BaseMap}
    (hM : M.IsClosed) (lg : LiveGeom F t0 t1 t2 real dead M) (x : Fin M.F)
    (ht1'_len : t1'.length = F)
    (ht1'_eq : ∀ z : Fin F, (markEdgeDead t0 t2 dead (lg.equiv x).1.1).getD z.1 0 = 0 →
      t1'.getD z.1 0 = skipDead t0 t1 (markEdgeDead t0 t2 dead (lg.equiv x).1.1) z.1) :
    let dead' := markEdgeDead t0 t2 dead (lg.equiv x).1.1
    ∃ lg' : LiveGeom F t0 t1' t2 real dead' (M.conEdge x),
      ∀ i : Fin (M.conEdge x).F, (lg'.equiv i).1.1 = (lg.equiv (M.toMap.dual.deleteEdgeEquiv x i).1).1.1 := by
  intro dead'
  obtain ⟨hdead'_len, hdead'_z, hdead'_i⟩ := markEdgeDead_spec hM lg x
  let eCon := M.toMap.dual.deleteEdgeEquiv x
  have hse_dual : ∀ a : Fin M.F, M.toMap.dual.SameEdge x a ↔ M.SameEdge x a := fun _ =>
    Map.dual_sameEdge_iff
  let toFun : Fin (M.conEdge x).F → {z : Fin F // dead'.getD z.1 0 = 0} := fun i =>
    ⟨(lg.equiv (eCon i).1).1, (hdead'_i (eCon i).1).mpr (fun h => (eCon i).2 ((hse_dual _).mpr h))⟩
  let invFun : {z : Fin F // dead'.getD z.1 0 = 0} → Fin (M.conEdge x).F := fun z =>
    let h := (hdead'_z z.1).mp z.2
    eCon.symm ⟨lg.equiv.symm ⟨z.1, h.1⟩, fun hse => h.2 ((hse_dual _).mp hse)⟩
  let eqv : Fin (M.conEdge x).F ≃ {z : Fin F // dead'.getD z.1 0 = 0} :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun i => by
        dsimp only [toFun, invFun]
        exact (Equiv.symm_apply_eq eCon).mpr (Subtype.ext (lg.equiv.symm_apply_apply (eCon i).1))
      right_inv := fun z => by
        dsimp only [toFun, invFun]
        apply Subtype.ext; simp }
  refine ⟨⟨lg.len_t0, ht1'_len, lg.len_t2, lg.len_real, hdead'_len, eqv, ?_, ?_, ?_, ?_⟩, fun _ => rfl⟩
  · intro i
    change (lg.equiv (eCon ((M.toMap.dual.deleteEdge x).t2 i)).1).1.1 = t0.getD (lg.equiv (eCon i).1).1.1 0
    have ht : (eCon ((M.toMap.dual.deleteEdge x).t2 i)).1 = M.t0 (eCon i).1 :=
      Map.deleteEdgeEquiv_t2 M.toMap.dual x i
    rw [ht]; exact lg.map_t0 (eCon i).1
  · intro i
    change (lg.equiv (eCon ((M.toMap.dual.deleteEdge x).t1 i)).1).1.1 = t1'.getD (lg.equiv (eCon i).1).1.1 0
    rw [ht1'_eq _ ((hdead'_i (eCon i).1).mpr (fun h => (eCon i).2 ((hse_dual _).mpr h)))]
    unfold skipDead
    set u := (eCon i).1
    have hc1 : t1.getD (lg.equiv u).1.1 0 = (lg.equiv (M.t1 u)).1.1 := (lg.map_t1 u).symm
    have hc2 : t1.getD (t0.getD (lg.equiv (M.t1 u)).1.1 0) 0 = (lg.equiv (M.t1 (M.t0 (M.t1 u)))).1.1 := by
      rw [← lg.map_t0, ← lg.map_t1]
    have hc3 : t1.getD (t0.getD (lg.equiv (M.t1 (M.t0 (M.t1 u)))).1.1 0) 0 =
        (lg.equiv (M.t1 (M.t0 (M.t1 (M.t0 (M.t1 u)))))).1.1 := by
      rw [← lg.map_t0, ← lg.map_t1]
    rw [hc1]
    have hMd := Map.dual_isClosed_iff.mpr hM
    rcases Map.deleteEdgeEquiv_t1_cases hMd x i with ⟨h1, hv⟩ | ⟨h1, h2, hv⟩ | ⟨h1, h2, h3, hv⟩
    · have h1' : ¬ M.SameEdge x (M.t1 u) := fun h => h1 ((hse_dual _).mpr h)
      have hd1 : dead'.getD (lg.equiv (M.t1 u)).1.1 0 = 0 := (hdead'_i _).mpr h1'
      rw [ite_eq_left (beq_iff_eq.mpr hd1)]
      exact congrArg (fun w => (lg.equiv w).1.1) hv
    · have h1' : M.SameEdge x (M.t1 u) := (hse_dual _).mp h1
      have h2' : ¬ M.SameEdge x (M.t1 (M.t0 (M.t1 u))) := fun h => h2 ((hse_dual _).mpr h)
      have hd1 : dead'.getD (lg.equiv (M.t1 u)).1.1 0 ≠ 0 := fun h => ((hdead'_i _).mp h) h1'
      have hd2 : dead'.getD (lg.equiv (M.t1 (M.t0 (M.t1 u)))).1.1 0 = 0 := (hdead'_i _).mpr h2'
      rw [ite_eq_right (by simpa using hd1)]; dsimp only; rw [hc2, ite_eq_left (beq_iff_eq.mpr hd2)]
      exact congrArg (fun w => (lg.equiv w).1.1) hv
    · have h1' : M.SameEdge x (M.t1 u) := (hse_dual _).mp h1
      have h2' : M.SameEdge x (M.t1 (M.t0 (M.t1 u))) := (hse_dual _).mp h2
      have hd1 : dead'.getD (lg.equiv (M.t1 u)).1.1 0 ≠ 0 := fun h => ((hdead'_i _).mp h) h1'
      have hd2 : dead'.getD (lg.equiv (M.t1 (M.t0 (M.t1 u)))).1.1 0 ≠ 0 := fun h => ((hdead'_i _).mp h) h2'
      rw [ite_eq_right (by simpa using hd1)]; dsimp only; rw [hc2, ite_eq_right (by simpa using hd2), hc3]
      exact congrArg (fun w => (lg.equiv w).1.1) hv
  · intro i
    change (lg.equiv (eCon ((M.toMap.dual.deleteEdge x).t0 i)).1).1.1 = t2.getD (lg.equiv (eCon i).1).1.1 0
    have ht : (eCon ((M.toMap.dual.deleteEdge x).t0 i)).1 = M.t2 (eCon i).1 :=
      Map.deleteEdgeEquiv_t0 M.toMap.dual x i
    rw [ht]; exact lg.map_t2 (eCon i).1
  · intro i; exact lg.map_real (eCon i).1

/-! ## 4. BFS forest completeness and linear-size Euler bound -/

/-- **Primal BFS forest completeness (Pass 1):**
In a valid `BaseMap`, if a vertex-invariant predicate `vis` is nonempty, holds on every labeled
flag, and is closed across every non-real edge (`M.real x = false → vis x → vis (M.t0 x)`), then
`vis` holds on EVERY flag of `M`. -/
theorem primal_forest_complete {M : BaseMap} (hM : M.IsValid) {vis : Fin M.F → Bool}
    (hne : ∃ z : Fin M.F, vis z = true)
    (hinv : ∀ a b : Fin M.F, M.SameVertex a b → vis a = vis b)
    (hlab : ∀ z : Fin M.F, M.lab z ≠ none → vis z = true)
    (hstep : ∀ z : Fin M.F, M.real z = false → vis z = true → vis (M.t0 z) = true) :
    ∀ z : Fin M.F, vis z = true := by
  have hclosed : ∀ a b : Fin M.F, M.step a b → vis a = vis b := by
    rintro a _ (rfl | rfl | rfl)
    · cases hr : M.real a
      · cases ha : vis a
        · cases h0 : vis (M.t0 a)
          · rfl
          · have := hstep (M.t0 a) (by rw [(hM.2.1 a).1, hr]) h0
            rw [hM.1.1.t0_t0] at this; rw [this] at ha; cases ha
        · exact (hstep a hr ha).symm
      · have h1 := hlab a (hM.2.2.1 a hr).1
        have h2 := hlab (M.t0 a) (hM.2.2.1 a hr).2.1
        rw [h1, h2]
    · exact hinv a (M.t1 a) (M.toMap.sameVertex_t1 a)
    · exact hinv a (M.t2 a) (M.toMap.sameVertex_t2 a)
  obtain ⟨z₀, hz₀⟩ := hne
  intro z
  have heq := eqvGen_cls_eq vis hclosed (hM.1.1.connected z₀ z)
  exact heq.symm.trans hz₀

/-- **Dual BFS forest completeness (Pass 2):**
In a valid `BaseMap`, if a face-invariant predicate `vis` is nonempty, holds on every flag of every
real edge (`M.real z = true → vis z = true`), and is closed across every non-real dual edge
(`M.real z = false → vis z = true → vis (M.t2 z) = true`), then `vis` holds on EVERY flag of `M`. -/
theorem dual_forest_complete {M : BaseMap} (hM : M.IsValid) {vis : Fin M.F → Bool}
    (hne : ∃ z : Fin M.F, vis z = true)
    (hinv : ∀ a b : Fin M.F, M.SameFace a b → vis a = vis b)
    (hreal : ∀ z : Fin M.F, M.real z = true → vis z = true)
    (hstep : ∀ z : Fin M.F, M.real z = false → vis z = true → vis (M.t2 z) = true) :
    ∀ z : Fin M.F, vis z = true := by
  have hclosed : ∀ a b : Fin M.F, M.step a b → vis a = vis b := by
    rintro a _ (rfl | rfl | rfl)
    · exact hinv a (M.t0 a) (M.toMap.sameFace_t0 a)
    · exact hinv a (M.t1 a) (M.toMap.sameFace_t1 a)
    · cases hr : M.real a
      · cases ha : vis a
        · cases h2 : vis (M.t2 a)
          · rfl
          · have := hstep (M.t2 a) (by rw [(hM.2.1 a).2, hr]) h2
            rw [hM.1.1.t2_t2] at this; rw [this] at ha; cases ha
        · exact (hstep a hr ha).symm
      · have h1 := hreal a hr
        have h2 := hreal (M.t2 a) (by rw [(hM.2.1 a).2, hr])
        rw [h1, h2]
  obtain ⟨z₀, hz₀⟩ := hne
  intro z
  have heq := eqvGen_cls_eq vis hclosed (hM.1.1.connected z₀ z)
  exact heq.symm.trans hz₀

/-- **Linear-size Euler bound for a compressed `BaseMap` (`compressed_F_le`):**
If `M` is a valid `BaseMap` on a surface of Euler genus `2 - χ ≤ σ`, whose labeled vertices lie in
`P`, whose real edges join unordered pairs in a list `edges`, with `b ≤ σ` marked faces `faces`,
and after Pass 1 & Pass 2 either `E ≤ 1` or:
* `V ≤ 1 ∨ ∀ z, M.lab z ≠ none` (every vertex is labeled, or only 1 vertex remains), and
* `F_face ≤ 1 ∨ ∀ z, (∃ i, M.SameFace (faces i) z) ∨ (∃ w, M.SameFace z w ∧ M.real w = true)`
  (every face is either marked or incident to a real edge, or only 1 face remains),
then `M.F ≤ 4 * (P.card + 2 * edges.length + 2 * σ + 1)`. -/
theorem compressed_F_le {M : BaseMap} (hM : M.IsValid) {σ : ℕ}
    (hgenus : 2 - M.eulerChar ≤ (σ : ℤ))
    {P : Finset ℕ} (hnodes : ∀ v, M.IsNode v → v ∈ P)
    {edges : List (ℕ × ℕ)}
    (hreal_sub : ∀ u v, M.BaseAdj u v → ∃ e ∈ edges, Joins e u v)
    {b : ℕ} (hb : b ≤ σ) (faces : Fin b → Fin M.F)
    (hV_cond : Nat.card (Quot M.vStep) ≤ 1 ∨ ∀ z : Fin M.F, M.lab z ≠ none)
    (hF_cond : Nat.card (Quot M.fStep) ≤ 1 ∨
      ∀ z : Fin M.F, (∃ i : Fin b, M.SameFace (faces i) z) ∨
        (∃ w : Fin M.F, M.SameFace z w ∧ M.real w = true)) :
    M.F ≤ 4 * (P.card + 2 * edges.length + 2 * σ + 1) := by
  classical
  have hF4 := M.toMap.F_eq_four_mul_edges hM.1.1
  by_cases hE1 : Nat.card (Quot M.eStep) ≤ 1
  · omega
  -- Bound `V ≤ P.card + 1`.
  have hV_le : Nat.card (Quot M.vStep) ≤ P.card + 1 := by
    rcases hV_cond with h1 | hall
    · omega
    · let f : Fin M.F → P := fun z =>
        ⟨(M.lab z).get (Option.isSome_iff_ne_none.mpr (hall z)),
          hnodes _ ⟨z, (Option.some_get _).symm⟩⟩
      let cls : Quot M.vStep → P := Quot.lift f fun a b hab => by
        have hl : M.lab a = M.lab b := hM.lab_eq_of_sameVertex (Quot.sound hab)
        apply Subtype.ext; dsimp only [f]
        exact Option.some.inj ((Option.some_get _).trans (hl.trans (Option.some_get _).symm))
      have hinj : Function.Injective cls := by
        intro q₁ q₂ hq
        obtain ⟨a, rfl⟩ := Quot.exists_rep q₁
        obtain ⟨b, rfl⟩ := Quot.exists_rep q₂
        have hval : (f a).1 = (f b).1 := congrArg Subtype.val hq
        have ha : M.lab a = some (f a).1 := (Option.some_get _).symm
        have hb : M.lab b = some (f a).1 := by rw [hval]; exact (Option.some_get _).symm
        exact hM.1.2.2 a b (f a).1 ha hb
      let _ : Finite (Quot M.vStep) := Finite.of_surjective (Quot.mk M.vStep) Quot.exists_rep
      have hle := Nat.card_le_card_of_injective cls hinj
      rw [Nat.card_eq_fintype_card (α := ↥P), Fintype.card_coe] at hle
      omega
  -- Bound real edges `E_real ≤ edges.length`, hence faces incident to real edges `≤ 2 * edges.length`.
  let RealEdge := {q : Quot M.eStep // ∃ z : Fin M.F, Quot.mk M.eStep z = q ∧ M.real z = true}
  have hReal_le : Nat.card RealEdge ≤ edges.length := by
    have hidx_ex : ∀ q : RealEdge, ∃ idx : Fin edges.length,
        ∃ z : Fin M.F, Quot.mk M.eStep z = q.1 ∧ M.real z = true ∧
          ∃ u v, M.lab z = some u ∧ M.lab (M.t0 z) = some v ∧ Joins edges[idx] u v := by
      rintro ⟨q, z, rfl, hrz⟩
      obtain ⟨hu_ne, hv_ne, _⟩ := hM.2.2.1 z hrz
      obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp hu_ne
      obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hv_ne
      obtain ⟨e, he, hj⟩ := hreal_sub u v ⟨z, hrz, hu, hv⟩
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp he
      exact ⟨⟨idx, hidx⟩, z, rfl, hrz, u, v, hu, hv, hj⟩
    choose toIdx htoIdx using hidx_ex
    have hinj : Function.Injective toIdx := by
      intro q₁ q₂ hEq
      obtain ⟨z₁, hz₁, hr₁, u₁, v₁, hu₁, hv₁, hj₁⟩ := htoIdx q₁
      obtain ⟨z₂, hz₂, hr₂, u₂, v₂, hu₂, hv₂, hj₂⟩ := htoIdx q₂
      rw [hEq] at hj₁
      have hsym : s(M.lab z₁, M.lab (M.t0 z₁)) = s(M.lab z₂, M.lab (M.t0 z₂)) := by
        rw [hu₁, hv₁, hu₂, hv₂]
        rcases hj₁ with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases hj₂ with ⟨a2, b2⟩ | ⟨a2, b2⟩
        · rw [← a1, ← b1, ← a2, ← b2]
        · rw [← a1, ← b1, ← a2, ← b2, Sym2.eq_swap]
        · rw [← a1, ← b1, ← a2, ← b2, Sym2.eq_swap]
        · rw [← a1, ← b1, ← a2, ← b2]
      have hse := hM.2.2.2 z₁ z₂ hr₁ hr₂ hsym
      exact Subtype.ext (hz₁.symm.trans (hse.trans hz₂))
    have _ : Finite RealEdge := Subtype.finite
    simpa [Nat.card_fin] using Nat.card_le_card_of_injective toIdx hinj
  -- Bound `F_face ≤ b + 2 * edges.length + 1`.
  have hF_le : Nat.card (Quot M.fStep) ≤ b + 2 * edges.length + 1 := by
    rcases hF_cond with h1 | hall
    · omega
    · -- Surject `Fin b ⊕ (RealEdge × Bool)` onto `Quot M.fStep`!
      let repOf : RealEdge → Fin M.F := fun q => q.2.choose
      have hrep_spec : ∀ q : RealEdge, Quot.mk M.eStep (repOf q) = q.1 ∧ M.real (repOf q) = true :=
        fun q => q.2.choose_spec
      let surj : Fin b ⊕ (RealEdge × Bool) → Quot M.fStep
        | Sum.inl i => Quot.mk M.fStep (faces i)
        | Sum.inr (q, false) => Quot.mk M.fStep (repOf q)
        | Sum.inr (q, true) => Quot.mk M.fStep (M.t2 (repOf q))
      have hsurj : Function.Surjective surj := by
        intro q
        obtain ⟨z, rfl⟩ := Quot.exists_rep q
        rcases hall z with ⟨i, hi⟩ | ⟨w, hzw, hrw⟩
        · exact ⟨Sum.inl i, hi⟩
        · let rq : RealEdge := ⟨Quot.mk M.eStep w, w, rfl, hrw⟩
          have hse : M.SameEdge (repOf rq) w := (hrep_spec rq).1
          rcases (M.toMap.sameEdge_iff hM.1.1).mp hse with h | h | h | h
          · refine ⟨Sum.inr (rq, false), ?_⟩; change M.SameFace (repOf rq) z; rw [← h]; exact hzw.symm
          · refine ⟨Sum.inr (rq, false), ?_⟩; change M.SameFace (repOf rq) z
            exact (M.toMap.sameFace_t0 _).trans (by rw [← h]; exact hzw.symm)
          · refine ⟨Sum.inr (rq, true), ?_⟩; change M.SameFace (M.t2 (repOf rq)) z; rw [← h]; exact hzw.symm
          · refine ⟨Sum.inr (rq, true), ?_⟩; change M.SameFace (M.t2 (repOf rq)) z
            exact (M.toMap.sameFace_t0 _).trans (by rw [← h]; exact hzw.symm)
      have _ : Finite (Quot M.fStep) := Finite.of_surjective (Quot.mk M.fStep) Quot.exists_rep
      have _ : Finite (Quot M.eStep) := Finite.of_surjective (Quot.mk M.eStep) Quot.exists_rep
      have _ : Finite RealEdge := Subtype.finite
      let _ : Fintype RealEdge := Fintype.ofFinite RealEdge
      have hcard := Nat.card_le_card_of_surjective surj hsurj
      rw [card_sum_eq, Nat.card_fin, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool),
        Fintype.card_bool] at hcard
      omega
  -- Combine with Euler's formula `M.eulerChar = V - E + F_face` and `2 - M.eulerChar ≤ σ`!
  unfold Map.eulerChar at hgenus
  omega

end

end MinorDecomp
