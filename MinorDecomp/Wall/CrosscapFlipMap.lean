module

public import MinorDecomp.Maps.KeepSurface
public import MinorDecomp.Maps.Surfaces
public import MinorDecomp.Nest.BandSurface
public import MinorDecomp.Nest.DiskPaste
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Rotate
import MinorDecomp.Wram.FastArithHook

/-!
# Cube skeleton, `t1` face reversal, and ladder-rung splitting for crosscap Case 2

This file builds the sphere-map plumbing needed to construct the untwisted cylinder `S_flip` in
Case 2 of `[GSW, Lemma 7.1]` for crosscap transactions:

1. `cubeBaseMap`: concrete 48-flag sphere cube (`V = 8, E = 12, F = 6, χ = 2`, orientable) with
   six simple 4-gon faces `f_out`, `f_center`, `f_RecX`, `f_GapR`, `f_RecY`, `f_GapL`.
2. `cubeSkeleton_exists`: subdivides the 8 boundary edges of `cubeBaseMap` via
   `NodeMap.subdivideEdgeList`, producing a valid sphere `NodeMap` whose 6 simple faces carry the
   exact boundary sequences of the outer boundary cycle, center vortex, two rectangles, and two
   gaps.
3. `faceLabs_t1_reverse` and `isSimpleFace_t1_cc`: switching the starting flag of a simple face `f`
   to `M.t1 f` keeps `IsSimpleFace` and reverses the boundary cycle (`Rec_Y` reflection at zero
   cost because combinatorial maps are unoriented).
4. `NodeMap.pasteSimpleFace_by_faceLabs`: pasting along a simple face, preserving
   `AppearsAround`, `faceLabs`, `IsSimpleFace`, and face-disjointness.
5. `addLadderRungs`: splits a simple gap face into `k` pairwise face-disjoint faces via `k - 1`
   applications of `Map.addEdge` across nested pairs `(a m, b m)`, giving `AppearsAround (gapFace m) [a m, b m]`
   while leaving every other face completely untouched.
-/

namespace MinorDecomp

namespace Wall

/-! ## 1. Finite map helpers and `cubeBaseMap` -/

section CubeBase

private lemma cc_eqvGen_to_root {N : ℕ} {r : Fin N → Fin N → Prop}
    (root : Fin N → Fin N) (par : Fin N → Fin N) (dist : Fin N → ℕ)
    (h0 : ∀ z, dist z = 0 → z = root z)
    (hstep : ∀ z, dist z ≠ 0 → r z (par z) ∧ root (par z) = root z ∧ dist (par z) < dist z)
    (z : Fin N) : Relation.EqvGen r z (root z) := by
  suffices h : ∀ d (z : Fin N), dist z ≤ d → Relation.EqvGen r z (root z) from h (dist z) z le_rfl
  intro d
  induction d with
  | zero =>
    intro z hz
    exact (h0 z (Nat.eq_zero_of_le_zero hz)) ▸ Relation.EqvGen.refl z
  | succ d ih =>
    intro z hz
    by_cases hdz : dist z = 0
    · exact (h0 z hdz) ▸ Relation.EqvGen.refl z
    · obtain ⟨hr, hrt, hlt⟩ := hstep z hdz
      exact Relation.EqvGen.trans _ (par z) _ (Relation.EqvGen.rel _ _ hr)
        (hrt ▸ ih (par z) (by omega))

private lemma cc_quot_cls_of_forest {N K : ℕ} {r : Fin N → Fin N → Prop}
    (cls : Fin N → Fin K) (rep : Fin K → Fin N) (par : Fin N → Fin N) (dist : Fin N → ℕ)
    (hrep : ∀ k, cls (rep k) = k)
    (hinv : ∀ a b, r a b → cls a = cls b)
    (h0 : ∀ z, dist z = 0 → z = rep (cls z))
    (hstep : ∀ z, dist z ≠ 0 → r z (par z) ∧ dist (par z) < dist z) :
    Nat.card (Quot r) = K ∧ ∀ a b : Fin N, Quot.mk r a = Quot.mk r b ↔ cls a = cls b := by
  have hreach : ∀ z : Fin N, Relation.EqvGen r z (rep (cls z)) :=
    cc_eqvGen_to_root (fun z => rep (cls z)) par dist h0 (fun z hz =>
      let ⟨hr, hlt⟩ := hstep z hz
      ⟨hr, congrArg rep (hinv z (par z) hr).symm, hlt⟩)
  have hsurj : Function.Surjective cls := fun k => ⟨rep k, hrep k⟩
  have hconn : ∀ a b, cls a = cls b → Relation.EqvGen r a b := fun a b hab =>
    Relation.EqvGen.trans _ (rep (cls a)) _ (hreach a) (hab ▸ (hreach b).symm)
  refine ⟨card_quot_fin_eq cls hsurj hinv hconn, fun a b => ⟨?_, fun h => Quot.eqvGen_sound (hconn a b h)⟩⟩
  intro h
  have heqv : Relation.EqvGen r a b := (Quot.eq (r := r)).mp h
  clear h
  induction heqv with
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  | rel _ _ hr => exact hinv _ _ hr

private lemma cc_minimalPeriod_eq_of_fin {α : Type*} {f : α → α} {x : α} {n : ℕ}
    (hn : 0 < n) (hper : f^[n] x = x) (hmin : ∀ m : Fin n, 0 < m.1 → f^[m.1] x ≠ x) :
    Function.minimalPeriod f x = n := by
  have hle : Function.minimalPeriod f x ≤ n := Function.IsPeriodicPt.minimalPeriod_le hn hper
  have hpos : 0 < Function.minimalPeriod f x := Function.IsPeriodicPt.minimalPeriod_pos hn hper
  by_contra hne
  exact hmin ⟨Function.minimalPeriod f x, lt_of_le_of_ne hle hne⟩ hpos Function.iterate_minimalPeriod

private def ccArrFin {N K : ℕ} (a : Array ℕ) (h : ∀ i : Fin N, a.getD i.1 0 < K) (z : Fin N) :
    Fin K := ⟨a.getD z.1 0, h z⟩

/-- **Cube base map:** 8 vertices (`0..7`), 12 edges (`Fin 48`), 6 simple 4-gon faces:
* `f_out` (`0`): `[0, 4, 8, 12]` (vertices `0, 1, 2, 3`),
* `f_center` (`31`): `[31, 27, 23, 19]` (vertices `4, 7, 6, 5`),
* `f_RecX` (`32`): `[32, 16, 39, 3]` (vertices `0, 4, 5, 1`),
* `f_GapR` (`36`): `[36, 20, 43, 7]` (vertices `1, 5, 6, 2`),
* `f_RecY` (`40`): `[40, 24, 47, 11]` (vertices `2, 6, 7, 3`),
* `f_GapL` (`44`): `[44, 28, 35, 15]` (vertices `3, 7, 4, 0`). -/
@[expose] public abbrev cubeBaseMap : Map :=
  mkBaseMap 48 (by decide)
    #[13, 4, 32, 38, 1, 8, 36, 42, 5, 12, 40, 46, 9, 0, 44, 34,
      33, 39, 31, 22, 37, 43, 19, 26, 41, 47, 23, 30, 45, 35, 27, 18,
      2, 16, 15, 29, 6, 20, 3, 17, 10, 24, 7, 21, 14, 28, 11, 25]
    (by decide)

private def cVCls : Fin 48 → Fin 8 :=
  ccArrFin #[0, 1, 0, 1, 1, 2, 1, 2, 2, 3, 2, 3, 3, 0, 3, 0,
    4, 5, 4, 5, 5, 6, 5, 6, 6, 7, 6, 7, 7, 4, 7, 4,
    0, 4, 0, 4, 1, 5, 1, 5, 2, 6, 2, 6, 3, 7, 3, 7] (by decide)

private def cVRep : Fin 8 → Fin 48 :=
  ccArrFin #[0, 1, 5, 9, 16, 17, 21, 25] (by decide)

private def cVPar : Fin 48 → Fin 48 :=
  ccArrFin #[0, 1, 0, 1, 1, 5, 4, 5, 5, 9, 8, 9, 9, 0, 12, 13,
    16, 17, 16, 17, 37, 21, 19, 21, 41, 25, 23, 25, 45, 35, 27, 18,
    2, 16, 15, 33, 6, 39, 3, 17, 10, 43, 7, 21, 14, 47, 11, 25] (by decide)

private def cVDist : Fin 48 → ℕ :=
  fun z => (#[0, 0, 1, 1, 1, 0, 2, 1, 1, 0, 2, 1, 1, 1, 2, 2,
    0, 0, 1, 1, 3, 0, 2, 1, 3, 0, 2, 1, 3, 3, 2, 2,
    2, 1, 3, 2, 3, 2, 2, 1, 3, 2, 2, 1, 3, 2, 2, 1]).getD z.1 0

private def cFCls : Fin 48 → Fin 6 :=
  ccArrFin #[0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 5, 5,
    2, 2, 1, 1, 3, 3, 1, 1, 4, 4, 1, 1, 5, 5, 1, 1,
    2, 2, 5, 5, 3, 3, 2, 2, 4, 4, 3, 3, 5, 5, 4, 4] (by decide)

private def cFRep : Fin 6 → Fin 48 :=
  ccArrFin #[0, 18, 2, 6, 10, 14] (by decide)

private def cFPar : Fin 48 → Fin 48 :=
  ccArrFin #[0, 0, 2, 2, 1, 4, 6, 6, 5, 12, 10, 10, 13, 0, 14, 14,
    33, 39, 18, 18, 37, 43, 19, 22, 41, 47, 23, 30, 45, 35, 31, 18,
    2, 32, 15, 34, 6, 36, 3, 38, 10, 40, 7, 42, 14, 44, 11, 46] (by decide)

private def cFDist : Fin 48 → ℕ :=
  fun z => (#[0, 1, 0, 1, 2, 3, 0, 1, 4, 3, 0, 1, 2, 1, 0, 1,
    3, 4, 0, 1, 3, 4, 2, 3, 3, 4, 4, 3, 3, 4, 2, 1,
    1, 2, 2, 3, 1, 2, 2, 3, 1, 2, 2, 3, 1, 2, 2, 3]).getD z.1 0

private def cCPar : Fin 48 → Fin 48 :=
  ccArrFin #[0, 0, 0, 1, 1, 4, 4, 5, 5, 12, 8, 9, 13, 0, 12, 13,
    33, 39, 16, 17, 37, 43, 20, 21, 41, 47, 24, 25, 45, 35, 28, 29,
    2, 32, 15, 34, 6, 36, 3, 38, 10, 40, 7, 42, 14, 44, 11, 46] (by decide)

private def cCDist : Fin 48 → ℕ :=
  fun z => (#[0, 1, 1, 2, 2, 3, 3, 4, 4, 3, 5, 4, 2, 1, 3, 2,
    4, 5, 5, 6, 6, 7, 7, 8, 8, 7, 9, 8, 6, 5, 7, 6,
    2, 3, 3, 4, 4, 5, 3, 4, 6, 7, 5, 6, 4, 5, 5, 6]).getD z.1 0

private theorem cubeBaseMap_isClosed : cubeBaseMap.IsClosed := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro a b
  have hreach : ∀ z : Fin 48, Relation.EqvGen cubeBaseMap.step z ⟨0, by decide⟩ :=
    cc_eqvGen_to_root (fun _ => ⟨0, by decide⟩) cCPar cCDist (by decide)
      (fun z hz => by
        have hstep : (cCPar z = cubeBaseMap.t0 z ∨ cCPar z = cubeBaseMap.t1 z ∨ cCPar z = cubeBaseMap.t2 z) ∧
            cCDist (cCPar z) < cCDist z := by revert z hz; decide
        refine ⟨?_, rfl, hstep.2⟩
        rcases hstep.1 with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h))
  exact Relation.EqvGen.trans a ⟨0, by decide⟩ b (hreach a) (hreach b).symm

private theorem cubeBaseMap_vStep_quot :
    Nat.card (Quot cubeBaseMap.vStep) = 8 ∧
    ∀ a b : Fin 48, cubeBaseMap.SameVertex a b ↔ cVCls a = cVCls b := by
  exact cc_quot_cls_of_forest cVCls cVRep cVPar cVDist (by decide)
    (fun a b hab => by
      rcases hab with rfl | rfl
      · revert a; decide
      · revert a; decide)
    (by decide)
    (fun z hz => by
      have h : (cVPar z = cubeBaseMap.t1 z ∨ cVPar z = cubeBaseMap.t2 z) ∧ cVDist (cVPar z) < cVDist z := by
        revert z hz; decide
      refine ⟨?_, h.2⟩
      rcases h.1 with h1 | h2
      · exact Or.inl h1
      · exact Or.inr h2)

private theorem cubeBaseMap_fStep_quot :
    Nat.card (Quot cubeBaseMap.fStep) = 6 ∧
    ∀ a b : Fin 48, cubeBaseMap.SameFace a b ↔ cFCls a = cFCls b := by
  exact cc_quot_cls_of_forest cFCls cFRep cFPar cFDist (by decide)
    (fun a b hab => by
      rcases hab with rfl | rfl
      · revert a; decide
      · revert a; decide)
    (by decide)
    (fun z hz => by
      have h : (cFPar z = cubeBaseMap.t0 z ∨ cFPar z = cubeBaseMap.t1 z) ∧ cFDist (cFPar z) < cFDist z := by
        revert z hz; decide
      refine ⟨?_, h.2⟩
      rcases h.1 with h1 | h2
      · exact Or.inl h1
      · exact Or.inr h2)

private theorem cubeBaseMap_eulerChar : cubeBaseMap.eulerChar = 2 := by
  have hE : Nat.card (Quot cubeBaseMap.eStep) = 12 := by
    have h4 := cubeBaseMap.F_eq_four_mul_edges cubeBaseMap_isClosed
    change 48 = 4 * Nat.card (Quot cubeBaseMap.eStep) at h4; omega
  unfold Map.eulerChar
  rw [cubeBaseMap_vStep_quot.1, hE, cubeBaseMap_fStep_quot.1]; omega

private lemma cc_isSimpleFace_of_cls {M : Map} {KV KF : ℕ}
    {vCls : Fin M.F → Fin KV} {fCls : Fin M.F → Fin KF}
    (hv : ∀ a b, M.SameVertex a b ↔ vCls a = vCls b)
    (hf : ∀ a b, M.SameFace a b ↔ fCls a = fCls b)
    {r : Fin M.F} {L : ℕ} (hfl : M.faceLength r = L)
    (h1 : ∀ z : Fin M.F, fCls r = fCls z → fCls r ≠ fCls (M.t2 z))
    (h2 : ∀ i j : Fin L, vCls (M.faceStep^[i.1] r) = vCls (M.faceStep^[j.1] r) → i = j) :
    M.IsSimpleFace r := by
  refine ⟨fun z hz1 hz2 => h1 z ((hf r z).mp hz1) ((hf r (M.t2 z)).mp hz2), fun i j hij => ?_⟩
  have h := h2 ⟨i.1, hfl ▸ i.2⟩ ⟨j.1, hfl ▸ j.2⟩ ((hv _ _).mp hij)
  exact Fin.ext (Fin.mk.inj h)

private theorem cubeBaseMap_faces :
    cubeBaseMap.IsSimpleFace ⟨0, by decide⟩ ∧
    cubeBaseMap.IsSimpleFace ⟨31, by decide⟩ ∧
    cubeBaseMap.IsSimpleFace ⟨32, by decide⟩ ∧
    cubeBaseMap.IsSimpleFace ⟨36, by decide⟩ ∧
    cubeBaseMap.IsSimpleFace ⟨40, by decide⟩ ∧
    cubeBaseMap.IsSimpleFace ⟨44, by decide⟩ ∧
    cubeBaseMap.faceFlags ⟨0, by decide⟩ = [⟨0, by decide⟩, ⟨4, by decide⟩, ⟨8, by decide⟩, ⟨12, by decide⟩] ∧
    cubeBaseMap.faceFlags ⟨31, by decide⟩ = [⟨31, by decide⟩, ⟨27, by decide⟩, ⟨23, by decide⟩, ⟨19, by decide⟩] ∧
    cubeBaseMap.faceFlags ⟨32, by decide⟩ = [⟨32, by decide⟩, ⟨16, by decide⟩, ⟨39, by decide⟩, ⟨3, by decide⟩] ∧
    cubeBaseMap.faceFlags ⟨36, by decide⟩ = [⟨36, by decide⟩, ⟨20, by decide⟩, ⟨43, by decide⟩, ⟨7, by decide⟩] ∧
    cubeBaseMap.faceFlags ⟨40, by decide⟩ = [⟨40, by decide⟩, ⟨24, by decide⟩, ⟨47, by decide⟩, ⟨11, by decide⟩] ∧
    cubeBaseMap.faceFlags ⟨44, by decide⟩ = [⟨44, by decide⟩, ⟨28, by decide⟩, ⟨35, by decide⟩, ⟨15, by decide⟩] := by
  have hfl0 : cubeBaseMap.faceLength ⟨0, by decide⟩ = 4 := cc_minimalPeriod_eq_of_fin (by decide) (by decide) (by decide)
  have hfl31 : cubeBaseMap.faceLength ⟨31, by decide⟩ = 4 := cc_minimalPeriod_eq_of_fin (by decide) (by decide) (by decide)
  have hfl32 : cubeBaseMap.faceLength ⟨32, by decide⟩ = 4 := cc_minimalPeriod_eq_of_fin (by decide) (by decide) (by decide)
  have hfl36 : cubeBaseMap.faceLength ⟨36, by decide⟩ = 4 := cc_minimalPeriod_eq_of_fin (by decide) (by decide) (by decide)
  have hfl40 : cubeBaseMap.faceLength ⟨40, by decide⟩ = 4 := cc_minimalPeriod_eq_of_fin (by decide) (by decide) (by decide)
  have hfl44 : cubeBaseMap.faceLength ⟨44, by decide⟩ = 4 := cc_minimalPeriod_eq_of_fin (by decide) (by decide) (by decide)
  refine ⟨
    cc_isSimpleFace_of_cls cubeBaseMap_vStep_quot.2 cubeBaseMap_fStep_quot.2 hfl0 (by decide) (by decide),
    cc_isSimpleFace_of_cls cubeBaseMap_vStep_quot.2 cubeBaseMap_fStep_quot.2 hfl31 (by decide) (by decide),
    cc_isSimpleFace_of_cls cubeBaseMap_vStep_quot.2 cubeBaseMap_fStep_quot.2 hfl32 (by decide) (by decide),
    cc_isSimpleFace_of_cls cubeBaseMap_vStep_quot.2 cubeBaseMap_fStep_quot.2 hfl36 (by decide) (by decide),
    cc_isSimpleFace_of_cls cubeBaseMap_vStep_quot.2 cubeBaseMap_fStep_quot.2 hfl40 (by decide) (by decide),
    cc_isSimpleFace_of_cls cubeBaseMap_vStep_quot.2 cubeBaseMap_fStep_quot.2 hfl44 (by decide) (by decide),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold Map.faceFlags; rw [hfl0]; decide
  · unfold Map.faceFlags; rw [hfl31]; decide
  · unfold Map.faceFlags; rw [hfl32]; decide
  · unfold Map.faceFlags; rw [hfl36]; decide
  · unfold Map.faceFlags; rw [hfl40]; decide
  · unfold Map.faceFlags; rw [hfl44]; decide

end CubeBase

/-! ## 2. Subdividing `cubeBaseMap` into `cubeSkeleton_exists` -/

section CubeSkeleton

private lemma cc_subdivideEdge_newFlag_not_oldVertex (M : Map) (x : Fin M.F)
    (u : Fin M.F) (w : Fin (M.subdivideEdge x).F) (hw : ¬ w.1 < M.F) :
    ¬ (M.subdivideEdge x).SameVertex (M.oldFlag u) w := by
  let cls : Fin (M.subdivideEdge x).F → Option (Quot M.vStep) := fun z =>
    if h : z.1 < M.F then some (Quot.mk M.vStep ⟨z.1, h⟩) else none
  have hinv : ∀ a b, (M.subdivideEdge x).vStep a b → cls a = cls b := by
    intro a b hab
    rcases hab with rfl | rfl
    · rcases M.cases_add4 a with ⟨z, rfl⟩ | rfl | rfl | rfl | rfl
      · have ht1 : (M.subdivideEdge x).t1 (M.oldFlag z) = M.oldFlag (M.t1 z) := by
          simp [Map.subdivideEdge, Map.oldFlag, z.2]
        rw [ht1]; simp [cls, Map.oldFlag, z.2, (M.t1 z).2]; exact M.sameVertex_t1 z
      · simp [cls, Map.subdivideEdge, Map.newFlag0, Map.newFlag1]
      · simp [cls, Map.subdivideEdge, Map.newFlag0, Map.newFlag1]
      · simp [cls, Map.subdivideEdge, Map.newFlag2, Map.newFlag3]
      · simp [cls, Map.subdivideEdge, Map.newFlag2, Map.newFlag3]
    · rcases M.cases_add4 a with ⟨z, rfl⟩ | rfl | rfl | rfl | rfl
      · change cls (M.oldFlag z) = cls (M.extT2 (M.oldFlag z))
        rw [Map.extT2_old]; simp [cls, Map.oldFlag, z.2, (M.t2 z).2]; exact M.sameVertex_t2 z
      · change cls M.newFlag0 = cls (M.extT2 M.newFlag0); rw [Map.extT2_new0]; simp [cls, Map.newFlag0, Map.newFlag2]
      · change cls M.newFlag1 = cls (M.extT2 M.newFlag1); rw [Map.extT2_new1]; simp [cls, Map.newFlag1, Map.newFlag3]
      · change cls M.newFlag2 = cls (M.extT2 M.newFlag2); rw [Map.extT2_new2]; simp [cls, Map.newFlag0, Map.newFlag2]
      · change cls M.newFlag3 = cls (M.extT2 M.newFlag3); rw [Map.extT2_new3]; simp [cls, Map.newFlag1, Map.newFlag3]
  have hgen : ∀ a b, Relation.EqvGen (M.subdivideEdge x).vStep a b → cls a = cls b := by
    intro a b h
    induction h with
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    | rel _ _ hr => exact hinv _ _ hr
  intro h
  have heq := hgen _ _ (Map.sameVertex_iff_eqvGen.mp h)
  simp [cls, Map.oldFlag, u.2, hw] at heq

private lemma cc_subdivideEdge_newFlags_sameVertex (M : Map) (x : Fin M.F)
    (a b : Fin (M.subdivideEdge x).F) (ha : ¬ a.1 < M.F) (hb : ¬ b.1 < M.F) :
    (M.subdivideEdge x).SameVertex a b := by
  have hto : ∀ z : Fin (M.subdivideEdge x).F, ¬ z.1 < M.F →
      (M.subdivideEdge x).SameVertex z M.newFlag0 := by
    intro z hz
    rcases M.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
    · exact absurd u.2 hz
    · exact (M.subdivideEdge x).sameVertex_refl _
    · have h1 : (M.subdivideEdge x).t1 M.newFlag1 = M.newFlag0 := by simp [Map.subdivideEdge, Map.newFlag1, Map.newFlag0]
      rw [← h1]; exact (M.subdivideEdge x).sameVertex_t1 _
    · have h2 : (M.subdivideEdge x).t2 M.newFlag2 = M.newFlag0 := M.extT2_new2
      rw [← h2]; exact (M.subdivideEdge x).sameVertex_t2 _
    · have h1 : (M.subdivideEdge x).t1 M.newFlag3 = M.newFlag2 := by simp [Map.subdivideEdge, Map.newFlag3, Map.newFlag2]
      have h2 : (M.subdivideEdge x).t2 M.newFlag2 = M.newFlag0 := M.extT2_new2
      exact ((M.subdivideEdge x).sameVertex_t1 M.newFlag3).trans (by rw [h1, ← h2]; exact (M.subdivideEdge x).sameVertex_t2 _)
  exact (hto a ha).trans (hto b hb).symm

private lemma cc_subdivideEdge_sameFace_newFlag {M : Map} (hM : M.IsClosed) (x : Fin M.F) :
    (M.subdivideEdge x).SameFace M.newFlag0 (M.oldFlag x) ∧
    (M.subdivideEdge x).SameFace M.newFlag1 (M.oldFlag x) ∧
    (M.subdivideEdge x).SameFace M.newFlag2 (M.oldFlag (M.t2 x)) ∧
    (M.subdivideEdge x).SameFace M.newFlag3 (M.oldFlag (M.t2 x)) := by
  have h0 : (M.subdivideEdge x).t0 (M.oldFlag x) = M.newFlag0 := by simp [Map.subdivideEdge, Map.oldFlag, x.2]
  have h1 : (M.subdivideEdge x).t1 M.newFlag0 = M.newFlag1 := by simp [Map.subdivideEdge, Map.newFlag0, Map.newFlag1]
  have h2 : (M.subdivideEdge x).t0 (M.oldFlag (M.t2 x)) = M.newFlag2 := by
    simp [Map.subdivideEdge, Map.oldFlag, (M.t2 x).2, hM.t2_ne x, hM.t2_ne_t0 x]
  have h3 : (M.subdivideEdge x).t1 M.newFlag2 = M.newFlag3 := by simp [Map.subdivideEdge, Map.newFlag2, Map.newFlag3]
  have hf0 : (M.subdivideEdge x).SameFace M.newFlag0 (M.oldFlag x) := h0 ▸ ((M.subdivideEdge x).sameFace_t0 _).symm
  have hf1 : (M.subdivideEdge x).SameFace M.newFlag1 (M.oldFlag x) :=
    (h1 ▸ ((M.subdivideEdge x).sameFace_t1 M.newFlag0).symm).trans hf0
  have hf2 : (M.subdivideEdge x).SameFace M.newFlag2 (M.oldFlag (M.t2 x)) :=
    h2 ▸ ((M.subdivideEdge x).sameFace_t0 _).symm
  have hf3 : (M.subdivideEdge x).SameFace M.newFlag3 (M.oldFlag (M.t2 x)) :=
    (h3 ▸ ((M.subdivideEdge x).sameFace_t1 M.newFlag2).symm).trans hf2
  exact ⟨hf0, hf1, hf2, hf3⟩

private lemma cc_nodeMap_subdivideEdge_isValid {M : NodeMap} (hM : M.IsValid) (x : Fin M.F)
    (v : ℕ) (hfresh : ¬ M.IsNode v) : (M.subdivideEdge x (some v)).IsValid := by
  refine ⟨Map.subdivideEdge_isClosed hM.1 x, fun z => ⟨?_, ?_⟩, fun a b u ha hb => ?_⟩
  · rcases M.toMap.cases_add4 z with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
    · have ht1 : (M.subdivideEdge x (some v)).t1 (M.toMap.oldFlag w) = M.toMap.oldFlag (M.t1 w) := by
        simp [NodeMap.subdivideEdge, Map.subdivideEdge, Map.oldFlag, w.2]
      rw [ht1]; simp [NodeMap.subdivideEdge, Map.oldFlag, w.2, (M.t1 w).2, (hM.2.1 w).1]
    · simp [NodeMap.subdivideEdge, Map.subdivideEdge, Map.newFlag0, Map.newFlag1]
    · simp [NodeMap.subdivideEdge, Map.subdivideEdge, Map.newFlag0, Map.newFlag1]
    · simp [NodeMap.subdivideEdge, Map.subdivideEdge, Map.newFlag2, Map.newFlag3]
    · simp [NodeMap.subdivideEdge, Map.subdivideEdge, Map.newFlag2, Map.newFlag3]
  · rcases M.toMap.cases_add4 z with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
    · have ht2 : (M.subdivideEdge x (some v)).t2 (M.toMap.oldFlag w) = M.toMap.oldFlag (M.t2 w) :=
        M.toMap.extT2_old w
      rw [ht2]; simp [NodeMap.subdivideEdge, Map.oldFlag, w.2, (M.t2 w).2, (hM.2.1 w).2]
    · change (M.subdivideEdge x (some v)).lab (M.toMap.extT2 M.toMap.newFlag0) = _
      rw [Map.extT2_new0]; simp [NodeMap.subdivideEdge, Map.newFlag0, Map.newFlag2]
    · change (M.subdivideEdge x (some v)).lab (M.toMap.extT2 M.toMap.newFlag1) = _
      rw [Map.extT2_new1]; simp [NodeMap.subdivideEdge, Map.newFlag1, Map.newFlag3]
    · change (M.subdivideEdge x (some v)).lab (M.toMap.extT2 M.toMap.newFlag2) = _
      rw [Map.extT2_new2]; simp [NodeMap.subdivideEdge, Map.newFlag0, Map.newFlag2]
    · change (M.subdivideEdge x (some v)).lab (M.toMap.extT2 M.toMap.newFlag3) = _
      rw [Map.extT2_new3]; simp [NodeMap.subdivideEdge, Map.newFlag1, Map.newFlag3]
  · by_cases ha' : a.1 < M.F <;> by_cases hb' : b.1 < M.F
    · simp only [NodeMap.subdivideEdge, ha', hb', ↓reduceDIte] at ha hb
      exact (Map.sameVertex_subdivideEdge_old_iff M.toMap x).mpr (hM.2.2 ⟨a.1, ha'⟩ ⟨b.1, hb'⟩ u ha hb)
    · simp only [NodeMap.subdivideEdge, ha', hb', ↓reduceDIte] at ha hb
      exact absurd ⟨⟨a.1, ha'⟩, (Option.some.inj hb).symm ▸ ha⟩ hfresh
    · simp only [NodeMap.subdivideEdge, ha', hb', ↓reduceDIte] at ha hb
      exact absurd ⟨⟨b.1, hb'⟩, (Option.some.inj ha).symm ▸ hb⟩ hfresh
    · exact cc_subdivideEdge_newFlags_sameVertex M.toMap x a b ha' hb'

private lemma cc_subdivideEdge_faceStep_cases {M : Map} (hM : M.IsClosed) (x u : Fin M.F) :
    (u = x → (M.subdivideEdge x).faceStep (M.oldFlag u) = M.newFlag1 ∧
      (M.subdivideEdge x).faceStep M.newFlag1 = M.oldFlag (M.faceStep u)) ∧
    (u = M.t0 x → (M.subdivideEdge x).faceStep (M.oldFlag u) = M.newFlag0 ∧
      (M.subdivideEdge x).faceStep M.newFlag0 = M.oldFlag (M.faceStep u)) ∧
    (u = M.t2 x → (M.subdivideEdge x).faceStep (M.oldFlag u) = M.newFlag3 ∧
      (M.subdivideEdge x).faceStep M.newFlag3 = M.oldFlag (M.faceStep u)) ∧
    (u = M.t0 (M.t2 x) → (M.subdivideEdge x).faceStep (M.oldFlag u) = M.newFlag2 ∧
      (M.subdivideEdge x).faceStep M.newFlag2 = M.oldFlag (M.faceStep u)) ∧
    (u ≠ x → u ≠ M.t0 x → u ≠ M.t2 x → u ≠ M.t0 (M.t2 x) →
      (M.subdivideEdge x).faceStep (M.oldFlag u) = M.oldFlag (M.faceStep u)) := by
  have h1 : M.t0 x ≠ x := hM.t0_ne x
  have h2 : M.t2 x ≠ x := hM.t2_ne x
  have h3 : M.t2 x ≠ M.t0 x := hM.t2_ne_t0 x
  have h4 : M.t0 (M.t2 x) ≠ x := hM.t0_t2_ne x
  have h5 : M.t0 (M.t2 x) ≠ M.t0 x := fun h => hM.t2_ne x (hM.t0_injective h)
  have h6 : M.t0 (M.t2 x) ≠ M.t2 x := hM.t0_ne (M.t2 x)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hu; subst hu
    exact ⟨by simp [Map.faceStep, Map.subdivideEdge, Map.oldFlag, Map.newFlag0, Map.newFlag1, u.2],
           by simp [Map.faceStep, Map.subdivideEdge, Map.oldFlag, Map.newFlag1, (M.t0 u).2]⟩
  · intro hu; subst hu
    exact ⟨by simp [Map.faceStep, Map.subdivideEdge, Map.oldFlag, Map.newFlag0, Map.newFlag1, (M.t0 x).2, h1],
           by simp [Map.faceStep, Map.subdivideEdge, Map.oldFlag, Map.newFlag0, x.2, hM.t0_t0]⟩
  · intro hu; subst hu
    exact ⟨by simp [Map.faceStep, Map.subdivideEdge, Map.oldFlag, Map.newFlag2, Map.newFlag3, (M.t2 x).2, h2, h3],
           by simp [Map.faceStep, Map.subdivideEdge, Map.oldFlag, Map.newFlag3, (M.t0 (M.t2 x)).2]⟩
  · intro hu; subst hu
    exact ⟨by simp [Map.faceStep, Map.subdivideEdge, Map.oldFlag, Map.newFlag2, Map.newFlag3, (M.t0 (M.t2 x)).2, h4, h5, h6],
           by simp [Map.faceStep, Map.subdivideEdge, Map.oldFlag, Map.newFlag2, (M.t2 x).2, hM.t0_t0]⟩
  · intro hn1 hn2 hn3 hn4
    simp [Map.faceStep, Map.subdivideEdge, Map.oldFlag, u.2, (M.t0 u).2, hn1, hn2, hn3, hn4]

private lemma cc_subdivideEdge_faceFlags_insert {M : Map} (hM : M.IsClosed) (x r : Fin M.F)
    (hS : M.IsSimpleFace r) {P Q : List (Fin M.F)} {u : Fin M.F} {nf : Fin (M.subdivideEdge x).F}
    (hfl_eq : M.faceFlags r = P ++ [u] ++ Q)
    (hstep1 : (M.subdivideEdge x).faceStep (M.oldFlag u) = nf)
    (hstep2 : (M.subdivideEdge x).faceStep nf = M.oldFlag (M.faceStep u))
    (hu_edge : u = x ∨ u = M.t0 x ∨ u = M.t2 x ∨ u = M.t0 (M.t2 x))
    (hnf_new : ¬ nf.1 < M.F) :
    (M.subdivideEdge x).faceFlags (M.oldFlag r) =
      P.map M.oldFlag ++ [M.oldFlag u, nf] ++ Q.map M.oldFlag ∧
    (M.subdivideEdge x).IsSimpleFace (M.oldFlag r) := by
  let M' := M.subdivideEdge x
  let L := M.faceLength r
  have hLlen : L = P.length + 1 + Q.length := by
    have h := congrArg List.length hfl_eq
    simp only [Map.faceFlags, List.length_ofFn, List.length_append, List.length_singleton] at h; exact h
  have hget : ∀ i : Fin L, M.faceStep^[i.1] r = (P ++ [u] ++ Q)[i.1]'(by have := i.2; simp [hLlen]; omega) := by
    intro i
    have h := congrArg (fun l => l[i.1]?) hfl_eq
    have hiL : i.1 < M.faceLength r := i.2
    simp only [Map.faceFlags, List.getElem?_ofFn, hiL, ↓reduceDIte] at h
    rw [List.getElem?_eq_getElem (by simp [hLlen]; omega)] at h
    exact Option.some.inj h
  have hu_pos : M.faceStep^[P.length] r = u := by
    have h := hget ⟨P.length, by omega⟩
    simp only [List.append_assoc, List.getElem_append_right (Nat.le_refl P.length),
      Nat.sub_self, List.cons_append, List.getElem_cons_zero] at h
    exact h
  have hother : ∀ i : Fin L, i.1 ≠ P.length →
      M'.faceStep (M.oldFlag (M.faceStep^[i.1] r)) = M.oldFlag (M.faceStep^[i.1 + 1] r) := by
    intro i hi
    set w := M.faceStep^[i.1] r
    have hw_ne_u : w ≠ u := fun heq => hi (by
      rw [← hu_pos] at heq
      exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod i.2 (by omega : P.length < L)).mp heq)
    have hw_in : M.SameFace r w := M.sameFace_faceStep_iterate r i.1
    have hu_in : M.SameFace r u := hu_pos ▸ M.sameFace_faceStep_iterate r P.length
    have hne4 : w ≠ x ∧ w ≠ M.t0 x ∧ w ≠ M.t2 x ∧ w ≠ M.t0 (M.t2 x) := by
      have hdisj : ∀ a b : Fin M.F, M.SameFaceOrbit a b → b ≠ M.t0 a := fun a b hab heq => by
        subst heq; exact hM.sameFaceOrbit_disjoint_t0 a a ⟨M.sameFaceOrbit_refl a, hM.sameFaceOrbit_symm hab⟩
      have hso : M.SameFaceOrbit u w := by
        refine ⟨(i.1 + L - P.length) % L, ?_⟩
        rw [← hu_pos, ← Function.iterate_add_apply, ← M.faceStep_iterate_mod_faceLength r]
        have hmod : ((i.1 + L - P.length) % L + P.length) % L = i.1 := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [show i.1 + L - P.length + P.length = i.1 + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
        rw [hmod]
      rcases hu_edge with rfl | rfl | rfl | rfl
      · exact ⟨hw_ne_u, hdisj u w hso, fun h => hS.1 u hu_in (h ▸ hw_in),
          fun h => hS.1 (M.t0 u) (hu_in.trans (M.sameFace_t0 u)) (by rw [← hM.t0_t2, ← h]; exact hw_in)⟩
      · exact ⟨fun h => hdisj x (M.t0 x) (hM.sameFaceOrbit_symm (h ▸ hso)) rfl, hw_ne_u,
          fun h => hS.1 x (hu_in.trans (M.sameFace_t0 x).symm) (h ▸ hw_in),
          fun h => hS.1 (M.t0 x) hu_in (by rw [← hM.t0_t2, ← h]; exact hw_in)⟩
      · exact ⟨fun h => hS.1 (M.t2 x) hu_in (by rw [hM.t2_t2, ← h]; exact hw_in),
          fun h => hS.1 (M.t0 (M.t2 x)) (hu_in.trans (M.sameFace_t0 _)) (by rw [← hM.t0_t2, hM.t2_t2, ← h]; exact hw_in),
          hw_ne_u, hdisj (M.t2 x) w hso⟩
      · exact ⟨fun h => hS.1 (M.t2 x) (hu_in.trans (M.sameFace_t0 _).symm) (by rw [hM.t2_t2, ← h]; exact hw_in),
          fun h => hS.1 (M.t0 (M.t2 x)) hu_in (by rw [← hM.t0_t2, hM.t2_t2, ← h]; exact hw_in),
          fun h => hdisj (M.t2 x) (M.t0 (M.t2 x)) (hM.sameFaceOrbit_symm (h ▸ hso)) rfl, hw_ne_u⟩
    rw [Function.iterate_succ_apply']
    exact (cc_subdivideEdge_faceStep_cases hM x w).2.2.2.2 hne4.1 hne4.2.1 hne4.2.2.1 hne4.2.2.2
  have hpref : ∀ j ≤ P.length, M'.faceStep^[j] (M.oldFlag r) = M.oldFlag (M.faceStep^[j] r) := by
    intro j; induction j with
    | zero => intro _; rfl
    | succ j ih => intro hj; rw [Function.iterate_succ_apply', ih (by omega)]; exact hother ⟨j, by omega⟩ (by dsimp only; omega)
  have hmid : M'.faceStep^[P.length + 1] (M.oldFlag r) = nf := by
    rw [Function.iterate_succ_apply', hpref P.length le_rfl, hu_pos, hstep1]
  have hsuff : ∀ j ≤ Q.length, M'.faceStep^[P.length + 2 + j] (M.oldFlag r) = M.oldFlag (M.faceStep^[P.length + 1 + j] r) := by
    intro j; induction j with
    | zero => intro _; rw [show P.length + 2 + 0 = (P.length + 1) + 1 by omega, Function.iterate_succ_apply',
        hmid, hstep2, ← hu_pos, ← Function.iterate_succ_apply' M.faceStep P.length r]
    | succ j ih =>
      intro hj
      rw [show P.length + 2 + (j + 1) = (P.length + 2 + j) + 1 by omega,
        Function.iterate_succ_apply', ih (by omega), show P.length + 1 + (j + 1) = (P.length + 1 + j) + 1 by omega]
      exact hother ⟨P.length + 1 + j, by omega⟩ (by dsimp only; omega)
  have hper : M'.faceStep^[L + 1] (M.oldFlag r) = M.oldFlag r := by
    have h := hsuff Q.length le_rfl
    rw [show P.length + 2 + Q.length = L + 1 by omega, show P.length + 1 + Q.length = L by omega] at h
    rw [h, M.faceStep_iterate_faceLength r]
  have hfl_M' : M'.faceLength (M.oldFlag r) = L + 1 := by
    refine cc_minimalPeriod_eq_of_fin (by omega) hper fun m hm => ?_
    have hLpos : 0 < L := by omega
    by_cases h1 : m.1 ≤ P.length
    · rw [hpref m.1 h1]; intro heq
      have := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (by omega : m.1 < L) hLpos).mp (M.oldFlag_injective heq); omega
    · by_cases h2 : m.1 = P.length + 1
      · rw [h2, hmid]; intro heq; exact hnf_new (heq ▸ r.2)
      · rw [show m.1 = P.length + 2 + (m.1 - (P.length + 2)) by omega, hsuff _ (by omega)]; intro heq
        have := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (by omega : P.length + 1 + (m.1 - (P.length + 2)) < L) hLpos).mp (M.oldFlag_injective heq); omega
  have hflags : M'.faceFlags (M.oldFlag r) = P.map M.oldFlag ++ [M.oldFlag u, nf] ++ Q.map M.oldFlag := by
    apply List.ext_getElem (by simp [Map.faceFlags, hfl_M', hLlen]; omega)
    intro k hk1 hk2; simp only [Map.faceFlags, List.getElem_ofFn]
    by_cases h1 : k < P.length
    · rw [hpref k (by omega), hget ⟨k, by omega⟩]; simp [List.append_assoc, List.getElem_append_left, h1]
    · by_cases h2 : k = P.length
      · subst h2; rw [hpref P.length le_rfl, hu_pos]; simp [List.append_assoc]
      · by_cases h3 : k = P.length + 1
        · subst h3; rw [hmid]; simp only [List.append_assoc, List.cons_append, List.nil_append]
          rw [List.getElem_append_right (by simp)]; simp
        · rw [show M'.faceStep^[k] (M.oldFlag r) = M'.faceStep^[P.length + 2 + (k - (P.length + 2))] (M.oldFlag r) by congr 1; omega,
              hsuff _ (by simp [Map.faceFlags, hfl_M', hLlen] at hk1; omega),
              hget ⟨P.length + 1 + (k - (P.length + 2)), by simp [Map.faceFlags, hfl_M', hLlen] at hk1; omega⟩]
          simp only [List.append_assoc, List.cons_append, List.nil_append]
          rw [List.getElem_append_right (by omega), List.getElem_append_right (by simp; omega)]
          have hi1 : P.length + 1 + (k - (P.length + 2)) - P.length = (k - (P.length + 2)) + 1 := by omega
          have hi2 : k - P.length = (k - (P.length + 2)) + 2 := by omega
          simp [hi1, hi2]
  refine ⟨hflags, fun z hz1 hz2 => ?_, fun i j hij => ?_⟩
  · have hnf := cc_subdivideEdge_sameFace_newFlag hM x
    have hsf_t2 : ∀ a : Fin M.F, M.SameFace r a → ¬ M.SameFace r (M.t2 a) := hS.1
    rcases M.cases_add4 z with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
    · rw [show M'.t2 (M.oldFlag w) = M.oldFlag (M.t2 w) from M.extT2_old w] at hz2
      exact hsf_t2 w ((Map.sameFace_subdivideEdge_old_iff hM x).mp hz1) ((Map.sameFace_subdivideEdge_old_iff hM x).mp hz2)
    · rw [show M'.t2 M.newFlag0 = M.newFlag2 from M.extT2_new0] at hz2
      exact hsf_t2 x ((Map.sameFace_subdivideEdge_old_iff hM x).mp (hz1.trans hnf.1))
        ((Map.sameFace_subdivideEdge_old_iff hM x).mp (hz2.trans hnf.2.2.1))
    · rw [show M'.t2 M.newFlag1 = M.newFlag3 from M.extT2_new1] at hz2
      exact hsf_t2 x ((Map.sameFace_subdivideEdge_old_iff hM x).mp (hz1.trans hnf.2.1))
        ((Map.sameFace_subdivideEdge_old_iff hM x).mp (hz2.trans hnf.2.2.2))
    · rw [show M'.t2 M.newFlag2 = M.newFlag0 from M.extT2_new2] at hz2
      exact hsf_t2 x ((Map.sameFace_subdivideEdge_old_iff hM x).mp (hz2.trans hnf.1))
        ((Map.sameFace_subdivideEdge_old_iff hM x).mp (hz1.trans hnf.2.2.1))
    · rw [show M'.t2 M.newFlag3 = M.newFlag1 from M.extT2_new3] at hz2
      exact hsf_t2 x ((Map.sameFace_subdivideEdge_old_iff hM x).mp (hz2.trans hnf.2.1))
        ((Map.sameFace_subdivideEdge_old_iff hM x).mp (hz1.trans hnf.2.2.2))
  · have hpos : ∀ a : Fin (M'.faceLength (M.oldFlag r)),
        (a.1 = P.length + 1 ∧ M'.faceStep^[a.1] (M.oldFlag r) = nf) ∨
        ∃ k : Fin L, a.1 ≠ P.length + 1 ∧ M'.faceStep^[a.1] (M.oldFlag r) = M.oldFlag (M.faceStep^[k.1] r) ∧
          (if a.1 ≤ P.length then k.1 = a.1 else k.1 + 1 = a.1) := by
      intro a
      have ha_lt : a.1 < L + 1 := hfl_M' ▸ a.2
      by_cases h1 : a.1 ≤ P.length
      · right; refine ⟨⟨a.1, by omega⟩, by omega, hpref a.1 h1, by simp [h1]⟩
      · by_cases h2 : a.1 = P.length + 1
        · left; exact ⟨h2, h2 ▸ hmid⟩
        · right; refine ⟨⟨a.1 - 1, by omega⟩, h2, ?_, by simp [h1]; omega⟩
          have ha_ge : P.length + 2 ≤ a.1 := by omega
          rw [show M'.faceStep^[a.1] (M.oldFlag r) = M'.faceStep^[P.length + 2 + (a.1 - (P.length + 2))] (M.oldFlag r) by congr 1; omega,
              hsuff _ (by omega)]
          exact congrArg (fun n => M.oldFlag (M.faceStep^[n] r)) (by dsimp only; omega)
    rcases hpos i with ⟨hi1, hi2⟩ | ⟨ki, hki_ne, hki, hki_eq⟩ <;> rcases hpos j with ⟨hj1, hj2⟩ | ⟨kj, hkj_ne, hkj, hkj_eq⟩
    · exact Fin.ext (hi1.trans hj1.symm)
    · rw [hi2, hkj] at hij; exact absurd hij.symm (cc_subdivideEdge_newFlag_not_oldVertex M x _ nf hnf_new)
    · rw [hki, hj2] at hij; exact absurd hij (cc_subdivideEdge_newFlag_not_oldVertex M x _ nf hnf_new)
    · rw [hki, hkj] at hij
      have heq := congrArg Fin.val (hS.2 ki kj ((Map.sameVertex_subdivideEdge_old_iff M x).mp hij))
      split_ifs at hki_eq hkj_eq <;> exact Fin.ext (by omega)

private lemma cc_subdivideEdge_faceFlags_untouched {M : Map} (hM : M.IsClosed) (x r : Fin M.F)
    (hS : M.IsSimpleFace r) (hr1 : ¬ M.SameFace x r) (hr2 : ¬ M.SameFace (M.t2 x) r) :
    (M.subdivideEdge x).faceFlags (M.oldFlag r) = (M.faceFlags r).map M.oldFlag ∧
    (M.subdivideEdge x).IsSimpleFace (M.oldFlag r) := by
  let M' := M.subdivideEdge x
  have hiter : ∀ n, M'.faceStep^[n] (M.oldFlag r) = M.oldFlag (M.faceStep^[n] r) := by
    intro n; induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact Map.subdivideEdge_faceStep_untouched M x
        (fun h => hr1 (h.trans (M.sameFace_faceStep_iterate r n).symm))
        (fun h => hr2 (h.trans (M.sameFace_faceStep_iterate r n).symm))
  have hfl : M'.faceLength (M.oldFlag r) = M.faceLength r := Map.subdivideEdge_faceLength_untouched M x hr1 hr2
  refine ⟨?_, ⟨fun z hz1 hz2 => ?_, fun i j hij => ?_⟩⟩
  · apply List.ext_getElem (by simp only [Map.faceFlags, List.length_ofFn, List.length_map]; exact hfl)
    intro k hk1 hk2
    simp only [Map.faceFlags, List.getElem_ofFn, List.getElem_map]
    exact hiter k
  · have hnf := cc_subdivideEdge_sameFace_newFlag hM x
    rcases M.cases_add4 z with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
    · rw [show M'.t2 (M.oldFlag w) = M.oldFlag (M.t2 w) from M.extT2_old w] at hz2
      exact hS.1 w ((Map.sameFace_subdivideEdge_old_iff hM x).mp hz1) ((Map.sameFace_subdivideEdge_old_iff hM x).mp hz2)
    · exact hr1 ((Map.sameFace_subdivideEdge_old_iff hM x).mp (hz1.trans hnf.1)).symm
    · exact hr1 ((Map.sameFace_subdivideEdge_old_iff hM x).mp (hz1.trans hnf.2.1)).symm
    · exact hr2 ((Map.sameFace_subdivideEdge_old_iff hM x).mp (hz1.trans hnf.2.2.1)).symm
    · exact hr2 ((Map.sameFace_subdivideEdge_old_iff hM x).mp (hz1.trans hnf.2.2.2)).symm
  · rw [hiter i.1, hiter j.1] at hij
    have := hS.2 ⟨i.1, hfl ▸ i.2⟩ ⟨j.1, hfl ▸ j.2⟩ ((Map.sameVertex_subdivideEdge_old_iff M x).mp hij)
    exact Fin.ext (Fin.mk.inj this)

private lemma cc_subdivideEdgeList_props {M : NodeMap} (hM : M.IsValid) (x : Fin M.F) (vs : List ℕ)
    (hnd : vs.Nodup) (hfresh : ∀ v ∈ vs, ¬ M.IsNode v) :
    let M' := M.subdivideEdgeList x vs
    let emb := M.subListEmb x vs
    M'.IsValid ∧ M'.eulerChar = M.eulerChar ∧
    (∀ u, M'.IsNode u ↔ M.IsNode u ∨ u ∈ vs) ∧
    (∀ z, M'.lab (emb z) = M.lab z) ∧
    (∀ a b, M'.SameFace (emb a) (emb b) ↔ M.SameFace a b) ∧
    (∀ z, M'.t2 (emb z) = emb (M.t2 z)) ∧
    (∀ z, z ≠ x → z ≠ M.t0 x → z ≠ M.t2 x → z ≠ M.t0 (M.t2 x) → M'.t0 (emb z) = emb (M.t0 z)) ∧
    Function.Injective emb := by
  have hseq : ∀ (l : List ℕ) (M0 : NodeMap), M0.IsValid → ∀ (x0 : Fin M0.F),
      l.Nodup → (∀ v ∈ l, ¬ M0.IsNode v) →
      let M' := M0.subdivideEdgeSeq x0 l
      let emb := M0.subSeqEmb x0 l
      M'.IsValid ∧ M'.eulerChar = M0.eulerChar ∧
      (∀ u, M'.IsNode u ↔ M0.IsNode u ∨ u ∈ l) ∧
      (∀ z, M'.lab (emb z) = M0.lab z) ∧
      (∀ a b, M'.SameFace (emb a) (emb b) ↔ M0.SameFace a b) ∧
      (∀ z, M'.t2 (emb z) = emb (M0.t2 z)) ∧
      (∀ z, z ≠ x0 → z ≠ M0.t0 x0 → z ≠ M0.t2 x0 → z ≠ M0.t0 (M0.t2 x0) → M'.t0 (emb z) = emb (M0.t0 z)) ∧
      Function.Injective emb := by
    intro l
    induction l with
    | nil =>
      intro M0 hM0 x0 _ _
      exact ⟨hM0, rfl, fun _ => by simp [NodeMap.subdivideEdgeSeq], fun _ => rfl,
        fun _ _ => Iff.rfl, fun _ => rfl, fun _ _ _ _ _ => rfl, Function.injective_id⟩
    | cons v tl ih =>
      intro M0 hM0 x0 hnd0 hfr0
      rw [List.nodup_cons] at hnd0
      let M1 := M0.subdivideEdge x0 (some v)
      have hM1 : M1.IsValid := cc_nodeMap_subdivideEdge_isValid hM0 x0 v (hfr0 v (List.mem_cons_self ..))
      have hN1 : ∀ u, M1.IsNode u ↔ M0.IsNode u ∨ u = v := fun u => by
        constructor
        · rintro ⟨z, hz⟩
          by_cases hlt : z.1 < M0.F
          · left; simp only [M1, NodeMap.subdivideEdge, hlt, ↓reduceDIte] at hz; exact ⟨⟨z.1, hlt⟩, hz⟩
          · right; simp only [M1, NodeMap.subdivideEdge, hlt, ↓reduceDIte, Option.some.injEq] at hz; exact hz.symm
        · rintro (⟨z, hz⟩ | rfl)
          · exact ⟨M0.toMap.oldFlag z, by simp [M1, NodeMap.subdivideEdge, Map.oldFlag, z.2, hz]⟩
          · exact ⟨M0.toMap.newFlag0, by simp [M1, NodeMap.subdivideEdge, Map.newFlag0]⟩
      have hfr1 : ∀ w ∈ tl, ¬ M1.IsNode w := fun w hw hn =>
        ((hN1 w).mp hn).elim (hfr0 w (List.mem_cons_of_mem _ hw)) (fun he => hnd0.1 (he ▸ hw))
      obtain ⟨hV, hχ, hN, hlab, hSF, ht2, ht0, hinj⟩ := ih M1 hM1 (M0.toMap.oldFlag x0) hnd0.2 hfr1
      refine ⟨hV, hχ.trans (Map.eulerChar_subdivideEdge hM0.1 x0),
        fun u => by
          change (M1.subdivideEdgeSeq (M0.toMap.oldFlag x0) tl).IsNode u ↔ _
          rw [hN u, hN1 u]; simp only [List.mem_cons]; tauto,
        fun z => (hlab (M0.toMap.oldFlag z)).trans (by simp [M1, NodeMap.subdivideEdge, Map.oldFlag, z.2]),
        fun a b => (hSF _ _).trans (Map.sameFace_subdivideEdge_old_iff hM0.1 x0),
        fun z => (ht2 _).trans (congrArg _ (M0.toMap.extT2_old z)),
        fun z h1 h2 h3 h4 => ?_, hinj.comp M0.toMap.oldFlag_injective⟩
      have h1' : M0.toMap.oldFlag z ≠ M0.toMap.oldFlag x0 := fun h => h1 (M0.toMap.oldFlag_injective h)
      have h2' : M0.toMap.oldFlag z ≠ M1.t0 (M0.toMap.oldFlag x0) := by
        rw [show M1.t0 (M0.toMap.oldFlag x0) = M0.toMap.newFlag0 by
          simp [M1, NodeMap.subdivideEdge, Map.subdivideEdge, Map.oldFlag, x0.2]]
        exact M0.toMap.oldFlag_ne_newFlag0 z
      have h3' : M0.toMap.oldFlag z ≠ M1.t2 (M0.toMap.oldFlag x0) := by
        rw [show M1.t2 (M0.toMap.oldFlag x0) = M0.toMap.oldFlag (M0.t2 x0) from M0.toMap.extT2_old x0]
        exact fun h => h3 (M0.toMap.oldFlag_injective h)
      have h4' : M0.toMap.oldFlag z ≠ M1.t0 (M1.t2 (M0.toMap.oldFlag x0)) := by
        rw [show M1.t2 (M0.toMap.oldFlag x0) = M0.toMap.oldFlag (M0.t2 x0) from M0.toMap.extT2_old x0]
        have h2ne : M0.t2 x0 ≠ x0 := hM0.1.t2_ne x0
        have h2ne0 : M0.t2 x0 ≠ M0.t0 x0 := hM0.1.t2_ne_t0 x0
        have : M1.t0 (M0.toMap.oldFlag (M0.t2 x0)) = M0.toMap.newFlag2 := by
          simp [M1, NodeMap.subdivideEdge, Map.subdivideEdge, Map.oldFlag, (M0.t2 x0).2, h2ne, h2ne0]
        rw [this]; exact M0.toMap.oldFlag_ne_newFlag2 z
      have hz0 : M1.t0 (M0.toMap.oldFlag z) = M0.toMap.oldFlag (M0.t0 z) := by
        simp [M1, NodeMap.subdivideEdge, Map.subdivideEdge, Map.oldFlag, z.2, h1, h2, h3, h4]
      exact (ht0 (M0.toMap.oldFlag z) h1' h2' h3' h4').trans (congrArg _ hz0)
  have h := hseq vs.reverse M hM x (List.nodup_reverse.mpr hnd) (fun v hv => hfresh v (List.mem_reverse.mp hv))
  exact ⟨h.1, h.2.1, fun u => (h.2.2.1 u).trans (or_congr_right List.mem_reverse), h.2.2.2⟩

private lemma cc_subdivideEdgeList_faceFlags_untouched {M : NodeMap} (hM : M.IsValid)
    (x r : Fin M.F) (vs : List ℕ) (hnd : vs.Nodup) (hfresh : ∀ v ∈ vs, ¬ M.IsNode v)
    (hS : M.IsSimpleFace r) (hr1 : ¬ M.SameFace x r) (hr2 : ¬ M.SameFace (M.t2 x) r) :
    (M.subdivideEdgeList x vs).faceFlags (M.subListEmb x vs r) = (M.faceFlags r).map (M.subListEmb x vs) ∧
    (M.subdivideEdgeList x vs).IsSimpleFace (M.subListEmb x vs r) := by
  have hseq : ∀ (l : List ℕ) (M0 : NodeMap), M0.IsValid → ∀ (x0 r0 : Fin M0.F),
      l.Nodup → (∀ v ∈ l, ¬ M0.IsNode v) → M0.IsSimpleFace r0 →
      ¬ M0.SameFace x0 r0 → ¬ M0.SameFace (M0.t2 x0) r0 →
      (M0.subdivideEdgeSeq x0 l).faceFlags (M0.subSeqEmb x0 l r0) = (M0.faceFlags r0).map (M0.subSeqEmb x0 l) ∧
      (M0.subdivideEdgeSeq x0 l).IsSimpleFace (M0.subSeqEmb x0 l r0) := by
    intro l; induction l with
    | nil => intro M0 _ x0 r0 _ _ hS0 _ _; exact ⟨by simp [NodeMap.subdivideEdgeSeq, NodeMap.subSeqEmb], hS0⟩
    | cons v tl ih =>
      intro M0 hM0 x0 r0 hnd0 hfr0 hS0 ha hb
      rw [List.nodup_cons] at hnd0
      let M1 := M0.subdivideEdge x0 (some v)
      have hM1 := cc_nodeMap_subdivideEdge_isValid hM0 x0 v (hfr0 v (List.mem_cons_self ..))
      have hfr1 : ∀ w ∈ tl, ¬ M1.IsNode w := fun w hw ⟨z, hz⟩ => by
        by_cases hlt : z.1 < M0.F
        · simp only [M1, NodeMap.subdivideEdge, hlt, ↓reduceDIte] at hz
          exact hfr0 w (List.mem_cons_of_mem _ hw) ⟨⟨z.1, hlt⟩, hz⟩
        · simp only [M1, NodeMap.subdivideEdge, hlt, ↓reduceDIte, Option.some.injEq] at hz
          exact hnd0.1 (hz.symm ▸ hw)
      obtain ⟨hfl1, hS1⟩ := cc_subdivideEdge_faceFlags_untouched hM0.1 x0 r0 hS0 ha hb
      obtain ⟨hfl2, hS2⟩ := ih M1 hM1 (M0.toMap.oldFlag x0) (M0.toMap.oldFlag r0) hnd0.2 hfr1 hS1
        (fun h => ha ((Map.sameFace_subdivideEdge_old_iff hM0.1 x0).mp h))
        (by rw [show M1.t2 (M0.toMap.oldFlag x0) = M0.toMap.oldFlag (M0.t2 x0) from M0.toMap.extT2_old x0]
            exact fun h => hb ((Map.sameFace_subdivideEdge_old_iff hM0.1 x0).mp h))
      refine ⟨?_, hS2⟩
      change (M1.subdivideEdgeSeq _ tl).faceFlags (M1.subSeqEmb _ tl (M0.toMap.oldFlag r0)) = _
      rw [hfl2, hfl1, List.map_map]; rfl
  exact hseq vs.reverse M hM x r (List.nodup_reverse.mpr hnd) (fun v hv => hfresh v (List.mem_reverse.mp hv)) hS hr1 hr2

private lemma cc_subSeq_lab : ∀ (l : List ℕ) (M0 : NodeMap) (x0 : Fin M0.F) (z : Fin M0.F),
    (M0.subdivideEdgeSeq x0 l).lab (M0.subSeqEmb x0 l z) = M0.lab z
  | [], _, _, _ => rfl
  | v :: tl, M0, x0, z =>
    (cc_subSeq_lab tl (M0.subdivideEdge x0 (some v)) (M0.toMap.oldFlag x0) (M0.toMap.oldFlag z)).trans
      (by simp [NodeMap.subdivideEdge, Map.oldFlag, z.2])

private lemma cc_subdivideEdgeList_faceFlags_fwd {M : NodeMap} (hM : M.IsValid)
    (x r : Fin M.F) (vs : List ℕ) (hnd : vs.Nodup) (hfresh : ∀ v ∈ vs, ¬ M.IsNode v)
    (hS : M.IsSimpleFace r) {P Q : List (Fin M.F)} {u : Fin M.F}
    (hfl_eq : M.faceFlags r = P ++ [u] ++ Q) (hu : u = x ∨ u = M.t2 x) :
    ∃ mid : List (Fin (M.subdivideEdgeList x vs).F),
      (M.subdivideEdgeList x vs).faceFlags (M.subListEmb x vs r) =
        P.map (M.subListEmb x vs) ++ [M.subListEmb x vs u] ++ mid ++ Q.map (M.subListEmb x vs) ∧
      mid.map (M.subdivideEdgeList x vs).lab = vs.map some ∧
      (M.subdivideEdgeList x vs).IsSimpleFace (M.subListEmb x vs r) := by
  have hseq : ∀ (l : List ℕ) (M0 : NodeMap), M0.IsValid → ∀ (x0 r0 : Fin M0.F)
      (P0 Q0 : List (Fin M0.F)) (u0 : Fin M0.F),
      l.Nodup → (∀ v ∈ l, ¬ M0.IsNode v) → M0.IsSimpleFace r0 →
      M0.faceFlags r0 = P0 ++ [u0] ++ Q0 → (u0 = x0 ∨ u0 = M0.t2 x0) →
      ∃ mid : List (Fin (M0.subdivideEdgeSeq x0 l).F),
        (M0.subdivideEdgeSeq x0 l).faceFlags (M0.subSeqEmb x0 l r0) =
          P0.map (M0.subSeqEmb x0 l) ++ [M0.subSeqEmb x0 l u0] ++ mid ++ Q0.map (M0.subSeqEmb x0 l) ∧
        mid.map (M0.subdivideEdgeSeq x0 l).lab = l.reverse.map some ∧
        (M0.subdivideEdgeSeq x0 l).IsSimpleFace (M0.subSeqEmb x0 l r0) := by
    intro l; induction l with
    | nil =>
      intro M0 _ x0 r0 P0 Q0 u0 _ _ hS0 hfl _
      exact ⟨[], by
        change M0.faceFlags r0 = P0.map id ++ [u0] ++ ([] : List (Fin M0.F)) ++ Q0.map id
        rw [List.map_id, List.map_id, List.append_nil]; exact hfl, rfl, hS0⟩
    | cons v tl ih =>
      intro M0 hM0 x0 r0 P0 Q0 u0 hnd0 hfr0 hS0 hfl hu0
      rw [List.nodup_cons] at hnd0
      let M1 := M0.subdivideEdge x0 (some v)
      have hM1 := cc_nodeMap_subdivideEdge_isValid hM0 x0 v (hfr0 v (List.mem_cons_self ..))
      have hfr1 : ∀ w ∈ tl, ¬ M1.IsNode w := fun w hw ⟨z, hz⟩ => by
        by_cases hlt : z.1 < M0.F
        · simp only [M1, NodeMap.subdivideEdge, hlt, ↓reduceDIte] at hz
          exact hfr0 w (List.mem_cons_of_mem _ hw) ⟨⟨z.1, hlt⟩, hz⟩
        · simp only [M1, NodeMap.subdivideEdge, hlt, ↓reduceDIte, Option.some.injEq] at hz
          exact hnd0.1 (hz.symm ▸ hw)
      have hstep : ∃ nf : Fin M1.F, M1.faceStep (M0.toMap.oldFlag u0) = nf ∧
          M1.faceStep nf = M0.toMap.oldFlag (M0.faceStep u0) ∧ ¬ nf.1 < M0.F ∧ M1.lab nf = some v := by
        rcases hu0 with rfl | rfl
        · exact ⟨M0.toMap.newFlag1, (cc_subdivideEdge_faceStep_cases hM0.1 u0 u0).1 rfl |>.1,
            (cc_subdivideEdge_faceStep_cases hM0.1 u0 u0).1 rfl |>.2,
            by simp [Map.newFlag1], by simp [M1, Map.newFlag1]⟩
        · exact ⟨M0.toMap.newFlag3, (cc_subdivideEdge_faceStep_cases hM0.1 x0 (M0.t2 x0)).2.2.1 rfl |>.1,
            (cc_subdivideEdge_faceStep_cases hM0.1 x0 (M0.t2 x0)).2.2.1 rfl |>.2,
            by simp [Map.newFlag3], by simp [M1, Map.newFlag3]⟩
      obtain ⟨nf, hs1, hs2, hnf_new, hnf_lab⟩ := hstep
      have hu4 : u0 = x0 ∨ u0 = M0.t0 x0 ∨ u0 = M0.t2 x0 ∨ u0 = M0.t0 (M0.t2 x0) := by
        rcases hu0 with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr (Or.inl rfl))
      obtain ⟨hfl1, hS1⟩ := cc_subdivideEdge_faceFlags_insert hM0.1 x0 r0 hS0 hfl hs1 hs2 hu4 hnf_new
      have hu1 : M0.toMap.oldFlag u0 = M0.toMap.oldFlag x0 ∨ M0.toMap.oldFlag u0 = M1.t2 (M0.toMap.oldFlag x0) := by
        rcases hu0 with rfl | rfl; exact Or.inl rfl; exact Or.inr (M0.toMap.extT2_old x0).symm
      obtain ⟨mid, hfl2, hlab2, hS2⟩ := ih M1 hM1 (M0.toMap.oldFlag x0) (M0.toMap.oldFlag r0)
        (P0.map M0.toMap.oldFlag) (nf :: Q0.map M0.toMap.oldFlag) (M0.toMap.oldFlag u0)
        hnd0.2 hfr1 hS1 (by simpa [List.append_assoc] using hfl1) hu1
      have hlab_nf : (M1.subdivideEdgeSeq (M0.toMap.oldFlag x0) tl).lab (M1.subSeqEmb (M0.toMap.oldFlag x0) tl nf) = some v :=
        (cc_subSeq_lab tl M1 (M0.toMap.oldFlag x0) nf).trans hnf_lab
      refine ⟨mid ++ [M1.subSeqEmb (M0.toMap.oldFlag x0) tl nf], ?_, ?_, hS2⟩
      · change (M1.subdivideEdgeSeq (M0.toMap.oldFlag x0) tl).faceFlags
            (M1.subSeqEmb (M0.toMap.oldFlag x0) tl (M0.toMap.oldFlag r0)) =
          P0.map (fun z => M1.subSeqEmb (M0.toMap.oldFlag x0) tl (M0.toMap.oldFlag z)) ++
          [M1.subSeqEmb (M0.toMap.oldFlag x0) tl (M0.toMap.oldFlag u0)] ++
          (mid ++ [M1.subSeqEmb (M0.toMap.oldFlag x0) tl nf]) ++
          Q0.map (fun z => M1.subSeqEmb (M0.toMap.oldFlag x0) tl (M0.toMap.oldFlag z))
        rw [hfl2]; simp [List.map_map, Function.comp_def, List.append_assoc]
      · change (mid ++ [M1.subSeqEmb (M0.toMap.oldFlag x0) tl nf]).map (M1.subdivideEdgeSeq (M0.toMap.oldFlag x0) tl).lab = _
        rw [List.map_append, List.map_singleton, hlab2, hlab_nf, List.reverse_cons, List.map_append, List.map_singleton]
  obtain ⟨mid, hfl, hml, hSr⟩ := hseq vs.reverse M hM x r P Q u
    (List.nodup_reverse.mpr hnd) (fun v hv => hfresh v (List.mem_reverse.mp hv)) hS hfl_eq hu
  rw [List.reverse_reverse] at hml
  exact ⟨mid, hfl, hml, hSr⟩

private lemma cc_subdivideEdgeList_faceFlags_bwd {M : NodeMap} (hM : M.IsValid)
    (x r : Fin M.F) (vs : List ℕ) (hnd : vs.Nodup) (hfresh : ∀ v ∈ vs, ¬ M.IsNode v)
    (hS : M.IsSimpleFace r) {P Q : List (Fin M.F)} {u : Fin M.F}
    (hfl_eq : M.faceFlags r = P ++ [u] ++ Q) (hu : u = M.t0 x ∨ u = M.t0 (M.t2 x)) :
    ∃ mid : List (Fin (M.subdivideEdgeList x vs).F),
      (M.subdivideEdgeList x vs).faceFlags (M.subListEmb x vs r) =
        P.map (M.subListEmb x vs) ++ [M.subListEmb x vs u] ++ mid ++ Q.map (M.subListEmb x vs) ∧
      mid.map (M.subdivideEdgeList x vs).lab = vs.reverse.map some ∧
      (M.subdivideEdgeList x vs).IsSimpleFace (M.subListEmb x vs r) := by
  have hseq : ∀ (l : List ℕ) (M0 : NodeMap), M0.IsValid → ∀ (x0 r0 : Fin M0.F)
      (P0 Q0 : List (Fin M0.F)) (u0 : Fin M0.F),
      l.Nodup → (∀ v ∈ l, ¬ M0.IsNode v) → M0.IsSimpleFace r0 →
      M0.faceFlags r0 = P0 ++ [u0] ++ Q0 → (u0 = M0.t0 x0 ∨ u0 = M0.t0 (M0.t2 x0)) →
      ∃ mid : List (Fin (M0.subdivideEdgeSeq x0 l).F),
        (M0.subdivideEdgeSeq x0 l).faceFlags (M0.subSeqEmb x0 l r0) =
          P0.map (M0.subSeqEmb x0 l) ++ [M0.subSeqEmb x0 l u0] ++ mid ++ Q0.map (M0.subSeqEmb x0 l) ∧
        mid.map (M0.subdivideEdgeSeq x0 l).lab = l.map some ∧
        (M0.subdivideEdgeSeq x0 l).IsSimpleFace (M0.subSeqEmb x0 l r0) := by
    intro l; induction l with
    | nil =>
      intro M0 _ x0 r0 P0 Q0 u0 _ _ hS0 hfl _
      exact ⟨[], by
        change M0.faceFlags r0 = P0.map id ++ [u0] ++ ([] : List (Fin M0.F)) ++ Q0.map id
        rw [List.map_id, List.map_id, List.append_nil]; exact hfl, rfl, hS0⟩
    | cons v tl ih =>
      intro M0 hM0 x0 r0 P0 Q0 u0 hnd0 hfr0 hS0 hfl hu0
      rw [List.nodup_cons] at hnd0
      let M1 := M0.subdivideEdge x0 (some v)
      have hM1 := cc_nodeMap_subdivideEdge_isValid hM0 x0 v (hfr0 v (List.mem_cons_self ..))
      have hfr1 : ∀ w ∈ tl, ¬ M1.IsNode w := fun w hw ⟨z, hz⟩ => by
        by_cases hlt : z.1 < M0.F
        · simp only [M1, NodeMap.subdivideEdge, hlt, ↓reduceDIte] at hz
          exact hfr0 w (List.mem_cons_of_mem _ hw) ⟨⟨z.1, hlt⟩, hz⟩
        · simp only [M1, NodeMap.subdivideEdge, hlt, ↓reduceDIte, Option.some.injEq] at hz
          exact hnd0.1 (hz.symm ▸ hw)
      have hstep : ∃ nf : Fin M1.F, M1.faceStep (M0.toMap.oldFlag u0) = nf ∧
          M1.faceStep nf = M0.toMap.oldFlag (M0.faceStep u0) ∧ ¬ nf.1 < M0.F ∧ M1.lab nf = some v ∧
          (nf = M1.t0 (M0.toMap.oldFlag x0) ∨ nf = M1.t0 (M1.t2 (M0.toMap.oldFlag x0))) := by
        rcases hu0 with rfl | rfl
        · exact ⟨M0.toMap.newFlag0, (cc_subdivideEdge_faceStep_cases hM0.1 x0 (M0.t0 x0)).2.1 rfl |>.1,
            (cc_subdivideEdge_faceStep_cases hM0.1 x0 (M0.t0 x0)).2.1 rfl |>.2,
            by simp [Map.newFlag0], by simp [M1, Map.newFlag0],
            Or.inl (by simp [M1, Map.subdivideEdge, Map.oldFlag, x0.2])⟩
        · exact ⟨M0.toMap.newFlag2, (cc_subdivideEdge_faceStep_cases hM0.1 x0 (M0.t0 (M0.t2 x0))).2.2.2.1 rfl |>.1,
            (cc_subdivideEdge_faceStep_cases hM0.1 x0 (M0.t0 (M0.t2 x0))).2.2.2.1 rfl |>.2,
            by simp [Map.newFlag2], by simp [M1, Map.newFlag2],
            Or.inr (by
              rw [show M1.t2 (M0.toMap.oldFlag x0) = M0.toMap.oldFlag (M0.t2 x0) from M0.toMap.extT2_old x0]
              simp [M1, Map.subdivideEdge, Map.oldFlag, (M0.t2 x0).2, hM0.1.t2_ne x0, hM0.1.t2_ne_t0 x0])⟩
      obtain ⟨nf, hs1, hs2, hnf_new, hnf_lab, hnf_eq⟩ := hstep
      have hu4 : u0 = x0 ∨ u0 = M0.t0 x0 ∨ u0 = M0.t2 x0 ∨ u0 = M0.t0 (M0.t2 x0) := by
        rcases hu0 with rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inr rfl))
      obtain ⟨hfl1, hS1⟩ := cc_subdivideEdge_faceFlags_insert hM0.1 x0 r0 hS0 hfl hs1 hs2 hu4 hnf_new
      obtain ⟨mid, hfl2, hlab2, hS2⟩ := ih M1 hM1 (M0.toMap.oldFlag x0) (M0.toMap.oldFlag r0)
        (P0.map M0.toMap.oldFlag ++ [M0.toMap.oldFlag u0]) (Q0.map M0.toMap.oldFlag) nf
        hnd0.2 hfr1 hS1 (by simpa [List.append_assoc] using hfl1) hnf_eq
      have hlab_nf : (M1.subdivideEdgeSeq (M0.toMap.oldFlag x0) tl).lab (M1.subSeqEmb (M0.toMap.oldFlag x0) tl nf) = some v :=
        (cc_subSeq_lab tl M1 (M0.toMap.oldFlag x0) nf).trans hnf_lab
      refine ⟨M1.subSeqEmb (M0.toMap.oldFlag x0) tl nf :: mid, ?_, ?_, hS2⟩
      · change (M1.subdivideEdgeSeq (M0.toMap.oldFlag x0) tl).faceFlags
            (M1.subSeqEmb (M0.toMap.oldFlag x0) tl (M0.toMap.oldFlag r0)) =
          P0.map (fun z => M1.subSeqEmb (M0.toMap.oldFlag x0) tl (M0.toMap.oldFlag z)) ++
          [M1.subSeqEmb (M0.toMap.oldFlag x0) tl (M0.toMap.oldFlag u0)] ++
          (M1.subSeqEmb (M0.toMap.oldFlag x0) tl nf :: mid) ++
          Q0.map (fun z => M1.subSeqEmb (M0.toMap.oldFlag x0) tl (M0.toMap.oldFlag z))
        rw [hfl2]; simp [List.map_map, Function.comp_def, List.append_assoc]
      · change (M1.subSeqEmb (M0.toMap.oldFlag x0) tl nf :: mid).map (M1.subdivideEdgeSeq (M0.toMap.oldFlag x0) tl).lab = _
        rw [List.map_cons, hlab2, hlab_nf, List.map_cons]
  exact hseq vs.reverse M hM x r P Q u
    (List.nodup_reverse.mpr hnd) (fun v hv => hfresh v (List.mem_reverse.mp hv)) hS hfl_eq hu

private lemma cc_subdivideEdge_face_cover {M : Map} (hM : M.IsClosed) (x : Fin M.F)
    (z : Fin (M.subdivideEdge x).F) :
    ∃ w : Fin M.F, (M.subdivideEdge x).SameFace (M.oldFlag w) z := by
  rcases M.cases_add4 z with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
  · exact ⟨w, (M.subdivideEdge x).sameFace_refl _⟩
  · refine ⟨x, ?_⟩
    have h0 : (M.subdivideEdge x).t0 (M.oldFlag x) = M.newFlag0 := by
      simp [Map.subdivideEdge, Map.oldFlag, x.2]
    exact h0 ▸ (M.subdivideEdge x).sameFace_t0 (M.oldFlag x)
  · refine ⟨x, ?_⟩
    have h0 : (M.subdivideEdge x).t0 (M.oldFlag x) = M.newFlag0 := by
      simp [Map.subdivideEdge, Map.oldFlag, x.2]
    have h1 : (M.subdivideEdge x).t1 M.newFlag0 = M.newFlag1 := by
      simp [Map.subdivideEdge, Map.newFlag0, Map.newFlag1]
    exact (h0 ▸ (M.subdivideEdge x).sameFace_t0 (M.oldFlag x)).trans
      (h1 ▸ (M.subdivideEdge x).sameFace_t1 M.newFlag0)
  · refine ⟨M.t2 x, ?_⟩
    have h2 : (M.subdivideEdge x).t0 (M.oldFlag (M.t2 x)) = M.newFlag2 := by
      simp [Map.subdivideEdge, Map.oldFlag, (M.t2 x).2, hM.t2_ne x, hM.t2_ne_t0 x]
    exact h2 ▸ (M.subdivideEdge x).sameFace_t0 (M.oldFlag (M.t2 x))
  · refine ⟨M.t2 x, ?_⟩
    have h2 : (M.subdivideEdge x).t0 (M.oldFlag (M.t2 x)) = M.newFlag2 := by
      simp [Map.subdivideEdge, Map.oldFlag, (M.t2 x).2, hM.t2_ne x, hM.t2_ne_t0 x]
    have h3 : (M.subdivideEdge x).t1 M.newFlag2 = M.newFlag3 := by
      simp [Map.subdivideEdge, Map.newFlag2, Map.newFlag3]
    exact (h2 ▸ (M.subdivideEdge x).sameFace_t0 (M.oldFlag (M.t2 x))).trans
      (h3 ▸ (M.subdivideEdge x).sameFace_t1 M.newFlag2)

private lemma cc_subdivideEdgeList_face_cover {M : NodeMap} (hM : M.IsValid) (x : Fin M.F)
    (vs : List ℕ) (hnd : vs.Nodup) (hfresh : ∀ v ∈ vs, ¬ M.IsNode v) :
    ∀ z : Fin (M.subdivideEdgeList x vs).F,
      ∃ w : Fin M.F, (M.subdivideEdgeList x vs).SameFace (M.subListEmb x vs w) z := by
  have hseq : ∀ (l : List ℕ) (M0 : NodeMap), M0.IsValid → ∀ (x0 : Fin M0.F),
      l.Nodup → (∀ v ∈ l, ¬ M0.IsNode v) →
      (∀ a b, (M0.subdivideEdgeSeq x0 l).SameFace (M0.subSeqEmb x0 l a) (M0.subSeqEmb x0 l b) ↔ M0.SameFace a b) ∧
      (∀ z : Fin (M0.subdivideEdgeSeq x0 l).F,
        ∃ w : Fin M0.F, (M0.subdivideEdgeSeq x0 l).SameFace (M0.subSeqEmb x0 l w) z) := by
    intro l; induction l with
    | nil => intro M0 _ x0 _ _; exact ⟨fun _ _ => Iff.rfl, fun z => ⟨z, M0.toMap.sameFace_refl z⟩⟩
    | cons v tl ih =>
      intro M0 hM0 x0 hnd0 hfr0
      rw [List.nodup_cons] at hnd0
      let M1 := M0.subdivideEdge x0 (some v)
      have hM1 := cc_nodeMap_subdivideEdge_isValid hM0 x0 v (hfr0 v (List.mem_cons_self ..))
      have hfr1 : ∀ w ∈ tl, ¬ M1.IsNode w := fun w hw ⟨z1, hz1⟩ => by
        by_cases hlt : z1.1 < M0.F
        · simp only [M1, NodeMap.subdivideEdge, hlt, ↓reduceDIte] at hz1
          exact hfr0 w (List.mem_cons_of_mem _ hw) ⟨⟨z1.1, hlt⟩, hz1⟩
        · simp only [M1, NodeMap.subdivideEdge, hlt, ↓reduceDIte, Option.some.injEq] at hz1
          exact hnd0.1 (hz1.symm ▸ hw)
      obtain ⟨hSF1, hcov1⟩ := ih M1 hM1 (M0.toMap.oldFlag x0) hnd0.2 hfr1
      refine ⟨fun a b => (hSF1 _ _).trans (Map.sameFace_subdivideEdge_old_iff hM0.1 x0), fun z => ?_⟩
      obtain ⟨w1, hw1⟩ := hcov1 z
      obtain ⟨w0, hw0⟩ := cc_subdivideEdge_face_cover hM0.1 x0 w1
      exact ⟨w0, ((hSF1 _ _).mpr hw0).trans hw1⟩
  exact (hseq vs.reverse M hM x (List.nodup_reverse.mpr hnd) (fun v hv => hfresh v (List.mem_reverse.mp hv))).2

private theorem cc_subStep_exists {M : NodeMap} (hM : M.IsValid) (x : Fin M.F) (vs : List ℕ)
    (hnd : vs.Nodup) (hfresh : ∀ v ∈ vs, ¬ M.IsNode v) :
    ∃ (M' : NodeMap) (emb : Fin M.F → Fin M'.F),
      M'.IsValid ∧ M'.eulerChar = M.eulerChar ∧
      (∀ u, M'.IsNode u ↔ M.IsNode u ∨ u ∈ vs) ∧
      (∀ z, M'.lab (emb z) = M.lab z) ∧
      (∀ a b, M'.SameFace (emb a) (emb b) ↔ M.SameFace a b) ∧
      (∀ z, M'.t2 (emb z) = emb (M.t2 z)) ∧
      (∀ z, z ≠ x → z ≠ M.t0 x → z ≠ M.t2 x → z ≠ M.t0 (M.t2 x) → M'.t0 (emb z) = emb (M.t0 z)) ∧
      Function.Injective emb ∧
      (∀ r, M.IsSimpleFace r → ¬ M.SameFace x r → ¬ M.SameFace (M.t2 x) r →
        M'.faceFlags (emb r) = (M.faceFlags r).map emb ∧ M'.IsSimpleFace (emb r)) ∧
      (∀ r P Q u, M.IsSimpleFace r → M.faceFlags r = P ++ [u] ++ Q → (u = x ∨ u = M.t2 x) →
        ∃ mid, M'.faceFlags (emb r) = P.map emb ++ [emb u] ++ mid ++ Q.map emb ∧
          mid.map M'.lab = vs.map some ∧ M'.IsSimpleFace (emb r)) ∧
      (∀ r P Q u, M.IsSimpleFace r → M.faceFlags r = P ++ [u] ++ Q → (u = M.t0 x ∨ u = M.t0 (M.t2 x)) →
        ∃ mid, M'.faceFlags (emb r) = P.map emb ++ [emb u] ++ mid ++ Q.map emb ∧
          mid.map M'.lab = vs.reverse.map some ∧ M'.IsSimpleFace (emb r)) ∧
      (∀ z : Fin M'.F, ∃ w : Fin M.F, M'.SameFace (emb w) z) := by
  have hp := cc_subdivideEdgeList_props hM x vs hnd hfresh
  exact ⟨M.subdivideEdgeList x vs, M.subListEmb x vs,
    hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2,
    fun r hS h1 h2 => cc_subdivideEdgeList_faceFlags_untouched hM x r vs hnd hfresh hS h1 h2,
    fun r P Q u hS hfl hu => cc_subdivideEdgeList_faceFlags_fwd hM x r vs hnd hfresh hS hfl hu,
    fun r P Q u hS hfl hu => cc_subdivideEdgeList_faceFlags_bwd hM x r vs hnd hfresh hS hfl hu,
    cc_subdivideEdgeList_face_cover hM x vs hnd hfresh⟩

private lemma cubeBaseMap_ge_disj : ∀ (k : Fin 48), k.1 % 4 = 0 → ∀ z : Fin 48, z.1 ≥ k.1 + 4 →
    z ≠ k ∧ z ≠ cubeBaseMap.t0 k ∧ z ≠ cubeBaseMap.t2 k ∧ z ≠ cubeBaseMap.t0 (cubeBaseMap.t2 k) := by
  decide

private lemma cubeBaseMap_t0_t2_checks :
    cubeBaseMap.t0 (cubeBaseMap.t2 ⟨0, by decide⟩) = ⟨3, by decide⟩ ∧
    cubeBaseMap.t0 (cubeBaseMap.t2 ⟨8, by decide⟩) = ⟨11, by decide⟩ ∧
    cubeBaseMap.t0 (cubeBaseMap.t2 ⟨16, by decide⟩) = ⟨19, by decide⟩ ∧
    cubeBaseMap.t0 (cubeBaseMap.t2 ⟨24, by decide⟩) = ⟨27, by decide⟩ ∧
    cubeBaseMap.t0 (cubeBaseMap.t2 ⟨32, by decide⟩) = ⟨35, by decide⟩ ∧
    cubeBaseMap.t0 (cubeBaseMap.t2 ⟨36, by decide⟩) = ⟨39, by decide⟩ ∧
    cubeBaseMap.t0 (cubeBaseMap.t2 ⟨40, by decide⟩) = ⟨43, by decide⟩ ∧
    cubeBaseMap.t0 (cubeBaseMap.t2 ⟨44, by decide⟩) = ⟨47, by decide⟩ := by
  decide

/-- Build the subdivided sphere cube skeleton on 8 corners `(xXL, xXR, yYR, yYL, vXL, vXR, vYR, vYL)`
and 8 interior node lists `(inX, inY, inG0X, inG0Y, inXL, inXR, inYR, inYL)`, yielding a valid
sphere `NodeMap` with 6 pairwise face-disjoint simple faces carrying the exact expected `faceLabs`. -/
public theorem cubeSkeleton_exists
    (xXL xXR yYR yYL vXL vXR vYR vYL : ℕ)
    (inX inY inG0X inG0Y inXL inXR inYR inYL : List ℕ)
    (hnd_all : ([xXL, xXR, yYR, yYL, vXL, vXR, vYR, vYL] ++
      inX ++ inY ++ inG0X ++ inG0Y ++ inXL ++ inXR ++ inYR ++ inYL).Nodup) :
    ∃ (M : NodeMap) (f_out f_center f_RecX f_GapR f_RecY f_GapL : Fin M.F),
      M.IsValid ∧ M.eulerChar = 2 ∧
      (∀ u, M.IsNode u ↔ u ∈ [xXL, xXR, yYR, yYL, vXL, vXR, vYR, vYL] ++
        inX ++ inY ++ inG0X ++ inG0Y ++ inXL ++ inXR ++ inYR ++ inYL) ∧
      M.IsSimpleFace f_out ∧ M.IsSimpleFace f_center ∧ M.IsSimpleFace f_RecX ∧
      M.IsSimpleFace f_GapR ∧ M.IsSimpleFace f_RecY ∧ M.IsSimpleFace f_GapL ∧
      M.faceLabs f_out = ([xXL] ++ inX ++ [xXR, yYR] ++ inY ++ [yYL]).map some ∧
      M.faceLabs f_center = ([vXL, vYL] ++ inG0Y.reverse ++ [vYR, vXR] ++ inG0X.reverse).map some ∧
      M.faceLabs f_RecX = ([xXL] ++ inXL ++ [vXL] ++ inG0X ++ [vXR] ++ inXR.reverse ++ [xXR] ++ inX.reverse).map some ∧
      M.faceLabs f_GapR = ([xXR] ++ inXR ++ [vXR, vYR] ++ inYR.reverse ++ [yYR]).map some ∧
      M.faceLabs f_RecY = ([yYR] ++ inYR ++ [vYR] ++ inG0Y ++ [vYL] ++ inYL.reverse ++ [yYL] ++ inY.reverse).map some ∧
      M.faceLabs f_GapL = ([yYL] ++ inYL ++ [vYL, vXL] ++ inXL.reverse ++ [xXL]).map some ∧
      (¬ M.SameFace f_out f_center ∧ ¬ M.SameFace f_out f_RecX ∧ ¬ M.SameFace f_out f_GapR ∧
       ¬ M.SameFace f_out f_RecY ∧ ¬ M.SameFace f_out f_GapL ∧
       ¬ M.SameFace f_center f_RecX ∧ ¬ M.SameFace f_center f_GapR ∧
       ¬ M.SameFace f_center f_RecY ∧ ¬ M.SameFace f_center f_GapL ∧
       ¬ M.SameFace f_RecX f_GapR ∧ ¬ M.SameFace f_RecX f_RecY ∧ ¬ M.SameFace f_RecX f_GapL ∧
       ¬ M.SameFace f_GapR f_RecY ∧ ¬ M.SameFace f_GapR f_GapL ∧ ¬ M.SameFace f_RecY f_GapL) ∧
      (∀ z : Fin M.F, M.SameFace f_out z ∨ M.SameFace f_center z ∨ M.SameFace f_RecX z ∨
        M.SameFace f_GapR z ∨ M.SameFace f_RecY z ∨ M.SameFace f_GapL z) := by
  -- Helper: extract Nodup and disjointness from concatenated list.
  have hnd_split : ∀ {l₁ l₂ : List ℕ}, (l₁ ++ l₂).Nodup → l₁.Nodup ∧ l₂.Nodup ∧ ∀ u ∈ l₁, u ∉ l₂ := by
    intro l₁ l₂ h; rw [List.nodup_append] at h; exact ⟨h.1, h.2.1, fun u h1 h2 => h.2.2 u h1 u h2 rfl⟩
  let cList : List ℕ := [xXL, xXR, yYR, yYL, vXL, vXR, vYR, vYL]
  have hnd_all' : (cList ++ (inX ++ (inY ++ (inG0X ++ (inG0Y ++ (inXL ++ (inXR ++ (inYR ++ inYL)))))))).Nodup := by
    simpa only [cList, List.append_assoc] using hnd_all
  have hnd_c : cList.Nodup := (hnd_split hnd_all').1
  let corners : Fin 8 → ℕ := fun k => cList[k.1]'(by simp [cList])
  have hcorners_inj : Function.Injective corners := fun a b hab =>
    Fin.ext ((List.Nodup.getElem_inj_iff hnd_c).mp hab)
  let M0 : NodeMap := { toMap := cubeBaseMap, lab := fun z => some (corners (cVCls z)) }
  have hM0_val : M0.IsValid := by
    refine ⟨cubeBaseMap_isClosed, fun z => ⟨?_, ?_⟩, fun a b u ha hb => ?_⟩
    · simp [M0, (cubeBaseMap_vStep_quot.2 _ _).mp (cubeBaseMap.sameVertex_t1 z)]
    · simp [M0, (cubeBaseMap_vStep_quot.2 _ _).mp (cubeBaseMap.sameVertex_t2 z)]
    · simp only [M0, Option.some.injEq] at ha hb
      exact (cubeBaseMap_vStep_quot.2 a b).mpr (hcorners_inj (ha.trans hb.symm))
  have hcls_all : ∀ i : Fin 8, cVCls (cVRep i) = i := by decide
  have hM0_node : ∀ u, M0.IsNode u ↔ u ∈ cList := fun u => by
    constructor
    · rintro ⟨z, hz⟩; simp only [M0, Option.some.injEq] at hz; rw [← hz]; exact List.getElem_mem _
    · intro hu; rcases List.mem_iff_getElem.mp hu with ⟨k, hk, rfl⟩
      have hk8 : k < 8 := by simpa [cList] using hk
      exact ⟨cVRep ⟨k, hk8⟩, by simp [M0, corners, hcls_all ⟨k, hk8⟩]⟩
  obtain ⟨hS0, hS31, hS32, hS36, hS40, hS44, hfl0, hfl31, hfl32, hfl36, hfl40, hfl44⟩ := cubeBaseMap_faces
  -- Sequential subdivision step helper: takes one edge `x` with fresh `vs` and updates all 6 faces cleanly!
  -- Step 1: subdivide `e0` (`0`) with `inX` (fwd on `f_out`, bwd on `f_RecX` at `3`, untouched on other 4).
  have h1s := hnd_split hnd_all'
  have h2s := hnd_split h1s.2.1
  have h3s := hnd_split h2s.2.1
  have h4s := hnd_split h3s.2.1
  have h5s := hnd_split h4s.2.1
  have h6s := hnd_split h5s.2.1
  have h7s := hnd_split h6s.2.1
  have h8s := hnd_split h7s.2.1
  -- `h2s.1 : inX.Nodup`, `h3s.1 : inY.Nodup`, `h4s.1 : inG0X.Nodup`, `h5s.1 : inG0Y.Nodup`,
  -- `h6s.1 : inXL.Nodup`, `h7s.1 : inXR.Nodup`, `h8s.1 : inYR.Nodup`, `h8s.2.1 : inYL.Nodup`.
  have hfr_X : ∀ v ∈ inX, ¬ M0.IsNode v := fun v hv hn => h1s.2.2 v ((hM0_node v).mp hn) (by simp [hv])
  let z0 : Fin 48 := ⟨0, by decide⟩
  obtain ⟨M1, s1, hM1v, hM1χ, hM1N, hM1lab, hM1SF, hM1t2_raw, hM1t0, hM1inj, hM1unt, hM1fwd, hM1bwd, hM1cov⟩ :=
    cc_subStep_exists hM0_val z0 inX h2s.1 hfr_X
  let e1 : Fin 48 → Fin M1.F := s1
  have hM1t2 : ∀ z : Fin 48, M1.t2 (e1 z) = e1 (cubeBaseMap.t2 z) := hM1t2_raw
  have hM1SF' : ∀ a b : Fin 48, M1.SameFace (e1 a) (e1 b) ↔ cFCls a = cFCls b := fun a b =>
    (hM1SF a b).trans (cubeBaseMap_fStep_quot.2 a b)
  obtain ⟨mX_out, h1_out, hmX_out, h1S_out⟩ := hM1fwd z0 [] [⟨4, (by decide : 4 < 48)⟩, ⟨8, (by decide : 8 < 48)⟩, ⟨12, (by decide : 12 < 48)⟩] z0 hS0 hfl0 (Or.inl rfl)
  obtain ⟨h1_ctr, h1S_ctr⟩ := hM1unt ⟨31, (by decide : 31 < 48)⟩ hS31
    (by rw [cubeBaseMap_fStep_quot.2]; change cFCls ⟨0, by decide⟩ ≠ cFCls ⟨31, by decide⟩; decide)
    (by rw [cubeBaseMap_fStep_quot.2]; change cFCls (cubeBaseMap.t2 ⟨0, by decide⟩) ≠ cFCls ⟨31, by decide⟩; decide)
  obtain ⟨mX_RX, h1_RX, hmX_RX, h1S_RX⟩ := hM1bwd ⟨32, (by decide : 32 < 48)⟩
    [⟨32, (by decide : 32 < 48)⟩, ⟨16, (by decide : 16 < 48)⟩, ⟨39, (by decide : 39 < 48)⟩] [] ⟨3, (by decide : 3 < 48)⟩ hS32 hfl32
    (Or.inr (show (⟨3, (by decide : 3 < 48)⟩ : Fin 48) = cubeBaseMap.t0 (cubeBaseMap.t2 ⟨0, by decide⟩) from cubeBaseMap_t0_t2_checks.1.symm))
  obtain ⟨h1_GR, h1S_GR⟩ := hM1unt ⟨36, (by decide : 36 < 48)⟩ hS36
    (by rw [cubeBaseMap_fStep_quot.2]; change cFCls ⟨0, by decide⟩ ≠ cFCls ⟨36, by decide⟩; decide)
    (by rw [cubeBaseMap_fStep_quot.2]; change cFCls (cubeBaseMap.t2 ⟨0, by decide⟩) ≠ cFCls ⟨36, by decide⟩; decide)
  obtain ⟨h1_RY, h1S_RY⟩ := hM1unt ⟨40, (by decide : 40 < 48)⟩ hS40
    (by rw [cubeBaseMap_fStep_quot.2]; change cFCls ⟨0, by decide⟩ ≠ cFCls ⟨40, by decide⟩; decide)
    (by rw [cubeBaseMap_fStep_quot.2]; change cFCls (cubeBaseMap.t2 ⟨0, by decide⟩) ≠ cFCls ⟨40, by decide⟩; decide)
  obtain ⟨h1_GL, h1S_GL⟩ := hM1unt ⟨44, (by decide : 44 < 48)⟩ hS44
    (by rw [cubeBaseMap_fStep_quot.2]; change cFCls ⟨0, by decide⟩ ≠ cFCls ⟨44, by decide⟩; decide)
    (by rw [cubeBaseMap_fStep_quot.2]; change cFCls (cubeBaseMap.t2 ⟨0, by decide⟩) ≠ cFCls ⟨44, by decide⟩; decide)
  have h1_t0 : ∀ z : Fin 48, z.1 ≥ 4 → M1.t0 (e1 z) = e1 (cubeBaseMap.t0 z) := fun z hz => by
    have hd := cubeBaseMap_ge_disj ⟨0, by decide⟩ (by decide) z (by dsimp only; omega)
    exact hM1t0 z hd.1 hd.2.1 hd.2.2.1 (show z ≠ cubeBaseMap.t0 (cubeBaseMap.t2 ⟨0, by decide⟩) from hd.2.2.2)
  -- Step 2: subdivide `e2` (`8`) with `inY`.
  have hfr_Y : ∀ v ∈ inY, ¬ M1.IsNode v := fun v hv hn =>
    ((hM1N v).mp hn).elim (fun h0 => h1s.2.2 v ((hM0_node v).mp h0) (by simp [hv]))
      (fun h1 => h2s.2.2 v h1 (by simp [hv]))
  obtain ⟨M2, s2, hM2v, hM2χ, hM2N, hM2lab, hM2SF, hM2t2_raw, hM2t0, hM2inj, hM2unt, hM2fwd, hM2bwd, hM2cov⟩ :=
    cc_subStep_exists hM1v (e1 ⟨8, by decide⟩) inY h3s.1 hfr_Y
  let e2 : Fin 48 → Fin M2.F := fun z => s2 (e1 z)
  have hM2t2 : ∀ z : Fin 48, M2.t2 (e2 z) = e2 (cubeBaseMap.t2 z) := fun z => (hM2t2_raw (e1 z)).trans (congrArg s2 (hM1t2 z))
  have hM2SF' : ∀ a b : Fin 48, M2.SameFace (e2 a) (e2 b) ↔ cFCls a = cFCls b := fun a b => (hM2SF _ _).trans (hM1SF' a b)
  have h2_out_pre : M1.faceFlags (e1 ⟨0, by decide⟩) =
      (e1 ⟨0, by decide⟩ :: (mX_out ++ [e1 ⟨4, by decide⟩])) ++ [e1 ⟨8, by decide⟩] ++ [e1 ⟨12, by decide⟩] := by
    simpa only [e1, z0, List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append] using h1_out
  obtain ⟨mY_out, h2_out, hmY_out, h2S_out⟩ := hM2fwd (e1 ⟨0, by decide⟩) _ _ (e1 ⟨8, by decide⟩) h1S_out h2_out_pre (Or.inl rfl)
  obtain ⟨h2_ctr, h2S_ctr⟩ := hM2unt (e1 ⟨31, by decide⟩) h1S_ctr (by rw [hM1SF']; decide) (by rw [hM1t2, hM1SF']; decide)
  obtain ⟨h2_RX, h2S_RX⟩ := hM2unt (e1 ⟨32, by decide⟩) h1S_RX (by rw [hM1SF']; decide) (by rw [hM1t2, hM1SF']; decide)
  obtain ⟨h2_GR, h2S_GR⟩ := hM2unt (e1 ⟨36, by decide⟩) h1S_GR (by rw [hM1SF']; decide) (by rw [hM1t2, hM1SF']; decide)
  have h2_RY_pre : M1.faceFlags (e1 ⟨40, by decide⟩) =
      [e1 ⟨40, by decide⟩, e1 ⟨24, by decide⟩, e1 ⟨47, by decide⟩] ++ [e1 ⟨11, by decide⟩] ++ [] := by
    rw [show e1 ⟨40, by decide⟩ = s1 ⟨40, (by decide : 40 < 48)⟩ from rfl, h1_RY, hfl40]; rfl
  have h1_11 : e1 ⟨11, by decide⟩ = M1.t0 (M1.t2 (e1 ⟨8, by decide⟩)) := by
    rw [hM1t2, h1_t0 _ (by decide), cubeBaseMap_t0_t2_checks.2.1]
  obtain ⟨mY_RY, h2_RY, hmY_RY, h2S_RY⟩ := hM2bwd (e1 ⟨40, by decide⟩) _ _ (e1 ⟨11, by decide⟩) h1S_RY h2_RY_pre (Or.inr h1_11)
  obtain ⟨h2_GL, h2S_GL⟩ := hM2unt (e1 ⟨44, by decide⟩) h1S_GL (by rw [hM1SF']; decide) (by rw [hM1t2, hM1SF']; decide)
  have h2_t0 : ∀ z : Fin 48, z.1 ≥ 16 → M2.t0 (e2 z) = e2 (cubeBaseMap.t0 z) := fun z hz => by
    have hd := cubeBaseMap_ge_disj ⟨8, by decide⟩ (by decide) z (by dsimp only; omega)
    exact (hM2t0 (e1 z) (fun h => hd.1 (hM1inj h))
      (by rw [h1_t0 _ (by decide)]; exact fun h => hd.2.1 (hM1inj h))
      (by rw [hM1t2]; exact fun h => hd.2.2.1 (hM1inj h))
      (by rw [hM1t2, h1_t0 _ (by decide)]; exact fun h => hd.2.2.2 (hM1inj h))).trans (congrArg s2 (h1_t0 z (by omega)))
  -- Step 3: subdivide `e4` (`16`) with `inG0X`.
  have hfr_G0X : ∀ v ∈ inG0X, ¬ M2.IsNode v := fun v hv hn =>
    ((hM2N v).mp hn).elim (fun h1 => ((hM1N v).mp h1).elim
      (fun h0 => h1s.2.2 v ((hM0_node v).mp h0) (by simp [hv]))
      (fun hx => h2s.2.2 v hx (by simp [hv]))) (fun hy => h3s.2.2 v hy (by simp [hv]))
  obtain ⟨M3, s3, hM3v, hM3χ, hM3N, hM3lab, hM3SF, hM3t2_raw, hM3t0, hM3inj, hM3unt, hM3fwd, hM3bwd, hM3cov⟩ :=
    cc_subStep_exists hM2v (e2 ⟨16, by decide⟩) inG0X h4s.1 hfr_G0X
  let e3 : Fin 48 → Fin M3.F := fun z => s3 (e2 z)
  have hM3t2 : ∀ z : Fin 48, M3.t2 (e3 z) = e3 (cubeBaseMap.t2 z) := fun z => (hM3t2_raw (e2 z)).trans (congrArg s3 (hM2t2 z))
  have hM3SF' : ∀ a b : Fin 48, M3.SameFace (e3 a) (e3 b) ↔ cFCls a = cFCls b := fun a b => (hM3SF _ _).trans (hM2SF' a b)
  obtain ⟨h3_out, h3S_out⟩ := hM3unt (e2 ⟨0, by decide⟩) h2S_out (by rw [hM2SF']; decide) (by rw [hM2t2, hM2SF']; decide)
  have h3_ctr_pre : M2.faceFlags (e2 ⟨31, by decide⟩) =
      [e2 ⟨31, by decide⟩, e2 ⟨27, by decide⟩, e2 ⟨23, by decide⟩] ++ [e2 ⟨19, by decide⟩] ++ [] := by
    rw [h2_ctr, h1_ctr, hfl31]; simp [e2, e1]
  have h2_19 : e2 ⟨19, by decide⟩ = M2.t0 (M2.t2 (e2 ⟨16, by decide⟩)) := by
    rw [hM2t2, h2_t0 _ (by decide), cubeBaseMap_t0_t2_checks.2.2.1]
  obtain ⟨mG0X_ctr, h3_ctr, hmG0X_ctr, h3S_ctr⟩ := hM3bwd (e2 ⟨31, by decide⟩) _ _ (e2 ⟨19, by decide⟩) h2S_ctr h3_ctr_pre (Or.inr h2_19)
  have h3_RX_pre : M2.faceFlags (e2 ⟨32, by decide⟩) =
      [e2 ⟨32, by decide⟩] ++ [e2 ⟨16, by decide⟩] ++ ([e2 ⟨39, by decide⟩, e2 ⟨3, by decide⟩] ++ mX_RX.map s2) := by
    rw [h2_RX, h1_RX]; simp only [e2, e1, List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
  obtain ⟨mG0X_RX, h3_RX, hmG0X_RX, h3S_RX⟩ := hM3fwd (e2 ⟨32, by decide⟩) _ _ (e2 ⟨16, by decide⟩) h2S_RX h3_RX_pre (Or.inl rfl)
  obtain ⟨h3_GR, h3S_GR⟩ := hM3unt (e2 ⟨36, by decide⟩) h2S_GR (by rw [hM2SF']; decide) (by rw [hM2t2, hM2SF']; decide)
  obtain ⟨h3_RY, h3S_RY⟩ := hM3unt (e2 ⟨40, by decide⟩) h2S_RY (by rw [hM2SF']; decide) (by rw [hM2t2, hM2SF']; decide)
  obtain ⟨h3_GL, h3S_GL⟩ := hM3unt (e2 ⟨44, by decide⟩) h2S_GL (by rw [hM2SF']; decide) (by rw [hM2t2, hM2SF']; decide)
  have h3_t0 : ∀ z : Fin 48, z.1 ≥ 24 → M3.t0 (e3 z) = e3 (cubeBaseMap.t0 z) := fun z hz => by
    have hd := cubeBaseMap_ge_disj ⟨16, by decide⟩ (by decide) z (by dsimp only; omega)
    exact (hM3t0 (e2 z) (fun h => hd.1 (hM1inj (hM2inj h)))
      (by rw [h2_t0 _ (by decide)]; exact fun h => hd.2.1 (hM1inj (hM2inj h)))
      (by rw [hM2t2]; exact fun h => hd.2.2.1 (hM1inj (hM2inj h)))
      (by rw [hM2t2, h2_t0 _ (by decide)]; exact fun h => hd.2.2.2 (hM1inj (hM2inj h)))).trans (congrArg s3 (h2_t0 z (by omega)))
  -- Step 4: subdivide `e6` (`24`) with `inG0Y`.
  have hfr_G0Y : ∀ v ∈ inG0Y, ¬ M3.IsNode v := fun v hv hn =>
    ((hM3N v).mp hn).elim (fun h2 => ((hM2N v).mp h2).elim (fun h1 => ((hM1N v).mp h1).elim
      (fun h0 => h1s.2.2 v ((hM0_node v).mp h0) (by simp [hv]))
      (fun hx => h2s.2.2 v hx (by simp [hv]))) (fun hy => h3s.2.2 v hy (by simp [hv])))
      (fun hg => h4s.2.2 v hg (by simp [hv]))
  obtain ⟨M4, s4, hM4v, hM4χ, hM4N, hM4lab, hM4SF, hM4t2_raw, hM4t0, hM4inj, hM4unt, hM4fwd, hM4bwd, hM4cov⟩ :=
    cc_subStep_exists hM3v (e3 ⟨24, by decide⟩) inG0Y h5s.1 hfr_G0Y
  let e4 : Fin 48 → Fin M4.F := fun z => s4 (e3 z)
  have hM4t2 : ∀ z : Fin 48, M4.t2 (e4 z) = e4 (cubeBaseMap.t2 z) := fun z => (hM4t2_raw (e3 z)).trans (congrArg s4 (hM3t2 z))
  have hM4SF' : ∀ a b : Fin 48, M4.SameFace (e4 a) (e4 b) ↔ cFCls a = cFCls b := fun a b => (hM4SF _ _).trans (hM3SF' a b)
  obtain ⟨h4_out, h4S_out⟩ := hM4unt (e3 ⟨0, by decide⟩) h3S_out (by rw [hM3SF']; decide) (by rw [hM3t2, hM3SF']; decide)
  have h4_ctr_pre : M3.faceFlags (e3 ⟨31, by decide⟩) =
      [e3 ⟨31, by decide⟩] ++ [e3 ⟨27, by decide⟩] ++ ([e3 ⟨23, by decide⟩, e3 ⟨19, by decide⟩] ++ mG0X_ctr) := by
    simpa [e3, List.append_assoc] using h3_ctr
  have h3_27 : e3 ⟨27, by decide⟩ = M3.t0 (M3.t2 (e3 ⟨24, by decide⟩)) := by
    rw [hM3t2, h3_t0 _ (by decide), cubeBaseMap_t0_t2_checks.2.2.2.1]
  obtain ⟨mG0Y_ctr, h4_ctr, hmG0Y_ctr, h4S_ctr⟩ := hM4bwd (e3 ⟨31, by decide⟩) _ _ (e3 ⟨27, by decide⟩) h3S_ctr h4_ctr_pre (Or.inr h3_27)
  obtain ⟨h4_RX, h4S_RX⟩ := hM4unt (e3 ⟨32, by decide⟩) h3S_RX (by rw [hM3SF']; decide) (by rw [hM3t2, hM3SF']; decide)
  obtain ⟨h4_GR, h4S_GR⟩ := hM4unt (e3 ⟨36, by decide⟩) h3S_GR (by rw [hM3SF']; decide) (by rw [hM3t2, hM3SF']; decide)
  have h4_RY_pre : M3.faceFlags (e3 ⟨40, by decide⟩) =
      [e3 ⟨40, by decide⟩] ++ [e3 ⟨24, by decide⟩] ++ ([e3 ⟨47, by decide⟩, e3 ⟨11, by decide⟩] ++ mY_RY.map s3) := by
    rw [h3_RY, h2_RY]; simp [e3, e2, List.append_assoc]
  obtain ⟨mG0Y_RY, h4_RY, hmG0Y_RY, h4S_RY⟩ := hM4fwd (e3 ⟨40, by decide⟩) _ _ (e3 ⟨24, by decide⟩) h3S_RY h4_RY_pre (Or.inl rfl)
  obtain ⟨h4_GL, h4S_GL⟩ := hM4unt (e3 ⟨44, by decide⟩) h3S_GL (by rw [hM3SF']; decide) (by rw [hM3t2, hM3SF']; decide)
  have h4_t0 : ∀ z : Fin 48, z.1 ≥ 32 → M4.t0 (e4 z) = e4 (cubeBaseMap.t0 z) := fun z hz => by
    have hd := cubeBaseMap_ge_disj ⟨24, by decide⟩ (by decide) z (by dsimp only; omega)
    exact (hM4t0 (e3 z) (fun h => hd.1 (hM1inj (hM2inj (hM3inj h))))
      (by rw [h3_t0 _ (by decide)]; exact fun h => hd.2.1 (hM1inj (hM2inj (hM3inj h))))
      (by rw [hM3t2]; exact fun h => hd.2.2.1 (hM1inj (hM2inj (hM3inj h))))
      (by rw [hM3t2, h3_t0 _ (by decide)]; exact fun h => hd.2.2.2 (hM1inj (hM2inj (hM3inj h))))).trans (congrArg s4 (h3_t0 z (by omega)))
  -- Step 5: subdivide `e8` (`32`) with `inXL`.
  have hfr_XL : ∀ v ∈ inXL, ¬ M4.IsNode v := fun v hv hn =>
    ((hM4N v).mp hn).elim (fun h3 => ((hM3N v).mp h3).elim (fun h2 => ((hM2N v).mp h2).elim (fun h1 => ((hM1N v).mp h1).elim
      (fun h0 => h1s.2.2 v ((hM0_node v).mp h0) (by simp [hv]))
      (fun hx => h2s.2.2 v hx (by simp [hv]))) (fun hy => h3s.2.2 v hy (by simp [hv])))
      (fun hg => h4s.2.2 v hg (by simp [hv]))) (fun hg => h5s.2.2 v hg (by simp [hv]))
  obtain ⟨M5, s5, hM5v, hM5χ, hM5N, hM5lab, hM5SF, hM5t2_raw, hM5t0, hM5inj, hM5unt, hM5fwd, hM5bwd, hM5cov⟩ :=
    cc_subStep_exists hM4v (e4 ⟨32, by decide⟩) inXL h6s.1 hfr_XL
  let e5 : Fin 48 → Fin M5.F := fun z => s5 (e4 z)
  have hM5t2 : ∀ z : Fin 48, M5.t2 (e5 z) = e5 (cubeBaseMap.t2 z) := fun z => (hM5t2_raw (e4 z)).trans (congrArg s5 (hM4t2 z))
  have hM5SF' : ∀ a b : Fin 48, M5.SameFace (e5 a) (e5 b) ↔ cFCls a = cFCls b := fun a b => (hM5SF _ _).trans (hM4SF' a b)
  obtain ⟨h5_out, h5S_out⟩ := hM5unt (e4 ⟨0, by decide⟩) h4S_out (by rw [hM4SF']; decide) (by rw [hM4t2, hM4SF']; decide)
  obtain ⟨h5_ctr, h5S_ctr⟩ := hM5unt (e4 ⟨31, by decide⟩) h4S_ctr (by rw [hM4SF']; decide) (by rw [hM4t2, hM4SF']; decide)
  have h5_RX_pre : M4.faceFlags (e4 ⟨32, by decide⟩) =
      [] ++ [e4 ⟨32, by decide⟩] ++ ([e4 ⟨16, by decide⟩] ++ mG0X_RX.map s4 ++
        [e4 ⟨39, by decide⟩, e4 ⟨3, by decide⟩] ++ ((mX_RX.map s2).map s3).map s4) := by
    rw [h4_RX, h3_RX]; simp [e4, e3, List.append_assoc]
  obtain ⟨mXL_RX, h5_RX, hmXL_RX, h5S_RX⟩ := hM5fwd (e4 ⟨32, by decide⟩) _ _ (e4 ⟨32, by decide⟩) h4S_RX h5_RX_pre (Or.inl rfl)
  obtain ⟨h5_GR, h5S_GR⟩ := hM5unt (e4 ⟨36, by decide⟩) h4S_GR (by rw [hM4SF']; decide) (by rw [hM4t2, hM4SF']; decide)
  obtain ⟨h5_RY, h5S_RY⟩ := hM5unt (e4 ⟨40, by decide⟩) h4S_RY (by rw [hM4SF']; decide) (by rw [hM4t2, hM4SF']; decide)
  have h5_GL_pre : M4.faceFlags (e4 ⟨44, by decide⟩) =
      [e4 ⟨44, by decide⟩, e4 ⟨28, by decide⟩] ++ [e4 ⟨35, by decide⟩] ++ [e4 ⟨15, by decide⟩] := by
    rw [h4_GL, h3_GL, h2_GL, h1_GL, hfl44]; simp [e4, e3, e2, e1]
  have h4_35 : e4 ⟨35, by decide⟩ = M4.t0 (M4.t2 (e4 ⟨32, by decide⟩)) := by
    rw [hM4t2, h4_t0 _ (by decide), cubeBaseMap_t0_t2_checks.2.2.2.2.1]
  obtain ⟨mXL_GL, h5_GL, hmXL_GL, h5S_GL⟩ := hM5bwd (e4 ⟨44, by decide⟩) _ _ (e4 ⟨35, by decide⟩) h4S_GL h5_GL_pre (Or.inr h4_35)
  have h5_t0 : ∀ z : Fin 48, z.1 ≥ 36 → M5.t0 (e5 z) = e5 (cubeBaseMap.t0 z) := fun z hz => by
    have hd := cubeBaseMap_ge_disj ⟨32, by decide⟩ (by decide) z (by dsimp only; omega)
    exact (hM5t0 (e4 z) (fun h => hd.1 (hM1inj (hM2inj (hM3inj (hM4inj h)))))
      (by rw [h4_t0 _ (by decide)]; exact fun h => hd.2.1 (hM1inj (hM2inj (hM3inj (hM4inj h)))))
      (by rw [hM4t2]; exact fun h => hd.2.2.1 (hM1inj (hM2inj (hM3inj (hM4inj h)))))
      (by rw [hM4t2, h4_t0 _ (by decide)]; exact fun h => hd.2.2.2 (hM1inj (hM2inj (hM3inj (hM4inj h)))))).trans (congrArg s5 (h4_t0 z (by omega)))
  -- Step 6: subdivide `e9` (`36`) with `inXR`.
  have hfr_XR : ∀ v ∈ inXR, ¬ M5.IsNode v := fun v hv hn =>
    ((hM5N v).mp hn).elim (fun h4 => ((hM4N v).mp h4).elim (fun h3 => ((hM3N v).mp h3).elim (fun h2 => ((hM2N v).mp h2).elim (fun h1 => ((hM1N v).mp h1).elim
      (fun h0 => h1s.2.2 v ((hM0_node v).mp h0) (by simp [hv]))
      (fun hx => h2s.2.2 v hx (by simp [hv]))) (fun hy => h3s.2.2 v hy (by simp [hv])))
      (fun hg => h4s.2.2 v hg (by simp [hv]))) (fun hg => h5s.2.2 v hg (by simp [hv])))
      (fun hl => h6s.2.2 v hl (by simp [hv]))
  obtain ⟨M6, s6, hM6v, hM6χ, hM6N, hM6lab, hM6SF, hM6t2_raw, hM6t0, hM6inj, hM6unt, hM6fwd, hM6bwd, hM6cov⟩ :=
    cc_subStep_exists hM5v (e5 ⟨36, by decide⟩) inXR h7s.1 hfr_XR
  let e6 : Fin 48 → Fin M6.F := fun z => s6 (e5 z)
  have hM6t2 : ∀ z : Fin 48, M6.t2 (e6 z) = e6 (cubeBaseMap.t2 z) := fun z => (hM6t2_raw (e5 z)).trans (congrArg s6 (hM5t2 z))
  have hM6SF' : ∀ a b : Fin 48, M6.SameFace (e6 a) (e6 b) ↔ cFCls a = cFCls b := fun a b => (hM6SF _ _).trans (hM5SF' a b)
  obtain ⟨h6_out, h6S_out⟩ := hM6unt (e5 ⟨0, by decide⟩) h5S_out (by rw [hM5SF']; decide) (by rw [hM5t2, hM5SF']; decide)
  obtain ⟨h6_ctr, h6S_ctr⟩ := hM6unt (e5 ⟨31, by decide⟩) h5S_ctr (by rw [hM5SF']; decide) (by rw [hM5t2, hM5SF']; decide)
  have h6_RX_pre : M5.faceFlags (e5 ⟨32, by decide⟩) =
      ([e5 ⟨32, by decide⟩] ++ mXL_RX ++ [e5 ⟨16, by decide⟩] ++ (mG0X_RX.map s4).map s5) ++
      [e5 ⟨39, by decide⟩] ++
      ([e5 ⟨3, by decide⟩] ++ (((mX_RX.map s2).map s3).map s4).map s5) := by
    simpa [e5, List.append_assoc] using h5_RX
  have h5_39 : e5 ⟨39, by decide⟩ = M5.t0 (M5.t2 (e5 ⟨36, by decide⟩)) := by
    rw [hM5t2, h5_t0 _ (by decide), cubeBaseMap_t0_t2_checks.2.2.2.2.2.1]
  obtain ⟨mXR_RX, h6_RX, hmXR_RX, h6S_RX⟩ := hM6bwd (e5 ⟨32, by decide⟩) _ _ (e5 ⟨39, by decide⟩) h5S_RX h6_RX_pre (Or.inr h5_39)
  have h6_GR_pre : M5.faceFlags (e5 ⟨36, by decide⟩) =
      [] ++ [e5 ⟨36, by decide⟩] ++ [e5 ⟨20, by decide⟩, e5 ⟨43, by decide⟩, e5 ⟨7, by decide⟩] := by
    rw [h5_GR, h4_GR, h3_GR, h2_GR, h1_GR, hfl36]; simp [e5, e4, e3, e2, e1]
  obtain ⟨mXR_GR, h6_GR, hmXR_GR, h6S_GR⟩ := hM6fwd (e5 ⟨36, by decide⟩) _ _ (e5 ⟨36, by decide⟩) h5S_GR h6_GR_pre (Or.inl rfl)
  obtain ⟨h6_RY, h6S_RY⟩ := hM6unt (e5 ⟨40, by decide⟩) h5S_RY (by rw [hM5SF']; decide) (by rw [hM5t2, hM5SF']; decide)
  obtain ⟨h6_GL, h6S_GL⟩ := hM6unt (e5 ⟨44, by decide⟩) h5S_GL (by rw [hM5SF']; decide) (by rw [hM5t2, hM5SF']; decide)
  have h6_t0 : ∀ z : Fin 48, z.1 ≥ 40 → M6.t0 (e6 z) = e6 (cubeBaseMap.t0 z) := fun z hz => by
    have hd := cubeBaseMap_ge_disj ⟨36, by decide⟩ (by decide) z (by dsimp only; omega)
    exact (hM6t0 (e5 z) (fun h => hd.1 (hM1inj (hM2inj (hM3inj (hM4inj (hM5inj h))))))
      (by rw [h5_t0 _ (by decide)]; exact fun h => hd.2.1 (hM1inj (hM2inj (hM3inj (hM4inj (hM5inj h))))))
      (by rw [hM5t2]; exact fun h => hd.2.2.1 (hM1inj (hM2inj (hM3inj (hM4inj (hM5inj h))))))
      (by rw [hM5t2, h5_t0 _ (by decide)]; exact fun h => hd.2.2.2 (hM1inj (hM2inj (hM3inj (hM4inj (hM5inj h))))))).trans (congrArg s6 (h5_t0 z (by omega)))
  -- Step 7: subdivide `e10` (`40`) with `inYR`.
  have hfr_YR : ∀ v ∈ inYR, ¬ M6.IsNode v := fun v hv hn =>
    ((hM6N v).mp hn).elim (fun h5 => ((hM5N v).mp h5).elim (fun h4 => ((hM4N v).mp h4).elim (fun h3 => ((hM3N v).mp h3).elim
      (fun h2 => ((hM2N v).mp h2).elim (fun h1 => ((hM1N v).mp h1).elim
        (fun h0 => h1s.2.2 v ((hM0_node v).mp h0) (by simp [hv]))
        (fun hx => h2s.2.2 v hx (by simp [hv]))) (fun hy => h3s.2.2 v hy (by simp [hv])))
      (fun hg => h4s.2.2 v hg (by simp [hv]))) (fun hg => h5s.2.2 v hg (by simp [hv])))
      (fun hl => h6s.2.2 v hl (by simp [hv]))) (fun hr => h7s.2.2 v hr (by simp [hv]))
  obtain ⟨M7, s7, hM7v, hM7χ, hM7N, hM7lab, hM7SF, hM7t2_raw, hM7t0, hM7inj, hM7unt, hM7fwd, hM7bwd, hM7cov⟩ :=
    cc_subStep_exists hM6v (e6 ⟨40, by decide⟩) inYR h8s.1 hfr_YR
  let e7 : Fin 48 → Fin M7.F := fun z => s7 (e6 z)
  have hM7t2 : ∀ z : Fin 48, M7.t2 (e7 z) = e7 (cubeBaseMap.t2 z) := fun z => (hM7t2_raw (e6 z)).trans (congrArg s7 (hM6t2 z))
  have hM7SF' : ∀ a b : Fin 48, M7.SameFace (e7 a) (e7 b) ↔ cFCls a = cFCls b := fun a b => (hM7SF _ _).trans (hM6SF' a b)
  obtain ⟨h7_out, h7S_out⟩ := hM7unt (e6 ⟨0, by decide⟩) h6S_out (by rw [hM6SF']; decide) (by rw [hM6t2, hM6SF']; decide)
  obtain ⟨h7_ctr, h7S_ctr⟩ := hM7unt (e6 ⟨31, by decide⟩) h6S_ctr (by rw [hM6SF']; decide) (by rw [hM6t2, hM6SF']; decide)
  obtain ⟨h7_RX, h7S_RX⟩ := hM7unt (e6 ⟨32, by decide⟩) h6S_RX (by rw [hM6SF']; decide) (by rw [hM6t2, hM6SF']; decide)
  have h7_GR_pre : M6.faceFlags (e6 ⟨36, by decide⟩) =
      ([e6 ⟨36, by decide⟩] ++ mXR_GR ++ [e6 ⟨20, by decide⟩]) ++ [e6 ⟨43, by decide⟩] ++ [e6 ⟨7, by decide⟩] := by
    simpa [e6, List.append_assoc] using h6_GR
  have h6_43 : e6 ⟨43, by decide⟩ = M6.t0 (M6.t2 (e6 ⟨40, by decide⟩)) := by
    rw [hM6t2, h6_t0 _ (by decide), cubeBaseMap_t0_t2_checks.2.2.2.2.2.2.1]
  obtain ⟨mYR_GR, h7_GR, hmYR_GR, h7S_GR⟩ := hM7bwd (e6 ⟨36, by decide⟩) _ _ (e6 ⟨43, by decide⟩) h6S_GR h7_GR_pre (Or.inr h6_43)
  have h7_RY_pre : M6.faceFlags (e6 ⟨40, by decide⟩) =
      [] ++ [e6 ⟨40, by decide⟩] ++ ([e6 ⟨24, by decide⟩] ++ (mG0Y_RY.map s5).map s6 ++
        [e6 ⟨47, by decide⟩, e6 ⟨11, by decide⟩] ++ ((((mY_RY.map s3).map s4).map s5).map s6)) := by
    rw [h6_RY, h5_RY, h4_RY]; simp [e6, e5, e4, List.append_assoc]
  obtain ⟨mYR_RY, h7_RY, hmYR_RY, h7S_RY⟩ := hM7fwd (e6 ⟨40, by decide⟩) _ _ (e6 ⟨40, by decide⟩) h6S_RY h7_RY_pre (Or.inl rfl)
  obtain ⟨h7_GL, h7S_GL⟩ := hM7unt (e6 ⟨44, by decide⟩) h6S_GL (by rw [hM6SF']; decide) (by rw [hM6t2, hM6SF']; decide)
  have h7_t0 : ∀ z : Fin 48, z.1 ≥ 44 → M7.t0 (e7 z) = e7 (cubeBaseMap.t0 z) := fun z hz => by
    have hd := cubeBaseMap_ge_disj ⟨40, by decide⟩ (by decide) z (by dsimp only; omega)
    exact (hM7t0 (e6 z) (fun h => hd.1 (hM1inj (hM2inj (hM3inj (hM4inj (hM5inj (hM6inj h)))))))
      (by rw [h6_t0 _ (by decide)]; exact fun h => hd.2.1 (hM1inj (hM2inj (hM3inj (hM4inj (hM5inj (hM6inj h)))))))
      (by rw [hM6t2]; exact fun h => hd.2.2.1 (hM1inj (hM2inj (hM3inj (hM4inj (hM5inj (hM6inj h)))))))
      (by rw [hM6t2, h6_t0 _ (by decide)]; exact fun h => hd.2.2.2 (hM1inj (hM2inj (hM3inj (hM4inj (hM5inj (hM6inj h)))))))).trans (congrArg s7 (h6_t0 z (by omega)))
  -- Step 8: subdivide `e11` (`44`) with `inYL`.
  have hfr_YL : ∀ v ∈ inYL, ¬ M7.IsNode v := fun v hv hn =>
    ((hM7N v).mp hn).elim (fun h6 => ((hM6N v).mp h6).elim (fun h5 => ((hM5N v).mp h5).elim (fun h4 => ((hM4N v).mp h4).elim
      (fun h3 => ((hM3N v).mp h3).elim (fun h2 => ((hM2N v).mp h2).elim (fun h1 => ((hM1N v).mp h1).elim
        (fun h0 => h1s.2.2 v ((hM0_node v).mp h0) (by simp [hv]))
        (fun hx => h2s.2.2 v hx (by simp [hv]))) (fun hy => h3s.2.2 v hy (by simp [hv])))
      (fun hg => h4s.2.2 v hg (by simp [hv]))) (fun hg => h5s.2.2 v hg (by simp [hv])))
      (fun hl => h6s.2.2 v hl (by simp [hv]))) (fun hr => h7s.2.2 v hr (by simp [hv])))
      (fun hyr => h8s.2.2 v hyr hv)
  obtain ⟨M8, s8, hM8v, hM8χ, hM8N, hM8lab, hM8SF, _, _, _, hM8unt, hM8fwd, hM8bwd, hM8cov⟩ :=
    cc_subStep_exists hM7v (e7 ⟨44, by decide⟩) inYL h8s.2.1 hfr_YL
  let e8 : Fin 48 → Fin M8.F := fun z => s8 (e7 z)
  obtain ⟨h8_out, h8S_out⟩ := hM8unt (e7 ⟨0, by decide⟩) h7S_out (by rw [hM7SF']; decide) (by rw [hM7t2, hM7SF']; decide)
  obtain ⟨h8_ctr, h8S_ctr⟩ := hM8unt (e7 ⟨31, by decide⟩) h7S_ctr (by rw [hM7SF']; decide) (by rw [hM7t2, hM7SF']; decide)
  obtain ⟨h8_RX, h8S_RX⟩ := hM8unt (e7 ⟨32, by decide⟩) h7S_RX (by rw [hM7SF']; decide) (by rw [hM7t2, hM7SF']; decide)
  obtain ⟨h8_GR, h8S_GR⟩ := hM8unt (e7 ⟨36, by decide⟩) h7S_GR (by rw [hM7SF']; decide) (by rw [hM7t2, hM7SF']; decide)
  have h8_RY_pre : M7.faceFlags (e7 ⟨40, by decide⟩) =
      ([e7 ⟨40, by decide⟩] ++ mYR_RY ++ [e7 ⟨24, by decide⟩] ++ ((mG0Y_RY.map s5).map s6).map s7) ++
      [e7 ⟨47, by decide⟩] ++
      ([e7 ⟨11, by decide⟩] ++ (((((mY_RY.map s3).map s4).map s5).map s6).map s7)) := by
    simpa [e7, List.append_assoc] using h7_RY
  have h7_47 : e7 ⟨47, by decide⟩ = M7.t0 (M7.t2 (e7 ⟨44, by decide⟩)) := by
    rw [hM7t2, h7_t0 _ (by decide), cubeBaseMap_t0_t2_checks.2.2.2.2.2.2.2]
  obtain ⟨mYL_RY, h8_RY, hmYL_RY, h8S_RY⟩ := hM8bwd (e7 ⟨40, by decide⟩) _ _ (e7 ⟨47, by decide⟩) h7S_RY h8_RY_pre (Or.inr h7_47)
  have h8_GL_pre : M7.faceFlags (e7 ⟨44, by decide⟩) =
      [] ++ [e7 ⟨44, by decide⟩] ++ ([e7 ⟨28, by decide⟩, e7 ⟨35, by decide⟩] ++ (mXL_GL.map s6).map s7 ++ [e7 ⟨15, by decide⟩]) := by
    rw [h7_GL, h6_GL, h5_GL]; simp [e7, e6, e5, List.append_assoc]
  obtain ⟨mYL_GL, h8_GL, hmYL_GL, h8S_GL⟩ := hM8fwd (e7 ⟨44, by decide⟩) _ _ (e7 ⟨44, by decide⟩) h7S_GL h8_GL_pre (Or.inl rfl)
  -- Label preservation helper along embeddings:
  have hlab8 : ∀ z : Fin 48, M8.lab (e8 z) = M0.lab z := fun z =>
    (hM8lab _).trans ((hM7lab _).trans ((hM6lab _).trans ((hM5lab _).trans
      ((hM4lab _).trans ((hM3lab _).trans ((hM2lab _).trans (hM1lab z)))))))
  have hSF8 : ∀ a b : Fin 48, M8.SameFace (e8 a) (e8 b) ↔ cFCls a = cFCls b := fun a b =>
    (hM8SF _ _).trans (hM7SF' a b)
  have hχ8 : M8.eulerChar = 2 := by
    rw [hM8χ, hM7χ, hM6χ, hM5χ, hM4χ, hM3χ, hM2χ, hM1χ]; exact cubeBaseMap_eulerChar
  have hN8 : ∀ u, M8.IsNode u ↔ u ∈ cList ++ inX ++ inY ++ inG0X ++ inG0Y ++ inXL ++ inXR ++ inYR ++ inYL := fun u => by
    rw [hM8N, hM7N, hM6N, hM5N, hM4N, hM3N, hM2N, hM1N, hM0_node]
    simp only [List.mem_append]
  refine ⟨M8, e8 ⟨0, by decide⟩, e8 ⟨31, by decide⟩, e8 ⟨32, by decide⟩, e8 ⟨36, by decide⟩, e8 ⟨40, by decide⟩, e8 ⟨44, by decide⟩,
    hM8v, hχ8, hN8, h8S_out, h8S_ctr, h8S_RX, h8S_GR, h8S_RY, h8S_GL, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `faceLabs f_out`
    unfold NodeMap.faceLabs
    rw [h8_out, h7_out, h6_out, h5_out, h4_out, h3_out, h2_out]
    simp only [List.map_append, List.map_cons, List.map_nil, List.map_map, Function.comp_def,
      hM8lab, hM7lab, hM6lab, hM5lab, hM4lab, hM3lab, hM2lab, hM1lab]
    rw [hmY_out, hmX_out]
    simp [M0, corners, cList, cVCls, ccArrFin, List.append_assoc, e1, e2, e3, e4, e5, e6, e7, e8,
      hM8lab, hM7lab, hM6lab, hM5lab, hM4lab, hM3lab, hM2lab, hM1lab]
  · -- `faceLabs f_center`
    unfold NodeMap.faceLabs
    rw [h8_ctr, h7_ctr, h6_ctr, h5_ctr, h4_ctr]
    simp only [List.map_append, List.map_cons, List.map_nil, List.map_map, Function.comp_def,
      hM8lab, hM7lab, hM6lab, hM5lab, hM4lab, hM3lab, hM2lab, hM1lab]
    rw [hmG0Y_ctr, hmG0X_ctr]
    simp [M0, corners, cList, cVCls, ccArrFin, List.append_assoc, e1, e2, e3, e4, e5, e6, e7, e8,
      hM8lab, hM7lab, hM6lab, hM5lab, hM4lab, hM3lab, hM2lab, hM1lab]
  · -- `faceLabs f_RecX`
    unfold NodeMap.faceLabs
    rw [h8_RX, h7_RX, h6_RX]
    simp only [List.map_append, List.map_cons, List.map_nil, List.map_map, Function.comp_def,
      hM8lab, hM7lab, hM6lab, hM5lab, hM4lab, hM3lab, hM2lab, hM1lab]
    rw [hmXL_RX, hmG0X_RX, hmXR_RX, hmX_RX]
    simp [M0, corners, cList, cVCls, ccArrFin, List.append_assoc, e1, e2, e3, e4, e5, e6, e7, e8,
      hM8lab, hM7lab, hM6lab, hM5lab, hM4lab, hM3lab, hM2lab, hM1lab]
  · -- `faceLabs f_GapR`
    unfold NodeMap.faceLabs
    rw [h8_GR, h7_GR]
    simp only [List.map_append, List.map_cons, List.map_nil, List.map_map, Function.comp_def,
      hM8lab, hM7lab, hM6lab, hM5lab, hM4lab, hM3lab, hM2lab, hM1lab]
    rw [hmXR_GR, hmYR_GR]
    simp [M0, corners, cList, cVCls, ccArrFin, List.append_assoc, e1, e2, e3, e4, e5, e6, e7, e8,
      hM8lab, hM7lab, hM6lab, hM5lab, hM4lab, hM3lab, hM2lab, hM1lab]
  · -- `faceLabs f_RecY`
    unfold NodeMap.faceLabs
    rw [h8_RY]
    simp only [List.map_append, List.map_cons, List.map_nil, List.map_map, Function.comp_def,
      hM8lab, hM7lab, hM6lab, hM5lab, hM4lab, hM3lab, hM2lab, hM1lab]
    rw [hmYR_RY, hmG0Y_RY, hmYL_RY, hmY_RY]
    simp [M0, corners, cList, cVCls, ccArrFin, List.append_assoc, e1, e2, e3, e4, e5, e6, e7, e8,
      hM8lab, hM7lab, hM6lab, hM5lab, hM4lab, hM3lab, hM2lab, hM1lab]
  · -- `faceLabs f_GapL`
    unfold NodeMap.faceLabs
    rw [h8_GL]
    simp only [List.map_append, List.map_cons, List.map_nil, List.map_map, Function.comp_def,
      hM8lab, hM7lab, hM6lab, hM5lab, hM4lab, hM3lab, hM2lab, hM1lab]
    rw [hmYL_GL, hmXL_GL]
    simp [M0, corners, cList, cVCls, ccArrFin, List.append_assoc, e1, e2, e3, e4, e5, e6, e7, e8,
      hM8lab, hM7lab, hM6lab, hM5lab, hM4lab, hM3lab, hM2lab, hM1lab]
  · refine ⟨by rw [hSF8]; decide, by rw [hSF8]; decide, by rw [hSF8]; decide,
      by rw [hSF8]; decide, by rw [hSF8]; decide, by rw [hSF8]; decide,
      by rw [hSF8]; decide, by rw [hSF8]; decide, by rw [hSF8]; decide,
      by rw [hSF8]; decide, by rw [hSF8]; decide, by rw [hSF8]; decide,
      by rw [hSF8]; decide, by rw [hSF8]; decide, by rw [hSF8]; decide⟩
  · intro z
    obtain ⟨w7, hw7⟩ := hM8cov z
    obtain ⟨w6, hw6⟩ := hM7cov w7
    obtain ⟨w5, hw5⟩ := hM6cov w6
    obtain ⟨w4, hw4⟩ := hM5cov w5
    obtain ⟨w3, hw3⟩ := hM4cov w4
    obtain ⟨w2, hw2⟩ := hM3cov w3
    obtain ⟨w1, hw1⟩ := hM2cov w2
    obtain ⟨w0, hw0⟩ := hM1cov w1
    have hlift : M8.SameFace (e8 w0) z :=
      ((hM8SF _ _).mpr ((hM7SF _ _).mpr ((hM6SF _ _).mpr ((hM5SF _ _).mpr
        ((hM4SF _ _).mpr ((hM3SF _ _).mpr ((hM2SF _ _).mpr hw0))))))).trans
        (((hM8SF _ _).mpr ((hM7SF _ _).mpr ((hM6SF _ _).mpr ((hM5SF _ _).mpr
          ((hM4SF _ _).mpr ((hM3SF _ _).mpr hw1)))))).trans
        (((hM8SF _ _).mpr ((hM7SF _ _).mpr ((hM6SF _ _).mpr ((hM5SF _ _).mpr
          ((hM4SF _ _).mpr hw2))))).trans
        (((hM8SF _ _).mpr ((hM7SF _ _).mpr ((hM6SF _ _).mpr ((hM5SF _ _).mpr hw3)))).trans
        (((hM8SF _ _).mpr ((hM7SF _ _).mpr ((hM6SF _ _).mpr hw4))).trans
        (((hM8SF _ _).mpr ((hM7SF _ _).mpr hw5)).trans
        (((hM8SF _ _).mpr hw6).trans hw7))))))
    have hcases_all : ∀ w : Fin 48, cFCls w = cFCls ⟨0, by decide⟩ ∨ cFCls w = cFCls ⟨31, by decide⟩ ∨
        cFCls w = cFCls ⟨32, by decide⟩ ∨ cFCls w = cFCls ⟨36, by decide⟩ ∨
        cFCls w = cFCls ⟨40, by decide⟩ ∨ cFCls w = cFCls ⟨44, by decide⟩ := by decide
    rcases hcases_all w0 with h | h | h | h | h | h
    · exact Or.inl (((hSF8 _ _).mpr h.symm).trans hlift)
    · exact Or.inr (Or.inl (((hSF8 _ _).mpr h.symm).trans hlift))
    · exact Or.inr (Or.inr (Or.inl (((hSF8 _ _).mpr h.symm).trans hlift)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (((hSF8 _ _).mpr h.symm).trans hlift))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (((hSF8 _ _).mpr h.symm).trans hlift)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (((hSF8 _ _).mpr h.symm).trans hlift)))))

end CubeSkeleton

/-! ## 3. Face reversal (`t1`), rotation, and pasting helpers -/

section FaceRevPaste

/-- Rotating a simple face `f` by `shift` preserves `IsSimpleFace`. -/
public lemma isSimpleFace_rotate_cc {M : NodeMap} (hM : M.IsValid) {f : Fin M.F}
    (hS : M.IsSimpleFace f) (shift : ℕ) : M.IsSimpleFace (M.faceStep^[shift] f) := by
  have hsf : M.SameFace f (M.faceStep^[shift] f) := M.toMap.sameFace_faceStep_iterate f shift
  have hfl : M.faceLength (M.faceStep^[shift] f) = M.faceLength f := hM.1.faceLength_eq_of_sameFace hsf
  have hpos : 0 < M.faceLength f := hM.1.faceLength_pos f
  refine ⟨fun z hzf hzt2 => hS.1 z (hsf.trans hzf) (hsf.trans hzt2), fun i j hij => ?_⟩
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
      ← M.toMap.faceStep_iterate_mod_faceLength f (i.1 + shift),
      ← M.toMap.faceStep_iterate_mod_faceLength f (j.1 + shift)] at hij
  have hmv := congrArg Fin.val (hS.2 ⟨(i.1 + shift) % M.faceLength f, Nat.mod_lt _ hpos⟩
    ⟨(j.1 + shift) % M.faceLength f, Nat.mod_lt _ hpos⟩ hij)
  have hi : i.1 < M.faceLength f := hfl ▸ i.2
  have hj : j.1 < M.faceLength f := hfl ▸ j.2
  have hcancel : ∀ a b c L : ℕ, a < L → b < L → (a + c) % L = (b + c) % L → a = b := by
    intro a b c L ha hb h
    have h1 : ∀ x < L, ((x + c) % L + (L - c % L)) % L = x := fun x hx => by
      rw [Nat.mod_add_mod, show x + c + (L - c % L) = x + (c + (L - c % L)) by omega]
      have hdiv : c + (L - c % L) = (c / L + 1) * L := by
        have := Nat.div_add_mod c L; have := Nat.mod_lt c (by omega : 0 < L)
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (c / L) L]; omega
      rw [hdiv, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]
    rw [← h1 a ha, h, h1 b hb]
  exact Fin.ext (hcancel i.1 j.1 shift (M.faceLength f) hi hj hmv)

/-- Stepping around a face starting at `M.t1 f` visits the exact reversed sequence of corners. -/
private lemma faceStep_t1_iterate {M : Map} (hM : M.IsClosed) (f : Fin M.F) (k : ℕ) :
    M.faceStep^[k] (M.t1 f) = M.t1 (M.faceStep^[(M.faceLength f - k % M.faceLength f) % M.faceLength f] f) := by
  set L := M.faceLength f
  have hLpos : 0 < L := hM.faceLength_pos f
  have hstep1 : ∀ w : Fin M.F, M.faceStep (M.t1 (M.faceStep w)) = M.t1 w := fun w => by
    unfold Map.faceStep; rw [hM.t1_t1, hM.t0_t0]
  induction k with
  | zero => simp [Nat.mod_self]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    set a := (L - k % L) % L
    set b := (L - (k + 1) % L) % L
    have hab : (b + 1) % L = a := by
      dsimp only [a, b]
      have hk_lt : k % L < L := Nat.mod_lt k hLpos
      by_cases hk1 : k % L + 1 < L
      · have hmod1 : (k + 1) % L = k % L + 1 := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < L)]
          exact Nat.mod_eq_of_lt hk1
        rw [hmod1, Nat.mod_eq_of_lt (by omega : L - (k % L + 1) < L)]
        by_cases hk0 : k % L = 0
        · rw [hk0]; simp only [Nat.zero_add, Nat.sub_zero, Nat.mod_self]
          rw [show L - 1 + 1 = L by omega, Nat.mod_self]
        · rw [Nat.mod_eq_of_lt (by omega : L - k % L < L), show L - (k % L + 1) + 1 = L - k % L by omega,
              Nat.mod_eq_of_lt (by omega)]
      · have hkeq : k % L + 1 = L := by omega
        have hmod1 : (k + 1) % L = 0 := by
          by_cases hL1 : L = 1
          · rw [hL1, Nat.mod_one]
          · rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < L), hkeq, Nat.mod_self]
        rw [hmod1, Nat.sub_zero, Nat.mod_self, Nat.zero_add]
        have ha1 : L - k % L = 1 := by omega
        rw [ha1]
    have hfa : M.faceStep^[a] f = M.faceStep (M.faceStep^[b] f) := by
      rw [← Function.iterate_succ_apply' M.faceStep b f, ← M.faceStep_iterate_mod_faceLength f (b + 1), hab]
    rw [hfa, hstep1]

/-- Switching a simple face `f` to `M.t1 f` preserves `IsSimpleFace` and the face length, and
reverses its `faceLabs`: the new list is `(M.faceLabs f).reverse.rotate (L - 1)`, where `L` is the
face length. -/
public lemma isSimpleFace_t1_and_faceLabs {M : NodeMap} (hM : M.IsValid) {f : Fin M.F}
    (hS : M.IsSimpleFace f) :
    M.IsSimpleFace (M.t1 f) ∧
    M.faceLength (M.t1 f) = M.faceLength f ∧
    M.faceLabs (M.t1 f) = ((M.faceLabs f).reverse).rotate (M.faceLength f - 1) := by
  set L := M.faceLength f
  have hLpos : 0 < L := hM.1.faceLength_pos f
  have hsf : M.SameFace f (M.t1 f) := M.toMap.sameFace_t1 f
  have hfl : M.faceLength (M.t1 f) = L := hM.1.faceLength_eq_of_sameFace hsf
  have hSimp : M.IsSimpleFace (M.t1 f) := by
    refine ⟨fun z h1 h2 => hS.1 z (hsf.trans h1) (hsf.trans h2), fun i j hij => ?_⟩
    rw [faceStep_t1_iterate hM.1 f i.1, faceStep_t1_iterate hM.1 f j.1] at hij
    have hsv : M.SameVertex (M.faceStep^[(L - i.1 % L) % L] f) (M.faceStep^[(L - j.1 % L) % L] f) :=
      ((M.toMap.sameVertex_t1 _).trans hij).trans (M.toMap.sameVertex_t1 _).symm
    have heq : (L - i.1 % L) % L = (L - j.1 % L) % L :=
      congrArg Fin.val (hS.2 ⟨(L - i.1 % L) % L, Nat.mod_lt _ hLpos⟩
        ⟨(L - j.1 % L) % L, Nat.mod_lt _ hLpos⟩ hsv)
    have hi : i.1 < L := hfl ▸ i.2; have hj : j.1 < L := hfl ▸ j.2
    rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at heq
    by_cases hi0 : i.1 = 0 <;> by_cases hj0 : j.1 = 0
    · exact Fin.ext (hi0.trans hj0.symm)
    · rw [hi0, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at heq; omega
    · rw [hj0, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at heq; omega
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq; exact Fin.ext (by omega)
  refine ⟨hSimp, hfl, ?_⟩
  apply List.ext_getElem (by simp only [NodeMap.faceLabs, Map.faceFlags, List.length_map, List.length_ofFn, List.length_rotate, List.length_reverse, hfl, L])
  intro k hk1 _
  have hk : k < L := by simpa [NodeMap.faceLabs, Map.faceFlags, hfl] using hk1
  simp only [NodeMap.faceLabs, Map.faceFlags, List.getElem_map, List.getElem_ofFn, List.getElem_rotate,
    List.getElem_reverse, List.length_reverse, List.length_map, List.length_ofFn]
  rw [faceStep_t1_iterate hM.1 f k, (hM.2.1 _).1]
  congr 2
  rw [Nat.mod_eq_of_lt hk]
  by_cases hk0 : k = 0
  · subst hk0; rw [Nat.sub_zero, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega : L - 1 < L)]; omega
  · rw [Nat.mod_eq_of_lt (by omega : L - k < L)]
    have h1 : k + (L - 1) = (k - 1) + L := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega

end FaceRevPaste

/-! ## 4. Splitting a simple face into `k` ladder faces via `Map.addEdge` -/

section AddLadderRungs

/-- Lift `Map.addEdge` to `NodeMap`: old flags keep their labels; `newFlag0, newFlag2` sit at `x`'s
vertex and get `M.lab x`, while `newFlag1, newFlag3` sit at `y`'s vertex and get `M.lab y`. -/
private abbrev addChordNodeMap (M : NodeMap) (x y : Fin M.F) : NodeMap where
  toMap := M.toMap.addEdge x y
  lab z :=
    if h : z.1 < M.F then M.lab ⟨z.1, h⟩
    else if z.1 = M.F ∨ z.1 = M.F + 2 then M.lab x
    else M.lab y

private lemma addChordNodeMap_newVertex {M : Map} (hM : M.IsClosed) {x y : Fin M.F}
    (hxy : M.SameFaceOrbit x y) (hne : x ≠ y) :
    (M.addEdge x y).SameVertex M.newFlag0 (M.oldFlag x) ∧
    (M.addEdge x y).SameVertex M.newFlag2 (M.oldFlag x) ∧
    (M.addEdge x y).SameVertex M.newFlag1 (M.oldFlag y) ∧
    (M.addEdge x y).SameVertex M.newFlag3 (M.oldFlag y) := by
  have h0 : (M.addEdge x y).SameVertex M.newFlag0 (M.oldFlag x) := by
    have h := (M.addEdge x y).sameVertex_t1 M.newFlag0
    rwa [Map.addEdge_t1_new0 M x y] at h
  have h2 : (M.addEdge x y).SameVertex M.newFlag2 (M.oldFlag x) := by
    have h := (M.addEdge x y).sameVertex_t2 M.newFlag2
    rw [show (M.addEdge x y).t2 M.newFlag2 = M.newFlag0 from M.extT2_new2] at h
    exact h.trans h0
  have h3 : (M.addEdge x y).SameVertex M.newFlag3 (M.oldFlag y) := by
    have h := (M.addEdge x y).sameVertex_t1 M.newFlag3
    rwa [Map.addEdge_t1_new3 M x y] at h
  have h1 : (M.addEdge x y).SameVertex M.newFlag1 (M.oldFlag y) := by
    have h := (M.addEdge x y).sameVertex_t2 M.newFlag1
    rw [show (M.addEdge x y).t2 M.newFlag1 = M.newFlag3 from M.extT2_new1] at h
    exact h.trans h3
  exact ⟨h0, h2, h1, h3⟩

private lemma addChordNodeMap_isValid {M : NodeMap} (hM : M.IsValid) {x y : Fin M.F}
    (hxy : M.SameFaceOrbit x y) (hne : x ≠ y) :
    (addChordNodeMap M x y).IsValid := by
  let M' := addChordNodeMap M x y
  have hcl := Map.addEdge_isClosed hM.1 hxy hne
  have hnv := addChordNodeMap_newVertex hM.1 hxy hne
  have hlab_old : ∀ u : Fin M.F, M'.lab (M.toMap.oldFlag u) = M.lab u := fun u => by
    simp [M', addChordNodeMap, Map.oldFlag, u.2]
  have hlab_new : M'.lab M.toMap.newFlag0 = M.lab x ∧ M'.lab M.toMap.newFlag2 = M.lab x ∧
      M'.lab M.toMap.newFlag1 = M.lab y ∧ M'.lab M.toMap.newFlag3 = M.lab y := by
    refine ⟨by simp [M', addChordNodeMap, Map.newFlag0], by simp [M', addChordNodeMap, Map.newFlag2],
      by simp [M', addChordNodeMap, Map.newFlag1], by simp [M', addChordNodeMap, Map.newFlag3]⟩
  have hto_old : ∀ z : Fin M'.F, ∃ u : Fin M.F, M'.SameVertex z (M.toMap.oldFlag u) ∧ M'.lab z = M.lab u := by
    intro z
    rcases M.toMap.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
    · exact ⟨u, M'.toMap.sameVertex_refl _, hlab_old u⟩
    · exact ⟨x, hnv.1, hlab_new.1⟩
    · exact ⟨y, hnv.2.2.1, hlab_new.2.2.1⟩
    · exact ⟨x, hnv.2.1, hlab_new.2.1⟩
    · exact ⟨y, hnv.2.2.2, hlab_new.2.2.2⟩
  have hlab_v : ∀ a b : Fin M'.F, M'.SameVertex a b → M'.lab a = M'.lab b := by
    intro a b hab
    obtain ⟨ua, hua, hla⟩ := hto_old a
    obtain ⟨ub, hub, hlb⟩ := hto_old b
    have hvu : M.SameVertex ua ub :=
      (Map.sameVertex_addEdge_old_iff hM.1 hxy hne).mp (hua.symm.trans (hab.trans hub))
    rw [hla, hlb]
    have hgen : ∀ p q : Fin M.F, Relation.EqvGen M.vStep p q → M.lab p = M.lab q := by
      intro p q h; induction h with
      | refl _ => rfl | symm _ _ _ ih => exact ih.symm | trans _ _ _ _ _ i1 i2 => exact i1.trans i2
      | rel _ _ hr => rcases hr with rfl | rfl; exact (hM.2.1 _).1.symm; exact (hM.2.1 _).2.symm
    exact hgen ua ub (Map.sameVertex_iff_eqvGen.mp hvu)
  refine ⟨hcl, fun z => ⟨hlab_v _ _ (M'.toMap.sameVertex_t1 z).symm, hlab_v _ _ (M'.toMap.sameVertex_t2 z).symm⟩,
    fun a b v ha hb => ?_⟩
  obtain ⟨ua, hua, hla⟩ := hto_old a
  obtain ⟨ub, hub, hlb⟩ := hto_old b
  exact hua.trans (((Map.sameVertex_addEdge_old_iff hM.1 hxy hne).mpr
    (hM.2.2 ua ub v (hla ▸ ha) (hlb ▸ hb))).trans hub.symm)

private lemma addEdge_sameFace_untouched_iff {M : Map} (hM : M.IsClosed) {x y : Fin M.F}
    (hxy : M.SameFaceOrbit x y) (hne : x ≠ y) {a b : Fin M.F}
    (ha : ¬ M.SameFace x a) :
    (M.addEdge x y).SameFace (M.oldFlag a) (M.oldFlag b) ↔ M.SameFace a b := by
  classical
  let M' := M.addEdge x y
  have hsfxy : M.SameFace x y := by obtain ⟨k, rfl⟩ := hxy; exact M.sameFace_faceStep_iterate x k
  constructor
  · intro h
    let cls : Fin M'.F → Option (Quot M.fStep) := fun z =>
      if hz : z.1 < M.F then if M.SameFace x ⟨z.1, hz⟩ then none else some (Quot.mk M.fStep ⟨z.1, hz⟩)
      else none
    have hinv : ∀ u v, M'.fStep u v → cls u = cls v := by
      intro u v huv; rcases huv with rfl | rfl
      · rcases M.cases_add4 u with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
        · rw [show M'.t0 (M.oldFlag w) = M.oldFlag (M.t0 w) from M.extT0_old w]
          have hiff : M.SameFace x w ↔ M.SameFace x (M.t0 w) :=
            ⟨fun h => h.trans (M.sameFace_t0 w), fun h => h.trans (M.sameFace_t0 w).symm⟩
          by_cases hw : M.SameFace x w
          · simp [cls, Map.oldFlag, w.2, (M.t0 w).2, hw, hiff.mp hw]
          · simp [cls, Map.oldFlag, w.2, (M.t0 w).2, hw, mt hiff.mpr hw]; exact M.sameFace_t0 w
        · rw [show M'.t0 M.newFlag0 = M.newFlag1 from M.extT0_new0]; simp [cls, Map.newFlag0, Map.newFlag1]
        · rw [show M'.t0 M.newFlag1 = M.newFlag0 from M.extT0_new1]; simp [cls, Map.newFlag0, Map.newFlag1]
        · rw [show M'.t0 M.newFlag2 = M.newFlag3 from M.extT0_new2]; simp [cls, Map.newFlag2, Map.newFlag3]
        · rw [show M'.t0 M.newFlag3 = M.newFlag2 from M.extT0_new3]; simp [cls, Map.newFlag2, Map.newFlag3]
      · rcases M.cases_add4 u with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
        · by_cases h1 : w = x
          · subst h1; simp [cls, M', Map.addEdge, Map.oldFlag, w.2, Map.newFlag0, M.sameFace_refl]
          · by_cases h2 : w = M.t1 x
            · subst h2; simp [cls, M', Map.addEdge, Map.oldFlag, (M.t1 x).2, hM.t1_ne x, Map.newFlag2, M.sameFace_t1]
            · by_cases h3 : w = y
              · subst w
                have hne' : y ≠ x := hne.symm
                have hnt1 : y ≠ M.t1 x := fun heq => hM.not_sameFaceOrbit_t1 x (heq ▸ hxy)
                rw [show M'.t1 (M.oldFlag y) = M.newFlag3 by simp [M', Map.addEdge, Map.oldFlag, y.2, hne', hnt1]]
                simp [cls, Map.oldFlag, y.2, Map.newFlag3, hsfxy]
              · by_cases h4 : w = M.t1 y
                · subst w
                  have ht1y_ne_x : M.t1 y ≠ x := fun heq => hM.not_sameFaceOrbit_t1 y (heq.symm ▸ hM.sameFaceOrbit_symm hxy)
                  have ht1y_ne_t1x : M.t1 y ≠ M.t1 x := fun heq => hne (hM.t1_injective heq.symm)
                  have ht1y_ne_y : M.t1 y ≠ y := hM.t1_ne y
                  rw [show M'.t1 (M.oldFlag (M.t1 y)) = M.newFlag1 by
                    simp [M', Map.addEdge, Map.oldFlag, (M.t1 y).2, ht1y_ne_x, ht1y_ne_t1x, ht1y_ne_y]]
                  have hsfxy1 : M.SameFace x (M.t1 y) := hsfxy.trans (M.sameFace_t1 y)
                  simp [cls, Map.oldFlag, (M.t1 y).2, Map.newFlag1, hsfxy1]
                · have ht1 : M'.t1 (M.oldFlag w) = M.oldFlag (M.t1 w) := by
                    simp [M', Map.addEdge, Map.oldFlag, w.2, h1, h2, h3, h4]
                  rw [ht1]
                  have hiff : M.SameFace x w ↔ M.SameFace x (M.t1 w) :=
                    ⟨fun h => h.trans (M.sameFace_t1 w), fun h => h.trans (M.sameFace_t1 w).symm⟩
                  by_cases hw : M.SameFace x w
                  · simp [cls, Map.oldFlag, w.2, (M.t1 w).2, hw, hiff.mp hw]
                  · simp [cls, Map.oldFlag, w.2, (M.t1 w).2, hw, mt hiff.mpr hw]; exact M.sameFace_t1 w
        · rw [Map.addEdge_t1_new0]; simp [cls, Map.newFlag0, Map.oldFlag, x.2, M.sameFace_refl]
        · have hsfxy1 : M.SameFace x (M.t1 y) := hsfxy.trans (M.sameFace_t1 y)
          rw [Map.addEdge_t1_new1]; simp [cls, Map.newFlag1, Map.oldFlag, (M.t1 y).2, hsfxy1]
        · rw [Map.addEdge_t1_new2]; simp [cls, Map.newFlag2, Map.oldFlag, (M.t1 x).2, M.sameFace_t1]
        · rw [Map.addEdge_t1_new3]; simp [cls, Map.newFlag3, Map.oldFlag, y.2, hsfxy]
    have hgen : ∀ u v, Relation.EqvGen M'.fStep u v → cls u = cls v := fun u v he => by
      induction he with
      | refl _ => rfl | symm _ _ _ ih => exact ih.symm | trans _ _ _ _ _ i1 i2 => exact i1.trans i2
      | rel _ _ hr => exact hinv _ _ hr
    have heq := hgen _ _ (Map.sameFace_iff_eqvGen.mp h)
    simp only [cls, Map.oldFlag, a.2, b.2, ↓reduceDIte] at heq
    rw [if_neg ha] at heq
    by_cases hb : M.SameFace x b
    · rw [if_pos hb] at heq; exact absurd heq (by simp)
    · rw [if_neg hb] at heq; exact Option.some.inj heq
  · intro hab
    have hgen : ∀ u v : Fin M.F, Relation.EqvGen M.fStep u v → ¬ M.SameFace x u →
        M'.SameFace (M.oldFlag u) (M.oldFlag v) := by
      intro u v h
      induction h with
      | refl _ => intro _; exact M'.sameFace_refl _
      | symm p q hpq ih =>
        intro hnq
        have hnp : ¬ M.SameFace x p := fun hp => hnq (hp.trans (Map.sameFace_iff_eqvGen.mpr hpq))
        exact (ih hnp).symm
      | trans p q r hpq _ i1 i2 =>
        intro hnp
        have hnq : ¬ M.SameFace x q := fun hq => hnp (hq.trans (Map.sameFace_iff_eqvGen.mpr hpq).symm)
        exact (i1 hnp).trans (i2 hnq)
      | rel p q hr =>
        intro hnp
        rcases hr with rfl | rfl
        · rw [← M.extT0_old p]; exact M'.sameFace_t0 _
        · have h1 : p ≠ x := fun h => hnp (h ▸ M.sameFace_refl x)
          have h2 : p ≠ M.t1 x := fun h => hnp (h ▸ M.sameFace_t1 x)
          have h3 : p ≠ y := fun h => hnp (h ▸ hsfxy)
          have h4 : p ≠ M.t1 y := fun h => hnp (h ▸ (hsfxy.trans (M.sameFace_t1 y)))
          have ht1 : M'.t1 (M.oldFlag p) = M.oldFlag (M.t1 p) := by
            simp [M', Map.addEdge, Map.oldFlag, p.2, h1, h2, h3, h4]
          rw [← ht1]; exact M'.sameFace_t1 _
    exact hgen a b (Map.sameFace_iff_eqvGen.mp hab) ha

/-- Single chord split of a simple face `r` at corners `p < q` (`0 ≤ p < q < M.faceLength r`):
splits `r` into two simple faces `r_in = oldFlag (faceStep^[p] r)` (carrying corners `p..q`) and
`r_out = oldFlag (faceStep^[q] r)` (carrying corners `q..L-1, 0..p`, hence containing both `a` and `b`),
leaving every other face completely untouched. -/
private lemma addChord_split_simpleFace {M : NodeMap} (hM : M.IsValid) {r : Fin M.F}
    (hSr : M.IsSimpleFace r) {p q : ℕ} (hpq : p < q) (hq : q < M.faceLength r) :
    let x := M.faceStep^[p] r
    let y := M.faceStep^[q] r
    let M' := addChordNodeMap M x y
    let emb := M.toMap.oldFlag
    M'.IsValid ∧ M'.eulerChar = M.eulerChar ∧ (∀ u, M'.IsNode u ↔ M.IsNode u) ∧
    (∀ f, ¬ M.SameFace r f →
      ¬ M'.SameFace (emb x) (emb f) ∧ ¬ M'.SameFace (emb y) (emb f) ∧
      (∀ g, M'.SameFace (emb f) (emb g) ↔ M.SameFace f g) ∧
      M'.faceLabs (emb f) = M.faceLabs f ∧
      (M.IsSimpleFace f → M'.IsSimpleFace (emb f)) ∧
      (∀ ps, M.AppearsAround f ps → M'.AppearsAround (emb f) ps)) ∧
    ¬ M'.SameFace (emb x) (emb y) ∧
    M'.IsSimpleFace (emb x) ∧ M'.IsSimpleFace (emb y) ∧
    M'.faceLength (emb x) = q - p + 1 ∧
    (∀ j : Fin (q - p + 1), M'.lab (M'.faceStep^[j.1] (emb x)) = M.lab (M.faceStep^[p + j.1] r)) ∧
    (∀ a b, M.lab x = some a → M.lab y = some b → M'.AppearsAround (emb y) [a, b]) := by
  intro x y M' emb
  set L := M.faceLength r
  have hLpos : 0 < L := hM.1.faceLength_pos r
  have hsf_rx : M.SameFace r x := M.toMap.sameFace_faceStep_iterate r p
  have hfl_x : M.faceLength x = L := hM.1.faceLength_eq_of_sameFace hsf_rx
  have hky : M.faceStep^[q - p] x = y := by
    dsimp only [x, y]; rw [← Function.iterate_add_apply, show q - p + p = q by omega]
  have hxy : M.SameFaceOrbit x y := ⟨q - p, hky⟩
  have hne : x ≠ y := fun h => by
    have := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (by omega : p < L) hq).mp h; omega
  have hM'v := addChordNodeMap_isValid hM hxy hne
  have hM'χ : M'.eulerChar = M.eulerChar := Map.eulerChar_addEdge hM.1 hxy hne
  have hnv := addChordNodeMap_newVertex hM.1 hxy hne
  have hlab_old : ∀ u : Fin M.F, M'.lab (emb u) = M.lab u := fun u => by simp [M', emb, Map.oldFlag, u.2]
  have hN' : ∀ u, M'.IsNode u ↔ M.IsNode u := fun u => by
    constructor
    · rintro ⟨z, hz⟩
      rcases M.toMap.cases_add4 z with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
      · exact ⟨w, (hlab_old w).symm.trans hz⟩
      · exact ⟨x, by simpa [M', addChordNodeMap, Map.newFlag0] using hz⟩
      · exact ⟨y, by simpa [M', addChordNodeMap, Map.newFlag1] using hz⟩
      · exact ⟨x, by simpa [M', addChordNodeMap, Map.newFlag2] using hz⟩
      · exact ⟨y, by simpa [M', addChordNodeMap, Map.newFlag3] using hz⟩
    · rintro ⟨w, hw⟩; exact ⟨emb w, (hlab_old w).trans hw⟩
  obtain ⟨hpref1, hk_step, _, hpref2, hLk_step, _⟩ :=
    Map.addEdge_faceStep_prefix hM.1 hxy hne (by rw [hfl_x]; omega) hky
  obtain ⟨hfl1, hfl2⟩ := Map.faceLength_addEdge hM.1 hxy hne (by rw [hfl_x]; omega) hky
  have hnot_sf := (Map.card_fStep_addEdge hM.1 hxy hne).2
  -- Untouched face properties:
  have hunt : ∀ f, ¬ M.SameFace r f →
      ¬ M'.SameFace (emb x) (emb f) ∧ ¬ M'.SameFace (emb y) (emb f) ∧
      (∀ g, M'.SameFace (emb f) (emb g) ↔ M.SameFace f g) ∧
      M'.faceLabs (emb f) = M.faceLabs f ∧
      (M.IsSimpleFace f → M'.IsSimpleFace (emb f)) ∧
      (∀ ps, M.AppearsAround f ps → M'.AppearsAround (emb f) ps) := by
    intro f hf
    have hxf : ¬ M.SameFace x f := fun h => hf (hsf_rx.trans h)
    have hsf_iff : ∀ g, M'.SameFace (emb f) (emb g) ↔ M.SameFace f g := fun g =>
      addEdge_sameFace_untouched_iff hM.1 hxy hne hxf
    have hiter_f : ∀ (u : Fin M.F) (hu : ¬ M.SameFace x u) (n : ℕ),
        M'.faceStep^[n] (emb u) = emb (M.faceStep^[n] u) := by
      intro u hu n; induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
        exact Map.addEdge_faceStep_untouched hM.1 hxy (fun h => hu (h.trans (M.toMap.sameFace_faceStep_iterate u n).symm))
    have hsf_xy : M.SameFace x y := hky ▸ M.toMap.sameFace_faceStep_iterate x (q - p)
    have hsf_n0 : M'.SameFace M.toMap.newFlag0 (emb x) := by
      have h := M'.toMap.sameFace_t1 M.toMap.newFlag0
      rwa [show M'.t1 M.toMap.newFlag0 = emb x from Map.addEdge_t1_new0 M.toMap x y] at h
    have hsf_n1 : M'.SameFace M.toMap.newFlag1 (emb (M.t1 y)) := by
      have h := M'.toMap.sameFace_t1 M.toMap.newFlag1
      rwa [show M'.t1 M.toMap.newFlag1 = emb (M.t1 y) from Map.addEdge_t1_new1 M.toMap x y] at h
    have hsf_n2 : M'.SameFace M.toMap.newFlag2 (emb (M.t1 x)) := by
      have h := M'.toMap.sameFace_t1 M.toMap.newFlag2
      rwa [show M'.t1 M.toMap.newFlag2 = emb (M.t1 x) from Map.addEdge_t1_new2 M.toMap x y] at h
    have hsf_n3 : M'.SameFace M.toMap.newFlag3 (emb y) := by
      have h := M'.toMap.sameFace_t1 M.toMap.newFlag3
      rwa [show M'.t1 M.toMap.newFlag3 = emb y from Map.addEdge_t1_new3 M.toMap x y] at h
    have hfl_f : M'.faceLength (emb f) = M.faceLength f := Map.addEdge_faceLength_untouched hM.1 hxy hxf
    refine ⟨fun h => hxf ((hsf_iff x).mp h.symm).symm,
      fun h => hxf (hsf_xy.trans ((hsf_iff y).mp h.symm).symm),
      hsf_iff, ?_, fun hSf => ?_, fun ps ⟨r0, hsf0, pos, hsm, hlt, hlab0⟩ => ?_⟩
    · apply List.ext_getElem (by simp [NodeMap.faceLabs, Map.faceFlags, hfl_f])
      intro k hk1 _; simp [NodeMap.faceLabs, Map.faceFlags, hiter_f f hxf k, hlab_old]
    · refine ⟨fun z hz1 hz2 => ?_, fun i j hij => ?_⟩
      · rcases M.toMap.cases_add4 z with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
        · rw [show M'.t2 (emb w) = emb (M.t2 w) from M.toMap.extT2_old w] at hz2
          exact hSf.1 w ((hsf_iff w).mp hz1) ((hsf_iff (M.t2 w)).mp hz2)
        · exact hxf ((hsf_iff x).mp (hz1.trans hsf_n0)).symm
        · exact hxf (hsf_xy.trans ((M.toMap.sameFace_t1 y).trans ((hsf_iff (M.t1 y)).mp (hz1.trans hsf_n1)).symm))
        · exact hxf ((M.toMap.sameFace_t1 x).trans ((hsf_iff (M.t1 x)).mp (hz1.trans hsf_n2)).symm)
        · exact hxf (hsf_xy.trans ((hsf_iff y).mp (hz1.trans hsf_n3)).symm)
      · rw [hiter_f f hxf i.1, hiter_f f hxf j.1] at hij
        have := hSf.2 ⟨i.1, hfl_f ▸ i.2⟩ ⟨j.1, hfl_f ▸ j.2⟩ ((Map.sameVertex_addEdge_old_iff hM.1 hxy hne).mp hij)
        exact Fin.ext (Fin.mk.inj this)
    · have hr0 : ¬ M.SameFace x r0 := fun h => hxf (h.trans hsf0.symm)
      refine ⟨emb r0, (hsf_iff r0).mpr hsf0, pos, hsm,
        fun i => (Map.addEdge_faceLength_untouched hM.1 hxy hr0).symm ▸ hlt i,
        fun i => by rw [hiter_f r0 hr0 (pos i), hlab_old, hlab0 i]⟩
  -- Helper: every flag in `emb x` or `emb y` face has `t2` in the OTHER half or outside `r` (`IsSimpleFace`).
  have hnew_f : M'.SameFace (emb x) M.toMap.newFlag0 ∧ M'.SameFace (emb x) M.toMap.newFlag1 ∧
      M'.SameFace (emb y) M.toMap.newFlag2 ∧ M'.SameFace (emb y) M.toMap.newFlag3 :=
    ⟨by have h := (M'.toMap.sameFace_t1 M.toMap.newFlag0).symm
        rwa [show M'.t1 M.toMap.newFlag0 = emb x from Map.addEdge_t1_new0 M.toMap x y] at h,
     hk_step ▸ M'.toMap.sameFace_faceStep_iterate (emb x) (q - p),
     hLk_step ▸ M'.toMap.sameFace_faceStep_iterate (emb y) (M.faceLength x - (q - p)),
     by have h := (M'.toMap.sameFace_t1 M.toMap.newFlag3).symm
        rwa [show M'.t1 M.toMap.newFlag3 = emb y from Map.addEdge_t1_new3 M.toMap x y] at h⟩
  have hold_in_r : ∀ w : Fin M.F, M'.SameFace (emb x) (emb w) ∨ M'.SameFace (emb y) (emb w) → M.SameFace r w := by
    intro w hw; by_contra hnw
    rcases hw with h | h
    · exact (hunt w hnw).1 h
    · exact (hunt w hnw).2.1 h
  have hSx : M'.IsSimpleFace (emb x) := by
    refine ⟨fun z hz1 hz2 => ?_, fun i j hij => ?_⟩
    · rcases M.toMap.cases_add4 z with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
      · rw [show M'.t2 (emb w) = emb (M.t2 w) from M.toMap.extT2_old w] at hz2
        exact hSr.1 w (hold_in_r w (Or.inl hz1)) (hold_in_r (M.t2 w) (Or.inl hz2))
      · rw [show M'.t2 M.toMap.newFlag0 = M.toMap.newFlag2 from M.toMap.extT2_new0] at hz2
        exact hnot_sf (hz2.trans hnew_f.2.2.1.symm)
      · rw [show M'.t2 M.toMap.newFlag1 = M.toMap.newFlag3 from M.toMap.extT2_new1] at hz2
        exact hnot_sf (hz2.trans hnew_f.2.2.2.symm)
      · exact hnot_sf (hz1.trans hnew_f.2.2.1.symm)
      · exact hnot_sf (hz1.trans hnew_f.2.2.2.symm)
    · have hflt1 : M'.faceLength (emb x) = q - p + 1 := hfl1
      have hget_v : ∀ a : Fin (M'.faceLength (emb x)),
          M'.SameVertex (M'.faceStep^[a.1] (emb x)) (emb (M.faceStep^[p + a.1] r)) := fun a => by
        have ha : a.1 ≤ q - p := by have := a.2; omega
        by_cases hlt : a.1 < q - p
        · rw [hpref1 a.1 (by omega)]; dsimp only [x]; rw [← Function.iterate_add_apply, Nat.add_comm]; exact M'.toMap.sameVertex_refl _
        · have heq : a.1 = q - p := by omega
          rw [heq, hk_step, show p + (q - p) = q by omega]; exact hnv.2.2.1
      have hsv := (Map.sameVertex_addEdge_old_iff hM.1 hxy hne).mp
        ((hget_v i).symm.trans (hij.trans (hget_v j)))
      have heq := congrArg Fin.val (hSr.2 ⟨p + i.1, by have := i.2; omega⟩
        ⟨p + j.1, by have := j.2; omega⟩ hsv)
      exact Fin.ext (by dsimp only at heq; omega)
  have hSy : M'.IsSimpleFace (emb y) := by
    refine ⟨fun z hz1 hz2 => ?_, fun i j hij => ?_⟩
    · rcases M.toMap.cases_add4 z with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
      · rw [show M'.t2 (emb w) = emb (M.t2 w) from M.toMap.extT2_old w] at hz2
        exact hSr.1 w (hold_in_r w (Or.inr hz1)) (hold_in_r (M.t2 w) (Or.inr hz2))
      · exact hnot_sf (hnew_f.1.trans hz1.symm)
      · exact hnot_sf (hnew_f.2.1.trans hz1.symm)
      · rw [show M'.t2 M.toMap.newFlag2 = M.toMap.newFlag0 from M.toMap.extT2_new2] at hz2
        exact hnot_sf (hnew_f.1.trans hz2.symm)
      · rw [show M'.t2 M.toMap.newFlag3 = M.toMap.newFlag1 from M.toMap.extT2_new3] at hz2
        exact hnot_sf (hnew_f.2.1.trans hz2.symm)
    · have hflt : M'.faceLength (emb y) = L - (q - p) + 1 := by rw [← hfl_x]; exact hfl2
      have hget_v : ∀ a : Fin (M'.faceLength (emb y)),
          M'.SameVertex (M'.faceStep^[a.1] (emb y)) (emb (M.faceStep^[(q + a.1) % L] r)) := fun a => by
        have ha : a.1 ≤ L - (q - p) := by have := a.2; omega
        by_cases hlt : a.1 < L - (q - p)
        · rw [hpref2 a.1 (by rw [hfl_x]; omega)]; dsimp only [x]
          rw [← Function.iterate_add_apply, show q - p + a.1 + p = q + a.1 by omega, M.toMap.faceStep_iterate_mod_faceLength]
          exact M'.toMap.sameVertex_refl _
        · have heq : a.1 = L - (q - p) := by omega
          rw [heq, show M'.faceStep^[L - (q - p)] (emb y) = M.toMap.newFlag2 from by rw [← hfl_x]; exact hLk_step]
          have hmod : (q + (L - (q - p))) % L = p := by
            rw [show q + (L - (q - p)) = p + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hmod]; exact hnv.2.1
      have hsv := (Map.sameVertex_addEdge_old_iff hM.1 hxy hne).mp
        ((hget_v i).symm.trans (hij.trans (hget_v j)))
      have heq := congrArg Fin.val (hSr.2 ⟨(q + i.1) % L, Nat.mod_lt _ hLpos⟩
        ⟨(q + j.1) % L, Nat.mod_lt _ hLpos⟩ hsv)
      have hflt : M'.faceLength (emb y) = L - (q - p) + 1 := by rw [← hfl_x]; exact hfl2
      have hi : i.1 ≤ L - (q - p) := by have := i.2; omega
      have hj : j.1 ≤ L - (q - p) := by have := j.2; omega
      have hinj : ∀ a b : ℕ, a ≤ L - (q - p) → b ≤ L - (q - p) → (q + a) % L = (q + b) % L → a = b := by
        intro a b ha' hb' h
        by_cases h1 : q + a < L <;> by_cases h2 : q + b < L
        · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h; omega
        · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega
        · rw [Nat.mod_eq_of_lt h2, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega
      exact Fin.ext (hinj i.1 j.1 hi hj heq)
  refine ⟨hM'v, hM'χ, hN', hunt, hnot_sf, hSx, hSy, hfl1, fun j => ?_, fun a b ha hb => ?_⟩
  · by_cases hlt : j.1 < q - p
    · rw [hpref1 j.1 (by omega), hlab_old]; dsimp only [x]; rw [← Function.iterate_add_apply, Nat.add_comm]
    · have heq : j.1 = q - p := by have := j.2; omega
      rw [heq, hk_step, show p + (q - p) = q by omega]; simp [M', Map.newFlag1, y]
  · -- `emb y` has `M.lab x = some a` at step `L - (q - p)` (`newFlag2`) and `M.lab y = some b` at step `0` (`emb y`)!
    -- Start from `M'.faceStep (emb y)`? Even simpler: start from `M.toMap.newFlag2` (`SameFace` with `emb y`),
    -- where step `0` is `newFlag2` (`lab = some a`) and step `1` is `emb y` (`lab = some b`)!
    have hfl_n2 : M'.faceLength M.toMap.newFlag2 = M'.faceLength (emb y) :=
      hM'v.1.faceLength_eq_of_sameFace hnew_f.2.2.1
    have hstep_n2 : M'.faceStep M.toMap.newFlag2 = emb y := by
      change M'.t1 (M.toMap.extT0 M.toMap.newFlag2) = emb y
      rw [Map.extT0_new2, Map.addEdge_t1_new3]
    refine ⟨M.toMap.newFlag2, hnew_f.2.2.1, fun i => i.1, fun i j hij => hij,
      fun i => by dsimp only; rw [hfl_n2, hfl2, hfl_x]; have hi : i.1 < 2 := i.2; omega, fun i => ?_⟩
    rcases i with ⟨i, hi⟩
    have hi2 : i = 0 ∨ i = 1 := by simp at hi; omega
    rcases hi2 with rfl | rfl
    · simp [M', addChordNodeMap, Map.newFlag2, ha]
    · simp [hstep_n2, hlab_old, hb]

/-- Split a simple face `r` of a valid `NodeMap` `M` into `k` (`1 ≤ k`) pairwise face-disjoint
faces `gapFace : Fin k → Fin M'.F` along `k` nested node pairs `(a m, b m)` appearing at strictly
ordered positions `p 0 < ... < p (k-1) < q (k-1) < ... < q 0 < M.faceLength r`, leaving all other
faces of `M` completely untouched. -/
public theorem addLadderRungs {k : ℕ} (hk : 1 ≤ k) :
    ∀ {M : NodeMap} (_hM : M.IsValid) {r : Fin M.F} (_hSr : M.IsSimpleFace r)
      (a b : Fin k → ℕ) (p q : Fin k → ℕ)
      (_hp_sm : ∀ i j : Fin k, i < j → p i < p j)
      (_hq_sa : ∀ i j : Fin k, i < j → q j < q i)
      (_hpq : p ⟨k - 1, by omega⟩ < q ⟨k - 1, by omega⟩)
      (_hq_lt : q ⟨0, by omega⟩ < M.faceLength r)
      (_hlab_a : ∀ m : Fin k, M.lab (M.faceStep^[p m] r) = some (a m))
      (_hlab_b : ∀ m : Fin k, M.lab (M.faceStep^[q m] r) = some (b m)),
    ∃ (M' : NodeMap) (emb : Fin M.F → Fin M'.F) (gapFace : Fin k → Fin M'.F),
      M'.IsValid ∧ M'.eulerChar = M.eulerChar ∧ (∀ u, M'.IsNode u ↔ M.IsNode u) ∧
      (∀ f, ¬ M.SameFace r f →
        (∀ m : Fin k, ¬ M'.SameFace (gapFace m) (emb f)) ∧
        (∀ g, M'.SameFace (emb f) (emb g) ↔ M.SameFace f g) ∧
        M'.faceLabs (emb f) = M.faceLabs f ∧
        (M.IsSimpleFace f → M'.IsSimpleFace (emb f)) ∧
        (∀ ps, M.AppearsAround f ps → M'.AppearsAround (emb f) ps)) ∧
      (∀ m₁ m₂ : Fin k, m₁ ≠ m₂ → ¬ M'.SameFace (gapFace m₁) (gapFace m₂)) ∧
      (∀ m : Fin k, M'.AppearsAround (gapFace m) [a m, b m]) := by
  induction k with
  | zero => omega
  | succ k ih =>
    intro M hM r hSr a b p q hp_sm hq_sa hpq hq_lt hlab_a hlab_b
    by_cases hk0 : k = 0
    · subst hk0
      refine ⟨M, id, fun _ => r, hM, rfl, fun _ => Iff.rfl,
        fun f hf => ⟨fun _ => hf, fun _ => Iff.rfl, rfl, id, fun _ h => h⟩,
        fun m₁ m₂ hne => (hne (Fin.ext (by have := m₁.2; have := m₂.2; omega))).elim, fun m => ?_⟩
      have hm : m = ⟨0, by omega⟩ := Fin.ext (by have := m.2; omega)
      subst hm
      refine ⟨r, M.toMap.sameFace_refl r, fun i => match i.1 with | 0 => p ⟨0, by omega⟩ | _ => q ⟨0, by omega⟩,
        fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all,
        fun i => by fin_cases i <;> simp_all; omega,
        fun i => by fin_cases i <;> simpa using (by first | exact hlab_a ⟨0, by omega⟩ | exact hlab_b ⟨0, by omega⟩)⟩
    · have hk1 : 1 ≤ k := by omega
      have hpq_k : p ⟨k, by omega⟩ < q ⟨k, by omega⟩ := by
        simpa only [show (⟨k + 1 - 1, by omega⟩ : Fin (k + 1)) = ⟨k, by omega⟩ from Fin.ext (by dsimp only; omega)] using hpq
      have hp0q0 : p ⟨0, by omega⟩ < q ⟨0, by omega⟩ := by
        have h1 : p ⟨0, by omega⟩ < p ⟨k, by omega⟩ := hp_sm ⟨0, by omega⟩ ⟨k, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
        have h2 : q ⟨k, by omega⟩ < q ⟨0, by omega⟩ := hq_sa ⟨0, by omega⟩ ⟨k, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
        exact lt_trans (lt_trans h1 hpq_k) h2
      obtain ⟨hM1v, hM1χ, hM1N, h1unt, h1disj, h1Sx, h1Sy, h1flx, h1labx, h1app0⟩ :=
        addChord_split_simpleFace hM hSr hp0q0 hq_lt
      let x0 := M.faceStep^[p ⟨0, by omega⟩] r
      let y0 := M.faceStep^[q ⟨0, by omega⟩] r
      let M1 := addChordNodeMap M x0 y0
      let emb1 := M.toMap.oldFlag
      have h1_lt : ∀ m : Fin k, p ⟨0, by omega⟩ < p ⟨m.1 + 1, by omega⟩ ∧ q ⟨m.1 + 1, by omega⟩ < q ⟨0, by omega⟩ := fun m =>
        ⟨hp_sm ⟨0, by omega⟩ ⟨m.1 + 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)),
         hq_sa ⟨0, by omega⟩ ⟨m.1 + 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))⟩
      let a' : Fin k → ℕ := fun m => a ⟨m.1 + 1, by omega⟩
      let b' : Fin k → ℕ := fun m => b ⟨m.1 + 1, by omega⟩
      let p' : Fin k → ℕ := fun m => p ⟨m.1 + 1, by omega⟩ - p ⟨0, by omega⟩
      let q' : Fin k → ℕ := fun m => q ⟨m.1 + 1, by omega⟩ - p ⟨0, by omega⟩
      have hpq' : p' ⟨k - 1, by omega⟩ < q' ⟨k - 1, by omega⟩ := by
        dsimp only [p', q']
        have hidx : (⟨k - 1 + 1, by omega⟩ : Fin (k + 1)) = ⟨k, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hidx]; have := (h1_lt ⟨k - 1, by omega⟩).1; rw [hidx] at this; omega
      have hq'_lt : q' ⟨0, by omega⟩ < M1.faceLength (emb1 x0) := by
        rw [h1flx]; dsimp only [q']
        have hq1 : q ⟨0 + 1, by omega⟩ < q ⟨0, by omega⟩ := (h1_lt ⟨0, by omega⟩).2
        omega
      obtain ⟨M2, emb2, gap2, hM2v, hM2χ, hM2N, h2unt, h2disj, h2app⟩ :=
        ih hk1 hM1v h1Sx a' b' p' q'
          (fun i j hij => by dsimp only [p']; have := hp_sm ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)); have := (h1_lt i).1; omega)
          (fun i j hij => by
            dsimp only [q']
            have hlt := hq_sa ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
            have h0k := hp_sm ⟨0, by omega⟩ ⟨k, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
            have hjk : q ⟨k, by omega⟩ ≤ q ⟨j.1 + 1, by omega⟩ := by
              by_cases hj : j.1 + 1 = k
              · have : (⟨j.1 + 1, by omega⟩ : Fin (k + 1)) = ⟨k, by omega⟩ := Fin.ext hj; rw [this]
              · exact le_of_lt (hq_sa ⟨j.1 + 1, by omega⟩ ⟨k, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)))
            omega)
          hpq' hq'_lt
          (fun m => by
            have hlt : p' m < q ⟨0, by omega⟩ - p ⟨0, by omega⟩ + 1 := by
              have h1 := (h1_lt m).1; have h2 := (h1_lt m).2
              have h3 : p ⟨m.1 + 1, by omega⟩ < q ⟨m.1 + 1, by omega⟩ := by
                by_cases hm : m.1 = k - 1
                · have heq : (⟨m.1 + 1, by omega⟩ : Fin (k + 1)) = ⟨k, by omega⟩ := Fin.ext (by dsimp only; omega)
                  rw [heq]; exact hpq_k
                · exact lt_trans (lt_trans (hp_sm ⟨m.1 + 1, by omega⟩ ⟨k, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))) hpq_k)
                    (hq_sa ⟨m.1 + 1, by omega⟩ ⟨k, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)))
              dsimp only [p']; omega
            have h := h1labx ⟨p' m, hlt⟩
            have hadd : p ⟨0, by omega⟩ + p' m = p ⟨m.1 + 1, by omega⟩ := by dsimp only [p']; have := (h1_lt m).1; omega
            rw [hadd] at h; exact h.trans (hlab_a ⟨m.1 + 1, by omega⟩))
          (fun m => by
            have hlt : q' m < q ⟨0, by omega⟩ - p ⟨0, by omega⟩ + 1 := by
              have h2 := (h1_lt m).2; dsimp only [q']; omega
            have h := h1labx ⟨q' m, hlt⟩
            have hadd : p ⟨0, by omega⟩ + q' m = q ⟨m.1 + 1, by omega⟩ := by
              dsimp only [q']
              have h1 := (h1_lt m).1
              have h3 : p ⟨m.1 + 1, by omega⟩ < q ⟨m.1 + 1, by omega⟩ := by
                by_cases hm : m.1 = k - 1
                · have heq : (⟨m.1 + 1, by omega⟩ : Fin (k + 1)) = ⟨k, by omega⟩ := Fin.ext (by dsimp only; omega)
                  rw [heq]; exact hpq_k
                · exact lt_trans (lt_trans (hp_sm ⟨m.1 + 1, by omega⟩ ⟨k, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))) hpq_k)
                    (hq_sa ⟨m.1 + 1, by omega⟩ ⟨k, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)))
              omega
            rw [hadd] at h; exact h.trans (hlab_b ⟨m.1 + 1, by omega⟩))
      let gap : Fin (k + 1) → Fin M2.F := fun m =>
        if hm : m.1 = 0 then emb2 (emb1 y0) else gap2 ⟨m.1 - 1, by omega⟩
      refine ⟨M2, fun z => emb2 (emb1 z), gap, hM2v, hM2χ.trans hM1χ,
        fun u => (hM2N u).trans (hM1N u), ?_, ?_, ?_⟩
      · intro f hf
        obtain ⟨h1nx, h1ny, h1sf, h1lab, h1S, h1app⟩ := h1unt f hf
        obtain ⟨h2ng, h2sf, h2lab, h2S, h2app⟩ := h2unt (emb1 f) h1nx
        refine ⟨fun m => ?_, fun g => (h2sf (emb1 g)).trans (h1sf g), h2lab.trans h1lab,
          fun hSf => h2S (h1S hSf), fun ps hp => h2app ps (h1app ps hp)⟩
        dsimp only [gap]; split_ifs with hm
        · intro h; exact h1ny ((h2sf (emb1 y0)).mp h.symm).symm
        · exact h2ng ⟨m.1 - 1, by omega⟩
      · intro m₁ m₂ hne
        dsimp only [gap]
        by_cases h1 : m₁.1 = 0 <;> by_cases h2 : m₂.1 = 0
        · exact (hne (Fin.ext (h1.trans h2.symm))).elim
        · simp only [h1, h2, ↓reduceDIte]
          exact fun h => (h2unt (emb1 y0) h1disj).1 ⟨m₂.1 - 1, by omega⟩ h.symm
        · simp only [h1, h2, ↓reduceDIte]
          exact (h2unt (emb1 y0) h1disj).1 ⟨m₁.1 - 1, by omega⟩
        · simp only [h1, h2, ↓reduceDIte]
          exact h2disj ⟨m₁.1 - 1, by omega⟩ ⟨m₂.1 - 1, by omega⟩
            (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)))
      · intro m; dsimp only [gap]; split_ifs with hm
        · have hm0 : m = ⟨0, by omega⟩ := Fin.ext hm
          rw [hm0]
          exact (h2unt (emb1 y0) h1disj).2.2.2.2 [a ⟨0, by omega⟩, b ⟨0, by omega⟩]
            (h1app0 (a ⟨0, by omega⟩) (b ⟨0, by omega⟩) (hlab_a ⟨0, by omega⟩) (hlab_b ⟨0, by omega⟩))
        · have hmeq : (⟨m.1 - 1 + 1, by omega⟩ : Fin (k + 1)) = m := Fin.ext (by dsimp only; omega)
          simpa only [a', b', hmeq] using h2app ⟨m.1 - 1, by omega⟩

/-- Enriched single-chord split exposing `t0/t2/lab/SameEdge` on old flags, the new chord
`newFlag2`, exact `SameFace` classification of all flags of `M'`, and the 2-gon characterization
when `p = 0, q = 1`. -/
private lemma addChord_split_full {M : NodeMap} (hM : M.IsValid) {r : Fin M.F}
    (hSr : M.IsSimpleFace r) {p q : ℕ} (hpq : p < q) (hq : q < M.faceLength r) :
    let x := M.faceStep^[p] r
    let y := M.faceStep^[q] r
    let M' := addChordNodeMap M x y
    let emb := M.toMap.oldFlag
    let ch : Fin M'.F := M.toMap.newFlag2
    M'.IsValid ∧ M'.eulerChar = M.eulerChar ∧ (∀ u, M'.IsNode u ↔ M.IsNode u) ∧
    (∀ u, M'.lab (emb u) = M.lab u) ∧
    (∀ u, M'.t0 (emb u) = emb (M.t0 u)) ∧
    (∀ u, M'.t2 (emb u) = emb (M.t2 u)) ∧
    (∀ u v, M'.SameEdge (emb u) (emb v) ↔ M.SameEdge u v) ∧
    (∀ u, ¬ M'.SameEdge ch (emb u)) ∧
    (∀ f, ¬ M.SameFace r f →
      ¬ M'.SameFace (emb x) (emb f) ∧ ¬ M'.SameFace (emb y) (emb f) ∧
      (∀ g, M'.SameFace (emb f) (emb g) ↔ M.SameFace f g) ∧
      M'.faceLabs (emb f) = M.faceLabs f ∧
      (M.IsSimpleFace f → M'.IsSimpleFace (emb f)) ∧
      (∀ ps, M.AppearsAround f ps → M'.AppearsAround (emb f) ps)) ∧
    ¬ M'.SameFace (emb x) (emb y) ∧
    M'.IsSimpleFace (emb x) ∧ M'.IsSimpleFace (emb y) ∧
    M'.faceLength (emb x) = q - p + 1 ∧
    (∀ j : Fin (q - p + 1), M'.lab (M'.faceStep^[j.1] (emb x)) = M.lab (M.faceStep^[p + j.1] r)) ∧
    (∀ j (hj : j < q - p), M'.faceStep^[j] (emb x) = emb (M.faceStep^[p + j] r)) ∧
    (∀ j (hj : j < M.faceLength r),
      (p ≤ j ∧ j < q → M'.SameFace (emb x) (emb (M.faceStep^[j] r))) ∧
      (¬ (p ≤ j ∧ j < q) → M'.SameFace (emb y) (emb (M.faceStep^[j] r)))) ∧
    M'.SameFace (emb y) ch ∧ M'.SameFace (emb x) (M'.t2 ch) ∧
    M'.lab ch = M.lab x ∧ M'.lab (M'.t0 ch) = M.lab y ∧
    (∀ a b, M.lab x = some a → M.lab y = some b → M'.AppearsAround (emb y) [a, b]) ∧
    (∀ z : Fin M'.F,
      (∃ w : Fin M.F, z = emb w ∧ ¬ M.SameFace r w) ∨ M'.SameFace (emb x) z ∨ M'.SameFace (emb y) z) := by
  intro x y M' emb ch
  set L := M.faceLength r
  have hLpos : 0 < L := hM.1.faceLength_pos r
  have hsf_rx : M.SameFace r x := M.toMap.sameFace_faceStep_iterate r p
  have hfl_x : M.faceLength x = L := hM.1.faceLength_eq_of_sameFace hsf_rx
  have hky : M.faceStep^[q - p] x = y := by
    dsimp only [x, y]; rw [← Function.iterate_add_apply, show q - p + p = q by omega]
  have hxy : M.SameFaceOrbit x y := ⟨q - p, hky⟩
  have hne : x ≠ y := fun h => by
    have := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (by omega : p < L) hq).mp h; omega
  obtain ⟨hM'v, hM'χ, hN', hunt, hnot_sf, hSx, hSy, hfl1, hlab1, happ⟩ :=
    addChord_split_simpleFace hM hSr hpq hq
  obtain ⟨hpref1, hk_step, _, hpref2, hLk_step, _⟩ :=
    Map.addEdge_faceStep_prefix hM.1 hxy hne (by rw [hfl_x]; omega) hky
  have hlab_old : ∀ u : Fin M.F, M'.lab (emb u) = M.lab u := fun u => by simp [M', emb, Map.oldFlag, u.2]
  have ht0_old : ∀ u : Fin M.F, M'.t0 (emb u) = emb (M.t0 u) := fun u => M.toMap.extT0_old u
  have ht2_old : ∀ u : Fin M.F, M'.t2 (emb u) = emb (M.t2 u) := fun u => M.toMap.extT2_old u
  have hse_old : ∀ u v : Fin M.F, M'.SameEdge (emb u) (emb v) ↔ M.SameEdge u v := fun u v => by
    constructor
    · intro h
      let cls : Fin M'.F → Option (Quot M.eStep) := fun z =>
        if hz : z.1 < M.F then some (Quot.mk M.eStep ⟨z.1, hz⟩) else none
      have hinv : ∀ a b : Fin M'.F, M'.eStep a b → cls a = cls b := by
        intro a b hab
        rcases hab with rfl | rfl
        · rcases M.toMap.cases_add4 a with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
          · change cls (emb w) = cls (M'.t0 (emb w)); rw [ht0_old w]
            simp only [cls, emb, Map.oldFlag, w.2, (M.t0 w).2, ↓reduceDIte]
            exact congrArg some (M.toMap.sameEdge_t0 w)
          · change cls M.toMap.newFlag0 = cls (M.toMap.extT0 M.toMap.newFlag0)
            rw [Map.extT0_new0]; simp [cls, Map.newFlag0, Map.newFlag1]
          · change cls M.toMap.newFlag1 = cls (M.toMap.extT0 M.toMap.newFlag1)
            rw [Map.extT0_new1]; simp [cls, Map.newFlag0, Map.newFlag1]
          · change cls M.toMap.newFlag2 = cls (M.toMap.extT0 M.toMap.newFlag2)
            rw [Map.extT0_new2]; simp [cls, Map.newFlag2, Map.newFlag3]
          · change cls M.toMap.newFlag3 = cls (M.toMap.extT0 M.toMap.newFlag3)
            rw [Map.extT0_new3]; simp [cls, Map.newFlag2, Map.newFlag3]
        · rcases M.toMap.cases_add4 a with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
          · change cls (emb w) = cls (M'.t2 (emb w)); rw [ht2_old w]
            simp only [cls, emb, Map.oldFlag, w.2, (M.t2 w).2, ↓reduceDIte]
            exact congrArg some (M.toMap.sameEdge_t2 w)
          · change cls M.toMap.newFlag0 = cls (M.toMap.extT2 M.toMap.newFlag0)
            rw [Map.extT2_new0]; simp [cls, Map.newFlag0, Map.newFlag2]
          · change cls M.toMap.newFlag1 = cls (M.toMap.extT2 M.toMap.newFlag1)
            rw [Map.extT2_new1]; simp [cls, Map.newFlag1, Map.newFlag3]
          · change cls M.toMap.newFlag2 = cls (M.toMap.extT2 M.toMap.newFlag2)
            rw [Map.extT2_new2]; simp [cls, Map.newFlag0, Map.newFlag2]
          · change cls M.toMap.newFlag3 = cls (M.toMap.extT2 M.toMap.newFlag3)
            rw [Map.extT2_new3]; simp [cls, Map.newFlag1, Map.newFlag3]
      have hgen : ∀ a b, Relation.EqvGen M'.eStep a b → cls a = cls b := fun a b he => by
        induction he with
        | refl => rfl | symm _ _ _ ih => exact ih.symm | trans _ _ _ _ _ i1 i2 => exact i1.trans i2
        | rel _ _ r => exact hinv _ _ r
      have heq := hgen _ _ (Map.sameEdge_iff_eqvGen.mp h)
      simp only [cls, emb, Map.oldFlag, u.2, v.2, ↓reduceDIte, Option.some.injEq] at heq
      exact heq
    · intro h
      have hgen : ∀ a b, Relation.EqvGen M.eStep a b → M'.SameEdge (emb a) (emb b) := fun a b he => by
        induction he with
        | refl => exact M'.toMap.sameEdge_refl _
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ i1 i2 => exact i1.trans i2
        | rel a b r =>
          rcases r with rfl | rfl
          · rw [← ht0_old a]; exact M'.toMap.sameEdge_t0 _
          · rw [← ht2_old a]; exact M'.toMap.sameEdge_t2 _
      exact hgen u v (Map.sameEdge_iff_eqvGen.mp h)
  have hch_new : ∀ u : Fin M.F, ¬ M'.SameEdge ch (emb u) := fun u h => by
    let cls : Fin M'.F → Bool := fun z => decide (z.1 < M.F)
    have hinv : ∀ a b : Fin M'.F, M'.eStep a b → cls a = cls b := by
      intro a b hab
      rcases hab with rfl | rfl
      · rcases M.toMap.cases_add4 a with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
        · change cls (emb w) = cls (M'.t0 (emb w)); rw [ht0_old w]; simp [cls, emb, Map.oldFlag, w.2, (M.t0 w).2]
        · change cls M.toMap.newFlag0 = cls (M.toMap.extT0 M.toMap.newFlag0); rw [Map.extT0_new0]; simp [cls, Map.newFlag0, Map.newFlag1]
        · change cls M.toMap.newFlag1 = cls (M.toMap.extT0 M.toMap.newFlag1); rw [Map.extT0_new1]; simp [cls, Map.newFlag0, Map.newFlag1]
        · change cls M.toMap.newFlag2 = cls (M.toMap.extT0 M.toMap.newFlag2); rw [Map.extT0_new2]; simp [cls, Map.newFlag2, Map.newFlag3]
        · change cls M.toMap.newFlag3 = cls (M.toMap.extT0 M.toMap.newFlag3); rw [Map.extT0_new3]; simp [cls, Map.newFlag2, Map.newFlag3]
      · rcases M.toMap.cases_add4 a with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
        · change cls (emb w) = cls (M'.t2 (emb w)); rw [ht2_old w]; simp [cls, emb, Map.oldFlag, w.2, (M.t2 w).2]
        · change cls M.toMap.newFlag0 = cls (M.toMap.extT2 M.toMap.newFlag0); rw [Map.extT2_new0]; simp [cls, Map.newFlag0, Map.newFlag2]
        · change cls M.toMap.newFlag1 = cls (M.toMap.extT2 M.toMap.newFlag1); rw [Map.extT2_new1]; simp [cls, Map.newFlag1, Map.newFlag3]
        · change cls M.toMap.newFlag2 = cls (M.toMap.extT2 M.toMap.newFlag2); rw [Map.extT2_new2]; simp [cls, Map.newFlag0, Map.newFlag2]
        · change cls M.toMap.newFlag3 = cls (M.toMap.extT2 M.toMap.newFlag3); rw [Map.extT2_new3]; simp [cls, Map.newFlag1, Map.newFlag3]
    have hgen : ∀ a b, Relation.EqvGen M'.eStep a b → cls a = cls b := fun a b he => by
      induction he with
      | refl => rfl | symm _ _ _ ih => exact ih.symm | trans _ _ _ _ _ i1 i2 => exact i1.trans i2
      | rel _ _ r => exact hinv _ _ r
    have heq := hgen _ _ (Map.sameEdge_iff_eqvGen.mp h)
    simp [cls, ch, emb, Map.newFlag2, Map.oldFlag, u.2] at heq
  have hpref1' : ∀ j (hj : j < q - p), M'.faceStep^[j] (emb x) = emb (M.faceStep^[p + j] r) := fun j hj => by
    rw [hpref1 j (by omega)]; dsimp only [x]; rw [← Function.iterate_add_apply, Nat.add_comm]
  have hface_cls : ∀ j (hj : j < L),
      (p ≤ j ∧ j < q → M'.SameFace (emb x) (emb (M.faceStep^[j] r))) ∧
      (¬ (p ≤ j ∧ j < q) → M'.SameFace (emb y) (emb (M.faceStep^[j] r))) := by
    intro j hj
    constructor
    · rintro ⟨h1, h2⟩
      have h := hpref1' (j - p) (by omega)
      rw [show p + (j - p) = j by omega] at h
      exact h ▸ M'.toMap.sameFace_faceStep_iterate (emb x) (j - p)
    · intro hnot
      by_cases hq_le : q ≤ j
      · have h := hpref2 (j - q) (by rw [hfl_x]; omega)
        dsimp only [x] at h
        rw [← Function.iterate_add_apply, show q - p + (j - q) + p = j by omega] at h
        change M'.faceStep^[j - q] (emb y) = emb (M.faceStep^[j] r) at h
        exact h ▸ M'.toMap.sameFace_faceStep_iterate (emb y) (j - q)
      · have hjp : j < p := by omega
        have h := hpref2 (L - q + j) (by rw [hfl_x]; omega)
        dsimp only [x] at h
        rw [← Function.iterate_add_apply, show q - p + (L - q + j) + p = j + L by omega,
            ← M.toMap.faceStep_iterate_mod_faceLength r (j + L), Nat.add_mod_right, Nat.mod_eq_of_lt hj] at h
        change M'.faceStep^[L - q + j] (emb y) = emb (M.faceStep^[j] r) at h
        exact h ▸ M'.toMap.sameFace_faceStep_iterate (emb y) (L - q + j)
  have hsf_n0 : M'.SameFace (emb x) M.toMap.newFlag0 := by
    have h := (M'.toMap.sameFace_t1 M.toMap.newFlag0).symm
    rwa [show M'.t1 M.toMap.newFlag0 = emb x from Map.addEdge_t1_new0 M.toMap x y] at h
  have hsf_n1 : M'.SameFace (emb x) M.toMap.newFlag1 := hk_step ▸ M'.toMap.sameFace_faceStep_iterate (emb x) (q - p)
  have hsf_n2 : M'.SameFace (emb y) M.toMap.newFlag2 := hLk_step ▸ M'.toMap.sameFace_faceStep_iterate (emb y) (M.faceLength x - (q - p))
  have hsf_n3 : M'.SameFace (emb y) M.toMap.newFlag3 := by
    have h := (M'.toMap.sameFace_t1 M.toMap.newFlag3).symm
    rwa [show M'.t1 M.toMap.newFlag3 = emb y from Map.addEdge_t1_new3 M.toMap x y] at h
  have hch_t2 : M'.SameFace (emb x) (M'.t2 ch) := by
    change M'.SameFace (emb x) (M.toMap.extT2 M.toMap.newFlag2)
    rw [Map.extT2_new2]; exact hsf_n0
  have hch_lab1 : M'.lab ch = M.lab x := by simp [M', addChordNodeMap, ch, Map.newFlag2]
  have hch_lab2 : M'.lab (M'.t0 ch) = M.lab y := by
    change M'.lab (M.toMap.extT0 M.toMap.newFlag2) = M.lab y
    rw [Map.extT0_new2]; simp [M', addChordNodeMap, Map.newFlag3]
  have hall_z : ∀ z : Fin M'.F,
      (∃ w : Fin M.F, z = emb w ∧ ¬ M.SameFace r w) ∨ M'.SameFace (emb x) z ∨ M'.SameFace (emb y) z := by
    intro z
    rcases M.toMap.cases_add4 z with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
    · by_cases hrw : M.SameFace r w
      · rcases hM.1.corner_orbit_split hrw with ⟨ho1, _⟩ | ⟨_, ho2⟩
        · obtain ⟨j, hj, rfl⟩ := hM.1.exists_lt_faceLength_of_sameFaceOrbit ho1
          by_cases hmid : p ≤ j ∧ j < q
          · exact Or.inr (Or.inl ((hface_cls j hj).1 hmid))
          · exact Or.inr (Or.inr ((hface_cls j hj).2 hmid))
        · obtain ⟨j, hj, hj_eq⟩ := hM.1.exists_lt_faceLength_of_sameFaceOrbit ho2
          let j' : ℕ := if j = 0 then L - 1 else j - 1
          have hj'_lt : j' < L := by dsimp only [j']; split_ifs <;> omega
          have hstep_j' : M.faceStep (M.faceStep^[j'] r) = M.faceStep^[j] r := by
            dsimp only [j']
            split_ifs with hj0
            · subst hj0
              rw [← Function.iterate_succ_apply' M.faceStep (L - 1) r, show (L - 1).succ = L by omega]
              exact M.toMap.faceStep_iterate_faceLength r
            · rw [← Function.iterate_succ_apply' M.faceStep (j - 1) r, show (j - 1).succ = j by omega]
          have hw_eq : w = M.t0 (M.faceStep^[j'] r) := by
            have h1 := congrArg M.t1 hj_eq
            rw [hM.1.t1_t1, ← hstep_j'] at h1
            unfold Map.faceStep at h1
            rw [hM.1.t1_t1] at h1
            exact h1.symm
          have hemb_eq : M.toMap.oldFlag w = M'.t0 (emb (M.faceStep^[j'] r)) := by
            change emb w = M'.t0 (emb (M.faceStep^[j'] r))
            rw [hw_eq, ht0_old]
          rw [hemb_eq]
          by_cases hmid : p ≤ j' ∧ j' < q
          · exact Or.inr (Or.inl (((hface_cls j' hj'_lt).1 hmid).trans (M'.toMap.sameFace_t0 _)))
          · exact Or.inr (Or.inr (((hface_cls j' hj'_lt).2 hmid).trans (M'.toMap.sameFace_t0 _)))
      · exact Or.inl ⟨w, rfl, hrw⟩
    · exact Or.inr (Or.inl hsf_n0)
    · exact Or.inr (Or.inl hsf_n1)
    · exact Or.inr (Or.inr hsf_n2)
    · exact Or.inr (Or.inr hsf_n3)
  exact ⟨hM'v, hM'χ, hN', hlab_old, ht0_old, ht2_old, hse_old, hch_new, hunt, hnot_sf, hSx, hSy,
    hfl1, hlab1, hpref1', hface_cls, hsf_n2, hch_t2, hch_lab1, hch_lab2, happ, hall_z⟩

/-- Full ladder-rung split of a simple face `r` along `k` (`1 ≤ k`) nested pairs `(p m, q m)`
(`p 0 < ... < p (k-1) < q (k-1) < ... < q 0 < M.faceLength r`): adds `k` chords `rungChord m`
creating `k + 1` pairwise face-disjoint simple faces `strip : Fin (k + 1) → Fin M'.F` where:
* `strip 0` is the top strip (containing `0..p 0 - 1` and `q 0..L - 1`),
* `strip k` is the bottom strip (containing `p (k - 1)..q (k - 1) - 1`),
* `rungChord m` sits on `strip m.castSucc` with its `t2`-side on `strip m.succ`,
* every old boundary edge `j < M.faceLength r` lies in `strip t` with `t > cut ↔ p cut ≤ j ∧ j < q cut`,
* every untouched face of `M` is completely preserved. -/
public theorem addLadderRungs_full {k : ℕ} (hk : 1 ≤ k) :
    ∀ {M : NodeMap} (_hM : M.IsValid) {r : Fin M.F} (_hSr : M.IsSimpleFace r)
      (a b : Fin k → ℕ) (p q : Fin k → ℕ)
      (_hp_sm : ∀ i j : Fin k, i < j → p i < p j)
      (_hq_sa : ∀ i j : Fin k, i < j → q j < q i)
      (_hpq : p ⟨k - 1, by omega⟩ < q ⟨k - 1, by omega⟩)
      (_hq_lt : q ⟨0, by omega⟩ < M.faceLength r)
      (_hlab_a : ∀ m : Fin k, M.lab (M.faceStep^[p m] r) = some (a m))
      (_hlab_b : ∀ m : Fin k, M.lab (M.faceStep^[q m] r) = some (b m)),
    ∃ (M' : NodeMap) (emb : Fin M.F → Fin M'.F) (strip : Fin (k + 1) → Fin M'.F)
      (rungChord : Fin k → Fin M'.F),
      M'.IsValid ∧ M'.eulerChar = M.eulerChar ∧ (∀ u, M'.IsNode u ↔ M.IsNode u) ∧
      (∀ u, M'.lab (emb u) = M.lab u) ∧
      (∀ u, M'.t0 (emb u) = emb (M.t0 u)) ∧
      (∀ u, M'.t2 (emb u) = emb (M.t2 u)) ∧
      (∀ u v, M'.SameEdge (emb u) (emb v) ↔ M.SameEdge u v) ∧
      (∀ m : Fin k, ∀ u : Fin M.F, ¬ M'.SameEdge (rungChord m) (emb u)) ∧
      (∀ m₁ m₂ : Fin k, m₁ ≠ m₂ → ¬ M'.SameEdge (rungChord m₁) (rungChord m₂)) ∧
      (∀ f, ¬ M.SameFace r f →
        (∀ t : Fin (k + 1), ¬ M'.SameFace (strip t) (emb f)) ∧
        (∀ g, M'.SameFace (emb f) (emb g) ↔ M.SameFace f g) ∧
        M'.faceLabs (emb f) = M.faceLabs f ∧
        (M.IsSimpleFace f → M'.IsSimpleFace (emb f)) ∧
        (∀ ps, M.AppearsAround f ps → M'.AppearsAround (emb f) ps)) ∧
      (∀ t : Fin (k + 1), M'.IsSimpleFace (strip t)) ∧
      (∀ t₁ t₂ : Fin (k + 1), t₁ ≠ t₂ → ¬ M'.SameFace (strip t₁) (strip t₂)) ∧
      (∀ m : Fin k,
        M'.SameFace (strip m.castSucc) (rungChord m) ∧
        M'.SameFace (strip m.succ) (M'.t2 (rungChord m)) ∧
        M'.lab (rungChord m) = some (a m) ∧
        M'.lab (M'.t0 (rungChord m)) = some (b m) ∧
        M'.AppearsAround (strip m.castSucc) [a m, b m]) ∧
      (∀ j (hj : j < M.faceLength r),
        ∃ t : Fin (k + 1), M'.SameFace (strip t) (emb (M.faceStep^[j] r)) ∧
          ∀ cut : Fin k, (cut.1 < t.1 ↔ p cut ≤ j ∧ j < q cut)) ∧
      (∀ z : Fin M'.F,
        (∃ w : Fin M.F, z = emb w ∧ ¬ M.SameFace r w) ∨ ∃ t : Fin (k + 1), M'.SameFace (strip t) z) ∧
      (∀ z : Fin M'.F, (∃ w : Fin M.F, z = emb w) ∨ ∃ cut : Fin k, M'.SameEdge z (rungChord cut)) := by
  induction k with
  | zero => omega
  | succ k ih =>
    intro M hM r hSr a b p q hp_sm hq_sa hpq hq_lt hlab_a hlab_b
    have hpq_k : p ⟨k, by omega⟩ < q ⟨k, by omega⟩ := by
      simpa only [show (⟨k + 1 - 1, by omega⟩ : Fin (k + 1)) = ⟨k, by omega⟩ from Fin.ext (by dsimp only; omega)] using hpq
    have hp0q0 : p ⟨0, by omega⟩ < q ⟨0, by omega⟩ := by
      by_cases hk0 : k = 0
      · subst hk0; exact hpq_k
      · exact lt_trans (lt_trans (hp_sm ⟨0, by omega⟩ ⟨k, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))) hpq_k)
          (hq_sa ⟨0, by omega⟩ ⟨k, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)))
    obtain ⟨hM1v, hM1χ, hM1N, h1lab, h1t0, h1t2, h1se, h1ch_new, h1unt, h1disj, h1Sx, h1Sy,
      h1flx, h1labx, h1pref1, h1fcls, h1chy, h1chx, h1chl1, h1chl2, h1app0, h1allz⟩ :=
      addChord_split_full hM hSr hp0q0 hq_lt
    let x0 := M.faceStep^[p ⟨0, by omega⟩] r
    let y0 := M.faceStep^[q ⟨0, by omega⟩] r
    let M1 := addChordNodeMap M x0 y0
    let emb1 := M.toMap.oldFlag
    let ch0 : Fin M1.F := M.toMap.newFlag2
    have h1_old_or_ch : ∀ z : Fin M1.F, (∃ w : Fin M.F, z = emb1 w) ∨ M1.SameEdge z ch0 := fun z => by
      rcases M.toMap.cases_add4 z with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
      · exact Or.inl ⟨w, rfl⟩
      · right; have h : M.toMap.newFlag0 = M1.t2 ch0 := (Map.extT2_new2 M.toMap).symm
        exact h ▸ (M1.toMap.sameEdge_t2 ch0).symm
      · right; have h : M.toMap.newFlag1 = M1.t0 (M1.t2 ch0) := by
          change M.toMap.newFlag1 = M.toMap.extT0 (M.toMap.extT2 M.toMap.newFlag2)
          rw [Map.extT2_new2, Map.extT0_new0]
        exact h ▸ ((M1.toMap.sameEdge_t2 ch0).trans (M1.toMap.sameEdge_t0 _)).symm
      · exact Or.inr (M1.toMap.sameEdge_refl ch0)
      · right; have h : M.toMap.newFlag3 = M1.t0 ch0 := (Map.extT0_new2 M.toMap).symm
        exact h ▸ (M1.toMap.sameEdge_t0 ch0).symm
    by_cases hk0 : k = 0
    · subst hk0
      let strip : Fin 2 → Fin M1.F := fun t => if t.1 = 0 then emb1 y0 else emb1 x0
      let rch : Fin 1 → Fin M1.F := fun _ => ch0
      refine ⟨M1, emb1, strip, rch, hM1v, hM1χ, hM1N, h1lab, h1t0, h1t2, h1se,
        fun _ => h1ch_new, fun m₁ m₂ hne => (hne (Fin.ext (by have := m₁.2; have := m₂.2; omega))).elim,
        fun f hf => by
          obtain ⟨hnx, hny, hsf, hfl, hS, happ⟩ := h1unt f hf
          exact ⟨fun t => by fin_cases t <;> simpa [strip] using (by first | exact hny | exact hnx),
            hsf, hfl, hS, happ⟩,
        fun t => by fin_cases t <;> simpa [strip] using (by first | exact h1Sy | exact h1Sx),
        fun t₁ t₂ hne => by
          fin_cases t₁ <;> fin_cases t₂
          · exact (hne rfl).elim
          · dsimp only [strip]; exact fun h => h1disj h.symm
          · dsimp only [strip]; exact h1disj
          · exact (hne rfl).elim,
        fun m => by
          have hm : m = ⟨0, by omega⟩ := Fin.ext (by have := m.2; omega)
          subst hm
          exact ⟨h1chy, h1chx, h1chl1.trans (hlab_a ⟨0, by omega⟩), h1chl2.trans (hlab_b ⟨0, by omega⟩),
            h1app0 _ _ (hlab_a ⟨0, by omega⟩) (hlab_b ⟨0, by omega⟩)⟩,
        fun j hj => by
          by_cases hmid : p ⟨0, by omega⟩ ≤ j ∧ j < q ⟨0, by omega⟩
          · refine ⟨⟨1, by omega⟩, by dsimp only [strip]; exact (h1fcls j hj).1 hmid, fun cut => ?_⟩
            have hc : cut = ⟨0, by omega⟩ := Fin.ext (by have := cut.2; omega)
            rw [hc]; exact ⟨fun _ => hmid, fun _ => Nat.zero_lt_one⟩
          · refine ⟨⟨0, by omega⟩, by dsimp only [strip]; exact (h1fcls j hj).2 hmid, fun cut => ?_⟩
            have hc : cut = ⟨0, by omega⟩ := Fin.ext (by have := cut.2; omega)
            rw [hc]; exact ⟨fun h => absurd h (Nat.not_lt_zero _), fun h => (hmid h).elim⟩,
        fun z => by
          rcases h1allz z with h | h | h
          · exact Or.inl h
          · exact Or.inr ⟨⟨1, by omega⟩, h⟩
          · exact Or.inr ⟨⟨0, by omega⟩, h⟩,
        fun z => by
          rcases h1_old_or_ch z with h | h
          · exact Or.inl h
          · exact Or.inr ⟨⟨0, by omega⟩, h⟩⟩
    · have hk1 : 1 ≤ k := by omega
      have h1_lt : ∀ m : Fin k, p ⟨0, by omega⟩ < p ⟨m.1 + 1, by omega⟩ ∧ q ⟨m.1 + 1, by omega⟩ < q ⟨0, by omega⟩ := fun m =>
        ⟨hp_sm ⟨0, by omega⟩ ⟨m.1 + 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)),
         hq_sa ⟨0, by omega⟩ ⟨m.1 + 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))⟩
      let a' : Fin k → ℕ := fun m => a ⟨m.1 + 1, by omega⟩
      let b' : Fin k → ℕ := fun m => b ⟨m.1 + 1, by omega⟩
      let p' : Fin k → ℕ := fun m => p ⟨m.1 + 1, by omega⟩ - p ⟨0, by omega⟩
      let q' : Fin k → ℕ := fun m => q ⟨m.1 + 1, by omega⟩ - p ⟨0, by omega⟩
      have hpq' : p' ⟨k - 1, by omega⟩ < q' ⟨k - 1, by omega⟩ := by
        dsimp only [p', q']
        have hidx : (⟨k - 1 + 1, by omega⟩ : Fin (k + 1)) = ⟨k, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hidx]; have := (h1_lt ⟨k - 1, by omega⟩).1; rw [hidx] at this; omega
      have hq'_lt : q' ⟨0, by omega⟩ < M1.faceLength (emb1 x0) := by
        have hfl1 : M1.faceLength (emb1 x0) = q ⟨0, by omega⟩ - p ⟨0, by omega⟩ + 1 := h1flx
        rw [hfl1]; dsimp only [q']
        have hq1 : q ⟨0 + 1, by omega⟩ < q ⟨0, by omega⟩ := (h1_lt ⟨0, by omega⟩).2
        omega
      obtain ⟨M2, emb2, strip2, rch2, hM2v, hM2χ, hM2N, h2lab, h2t0, h2t2, h2se,
        h2ch_new, h2ch_disj, h2unt, h2S, h2disj, h2rch, h2jcls, h2allz, h2_old_or_ch⟩ :=
        ih hk1 hM1v h1Sx a' b' p' q'
          (fun i j hij => by dsimp only [p']; have := hp_sm ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)); have := (h1_lt i).1; omega)
          (fun i j hij => by
            dsimp only [q']
            have hlt := hq_sa ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
            have hjk : q ⟨k, by omega⟩ ≤ q ⟨j.1 + 1, by omega⟩ := by
              by_cases hj : j.1 + 1 = k
              · have : (⟨j.1 + 1, by omega⟩ : Fin (k + 1)) = ⟨k, by omega⟩ := Fin.ext hj; rw [this]
              · exact le_of_lt (hq_sa ⟨j.1 + 1, by omega⟩ ⟨k, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)))
            have := (h1_lt ⟨k - 1, by omega⟩).1
            have hidx : (⟨k - 1 + 1, by omega⟩ : Fin (k + 1)) = ⟨k, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hidx] at this; omega)
          hpq' hq'_lt
          (fun m => by
            have hlt : p' m < q ⟨0, by omega⟩ - p ⟨0, by omega⟩ + 1 := by
              have h1 := (h1_lt m).1; have h2 := (h1_lt m).2
              have h3 : p ⟨m.1 + 1, by omega⟩ < q ⟨m.1 + 1, by omega⟩ := by
                by_cases hm : m.1 = k - 1
                · have heq : (⟨m.1 + 1, by omega⟩ : Fin (k + 1)) = ⟨k, by omega⟩ := Fin.ext (by dsimp only; omega)
                  rw [heq]; exact hpq_k
                · exact lt_trans (lt_trans (hp_sm ⟨m.1 + 1, by omega⟩ ⟨k, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))) hpq_k)
                    (hq_sa ⟨m.1 + 1, by omega⟩ ⟨k, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)))
              dsimp only [p']; omega
            have h := h1labx ⟨p' m, hlt⟩
            have hadd : p ⟨0, by omega⟩ + p' m = p ⟨m.1 + 1, by omega⟩ := by dsimp only [p']; have := (h1_lt m).1; omega
            rw [hadd] at h; exact h.trans (hlab_a ⟨m.1 + 1, by omega⟩))
          (fun m => by
            have hlt : q' m < q ⟨0, by omega⟩ - p ⟨0, by omega⟩ + 1 := by
              have h2 := (h1_lt m).2; dsimp only [q']; omega
            have h := h1labx ⟨q' m, hlt⟩
            have hadd : p ⟨0, by omega⟩ + q' m = q ⟨m.1 + 1, by omega⟩ := by
              dsimp only [q']
              have h1 := (h1_lt m).1
              have h3 : p ⟨m.1 + 1, by omega⟩ < q ⟨m.1 + 1, by omega⟩ := by
                by_cases hm : m.1 = k - 1
                · have heq : (⟨m.1 + 1, by omega⟩ : Fin (k + 1)) = ⟨k, by omega⟩ := Fin.ext (by dsimp only; omega)
                  rw [heq]; exact hpq_k
                · exact lt_trans (lt_trans (hp_sm ⟨m.1 + 1, by omega⟩ ⟨k, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))) hpq_k)
                    (hq_sa ⟨m.1 + 1, by omega⟩ ⟨k, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)))
              omega
            rw [hadd] at h; exact h.trans (hlab_b ⟨m.1 + 1, by omega⟩))
      let strip : Fin (k + 2) → Fin M2.F := fun t =>
        if ht : t.1 = 0 then emb2 (emb1 y0) else strip2 ⟨t.1 - 1, by omega⟩
      let rch : Fin (k + 1) → Fin M2.F := fun m =>
        if hm : m.1 = 0 then emb2 ch0 else rch2 ⟨m.1 - 1, by omega⟩
      have hy0_unt := h2unt (emb1 y0) h1disj
      refine ⟨M2, fun z => emb2 (emb1 z), strip, rch, hM2v, hM2χ.trans hM1χ,
        fun u => (hM2N u).trans (hM1N u),
        fun u => (h2lab (emb1 u)).trans (h1lab u),
        fun u => (h2t0 (emb1 u)).trans (congrArg emb2 (h1t0 u)),
        fun u => (h2t2 (emb1 u)).trans (congrArg emb2 (h1t2 u)),
        fun u v => (h2se (emb1 u) (emb1 v)).trans (h1se u v),
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro m u; dsimp only [rch]; split_ifs with hm
        · rw [h2se]; exact h1ch_new u
        · exact h2ch_new ⟨m.1 - 1, by omega⟩ (emb1 u)
      · intro m₁ m₂ hne; dsimp only [rch]
        by_cases h1 : m₁.1 = 0 <;> by_cases h2 : m₂.1 = 0
        · exact (hne (Fin.ext (h1.trans h2.symm))).elim
        · simp only [h1, h2, ↓reduceDIte]; exact fun h => h2ch_new ⟨m₂.1 - 1, by omega⟩ ch0 h.symm
        · simp only [h1, h2, ↓reduceDIte]; exact h2ch_new ⟨m₁.1 - 1, by omega⟩ ch0
        · simp only [h1, h2, ↓reduceDIte]
          exact h2ch_disj ⟨m₁.1 - 1, by omega⟩ ⟨m₂.1 - 1, by omega⟩
            (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)))
      · intro f hf
        obtain ⟨h1nx, h1ny, h1sf, h1fl, h1S, h1app⟩ := h1unt f hf
        obtain ⟨h2ns, h2sf, h2fl, h2S', h2app⟩ := h2unt (emb1 f) h1nx
        refine ⟨fun t => ?_, fun g => (h2sf (emb1 g)).trans (h1sf g), h2fl.trans h1fl,
          fun hSf => h2S' (h1S hSf), fun ps hp => h2app ps (h1app ps hp)⟩
        dsimp only [strip]; split_ifs with ht
        · intro h; exact h1ny ((h2sf (emb1 y0)).mp h.symm).symm
        · exact h2ns ⟨t.1 - 1, by omega⟩
      · intro t; dsimp only [strip]; split_ifs with ht
        · exact hy0_unt.2.2.2.1 h1Sy
        · exact h2S ⟨t.1 - 1, by omega⟩
      · intro t₁ t₂ hne; dsimp only [strip]
        by_cases h1 : t₁.1 = 0 <;> by_cases h2 : t₂.1 = 0
        · exact (hne (Fin.ext (h1.trans h2.symm))).elim
        · simp only [h1, h2, ↓reduceDIte]; exact fun h => hy0_unt.1 ⟨t₂.1 - 1, by omega⟩ h.symm
        · simp only [h1, h2, ↓reduceDIte]; exact hy0_unt.1 ⟨t₁.1 - 1, by omega⟩
        · simp only [h1, h2, ↓reduceDIte]
          exact h2disj ⟨t₁.1 - 1, by omega⟩ ⟨t₂.1 - 1, by omega⟩
            (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)))
      · intro m
        by_cases hm : m.1 = 0
        · have hm0 : m = ⟨0, by omega⟩ := Fin.ext hm
          have hsf_t2 : M2.SameFace (strip2 ⟨0, by omega⟩) (M2.t2 (emb2 ch0)) := by
            rw [h2t2 ch0]
            obtain ⟨t0, ht0_sf, ht0_cut⟩ := h2jcls 0 (by rw [h1flx]; omega)
            have ht0_eq : t0 = ⟨0, by omega⟩ := by
              by_contra hne0
              have hgt : (⟨0, by omega⟩ : Fin k).1 < t0.1 := by have := t0.2; omega
              have hle := (ht0_cut ⟨0, by omega⟩).mp hgt
              have hpos : 0 < p' ⟨0, by omega⟩ := by
                have h10 := (h1_lt ⟨0, by omega⟩).1; dsimp only at h10; dsimp only [p']; omega
              omega
            subst ht0_eq
            have hsf_0 : M2.SameFace (emb2 (emb1 x0)) (emb2 (M1.t2 ch0)) := by
              have hq_pos : q ⟨0, by omega⟩ - p ⟨0, by omega⟩ < M1.faceLength (emb1 x0) := by rw [h1flx]; omega
              obtain ⟨t1, ht1_sf, ht1_cut⟩ := h2jcls (q ⟨0, by omega⟩ - p ⟨0, by omega⟩) hq_pos
              have ht1_eq : t1 = ⟨0, by omega⟩ := by
                by_contra hne0
                have hgt : (⟨0, by omega⟩ : Fin k).1 < t1.1 := by have := t1.2; omega
                have hlt := ((ht1_cut ⟨0, by omega⟩).mp hgt).2
                have hq0 : q' ⟨0, by omega⟩ < q ⟨0, by omega⟩ - p ⟨0, by omega⟩ := by
                  have h10 := (h1_lt ⟨0, by omega⟩).2; dsimp only at h10; dsimp only [q']; omega
                omega
              subst ht1_eq
              have hstep_n1 : M1.faceStep^[q ⟨0, by omega⟩ - p ⟨0, by omega⟩] (emb1 x0) = M1.t0 (M1.t2 ch0) := by
                have hky0 : M.faceStep^[q ⟨0, by omega⟩ - p ⟨0, by omega⟩] x0 = y0 := by
                  dsimp only [x0, y0]; rw [← Function.iterate_add_apply, show q ⟨0, by omega⟩ - p ⟨0, by omega⟩ + p ⟨0, by omega⟩ = q ⟨0, by omega⟩ by omega]
                have hflx0 : M.faceLength x0 = M.faceLength r :=
                  hM.1.faceLength_eq_of_sameFace (M.toMap.sameFace_faceStep_iterate r _)
                have hne0 : x0 ≠ y0 := fun h => by
                  have := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (by omega : p ⟨0, by omega⟩ < M.faceLength r) hq_lt).mp h; omega
                have hpref := (Map.addEdge_faceStep_prefix hM.1 ⟨q ⟨0, by omega⟩ - p ⟨0, by omega⟩, hky0⟩ hne0
                  (by rw [hflx0]; omega) hky0).2.1
                change (M.toMap.addEdge x0 y0).faceStep^[q ⟨0, by omega⟩ - p ⟨0, by omega⟩] (M.toMap.oldFlag x0) =
                  M.toMap.extT0 (M.toMap.extT2 M.toMap.newFlag2)
                rw [hpref, Map.extT2_new2, Map.extT0_new0]
              rw [hstep_n1, ← h2t0] at ht1_sf
              exact ht0_sf.symm.trans (ht1_sf.trans (M2.toMap.sameFace_t0 _).symm)
            exact ht0_sf.trans hsf_0
          dsimp only [strip, rch]
          have hcs0 : m.castSucc.1 = 0 := hm
          have hsc0 : m.succ.1 ≠ 0 := by simp [Fin.val_succ]
          simp only [hcs0, hsc0, hm, ↓reduceDIte]
          rw [hm0]
          refine ⟨(hy0_unt.2.1 ch0).mpr h1chy, ?_, (h2lab ch0).trans (h1chl1.trans (hlab_a ⟨0, by omega⟩)),
            (h2t0 ch0 ▸ h2lab (M1.t0 ch0)).trans (h1chl2.trans (hlab_b ⟨0, by omega⟩)),
            hy0_unt.2.2.2.2 _ (h1app0 _ _ (hlab_a ⟨0, by omega⟩) (hlab_b ⟨0, by omega⟩))⟩
          exact hsf_t2
        · have hm2 := m.2
          have hmeq : (⟨m.1 - 1 + 1, by omega⟩ : Fin (k + 1)) = m := Fin.ext (by dsimp only; omega)
          have h1 := h2rch ⟨m.1 - 1, by omega⟩
          dsimp only [strip, rch]
          have hcs0 : m.castSucc.1 ≠ 0 := hm
          have hsc0 : m.succ.1 ≠ 0 := by simp [Fin.val_succ]
          simp only [hcs0, hsc0, hm, ↓reduceDIte]
          have hcast_eq : (⟨m.1 - 1, by omega⟩ : Fin k).castSucc = ⟨m.castSucc.1 - 1, by simp [Fin.val_castSucc]⟩ :=
            Fin.ext (by simp [Fin.val_castSucc])
          have hsucc_eq : (⟨m.1 - 1, by omega⟩ : Fin k).succ = ⟨m.succ.1 - 1, by simp [Fin.val_succ]; omega⟩ :=
            Fin.ext (by simp [Fin.val_succ]; omega)
          simpa only [a', b', hmeq, hcast_eq, hsucc_eq] using h1
      · intro j hj
        by_cases hmid0 : p ⟨0, by omega⟩ ≤ j ∧ j < q ⟨0, by omega⟩
        · have hjp_lt : j - p ⟨0, by omega⟩ < M1.faceLength (emb1 x0) := by rw [h1flx]; omega
          obtain ⟨t2, ht2_sf, ht2_cut⟩ := h2jcls (j - p ⟨0, by omega⟩) hjp_lt
          have hstep_eq : M1.faceStep^[j - p ⟨0, by omega⟩] (emb1 x0) = emb1 (M.faceStep^[j] r) := by
            have h := h1pref1 (j - p ⟨0, by omega⟩) (by omega)
            rwa [show p ⟨0, by omega⟩ + (j - p ⟨0, by omega⟩) = j by omega] at h
          rw [hstep_eq] at ht2_sf
          refine ⟨t2.succ, ?_, fun cut => ?_⟩
          · dsimp only [strip]; simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
            exact ht2_sf
          · by_cases hc0 : cut.1 = 0
            · have hc : cut = ⟨0, by omega⟩ := Fin.ext hc0
              rw [hc]; exact ⟨fun _ => hmid0, fun _ => Nat.zero_lt_succ _⟩
            · have hceq : (⟨cut.1 - 1 + 1, by omega⟩ : Fin (k + 1)) = cut := Fin.ext (by dsimp only; omega)
              have hcut2 := ht2_cut ⟨cut.1 - 1, by omega⟩
              dsimp only [p', q'] at hcut2
              simp only [hceq] at hcut2
              have hlt_iff : cut.1 < t2.succ.1 ↔ cut.1 - 1 < t2.1 := by simp only [Fin.val_succ]; omega
              rw [hlt_iff, hcut2]
              have h0_lt := h1_lt ⟨cut.1 - 1, by omega⟩
              simp only [hceq] at h0_lt
              omega
        · refine ⟨⟨0, by omega⟩, (hy0_unt.2.1 _).mpr ((h1fcls j hj).2 hmid0), fun cut => ?_⟩
          simp only [Nat.not_lt_zero, false_iff]
          intro ⟨hc1, hc2⟩
          by_cases hc0 : cut.1 = 0
          · have hc : cut = ⟨0, by omega⟩ := Fin.ext hc0; rw [hc] at hc1 hc2; exact hmid0 ⟨hc1, hc2⟩
          · have hlt := hp_sm ⟨0, by omega⟩ cut (Fin.mk_lt_mk.mpr (by omega))
            have hgt := hq_sa ⟨0, by omega⟩ cut (Fin.mk_lt_mk.mpr (by omega))
            exact hmid0 ⟨le_trans (le_of_lt hlt) hc1, lt_trans hc2 hgt⟩
      · intro z
        rcases h2allz z with ⟨w1, rfl, hw1⟩ | ⟨t2, ht2⟩
        · rcases h1allz w1 with ⟨w, rfl, hw⟩ | hx | hy
          · exact Or.inl ⟨w, rfl, hw⟩
          · exact (hw1 hx).elim
          · exact Or.inr ⟨⟨0, by omega⟩, (hy0_unt.2.1 w1).mpr hy⟩
        · exact Or.inr ⟨t2.succ, by simpa [strip] using ht2⟩
      · intro z
        rcases h2_old_or_ch z with ⟨w1, rfl⟩ | ⟨cut, hcut⟩
        · rcases h1_old_or_ch w1 with ⟨w, rfl⟩ | hch
          · exact Or.inl ⟨w, rfl⟩
          · exact Or.inr ⟨⟨0, by omega⟩, (h2se _ _).mpr hch⟩
        · exact Or.inr ⟨cut.succ, by simpa [rch] using hcut⟩

/-- Add a single parallel chord across the single edge `r → M.faceStep r` (`2 ≤ M.faceLength r`) of
a simple face `r`, producing a 2-gon `faceA = emb r` (containing ONLY `{emb r, emb (M.t0 r), ch, t0 ch}`)
and a complementary face `faceB = emb (M.faceStep r)` containing every other boundary edge of `r`,
together with a `CellRefinement` for any 2-terminal cell `c` with `c.ports = [a, b]`. -/
public theorem addTwoGonChord {M : NodeMap} (hM : M.IsValid) {r : Fin M.F}
    (hSr : M.IsSimpleFace r) (hfl2 : 2 ≤ M.faceLength r)
    {a b : ℕ} (ha : M.lab r = some a) (hb : M.lab (M.faceStep r) = some b) (hab : a ≠ b) :
    ∃ (M' : NodeMap) (emb : Fin M.F → Fin M'.F) (ch : Fin M'.F),
      M'.IsValid ∧ M'.eulerChar = M.eulerChar ∧ (∀ u, M'.IsNode u ↔ M.IsNode u) ∧
      (∀ u, M'.lab (emb u) = M.lab u) ∧
      (∀ u, M'.t0 (emb u) = emb (M.t0 u)) ∧
      (∀ u, M'.t2 (emb u) = emb (M.t2 u)) ∧
      (∀ u v, M'.SameEdge (emb u) (emb v) ↔ M.SameEdge u v) ∧
      (∀ u, ¬ M'.SameEdge ch (emb u)) ∧
      (∀ f, ¬ M.SameFace r f →
        ¬ M'.SameFace (emb r) (emb f) ∧ ¬ M'.SameFace (emb (M.faceStep r)) (emb f) ∧
        (∀ g, M'.SameFace (emb f) (emb g) ↔ M.SameFace f g) ∧
        M'.faceLabs (emb f) = M.faceLabs f ∧
        (M.IsSimpleFace f → M'.IsSimpleFace (emb f)) ∧
        (∀ ps, M.AppearsAround f ps → M'.AppearsAround (emb f) ps)) ∧
      ¬ M'.SameFace (emb r) (emb (M.faceStep r)) ∧
      M'.SameFace (emb (M.faceStep r)) ch ∧
      M'.SameFace (emb r) (M'.t2 ch) ∧
      M'.lab ch = some a ∧ M'.lab (M'.t0 ch) = some b ∧
      (∀ z : Fin M'.F, M'.SameFace (emb r) z ↔
        z = emb r ∨ z = M'.t0 (emb r) ∨ z = M'.t2 ch ∨ z = M'.t0 (M'.t2 ch)) ∧
      (∀ j (hj : j < M.faceLength r), 1 ≤ j → M'.SameFace (emb (M.faceStep r)) (emb (M.faceStep^[j] r))) ∧
      (∀ z : Fin M'.F,
        (∃ w : Fin M.F, z = emb w ∧ ¬ M.SameFace r w) ∨ M'.SameFace (emb r) z ∨ M'.SameFace (emb (M.faceStep r)) z) ∧
      (∀ z : Fin M'.F, (∃ w : Fin M.F, z = emb w) ∨ M'.SameEdge z ch) := by
  have h1lt : 1 < M.faceLength r := by omega
  obtain ⟨hM'v, hM'χ, hN', hlab, ht0, ht2, hse, hch_new, hunt, hnot_sf, hSx, _,
    hfl1, _, _, hcls, hchy, hchx, hchl1, hchl2, _, hallz⟩ :=
    addChord_split_full hM hSr (p := 0) (q := 1) (by omega) h1lt
  let x := M.faceStep^[0] r
  let y := M.faceStep^[1] r
  let M' := addChordNodeMap M x y
  let emb := M.toMap.oldFlag
  let ch : Fin M'.F := M.toMap.newFlag2
  have hnf0 : M.toMap.newFlag0 = M'.t2 ch := by
    have := congrArg M'.t2 (Map.extT2_new0 (M := M.toMap))
    change M'.t2 (M'.t2 M.toMap.newFlag0) = M'.t2 ch at this
    rw [hM'v.1.t2_t2] at this; exact this
  have hnf1 : M.toMap.newFlag1 = M'.t0 (M'.t2 ch) := by
    have := congrArg M'.t0 (Map.extT0_new1 (M := M.toMap))
    change M'.t0 (M'.t0 M.toMap.newFlag1) = M'.t0 M.toMap.newFlag0 at this
    rw [hM'v.1.t0_t0, hnf0] at this; exact this
  have hstep1 : M'.faceStep (emb r) = M.toMap.newFlag1 := by
    have hky : M.faceStep^[1] x = y := rfl
    have hne : x ≠ y := fun h => hab (Option.some.inj (ha.symm.trans ((congrArg M.lab h).trans hb)))
    exact (Map.addEdge_faceStep_prefix hM.1 ⟨1, hky⟩ hne h1lt hky).2.1
  have htwo_gon : ∀ z : Fin M'.F, M'.SameFace (emb r) z ↔
      z = emb r ∨ z = M'.t0 (emb r) ∨ z = M'.t2 ch ∨ z = M'.t0 (M'.t2 ch) := by
    intro z
    constructor
    · intro hsf
      have hfl_r : M'.faceLength (emb r) = 2 := hfl1
      rcases hM'v.1.corner_orbit_split hsf with ⟨ho1, _⟩ | ⟨_, ho2⟩
      · obtain ⟨j, hj, rfl⟩ := hM'v.1.exists_lt_faceLength_of_sameFaceOrbit ho1
        have hj' : j < 2 := by change j < M'.faceLength (emb r) at hj; omega
        have hj2 : j = 0 ∨ j = 1 := by omega
        rcases hj2 with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr (by
            change M'.faceStep^[1] (emb r) = M'.t0 (M'.t2 ch)
            rw [Function.iterate_one, hstep1, hnf1])))
      · obtain ⟨j, hj, hj_eq⟩ := hM'v.1.exists_lt_faceLength_of_sameFaceOrbit ho2
        have hj' : j < 2 := by change j < M'.faceLength (emb r) at hj; omega
        have hz_eq : z = M'.t1 (M'.faceStep^[j] (emb r)) := by
          have := congrArg M'.t1 hj_eq; rw [hM'v.1.t1_t1] at this; exact this.symm
        rw [hz_eq]
        have hj2 : j = 0 ∨ j = 1 := by omega
        rcases hj2 with rfl | rfl
        · have hfl2' : M'.faceStep (M'.faceStep (emb r)) = emb r := by
            have := M'.toMap.faceStep_iterate_faceLength (emb r)
            rwa [hfl_r, Function.iterate_succ_apply', Function.iterate_one] at this
          rw [Function.iterate_zero_apply, ← hfl2']
          unfold Map.faceStep
          rw [hM'v.1.t1_t1]
          exact Or.inr (Or.inr (Or.inl (by
            change M'.t0 (M'.faceStep (emb r)) = M'.t2 ch
            rw [hstep1, hnf1, hM'v.1.t0_t0])))
        · rw [Function.iterate_one]
          unfold Map.faceStep
          rw [hM'v.1.t1_t1]
          exact Or.inr (Or.inl rfl)
    · rintro (rfl | rfl | rfl | rfl)
      · exact M'.toMap.sameFace_refl _
      · exact M'.toMap.sameFace_t0 _
      · exact hchx
      · exact hchx.trans (M'.toMap.sameFace_t0 _)
  exact ⟨M', emb, ch, hM'v, hM'χ, hN', hlab, ht0, ht2, hse, hch_new, hunt, hnot_sf,
    hchy, hchx, hchl1.trans ha, hchl2.trans hb, htwo_gon,
    fun j hj hj1 => (hcls j hj).2 (by omega), hallz, fun z => by
      rcases M.toMap.cases_add4 z with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
      · exact Or.inl ⟨w, rfl⟩
      · exact Or.inr (hnf0 ▸ (M'.toMap.sameEdge_t2 ch).symm)
      · exact Or.inr (hnf1 ▸ ((M'.toMap.sameEdge_t2 ch).trans (M'.toMap.sameEdge_t0 _)).symm)
      · exact Or.inr (M'.toMap.sameEdge_refl ch)
      · exact Or.inr (by
          have hnf3 : M.toMap.newFlag3 = M'.t0 ch := (Map.extT0_new2 (M := M.toMap)).symm
          exact hnf3 ▸ (M'.toMap.sameEdge_t0 ch).symm)⟩

end AddLadderRungs

end Wall

end MinorDecomp
