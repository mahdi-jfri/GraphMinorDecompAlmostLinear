module

public import MinorDecomp.Nest.BandSurface
import all MinorDecomp.Nest.BandSurface

/-!
# The cycle skeletons of the child sphere (Lemma 10.7 for one letter)

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) returns, around the one opening
of a crosscap or a handle, the face cycles `D_1, …, D_{3n+2}` and a child cylinder on `D_{3n+2}`.
The closed inside of `D_{3n+2}` is a cycle of pieces around the opening: for a crosscap four (two
pieces of the annulus, two pieces of the rectangle), for a handle eight. We draw the child sphere by
pasting the pieces into a fixed planar skeleton: the prism over a `k`-gon, with `k = 4` or `k = 8`.
Its faces are the opening, the outside, and one quadrilateral per piece.

This file builds the two prisms as the band skeletons are built in `Nest/BandSurface.lean`: a
base map with explicit involutions, checked by computation, then its edges subdivided by node
lists.

* `letterRing4BaseMap`, `letterRing8BaseMap`: the prisms, closed, with Euler characteristic `2`.
* `letterRing4Skeleton`, `letterRing8Skeleton`: the labelled prisms, with the labels of each face.
-/

namespace MinorDecomp

section Ring4

@[expose] public section

/-- **The cycle skeleton with 4 pieces:** the prism over a 4-gon, 8 vertices, 12 edges
(`Fin 48`), 6 faces. Edge `i < 4` is the inner edge `a_i a_(i+1)`, edge `4 + i` the outer edge
`b_i b_(i+1)`, edge `8 + i` the radial edge `a_i b_i` (indices mod `4`).
* `f_open` (`0`): the inner 4-gon `a_0, …, a_3`,
* `f_top` (`16`): the outer 4-gon `b_0, …, b_3`,
* `f_quad i` (`4 i + 2`): the quadrilateral `a_i, a_(i+1), b_(i+1), b_i`. -/
abbrev letterRing4BaseMap : Map :=
  mkBaseMap 48 (by decide)
    #[13, 4, 32, 38, 1, 8, 36, 42, 5, 12, 40, 46, 9, 0, 44, 34, 29, 20, 33, 39, 17, 24, 37, 43,
      21, 28, 41, 47, 25, 16, 45, 35, 2, 18, 15, 31, 6, 22, 3, 19, 10, 26, 7, 23, 14, 30, 11, 27]
    (by decide)

private def letterRing4VCls : Fin 48 → Fin 8 :=
  arrFin
    #[0, 1, 0, 1, 1, 2, 1, 2, 2, 3, 2, 3, 3, 0, 3, 0, 4, 5, 4, 5, 5, 6, 5, 6, 6, 7, 6, 7, 7, 4,
      7, 4, 0, 4, 0, 4, 1, 5, 1, 5, 2, 6, 2, 6, 3, 7, 3, 7]
    (by decide)

private def letterRing4FCls : Fin 48 → Fin 6 :=
  arrFin
    #[0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 5, 5, 1, 1, 2, 2, 1, 1, 3, 3, 1, 1, 4, 4, 1, 1,
      5, 5, 2, 2, 5, 5, 3, 3, 2, 2, 4, 4, 3, 3, 5, 5, 4, 4]
    (by decide)

theorem letterRing4BaseMap_isClosed : letterRing4BaseMap.IsClosed := by
  let par : Fin 48 → Fin 48 :=
    arrFin
      #[0, 0, 0, 1, 1, 4, 4, 5, 5, 12, 8, 9, 13, 0, 12, 13, 18, 19, 33, 39, 22, 23, 37, 43, 26,
        27, 41, 47, 30, 31, 45, 35, 2, 32, 15, 34, 6, 36, 3, 38, 10, 40, 7, 42, 14, 44, 11, 46]
      (by decide)
  let dist : Fin 48 → ℕ := fun z =>
    #[0, 1, 1, 2, 2, 3, 3, 4, 4, 3, 5, 4, 2, 1, 3, 2, 5, 6, 4, 5, 7, 8, 6, 7, 9, 8, 8, 7, 7, 6,
      6, 5, 2, 3, 3, 4, 4, 5, 3, 4, 6, 7, 5, 6, 4, 5, 5, 6].getD z.1 0
  have hinv : ∀ z : Fin 48,
      letterRing4BaseMap.t0 (letterRing4BaseMap.t0 z) = z ∧
      letterRing4BaseMap.t1 (letterRing4BaseMap.t1 z) = z ∧
      letterRing4BaseMap.t2 (letterRing4BaseMap.t2 z) = z := by decide
  have hne : ∀ z : Fin 48,
      letterRing4BaseMap.t0 z ≠ z ∧ letterRing4BaseMap.t1 z ≠ z ∧
          letterRing4BaseMap.t2 z ≠ z := by decide
  have hcomm : ∀ z : Fin 48,
      letterRing4BaseMap.t0 (letterRing4BaseMap.t2 z) =
          letterRing4BaseMap.t2 (letterRing4BaseMap.t0 z) ∧
      letterRing4BaseMap.t0 z ≠ letterRing4BaseMap.t2 z := by decide
  have hroot : ∀ z : Fin 48, dist z = 0 → z = ⟨0, by decide⟩ := by decide
  have hstep : ∀ z : Fin 48, dist z ≠ 0 →
      (par z = letterRing4BaseMap.t0 z ∨ par z = letterRing4BaseMap.t1 z ∨
          par z = letterRing4BaseMap.t2 z) ∧
      dist (par z) < dist z := by decide
  refine ⟨by decide, hinv, hne, hcomm, fun a b => ?_⟩
  have hto : ∀ z : Fin letterRing4BaseMap.F, Relation.EqvGen letterRing4BaseMap.step z ⟨0,
      by decide⟩ :=
    eqvGen_to_root (fun _ => ⟨0, by decide⟩) par dist hroot (fun z hz => by
      obtain ⟨hs, hlt⟩ := hstep z hz
      exact ⟨by
        rcases hs with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h), rfl, hlt⟩)
  exact Relation.EqvGen.trans _ ⟨0, by decide⟩ _ (hto a) (hto b).symm

private lemma letterRing4BaseMap_vStep_quot :
    Nat.card (Quot letterRing4BaseMap.vStep) = 8 ∧
    ∀ a b : Fin letterRing4BaseMap.F, letterRing4BaseMap.SameVertex a b ↔ letterRing4VCls a =
        letterRing4VCls b := by
  let rep : Fin 8 → Fin 48 := arrFin #[0, 1, 5, 9, 16, 17, 21, 25] (by decide)
  let par : Fin 48 → Fin 48 :=
    arrFin
      #[0, 1, 0, 1, 1, 5, 4, 5, 5, 9, 8, 9, 9, 0, 12, 13, 16, 17, 16, 17, 17, 21, 20, 21, 21, 25,
        24, 25, 25, 16, 28, 29, 2, 18, 15, 31, 6, 22, 3, 19, 10, 26, 7, 23, 14, 30, 11, 27]
      (by decide)
  let dist : Fin 48 → ℕ := fun z =>
    #[0, 0, 1, 1, 1, 0, 2, 1, 1, 0, 2, 1, 1, 1, 2, 2, 0, 0, 1, 1, 1, 0, 2, 1, 1, 0, 2, 1, 1, 1,
      2, 2, 2, 2, 3, 3, 3, 3, 2, 2, 3, 3, 2, 2, 3, 3, 2, 2].getD z.1 0
  have hrep : ∀ i : Fin 8, letterRing4VCls (rep i) = i := by decide
  have hinv1 : ∀ a : Fin 48, letterRing4VCls (letterRing4BaseMap.t1 a) = letterRing4VCls a ∧
      letterRing4VCls (letterRing4BaseMap.t2 a) = letterRing4VCls a := by decide
  have h0 : ∀ z : Fin 48, dist z = 0 → z = rep (letterRing4VCls z) := by decide
  have hst : ∀ z : Fin 48, dist z ≠ 0 →
      (par z = letterRing4BaseMap.t1 z ∨ par z = letterRing4BaseMap.t2 z) ∧
          dist (par z) < dist z := by decide
  exact quot_cls_of_forest letterRing4VCls rep par dist hrep
    (fun a b hab => by
      rcases hab with rfl | rfl
      · exact (hinv1 a).1.symm
      · exact (hinv1 a).2.symm)
    h0 (fun z hz => let ⟨hs, hlt⟩ := hst z hz; ⟨hs, hlt⟩)

private lemma letterRing4BaseMap_fStep_quot :
    Nat.card (Quot letterRing4BaseMap.fStep) = 6 ∧
    ∀ a b : Fin letterRing4BaseMap.F, letterRing4BaseMap.SameFace a b ↔ letterRing4FCls a =
        letterRing4FCls b := by
  let rep : Fin 6 → Fin 48 := arrFin #[0, 16, 2, 6, 10, 14] (by decide)
  let par : Fin 48 → Fin 48 :=
    arrFin
      #[0, 0, 2, 2, 1, 4, 6, 6, 5, 12, 10, 10, 13, 0, 14, 14, 16, 16, 33, 39, 17, 20, 37, 43, 21,
        28, 41, 47, 29, 16, 45, 35, 2, 32, 15, 34, 6, 36, 3, 38, 10, 40, 7, 42, 14, 44, 11, 46]
      (by decide)
  let dist : Fin 48 → ℕ := fun z =>
    #[0, 1, 0, 1, 2, 3, 0, 1, 4, 3, 0, 1, 2, 1, 0, 1, 0, 1, 3, 4, 2, 3, 3, 4, 4, 3, 3, 4, 2, 1,
      3, 4, 1, 2, 2, 3, 1, 2, 2, 3, 1, 2, 2, 3, 1, 2, 2, 3].getD z.1 0
  have hrep : ∀ i : Fin 6, letterRing4FCls (rep i) = i := by decide
  have hinv1 : ∀ a : Fin 48, letterRing4FCls (letterRing4BaseMap.t0 a) = letterRing4FCls a ∧
      letterRing4FCls (letterRing4BaseMap.t1 a) = letterRing4FCls a := by decide
  have h0 : ∀ z : Fin 48, dist z = 0 → z = rep (letterRing4FCls z) := by decide
  have hst : ∀ z : Fin 48, dist z ≠ 0 →
      (par z = letterRing4BaseMap.t0 z ∨ par z = letterRing4BaseMap.t1 z) ∧
          dist (par z) < dist z := by decide
  exact quot_cls_of_forest letterRing4FCls rep par dist hrep
    (fun a b hab => by
      rcases hab with rfl | rfl
      · exact (hinv1 a).1.symm
      · exact (hinv1 a).2.symm)
    h0 (fun z hz => let ⟨hs, hlt⟩ := hst z hz; ⟨hs, hlt⟩)

theorem letterRing4BaseMap_eulerChar : letterRing4BaseMap.eulerChar = 2 := by
  have hE : Nat.card (Quot letterRing4BaseMap.eStep) = 12 := by
    have hF := letterRing4BaseMap.F_eq_four_mul_edges letterRing4BaseMap_isClosed
    change 48 = 4 * Nat.card (Quot letterRing4BaseMap.eStep) at hF
    omega
  unfold Map.eulerChar
  rw [letterRing4BaseMap_vStep_quot.1, hE, letterRing4BaseMap_fStep_quot.1]
  rfl

private lemma letterRing4BaseMap_faces :
    letterRing4BaseMap.IsSimpleFace ⟨0, by decide⟩ ∧
    letterRing4BaseMap.IsSimpleFace ⟨16, by decide⟩ ∧
    letterRing4BaseMap.IsSimpleFace ⟨2, by decide⟩ ∧
    letterRing4BaseMap.IsSimpleFace ⟨6, by decide⟩ ∧
    letterRing4BaseMap.IsSimpleFace ⟨10, by decide⟩ ∧
    letterRing4BaseMap.IsSimpleFace ⟨14, by decide⟩ ∧
    letterRing4BaseMap.faceFlags ⟨0, by decide⟩ =
      [⟨0, by decide⟩, ⟨4, by decide⟩, ⟨8, by decide⟩, ⟨12, by decide⟩] ∧
    letterRing4BaseMap.faceFlags ⟨16, by decide⟩ =
      [⟨16, by decide⟩, ⟨20, by decide⟩, ⟨24, by decide⟩, ⟨28, by decide⟩] ∧
    letterRing4BaseMap.faceFlags ⟨2, by decide⟩ =
      [⟨2, by decide⟩, ⟨38, by decide⟩, ⟨19, by decide⟩, ⟨33, by decide⟩] ∧
    letterRing4BaseMap.faceFlags ⟨6, by decide⟩ =
      [⟨6, by decide⟩, ⟨42, by decide⟩, ⟨23, by decide⟩, ⟨37, by decide⟩] ∧
    letterRing4BaseMap.faceFlags ⟨10, by decide⟩ =
      [⟨10, by decide⟩, ⟨46, by decide⟩, ⟨27, by decide⟩, ⟨41, by decide⟩] ∧
    letterRing4BaseMap.faceFlags ⟨14, by decide⟩ =
      [⟨14, by decide⟩, ⟨34, by decide⟩, ⟨31, by decide⟩, ⟨45, by decide⟩] := by
  have hfl0 : letterRing4BaseMap.faceLength ⟨0, by decide⟩ = 4 :=
    minimalPeriod_eq_of_fin (by decide) (by decide) (by decide)
  have hfl16 : letterRing4BaseMap.faceLength ⟨16, by decide⟩ = 4 :=
    minimalPeriod_eq_of_fin (by decide) (by decide) (by decide)
  have hfl2 : letterRing4BaseMap.faceLength ⟨2, by decide⟩ = 4 :=
    minimalPeriod_eq_of_fin (by decide) (by decide) (by decide)
  have hfl6 : letterRing4BaseMap.faceLength ⟨6, by decide⟩ = 4 :=
    minimalPeriod_eq_of_fin (by decide) (by decide) (by decide)
  have hfl10 : letterRing4BaseMap.faceLength ⟨10, by decide⟩ = 4 :=
    minimalPeriod_eq_of_fin (by decide) (by decide) (by decide)
  have hfl14 : letterRing4BaseMap.faceLength ⟨14, by decide⟩ = 4 :=
    minimalPeriod_eq_of_fin (by decide) (by decide) (by decide)
  refine ⟨isSimpleFace_of_cls letterRing4BaseMap_vStep_quot.2 letterRing4BaseMap_fStep_quot.2 hfl0
      (by decide)
      (by decide),
    isSimpleFace_of_cls letterRing4BaseMap_vStep_quot.2 letterRing4BaseMap_fStep_quot.2 hfl16 (by
        decide)
      (by decide),
    isSimpleFace_of_cls letterRing4BaseMap_vStep_quot.2 letterRing4BaseMap_fStep_quot.2 hfl2 (by
        decide)
      (by decide),
    isSimpleFace_of_cls letterRing4BaseMap_vStep_quot.2 letterRing4BaseMap_fStep_quot.2 hfl6 (by
        decide)
      (by decide),
    isSimpleFace_of_cls letterRing4BaseMap_vStep_quot.2 letterRing4BaseMap_fStep_quot.2 hfl10 (by
        decide)
      (by decide),
    isSimpleFace_of_cls letterRing4BaseMap_vStep_quot.2 letterRing4BaseMap_fStep_quot.2 hfl14 (by
        decide)
      (by decide),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold Map.faceFlags; rw [hfl0]; decide
  · unfold Map.faceFlags; rw [hfl16]; decide
  · unfold Map.faceFlags; rw [hfl2]; decide
  · unfold Map.faceFlags; rw [hfl6]; decide
  · unfold Map.faceFlags; rw [hfl10]; decide
  · unfold Map.faceFlags; rw [hfl14]; decide

end

end Ring4

section Ring4Skeleton

public section

private def letterRing4FRep : Fin 6 → Fin 48 := arrFin #[0, 16, 2, 6, 10, 14] (by decide)

private lemma letterRing4_edgeFlags : ∀ a b : Fin 12, a ≠ b →
    let fa : Fin 48 := ⟨4 * a.1, by have := a.2; omega⟩
    let fb : Fin 48 := ⟨4 * b.1, by have := b.2; omega⟩
    fa ≠ fb ∧ fa ≠ letterRing4BaseMap.t0 fb ∧ fa ≠ letterRing4BaseMap.t2 fb ∧
      fa ≠ letterRing4BaseMap.t0 (letterRing4BaseMap.t2 fb) := by decide

private lemma letterRing4_flagArith :
    (∀ z : Fin 48, (letterRing4BaseMap.t0 z).1 / 4 = z.1 / 4) ∧
    (∀ z : Fin 48, (letterRing4BaseMap.t2 z).1 / 4 = z.1 / 4) ∧
    (∀ z : Fin 48, z.1 % 4 = 0 → (letterRing4BaseMap.t0 z).1 = z.1 + 1) ∧
    (∀ z : Fin 48, z.1 % 4 = 0 → (letterRing4BaseMap.t2 z).1 = z.1 + 2) ∧
    (∀ z : Fin 48, z.1 % 4 = 0 → (letterRing4BaseMap.t0 (letterRing4BaseMap.t2 z)).1 =
        z.1 + 3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

private lemma letterRing4_repCls :
    ∀ i j : Fin 6, letterRing4FCls (letterRing4FRep i) = letterRing4FCls (letterRing4FRep j) → i =
        j := by decide

private lemma letterRing4_cover : ∀ w : Fin 48, ∃ i : Fin 6, letterRing4FCls (letterRing4FRep i) =
    letterRing4FCls w := by
  decide


/-- **The cycle skeleton with 4 pieces, labelled:** `letterRing4BaseMap` with the corners `a_i`
(inner) and `b_i` (outer), and the inner, outer and radial edges subdivided by the node lists
`inI i`, `inO i` and `inR i` (all distinct). The result is a valid sphere. Its faces are `fs 0`
(the opening, around the `a_i`), `fs 1` (the outside, around the `b_i`) and `fs (2 + i)` (the
quadrilateral `i`), each simple, pairwise distinct, and covering every flag. -/
theorem letterRing4Skeleton (a0 a1 a2 a3 b0 b1 b2 b3 : ℕ)
    (inI0 inI1 inI2 inI3 inO0 inO1 inO2 inO3 inR0 inR1 inR2 inR3 : List ℕ)
    (hnd : ([a0, a1, a2, a3, b0, b1, b2,
        b3] ++ inI0 ++ inI1 ++ inI2 ++ inI3 ++ inO0 ++ inO1 ++ inO2 ++ inO3 ++ inR0 ++ inR1 ++
            inR2 ++ inR3).Nodup) :
    ∃ (B : NodeMap) (fs : Fin 6 → Fin B.F),
      B.IsValid ∧ B.eulerChar = 2 ∧
      (∀ v, B.IsNode v ↔ v ∈ [a0, a1, a2, a3, b0, b1, b2,
          b3] ++ inI0 ++ inI1 ++ inI2 ++ inI3 ++ inO0 ++ inO1 ++ inO2 ++ inO3 ++ inR0 ++ inR1 ++
              inR2 ++ inR3) ∧
      (∀ i, B.IsSimpleFace (fs i)) ∧
      (∀ i j, B.SameFace (fs i) (fs j) → i = j) ∧
      (∀ z : Fin B.F, ∃ i, B.SameFace (fs i) z) ∧
      B.faceLabs (fs 0) =
        ([a0] ++ inI0 ++ [a1] ++ inI1 ++ [a2] ++ inI2 ++ [a3] ++ inI3).map some ∧
      B.faceLabs (fs 1) =
        ([b0] ++ inO0 ++ [b1] ++ inO1 ++ [b2] ++ inO2 ++ [b3] ++ inO3).map some ∧
      B.faceLabs (fs 2) =
        ([a0] ++ inI0 ++ [a1] ++ inR1 ++ [b1] ++ inO0.reverse ++ [b0] ++ inR0.reverse).map some ∧
      B.faceLabs (fs 3) =
        ([a1] ++ inI1 ++ [a2] ++ inR2 ++ [b2] ++ inO1.reverse ++ [b1] ++ inR1.reverse).map some ∧
      B.faceLabs (fs 4) =
        ([a2] ++ inI2 ++ [a3] ++ inR3 ++ [b3] ++ inO2.reverse ++ [b2] ++ inR2.reverse).map some ∧
      B.faceLabs (fs 5) =
        ([a3] ++ inI3 ++ [a0] ++ inR0 ++ [b0] ++ inO3.reverse ++ [b3] ++ inR3.reverse).map some :=
            by
  let cornersL : List ℕ := [a0, a1, a2, a3, b0, b1, b2, b3]
  let restL : List ℕ :=
      inI0 ++ inI1 ++ inI2 ++ inI3 ++ inO0 ++ inO1 ++ inO2 ++ inO3 ++ inR0 ++ inR1 ++ inR2 ++ inR3
  have hnd' : (cornersL ++ restL).Nodup := by simpa [cornersL, restL, List.append_assoc] using hnd
  obtain ⟨hc_nd, hrest_nd, hcr_disj⟩ := list_nodup_append_disj hnd'
  let corners : Fin 8 → ℕ := fun i => cornersL[i.1]'i.2
  have hcinj : Function.Injective corners := fun i j hij =>
    Fin.ext ((List.Nodup.getElem_inj_iff hc_nd).mp hij)
  let M0 := mkBaseNodeMap letterRing4BaseMap letterRing4VCls corners
  have hM0 : M0.IsValid :=
    mkBaseNodeMap_isValid letterRing4BaseMap_isClosed letterRing4VCls
        letterRing4BaseMap_vStep_quot.2 corners hcinj
  have hM0_node : ∀ v, M0.IsNode v ↔ v ∈ cornersL := by
    intro v; constructor
    · rintro ⟨z, hz⟩
      simp only [M0, Option.some.injEq] at hz
      rw [← hz]; exact List.getElem_mem (letterRing4VCls z).2
    · intro hv
      simp only [cornersL, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨(⟨0, by decide⟩ : Fin 48), rfl⟩
      · exact ⟨(⟨1, by decide⟩ : Fin 48), rfl⟩
      · exact ⟨(⟨5, by decide⟩ : Fin 48), rfl⟩
      · exact ⟨(⟨9, by decide⟩ : Fin 48), rfl⟩
      · exact ⟨(⟨16, by decide⟩ : Fin 48), rfl⟩
      · exact ⟨(⟨17, by decide⟩ : Fin 48), rfl⟩
      · exact ⟨(⟨21, by decide⟩ : Fin 48), rfl⟩
      · exact ⟨(⟨25, by decide⟩ : Fin 48), rfl⟩
  let edges : List (Fin M0.F × List ℕ) :=
    [((⟨0, by decide⟩ : Fin 48), inI0), ((⟨4, by decide⟩ : Fin 48), inI1),
      ((⟨8, by decide⟩ : Fin 48), inI2), ((⟨12, by decide⟩ : Fin 48), inI3),
      ((⟨16, by decide⟩ : Fin 48), inO0), ((⟨20, by decide⟩ : Fin 48), inO1),
      ((⟨24, by decide⟩ : Fin 48), inO2), ((⟨28, by decide⟩ : Fin 48), inO3),
      ((⟨32, by decide⟩ : Fin 48), inR0), ((⟨36, by decide⟩ : Fin 48), inR1),
      ((⟨40, by decide⟩ : Fin 48), inR2), ((⟨44, by decide⟩ : Fin 48), inR3)]
  have hflat : edges.flatMap Prod.snd = restL := by simp [edges, restL, List.append_assoc]
  have hnd_e : (edges.flatMap Prod.snd).Nodup := hflat ▸ hrest_nd
  have hfr_e : ∀ p ∈ edges, ∀ v ∈ p.2, ¬ M0.IsNode v := by
    intro p hp v hv hn
    exact hcr_disj v ((hM0_node v).mp hn) (by rw [← hflat, List.mem_flatMap]; exact ⟨p, hp, hv⟩)
  have hidx : ∀ i : Fin edges.length,
      edges[i].1 = (⟨4 * i.1, by have hi := i.2; change i.1 < 12 at hi; omega⟩ : Fin 48) := by
    intro i; fin_cases i <;> rfl
  have hdisj_e : ∀ i j : Fin edges.length, i ≠ j →
      edges[i].1 ≠ edges[j].1 ∧ edges[i].1 ≠ M0.t0 edges[j].1 ∧
      edges[i].1 ≠ M0.t2 edges[j].1 ∧ edges[i].1 ≠ M0.t0 (M0.t2 edges[j].1) := by
    intro i j hij
    rw [hidx i, hidx j]
    exact letterRing4_edgeFlags ⟨i.1, i.2⟩ ⟨j.1, j.2⟩ (fun h => hij (Fin.ext (Fin.mk.inj h)))
  obtain ⟨hV, hχ, _, hN, _, hSF, _, _, _⟩ := subEdgesUpTo_props M0 hM0 edges hnd_e hfr_e hdisj_e
  obtain ⟨hS0_0, hS0_16, hS0_2, hS0_6, hS0_10, hS0_14,
    hfl0_0, hfl0_16, hfl0_2, hfl0_6, hfl0_10, hfl0_14⟩ := letterRing4BaseMap_faces
  obtain ⟨hS_0, hL_0⟩ :=
    subEdgesUpTo_faceLabs M0 hM0 edges hnd_e hfr_e hdisj_e (⟨0, by decide⟩ : Fin 48) hS0_0
  obtain ⟨hS_16, hL_16⟩ :=
    subEdgesUpTo_faceLabs M0 hM0 edges hnd_e hfr_e hdisj_e (⟨16, by decide⟩ : Fin 48) hS0_16
  obtain ⟨hS_2, hL_2⟩ :=
    subEdgesUpTo_faceLabs M0 hM0 edges hnd_e hfr_e hdisj_e (⟨2, by decide⟩ : Fin 48) hS0_2
  obtain ⟨hS_6, hL_6⟩ :=
    subEdgesUpTo_faceLabs M0 hM0 edges hnd_e hfr_e hdisj_e (⟨6, by decide⟩ : Fin 48) hS0_6
  obtain ⟨hS_10, hL_10⟩ :=
    subEdgesUpTo_faceLabs M0 hM0 edges hnd_e hfr_e hdisj_e (⟨10, by decide⟩ : Fin 48) hS0_10
  obtain ⟨hS_14, hL_14⟩ :=
    subEdgesUpTo_faceLabs M0 hM0 edges hnd_e hfr_e hdisj_e (⟨14, by decide⟩ : Fin 48) hS0_14
  have hidx_e : ∀ i : Fin edges.length, edges[i].1.1 = 4 * i.1 := by
    intro i; fin_cases i <;> rfl
  obtain ⟨ht0_div, ht2_div, ht0_v, ht2_v, ht02_v⟩ := letterRing4_flagArith
  let res := subEdgesUpTo M0 edges
  let rep : Fin 6 → Fin 48 := letterRing4FRep
  have hrep_cls := letterRing4_repCls
  have hcover := letterRing4_cover
  refine ⟨res.1, fun i => res.2 (rep i), hV, hχ.trans letterRing4BaseMap_eulerChar,
    fun v => by
      rw [hN v, hM0_node, hflat]
      simp [cornersL, restL, List.mem_append, List.append_assoc, or_assoc],
    fun i => ?_,
        fun i j h => hrep_cls i j ((letterRing4BaseMap_fStep_quot.2 _ _).mp ((hSF _ _).mp h)),
    fun z => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · fin_cases i
    · exact hS_0
    · exact hS_16
    · exact hS_2
    · exact hS_6
    · exact hS_10
    · exact hS_14
  · obtain ⟨u, hu⟩ := subEdgesUpTo_face_cover M0 hM0 edges hnd_e hfr_e hdisj_e z
    obtain ⟨i, hi⟩ := hcover u
    exact ⟨i, ((hSF _ _).mpr ((letterRing4BaseMap_fStep_quot.2 _ _).mpr hi)).trans hu⟩
  · change res.1.faceLabs (res.2 (⟨0, by decide⟩ : Fin 48)) = _
    rw [hL_0, hfl0_0]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨0, by decide⟩ : Fin 48) 0
        (by show 0 < 12; decide) (Or.inl rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨4, by decide⟩ : Fin 48) 1
        (by show 1 < 12; decide) (Or.inl rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨8, by decide⟩ : Fin 48) 2
        (by show 2 < 12; decide) (Or.inl rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨12, by decide⟩ : Fin 48) 3
        (by show 3 < 12; decide) (Or.inl rfl)]
    simp [M0, edges, corners, cornersL, List.append_assoc]
    repeat (first | exact rfl | constructor)
  · change res.1.faceLabs (res.2 (⟨16, by decide⟩ : Fin 48)) = _
    rw [hL_16, hfl0_16]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨16, by decide⟩ : Fin 48) 4
        (by show 4 < 12; decide) (Or.inl rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨20, by decide⟩ : Fin 48) 5
        (by show 5 < 12; decide) (Or.inl rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨24, by decide⟩ : Fin 48) 6
        (by show 6 < 12; decide) (Or.inl rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨28, by decide⟩ : Fin 48) 7
        (by show 7 < 12; decide) (Or.inl rfl)]
    simp [M0, edges, corners, cornersL, List.append_assoc]
    repeat (first | exact rfl | constructor)
  · change res.1.faceLabs (res.2 (⟨2, by decide⟩ : Fin 48)) = _
    rw [hL_2, hfl0_2]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨2, by decide⟩ : Fin 48) 0
        (by show 0 < 12; decide) (Or.inr rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨38, by decide⟩ : Fin 48) 9
        (by show 9 < 12; decide) (Or.inr rfl),
      expandFlag_bwd M0 edges hidx_e ht0_div ht2_div ht0_v ht2_v ht02_v (⟨19, by decide⟩ : Fin 48)
        4 (by show 4 < 12; decide) (Or.inr rfl),
      expandFlag_bwd M0 edges hidx_e ht0_div ht2_div ht0_v ht2_v ht02_v (⟨33, by decide⟩ : Fin 48)
        8 (by show 8 < 12; decide) (Or.inl rfl)]
    simp [M0, edges, corners, cornersL, List.append_assoc]
    repeat (first | exact rfl | constructor)
  · change res.1.faceLabs (res.2 (⟨6, by decide⟩ : Fin 48)) = _
    rw [hL_6, hfl0_6]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨6, by decide⟩ : Fin 48) 1
        (by show 1 < 12; decide) (Or.inr rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨42, by decide⟩ : Fin 48) 10
        (by show 10 < 12; decide) (Or.inr rfl),
      expandFlag_bwd M0 edges hidx_e ht0_div ht2_div ht0_v ht2_v ht02_v (⟨23, by decide⟩ : Fin 48)
        5 (by show 5 < 12; decide) (Or.inr rfl),
      expandFlag_bwd M0 edges hidx_e ht0_div ht2_div ht0_v ht2_v ht02_v (⟨37, by decide⟩ : Fin 48)
        9 (by show 9 < 12; decide) (Or.inl rfl)]
    simp [M0, edges, corners, cornersL, List.append_assoc]
    repeat (first | exact rfl | constructor)
  · change res.1.faceLabs (res.2 (⟨10, by decide⟩ : Fin 48)) = _
    rw [hL_10, hfl0_10]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨10, by decide⟩ : Fin 48) 2
        (by show 2 < 12; decide) (Or.inr rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨46, by decide⟩ : Fin 48) 11
        (by show 11 < 12; decide) (Or.inr rfl),
      expandFlag_bwd M0 edges hidx_e ht0_div ht2_div ht0_v ht2_v ht02_v (⟨27, by decide⟩ : Fin 48)
        6 (by show 6 < 12; decide) (Or.inr rfl),
      expandFlag_bwd M0 edges hidx_e ht0_div ht2_div ht0_v ht2_v ht02_v (⟨41, by decide⟩ : Fin 48)
        10 (by show 10 < 12; decide) (Or.inl rfl)]
    simp [M0, edges, corners, cornersL, List.append_assoc]
    repeat (first | exact rfl | constructor)
  · change res.1.faceLabs (res.2 (⟨14, by decide⟩ : Fin 48)) = _
    rw [hL_14, hfl0_14]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨14, by decide⟩ : Fin 48) 3
        (by show 3 < 12; decide) (Or.inr rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨34, by decide⟩ : Fin 48) 8
        (by show 8 < 12; decide) (Or.inr rfl),
      expandFlag_bwd M0 edges hidx_e ht0_div ht2_div ht0_v ht2_v ht02_v (⟨31, by decide⟩ : Fin 48)
        7 (by show 7 < 12; decide) (Or.inr rfl),
      expandFlag_bwd M0 edges hidx_e ht0_div ht2_div ht0_v ht2_v ht02_v (⟨45, by decide⟩ : Fin 48)
        11 (by show 11 < 12; decide) (Or.inl rfl)]
    simp [M0, edges, corners, cornersL, List.append_assoc]
    repeat (first | exact rfl | constructor)

end

end Ring4Skeleton

section Ring8

@[expose] public section

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- **The cycle skeleton with 8 pieces:** the prism over a 8-gon, 16 vertices, 24 edges
(`Fin 96`), 10 faces. Edge `i < 8` is the inner edge `a_i a_(i+1)`, edge `8 + i` the outer edge
`b_i b_(i+1)`, edge `16 + i` the radial edge `a_i b_i` (indices mod `8`).
* `f_open` (`0`): the inner 8-gon `a_0, …, a_7`,
* `f_top` (`32`): the outer 8-gon `b_0, …, b_7`,
* `f_quad i` (`4 i + 2`): the quadrilateral `a_i, a_(i+1), b_(i+1), b_i`. -/
abbrev letterRing8BaseMap : Map :=
  mkBaseMap 96 (by decide)
    #[29, 4, 64, 70, 1, 8, 68, 74, 5, 12, 72, 78, 9, 16, 76, 82, 13, 20, 80, 86, 17, 24, 84, 90,
      21, 28, 88, 94, 25, 0, 92, 66, 61, 36, 65, 71, 33, 40, 69, 75, 37, 44, 73, 79, 41, 48, 77,
      83, 45, 52, 81, 87, 49, 56, 85, 91, 53, 60, 89, 95, 57, 32, 93, 67, 2, 34, 31, 63, 6, 38,
      3, 35, 10, 42, 7, 39, 14, 46, 11, 43, 18, 50, 15, 47, 22, 54, 19, 51, 26, 58, 23, 55, 30,
      62, 27, 59]
    (by decide)

set_option maxRecDepth 20000 in
private def letterRing8VCls : Fin 96 → Fin 16 :=
  arrFin
    #[0, 1, 0, 1, 1, 2, 1, 2, 2, 3, 2, 3, 3, 4, 3, 4, 4, 5, 4, 5, 5, 6, 5, 6, 6, 7, 6, 7, 7, 0,
      7, 0, 8, 9, 8, 9, 9, 10, 9, 10, 10, 11, 10, 11, 11, 12, 11, 12, 12, 13, 12, 13, 13, 14, 13,
      14, 14, 15, 14, 15, 15, 8, 15, 8, 0, 8, 0, 8, 1, 9, 1, 9, 2, 10, 2, 10, 3, 11, 3, 11, 4,
      12, 4, 12, 5, 13, 5, 13, 6, 14, 6, 14, 7, 15, 7, 15]
    (by decide)

set_option maxRecDepth 20000 in
private def letterRing8FCls : Fin 96 → Fin 10 :=
  arrFin
    #[0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 5, 5, 0, 0, 6, 6, 0, 0, 7, 7, 0, 0, 8, 8, 0, 0,
      9, 9, 1, 1, 2, 2, 1, 1, 3, 3, 1, 1, 4, 4, 1, 1, 5, 5, 1, 1, 6, 6, 1, 1, 7, 7, 1, 1, 8, 8,
      1, 1, 9, 9, 2, 2, 9, 9, 3, 3, 2, 2, 4, 4, 3, 3, 5, 5, 4, 4, 6, 6, 5, 5, 7, 7, 6, 6, 8, 8,
      7, 7, 9, 9, 8, 8]
    (by decide)

set_option maxRecDepth 20000 in
theorem letterRing8BaseMap_isClosed : letterRing8BaseMap.IsClosed := by
  let par : Fin 96 → Fin 96 :=
    arrFin
      #[0, 0, 0, 1, 1, 4, 4, 5, 5, 8, 8, 9, 9, 12, 12, 13, 13, 20, 16, 17, 21, 24, 20, 21, 25,
        28, 24, 25, 29, 0, 28, 29, 34, 35, 65, 71, 38, 39, 69, 75, 42, 43, 73, 79, 46, 47, 77,
        83, 50, 51, 81, 87, 54, 55, 85, 91, 58, 59, 89, 95, 62, 63, 93, 67, 2, 64, 31, 66, 6, 68,
        3, 70, 10, 72, 7, 74, 14, 76, 11, 78, 18, 80, 15, 82, 22, 84, 19, 86, 26, 88, 23, 90, 30,
        92, 27, 94]
      (by decide)
  let dist : Fin 96 → ℕ := fun z =>
    #[0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 7, 9, 8, 6, 5, 7, 6, 4, 3, 5, 4, 2, 1,
      3, 2, 5, 6, 4, 5, 7, 8, 6, 7, 9, 10, 8, 9, 11, 12, 10, 11, 13, 12, 12, 11, 11, 10, 10, 9,
      9, 8, 8, 7, 7, 6, 6, 5, 2, 3, 3, 4, 4, 5, 3, 4, 6, 7, 5, 6, 8, 9, 7, 8, 10, 11, 9, 10, 8,
      9, 9, 10, 6, 7, 7, 8, 4, 5, 5, 6].getD z.1 0
  have hinv : ∀ z : Fin 96,
      letterRing8BaseMap.t0 (letterRing8BaseMap.t0 z) = z ∧
      letterRing8BaseMap.t1 (letterRing8BaseMap.t1 z) = z ∧
      letterRing8BaseMap.t2 (letterRing8BaseMap.t2 z) = z := by decide
  have hne : ∀ z : Fin 96,
      letterRing8BaseMap.t0 z ≠ z ∧ letterRing8BaseMap.t1 z ≠ z ∧
          letterRing8BaseMap.t2 z ≠ z := by decide
  have hcomm : ∀ z : Fin 96,
      letterRing8BaseMap.t0 (letterRing8BaseMap.t2 z) =
          letterRing8BaseMap.t2 (letterRing8BaseMap.t0 z) ∧
      letterRing8BaseMap.t0 z ≠ letterRing8BaseMap.t2 z := by decide
  have hroot : ∀ z : Fin 96, dist z = 0 → z = ⟨0, by decide⟩ := by decide
  have hstep : ∀ z : Fin 96, dist z ≠ 0 →
      (par z = letterRing8BaseMap.t0 z ∨ par z = letterRing8BaseMap.t1 z ∨
          par z = letterRing8BaseMap.t2 z) ∧
      dist (par z) < dist z := by decide
  refine ⟨by decide, hinv, hne, hcomm, fun a b => ?_⟩
  have hto : ∀ z : Fin letterRing8BaseMap.F, Relation.EqvGen letterRing8BaseMap.step z ⟨0,
      by decide⟩ :=
    eqvGen_to_root (fun _ => ⟨0, by decide⟩) par dist hroot (fun z hz => by
      obtain ⟨hs, hlt⟩ := hstep z hz
      exact ⟨by
        rcases hs with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h), rfl, hlt⟩)
  exact Relation.EqvGen.trans _ ⟨0, by decide⟩ _ (hto a) (hto b).symm

set_option maxRecDepth 20000 in
private lemma letterRing8BaseMap_vStep_quot :
    Nat.card (Quot letterRing8BaseMap.vStep) = 16 ∧
    ∀ a b : Fin letterRing8BaseMap.F, letterRing8BaseMap.SameVertex a b ↔ letterRing8VCls a =
        letterRing8VCls b := by
  let rep : Fin 16 → Fin 96 :=
      arrFin #[0, 1, 5, 9, 13, 17, 21, 25, 32, 33, 37, 41, 45, 49, 53, 57] (by decide)
  let par : Fin 96 → Fin 96 :=
    arrFin
      #[0, 1, 0, 1, 1, 5, 4, 5, 5, 9, 8, 9, 9, 13, 12, 13, 13, 17, 16, 17, 17, 21, 20, 21, 21,
        25, 24, 25, 25, 0, 28, 29, 32, 33, 32, 33, 33, 37, 36, 37, 37, 41, 40, 41, 41, 45, 44,
        45, 45, 49, 48, 49, 49, 53, 52, 53, 53, 57, 56, 57, 57, 32, 60, 61, 2, 34, 31, 63, 6, 38,
        3, 35, 10, 42, 7, 39, 14, 46, 11, 43, 18, 50, 15, 47, 22, 54, 19, 51, 26, 58, 23, 55, 30,
        62, 27, 59]
      (by decide)
  let dist : Fin 96 → ℕ := fun z =>
    #[0, 0, 1, 1, 1, 0, 2, 1, 1, 0, 2, 1, 1, 0, 2, 1, 1, 0, 2, 1, 1, 0, 2, 1, 1, 0, 2, 1, 1, 1,
      2, 2, 0, 0, 1, 1, 1, 0, 2, 1, 1, 0, 2, 1, 1, 0, 2, 1, 1, 0, 2, 1, 1, 0, 2, 1, 1, 0, 2, 1,
      1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 2, 2, 3, 3, 2, 2, 3, 3, 2, 2, 3, 3, 2, 2, 3, 3, 2, 2, 3, 3,
      2, 2, 3, 3, 2, 2].getD z.1 0
  have hrep : ∀ i : Fin 16, letterRing8VCls (rep i) = i := by decide
  have hinv1 : ∀ a : Fin 96, letterRing8VCls (letterRing8BaseMap.t1 a) = letterRing8VCls a ∧
      letterRing8VCls (letterRing8BaseMap.t2 a) = letterRing8VCls a := by decide
  have h0 : ∀ z : Fin 96, dist z = 0 → z = rep (letterRing8VCls z) := by decide
  have hst : ∀ z : Fin 96, dist z ≠ 0 →
      (par z = letterRing8BaseMap.t1 z ∨ par z = letterRing8BaseMap.t2 z) ∧
          dist (par z) < dist z := by decide
  exact quot_cls_of_forest letterRing8VCls rep par dist hrep
    (fun a b hab => by
      rcases hab with rfl | rfl
      · exact (hinv1 a).1.symm
      · exact (hinv1 a).2.symm)
    h0 (fun z hz => let ⟨hs, hlt⟩ := hst z hz; ⟨hs, hlt⟩)

set_option maxRecDepth 20000 in
private lemma letterRing8BaseMap_fStep_quot :
    Nat.card (Quot letterRing8BaseMap.fStep) = 10 ∧
    ∀ a b : Fin letterRing8BaseMap.F, letterRing8BaseMap.SameFace a b ↔ letterRing8FCls a =
        letterRing8FCls b := by
  let rep : Fin 10 → Fin 96 := arrFin #[0, 32, 2, 6, 10, 14, 18, 22, 26, 30] (by decide)
  let par : Fin 96 → Fin 96 :=
    arrFin
      #[0, 0, 2, 2, 1, 4, 6, 6, 5, 8, 10, 10, 9, 12, 14, 14, 13, 20, 18, 18, 21, 24, 22, 22, 25,
        28, 26, 26, 29, 0, 30, 30, 32, 32, 65, 71, 33, 36, 69, 75, 37, 40, 73, 79, 41, 44, 77,
        83, 45, 52, 81, 87, 53, 56, 85, 91, 57, 60, 89, 95, 61, 32, 93, 67, 2, 64, 31, 66, 6, 68,
        3, 70, 10, 72, 7, 74, 14, 76, 11, 78, 18, 80, 15, 82, 22, 84, 19, 86, 26, 88, 23, 90, 30,
        92, 27, 94]
      (by decide)
  let dist : Fin 96 → ℕ := fun z =>
    #[0, 1, 0, 1, 2, 3, 0, 1, 4, 5, 0, 1, 6, 7, 0, 1, 8, 7, 0, 1, 6, 5, 0, 1, 4, 3, 0, 1, 2, 1,
      0, 1, 0, 1, 3, 4, 2, 3, 3, 4, 4, 5, 3, 4, 6, 7, 3, 4, 8, 7, 3, 4, 6, 5, 3, 4, 4, 3, 3, 4,
      2, 1, 3, 4, 1, 2, 2, 3, 1, 2, 2, 3, 1, 2, 2, 3, 1, 2, 2, 3, 1, 2, 2, 3, 1, 2, 2, 3, 1, 2,
      2, 3, 1, 2, 2, 3].getD z.1 0
  have hrep : ∀ i : Fin 10, letterRing8FCls (rep i) = i := by decide
  have hinv1 : ∀ a : Fin 96, letterRing8FCls (letterRing8BaseMap.t0 a) = letterRing8FCls a ∧
      letterRing8FCls (letterRing8BaseMap.t1 a) = letterRing8FCls a := by decide
  have h0 : ∀ z : Fin 96, dist z = 0 → z = rep (letterRing8FCls z) := by decide
  have hst : ∀ z : Fin 96, dist z ≠ 0 →
      (par z = letterRing8BaseMap.t0 z ∨ par z = letterRing8BaseMap.t1 z) ∧
          dist (par z) < dist z := by decide
  exact quot_cls_of_forest letterRing8FCls rep par dist hrep
    (fun a b hab => by
      rcases hab with rfl | rfl
      · exact (hinv1 a).1.symm
      · exact (hinv1 a).2.symm)
    h0 (fun z hz => let ⟨hs, hlt⟩ := hst z hz; ⟨hs, hlt⟩)

set_option maxRecDepth 20000 in
theorem letterRing8BaseMap_eulerChar : letterRing8BaseMap.eulerChar = 2 := by
  have hE : Nat.card (Quot letterRing8BaseMap.eStep) = 24 := by
    have hF := letterRing8BaseMap.F_eq_four_mul_edges letterRing8BaseMap_isClosed
    change 96 = 4 * Nat.card (Quot letterRing8BaseMap.eStep) at hF
    omega
  unfold Map.eulerChar
  rw [letterRing8BaseMap_vStep_quot.1, hE, letterRing8BaseMap_fStep_quot.1]
  rfl

set_option maxRecDepth 20000 in
private lemma letterRing8BaseMap_faces :
    letterRing8BaseMap.IsSimpleFace ⟨0, by decide⟩ ∧
    letterRing8BaseMap.IsSimpleFace ⟨32, by decide⟩ ∧
    letterRing8BaseMap.IsSimpleFace ⟨2, by decide⟩ ∧
    letterRing8BaseMap.IsSimpleFace ⟨6, by decide⟩ ∧
    letterRing8BaseMap.IsSimpleFace ⟨10, by decide⟩ ∧
    letterRing8BaseMap.IsSimpleFace ⟨14, by decide⟩ ∧
    letterRing8BaseMap.IsSimpleFace ⟨18, by decide⟩ ∧
    letterRing8BaseMap.IsSimpleFace ⟨22, by decide⟩ ∧
    letterRing8BaseMap.IsSimpleFace ⟨26, by decide⟩ ∧
    letterRing8BaseMap.IsSimpleFace ⟨30, by decide⟩ ∧
    letterRing8BaseMap.faceFlags ⟨0, by decide⟩ =
      [⟨0, by decide⟩, ⟨4, by decide⟩, ⟨8, by decide⟩, ⟨12, by decide⟩, ⟨16, by decide⟩, ⟨20,
          by decide⟩, ⟨24, by decide⟩, ⟨28, by decide⟩] ∧
    letterRing8BaseMap.faceFlags ⟨32, by decide⟩ =
      [⟨32, by decide⟩, ⟨36, by decide⟩, ⟨40, by decide⟩, ⟨44, by decide⟩, ⟨48, by decide⟩, ⟨52,
          by decide⟩, ⟨56, by decide⟩, ⟨60, by decide⟩] ∧
    letterRing8BaseMap.faceFlags ⟨2, by decide⟩ =
      [⟨2, by decide⟩, ⟨70, by decide⟩, ⟨35, by decide⟩, ⟨65, by decide⟩] ∧
    letterRing8BaseMap.faceFlags ⟨6, by decide⟩ =
      [⟨6, by decide⟩, ⟨74, by decide⟩, ⟨39, by decide⟩, ⟨69, by decide⟩] ∧
    letterRing8BaseMap.faceFlags ⟨10, by decide⟩ =
      [⟨10, by decide⟩, ⟨78, by decide⟩, ⟨43, by decide⟩, ⟨73, by decide⟩] ∧
    letterRing8BaseMap.faceFlags ⟨14, by decide⟩ =
      [⟨14, by decide⟩, ⟨82, by decide⟩, ⟨47, by decide⟩, ⟨77, by decide⟩] ∧
    letterRing8BaseMap.faceFlags ⟨18, by decide⟩ =
      [⟨18, by decide⟩, ⟨86, by decide⟩, ⟨51, by decide⟩, ⟨81, by decide⟩] ∧
    letterRing8BaseMap.faceFlags ⟨22, by decide⟩ =
      [⟨22, by decide⟩, ⟨90, by decide⟩, ⟨55, by decide⟩, ⟨85, by decide⟩] ∧
    letterRing8BaseMap.faceFlags ⟨26, by decide⟩ =
      [⟨26, by decide⟩, ⟨94, by decide⟩, ⟨59, by decide⟩, ⟨89, by decide⟩] ∧
    letterRing8BaseMap.faceFlags ⟨30, by decide⟩ =
      [⟨30, by decide⟩, ⟨66, by decide⟩, ⟨63, by decide⟩, ⟨93, by decide⟩] := by
  have hfl0 : letterRing8BaseMap.faceLength ⟨0, by decide⟩ = 8 :=
    minimalPeriod_eq_of_fin (by decide) (by decide) (by decide)
  have hfl32 : letterRing8BaseMap.faceLength ⟨32, by decide⟩ = 8 :=
    minimalPeriod_eq_of_fin (by decide) (by decide) (by decide)
  have hfl2 : letterRing8BaseMap.faceLength ⟨2, by decide⟩ = 4 :=
    minimalPeriod_eq_of_fin (by decide) (by decide) (by decide)
  have hfl6 : letterRing8BaseMap.faceLength ⟨6, by decide⟩ = 4 :=
    minimalPeriod_eq_of_fin (by decide) (by decide) (by decide)
  have hfl10 : letterRing8BaseMap.faceLength ⟨10, by decide⟩ = 4 :=
    minimalPeriod_eq_of_fin (by decide) (by decide) (by decide)
  have hfl14 : letterRing8BaseMap.faceLength ⟨14, by decide⟩ = 4 :=
    minimalPeriod_eq_of_fin (by decide) (by decide) (by decide)
  have hfl18 : letterRing8BaseMap.faceLength ⟨18, by decide⟩ = 4 :=
    minimalPeriod_eq_of_fin (by decide) (by decide) (by decide)
  have hfl22 : letterRing8BaseMap.faceLength ⟨22, by decide⟩ = 4 :=
    minimalPeriod_eq_of_fin (by decide) (by decide) (by decide)
  have hfl26 : letterRing8BaseMap.faceLength ⟨26, by decide⟩ = 4 :=
    minimalPeriod_eq_of_fin (by decide) (by decide) (by decide)
  have hfl30 : letterRing8BaseMap.faceLength ⟨30, by decide⟩ = 4 :=
    minimalPeriod_eq_of_fin (by decide) (by decide) (by decide)
  refine ⟨isSimpleFace_of_cls letterRing8BaseMap_vStep_quot.2 letterRing8BaseMap_fStep_quot.2 hfl0
      (by decide)
      (by decide),
    isSimpleFace_of_cls letterRing8BaseMap_vStep_quot.2 letterRing8BaseMap_fStep_quot.2 hfl32 (by
        decide)
      (by decide),
    isSimpleFace_of_cls letterRing8BaseMap_vStep_quot.2 letterRing8BaseMap_fStep_quot.2 hfl2 (by
        decide)
      (by decide),
    isSimpleFace_of_cls letterRing8BaseMap_vStep_quot.2 letterRing8BaseMap_fStep_quot.2 hfl6 (by
        decide)
      (by decide),
    isSimpleFace_of_cls letterRing8BaseMap_vStep_quot.2 letterRing8BaseMap_fStep_quot.2 hfl10 (by
        decide)
      (by decide),
    isSimpleFace_of_cls letterRing8BaseMap_vStep_quot.2 letterRing8BaseMap_fStep_quot.2 hfl14 (by
        decide)
      (by decide),
    isSimpleFace_of_cls letterRing8BaseMap_vStep_quot.2 letterRing8BaseMap_fStep_quot.2 hfl18 (by
        decide)
      (by decide),
    isSimpleFace_of_cls letterRing8BaseMap_vStep_quot.2 letterRing8BaseMap_fStep_quot.2 hfl22 (by
        decide)
      (by decide),
    isSimpleFace_of_cls letterRing8BaseMap_vStep_quot.2 letterRing8BaseMap_fStep_quot.2 hfl26 (by
        decide)
      (by decide),
    isSimpleFace_of_cls letterRing8BaseMap_vStep_quot.2 letterRing8BaseMap_fStep_quot.2 hfl30 (by
        decide)
      (by decide),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold Map.faceFlags; rw [hfl0]; decide
  · unfold Map.faceFlags; rw [hfl32]; decide
  · unfold Map.faceFlags; rw [hfl2]; decide
  · unfold Map.faceFlags; rw [hfl6]; decide
  · unfold Map.faceFlags; rw [hfl10]; decide
  · unfold Map.faceFlags; rw [hfl14]; decide
  · unfold Map.faceFlags; rw [hfl18]; decide
  · unfold Map.faceFlags; rw [hfl22]; decide
  · unfold Map.faceFlags; rw [hfl26]; decide
  · unfold Map.faceFlags; rw [hfl30]; decide

end

end Ring8

section Ring8Skeleton

public section

set_option maxRecDepth 20000 in
private def letterRing8FRep : Fin 10 → Fin 96 :=
    arrFin #[0, 32, 2, 6, 10, 14, 18, 22, 26, 30] (by decide)

set_option maxRecDepth 20000 in
private lemma letterRing8_edgeFlags : ∀ a b : Fin 24, a ≠ b →
    let fa : Fin 96 := ⟨4 * a.1, by have := a.2; omega⟩
    let fb : Fin 96 := ⟨4 * b.1, by have := b.2; omega⟩
    fa ≠ fb ∧ fa ≠ letterRing8BaseMap.t0 fb ∧ fa ≠ letterRing8BaseMap.t2 fb ∧
      fa ≠ letterRing8BaseMap.t0 (letterRing8BaseMap.t2 fb) := by decide

set_option maxRecDepth 20000 in
private lemma letterRing8_flagArith :
    (∀ z : Fin 96, (letterRing8BaseMap.t0 z).1 / 4 = z.1 / 4) ∧
    (∀ z : Fin 96, (letterRing8BaseMap.t2 z).1 / 4 = z.1 / 4) ∧
    (∀ z : Fin 96, z.1 % 4 = 0 → (letterRing8BaseMap.t0 z).1 = z.1 + 1) ∧
    (∀ z : Fin 96, z.1 % 4 = 0 → (letterRing8BaseMap.t2 z).1 = z.1 + 2) ∧
    (∀ z : Fin 96, z.1 % 4 = 0 → (letterRing8BaseMap.t0 (letterRing8BaseMap.t2 z)).1 =
        z.1 + 3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

set_option maxRecDepth 20000 in
private lemma letterRing8_repCls :
    ∀ i j : Fin 10, letterRing8FCls (letterRing8FRep i) =
        letterRing8FCls (letterRing8FRep j) → i = j := by decide

set_option maxRecDepth 20000 in
private lemma letterRing8_cover : ∀ w : Fin 96, ∃ i : Fin 10,
    letterRing8FCls (letterRing8FRep i) = letterRing8FCls w := by
  decide


set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- **The cycle skeleton with 8 pieces, labelled:** `letterRing8BaseMap` with the corners `a_i`
(inner) and `b_i` (outer), and the inner, outer and radial edges subdivided by the node lists
`inI i`, `inO i` and `inR i` (all distinct). The result is a valid sphere. Its faces are `fs 0`
(the opening, around the `a_i`), `fs 1` (the outside, around the `b_i`) and `fs (2 + i)` (the
quadrilateral `i`), each simple, pairwise distinct, and covering every flag. -/
theorem letterRing8Skeleton (a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : ℕ)
    (inI0 inI1 inI2 inI3 inI4 inI5 inI6 inI7 inO0 inO1 inO2 inO3 inO4 inO5 inO6 inO7 inR0 inR1
      inR2 inR3 inR4 inR5 inR6 inR7 : List ℕ)
    (hnd : ([a0, a1, a2, a3, a4, a5, a6, a7, b0, b1, b2, b3, b4, b5, b6,
        b7] ++ inI0 ++ inI1 ++ inI2 ++ inI3 ++ inI4 ++ inI5 ++ inI6 ++ inI7 ++ inO0 ++ inO1 ++
            inO2 ++ inO3 ++ inO4 ++ inO5 ++ inO6 ++ inO7 ++ inR0 ++ inR1 ++ inR2 ++ inR3 ++ inR4
                ++ inR5 ++ inR6 ++ inR7).Nodup) :
    ∃ (B : NodeMap) (fs : Fin 10 → Fin B.F),
      B.IsValid ∧ B.eulerChar = 2 ∧
      (∀ v, B.IsNode v ↔ v ∈ [a0, a1, a2, a3, a4, a5, a6, a7, b0, b1, b2, b3, b4, b5, b6,
          b7] ++ inI0 ++ inI1 ++ inI2 ++ inI3 ++ inI4 ++ inI5 ++ inI6 ++ inI7 ++ inO0 ++ inO1 ++
              inO2 ++ inO3 ++ inO4 ++ inO5 ++ inO6 ++ inO7 ++ inR0 ++ inR1 ++ inR2 ++ inR3 ++ inR4
                  ++ inR5 ++ inR6 ++ inR7) ∧
      (∀ i, B.IsSimpleFace (fs i)) ∧
      (∀ i j, B.SameFace (fs i) (fs j) → i = j) ∧
      (∀ z : Fin B.F, ∃ i, B.SameFace (fs i) z) ∧
      B.faceLabs (fs 0) =
        ([a0] ++ inI0 ++ [a1] ++ inI1 ++ [a2] ++ inI2 ++ [a3] ++ inI3 ++ [a4] ++ inI4 ++ [a5] ++
          inI5 ++ [a6] ++ inI6 ++ [a7] ++ inI7).map some ∧
      B.faceLabs (fs 1) =
        ([b0] ++ inO0 ++ [b1] ++ inO1 ++ [b2] ++ inO2 ++ [b3] ++ inO3 ++ [b4] ++ inO4 ++ [b5] ++
          inO5 ++ [b6] ++ inO6 ++ [b7] ++ inO7).map some ∧
      B.faceLabs (fs 2) =
        ([a0] ++ inI0 ++ [a1] ++ inR1 ++ [b1] ++ inO0.reverse ++ [b0] ++ inR0.reverse).map some ∧
      B.faceLabs (fs 3) =
        ([a1] ++ inI1 ++ [a2] ++ inR2 ++ [b2] ++ inO1.reverse ++ [b1] ++ inR1.reverse).map some ∧
      B.faceLabs (fs 4) =
        ([a2] ++ inI2 ++ [a3] ++ inR3 ++ [b3] ++ inO2.reverse ++ [b2] ++ inR2.reverse).map some ∧
      B.faceLabs (fs 5) =
        ([a3] ++ inI3 ++ [a4] ++ inR4 ++ [b4] ++ inO3.reverse ++ [b3] ++ inR3.reverse).map some ∧
      B.faceLabs (fs 6) =
        ([a4] ++ inI4 ++ [a5] ++ inR5 ++ [b5] ++ inO4.reverse ++ [b4] ++ inR4.reverse).map some ∧
      B.faceLabs (fs 7) =
        ([a5] ++ inI5 ++ [a6] ++ inR6 ++ [b6] ++ inO5.reverse ++ [b5] ++ inR5.reverse).map some ∧
      B.faceLabs (fs 8) =
        ([a6] ++ inI6 ++ [a7] ++ inR7 ++ [b7] ++ inO6.reverse ++ [b6] ++ inR6.reverse).map some ∧
      B.faceLabs (fs 9) =
        ([a7] ++ inI7 ++ [a0] ++ inR0 ++ [b0] ++ inO7.reverse ++ [b7] ++ inR7.reverse).map some :=
            by
  let cornersL : List ℕ := [a0, a1, a2, a3, a4, a5, a6, a7, b0, b1, b2, b3, b4, b5, b6, b7]
  let restL : List ℕ :=
      inI0 ++ inI1 ++ inI2 ++ inI3 ++ inI4 ++ inI5 ++ inI6 ++ inI7 ++ inO0 ++ inO1 ++ inO2 ++ inO3
          ++ inO4 ++ inO5 ++ inO6 ++ inO7 ++ inR0 ++ inR1 ++ inR2 ++ inR3 ++ inR4 ++ inR5 ++ inR6
              ++ inR7
  have hnd' : (cornersL ++ restL).Nodup := by simpa [cornersL, restL, List.append_assoc] using hnd
  obtain ⟨hc_nd, hrest_nd, hcr_disj⟩ := list_nodup_append_disj hnd'
  let corners : Fin 16 → ℕ := fun i => cornersL[i.1]'i.2
  have hcinj : Function.Injective corners := fun i j hij =>
    Fin.ext ((List.Nodup.getElem_inj_iff hc_nd).mp hij)
  let M0 := mkBaseNodeMap letterRing8BaseMap letterRing8VCls corners
  have hM0 : M0.IsValid :=
    mkBaseNodeMap_isValid letterRing8BaseMap_isClosed letterRing8VCls
        letterRing8BaseMap_vStep_quot.2 corners hcinj
  have hM0_node : ∀ v, M0.IsNode v ↔ v ∈ cornersL := by
    intro v; constructor
    · rintro ⟨z, hz⟩
      simp only [M0, Option.some.injEq] at hz
      rw [← hz]; exact List.getElem_mem (letterRing8VCls z).2
    · intro hv
      simp only [cornersL, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl
      · exact ⟨(⟨0, by decide⟩ : Fin 96), rfl⟩
      · exact ⟨(⟨1, by decide⟩ : Fin 96), rfl⟩
      · exact ⟨(⟨5, by decide⟩ : Fin 96), rfl⟩
      · exact ⟨(⟨9, by decide⟩ : Fin 96), rfl⟩
      · exact ⟨(⟨13, by decide⟩ : Fin 96), rfl⟩
      · exact ⟨(⟨17, by decide⟩ : Fin 96), rfl⟩
      · exact ⟨(⟨21, by decide⟩ : Fin 96), rfl⟩
      · exact ⟨(⟨25, by decide⟩ : Fin 96), rfl⟩
      · exact ⟨(⟨32, by decide⟩ : Fin 96), rfl⟩
      · exact ⟨(⟨33, by decide⟩ : Fin 96), rfl⟩
      · exact ⟨(⟨37, by decide⟩ : Fin 96), rfl⟩
      · exact ⟨(⟨41, by decide⟩ : Fin 96), rfl⟩
      · exact ⟨(⟨45, by decide⟩ : Fin 96), rfl⟩
      · exact ⟨(⟨49, by decide⟩ : Fin 96), rfl⟩
      · exact ⟨(⟨53, by decide⟩ : Fin 96), rfl⟩
      · exact ⟨(⟨57, by decide⟩ : Fin 96), rfl⟩
  let edges : List (Fin M0.F × List ℕ) :=
    [((⟨0, by decide⟩ : Fin 96), inI0), ((⟨4, by decide⟩ : Fin 96), inI1),
      ((⟨8, by decide⟩ : Fin 96), inI2), ((⟨12, by decide⟩ : Fin 96), inI3),
      ((⟨16, by decide⟩ : Fin 96), inI4), ((⟨20, by decide⟩ : Fin 96), inI5),
      ((⟨24, by decide⟩ : Fin 96), inI6), ((⟨28, by decide⟩ : Fin 96), inI7),
      ((⟨32, by decide⟩ : Fin 96), inO0), ((⟨36, by decide⟩ : Fin 96), inO1),
      ((⟨40, by decide⟩ : Fin 96), inO2), ((⟨44, by decide⟩ : Fin 96), inO3),
      ((⟨48, by decide⟩ : Fin 96), inO4), ((⟨52, by decide⟩ : Fin 96), inO5),
      ((⟨56, by decide⟩ : Fin 96), inO6), ((⟨60, by decide⟩ : Fin 96), inO7),
      ((⟨64, by decide⟩ : Fin 96), inR0), ((⟨68, by decide⟩ : Fin 96), inR1),
      ((⟨72, by decide⟩ : Fin 96), inR2), ((⟨76, by decide⟩ : Fin 96), inR3),
      ((⟨80, by decide⟩ : Fin 96), inR4), ((⟨84, by decide⟩ : Fin 96), inR5),
      ((⟨88, by decide⟩ : Fin 96), inR6), ((⟨92, by decide⟩ : Fin 96), inR7)]
  have hflat : edges.flatMap Prod.snd = restL := by simp [edges, restL, List.append_assoc]
  have hnd_e : (edges.flatMap Prod.snd).Nodup := hflat ▸ hrest_nd
  have hfr_e : ∀ p ∈ edges, ∀ v ∈ p.2, ¬ M0.IsNode v := by
    intro p hp v hv hn
    exact hcr_disj v ((hM0_node v).mp hn) (by rw [← hflat, List.mem_flatMap]; exact ⟨p, hp, hv⟩)
  have hidx : ∀ i : Fin edges.length,
      edges[i].1 = (⟨4 * i.1, by have hi := i.2; change i.1 < 24 at hi; omega⟩ : Fin 96) := by
    intro i; fin_cases i <;> rfl
  have hdisj_e : ∀ i j : Fin edges.length, i ≠ j →
      edges[i].1 ≠ edges[j].1 ∧ edges[i].1 ≠ M0.t0 edges[j].1 ∧
      edges[i].1 ≠ M0.t2 edges[j].1 ∧ edges[i].1 ≠ M0.t0 (M0.t2 edges[j].1) := by
    intro i j hij
    rw [hidx i, hidx j]
    exact letterRing8_edgeFlags ⟨i.1, i.2⟩ ⟨j.1, j.2⟩ (fun h => hij (Fin.ext (Fin.mk.inj h)))
  obtain ⟨hV, hχ, _, hN, _, hSF, _, _, _⟩ := subEdgesUpTo_props M0 hM0 edges hnd_e hfr_e hdisj_e
  obtain ⟨hS0_0, hS0_32, hS0_2, hS0_6, hS0_10, hS0_14, hS0_18, hS0_22, hS0_26, hS0_30,
    hfl0_0, hfl0_32, hfl0_2, hfl0_6, hfl0_10, hfl0_14, hfl0_18, hfl0_22, hfl0_26, hfl0_30⟩ :=
        letterRing8BaseMap_faces
  obtain ⟨hS_0, hL_0⟩ :=
    subEdgesUpTo_faceLabs M0 hM0 edges hnd_e hfr_e hdisj_e (⟨0, by decide⟩ : Fin 96) hS0_0
  obtain ⟨hS_32, hL_32⟩ :=
    subEdgesUpTo_faceLabs M0 hM0 edges hnd_e hfr_e hdisj_e (⟨32, by decide⟩ : Fin 96) hS0_32
  obtain ⟨hS_2, hL_2⟩ :=
    subEdgesUpTo_faceLabs M0 hM0 edges hnd_e hfr_e hdisj_e (⟨2, by decide⟩ : Fin 96) hS0_2
  obtain ⟨hS_6, hL_6⟩ :=
    subEdgesUpTo_faceLabs M0 hM0 edges hnd_e hfr_e hdisj_e (⟨6, by decide⟩ : Fin 96) hS0_6
  obtain ⟨hS_10, hL_10⟩ :=
    subEdgesUpTo_faceLabs M0 hM0 edges hnd_e hfr_e hdisj_e (⟨10, by decide⟩ : Fin 96) hS0_10
  obtain ⟨hS_14, hL_14⟩ :=
    subEdgesUpTo_faceLabs M0 hM0 edges hnd_e hfr_e hdisj_e (⟨14, by decide⟩ : Fin 96) hS0_14
  obtain ⟨hS_18, hL_18⟩ :=
    subEdgesUpTo_faceLabs M0 hM0 edges hnd_e hfr_e hdisj_e (⟨18, by decide⟩ : Fin 96) hS0_18
  obtain ⟨hS_22, hL_22⟩ :=
    subEdgesUpTo_faceLabs M0 hM0 edges hnd_e hfr_e hdisj_e (⟨22, by decide⟩ : Fin 96) hS0_22
  obtain ⟨hS_26, hL_26⟩ :=
    subEdgesUpTo_faceLabs M0 hM0 edges hnd_e hfr_e hdisj_e (⟨26, by decide⟩ : Fin 96) hS0_26
  obtain ⟨hS_30, hL_30⟩ :=
    subEdgesUpTo_faceLabs M0 hM0 edges hnd_e hfr_e hdisj_e (⟨30, by decide⟩ : Fin 96) hS0_30
  have hidx_e : ∀ i : Fin edges.length, edges[i].1.1 = 4 * i.1 := by
    intro i; fin_cases i <;> rfl
  obtain ⟨ht0_div, ht2_div, ht0_v, ht2_v, ht02_v⟩ := letterRing8_flagArith
  let res := subEdgesUpTo M0 edges
  let rep : Fin 10 → Fin 96 := letterRing8FRep
  have hrep_cls := letterRing8_repCls
  have hcover := letterRing8_cover
  refine ⟨res.1, fun i => res.2 (rep i), hV, hχ.trans letterRing8BaseMap_eulerChar,
    fun v => by
      rw [hN v, hM0_node, hflat]
      simp [cornersL, restL, List.mem_append, List.append_assoc, or_assoc],
    fun i => ?_,
        fun i j h => hrep_cls i j ((letterRing8BaseMap_fStep_quot.2 _ _).mp ((hSF _ _).mp h)),
    fun z => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · fin_cases i
    · exact hS_0
    · exact hS_32
    · exact hS_2
    · exact hS_6
    · exact hS_10
    · exact hS_14
    · exact hS_18
    · exact hS_22
    · exact hS_26
    · exact hS_30
  · obtain ⟨u, hu⟩ := subEdgesUpTo_face_cover M0 hM0 edges hnd_e hfr_e hdisj_e z
    obtain ⟨i, hi⟩ := hcover u
    exact ⟨i, ((hSF _ _).mpr ((letterRing8BaseMap_fStep_quot.2 _ _).mpr hi)).trans hu⟩
  · change res.1.faceLabs (res.2 (⟨0, by decide⟩ : Fin 96)) = _
    rw [hL_0, hfl0_0]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨0, by decide⟩ : Fin 96) 0
        (by show 0 < 24; decide) (Or.inl rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨4, by decide⟩ : Fin 96) 1
        (by show 1 < 24; decide) (Or.inl rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨8, by decide⟩ : Fin 96) 2
        (by show 2 < 24; decide) (Or.inl rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨12, by decide⟩ : Fin 96) 3
        (by show 3 < 24; decide) (Or.inl rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨16, by decide⟩ : Fin 96) 4
        (by show 4 < 24; decide) (Or.inl rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨20, by decide⟩ : Fin 96) 5
        (by show 5 < 24; decide) (Or.inl rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨24, by decide⟩ : Fin 96) 6
        (by show 6 < 24; decide) (Or.inl rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨28, by decide⟩ : Fin 96) 7
        (by show 7 < 24; decide) (Or.inl rfl)]
    simp [M0, edges, corners, cornersL, List.append_assoc]
    repeat (first | exact rfl | constructor)
  · change res.1.faceLabs (res.2 (⟨32, by decide⟩ : Fin 96)) = _
    rw [hL_32, hfl0_32]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨32, by decide⟩ : Fin 96) 8
        (by show 8 < 24; decide) (Or.inl rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨36, by decide⟩ : Fin 96) 9
        (by show 9 < 24; decide) (Or.inl rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨40, by decide⟩ : Fin 96) 10
        (by show 10 < 24; decide) (Or.inl rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨44, by decide⟩ : Fin 96) 11
        (by show 11 < 24; decide) (Or.inl rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨48, by decide⟩ : Fin 96) 12
        (by show 12 < 24; decide) (Or.inl rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨52, by decide⟩ : Fin 96) 13
        (by show 13 < 24; decide) (Or.inl rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨56, by decide⟩ : Fin 96) 14
        (by show 14 < 24; decide) (Or.inl rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨60, by decide⟩ : Fin 96) 15
        (by show 15 < 24; decide) (Or.inl rfl)]
    simp [M0, edges, corners, cornersL, List.append_assoc]
    repeat (first | exact rfl | constructor)
  · change res.1.faceLabs (res.2 (⟨2, by decide⟩ : Fin 96)) = _
    rw [hL_2, hfl0_2]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨2, by decide⟩ : Fin 96) 0
        (by show 0 < 24; decide) (Or.inr rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨70, by decide⟩ : Fin 96) 17
        (by show 17 < 24; decide) (Or.inr rfl),
      expandFlag_bwd M0 edges hidx_e ht0_div ht2_div ht0_v ht2_v ht02_v (⟨35, by decide⟩ : Fin 96)
        8 (by show 8 < 24; decide) (Or.inr rfl),
      expandFlag_bwd M0 edges hidx_e ht0_div ht2_div ht0_v ht2_v ht02_v (⟨65, by decide⟩ : Fin 96)
        16 (by show 16 < 24; decide) (Or.inl rfl)]
    simp [M0, edges, corners, cornersL, List.append_assoc]
    repeat (first | exact rfl | constructor)
  · change res.1.faceLabs (res.2 (⟨6, by decide⟩ : Fin 96)) = _
    rw [hL_6, hfl0_6]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨6, by decide⟩ : Fin 96) 1
        (by show 1 < 24; decide) (Or.inr rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨74, by decide⟩ : Fin 96) 18
        (by show 18 < 24; decide) (Or.inr rfl),
      expandFlag_bwd M0 edges hidx_e ht0_div ht2_div ht0_v ht2_v ht02_v (⟨39, by decide⟩ : Fin 96)
        9 (by show 9 < 24; decide) (Or.inr rfl),
      expandFlag_bwd M0 edges hidx_e ht0_div ht2_div ht0_v ht2_v ht02_v (⟨69, by decide⟩ : Fin 96)
        17 (by show 17 < 24; decide) (Or.inl rfl)]
    simp [M0, edges, corners, cornersL, List.append_assoc]
    repeat (first | exact rfl | constructor)
  · change res.1.faceLabs (res.2 (⟨10, by decide⟩ : Fin 96)) = _
    rw [hL_10, hfl0_10]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨10, by decide⟩ : Fin 96) 2
        (by show 2 < 24; decide) (Or.inr rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨78, by decide⟩ : Fin 96) 19
        (by show 19 < 24; decide) (Or.inr rfl),
      expandFlag_bwd M0 edges hidx_e ht0_div ht2_div ht0_v ht2_v ht02_v (⟨43, by decide⟩ : Fin 96)
        10 (by show 10 < 24; decide) (Or.inr rfl),
      expandFlag_bwd M0 edges hidx_e ht0_div ht2_div ht0_v ht2_v ht02_v (⟨73, by decide⟩ : Fin 96)
        18 (by show 18 < 24; decide) (Or.inl rfl)]
    simp [M0, edges, corners, cornersL, List.append_assoc]
    repeat (first | exact rfl | constructor)
  · change res.1.faceLabs (res.2 (⟨14, by decide⟩ : Fin 96)) = _
    rw [hL_14, hfl0_14]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨14, by decide⟩ : Fin 96) 3
        (by show 3 < 24; decide) (Or.inr rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨82, by decide⟩ : Fin 96) 20
        (by show 20 < 24; decide) (Or.inr rfl),
      expandFlag_bwd M0 edges hidx_e ht0_div ht2_div ht0_v ht2_v ht02_v (⟨47, by decide⟩ : Fin 96)
        11 (by show 11 < 24; decide) (Or.inr rfl),
      expandFlag_bwd M0 edges hidx_e ht0_div ht2_div ht0_v ht2_v ht02_v (⟨77, by decide⟩ : Fin 96)
        19 (by show 19 < 24; decide) (Or.inl rfl)]
    simp [M0, edges, corners, cornersL, List.append_assoc]
    repeat (first | exact rfl | constructor)
  · change res.1.faceLabs (res.2 (⟨18, by decide⟩ : Fin 96)) = _
    rw [hL_18, hfl0_18]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨18, by decide⟩ : Fin 96) 4
        (by show 4 < 24; decide) (Or.inr rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨86, by decide⟩ : Fin 96) 21
        (by show 21 < 24; decide) (Or.inr rfl),
      expandFlag_bwd M0 edges hidx_e ht0_div ht2_div ht0_v ht2_v ht02_v (⟨51, by decide⟩ : Fin 96)
        12 (by show 12 < 24; decide) (Or.inr rfl),
      expandFlag_bwd M0 edges hidx_e ht0_div ht2_div ht0_v ht2_v ht02_v (⟨81, by decide⟩ : Fin 96)
        20 (by show 20 < 24; decide) (Or.inl rfl)]
    simp [M0, edges, corners, cornersL, List.append_assoc]
    repeat (first | exact rfl | constructor)
  · change res.1.faceLabs (res.2 (⟨22, by decide⟩ : Fin 96)) = _
    rw [hL_22, hfl0_22]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨22, by decide⟩ : Fin 96) 5
        (by show 5 < 24; decide) (Or.inr rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨90, by decide⟩ : Fin 96) 22
        (by show 22 < 24; decide) (Or.inr rfl),
      expandFlag_bwd M0 edges hidx_e ht0_div ht2_div ht0_v ht2_v ht02_v (⟨55, by decide⟩ : Fin 96)
        13 (by show 13 < 24; decide) (Or.inr rfl),
      expandFlag_bwd M0 edges hidx_e ht0_div ht2_div ht0_v ht2_v ht02_v (⟨85, by decide⟩ : Fin 96)
        21 (by show 21 < 24; decide) (Or.inl rfl)]
    simp [M0, edges, corners, cornersL, List.append_assoc]
    repeat (first | exact rfl | constructor)
  · change res.1.faceLabs (res.2 (⟨26, by decide⟩ : Fin 96)) = _
    rw [hL_26, hfl0_26]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨26, by decide⟩ : Fin 96) 6
        (by show 6 < 24; decide) (Or.inr rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨94, by decide⟩ : Fin 96) 23
        (by show 23 < 24; decide) (Or.inr rfl),
      expandFlag_bwd M0 edges hidx_e ht0_div ht2_div ht0_v ht2_v ht02_v (⟨59, by decide⟩ : Fin 96)
        14 (by show 14 < 24; decide) (Or.inr rfl),
      expandFlag_bwd M0 edges hidx_e ht0_div ht2_div ht0_v ht2_v ht02_v (⟨89, by decide⟩ : Fin 96)
        22 (by show 22 < 24; decide) (Or.inl rfl)]
    simp [M0, edges, corners, cornersL, List.append_assoc]
    repeat (first | exact rfl | constructor)
  · change res.1.faceLabs (res.2 (⟨30, by decide⟩ : Fin 96)) = _
    rw [hL_30, hfl0_30]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨30, by decide⟩ : Fin 96) 7
        (by show 7 < 24; decide) (Or.inr rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨66, by decide⟩ : Fin 96) 16
        (by show 16 < 24; decide) (Or.inr rfl),
      expandFlag_bwd M0 edges hidx_e ht0_div ht2_div ht0_v ht2_v ht02_v (⟨63, by decide⟩ : Fin 96)
        15 (by show 15 < 24; decide) (Or.inr rfl),
      expandFlag_bwd M0 edges hidx_e ht0_div ht2_div ht0_v ht2_v ht02_v (⟨93, by decide⟩ : Fin 96)
        23 (by show 23 < 24; decide) (Or.inl rfl)]
    simp [M0, edges, corners, cornersL, List.append_assoc]
    repeat (first | exact rfl | constructor)

end

end Ring8Skeleton

end MinorDecomp
