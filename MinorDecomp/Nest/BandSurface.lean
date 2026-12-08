module

public import MinorDecomp.Maps.KeepSurface
public import MinorDecomp.Maps.Surfaces
public import MinorDecomp.Nest.DiskPaste
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.OfFn
import MinorDecomp.Wram.FastArithHook

/-!
# Surface skeletons and rectangle installation for Lemma 10.7 (`lem:band-step`)

This file builds the three finite combinatorial surface skeletons listed in the table of
**Lemma 10.7** (`\label{lem:band-step}`, paragraph *Install the rectangles*):

1. `planarBaseMap` (`AA^R`): sphere (`eulerChar = 2`, orientable) with outer face `f_outer`,
   rectangle face `f_rect`, and two vertex-disjoint opening faces `f_open₁, f_open₂`.
2. `crosscapBaseMap` (`AA`): projective plane (`eulerChar = 1`, non-orientable) with outer face
   `f_outer`, rectangle face `f_rect`, and one opening face `f_open`.
3. `handleBaseMap` (`ABA^R B^R`): torus (`eulerChar = 0`, orientable) with outer face `f_outer`,
   two rectangle faces `f_rect₁, f_rect₂`, and one opening face `f_open`.

Each base map is subdivided along its edges via `NodeMap.subdivideEdgeList` (iterating
`Map.subdivideEdge` from `MinorDecomp/Maps/KeepSurface.lean`, preserving `IsClosed`, `eulerChar`,
`IsOrientable`, `IsSimpleFace`, and vertex-disjointness of opening faces) to produce the
node-labeled skeletons `planarBandSkeleton_full`, `crosscapBandSkeleton_full`, and
`handleBandSkeleton_full`,
which can then be pasted with the outer annulus map and retained rectangle map(s) via
`NodeMap.pasteSimpleFace_by_faceLabs`.
-/

namespace MinorDecomp

/-! ## 1. Finite combinatorial map verification helpers -/

/-- Build a closed map on `N` flags (`4 ∣ N`) with canonical edge involutions (`0↔1, 2↔3` for
`t0`; `0↔2, 1↔3` for `t2` within each 4-flag edge block) and an explicit `t1` lookup array. -/
public abbrev mkBaseMap (N : ℕ) (h4 : N % 4 = 0) (t1Arr : Array ℕ)
    (ht1_lt : ∀ i : Fin N, t1Arr.getD i.1 0 < N) : Map where
  F := N
  t0 z := ⟨4 * (z.1 / 4) + match z.1 % 4 with | 0 => 1 | 1 => 0 | 2 => 3 | _ => 2, by
    have : z.1 % 4 = 0 ∨ z.1 % 4 = 1 ∨ z.1 % 4 = 2 ∨ z.1 % 4 = 3 := by omega
    rcases this with h | h | h | h <;> simp [h] <;> omega⟩
  t1 z := ⟨t1Arr.getD z.1 0, ht1_lt z⟩
  t2 z := ⟨4 * (z.1 / 4) + match z.1 % 4 with | 0 => 2 | 1 => 3 | 2 => 0 | _ => 1, by
    have : z.1 % 4 = 0 ∨ z.1 % 4 = 1 ∨ z.1 % 4 = 2 ∨ z.1 % 4 = 3 := by omega
    rcases this with h | h | h | h <;> simp [h] <;> omega⟩

section FiniteMapCheck

/-- Spanning-forest reachability: if every flag with positive `dist` steps to a `parent` with
strictly smaller `dist`, then every flag reaches its zero-distance root in `EqvGen r`. -/
private lemma eqvGen_to_root {N : ℕ} {r : Fin N → Fin N → Prop}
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

/-- Quotient-size and equivalence-class checker from a spanning forest on `Fin N`. -/
private lemma quot_cls_of_forest {N K : ℕ} {r : Fin N → Fin N → Prop}
    (cls : Fin N → Fin K) (rep : Fin K → Fin N) (par : Fin N → Fin N) (dist : Fin N → ℕ)
    (hrep : ∀ k, cls (rep k) = k)
    (hinv : ∀ a b, r a b → cls a = cls b)
    (h0 : ∀ z, dist z = 0 → z = rep (cls z))
    (hstep : ∀ z, dist z ≠ 0 → r z (par z) ∧ dist (par z) < dist z) :
    Nat.card (Quot r) = K ∧ ∀ a b : Fin N, Quot.mk r a = Quot.mk r b ↔ cls a = cls b := by
  have hreach : ∀ z : Fin N, Relation.EqvGen r z (rep (cls z)) :=
    eqvGen_to_root (fun z => rep (cls z)) par dist h0 (fun z hz =>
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

/-- Minimal period helper for concrete finite maps. -/
private lemma minimalPeriod_eq_of_fin {α : Type*} {f : α → α} {x : α} {n : ℕ}
    (hn : 0 < n) (hper : f^[n] x = x) (hmin : ∀ m : Fin n, 0 < m.1 → f^[m.1] x ≠ x) :
    Function.minimalPeriod f x = n := by
  have hle : Function.minimalPeriod f x ≤ n := Function.IsPeriodicPt.minimalPeriod_le hn hper
  have hpos : 0 < Function.minimalPeriod f x := Function.IsPeriodicPt.minimalPeriod_pos hn hper
  by_contra hne
  exact hmin ⟨Function.minimalPeriod f x, lt_of_le_of_ne hle hne⟩ hpos Function.iterate_minimalPeriod

private def applyStep (M : Map) (z : Fin M.F) : Fin 3 → Fin M.F
  | ⟨0, _⟩ => M.t0 z
  | ⟨1, _⟩ => M.t1 z
  | ⟨2, _⟩ => M.t2 z

/-- Odd-cycle witness of non-orientability: if a list of `0/1/2` steps of odd length returns from
`x` to `x`, then `M` is not orientable. -/
private lemma not_isOrientable_of_odd_walk {M : Map} (x : Fin M.F) (steps : List (Fin 3))
    (hodd : steps.length % 2 = 1)
    (hret : steps.foldl (applyStep M) x = x) : ¬ M.IsOrientable := by
  rintro ⟨c, hc⟩
  have hfold : ∀ (l : List (Fin 3)) (y : Fin M.F),
      c (l.foldl (applyStep M) y) = if l.length % 2 = 0 then c y else !c y := by
    intro l
    induction l with
    | nil => intro y; simp
    | cons s tl ih =>
      intro y
      simp only [List.foldl_cons, List.length_cons]
      rw [ih (applyStep M y s)]
      have hflip : c (applyStep M y s) = !c y := by
        fin_cases s
        · have h := (hc y).1; cases hy : c y <;> cases ht : c (M.t0 y) <;> simp_all [applyStep]
        · have h := (hc y).2.1; cases hy : c y <;> cases ht : c (M.t1 y) <;> simp_all [applyStep]
        · have h := (hc y).2.2; cases hy : c y <;> cases ht : c (M.t2 y) <;> simp_all [applyStep]
      rw [hflip]
      by_cases h : tl.length % 2 = 0
      · have h1 : (tl.length + 1) % 2 ≠ 0 := by omega
        simp [h, h1]
      · have h1 : (tl.length + 1) % 2 = 0 := by omega
        simp [h, h1]
  have h1 := hfold steps x
  rw [hret] at h1
  have hne : steps.length % 2 ≠ 0 := by omega
  simp [hne] at h1

end FiniteMapCheck

/-! ## 2. The three concrete base maps (`AA^R`, `AA`, `ABA^R B^R`) -/

@[expose] public section

/-- **Planar split base map (`AA^R`):** 4 vertices, 6 edges (`Fin 24`), 4 faces:
* `f_outer` (`0`): `[0, 4, 8, 12]` (edges `X, G₁, Y, G₂`, corners `0, 1, 2, 3`),
* `f_rect` (`2`): `[2, 18, 10, 22]` (edges `X, R, Y, L`, corners `0, 1, 2, 3`),
* `f_open₁` (`16`): `[16, 7]` (edges `R, G₁.rev`, corners `1, 2`),
* `f_open₂` (`20`): `[20, 15]` (edges `L, G₂.rev`, corners `3, 0`). -/
abbrev planarBaseMap : Map :=
  mkBaseMap 24 (by decide)
    #[13, 4, 23, 18, 1, 8, 16, 17, 5, 12, 19, 22, 9, 0, 20, 21, 6, 7, 3, 10, 14, 15, 11, 2]
    (by decide)

/-- **Crosscap base map (`AA`):** 4 vertices, 6 edges (`Fin 24`), 3 faces:
* `f_outer` (`0`): `[0, 4, 8, 12]` (edges `X, G₁, Y, G₂`, corners `0, 1, 2, 3`),
* `f_rect` (`2`): `[2, 18, 11, 22]` (edges `X, R, Y.rev, L`, corners `0, 1, 3, 2`),
* `f_open` (`16`): `[16, 14, 21, 7]` (edges `R, G₂, L.rev, G₁.rev`, corners `1, 3, 0, 2`). -/
abbrev crosscapBaseMap : Map :=
  mkBaseMap 24 (by decide)
    #[13, 4, 23, 18, 1, 8, 16, 20, 5, 12, 22, 19, 9, 0, 17, 21, 6, 14, 3, 11, 7, 15, 10, 2]
    (by decide)

/-- **Handle base map (`ABA^R B^R`):** 8 vertices, 12 edges (`Fin 48`), 4 faces:
* `f_outer` (`0`): `[0, 4, 8, 12, 16, 20, 24, 28]` (corners `0..7`),
* `f_rect₁` (`2`): `[2, 34, 18, 38]` (edges `X₁, R₁, Y₁, L₁`, corners `0, 1, 4, 5`),
* `f_rect₂` (`10`): `[10, 42, 26, 46]` (edges `X₂, R₂, Y₂, L₂`, corners `2, 3, 6, 7`),
* `f_open` (`32`): `[32, 15, 40, 23, 36, 31, 44, 7]` (corners `1, 4, 3, 6, 5, 0, 7, 2`). -/
abbrev handleBaseMap : Map :=
  mkBaseMap 48 (by decide)
    #[29, 4, 39, 34, 1, 8, 32, 45, 5, 12, 47, 42, 9, 16, 40, 33, 13, 20, 35, 38, 17, 24, 36, 41,
      21, 28, 43, 46, 25, 0, 44, 37, 6, 15, 3, 18, 22, 31, 19, 2, 14, 23, 11, 26, 30, 7, 27, 10]
    (by decide)

/-- Ordered list of flags around face `r` (`M.faceStep^[i] r` for `i < M.faceLength r`). -/
noncomputable def Map.faceFlags (M : Map) (r : Fin M.F) : List (Fin M.F) :=
  List.ofFn fun i : Fin (M.faceLength r) => M.faceStep^[i.1] r

/-- Ordered list of node labels around face `r`. -/
noncomputable def NodeMap.faceLabs (M : NodeMap) (r : Fin M.F) : List (Option ℕ) :=
  (M.toMap.faceFlags r).map M.lab

end

section BaseMapTheorems

private def arrFin {N K : ℕ} (a : Array ℕ) (h : ∀ i : Fin N, a.getD i.1 0 < K) (z : Fin N) :
    Fin K := ⟨a.getD z.1 0, h z⟩

/-! ### `planarBaseMap` invariants -/

private def pVCls : Fin 24 → Fin 4 :=
  arrFin #[0, 1, 0, 1, 1, 2, 1, 2, 2, 3, 2, 3, 3, 0, 3, 0, 1, 2, 1, 2, 3, 0, 3, 0] (by decide)

private def pFCls : Fin 24 → Fin 4 :=
  arrFin #[0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 1, 1, 0, 0, 3, 3, 2, 2, 1, 1, 3, 3, 1, 1] (by decide)

public theorem planarBaseMap_isClosed : planarBaseMap.IsClosed := by
  let par : Fin 24 → Fin 24 :=
    arrFin #[0, 0, 0, 1, 1, 4, 4, 5, 5, 12, 8, 9, 13, 0, 12, 13, 6, 7, 3, 18, 14, 15, 23, 2] (by decide)
  let dist : Fin 24 → ℕ :=
    fun z => #[0, 1, 1, 2, 2, 3, 3, 4, 4, 3, 5, 4, 2, 1, 3, 2, 4, 5, 3, 4, 4, 3, 3, 2].getD z.1 0
  have hinv : ∀ z : Fin 24,
      planarBaseMap.t0 (planarBaseMap.t0 z) = z ∧
      planarBaseMap.t1 (planarBaseMap.t1 z) = z ∧
      planarBaseMap.t2 (planarBaseMap.t2 z) = z := by decide
  have hne : ∀ z : Fin 24,
      planarBaseMap.t0 z ≠ z ∧ planarBaseMap.t1 z ≠ z ∧ planarBaseMap.t2 z ≠ z := by decide
  have hcomm : ∀ z : Fin 24,
      planarBaseMap.t0 (planarBaseMap.t2 z) = planarBaseMap.t2 (planarBaseMap.t0 z) ∧
      planarBaseMap.t0 z ≠ planarBaseMap.t2 z := by decide
  have hroot : ∀ z : Fin 24, dist z = 0 → z = ⟨0, by decide⟩ := by decide
  have hstep : ∀ z : Fin 24, dist z ≠ 0 →
      (par z = planarBaseMap.t0 z ∨ par z = planarBaseMap.t1 z ∨ par z = planarBaseMap.t2 z) ∧
      dist (par z) < dist z := by decide
  refine ⟨by decide, hinv, hne, hcomm, fun a b => ?_⟩
  have hto : ∀ z : Fin planarBaseMap.F, Relation.EqvGen planarBaseMap.step z ⟨0, by decide⟩ :=
    eqvGen_to_root (fun _ => ⟨0, by decide⟩) par dist hroot (fun z hz => by
      obtain ⟨hs, hlt⟩ := hstep z hz
      exact ⟨by rcases hs with h | h | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h), rfl, hlt⟩)
  exact Relation.EqvGen.trans _ ⟨0, by decide⟩ _ (hto a) (hto b).symm

private lemma planarBaseMap_vStep_quot :
    Nat.card (Quot planarBaseMap.vStep) = 4 ∧
    ∀ a b : Fin planarBaseMap.F, planarBaseMap.SameVertex a b ↔ pVCls a = pVCls b := by
  let rep : Fin 4 → Fin 24 := arrFin #[0, 1, 5, 9] (by decide)
  let par : Fin 24 → Fin 24 :=
    arrFin #[0, 1, 0, 1, 1, 5, 4, 5, 5, 9, 8, 9, 9, 0, 12, 13, 6, 7, 3, 10, 14, 15, 11, 2] (by decide)
  let dist : Fin 24 → ℕ :=
    fun z => #[0, 0, 1, 1, 1, 0, 2, 1, 1, 0, 2, 1, 1, 1, 2, 2, 3, 2, 2, 3, 3, 3, 2, 2].getD z.1 0
  have hrep : ∀ k : Fin 4, pVCls (rep k) = k := by decide
  have hinv1 : ∀ a : Fin 24, pVCls (planarBaseMap.t1 a) = pVCls a ∧ pVCls (planarBaseMap.t2 a) = pVCls a := by decide
  have h0 : ∀ z : Fin 24, dist z = 0 → z = rep (pVCls z) := by decide
  have hst : ∀ z : Fin 24, dist z ≠ 0 →
      (par z = planarBaseMap.t1 z ∨ par z = planarBaseMap.t2 z) ∧ dist (par z) < dist z := by decide
  exact quot_cls_of_forest pVCls rep par dist hrep
    (fun a b hab => by rcases hab with rfl | rfl; exact (hinv1 a).1.symm; exact (hinv1 a).2.symm)
    h0 (fun z hz => let ⟨hs, hlt⟩ := hst z hz; ⟨hs, hlt⟩)

private lemma planarBaseMap_fStep_quot :
    Nat.card (Quot planarBaseMap.fStep) = 4 ∧
    ∀ a b : Fin planarBaseMap.F, planarBaseMap.SameFace a b ↔ pFCls a = pFCls b := by
  let rep : Fin 4 → Fin 24 := arrFin #[0, 2, 16, 20] (by decide)
  let par : Fin 24 → Fin 24 :=
    arrFin #[0, 0, 2, 2, 1, 4, 16, 17, 5, 12, 19, 22, 13, 0, 20, 21, 16, 16, 3, 18, 20, 20, 23, 2] (by decide)
  let dist : Fin 24 → ℕ :=
    fun z => #[0, 1, 0, 1, 2, 3, 1, 2, 4, 3, 4, 3, 2, 1, 1, 2, 0, 1, 2, 3, 0, 1, 2, 1].getD z.1 0
  have hrep : ∀ k : Fin 4, pFCls (rep k) = k := by decide
  have hinv1 : ∀ a : Fin 24, pFCls (planarBaseMap.t0 a) = pFCls a ∧ pFCls (planarBaseMap.t1 a) = pFCls a := by decide
  have h0 : ∀ z : Fin 24, dist z = 0 → z = rep (pFCls z) := by decide
  have hst : ∀ z : Fin 24, dist z ≠ 0 →
      (par z = planarBaseMap.t0 z ∨ par z = planarBaseMap.t1 z) ∧ dist (par z) < dist z := by decide
  exact quot_cls_of_forest pFCls rep par dist hrep
    (fun a b hab => by rcases hab with rfl | rfl; exact (hinv1 a).1.symm; exact (hinv1 a).2.symm)
    h0 (fun z hz => let ⟨hs, hlt⟩ := hst z hz; ⟨hs, hlt⟩)

public theorem planarBaseMap_eulerChar : planarBaseMap.eulerChar = 2 := by
  have hE : Nat.card (Quot planarBaseMap.eStep) = 6 := by
    have hF := planarBaseMap.F_eq_four_mul_edges planarBaseMap_isClosed
    change 24 = 4 * Nat.card (Quot planarBaseMap.eStep) at hF; omega
  unfold Map.eulerChar
  rw [planarBaseMap_vStep_quot.1, hE, planarBaseMap_fStep_quot.1]
  rfl

public theorem planarBaseMap_isOrientable : planarBaseMap.IsOrientable :=
  ⟨fun z => z.1 % 4 == 1 || z.1 % 4 == 2, by decide⟩

/-! ### `crosscapBaseMap` invariants -/

private def cVCls : Fin 24 → Fin 4 :=
  arrFin #[0, 1, 0, 1, 1, 2, 1, 2, 2, 3, 2, 3, 3, 0, 3, 0, 1, 3, 1, 3, 2, 0, 2, 0] (by decide)

private def cFCls : Fin 24 → Fin 3 :=
  arrFin #[0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 1, 1, 0, 0, 2, 2, 2, 2, 1, 1, 2, 2, 1, 1] (by decide)

public theorem crosscapBaseMap_isClosed : crosscapBaseMap.IsClosed := by
  let par : Fin 24 → Fin 24 :=
    arrFin #[0, 0, 0, 1, 1, 4, 4, 5, 5, 12, 22, 9, 13, 0, 12, 13, 6, 14, 3, 18, 21, 15, 23, 2] (by decide)
  let dist : Fin 24 → ℕ :=
    fun z => #[0, 1, 1, 2, 2, 3, 3, 4, 4, 3, 4, 4, 2, 1, 3, 2, 4, 4, 3, 4, 4, 3, 3, 2].getD z.1 0
  have hinv : ∀ z : Fin 24,
      crosscapBaseMap.t0 (crosscapBaseMap.t0 z) = z ∧
      crosscapBaseMap.t1 (crosscapBaseMap.t1 z) = z ∧
      crosscapBaseMap.t2 (crosscapBaseMap.t2 z) = z := by decide
  have hne : ∀ z : Fin 24,
      crosscapBaseMap.t0 z ≠ z ∧ crosscapBaseMap.t1 z ≠ z ∧ crosscapBaseMap.t2 z ≠ z := by decide
  have hcomm : ∀ z : Fin 24,
      crosscapBaseMap.t0 (crosscapBaseMap.t2 z) = crosscapBaseMap.t2 (crosscapBaseMap.t0 z) ∧
      crosscapBaseMap.t0 z ≠ crosscapBaseMap.t2 z := by decide
  have hroot : ∀ z : Fin 24, dist z = 0 → z = ⟨0, by decide⟩ := by decide
  have hstep : ∀ z : Fin 24, dist z ≠ 0 →
      (par z = crosscapBaseMap.t0 z ∨ par z = crosscapBaseMap.t1 z ∨ par z = crosscapBaseMap.t2 z) ∧
      dist (par z) < dist z := by decide
  refine ⟨by decide, hinv, hne, hcomm, fun a b => ?_⟩
  have hto : ∀ z : Fin crosscapBaseMap.F, Relation.EqvGen crosscapBaseMap.step z ⟨0, by decide⟩ :=
    eqvGen_to_root (fun _ => ⟨0, by decide⟩) par dist hroot (fun z hz => by
      obtain ⟨hs, hlt⟩ := hstep z hz
      exact ⟨by rcases hs with h | h | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h), rfl, hlt⟩)
  exact Relation.EqvGen.trans _ ⟨0, by decide⟩ _ (hto a) (hto b).symm

private lemma crosscapBaseMap_vStep_quot :
    Nat.card (Quot crosscapBaseMap.vStep) = 4 ∧
    ∀ a b : Fin crosscapBaseMap.F, crosscapBaseMap.SameVertex a b ↔ cVCls a = cVCls b := by
  let rep : Fin 4 → Fin 24 := arrFin #[0, 1, 5, 9] (by decide)
  let par : Fin 24 → Fin 24 :=
    arrFin #[0, 1, 0, 1, 1, 5, 4, 5, 5, 9, 8, 9, 9, 0, 12, 13, 6, 14, 3, 11, 7, 15, 10, 2] (by decide)
  let dist : Fin 24 → ℕ :=
    fun z => #[0, 0, 1, 1, 1, 0, 2, 1, 1, 0, 2, 1, 1, 1, 2, 2, 3, 3, 2, 2, 2, 3, 3, 2].getD z.1 0
  have hrep : ∀ k : Fin 4, cVCls (rep k) = k := by decide
  have hinv1 : ∀ a : Fin 24, cVCls (crosscapBaseMap.t1 a) = cVCls a ∧ cVCls (crosscapBaseMap.t2 a) = cVCls a := by decide
  have h0 : ∀ z : Fin 24, dist z = 0 → z = rep (cVCls z) := by decide
  have hst : ∀ z : Fin 24, dist z ≠ 0 →
      (par z = crosscapBaseMap.t1 z ∨ par z = crosscapBaseMap.t2 z) ∧ dist (par z) < dist z := by decide
  exact quot_cls_of_forest cVCls rep par dist hrep
    (fun a b hab => by rcases hab with rfl | rfl; exact (hinv1 a).1.symm; exact (hinv1 a).2.symm)
    h0 (fun z hz => let ⟨hs, hlt⟩ := hst z hz; ⟨hs, hlt⟩)

private lemma crosscapBaseMap_fStep_quot :
    Nat.card (Quot crosscapBaseMap.fStep) = 3 ∧
    ∀ a b : Fin crosscapBaseMap.F, crosscapBaseMap.SameFace a b ↔ cFCls a = cFCls b := by
  let rep : Fin 3 → Fin 24 := arrFin #[0, 2, 16] (by decide)
  let par : Fin 24 → Fin 24 :=
    arrFin #[0, 0, 2, 2, 1, 4, 16, 6, 5, 12, 22, 19, 13, 0, 17, 14, 16, 16, 3, 18, 7, 15, 23, 2] (by decide)
  let dist : Fin 24 → ℕ :=
    fun z => #[0, 1, 0, 1, 2, 3, 1, 2, 4, 3, 3, 4, 2, 1, 2, 3, 0, 1, 2, 3, 3, 4, 2, 1].getD z.1 0
  have hrep : ∀ k : Fin 3, cFCls (rep k) = k := by decide
  have hinv1 : ∀ a : Fin 24, cFCls (crosscapBaseMap.t0 a) = cFCls a ∧ cFCls (crosscapBaseMap.t1 a) = cFCls a := by decide
  have h0 : ∀ z : Fin 24, dist z = 0 → z = rep (cFCls z) := by decide
  have hst : ∀ z : Fin 24, dist z ≠ 0 →
      (par z = crosscapBaseMap.t0 z ∨ par z = crosscapBaseMap.t1 z) ∧ dist (par z) < dist z := by decide
  exact quot_cls_of_forest cFCls rep par dist hrep
    (fun a b hab => by rcases hab with rfl | rfl; exact (hinv1 a).1.symm; exact (hinv1 a).2.symm)
    h0 (fun z hz => let ⟨hs, hlt⟩ := hst z hz; ⟨hs, hlt⟩)

public theorem crosscapBaseMap_eulerChar : crosscapBaseMap.eulerChar = 1 := by
  have hE : Nat.card (Quot crosscapBaseMap.eStep) = 6 := by
    have hF := crosscapBaseMap.F_eq_four_mul_edges crosscapBaseMap_isClosed
    change 24 = 4 * Nat.card (Quot crosscapBaseMap.eStep) at hF; omega
  unfold Map.eulerChar
  rw [crosscapBaseMap_vStep_quot.1, hE, crosscapBaseMap_fStep_quot.1]
  rfl

public theorem crosscapBaseMap_not_isOrientable : ¬ crosscapBaseMap.IsOrientable :=
  not_isOrientable_of_odd_walk (⟨0, by decide⟩ : Fin crosscapBaseMap.F)
    [0, 1, 0, 1, 2, 1, 0, 1, 2] (by decide) (by decide)

/-! ### `handleBaseMap` invariants -/

private def hVCls : Fin 48 → Fin 8 :=
  arrFin #[0, 1, 0, 1, 1, 2, 1, 2, 2, 3, 2, 3, 3, 4, 3, 4, 4, 5, 4, 5, 5, 6, 5, 6,
           6, 7, 6, 7, 7, 0, 7, 0, 1, 4, 1, 4, 5, 0, 5, 0, 3, 6, 3, 6, 7, 2, 7, 2] (by decide)

private def hFCls : Fin 48 → Fin 4 :=
  arrFin #[0, 0, 1, 1, 0, 0, 3, 3, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 1, 1, 0, 0, 3, 3,
           0, 0, 2, 2, 0, 0, 3, 3, 3, 3, 1, 1, 3, 3, 1, 1, 3, 3, 2, 2, 3, 3, 2, 2] (by decide)

public theorem handleBaseMap_isClosed : handleBaseMap.IsClosed := by
  let par : Fin 48 → Fin 48 :=
    arrFin #[0, 0, 0, 1, 1, 4, 4, 5, 5, 8, 8, 9, 9, 12, 12, 33, 18, 19, 35, 38, 21, 24, 36, 21,
             25, 28, 24, 25, 29, 0, 28, 29, 6, 32, 3, 34, 37, 31, 39, 2, 14, 23, 11, 26, 30, 7, 27, 10] (by decide)
  let dist : Fin 48 → ℕ :=
    fun z => #[0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 6, 6, 5, 5, 4, 6, 5, 5, 6,
               4, 3, 5, 4, 2, 1, 3, 2, 4, 5, 3, 4, 4, 3, 3, 2, 8, 7, 7, 6, 4, 5, 5, 6].getD z.1 0
  have hinv : ∀ z : Fin 48,
      handleBaseMap.t0 (handleBaseMap.t0 z) = z ∧
      handleBaseMap.t1 (handleBaseMap.t1 z) = z ∧
      handleBaseMap.t2 (handleBaseMap.t2 z) = z := by decide
  have hne : ∀ z : Fin 48,
      handleBaseMap.t0 z ≠ z ∧ handleBaseMap.t1 z ≠ z ∧ handleBaseMap.t2 z ≠ z := by decide
  have hcomm : ∀ z : Fin 48,
      handleBaseMap.t0 (handleBaseMap.t2 z) = handleBaseMap.t2 (handleBaseMap.t0 z) ∧
      handleBaseMap.t0 z ≠ handleBaseMap.t2 z := by decide
  have hroot : ∀ z : Fin 48, dist z = 0 → z = ⟨0, by decide⟩ := by decide
  have hstep : ∀ z : Fin 48, dist z ≠ 0 →
      (par z = handleBaseMap.t0 z ∨ par z = handleBaseMap.t1 z ∨ par z = handleBaseMap.t2 z) ∧
      dist (par z) < dist z := by decide
  refine ⟨by decide, hinv, hne, hcomm, fun a b => ?_⟩
  have hto : ∀ z : Fin handleBaseMap.F, Relation.EqvGen handleBaseMap.step z ⟨0, by decide⟩ :=
    eqvGen_to_root (fun _ => ⟨0, by decide⟩) par dist hroot (fun z hz => by
      obtain ⟨hs, hlt⟩ := hstep z hz
      exact ⟨by rcases hs with h | h | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h), rfl, hlt⟩)
  exact Relation.EqvGen.trans _ ⟨0, by decide⟩ _ (hto a) (hto b).symm

private lemma handleBaseMap_vStep_quot :
    Nat.card (Quot handleBaseMap.vStep) = 8 ∧
    ∀ a b : Fin handleBaseMap.F, handleBaseMap.SameVertex a b ↔ hVCls a = hVCls b := by
  let rep : Fin 8 → Fin 48 := arrFin #[0, 1, 5, 9, 13, 17, 21, 25] (by decide)
  let par : Fin 48 → Fin 48 :=
    arrFin #[0, 1, 0, 1, 1, 5, 4, 5, 5, 9, 8, 9, 9, 13, 12, 13, 13, 17, 16, 17, 17, 21, 20, 21,
             21, 25, 24, 25, 25, 0, 28, 29, 6, 15, 3, 18, 22, 31, 19, 2, 14, 23, 11, 26, 30, 7, 27, 10] (by decide)
  let dist : Fin 48 → ℕ :=
    fun z => #[0, 0, 1, 1, 1, 0, 2, 1, 1, 0, 2, 1, 1, 0, 2, 1, 1, 0, 2, 1, 1, 0, 2, 1,
               1, 0, 2, 1, 1, 1, 2, 2, 3, 2, 2, 3, 3, 3, 2, 2, 3, 2, 2, 3, 3, 2, 2, 3].getD z.1 0
  have hrep : ∀ k : Fin 8, hVCls (rep k) = k := by decide
  have hinv1 : ∀ a : Fin 48, hVCls (handleBaseMap.t1 a) = hVCls a ∧ hVCls (handleBaseMap.t2 a) = hVCls a := by decide
  have h0 : ∀ z : Fin 48, dist z = 0 → z = rep (hVCls z) := by decide
  have hst : ∀ z : Fin 48, dist z ≠ 0 →
      (par z = handleBaseMap.t1 z ∨ par z = handleBaseMap.t2 z) ∧ dist (par z) < dist z := by decide
  exact quot_cls_of_forest hVCls rep par dist hrep
    (fun a b hab => by rcases hab with rfl | rfl; exact (hinv1 a).1.symm; exact (hinv1 a).2.symm)
    h0 (fun z hz => let ⟨hs, hlt⟩ := hst z hz; ⟨hs, hlt⟩)

private lemma handleBaseMap_fStep_quot :
    Nat.card (Quot handleBaseMap.fStep) = 4 ∧
    ∀ a b : Fin handleBaseMap.F, handleBaseMap.SameFace a b ↔ hFCls a = hFCls b := by
  let rep : Fin 4 → Fin 48 := arrFin #[0, 2, 10, 32] (by decide)
  let par : Fin 48 → Fin 48 :=
    arrFin #[0, 0, 2, 2, 1, 4, 32, 6, 5, 8, 10, 10, 9, 12, 15, 33, 13, 20, 35, 38, 21, 24, 23, 41,
             25, 28, 43, 46, 29, 0, 44, 30, 32, 32, 3, 34, 22, 31, 39, 2, 14, 40, 11, 42, 45, 7, 47, 10] (by decide)
  let dist : Fin 48 → ℕ :=
    fun z => #[0, 1, 0, 1, 2, 3, 1, 2, 4, 5, 0, 1, 6, 7, 3, 2, 8, 7, 4, 3, 6, 5, 7, 6,
               4, 3, 4, 3, 2, 1, 5, 6, 0, 1, 2, 3, 8, 7, 2, 1, 4, 5, 2, 3, 4, 3, 2, 1].getD z.1 0
  have hrep : ∀ k : Fin 4, hFCls (rep k) = k := by decide
  have hinv1 : ∀ a : Fin 48, hFCls (handleBaseMap.t0 a) = hFCls a ∧ hFCls (handleBaseMap.t1 a) = hFCls a := by decide
  have h0 : ∀ z : Fin 48, dist z = 0 → z = rep (hFCls z) := by decide
  have hst : ∀ z : Fin 48, dist z ≠ 0 →
      (par z = handleBaseMap.t0 z ∨ par z = handleBaseMap.t1 z) ∧ dist (par z) < dist z := by decide
  exact quot_cls_of_forest hFCls rep par dist hrep
    (fun a b hab => by rcases hab with rfl | rfl; exact (hinv1 a).1.symm; exact (hinv1 a).2.symm)
    h0 (fun z hz => let ⟨hs, hlt⟩ := hst z hz; ⟨hs, hlt⟩)

public theorem handleBaseMap_eulerChar : handleBaseMap.eulerChar = 0 := by
  have hE : Nat.card (Quot handleBaseMap.eStep) = 12 := by
    have hF := handleBaseMap.F_eq_four_mul_edges handleBaseMap_isClosed
    change 48 = 4 * Nat.card (Quot handleBaseMap.eStep) at hF; omega
  unfold Map.eulerChar
  rw [handleBaseMap_vStep_quot.1, hE, handleBaseMap_fStep_quot.1]
  rfl

public theorem handleBaseMap_isOrientable : handleBaseMap.IsOrientable :=
  ⟨fun z => z.1 % 4 == 1 || z.1 % 4 == 2, by decide⟩

/-! ### Simple faces and `faceFlags` of the three base maps -/

private lemma isSimpleFace_of_cls {M : Map} {KV KF : ℕ}
    {vCls : Fin M.F → Fin KV} {fCls : Fin M.F → Fin KF}
    (hv : ∀ a b, M.SameVertex a b ↔ vCls a = vCls b)
    (hf : ∀ a b, M.SameFace a b ↔ fCls a = fCls b)
    {r : Fin M.F} {L : ℕ} (hfl : M.faceLength r = L)
    (hnb : ∀ z : Fin M.F, fCls r = fCls z → fCls r ≠ fCls (M.t2 z))
    (hdist : ∀ i j : Fin L, vCls (M.faceStep^[i.1] r) = vCls (M.faceStep^[j.1] r) → i = j) :
    M.IsSimpleFace r := by
  refine ⟨fun z hzf hzt2 => hnb z ((hf r z).mp hzf) ((hf r (M.t2 z)).mp hzt2), fun i j hij => ?_⟩
  have h1 := hdist ⟨i.1, hfl ▸ i.2⟩ ⟨j.1, hfl ▸ j.2⟩ ((hv _ _).mp hij)
  exact Fin.ext (Fin.mk.inj h1)

private lemma planarBaseMap_faces :
    planarBaseMap.IsSimpleFace ⟨0, by decide⟩ ∧
    planarBaseMap.IsSimpleFace ⟨2, by decide⟩ ∧
    planarBaseMap.IsSimpleFace ⟨16, by decide⟩ ∧
    planarBaseMap.IsSimpleFace ⟨20, by decide⟩ ∧
    planarBaseMap.faceFlags ⟨0, by decide⟩ = [⟨0, by decide⟩, ⟨4, by decide⟩, ⟨8, by decide⟩, ⟨12, by decide⟩] ∧
    planarBaseMap.faceFlags ⟨2, by decide⟩ = [⟨2, by decide⟩, ⟨18, by decide⟩, ⟨10, by decide⟩, ⟨22, by decide⟩] ∧
    planarBaseMap.faceFlags ⟨16, by decide⟩ = [⟨16, by decide⟩, ⟨7, by decide⟩] ∧
    planarBaseMap.faceFlags ⟨20, by decide⟩ = [⟨20, by decide⟩, ⟨15, by decide⟩] := by
  have hfl0 : planarBaseMap.faceLength ⟨0, by decide⟩ = 4 :=
    minimalPeriod_eq_of_fin (by decide) (by decide) (by decide)
  have hfl2 : planarBaseMap.faceLength ⟨2, by decide⟩ = 4 :=
    minimalPeriod_eq_of_fin (by decide) (by decide) (by decide)
  have hfl16 : planarBaseMap.faceLength ⟨16, by decide⟩ = 2 :=
    minimalPeriod_eq_of_fin (by decide) (by decide) (by decide)
  have hfl20 : planarBaseMap.faceLength ⟨20, by decide⟩ = 2 :=
    minimalPeriod_eq_of_fin (by decide) (by decide) (by decide)
  refine ⟨isSimpleFace_of_cls planarBaseMap_vStep_quot.2 planarBaseMap_fStep_quot.2 hfl0 (by decide) (by decide),
    isSimpleFace_of_cls planarBaseMap_vStep_quot.2 planarBaseMap_fStep_quot.2 hfl2 (by decide) (by decide),
    isSimpleFace_of_cls planarBaseMap_vStep_quot.2 planarBaseMap_fStep_quot.2 hfl16 (by decide) (by decide),
    isSimpleFace_of_cls planarBaseMap_vStep_quot.2 planarBaseMap_fStep_quot.2 hfl20 (by decide) (by decide),
    ?_, ?_, ?_, ?_⟩
  · unfold Map.faceFlags; rw [hfl0]; decide
  · unfold Map.faceFlags; rw [hfl2]; decide
  · unfold Map.faceFlags; rw [hfl16]; decide
  · unfold Map.faceFlags; rw [hfl20]; decide

private lemma crosscapBaseMap_faces :
    crosscapBaseMap.IsSimpleFace ⟨0, by decide⟩ ∧
    crosscapBaseMap.IsSimpleFace ⟨2, by decide⟩ ∧
    crosscapBaseMap.IsSimpleFace ⟨16, by decide⟩ ∧
    crosscapBaseMap.faceFlags ⟨0, by decide⟩ = [⟨0, by decide⟩, ⟨4, by decide⟩, ⟨8, by decide⟩, ⟨12, by decide⟩] ∧
    crosscapBaseMap.faceFlags ⟨2, by decide⟩ = [⟨2, by decide⟩, ⟨18, by decide⟩, ⟨11, by decide⟩, ⟨22, by decide⟩] ∧
    crosscapBaseMap.faceFlags ⟨16, by decide⟩ = [⟨16, by decide⟩, ⟨14, by decide⟩, ⟨21, by decide⟩, ⟨7, by decide⟩] := by
  have hfl0 : crosscapBaseMap.faceLength ⟨0, by decide⟩ = 4 :=
    minimalPeriod_eq_of_fin (by decide) (by decide) (by decide)
  have hfl2 : crosscapBaseMap.faceLength ⟨2, by decide⟩ = 4 :=
    minimalPeriod_eq_of_fin (by decide) (by decide) (by decide)
  have hfl16 : crosscapBaseMap.faceLength ⟨16, by decide⟩ = 4 :=
    minimalPeriod_eq_of_fin (by decide) (by decide) (by decide)
  refine ⟨isSimpleFace_of_cls crosscapBaseMap_vStep_quot.2 crosscapBaseMap_fStep_quot.2 hfl0 (by decide) (by decide),
    isSimpleFace_of_cls crosscapBaseMap_vStep_quot.2 crosscapBaseMap_fStep_quot.2 hfl2 (by decide) (by decide),
    isSimpleFace_of_cls crosscapBaseMap_vStep_quot.2 crosscapBaseMap_fStep_quot.2 hfl16 (by decide) (by decide),
    ?_, ?_, ?_⟩
  · unfold Map.faceFlags; rw [hfl0]; decide
  · unfold Map.faceFlags; rw [hfl2]; decide
  · unfold Map.faceFlags; rw [hfl16]; decide

private lemma handleBaseMap_faces :
    handleBaseMap.IsSimpleFace ⟨0, by decide⟩ ∧
    handleBaseMap.IsSimpleFace ⟨2, by decide⟩ ∧
    handleBaseMap.IsSimpleFace ⟨10, by decide⟩ ∧
    handleBaseMap.IsSimpleFace ⟨32, by decide⟩ ∧
    handleBaseMap.faceFlags ⟨0, by decide⟩ =
      [⟨0, by decide⟩, ⟨4, by decide⟩, ⟨8, by decide⟩, ⟨12, by decide⟩,
       ⟨16, by decide⟩, ⟨20, by decide⟩, ⟨24, by decide⟩, ⟨28, by decide⟩] ∧
    handleBaseMap.faceFlags ⟨2, by decide⟩ = [⟨2, by decide⟩, ⟨34, by decide⟩, ⟨18, by decide⟩, ⟨38, by decide⟩] ∧
    handleBaseMap.faceFlags ⟨10, by decide⟩ = [⟨10, by decide⟩, ⟨42, by decide⟩, ⟨26, by decide⟩, ⟨46, by decide⟩] ∧
    handleBaseMap.faceFlags ⟨32, by decide⟩ =
      [⟨32, by decide⟩, ⟨15, by decide⟩, ⟨40, by decide⟩, ⟨23, by decide⟩,
       ⟨36, by decide⟩, ⟨31, by decide⟩, ⟨44, by decide⟩, ⟨7, by decide⟩] := by
  have hfl0 : handleBaseMap.faceLength ⟨0, by decide⟩ = 8 :=
    minimalPeriod_eq_of_fin (by decide) (by decide) (by decide)
  have hfl2 : handleBaseMap.faceLength ⟨2, by decide⟩ = 4 :=
    minimalPeriod_eq_of_fin (by decide) (by decide) (by decide)
  have hfl10 : handleBaseMap.faceLength ⟨10, by decide⟩ = 4 :=
    minimalPeriod_eq_of_fin (by decide) (by decide) (by decide)
  have hfl32 : handleBaseMap.faceLength ⟨32, by decide⟩ = 8 :=
    minimalPeriod_eq_of_fin (by decide) (by decide) (by decide)
  refine ⟨isSimpleFace_of_cls handleBaseMap_vStep_quot.2 handleBaseMap_fStep_quot.2 hfl0 (by decide) (by decide),
    isSimpleFace_of_cls handleBaseMap_vStep_quot.2 handleBaseMap_fStep_quot.2 hfl2 (by decide) (by decide),
    isSimpleFace_of_cls handleBaseMap_vStep_quot.2 handleBaseMap_fStep_quot.2 hfl10 (by decide) (by decide),
    isSimpleFace_of_cls handleBaseMap_vStep_quot.2 handleBaseMap_fStep_quot.2 hfl32 (by decide) (by decide),
    ?_, ?_, ?_, ?_⟩
  · unfold Map.faceFlags; rw [hfl0]; decide
  · unfold Map.faceFlags; rw [hfl2]; decide
  · unfold Map.faceFlags; rw [hfl10]; decide
  · unfold Map.faceFlags; rw [hfl32]; decide

end BaseMapTheorems

/-! ## 3. Subdividing an edge of a `NodeMap` by a list of new nodes -/

@[expose] public section

/-- Subdivide edge `x` of a `NodeMap` by inserting a new degree-2 vertex with label `v`. -/
abbrev NodeMap.subdivideEdge (M : NodeMap) (x : Fin M.F) (v : Option ℕ) : NodeMap where
  toMap := M.toMap.subdivideEdge x
  lab z := if h : z.1 < M.F then M.lab ⟨z.1, h⟩ else v

/-- Iteratively subdivide edge `x` with labels `vs` (in insertion order, each right after `x`). -/
def NodeMap.subdivideEdgeSeq (M : NodeMap) (x : Fin M.F) : List ℕ → NodeMap
  | [] => M
  | v :: vs => (M.subdivideEdge x (some v)).subdivideEdgeSeq (M.toMap.oldFlag x) vs

/-- Subdivide edge `x` inserting interior nodes `vs` in forward order along `x` (and reverse order
along `t0 x` / `t0 (t2 x)`). -/
def NodeMap.subdivideEdgeList (M : NodeMap) (x : Fin M.F) (vs : List ℕ) : NodeMap :=
  M.subdivideEdgeSeq x vs.reverse

/-- Canonical embedding of old flags into `M.subdivideEdgeSeq x vs`. -/
def NodeMap.subSeqEmb (M : NodeMap) (x : Fin M.F) :
    (vs : List ℕ) → Fin M.F → Fin (M.subdivideEdgeSeq x vs).F
  | [], z => z
  | v :: vs, z =>
    (M.subdivideEdge x (some v)).subSeqEmb (M.toMap.oldFlag x) vs (M.toMap.oldFlag z)

/-- Canonical embedding of old flags into `M.subdivideEdgeList x vs`. -/
def NodeMap.subListEmb (M : NodeMap) (x : Fin M.F) (vs : List ℕ) (z : Fin M.F) :
    Fin (M.subdivideEdgeList x vs).F :=
  M.subSeqEmb x vs.reverse z

end

section SubdivideNodeMap

private lemma subdivideEdge_newFlag_not_oldVertex (M : Map) (x : Fin M.F)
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

private lemma subdivideEdge_newFlags_sameVertex (M : Map) (x : Fin M.F)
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

private lemma subdivideEdge_sameFace_newFlag (M : Map) (x : Fin M.F) :
    (M.subdivideEdge x).SameFace M.newFlag0 (M.oldFlag x) ∧
    (M.subdivideEdge x).SameFace M.newFlag1 (M.oldFlag x) ∧
    (M.subdivideEdge x).SameFace M.newFlag2 (M.oldFlag (M.t2 x)) ∧
    (M.subdivideEdge x).SameFace M.newFlag3 (M.oldFlag (M.t2 x)) := by
  have h0 : (M.subdivideEdge x).t0 M.newFlag0 = M.oldFlag x := by simp [Map.subdivideEdge, Map.newFlag0]
  have h1 : (M.subdivideEdge x).t1 M.newFlag1 = M.newFlag0 := by simp [Map.subdivideEdge, Map.newFlag1, Map.newFlag0]
  have h2 : (M.subdivideEdge x).t0 M.newFlag2 = M.oldFlag (M.t2 x) := by simp [Map.subdivideEdge, Map.newFlag2]
  have h3 : (M.subdivideEdge x).t1 M.newFlag3 = M.newFlag2 := by simp [Map.subdivideEdge, Map.newFlag3, Map.newFlag2]
  refine ⟨by rw [← h0]; exact (M.subdivideEdge x).sameFace_t0 _,
    ((M.subdivideEdge x).sameFace_t1 M.newFlag1).trans (by rw [h1, ← h0]; exact (M.subdivideEdge x).sameFace_t0 _),
    by rw [← h2]; exact (M.subdivideEdge x).sameFace_t0 _,
    ((M.subdivideEdge x).sameFace_t1 M.newFlag3).trans (by rw [h3, ← h2]; exact (M.subdivideEdge x).sameFace_t0 _)⟩

private lemma nodeMap_subdivideEdge_isValid {M : NodeMap} (hM : M.IsValid) (x : Fin M.F)
    (v : ℕ) (hv : ¬ M.IsNode v) : (M.subdivideEdge x (some v)).IsValid := by
  refine ⟨Map.subdivideEdge_isClosed hM.1 x, fun z => ⟨?_, ?_⟩, fun a b u ha hb => ?_⟩
  · rcases M.toMap.cases_add4 z with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
    · have ht1 : (M.toMap.subdivideEdge x).t1 (M.toMap.oldFlag w) = M.toMap.oldFlag (M.t1 w) := by
        simp [Map.subdivideEdge, Map.oldFlag, w.2]
      rw [ht1]; simp [Map.oldFlag, w.2, (M.t1 w).2]; exact (hM.2.1 w).1
    · simp [Map.subdivideEdge, Map.newFlag0, Map.newFlag1]
    · simp [Map.subdivideEdge, Map.newFlag0, Map.newFlag1]
    · simp [Map.subdivideEdge, Map.newFlag2, Map.newFlag3]
    · simp [Map.subdivideEdge, Map.newFlag2, Map.newFlag3]
  · rcases M.toMap.cases_add4 z with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
    · change (M.subdivideEdge x (some v)).lab (M.toMap.extT2 (M.toMap.oldFlag w)) = _
      rw [Map.extT2_old]; simp [Map.oldFlag, w.2, (M.t2 w).2]; exact (hM.2.1 w).2
    · change (M.subdivideEdge x (some v)).lab (M.toMap.extT2 M.toMap.newFlag0) = _
      rw [Map.extT2_new0]; simp [Map.newFlag0, Map.newFlag2]
    · change (M.subdivideEdge x (some v)).lab (M.toMap.extT2 M.toMap.newFlag1) = _
      rw [Map.extT2_new1]; simp [Map.newFlag1, Map.newFlag3]
    · change (M.subdivideEdge x (some v)).lab (M.toMap.extT2 M.toMap.newFlag2) = _
      rw [Map.extT2_new2]; simp [Map.newFlag0, Map.newFlag2]
    · change (M.subdivideEdge x (some v)).lab (M.toMap.extT2 M.toMap.newFlag3) = _
      rw [Map.extT2_new3]; simp [Map.newFlag1, Map.newFlag3]
  · by_cases ha' : a.1 < M.F <;> by_cases hb' : b.1 < M.F
    · simp only [ha', hb', ↓reduceDIte] at ha hb
      have h1 : a = M.toMap.oldFlag ⟨a.1, ha'⟩ := Fin.ext rfl
      have h2 : b = M.toMap.oldFlag ⟨b.1, hb'⟩ := Fin.ext rfl
      rw [h1, h2]
      exact (Map.sameVertex_subdivideEdge_old_iff M.toMap x).mpr (hM.2.2 _ _ u ha hb)
    · simp only [ha', hb', ↓reduceDIte, Option.some.injEq] at ha hb
      exact absurd ⟨⟨a.1, ha'⟩, hb ▸ ha⟩ hv
    · simp only [ha', hb', ↓reduceDIte, Option.some.injEq] at ha hb
      exact absurd ⟨⟨b.1, hb'⟩, ha ▸ hb⟩ hv
    · exact subdivideEdge_newFlags_sameVertex M.toMap x a b ha' hb'

private lemma nodeMap_subdivideEdge_isNode_iff (M : NodeMap) (x : Fin M.F) (v u : ℕ) :
    (M.subdivideEdge x (some v)).IsNode u ↔ M.IsNode u ∨ u = v := by
  constructor
  · rintro ⟨z, hz⟩
    by_cases h : z.1 < M.F
    · simp only [h, ↓reduceDIte] at hz
      exact Or.inl ⟨⟨z.1, h⟩, hz⟩
    · simp only [h, ↓reduceDIte, Option.some.injEq] at hz
      exact Or.inr hz.symm
  · rintro (⟨z, hz⟩ | rfl)
    · exact ⟨M.toMap.oldFlag z, by simp [Map.oldFlag, z.2, hz]⟩
    · exact ⟨M.toMap.newFlag0, by simp [Map.newFlag0]⟩

private lemma subdivideEdge_faceStep_cases {M : Map} (hM : M.IsClosed) (x u : Fin M.F) :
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
    refine ⟨by simp [Map.faceStep, Map.subdivideEdge, Map.oldFlag, Map.newFlag0, Map.newFlag1, u.2],
            by simp [Map.faceStep, Map.subdivideEdge, Map.oldFlag, Map.newFlag1, (M.t0 u).2]⟩
  · intro hu; subst hu
    refine ⟨by simp [Map.faceStep, Map.subdivideEdge, Map.oldFlag, Map.newFlag0, Map.newFlag1, (M.t0 x).2, h1],
            by simp [Map.faceStep, Map.subdivideEdge, Map.oldFlag, Map.newFlag0, x.2, hM.t0_t0]⟩
  · intro hu; subst hu
    refine ⟨by simp [Map.faceStep, Map.subdivideEdge, Map.oldFlag, Map.newFlag2, Map.newFlag3, (M.t2 x).2, h2, h3],
            by simp [Map.faceStep, Map.subdivideEdge, Map.oldFlag, Map.newFlag3, (M.t0 (M.t2 x)).2]⟩
  · intro hu; subst hu
    refine ⟨by simp [Map.faceStep, Map.subdivideEdge, Map.oldFlag, Map.newFlag2, Map.newFlag3, (M.t0 (M.t2 x)).2, h4, h5, h6],
            by simp [Map.faceStep, Map.subdivideEdge, Map.oldFlag, Map.newFlag2, (M.t2 x).2, hM.t0_t0]⟩
  · intro hn1 hn2 hn3 hn4
    simp [Map.faceStep, Map.subdivideEdge, Map.oldFlag, u.2, (M.t0 u).2, hn1, hn2, hn3, hn4]

/-- Inserting a single flag `nf` immediately after the unique occurrence of `u` in a simple face
`r` under `Map.subdivideEdge M x`. -/
private lemma subdivideEdge_faceFlags_insert {M : Map} (hM : M.IsClosed) (x r : Fin M.F)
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
    simp only [Map.faceFlags, List.length_ofFn, List.length_append, List.length_singleton] at h
    exact h
  have hPQlen : (P ++ [u] ++ Q).length = L := by
    simp only [List.length_append, List.length_singleton]; omega
  have hget : ∀ i : Fin L, M.faceStep^[i.1] r = (P ++ [u] ++ Q)[i.1]'(by have := i.2; omega) := by
    intro i
    have h := congrArg (fun l => l[i.1]?) hfl_eq
    have hiL : i.1 < M.faceLength r := i.2
    simp only [Map.faceFlags, List.getElem?_ofFn, hiL, ↓reduceDIte] at h
    rw [List.getElem?_eq_getElem (by omega)] at h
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
    have hw_ne_u : w ≠ u := by
      intro heq
      rw [← hu_pos] at heq
      have := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod i.2 (by omega : P.length < L)).mp heq
      exact hi this
    have hw_in : M.SameFace r w := M.sameFace_faceStep_iterate r i.1
    have hu_in : M.SameFace r u := hu_pos ▸ M.sameFace_faceStep_iterate r P.length
    have hne4 : w ≠ x ∧ w ≠ M.t0 x ∧ w ≠ M.t2 x ∧ w ≠ M.t0 (M.t2 x) := by
      have hdisj : ∀ a b : Fin M.F, M.SameFaceOrbit a b → b ≠ M.t0 a := by
        intro a b hab heq; subst heq
        exact hM.sameFaceOrbit_disjoint_t0 a a ⟨M.sameFaceOrbit_refl a, hM.sameFaceOrbit_symm hab⟩
      have hso : M.SameFaceOrbit u w := by
        refine ⟨(i.1 + L - P.length) % L, ?_⟩
        rw [← hu_pos, ← Function.iterate_add_apply, ← M.faceStep_iterate_mod_faceLength r]
        have hmod : ((i.1 + L - P.length) % L + P.length) % L = i.1 := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : i.1 + L - P.length + P.length = i.1 + L := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
        rw [hmod]
      rcases hu_edge with hu1 | hu2 | hu3 | hu4
      · subst hu1
        refine ⟨hw_ne_u, hdisj u w hso,
          fun h => hS.1 u hu_in (h ▸ hw_in),
          fun h => hS.1 (M.t0 u) (hu_in.trans (M.sameFace_t0 u))
            (by rw [← hM.t0_t2, ← h]; exact hw_in)⟩
      · subst hu2
        refine ⟨fun h => hdisj x (M.t0 x) (hM.sameFaceOrbit_symm (h ▸ hso)) rfl, hw_ne_u,
          fun h => hS.1 x (hu_in.trans (M.sameFace_t0 x).symm) (h ▸ hw_in),
          fun h => hS.1 (M.t0 x) hu_in (by rw [← hM.t0_t2, ← h]; exact hw_in)⟩
      · subst hu3
        refine ⟨fun h => hS.1 (M.t2 x) hu_in (by rw [hM.t2_t2, ← h]; exact hw_in),
          fun h => hS.1 (M.t0 (M.t2 x)) (hu_in.trans (M.sameFace_t0 _))
            (by rw [← hM.t0_t2, hM.t2_t2, ← h]; exact hw_in),
          hw_ne_u, hdisj (M.t2 x) w hso⟩
      · subst hu4
        refine ⟨fun h => hS.1 (M.t2 x) (hu_in.trans (M.sameFace_t0 _).symm) (by rw [hM.t2_t2, ← h]; exact hw_in),
          fun h => hS.1 (M.t0 (M.t2 x)) hu_in (by rw [← hM.t0_t2, hM.t2_t2, ← h]; exact hw_in),
          fun h => hdisj (M.t2 x) (M.t0 (M.t2 x)) (hM.sameFaceOrbit_symm (h ▸ hso)) rfl, hw_ne_u⟩
    rw [Function.iterate_succ_apply']
    exact (subdivideEdge_faceStep_cases hM x w).2.2.2.2 hne4.1 hne4.2.1 hne4.2.2.1 hne4.2.2.2
  have hpref : ∀ j ≤ P.length, M'.faceStep^[j] (M.oldFlag r) = M.oldFlag (M.faceStep^[j] r) := by
    intro j; induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      rw [Function.iterate_succ_apply', ih (by omega)]
      exact hother ⟨j, by rw [show L = P.length + 1 + Q.length from hLlen]; omega⟩ (by dsimp only; omega)
  have hmid : M'.faceStep^[P.length + 1] (M.oldFlag r) = nf := by
    rw [Function.iterate_succ_apply', hpref P.length le_rfl, hu_pos, hstep1]
  have hsuff : ∀ j ≤ Q.length,
      M'.faceStep^[P.length + 2 + j] (M.oldFlag r) = M.oldFlag (M.faceStep^[P.length + 1 + j] r) := by
    intro j; induction j with
    | zero =>
      intro _
      rw [show P.length + 2 + 0 = (P.length + 1) + 1 by omega, Function.iterate_succ_apply',
        hmid, hstep2, ← hu_pos, ← Function.iterate_succ_apply' M.faceStep P.length r]
    | succ j ih =>
      intro hj
      rw [show P.length + 2 + (j + 1) = (P.length + 2 + j) + 1 by omega,
        Function.iterate_succ_apply', ih (by omega),
        show P.length + 1 + (j + 1) = (P.length + 1 + j) + 1 by omega]
      exact hother ⟨P.length + 1 + j, by rw [show L = P.length + 1 + Q.length from hLlen]; omega⟩ (by dsimp only; omega)
  have hper : M'.faceStep^[L + 1] (M.oldFlag r) = M.oldFlag r := by
    have h := hsuff Q.length le_rfl
    rw [show P.length + 2 + Q.length = L + 1 by omega, show P.length + 1 + Q.length = L by omega] at h
    rw [h, M.faceStep_iterate_faceLength r]
  have hfl_M' : M'.faceLength (M.oldFlag r) = L + 1 := by
    refine minimalPeriod_eq_of_fin (by omega) hper fun m hm => ?_
    have hLpos : 0 < L := by omega
    by_cases h1 : m.1 ≤ P.length
    · rw [hpref m.1 h1]
      intro heq
      have h0 : M.faceStep^[m.1] r = M.faceStep^[0] r := M.oldFlag_injective heq
      have := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (by omega : m.1 < L) hLpos).mp h0
      omega
    · by_cases h2 : m.1 = P.length + 1
      · rw [h2, hmid]
        intro heq; exact hnf_new (heq ▸ r.2)
      · have h3 : m.1 - (P.length + 2) ≤ Q.length := by omega
        have hm_eq : m.1 = P.length + 2 + (m.1 - (P.length + 2)) := by omega
        rw [hm_eq, hsuff _ h3]
        intro heq
        have hlt : P.length + 1 + (m.1 - (P.length + 2)) < L := by omega
        have h0 : M.faceStep^[P.length + 1 + (m.1 - (P.length + 2))] r = M.faceStep^[0] r :=
          M.oldFlag_injective heq
        have := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hlt hLpos).mp h0
        omega
  have hflags : M'.faceFlags (M.oldFlag r) = P.map M.oldFlag ++ [M.oldFlag u, nf] ++ Q.map M.oldFlag := by
    apply List.ext_getElem
    · simp [Map.faceFlags, hfl_M', hLlen]; omega
    · intro k hk1 hk2
      simp only [Map.faceFlags, List.getElem_ofFn]
      by_cases h1 : k < P.length
      · rw [hpref k (by omega), hget ⟨k, by omega⟩]
        simp [List.append_assoc, List.getElem_append_left, h1]
      · by_cases h2 : k = P.length
        · subst h2; rw [hpref P.length le_rfl, hu_pos]
          simp [List.append_assoc]
        · by_cases h3 : k = P.length + 1
          · subst h3; rw [hmid]
            simp only [List.append_assoc, List.cons_append, List.nil_append]
            rw [List.getElem_append_right (by simp)]
            simp
          · have hk' : k - (P.length + 2) < Q.length := by
              simp [List.length_append] at hk2; omega
            have hstep_k : M'.faceStep^[k] (M.oldFlag r) = M.oldFlag (M.faceStep^[k - 1] r) := by
              have h := hsuff (k - (P.length + 2)) (by omega)
              rwa [show P.length + 2 + (k - (P.length + 2)) = k by omega,
                   show P.length + 1 + (k - (P.length + 2)) = k - 1 by omega] at h
            rw [hstep_k]
            have hq := hget ⟨k - 1, by omega⟩
            simp only [List.append_assoc, List.cons_append, List.nil_append] at hq ⊢
            rw [List.getElem_append_right (by omega : P.length ≤ k - 1)] at hq
            have hsub1 : k - 1 - P.length = (k - (P.length + 2)) + 1 := by omega
            simp only [hsub1, List.getElem_cons_succ] at hq
            rw [hq, List.getElem_append_right (by simp; omega)]
            have hsub2 : k - (P.map M.oldFlag).length = (k - (P.length + 2)) + 2 := by simp; omega
            simp only [hsub2, List.getElem_cons_succ, List.getElem_map]
  refine ⟨hflags, ?_, ?_⟩
  · intro z hzf hzt2
    have hsf_r_u : M.SameFace r u := hu_pos ▸ M.sameFace_faceStep_iterate r P.length
    have hnot_opp : ¬ M.SameFace x (M.t2 x) := by
      intro hxx
      rcases hu_edge with hu1 | hu2 | hu3 | hu4
      · subst hu1; exact hS.1 u hsf_r_u (hsf_r_u.trans hxx)
      · subst hu2; exact hS.1 x (hsf_r_u.trans (M.sameFace_t0 x).symm) ((hsf_r_u.trans (M.sameFace_t0 x).symm).trans hxx)
      · subst hu3; exact hS.1 (M.t2 x) hsf_r_u (hsf_r_u.trans (by rw [hM.t2_t2]; exact hxx.symm))
      · subst hu4; exact hS.1 (M.t2 x) (hsf_r_u.trans (M.sameFace_t0 _).symm)
          ((hsf_r_u.trans (M.sameFace_t0 _).symm).trans (by rw [hM.t2_t2]; exact hxx.symm))
    have hsf_new := subdivideEdge_sameFace_newFlag M x
    rcases M.cases_add4 z with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
    · have h1 := (Map.sameFace_subdivideEdge_old_iff hM x).mp hzf
      have h2 := (Map.sameFace_subdivideEdge_old_iff hM x).mp (by rwa [show M'.t2 (M.oldFlag w) = M.oldFlag (M.t2 w) from M.extT2_old w] at hzt2)
      exact hS.1 w h1 h2
    · rw [show M'.t2 M.newFlag0 = M.newFlag2 from M.extT2_new0] at hzt2
      exact hnot_opp ((Map.sameFace_subdivideEdge_old_iff hM x).mp ((hzf.trans hsf_new.1).symm.trans (hzt2.trans hsf_new.2.2.1)))
    · rw [show M'.t2 M.newFlag1 = M.newFlag3 from M.extT2_new1] at hzt2
      exact hnot_opp ((Map.sameFace_subdivideEdge_old_iff hM x).mp ((hzf.trans hsf_new.2.1).symm.trans (hzt2.trans hsf_new.2.2.2)))
    · rw [show M'.t2 M.newFlag2 = M.newFlag0 from M.extT2_new2] at hzt2
      exact hnot_opp ((Map.sameFace_subdivideEdge_old_iff hM x).mp ((hzt2.trans hsf_new.1).symm.trans (hzf.trans hsf_new.2.2.1)))
    · rw [show M'.t2 M.newFlag3 = M.newFlag1 from M.extT2_new3] at hzt2
      exact hnot_opp ((Map.sameFace_subdivideEdge_old_iff hM x).mp ((hzt2.trans hsf_new.2.1).symm.trans (hzf.trans hsf_new.2.2.2)))
  · intro i j hij
    have hi_lt : i.1 < L + 1 := hfl_M' ▸ i.2
    have hj_lt : j.1 < L + 1 := hfl_M' ▸ j.2
    have hcase : ∀ k : ℕ, k < L + 1 →
        (k = P.length + 1 ∧ M'.faceStep^[k] (M.oldFlag r) = nf) ∨
        (∃ a : Fin L, M'.faceStep^[k] (M.oldFlag r) = M.oldFlag (M.faceStep^[a.1] r) ∧
          ((k ≤ P.length ∧ a.1 = k) ∨ (P.length + 2 ≤ k ∧ a.1 = k - 1))) := by
      intro k hk
      by_cases h1 : k ≤ P.length
      · exact Or.inr ⟨⟨k, by omega⟩, hpref k h1, Or.inl ⟨h1, rfl⟩⟩
      · by_cases h2 : k = P.length + 1
        · exact Or.inl ⟨h2, h2 ▸ hmid⟩
        · exact Or.inr ⟨⟨k - 1, by omega⟩, by
            have := hsuff (k - (P.length + 2)) (by omega)
            rwa [show P.length + 2 + (k - (P.length + 2)) = k by omega,
                 show P.length + 1 + (k - (P.length + 2)) = k - 1 by omega] at this,
            Or.inr ⟨by omega, rfl⟩⟩
    rcases hcase i.1 hi_lt with ⟨hi1, heqi⟩ | ⟨a, heqa, ha⟩ <;>
    rcases hcase j.1 hj_lt with ⟨hj1, heqj⟩ | ⟨b, heqb, hb⟩
    · exact Fin.ext (hi1.trans hj1.symm)
    · rw [heqi, heqb] at hij
      exact absurd hij.symm (subdivideEdge_newFlag_not_oldVertex M x _ nf hnf_new)
    · rw [heqa, heqj] at hij
      exact absurd hij (subdivideEdge_newFlag_not_oldVertex M x _ nf hnf_new)
    · rw [heqa, heqb] at hij
      have hab := hS.2 a b ((Map.sameVertex_subdivideEdge_old_iff M x).mp hij)
      have hval : a.1 = b.1 := congrArg Fin.val hab
      apply Fin.ext
      rcases ha with ⟨_, ha_eq⟩ | ⟨_, ha_eq⟩ <;> rcases hb with ⟨_, hb_eq⟩ | ⟨_, hb_eq⟩ <;> omega

/-- Untouched simple face under `Map.subdivideEdge M x`. -/
private lemma subdivideEdge_faceFlags_untouched {M : Map} (hM : M.IsClosed) (x r : Fin M.F)
    (hS : M.IsSimpleFace r) (hr1 : ¬ M.SameFace x r) (hr2 : ¬ M.SameFace (M.t2 x) r) :
    (M.subdivideEdge x).faceFlags (M.oldFlag r) = (M.faceFlags r).map M.oldFlag ∧
    (M.subdivideEdge x).IsSimpleFace (M.oldFlag r) := by
  let M' := M.subdivideEdge x
  have hiter : ∀ k, M'.faceStep^[k] (M.oldFlag r) = M.oldFlag (M.faceStep^[k] r) := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact Map.subdivideEdge_faceStep_untouched M x
        (fun h => hr1 (h.trans (M.sameFace_faceStep_iterate r k).symm))
        (fun h => hr2 (h.trans (M.sameFace_faceStep_iterate r k).symm))
  have hfl : M'.faceLength (M.oldFlag r) = M.faceLength r :=
    Map.subdivideEdge_faceLength_untouched M x hr1 hr2
  have hflags : M'.faceFlags (M.oldFlag r) = (M.faceFlags r).map M.oldFlag := by
    apply List.ext_getElem
    · simp [Map.faceFlags, hfl]
    · intro k hk1 hk2
      simp [Map.faceFlags, hiter k]
  refine ⟨hflags, ?_, ?_⟩
  · intro z hzf hzt2
    have hsf_new := subdivideEdge_sameFace_newFlag M x
    rcases M.cases_add4 z with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
    · have h1 := (Map.sameFace_subdivideEdge_old_iff hM x).mp hzf
      have h2 := (Map.sameFace_subdivideEdge_old_iff hM x).mp (by rwa [show M'.t2 (M.oldFlag w) = M.oldFlag (M.t2 w) from M.extT2_old w] at hzt2)
      exact hS.1 w h1 h2
    · exact hr1 ((Map.sameFace_subdivideEdge_old_iff hM x).mp (hzf.trans hsf_new.1)).symm
    · exact hr1 ((Map.sameFace_subdivideEdge_old_iff hM x).mp (hzf.trans hsf_new.2.1)).symm
    · exact hr2 ((Map.sameFace_subdivideEdge_old_iff hM x).mp (hzf.trans hsf_new.2.2.1)).symm
    · exact hr2 ((Map.sameFace_subdivideEdge_old_iff hM x).mp (hzf.trans hsf_new.2.2.2)).symm
  · intro i j hij
    rw [hiter i.1, hiter j.1] at hij
    have hab := hS.2 ⟨i.1, hfl ▸ i.2⟩ ⟨j.1, hfl ▸ j.2⟩ ((Map.sameVertex_subdivideEdge_old_iff M x).mp hij)
    exact Fin.ext (Fin.mk.inj hab)

/-- Vertex-disjointness of two faces not sharing edge `x` is preserved by `Map.subdivideEdge`. -/
private lemma subdivideEdge_faces_vertexDisjoint {M : Map} (hM : M.IsClosed) (x r₁ r₂ : Fin M.F)
    (hdisj : ∀ z₁ z₂, M.SameFace r₁ z₁ → M.SameFace r₂ z₂ → ¬ M.SameVertex z₁ z₂)
    (hn12 : ¬ (M.SameFace r₁ x ∧ M.SameFace r₂ (M.t2 x)))
    (hn21 : ¬ (M.SameFace r₂ x ∧ M.SameFace r₁ (M.t2 x))) :
    ∀ z₁ z₂, (M.subdivideEdge x).SameFace (M.oldFlag r₁) z₁ →
      (M.subdivideEdge x).SameFace (M.oldFlag r₂) z₂ → ¬ (M.subdivideEdge x).SameVertex z₁ z₂ := by
  have hsf_new := subdivideEdge_sameFace_newFlag M x
  have hnf_old : ∀ r w, (M.subdivideEdge x).SameFace (M.oldFlag r) w → ¬ w.1 < M.F →
      M.SameFace r x ∨ M.SameFace r (M.t2 x) := by
    intro r w hw hnot
    rcases M.cases_add4 w with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
    · exact absurd u.2 hnot
    · exact Or.inl ((Map.sameFace_subdivideEdge_old_iff hM x).mp (hw.trans hsf_new.1))
    · exact Or.inl ((Map.sameFace_subdivideEdge_old_iff hM x).mp (hw.trans hsf_new.2.1))
    · exact Or.inr ((Map.sameFace_subdivideEdge_old_iff hM x).mp (hw.trans hsf_new.2.2.1))
    · exact Or.inr ((Map.sameFace_subdivideEdge_old_iff hM x).mp (hw.trans hsf_new.2.2.2))
  intro z₁ z₂ hz₁ hz₂ hsv
  by_cases h1 : z₁.1 < M.F <;> by_cases h2 : z₂.1 < M.F
  · have e1 : z₁ = M.oldFlag ⟨z₁.1, h1⟩ := Fin.ext rfl
    have e2 : z₂ = M.oldFlag ⟨z₂.1, h2⟩ := Fin.ext rfl
    rw [e1] at hz₁ hsv; rw [e2] at hz₂ hsv
    exact hdisj _ _ ((Map.sameFace_subdivideEdge_old_iff hM x).mp hz₁)
      ((Map.sameFace_subdivideEdge_old_iff hM x).mp hz₂)
      ((Map.sameVertex_subdivideEdge_old_iff M x).mp hsv)
  · have e1 : z₁ = M.oldFlag ⟨z₁.1, h1⟩ := Fin.ext rfl
    rw [e1] at hsv
    exact subdivideEdge_newFlag_not_oldVertex M x _ z₂ h2 hsv
  · have e2 : z₂ = M.oldFlag ⟨z₂.1, h2⟩ := Fin.ext rfl
    rw [e2] at hsv
    exact subdivideEdge_newFlag_not_oldVertex M x _ z₁ h1 hsv.symm
  · rcases hnf_old r₁ z₁ hz₁ h1 with h1x | h1t <;> rcases hnf_old r₂ z₂ hz₂ h2 with h2x | h2t
    · exact hdisj x x h1x h2x (M.sameVertex_refl x)
    · exact hn12 ⟨h1x, h2t⟩
    · exact hn21 ⟨h2x, h1t⟩
    · exact hdisj (M.t2 x) (M.t2 x) h1t h2t (M.sameVertex_refl _)

/-! ### Properties of `NodeMap.subdivideEdgeSeq` and `NodeMap.subdivideEdgeList` -/

private lemma subSeqEmb_val (M : NodeMap) (x : Fin M.F) (vs : List ℕ) (z : Fin M.F) :
    (M.subSeqEmb x vs z).1 = z.1 := by
  induction vs generalizing M x z with
  | nil => rfl
  | cons v vs ih => exact ih (M.subdivideEdge x (some v)) (M.toMap.oldFlag x) (M.toMap.oldFlag z)

private lemma subSeqEmb_inj (M : NodeMap) (x : Fin M.F) (vs : List ℕ) :
    Function.Injective (M.subSeqEmb x vs) := fun a b h =>
  Fin.ext (by have := congrArg Fin.val h; rwa [subSeqEmb_val, subSeqEmb_val] at this)

private lemma subdivideEdgeSeq_props {M : NodeMap} (hM : M.IsValid) (x : Fin M.F) (vs : List ℕ)
    (hnd : vs.Nodup) (hfresh : ∀ v ∈ vs, ¬ M.IsNode v) :
    let M' := M.subdivideEdgeSeq x vs
    let emb := M.subSeqEmb x vs
    M'.IsValid ∧
    M'.eulerChar = M.eulerChar ∧
    (M'.IsOrientable ↔ M.IsOrientable) ∧
    (∀ u, M'.IsNode u ↔ M.IsNode u ∨ u ∈ vs) ∧
    (∀ z, M'.lab (emb z) = M.lab z) ∧
    (∀ a b, M'.SameVertex (emb a) (emb b) ↔ M.SameVertex a b) ∧
    (∀ a b, M'.SameFace (emb a) (emb b) ↔ M.SameFace a b) ∧
    (∀ z, M'.t2 (emb z) = emb (M.t2 z)) ∧
    (∀ z, z ≠ x → z ≠ M.t0 x → z ≠ M.t2 x → z ≠ M.t0 (M.t2 x) → M'.t0 (emb z) = emb (M.t0 z)) := by
  induction vs generalizing M x with
  | nil =>
    exact ⟨hM, rfl, Iff.rfl, fun _ => by simp [NodeMap.subdivideEdgeSeq], fun _ => rfl, fun _ _ => Iff.rfl,
      fun _ _ => Iff.rfl, fun _ => rfl, fun _ _ _ _ _ => rfl⟩
  | cons v vs ih =>
    rw [List.nodup_cons] at hnd
    have hv : ¬ M.IsNode v := hfresh v (List.mem_cons_self ..)
    let M₁ := M.subdivideEdge x (some v)
    have hM₁ : M₁.IsValid := nodeMap_subdivideEdge_isValid hM x v hv
    have hfresh₁ : ∀ u ∈ vs, ¬ M₁.IsNode u := by
      intro u hu hnode
      rcases (nodeMap_subdivideEdge_isNode_iff M x v u).mp hnode with h0 | rfl
      · exact hfresh u (List.mem_cons_of_mem v hu) h0
      · exact hnd.1 hu
    obtain ⟨hV, hχ, ho, hN, hlab, hSV, hSF, ht2, ht0⟩ :=
      ih hM₁ (M.toMap.oldFlag x) hnd.2 hfresh₁
    refine ⟨hV, hχ.trans (Map.eulerChar_subdivideEdge hM.1 x),
      ho.trans (Map.isOrientable_subdivideEdge_iff hM.1 x),
      fun u => by
        change (M₁.subdivideEdgeSeq (M.toMap.oldFlag x) vs).IsNode u ↔ _
        rw [hN u, nodeMap_subdivideEdge_isNode_iff]
        simp only [List.mem_cons]; tauto,
      fun z => by
        change (M₁.subdivideEdgeSeq (M.toMap.oldFlag x) vs).lab (M₁.subSeqEmb (M.toMap.oldFlag x) vs (M.toMap.oldFlag z)) = _
        rw [hlab]; simp [M₁, Map.oldFlag, z.2],
      fun a b => (hSV (M.toMap.oldFlag a) (M.toMap.oldFlag b)).trans (Map.sameVertex_subdivideEdge_old_iff M.toMap x),
      fun a b => (hSF (M.toMap.oldFlag a) (M.toMap.oldFlag b)).trans (Map.sameFace_subdivideEdge_old_iff hM.1 x),
      fun z => by
        change (M₁.subdivideEdgeSeq _ vs).t2 (M₁.subSeqEmb _ vs (M.toMap.oldFlag z)) = _
        rw [ht2, show M₁.t2 (M.toMap.oldFlag z) = M.toMap.oldFlag (M.t2 z) from M.toMap.extT2_old z]; rfl,
      fun z h1 h2 h3 h4 => by
        have ht0_1 : M₁.t0 (M.toMap.oldFlag z) = M.toMap.oldFlag (M.t0 z) := by
          simp [M₁, Map.subdivideEdge, Map.oldFlag, z.2, h1, h2, h3, h4]
        have h1' : M.toMap.oldFlag z ≠ M.toMap.oldFlag x := fun h => h1 (M.toMap.oldFlag_injective h)
        have h2' : M.toMap.oldFlag z ≠ M₁.t0 (M.toMap.oldFlag x) := by
          rw [show M₁.t0 (M.toMap.oldFlag x) = M.toMap.newFlag0 by simp [M₁, Map.subdivideEdge, Map.oldFlag, x.2]]
          exact M.toMap.oldFlag_ne_newFlag0 z
        have h3' : M.toMap.oldFlag z ≠ M₁.t2 (M.toMap.oldFlag x) := by
          rw [show M₁.t2 (M.toMap.oldFlag x) = M.toMap.oldFlag (M.t2 x) from M.toMap.extT2_old x]
          exact fun h => h3 (M.toMap.oldFlag_injective h)
        have h4' : M.toMap.oldFlag z ≠ M₁.t0 (M₁.t2 (M.toMap.oldFlag x)) := by
          rw [show M₁.t2 (M.toMap.oldFlag x) = M.toMap.oldFlag (M.t2 x) from M.toMap.extT2_old x]
          rw [show M₁.t0 (M.toMap.oldFlag (M.t2 x)) = M.toMap.newFlag2 by
            simp [M₁, Map.subdivideEdge, Map.oldFlag, (M.t2 x).2, hM.1.t2_ne x, hM.1.t2_ne_t0 x]]
          exact M.toMap.oldFlag_ne_newFlag2 z
        change (M₁.subdivideEdgeSeq _ vs).t0 (M₁.subSeqEmb _ vs (M.toMap.oldFlag z)) = _
        rw [ht0 (M.toMap.oldFlag z) h1' h2' h3' h4', ht0_1]; rfl⟩

private lemma subdivideEdgeSeq_faces_vertexDisjoint {M : NodeMap} (hM : M.IsValid)
    (x r₁ r₂ : Fin M.F) (vs : List ℕ) (hnd : vs.Nodup) (hfresh : ∀ v ∈ vs, ¬ M.IsNode v)
    (hdisj : ∀ z₁ z₂, M.SameFace r₁ z₁ → M.SameFace r₂ z₂ → ¬ M.SameVertex z₁ z₂)
    (hn12 : ¬ (M.SameFace r₁ x ∧ M.SameFace r₂ (M.t2 x)))
    (hn21 : ¬ (M.SameFace r₂ x ∧ M.SameFace r₁ (M.t2 x))) :
    ∀ z₁ z₂, (M.subdivideEdgeSeq x vs).SameFace (M.subSeqEmb x vs r₁) z₁ →
      (M.subdivideEdgeSeq x vs).SameFace (M.subSeqEmb x vs r₂) z₂ →
      ¬ (M.subdivideEdgeSeq x vs).SameVertex z₁ z₂ := by
  induction vs generalizing M x r₁ r₂ with
  | nil => exact hdisj
  | cons v vs ih =>
    rw [List.nodup_cons] at hnd
    let M₁ := M.subdivideEdge x (some v)
    have hM₁ : M₁.IsValid := nodeMap_subdivideEdge_isValid hM x v (hfresh v (List.mem_cons_self ..))
    have hfresh₁ : ∀ u ∈ vs, ¬ M₁.IsNode u := by
      intro u hu hnode
      rcases (nodeMap_subdivideEdge_isNode_iff M x v u).mp hnode with h0 | rfl
      · exact hfresh u (List.mem_cons_of_mem v hu) h0
      · exact hnd.1 hu
    have hdisj₁ := subdivideEdge_faces_vertexDisjoint hM.1 x r₁ r₂ hdisj hn12 hn21
    have ht2x : M₁.t2 (M.toMap.oldFlag x) = M.toMap.oldFlag (M.t2 x) := M.toMap.extT2_old x
    refine ih hM₁ (M.toMap.oldFlag x) (M.toMap.oldFlag r₁) (M.toMap.oldFlag r₂) hnd.2 hfresh₁ hdisj₁ ?_ ?_
    · rintro ⟨h1, h2⟩; rw [ht2x] at h2
      exact hn12 ⟨(Map.sameFace_subdivideEdge_old_iff hM.1 x).mp h1,
                  (Map.sameFace_subdivideEdge_old_iff hM.1 x).mp h2⟩
    · rintro ⟨h1, h2⟩; rw [ht2x] at h2
      exact hn21 ⟨(Map.sameFace_subdivideEdge_old_iff hM.1 x).mp h1,
                  (Map.sameFace_subdivideEdge_old_iff hM.1 x).mp h2⟩

private lemma subdivideEdgeSeq_faceFlags_untouched {M : NodeMap} (hM : M.IsValid)
    (x r : Fin M.F) (vs : List ℕ) (hnd : vs.Nodup) (hfresh : ∀ v ∈ vs, ¬ M.IsNode v)
    (hS : M.IsSimpleFace r) (hr1 : ¬ M.SameFace x r) (hr2 : ¬ M.SameFace (M.t2 x) r) :
    (M.subdivideEdgeSeq x vs).faceFlags (M.subSeqEmb x vs r) = (M.faceFlags r).map (M.subSeqEmb x vs) ∧
    (M.subdivideEdgeSeq x vs).IsSimpleFace (M.subSeqEmb x vs r) := by
  induction vs generalizing M x r with
  | nil => exact ⟨by simp [NodeMap.subdivideEdgeSeq, NodeMap.subSeqEmb], hS⟩
  | cons v vs ih =>
    rw [List.nodup_cons] at hnd
    let M₁ := M.subdivideEdge x (some v)
    have hM₁ : M₁.IsValid := nodeMap_subdivideEdge_isValid hM x v (hfresh v (List.mem_cons_self ..))
    have hfresh₁ : ∀ u ∈ vs, ¬ M₁.IsNode u := by
      intro u hu hnode
      rcases (nodeMap_subdivideEdge_isNode_iff M x v u).mp hnode with h0 | rfl
      · exact hfresh u (List.mem_cons_of_mem v hu) h0
      · exact hnd.1 hu
    obtain ⟨hfl₁, hS₁⟩ := subdivideEdge_faceFlags_untouched hM.1 x r hS hr1 hr2
    have hr1' : ¬ M₁.SameFace (M.toMap.oldFlag x) (M.toMap.oldFlag r) :=
      fun h => hr1 ((Map.sameFace_subdivideEdge_old_iff hM.1 x).mp h)
    have hr2' : ¬ M₁.SameFace (M₁.t2 (M.toMap.oldFlag x)) (M.toMap.oldFlag r) := by
      rw [show M₁.t2 (M.toMap.oldFlag x) = M.toMap.oldFlag (M.t2 x) from M.toMap.extT2_old x]
      exact fun h => hr2 ((Map.sameFace_subdivideEdge_old_iff hM.1 x).mp h)
    obtain ⟨hfl₂, hS₂⟩ := ih hM₁ (M.toMap.oldFlag x) (M.toMap.oldFlag r) hnd.2 hfresh₁ hS₁ hr1' hr2'
    refine ⟨?_, hS₂⟩
    change (M₁.subdivideEdgeSeq _ vs).faceFlags (M₁.subSeqEmb _ vs (M.toMap.oldFlag r)) = _
    rw [hfl₂, hfl₁, List.map_map]; rfl

private lemma list_nil_mid_eq {α : Type*} (P Q : List α) (u : α) :
    P ++ [u] ++ Q = P.map (fun x => x) ++ [u] ++ [] ++ Q.map (fun x => x) := by simp

private lemma subdivideEdgeSeq_faceFlags_fwd {M : NodeMap} (hM : M.IsValid)
    (x r : Fin M.F) (vs : List ℕ) (hnd : vs.Nodup) (hfresh : ∀ v ∈ vs, ¬ M.IsNode v)
    (hS : M.IsSimpleFace r) {P Q : List (Fin M.F)} {u : Fin M.F}
    (hfl_eq : M.faceFlags r = P ++ [u] ++ Q) (hu : u = x ∨ u = M.t2 x) :
    ∃ mid : List (Fin (M.subdivideEdgeSeq x vs).F),
      (M.subdivideEdgeSeq x vs).faceFlags (M.subSeqEmb x vs r) =
        P.map (M.subSeqEmb x vs) ++ [M.subSeqEmb x vs u] ++ mid ++ Q.map (M.subSeqEmb x vs) ∧
      mid.map (M.subdivideEdgeSeq x vs).lab = vs.reverse.map some ∧
      (M.subdivideEdgeSeq x vs).IsSimpleFace (M.subSeqEmb x vs r) := by
  induction vs generalizing M x r P Q u with
  | nil => exact ⟨[], hfl_eq.trans (list_nil_mid_eq P Q u), rfl, hS⟩
  | cons v vs ih =>
    rw [List.nodup_cons] at hnd
    let M₁ := M.subdivideEdge x (some v)
    have hM₁ : M₁.IsValid := nodeMap_subdivideEdge_isValid hM x v (hfresh v (List.mem_cons_self ..))
    have hfresh₁ : ∀ w ∈ vs, ¬ M₁.IsNode w := by
      intro w hw hnode
      rcases (nodeMap_subdivideEdge_isNode_iff M x v w).mp hnode with h0 | rfl
      · exact hfresh w (List.mem_cons_of_mem v hw) h0
      · exact hnd.1 hw
    have hstep : ∃ nf : Fin M₁.F,
        M₁.faceStep (M.toMap.oldFlag u) = nf ∧
        M₁.faceStep nf = M.toMap.oldFlag (M.faceStep u) ∧
        ¬ nf.1 < M.F ∧ M₁.lab nf = some v := by
      rcases hu with hu1 | hu2
      · subst hu1
        exact ⟨M.toMap.newFlag1, (subdivideEdge_faceStep_cases hM.1 u u).1 rfl |>.1,
          (subdivideEdge_faceStep_cases hM.1 u u).1 rfl |>.2,
          by simp [Map.newFlag1], by simp [M₁, Map.newFlag1]⟩
      · subst hu2
        exact ⟨M.toMap.newFlag3, (subdivideEdge_faceStep_cases hM.1 x (M.t2 x)).2.2.1 rfl |>.1,
          (subdivideEdge_faceStep_cases hM.1 x (M.t2 x)).2.2.1 rfl |>.2,
          by simp [Map.newFlag3], by simp [M₁, Map.newFlag3]⟩
    obtain ⟨nf, hs1, hs2, hnf_new, hnf_lab⟩ := hstep
    have hu4 : u = x ∨ u = M.t0 x ∨ u = M.t2 x ∨ u = M.t0 (M.t2 x) := by
      rcases hu with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr (Or.inl rfl))
    obtain ⟨hfl₁, hS₁⟩ := subdivideEdge_faceFlags_insert hM.1 x r hS hfl_eq hs1 hs2 hu4 hnf_new
    have hfl₁' : M₁.faceFlags (M.toMap.oldFlag r) =
        P.map M.toMap.oldFlag ++ [M.toMap.oldFlag u] ++ (nf :: Q.map M.toMap.oldFlag) := by
      simpa [List.append_assoc] using hfl₁
    have hu₁ : M.toMap.oldFlag u = M.toMap.oldFlag x ∨ M.toMap.oldFlag u = M₁.t2 (M.toMap.oldFlag x) := by
      rcases hu with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (M.toMap.extT2_old x).symm
    obtain ⟨mid, hfl₂, hlab₂, hS₂⟩ := ih hM₁ (M.toMap.oldFlag x) (M.toMap.oldFlag r) hnd.2 hfresh₁ hS₁ hfl₁' hu₁
    have hprops := subdivideEdgeSeq_props hM₁ (M.toMap.oldFlag x) vs hnd.2 hfresh₁
    refine ⟨mid ++ [M₁.subSeqEmb (M.toMap.oldFlag x) vs nf], ?_, ?_, hS₂⟩
    · change (M₁.subdivideEdgeSeq _ vs).faceFlags (M₁.subSeqEmb _ vs (M.toMap.oldFlag r)) =
        P.map (fun z => M₁.subSeqEmb (M.toMap.oldFlag x) vs (M.toMap.oldFlag z)) ++
        [M₁.subSeqEmb (M.toMap.oldFlag x) vs (M.toMap.oldFlag u)] ++
        (mid ++ [M₁.subSeqEmb (M.toMap.oldFlag x) vs nf]) ++
        Q.map (fun z => M₁.subSeqEmb (M.toMap.oldFlag x) vs (M.toMap.oldFlag z))
      rw [hfl₂]
      simp [List.map_map, Function.comp_def, List.append_assoc]
    · change (mid ++ [M₁.subSeqEmb (M.toMap.oldFlag x) vs nf]).map (M₁.subdivideEdgeSeq (M.toMap.oldFlag x) vs).lab = _
      rw [List.map_append, List.map_singleton, hlab₂, hprops.2.2.2.2.1 nf, hnf_lab, List.reverse_cons, List.map_append, List.map_singleton]

private lemma subdivideEdgeSeq_faceFlags_bwd {M : NodeMap} (hM : M.IsValid)
    (x r : Fin M.F) (vs : List ℕ) (hnd : vs.Nodup) (hfresh : ∀ v ∈ vs, ¬ M.IsNode v)
    (hS : M.IsSimpleFace r) {P Q : List (Fin M.F)} {u : Fin M.F}
    (hfl_eq : M.faceFlags r = P ++ [u] ++ Q) (hu : u = M.t0 x ∨ u = M.t0 (M.t2 x)) :
    ∃ mid : List (Fin (M.subdivideEdgeSeq x vs).F),
      (M.subdivideEdgeSeq x vs).faceFlags (M.subSeqEmb x vs r) =
        P.map (M.subSeqEmb x vs) ++ [M.subSeqEmb x vs u] ++ mid ++ Q.map (M.subSeqEmb x vs) ∧
      mid.map (M.subdivideEdgeSeq x vs).lab = vs.map some ∧
      (M.subdivideEdgeSeq x vs).IsSimpleFace (M.subSeqEmb x vs r) := by
  induction vs generalizing M x r P Q u with
  | nil => exact ⟨[], hfl_eq.trans (list_nil_mid_eq P Q u), rfl, hS⟩
  | cons v vs ih =>
    rw [List.nodup_cons] at hnd
    let M₁ := M.subdivideEdge x (some v)
    have hM₁ : M₁.IsValid := nodeMap_subdivideEdge_isValid hM x v (hfresh v (List.mem_cons_self ..))
    have hfresh₁ : ∀ w ∈ vs, ¬ M₁.IsNode w := by
      intro w hw hnode
      rcases (nodeMap_subdivideEdge_isNode_iff M x v w).mp hnode with h0 | rfl
      · exact hfresh w (List.mem_cons_of_mem v hw) h0
      · exact hnd.1 hw
    have hstep : ∃ nf : Fin M₁.F,
        M₁.faceStep (M.toMap.oldFlag u) = nf ∧
        M₁.faceStep nf = M.toMap.oldFlag (M.faceStep u) ∧
        ¬ nf.1 < M.F ∧ M₁.lab nf = some v ∧
        (nf = M₁.t0 (M.toMap.oldFlag x) ∨ nf = M₁.t0 (M₁.t2 (M.toMap.oldFlag x))) := by
      rcases hu with hu1 | hu2
      · subst hu1
        exact ⟨M.toMap.newFlag0, (subdivideEdge_faceStep_cases hM.1 x (M.t0 x)).2.1 rfl |>.1,
          (subdivideEdge_faceStep_cases hM.1 x (M.t0 x)).2.1 rfl |>.2,
          by simp [Map.newFlag0], by simp [M₁, Map.newFlag0],
          Or.inl (by simp [M₁, Map.subdivideEdge, Map.oldFlag, x.2])⟩
      · subst hu2
        exact ⟨M.toMap.newFlag2, (subdivideEdge_faceStep_cases hM.1 x (M.t0 (M.t2 x))).2.2.2.1 rfl |>.1,
          (subdivideEdge_faceStep_cases hM.1 x (M.t0 (M.t2 x))).2.2.2.1 rfl |>.2,
          by simp [Map.newFlag2], by simp [M₁, Map.newFlag2],
          Or.inr (by
            rw [show M₁.t2 (M.toMap.oldFlag x) = M.toMap.oldFlag (M.t2 x) from M.toMap.extT2_old x]
            simp [M₁, Map.subdivideEdge, Map.oldFlag, (M.t2 x).2,
              hM.1.t2_ne x, hM.1.t2_ne_t0 x])⟩
    obtain ⟨nf, hs1, hs2, hnf_new, hnf_lab, hnf_eq⟩ := hstep
    have hu4 : u = x ∨ u = M.t0 x ∨ u = M.t2 x ∨ u = M.t0 (M.t2 x) := by
      rcases hu with rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inr rfl))
    obtain ⟨hfl₁, hS₁⟩ := subdivideEdge_faceFlags_insert hM.1 x r hS hfl_eq hs1 hs2 hu4 hnf_new
    have hfl₁' : M₁.faceFlags (M.toMap.oldFlag r) =
        (P.map M.toMap.oldFlag ++ [M.toMap.oldFlag u]) ++ [nf] ++ Q.map M.toMap.oldFlag := by
      simpa [List.append_assoc] using hfl₁
    obtain ⟨mid, hfl₂, hlab₂, hS₂⟩ := ih hM₁ (M.toMap.oldFlag x) (M.toMap.oldFlag r) hnd.2 hfresh₁ hS₁ hfl₁' hnf_eq
    have hprops := subdivideEdgeSeq_props hM₁ (M.toMap.oldFlag x) vs hnd.2 hfresh₁
    refine ⟨M₁.subSeqEmb (M.toMap.oldFlag x) vs nf :: mid, ?_, ?_, hS₂⟩
    · change (M₁.subdivideEdgeSeq _ vs).faceFlags (M₁.subSeqEmb _ vs (M.toMap.oldFlag r)) =
        P.map (fun z => M₁.subSeqEmb (M.toMap.oldFlag x) vs (M.toMap.oldFlag z)) ++
        [M₁.subSeqEmb (M.toMap.oldFlag x) vs (M.toMap.oldFlag u)] ++
        (M₁.subSeqEmb (M.toMap.oldFlag x) vs nf :: mid) ++
        Q.map (fun z => M₁.subSeqEmb (M.toMap.oldFlag x) vs (M.toMap.oldFlag z))
      rw [hfl₂]
      simp [List.map_map, Function.comp_def, List.append_assoc]
    · change (M₁.subSeqEmb (M.toMap.oldFlag x) vs nf :: mid).map (M₁.subdivideEdgeSeq (M.toMap.oldFlag x) vs).lab = _
      rw [List.map_cons, hlab₂, hprops.2.2.2.2.1 nf, hnf_lab, List.map_cons]

private lemma subdivideEdgeList_props {M : NodeMap} (hM : M.IsValid) (x : Fin M.F) (vs : List ℕ)
    (hnd : vs.Nodup) (hfresh : ∀ v ∈ vs, ¬ M.IsNode v) :
    let M' := M.subdivideEdgeList x vs
    let emb := M.subListEmb x vs
    M'.IsValid ∧
    M'.eulerChar = M.eulerChar ∧
    (M'.IsOrientable ↔ M.IsOrientable) ∧
    (∀ u, M'.IsNode u ↔ M.IsNode u ∨ u ∈ vs) ∧
    (∀ z, M'.lab (emb z) = M.lab z) ∧
    (∀ a b, M'.SameVertex (emb a) (emb b) ↔ M.SameVertex a b) ∧
    (∀ a b, M'.SameFace (emb a) (emb b) ↔ M.SameFace a b) ∧
    (∀ z, M'.t2 (emb z) = emb (M.t2 z)) ∧
    (∀ z, z ≠ x → z ≠ M.t0 x → z ≠ M.t2 x → z ≠ M.t0 (M.t2 x) → M'.t0 (emb z) = emb (M.t0 z)) := by
  have h := subdivideEdgeSeq_props hM x vs.reverse (List.nodup_reverse.mpr hnd)
    (fun v hv => hfresh v (List.mem_reverse.mp hv))
  simpa [NodeMap.subdivideEdgeList, NodeMap.subListEmb, List.mem_reverse] using h

private lemma subdivideEdgeList_faceFlags_fwd {M : NodeMap} (hM : M.IsValid)
    (x r : Fin M.F) (vs : List ℕ) (hnd : vs.Nodup) (hfresh : ∀ v ∈ vs, ¬ M.IsNode v)
    (hS : M.IsSimpleFace r) {P Q : List (Fin M.F)} {u : Fin M.F}
    (hfl_eq : M.faceFlags r = P ++ [u] ++ Q) (hu : u = x ∨ u = M.t2 x) :
    ∃ mid : List (Fin (M.subdivideEdgeList x vs).F),
      (M.subdivideEdgeList x vs).faceFlags (M.subListEmb x vs r) =
        P.map (M.subListEmb x vs) ++ [M.subListEmb x vs u] ++ mid ++ Q.map (M.subListEmb x vs) ∧
      mid.map (M.subdivideEdgeList x vs).lab = vs.map some ∧
      (M.subdivideEdgeList x vs).IsSimpleFace (M.subListEmb x vs r) := by
  obtain ⟨mid, hfl, hml, hSr⟩ := subdivideEdgeSeq_faceFlags_fwd hM x r vs.reverse
    (List.nodup_reverse.mpr hnd) (fun v hv => hfresh v (List.mem_reverse.mp hv)) hS hfl_eq hu
  rw [List.reverse_reverse] at hml
  exact ⟨mid, hfl, hml, hSr⟩

private lemma subdivideEdgeList_faceFlags_bwd {M : NodeMap} (hM : M.IsValid)
    (x r : Fin M.F) (vs : List ℕ) (hnd : vs.Nodup) (hfresh : ∀ v ∈ vs, ¬ M.IsNode v)
    (hS : M.IsSimpleFace r) {P Q : List (Fin M.F)} {u : Fin M.F}
    (hfl_eq : M.faceFlags r = P ++ [u] ++ Q) (hu : u = M.t0 x ∨ u = M.t0 (M.t2 x)) :
    ∃ mid : List (Fin (M.subdivideEdgeList x vs).F),
      (M.subdivideEdgeList x vs).faceFlags (M.subListEmb x vs r) =
        P.map (M.subListEmb x vs) ++ [M.subListEmb x vs u] ++ mid ++ Q.map (M.subListEmb x vs) ∧
      mid.map (M.subdivideEdgeList x vs).lab = vs.reverse.map some ∧
      (M.subdivideEdgeList x vs).IsSimpleFace (M.subListEmb x vs r) :=
  subdivideEdgeSeq_faceFlags_bwd hM x r vs.reverse (List.nodup_reverse.mpr hnd)
    (fun v hv => hfresh v (List.mem_reverse.mp hv)) hS hfl_eq hu

private lemma subdivideEdgeList_faceFlags_untouched {M : NodeMap} (hM : M.IsValid)
    (x r : Fin M.F) (vs : List ℕ) (hnd : vs.Nodup) (hfresh : ∀ v ∈ vs, ¬ M.IsNode v)
    (hS : M.IsSimpleFace r) (hr1 : ¬ M.SameFace x r) (hr2 : ¬ M.SameFace (M.t2 x) r) :
    (M.subdivideEdgeList x vs).faceFlags (M.subListEmb x vs r) = (M.faceFlags r).map (M.subListEmb x vs) ∧
    (M.subdivideEdgeList x vs).IsSimpleFace (M.subListEmb x vs r) :=
  subdivideEdgeSeq_faceFlags_untouched hM x r vs.reverse (List.nodup_reverse.mpr hnd)
    (fun v hv => hfresh v (List.mem_reverse.mp hv)) hS hr1 hr2

private lemma subdivideEdgeList_faces_vertexDisjoint {M : NodeMap} (hM : M.IsValid)
    (x r₁ r₂ : Fin M.F) (vs : List ℕ) (hnd : vs.Nodup) (hfresh : ∀ v ∈ vs, ¬ M.IsNode v)
    (hdisj : ∀ z₁ z₂, M.SameFace r₁ z₁ → M.SameFace r₂ z₂ → ¬ M.SameVertex z₁ z₂)
    (hn12 : ¬ (M.SameFace r₁ x ∧ M.SameFace r₂ (M.t2 x)))
    (hn21 : ¬ (M.SameFace r₂ x ∧ M.SameFace r₁ (M.t2 x))) :
    ∀ z₁ z₂, (M.subdivideEdgeList x vs).SameFace (M.subListEmb x vs r₁) z₁ →
      (M.subdivideEdgeList x vs).SameFace (M.subListEmb x vs r₂) z₂ →
      ¬ (M.subdivideEdgeList x vs).SameVertex z₁ z₂ :=
  subdivideEdgeSeq_faces_vertexDisjoint hM x r₁ r₂ vs.reverse (List.nodup_reverse.mpr hnd)
    (fun v hv => hfresh v (List.mem_reverse.mp hv)) hdisj hn12 hn21

/-- Convenient `AppearsAround` from `faceLabs = ω.map some`. -/
public theorem NodeMap.appearsAround_of_faceLabs {M : NodeMap} {r : Fin M.F} {ω : List ℕ}
    (h : M.faceLabs r = ω.map some) : M.AppearsAround r ω := by
  have hlen : M.faceLength r = ω.length := by
    have := congrArg List.length h
    simpa [NodeMap.faceLabs, Map.faceFlags] using this
  refine ⟨r, M.sameFace_refl r, fun i => i.1, fun _ _ hij => hij, fun i => by dsimp only; have := i.2; omega, fun i => ?_⟩
  have hget := congrArg (fun l => l[i.1]?) h
  have hi : i.1 < M.faceLength r := by omega
  simp only [NodeMap.faceLabs, Map.faceFlags, List.getElem?_map, List.getElem?_ofFn,
    hi, ↓reduceDIte, List.getElem?_eq_getElem i.2, Option.map_some] at hget
  exact Option.some.inj hget

end SubdivideNodeMap

/-! ## 4. Pasting helper keyed by `faceLabs` equality -/

section PasteByFaceLabs

public theorem NodeMap.pasteSimpleFace_by_faceLabs {M₁ M₂ : NodeMap} {x₁ : Fin M₁.F} {x₂ : Fin M₂.F}
    (h1 : M₁.IsValid) (h2 : M₂.IsValid)
    (hS₁ : M₁.IsSimpleFace x₁) (hS₂ : M₂.IsSimpleFace x₂)
    (hlabs : M₁.faceLabs x₁ = M₂.faceLabs x₂)
    (hdisj_nodes : ∀ v, M₁.IsNode v → M₂.IsNode v → some v ∈ M₁.faceLabs x₁) :
    let hL : M₁.faceLength x₁ = M₂.faceLength x₂ := by
      have := congrArg List.length hlabs; simpa [NodeMap.faceLabs, Map.faceFlags] using this
    let P := M₁.pasteSimpleFace M₂ x₁ x₂ h1.1 h2.1 hL hS₂
    let inL := Map.pasteInL M₁.toMap M₂.toMap x₁ x₂ h1.1 h2.1 hL hS₂
    let inR := Map.pasteInR M₁.toMap M₂.toMap x₁ x₂ h1.1 h2.1 hL hS₂
    P.IsValid ∧
    P.eulerChar = M₁.eulerChar + M₂.eulerChar - 2 ∧
    (P.IsOrientable ↔ M₁.IsOrientable ∧ M₂.IsOrientable) ∧
    (∀ v, P.IsNode v ↔ M₁.IsNode v ∨ M₂.IsNode v) ∧
    (∀ f (hf : ¬ M₁.SameFace x₁ f), P.faceLabs (inL f hf) = M₁.faceLabs f ∧
      (M₁.IsSimpleFace f → P.IsSimpleFace (inL f hf))) ∧
    (∀ f (hf : ¬ M₂.SameFace x₂ f), P.faceLabs (inR f hf) = M₂.faceLabs f ∧
      (M₂.IsSimpleFace f → P.IsSimpleFace (inR f hf))) ∧
    (∀ a ha b hb, P.SameFace (inL a ha) (inL b hb) ↔ M₁.SameFace a b) ∧
    (∀ a ha b hb, P.SameFace (inR a ha) (inR b hb) ↔ M₂.SameFace a b) ∧
    (∀ a ha b hb, ¬ P.SameFace (inL a ha) (inR b hb)) ∧
    (∀ a ha b hb, P.SameVertex (inL a ha) (inL b hb) ↔ M₁.SameVertex a b) ∧
    (∀ a ha b hb, P.SameVertex (inR a ha) (inR b hb) ↔ M₂.SameVertex a b) := by
  intro hL P inL inR
  have hmatch : ∀ i : Fin (M₁.faceLength x₁),
      M₁.lab (M₁.faceStep^[i.1] x₁) = M₂.lab (M₂.faceStep^[i.1] x₂) := by
    intro i
    have hget := congrArg (fun l => l[i.1]?) hlabs
    have hi2 : i.1 < M₂.faceLength x₂ := hL ▸ i.2
    simp only [NodeMap.faceLabs, Map.faceFlags, List.getElem?_map, List.getElem?_ofFn,
      i.2, hi2, ↓reduceDIte, Option.map_some] at hget
    exact Option.some.inj hget
  have hdn : ∀ v, M₁.IsNode v → M₂.IsNode v →
      ∃ i : Fin (M₁.faceLength x₁), M₁.lab (M₁.faceStep^[i.1] x₁) = some v := by
    intro v hv1 hv2
    have hm := hdisj_nodes v hv1 hv2
    simp only [NodeMap.faceLabs, Map.faceFlags, List.mem_map, List.mem_ofFn] at hm
    obtain ⟨_, ⟨i, rfl⟩, hlab⟩ := hm
    exact ⟨i, hlab⟩
  have hPval := NodeMap.pasteSimpleFace_isValid h1 h2 hL hS₁ hS₂ hmatch hdn
  have hPprop := Map.pasteFace_properties h1.1 h2.1 hL hS₂
  have hPnode := NodeMap.pasteSimpleFace_isNode_iff h1 h2 hL hS₁ hS₂
  obtain ⟨hSFL, hSFR, hSFLR⟩ := pasteFace_sameFace_characterization h1.1 h2.1 hL hS₂
  obtain ⟨hSVL, hSVR, _⟩ := pasteFace_sameVertex_characterization h1.1 h2.1 hL hS₁ hS₂
  have hL_eq := Map.pasteInL_eq M₁.toMap M₂.toMap x₁ x₂ h1.1 h2.1 hL hS₂
  have hR_eq := Map.pasteInR_eq M₁.toMap M₂.toMap x₁ x₂ h1.1 h2.1 hL hS₂
  have hlabL : ∀ a ha, P.lab (inL a ha) = M₁.lab a := fun a ha => by
    simp [P, inL, hL_eq]
  have hlabR : ∀ a ha, P.lab (inR a ha) = M₂.lab a := fun a ha => by
    simp [P, inR, hR_eq]
  have hiterL : ∀ f (hf : ¬ M₁.SameFace x₁ f) n,
      P.faceStep^[n] (inL f hf) =
        inL (M₁.faceStep^[n] f) (fun h => hf (h.trans (M₁.toMap.sameFace_faceStep_iterate f n).symm)) := by
    intro f hf n; induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, Map.pasteFace_faceStep_L]
      dsimp only [inL]; rw [hL_eq, hL_eq]
      congr 1; exact congrArg Sum.inl (Subtype.ext (Function.iterate_succ_apply' M₁.faceStep n f).symm)
  have hstepR : ∀ z hz, P.faceStep (inR z hz) =
      inR (M₂.faceStep z) (fun h => hz (h.trans (M₂.toMap.sameFace_faceStep z).symm)) := fun z hz => by
    unfold Map.faceStep; rw [Map.pasteFace_t0_R, Map.pasteFace_t1_R]
  have hiterR : ∀ f (hf : ¬ M₂.SameFace x₂ f) n,
      P.faceStep^[n] (inR f hf) =
        inR (M₂.faceStep^[n] f) (fun h => hf (h.trans (M₂.toMap.sameFace_faceStep_iterate f n).symm)) := by
    intro f hf n; induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, hstepR]
      dsimp only [inR]; rw [hR_eq, hR_eq]
      congr 1; exact congrArg Sum.inr (Subtype.ext (Function.iterate_succ_apply' M₂.faceStep n f).symm)
  have hflR : ∀ f (hf : ¬ M₂.SameFace x₂ f), P.faceLength (inR f hf) = M₂.faceLength f := by
    intro f hf; unfold Map.faceLength; rw [Function.minimalPeriod_eq_minimalPeriod_iff]
    intro n; change P.faceStep^[n] (inR f hf) = inR f hf ↔ M₂.faceStep^[n] f = f
    rw [hiterR f hf n]
    exact ⟨fun hEq => by
        dsimp only [inR] at hEq
        rw [hR_eq, hR_eq] at hEq
        exact congrArg Subtype.val (Sum.inr.inj ((Map.pasteEquiv M₁.toMap M₂.toMap x₁ x₂).symm.injective hEq)),
      fun hEq => by
        dsimp only [inR]; rw [hR_eq, hR_eq]
        have hsub : (⟨M₂.faceStep^[n] f, fun h => hf (h.trans (M₂.toMap.sameFace_faceStep_iterate f n).symm)⟩ :
            { z : Fin M₂.F // ¬ M₂.SameFace x₂ z }) = ⟨f, hf⟩ := Subtype.ext hEq
        rw [hsub]⟩
  refine ⟨hPval, hPprop.2.1, hPprop.2.2, hPnode, ?_, ?_, hSFL, hSFR, hSFLR, hSVL, hSVR⟩
  · intro f hf
    have hflL : P.faceLength (inL f hf) = M₁.faceLength f :=
      Map.pasteFace_faceLength_L h1.1 h2.1 hL hS₂ f hf
    refine ⟨?_, fun hSf => ?_⟩
    · apply List.ext_getElem
      · simp [NodeMap.faceLabs, Map.faceFlags, hflL]
      · intro k hk1 hk2
        simp [NodeMap.faceLabs, Map.faceFlags, hiterL f hf k, hlabL]
    · refine ⟨fun z hzf hzt2 => ?_, fun i j hij => ?_⟩
      · rcases he : Map.pasteEquiv M₁.toMap M₂.toMap x₁ x₂ z with p | p
        · have hz : z = inL p.1 p.2 := by dsimp only [inL]; rw [hL_eq, ← he, Equiv.symm_apply_apply]
          rw [hz] at hzf hzt2
          have h1f := (hSFL f hf p.1 p.2).mp hzf
          by_cases h2x : M₁.SameFace x₁ (M₁.t2 p.1)
          · rw [Map.pasteFace_t2_L_in h1.1 h2.1 hL hS₂ p.1 p.2 h2x] at hzt2
            exact hSFLR f hf _ _ hzt2
          · rw [Map.pasteFace_t2_L_out h1.1 h2.1 hL hS₂ p.1 p.2 h2x] at hzt2
            exact hSf.1 p.1 h1f ((hSFL f hf _ _).mp hzt2)
        · have hz : z = inR p.1 p.2 := by dsimp only [inR]; rw [hR_eq, ← he, Equiv.symm_apply_apply]
          rw [hz] at hzf; exact hSFLR f hf p.1 p.2 hzf
      · rw [hiterL f hf i.1, hiterL f hf j.1] at hij
        have := hSf.2 ⟨i.1, hflL ▸ i.2⟩ ⟨j.1, hflL ▸ j.2⟩ ((hSVL _ _ _ _).mp hij)
        exact Fin.ext (Fin.mk.inj this)
  · intro f hf
    refine ⟨?_, fun hSf => ?_⟩
    · apply List.ext_getElem
      · simp [NodeMap.faceLabs, Map.faceFlags, hflR f hf]
      · intro k hk1 hk2
        simp [NodeMap.faceLabs, Map.faceFlags, hiterR f hf k, hlabR]
    · refine ⟨fun z hzf hzt2 => ?_, fun i j hij => ?_⟩
      · rcases he : Map.pasteEquiv M₁.toMap M₂.toMap x₁ x₂ z with p | p
        · have hz : z = inL p.1 p.2 := by dsimp only [inL]; rw [hL_eq, ← he, Equiv.symm_apply_apply]
          rw [hz] at hzf; exact hSFLR p.1 p.2 f hf hzf.symm
        · have hz : z = inR p.1 p.2 := by dsimp only [inR]; rw [hR_eq, ← he, Equiv.symm_apply_apply]
          rw [hz] at hzf hzt2
          have h1f := (hSFR f hf p.1 p.2).mp hzf
          by_cases h2x : M₂.SameFace x₂ (M₂.t2 p.1)
          · let w := (Map.faceBij h1.1 h2.1 x₁ x₂ hL).symm ⟨M₂.t2 p.1, h2x⟩
            rw [Map.pasteFace_t2_R_toL h1.1 h2.1 hL hS₂ p.1 p.2 h2x (hS₁.1 w.1 w.2)] at hzt2
            exact hSFLR _ _ f hf hzt2.symm
          · rw [Map.pasteFace_t2_R_out h1.1 h2.1 hL hS₂ p.1 p.2 h2x] at hzt2
            exact hSf.1 p.1 h1f ((hSFR f hf _ _).mp hzt2)
      · rw [hiterR f hf i.1, hiterR f hf j.1] at hij
        have := hSf.2 ⟨i.1, hflR f hf ▸ i.2⟩ ⟨j.1, hflR f hf ▸ j.2⟩ ((hSVR _ _ _ _).mp hij)
        exact Fin.ext (Fin.mk.inj this)

end PasteByFaceLabs

/-! ## 5. Multi-edge subdivision and the three band skeletons (`AA^R`, `AA`, `ABA^R B^R`) -/

section BandSkeletons

private lemma list_nodup_append_disj {α : Type*} {l₁ l₂ : List α}
    (h : (l₁ ++ l₂).Nodup) : l₁.Nodup ∧ l₂.Nodup ∧ ∀ x ∈ l₁, x ∉ l₂ := by
  rw [List.nodup_append] at h
  exact ⟨h.1, h.2.1, fun x hx1 hx2 => h.2.2 x hx1 x hx2 rfl⟩

private abbrev mkBaseNodeMap (M : Map) {K : ℕ} (vCls : Fin M.F → Fin K) (corners : Fin K → ℕ) : NodeMap where
  toMap := M
  lab z := some (corners (vCls z))

private lemma mkBaseNodeMap_isValid {M : Map} (hM : M.IsClosed) {K : ℕ}
    (vCls : Fin M.F → Fin K) (hv : ∀ a b, M.SameVertex a b ↔ vCls a = vCls b)
    (corners : Fin K → ℕ) (hinj : Function.Injective corners) :
    (mkBaseNodeMap M vCls corners).IsValid := by
  refine ⟨hM, fun z => ⟨?_, ?_⟩, fun a b u ha hb => ?_⟩
  · simp [mkBaseNodeMap, (hv _ _).mp (M.sameVertex_t1 z)]
  · simp [mkBaseNodeMap, (hv _ _).mp (M.sameVertex_t2 z)]
  · simp only [Option.some.injEq] at ha hb
    exact (hv a b).mpr (hinj (ha.trans hb.symm))

/-- Subdivide a list of distinct edges of `M0` sequentially via `NodeMap.subdivideEdgeList`. -/
private def subEdgesUpTo (M0 : NodeMap) (edges : List (Fin M0.F × List ℕ)) :
    (M : NodeMap) × (Fin M0.F → Fin M.F) :=
  edges.foldl
    (fun ⟨M, emb⟩ ⟨x, vs⟩ => ⟨M.subdivideEdgeList (emb x) vs, fun z => M.subListEmb (emb x) vs (emb z)⟩)
    ⟨M0, id⟩

private lemma subEdgesUpTo_props (M0 : NodeMap) (hM0 : M0.IsValid)
    (edges : List (Fin M0.F × List ℕ))
    (hnd_all : (edges.flatMap Prod.snd).Nodup)
    (hfresh : ∀ p ∈ edges, ∀ v ∈ p.2, ¬ M0.IsNode v)
    (hdisj_e : ∀ i j : Fin edges.length, i ≠ j →
      edges[i].1 ≠ edges[j].1 ∧ edges[i].1 ≠ M0.t0 edges[j].1 ∧
      edges[i].1 ≠ M0.t2 edges[j].1 ∧ edges[i].1 ≠ M0.t0 (M0.t2 edges[j].1)) :
    let res := subEdgesUpTo M0 edges
    res.1.IsValid ∧
    res.1.eulerChar = M0.eulerChar ∧
    (res.1.IsOrientable ↔ M0.IsOrientable) ∧
    (∀ u, res.1.IsNode u ↔ M0.IsNode u ∨ u ∈ edges.flatMap Prod.snd) ∧
    (∀ z, res.1.lab (res.2 z) = M0.lab z) ∧
    (∀ a b, res.1.SameFace (res.2 a) (res.2 b) ↔ M0.SameFace a b) ∧
    (∀ z, res.1.t2 (res.2 z) = res.2 (M0.t2 z)) ∧
    (∀ z, (∀ p ∈ edges, z ≠ p.1 ∧ z ≠ M0.t0 p.1 ∧ z ≠ M0.t2 p.1 ∧ z ≠ M0.t0 (M0.t2 p.1)) →
      res.1.t0 (res.2 z) = res.2 (M0.t0 z)) ∧
    Function.Injective res.2 := by
  induction edges using List.reverseRecOn with
  | nil =>
    exact ⟨hM0, rfl, Iff.rfl, fun _ => by simp [subEdgesUpTo], fun _ => rfl, fun _ _ => Iff.rfl,
      fun _ => rfl, fun _ _ => rfl, Function.injective_id⟩
  | append_singleton es p ih =>
    have hflat : (es ++ [p]).flatMap Prod.snd = es.flatMap Prod.snd ++ p.2 := by simp
    rw [hflat, List.nodup_append] at hnd_all
    have hdisj_es : ∀ i j : Fin es.length, i ≠ j →
        es[i].1 ≠ es[j].1 ∧ es[i].1 ≠ M0.t0 es[j].1 ∧
        es[i].1 ≠ M0.t2 es[j].1 ∧ es[i].1 ≠ M0.t0 (M0.t2 es[j].1) := by
      intro i j hij
      have h := hdisj_e ⟨i.1, by simp only [List.length_append, List.length_singleton]; omega⟩
        ⟨j.1, by simp only [List.length_append, List.length_singleton]; omega⟩ (fun heq => hij (Fin.ext (Fin.mk.inj heq)))
      simpa [List.getElem_append_left i.2, List.getElem_append_left j.2] using h
    obtain ⟨hV, hχ, ho, hN, hlab, hSF, ht2, ht0, hinj⟩ :=
      ih hnd_all.1 (fun q hq => hfresh q (List.mem_append_left _ hq)) hdisj_es
    let M1 := (subEdgesUpTo M0 es).1
    let emb1 := (subEdgesUpTo M0 es).2
    have hfr_p : ∀ v ∈ p.2, ¬ M1.IsNode v := by
      intro v hv hn
      rcases (hN v).mp hn with h0 | h1
      · exact hfresh p (List.mem_append_right _ (List.mem_singleton_self p)) v hv h0
      · exact hnd_all.2.2 v h1 v hv rfl
    obtain ⟨hV', hχ', ho', hN', hlab', _, hSF', ht2', ht0'⟩ :=
      subdivideEdgeList_props hV (emb1 p.1) p.2 hnd_all.2.1 hfr_p
    have hres : subEdgesUpTo M0 (es ++ [p]) = ⟨M1.subdivideEdgeList (emb1 p.1) p.2, fun z => M1.subListEmb (emb1 p.1) p.2 (emb1 z)⟩ := by
      simp [subEdgesUpTo, M1, emb1]
    rw [hres]
    have hp_not_es : ∀ q ∈ es, p.1 ≠ q.1 ∧ p.1 ≠ M0.t0 q.1 ∧ p.1 ≠ M0.t2 q.1 ∧ p.1 ≠ M0.t0 (M0.t2 q.1) := by
      intro q hq
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
      have h := hdisj_e ⟨es.length, by simp⟩ ⟨i, by simp; omega⟩ (fun heq => by have := Fin.mk.inj heq; omega)
      simpa [List.getElem_append_left hi] using h
    have hp_t0 : M1.t0 (emb1 p.1) = emb1 (M0.t0 p.1) := ht0 p.1 hp_not_es
    have hp_t2 : M1.t2 (emb1 p.1) = emb1 (M0.t2 p.1) := ht2 p.1
    have hp_t0t2 : M1.t0 (M1.t2 (emb1 p.1)) = emb1 (M0.t0 (M0.t2 p.1)) := by
      rw [hp_t2]; refine ht0 (M0.t2 p.1) fun q hq => ?_
      have h := hp_not_es q hq
      refine ⟨fun heq => h.2.2.1 (by rw [← heq, hM0.1.t2_t2]),
        fun heq => h.2.2.2 (by have h' := congrArg M0.t2 heq; rw [hM0.1.t2_t2, ← hM0.1.t0_t2] at h'; exact h'),
        fun heq => h.1 (hM0.1.t2_injective heq),
        fun heq => h.2.1 (hM0.1.t2_injective (by rw [← hM0.1.t0_t2]; exact heq))⟩
    refine ⟨hV', hχ'.trans hχ, ho'.trans ho,
      fun u => by rw [hN', hN, hflat]; simp only [List.mem_append]; tauto,
      fun z => (hlab' (emb1 z)).trans (hlab z),
      fun a b => (hSF' (emb1 a) (emb1 b)).trans (hSF a b),
      fun z => by rw [ht2' (emb1 z), ht2 z],
      fun z hz => by
        have hzp := hz p (List.mem_append_right _ (List.mem_singleton_self p))
        have hzes : ∀ q ∈ es, z ≠ q.1 ∧ z ≠ M0.t0 q.1 ∧ z ≠ M0.t2 q.1 ∧ z ≠ M0.t0 (M0.t2 q.1) :=
          fun q hq => hz q (List.mem_append_left _ hq)
        rw [ht0' (emb1 z) (fun h => hzp.1 (hinj h))
          (by rw [hp_t0]; exact fun h => hzp.2.1 (hinj h))
          (by rw [hp_t2]; exact fun h => hzp.2.2.1 (hinj h))
          (by rw [hp_t0t2]; exact fun h => hzp.2.2.2 (hinj h)), ht0 z hzes],
      (subSeqEmb_inj M1 (emb1 p.1) p.2.reverse).comp hinj⟩

private lemma subEdgesUpTo_faces_vertexDisjoint (M0 : NodeMap) (hM0 : M0.IsValid)
    (edges : List (Fin M0.F × List ℕ)) (r₁ r₂ : Fin M0.F)
    (hnd_all : (edges.flatMap Prod.snd).Nodup)
    (hfresh : ∀ p ∈ edges, ∀ v ∈ p.2, ¬ M0.IsNode v)
    (hdisj_e : ∀ i j : Fin edges.length, i ≠ j →
      edges[i].1 ≠ edges[j].1 ∧ edges[i].1 ≠ M0.t0 edges[j].1 ∧
      edges[i].1 ≠ M0.t2 edges[j].1 ∧ edges[i].1 ≠ M0.t0 (M0.t2 edges[j].1))
    (hdisj : ∀ z₁ z₂, M0.SameFace r₁ z₁ → M0.SameFace r₂ z₂ → ¬ M0.SameVertex z₁ z₂)
    (hno_shared : ∀ p ∈ edges,
      ¬ (M0.SameFace r₁ p.1 ∧ M0.SameFace r₂ (M0.t2 p.1)) ∧
      ¬ (M0.SameFace r₂ p.1 ∧ M0.SameFace r₁ (M0.t2 p.1))) :
    let res := subEdgesUpTo M0 edges
    ∀ z₁ z₂, res.1.SameFace (res.2 r₁) z₁ → res.1.SameFace (res.2 r₂) z₂ → ¬ res.1.SameVertex z₁ z₂ := by
  induction edges using List.reverseRecOn with
  | nil => exact hdisj
  | append_singleton es p ih =>
    have hflat : (es ++ [p]).flatMap Prod.snd = es.flatMap Prod.snd ++ p.2 := by simp
    rw [hflat, List.nodup_append] at hnd_all
    have hdisj_es : ∀ i j : Fin es.length, i ≠ j →
        es[i].1 ≠ es[j].1 ∧ es[i].1 ≠ M0.t0 es[j].1 ∧
        es[i].1 ≠ M0.t2 es[j].1 ∧ es[i].1 ≠ M0.t0 (M0.t2 es[j].1) := by
      intro i j hij
      have h := hdisj_e ⟨i.1, by simp only [List.length_append, List.length_singleton]; omega⟩
        ⟨j.1, by simp only [List.length_append, List.length_singleton]; omega⟩ (fun heq => hij (Fin.ext (Fin.mk.inj heq)))
      simpa [List.getElem_append_left i.2, List.getElem_append_left j.2] using h
    have hdisj1 := ih hnd_all.1 (fun q hq => hfresh q (List.mem_append_left _ hq)) hdisj_es
      (fun q hq => hno_shared q (List.mem_append_left _ hq))
    obtain ⟨hV1, _, _, hN1, _, hSF1, ht2_1, _, _⟩ :=
      subEdgesUpTo_props M0 hM0 es hnd_all.1 (fun q hq => hfresh q (List.mem_append_left _ hq)) hdisj_es
    let M1 := (subEdgesUpTo M0 es).1
    let emb1 := (subEdgesUpTo M0 es).2
    have hfr_p : ∀ v ∈ p.2, ¬ M1.IsNode v := by
      intro v hv hn
      rcases (hN1 v).mp hn with h0 | h1
      · exact hfresh p (List.mem_append_right _ (List.mem_singleton_self p)) v hv h0
      · exact hnd_all.2.2 v h1 v hv rfl
    have hns := hno_shared p (List.mem_append_right _ (List.mem_singleton_self p))
    have hres : subEdgesUpTo M0 (es ++ [p]) =
        ⟨M1.subdivideEdgeList (emb1 p.1) p.2, fun z => M1.subListEmb (emb1 p.1) p.2 (emb1 z)⟩ := by
      simp [subEdgesUpTo, M1, emb1]
    rw [hres]
    refine subdivideEdgeList_faces_vertexDisjoint hV1 (emb1 p.1) (emb1 r₁) (emb1 r₂) p.2 hnd_all.2.1 hfr_p hdisj1 ?_ ?_
    · rintro ⟨h1, h2⟩; rw [ht2_1] at h2
      exact hns.1 ⟨(hSF1 _ _).mp h1, (hSF1 _ _).mp h2⟩
    · rintro ⟨h1, h2⟩; rw [ht2_1] at h2
      exact hns.2 ⟨(hSF1 _ _).mp h1, (hSF1 _ _).mp h2⟩

/-- Exact `faceLabs` expansion for any simple face `r` of `M0` after `subEdgesUpTo M0 edges`. -/
private def expandFlag (M0 : NodeMap) (edges : List (Fin M0.F × List ℕ)) (u : Fin M0.F) :
    List (Option ℕ) :=
  match edges.find? (fun p => decide (u = p.1 ∨ u = M0.t0 p.1 ∨ u = M0.t2 p.1 ∨ u = M0.t0 (M0.t2 p.1))) with
  | none => [M0.lab u]
  | some p =>
    if u = p.1 ∨ u = M0.t2 p.1 then M0.lab u :: p.2.map some
    else M0.lab u :: p.2.reverse.map some

private lemma subEdgesUpTo_faceLabs (M0 : NodeMap) (hM0 : M0.IsValid)
    (edges : List (Fin M0.F × List ℕ))
    (hnd_all : (edges.flatMap Prod.snd).Nodup)
    (hfresh : ∀ p ∈ edges, ∀ v ∈ p.2, ¬ M0.IsNode v)
    (hdisj_e : ∀ i j : Fin edges.length, i ≠ j →
      edges[i].1 ≠ edges[j].1 ∧ edges[i].1 ≠ M0.t0 edges[j].1 ∧
      edges[i].1 ≠ M0.t2 edges[j].1 ∧ edges[i].1 ≠ M0.t0 (M0.t2 edges[j].1))
    (r : Fin M0.F) (hSr : M0.IsSimpleFace r) :
    let res := subEdgesUpTo M0 edges
    res.1.IsSimpleFace (res.2 r) ∧
    res.1.faceLabs (res.2 r) = (M0.faceFlags r).flatMap (expandFlag M0 edges) := by
  suffices h : ∃ blocks : Fin M0.F → List (Fin (subEdgesUpTo M0 edges).1.F),
      (subEdgesUpTo M0 edges).1.IsSimpleFace ((subEdgesUpTo M0 edges).2 r) ∧
      (subEdgesUpTo M0 edges).1.faceFlags ((subEdgesUpTo M0 edges).2 r) =
        (M0.faceFlags r).flatMap (fun u => (subEdgesUpTo M0 edges).2 u :: blocks u) ∧
      ∀ u ∈ M0.faceFlags r,
        ((subEdgesUpTo M0 edges).2 u :: blocks u).map (subEdgesUpTo M0 edges).1.lab = expandFlag M0 edges u by
    obtain ⟨blocks, hSr', hfl, hbl⟩ := h
    refine ⟨hSr', ?_⟩
    unfold NodeMap.faceLabs
    rw [hfl, List.map_flatMap]
    exact List.flatMap_congr hbl
  induction edges using List.reverseRecOn with
  | nil =>
    refine ⟨fun _ => [], hSr, by simp [subEdgesUpTo], fun u _ => by simp [subEdgesUpTo, expandFlag]⟩
  | append_singleton es p ih =>
    have hflat : (es ++ [p]).flatMap Prod.snd = es.flatMap Prod.snd ++ p.2 := by simp
    rw [hflat, List.nodup_append] at hnd_all
    have hdisj_es : ∀ i j : Fin es.length, i ≠ j →
        es[i].1 ≠ es[j].1 ∧ es[i].1 ≠ M0.t0 es[j].1 ∧
        es[i].1 ≠ M0.t2 es[j].1 ∧ es[i].1 ≠ M0.t0 (M0.t2 es[j].1) := by
      intro i j hij
      have h := hdisj_e ⟨i.1, by simp only [List.length_append, List.length_singleton]; omega⟩
        ⟨j.1, by simp only [List.length_append, List.length_singleton]; omega⟩ (fun heq => hij (Fin.ext (Fin.mk.inj heq)))
      simpa [List.getElem_append_left i.2, List.getElem_append_left j.2] using h
    obtain ⟨blocks, hSr1, hfl1, hbl1⟩ :=
      ih hnd_all.1 (fun q hq => hfresh q (List.mem_append_left _ hq)) hdisj_es
    obtain ⟨hV1, _, _, hN1, hlab1, hSF1, ht2_1, ht0_1, _⟩ :=
      subEdgesUpTo_props M0 hM0 es hnd_all.1 (fun q hq => hfresh q (List.mem_append_left _ hq)) hdisj_es
    let M1 := (subEdgesUpTo M0 es).1
    let emb1 := (subEdgesUpTo M0 es).2
    have hfr_p : ∀ v ∈ p.2, ¬ M1.IsNode v := by
      intro v hv hn
      rcases (hN1 v).mp hn with h0 | h1
      · exact hfresh p (List.mem_append_right _ (List.mem_singleton_self p)) v hv h0
      · exact hnd_all.2.2 v h1 v hv rfl
    have hres : subEdgesUpTo M0 (es ++ [p]) =
        ⟨M1.subdivideEdgeList (emb1 p.1) p.2, fun z => M1.subListEmb (emb1 p.1) p.2 (emb1 z)⟩ := by
      simp [subEdgesUpTo, M1, emb1]
    rw [hres]
    let e' := M1.subListEmb (emb1 p.1) p.2
    obtain ⟨_, _, _, _, hlab', _, _, _, _⟩ := subdivideEdgeList_props hV1 (emb1 p.1) p.2 hnd_all.2.1 hfr_p
    have hp_not_es : ∀ q ∈ es, p.1 ≠ q.1 ∧ p.1 ≠ M0.t0 q.1 ∧ p.1 ≠ M0.t2 q.1 ∧ p.1 ≠ M0.t0 (M0.t2 q.1) := by
      intro q hq
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
      have h := hdisj_e ⟨es.length, by simp⟩ ⟨i, by simp; omega⟩ (fun heq => by have := Fin.mk.inj heq; omega)
      simpa [List.getElem_append_left hi] using h
    have hp_t0 : M1.t0 (emb1 p.1) = emb1 (M0.t0 p.1) := ht0_1 p.1 hp_not_es
    have hp_t2 : M1.t2 (emb1 p.1) = emb1 (M0.t2 p.1) := ht2_1 p.1
    have hp_t0t2 : M1.t0 (M1.t2 (emb1 p.1)) = emb1 (M0.t0 (M0.t2 p.1)) := by
      rw [hp_t2]; refine ht0_1 (M0.t2 p.1) fun q hq => ?_
      have h := hp_not_es q hq
      refine ⟨fun heq => h.2.2.1 (by rw [← heq, hM0.1.t2_t2]),
        fun heq => h.2.2.2 (by have h' := congrArg M0.t2 heq; rw [hM0.1.t2_t2, ← hM0.1.t0_t2] at h'; exact h'),
        fun heq => h.1 (hM0.1.t2_injective heq),
        fun heq => h.2.1 (hM0.1.t2_injective (by rw [← hM0.1.t0_t2]; exact heq))⟩
    have hp_disj_u : ∀ u : Fin M0.F,
        (u = p.1 ∨ u = M0.t0 p.1 ∨ u = M0.t2 p.1 ∨ u = M0.t0 (M0.t2 p.1)) →
        ∀ q ∈ es, ¬ (u = q.1 ∨ u = M0.t0 q.1 ∨ u = M0.t2 q.1 ∨ u = M0.t0 (M0.t2 q.1)) := by
      have hmem4 : ∀ a b : Fin M0.F, Relation.EqvGen M0.eStep a b →
          b = a ∨ b = M0.t0 a ∨ b = M0.t2 a ∨ b = M0.t0 (M0.t2 a) := by
        intro a b hab
        induction hab with
        | refl _ => exact Or.inl rfl
        | symm x y _ ih =>
          rcases ih with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl (hM0.1.t0_t0 _).symm)
          · exact Or.inr (Or.inr (Or.inl (hM0.1.t2_t2 _).symm))
          · exact Or.inr (Or.inr (Or.inr (by rw [← hM0.1.t0_t2, hM0.1.t2_t2, hM0.1.t0_t0])))
        | trans x y z _ _ ih1 ih2 =>
          rcases ih1 with rfl | rfl | rfl | rfl <;> rcases ih2 with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl (hM0.1.t0_t0 _)
          · exact Or.inr (Or.inr (Or.inr (hM0.1.t0_t2 _).symm))
          · exact Or.inr (Or.inr (Or.inl (by rw [← hM0.1.t0_t2, hM0.1.t0_t0])))
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
          · exact Or.inl (hM0.1.t2_t2 _)
          · exact Or.inr (Or.inl (by rw [hM0.1.t2_t2]))
          · exact Or.inr (Or.inr (Or.inr rfl))
          · exact Or.inr (Or.inr (Or.inl (hM0.1.t0_t0 _)))
          · exact Or.inr (Or.inl (by rw [← hM0.1.t0_t2, hM0.1.t2_t2]))
          · exact Or.inl (by rw [← hM0.1.t0_t2, hM0.1.t2_t2, hM0.1.t0_t0])
        | rel x y hxy =>
          rcases hxy with rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
      intro u hu q hq hqu
      have h := hp_not_es q hq
      have hse_p : M0.SameEdge p.1 u := by
        rcases hu with rfl | rfl | rfl | rfl
        · exact M0.sameEdge_refl _
        · exact M0.sameEdge_t0 _
        · exact M0.sameEdge_t2 _
        · exact (M0.sameEdge_t2 _).trans (M0.sameEdge_t0 _)
      have hse_q : M0.SameEdge q.1 u := by
        rcases hqu with rfl | rfl | rfl | rfl
        · exact M0.sameEdge_refl _
        · exact M0.sameEdge_t0 _
        · exact M0.sameEdge_t2 _
        · exact (M0.sameEdge_t2 _).trans (M0.sameEdge_t0 _)
      rcases hmem4 q.1 p.1 (Map.sameEdge_iff_eqvGen.mp (hse_q.trans hse_p.symm)) with h1 | h2 | h3 | h4
      · exact h.1 h1
      · exact h.2.1 h2
      · exact h.2.2.1 h3
      · exact h.2.2.2 h4
    by_cases hhit : ∃ u ∈ M0.faceFlags r,
        u = p.1 ∨ u = M0.t0 p.1 ∨ u = M0.t2 p.1 ∨ u = M0.t0 (M0.t2 p.1)
    · obtain ⟨u₀, hu₀_mem, hu₀_edge⟩ := hhit
      obtain ⟨L₁, L₂, hsplit⟩ := List.append_of_mem hu₀_mem
      have hfind_es_none : es.find? (fun q => decide (u₀ = q.1 ∨ u₀ = M0.t0 q.1 ∨ u₀ = M0.t2 q.1 ∨ u₀ = M0.t0 (M0.t2 q.1))) = none := by
        rw [List.find?_eq_none]
        intro q hq; simp [hp_disj_u u₀ hu₀_edge q hq]
      have hbl_u0 : blocks u₀ = [] := by
        have h1 := hbl1 u₀ hu₀_mem
        simp only [List.map_cons, expandFlag, hfind_es_none] at h1
        exact List.map_eq_nil_iff.mp (List.cons.inj h1).2
      have hfl1_split : M1.faceFlags (emb1 r) =
          (L₁.flatMap fun u => emb1 u :: blocks u) ++ [emb1 u₀] ++ (L₂.flatMap fun u => emb1 u :: blocks u) := by
        dsimp only [M1, emb1]; rw [hfl1, hsplit]; simp [hbl_u0, List.append_assoc]
      have hu₀_uniq : ∀ u ∈ M0.faceFlags r,
          (u = p.1 ∨ u = M0.t0 p.1 ∨ u = M0.t2 p.1 ∨ u = M0.t0 (M0.t2 p.1)) → u = u₀ := by
        intro u hu_mem hu_e
        have hmem_sf : ∀ w ∈ M0.faceFlags r, M0.SameFace r w := by
          intro w hw; simp only [Map.faceFlags, List.mem_ofFn] at hw
          obtain ⟨i, rfl⟩ := hw; exact M0.sameFace_faceStep_iterate r i.1
        have hmem_so : ∀ w ∈ M0.faceFlags r, M0.SameFaceOrbit r w := by
          intro w hw; simp only [Map.faceFlags, List.mem_ofFn] at hw
          obtain ⟨i, rfl⟩ := hw; exact ⟨i.1, rfl⟩
        have hso : M0.SameFaceOrbit u₀ u := by
          obtain ⟨k1, hk1⟩ := hM0.1.sameFaceOrbit_symm (hmem_so u₀ hu₀_mem)
          obtain ⟨k2, hk2⟩ := hmem_so u hu_mem
          exact ⟨k2 + k1, by rw [Function.iterate_add_apply, hk1, hk2]⟩
        have hdisj0 : ∀ a, ¬ M0.SameFaceOrbit a (M0.t0 a) := fun a h =>
          hM0.1.sameFaceOrbit_disjoint_t0 a a ⟨M0.sameFaceOrbit_refl a, hM0.1.sameFaceOrbit_symm h⟩
        rcases hu₀_edge with hu0 | hu0 | hu0 | hu0 <;> rcases hu_e with hu1 | hu1 | hu1 | hu1
        · exact hu1.trans hu0.symm
        · subst hu0; subst hu1; exact absurd hso (hdisj0 p.1)
        · exact absurd (hu1 ▸ hmem_sf _ hu_mem) (hSr.1 p.1 (hu0 ▸ hmem_sf _ hu₀_mem))
        · exact absurd (by rw [← hM0.1.t0_t2]; exact hu1 ▸ hmem_sf _ hu_mem)
            (hSr.1 (M0.t0 p.1) ((hu0 ▸ hmem_sf _ hu₀_mem).trans (M0.sameFace_t0 p.1)))
        · subst hu0; subst hu1; exact absurd (hM0.1.sameFaceOrbit_symm hso) (hdisj0 p.1)
        · exact hu1.trans hu0.symm
        · exact absurd (hu1 ▸ hmem_sf _ hu_mem) (hSr.1 p.1 ((hu0 ▸ hmem_sf _ hu₀_mem).trans (M0.sameFace_t0 p.1).symm))
        · exact absurd (by rw [← hM0.1.t0_t2]; exact hu1 ▸ hmem_sf _ hu_mem) (hSr.1 (M0.t0 p.1) (hu0 ▸ hmem_sf _ hu₀_mem))
        · exact absurd (by rw [hM0.1.t2_t2]; exact hu1 ▸ hmem_sf _ hu_mem) (hSr.1 (M0.t2 p.1) (hu0 ▸ hmem_sf _ hu₀_mem))
        · exact absurd (by rw [← hM0.1.t0_t2, hM0.1.t2_t2]; exact hu1 ▸ hmem_sf _ hu_mem)
            (hSr.1 (M0.t0 (M0.t2 p.1)) ((hu0 ▸ hmem_sf _ hu₀_mem).trans (M0.sameFace_t0 _)))
        · exact hu1.trans hu0.symm
        · subst hu0; subst hu1; exact absurd hso (hdisj0 (M0.t2 p.1))
        · exact absurd (by rw [hM0.1.t2_t2]; exact hu1 ▸ hmem_sf _ hu_mem)
            (hSr.1 (M0.t2 p.1) ((hu0 ▸ hmem_sf _ hu₀_mem).trans (M0.sameFace_t0 _).symm))
        · exact absurd (by rw [← hM0.1.t0_t2, hM0.1.t2_t2]; exact hu1 ▸ hmem_sf _ hu_mem)
            (hSr.1 (M0.t0 (M0.t2 p.1)) (hu0 ▸ hmem_sf _ hu₀_mem))
        · subst hu0; subst hu1; exact absurd (hM0.1.sameFaceOrbit_symm hso) (hdisj0 (M0.t2 p.1))
        · exact hu1.trans hu0.symm
      have hmid_ex : ∃ mid : List (Fin (M1.subdivideEdgeList (emb1 p.1) p.2).F),
          (M1.subdivideEdgeList (emb1 p.1) p.2).faceFlags (e' (emb1 r)) =
            (L₁.flatMap fun u => emb1 u :: blocks u).map e' ++ [e' (emb1 u₀)] ++ mid ++
            (L₂.flatMap fun u => emb1 u :: blocks u).map e' ∧
          mid.map (M1.subdivideEdgeList (emb1 p.1) p.2).lab =
            (if u₀ = p.1 ∨ u₀ = M0.t2 p.1 then p.2.map some else p.2.reverse.map some) ∧
          (M1.subdivideEdgeList (emb1 p.1) p.2).IsSimpleFace (e' (emb1 r)) := by
        by_cases hfwd : u₀ = p.1 ∨ u₀ = M0.t2 p.1
        · have hu1 : emb1 u₀ = emb1 p.1 ∨ emb1 u₀ = M1.t2 (emb1 p.1) := by
            rcases hfwd with rfl | rfl; exact Or.inl rfl; exact Or.inr hp_t2.symm
          obtain ⟨mid, hfl2, hml2, hS2⟩ := subdivideEdgeList_faceFlags_fwd hV1 (emb1 p.1) (emb1 r) p.2
            hnd_all.2.1 hfr_p hSr1 hfl1_split hu1
          exact ⟨mid, hfl2, by simpa [hfwd] using hml2, hS2⟩
        · have hbwd : emb1 u₀ = M1.t0 (emb1 p.1) ∨ emb1 u₀ = M1.t0 (M1.t2 (emb1 p.1)) := by
            rcases hu₀_edge with rfl | rfl | rfl | rfl
            · exact absurd (Or.inl rfl) hfwd
            · exact Or.inl hp_t0.symm
            · exact absurd (Or.inr rfl) hfwd
            · exact Or.inr hp_t0t2.symm
          obtain ⟨mid, hfl2, hml2, hS2⟩ := subdivideEdgeList_faceFlags_bwd hV1 (emb1 p.1) (emb1 r) p.2
            hnd_all.2.1 hfr_p hSr1 hfl1_split hbwd
          exact ⟨mid, hfl2, by simpa [hfwd] using hml2, hS2⟩
      obtain ⟨mid, hfl2, hml2, hS2⟩ := hmid_ex
      let blocks' : Fin M0.F → List (Fin (M1.subdivideEdgeList (emb1 p.1) p.2).F) := fun u =>
        if u = u₀ then mid else (blocks u).map e'
      have hnd_flags : (M0.faceFlags r).Nodup := by
        rw [Map.faceFlags, List.nodup_ofFn]
        intro i j hij
        exact Fin.ext ((Function.iterate_eq_iterate_iff_of_lt_minimalPeriod i.2 j.2).mp hij)
      rw [hsplit, List.nodup_append, List.nodup_cons] at hnd_flags
      have hu₀_not_L1 : u₀ ∉ L₁ := fun h => hnd_flags.2.2 u₀ h u₀ (List.mem_cons_self ..) rfl
      have hu₀_not_L2 : u₀ ∉ L₂ := hnd_flags.2.1.1
      refine ⟨blocks', hS2, ?_, fun u hu => ?_⟩
      · rw [hfl2, hsplit]
        simp only [List.flatMap_append, List.flatMap_cons,
          List.map_flatMap, List.append_assoc, List.cons_append]
        have hL1 : L₁.flatMap (fun u => (e' (emb1 u) :: blocks' u)) =
            L₁.flatMap (fun u => (emb1 u :: blocks u).map e') :=
          List.flatMap_congr fun u hu => by
            have hne : u ≠ u₀ := fun h => hu₀_not_L1 (h ▸ hu)
            simp [blocks', hne]
        have hL2 : L₂.flatMap (fun u => (e' (emb1 u) :: blocks' u)) =
            L₂.flatMap (fun u => (emb1 u :: blocks u).map e') :=
          List.flatMap_congr fun u hu => by
            have hne : u ≠ u₀ := fun h => hu₀_not_L2 (h ▸ hu)
            simp [blocks', hne]
        rw [hL1, hL2]
        simp [blocks', e']
      · by_cases heq : u = u₀
        · subst heq
          simp only [blocks', ↓reduceIte, List.map_cons, hml2]
          rw [show (M1.subdivideEdgeList (emb1 p.1) p.2).lab (M1.subListEmb (emb1 p.1) p.2 (emb1 u)) = M1.lab (emb1 u) from hlab' (emb1 u),
              show M1.lab (emb1 u) = M0.lab u from hlab1 u]
          unfold expandFlag
          have hfp : (es ++ [p]).find? (fun q => decide (u = q.1 ∨ u = M0.t0 q.1 ∨ u = M0.t2 q.1 ∨ u = M0.t0 (M0.t2 q.1))) = some p := by
            rw [List.find?_append, hfind_es_none]; simp [hu₀_edge]
          simp only [hfp]
          split_ifs <;> rfl
        · have hnot_p : ¬ (u = p.1 ∨ u = M0.t0 p.1 ∨ u = M0.t2 p.1 ∨ u = M0.t0 (M0.t2 p.1)) :=
            fun h => heq (hu₀_uniq u hu h)
          simp only [blocks', heq, ↓reduceIte, List.map_cons, List.map_map, Function.comp_def]
          rw [show (M1.subdivideEdgeList (emb1 p.1) p.2).lab (M1.subListEmb (emb1 p.1) p.2 (emb1 u)) = M1.lab (emb1 u) from hlab' (emb1 u),
              show (fun x => (M1.subdivideEdgeList (emb1 p.1) p.2).lab (e' x)) = M1.lab from funext hlab']
          have h1 : M1.lab (emb1 u) :: (blocks u).map M1.lab = expandFlag M0 es u := by
            simpa [M1, emb1, List.map_cons] using hbl1 u hu
          rw [h1]
          unfold expandFlag
          rw [List.find?_append]
          cases es.find? (fun q => decide (u = q.1 ∨ u = M0.t0 q.1 ∨ u = M0.t2 q.1 ∨ u = M0.t0 (M0.t2 q.1))) <;>
            simp [hnot_p]
    · have hnot_sf1 : ¬ M0.SameFace p.1 r := by
        intro hsf
        rcases hM0.1.corner_orbit_split hsf.symm with ⟨ho1, _⟩ | ⟨_, ho2⟩
        · obtain ⟨k, hk, hkeq⟩ := hM0.1.exists_lt_faceLength_of_sameFaceOrbit ho1
          exact hhit ⟨p.1, by simp only [Map.faceFlags, List.mem_ofFn]; exact ⟨⟨k, hk⟩, hkeq⟩, Or.inl rfl⟩
        · obtain ⟨k, hk, hkeq⟩ := hM0.1.exists_lt_faceLength_of_sameFaceOrbit ho2
          let L := M0.faceLength r
          have hLpos : 0 < L := hM0.1.faceLength_pos r
          let km := (k + L - 1) % L
          have hkm_lt : km < L := Nat.mod_lt _ hLpos
          have hkm_eq : M0.faceStep^[km] r = M0.t0 p.1 := by
            have hnext : M0.t1 (M0.t0 (M0.faceStep^[km] r)) = M0.t1 p.1 := by
              change M0.faceStep (M0.faceStep^[km] r) = M0.t1 p.1
              rw [show M0.faceStep (M0.faceStep^[km] r) = M0.faceStep^[km + 1] r from
                (Function.iterate_succ_apply' M0.faceStep km r).symm,
                ← M0.toMap.faceStep_iterate_mod_faceLength r]
              have hmod : (km + 1) % L = k := by
                dsimp only [km]
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                  show k + L - 1 + 1 = k + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
              rw [hmod, hkeq]
            have h0 := hM0.1.t1_injective hnext
            exact hM0.1.t0_injective (by rw [h0, hM0.1.t0_t0])
          exact hhit ⟨M0.t0 p.1, by simp only [Map.faceFlags, List.mem_ofFn]; exact ⟨⟨km, hkm_lt⟩, hkm_eq⟩, Or.inr (Or.inl rfl)⟩
      have hnot_sf2 : ¬ M0.SameFace (M0.t2 p.1) r := by
        intro hsf
        rcases hM0.1.corner_orbit_split hsf.symm with ⟨ho1, _⟩ | ⟨_, ho2⟩
        · obtain ⟨k, hk, hkeq⟩ := hM0.1.exists_lt_faceLength_of_sameFaceOrbit ho1
          exact hhit ⟨M0.t2 p.1, by simp only [Map.faceFlags, List.mem_ofFn]; exact ⟨⟨k, hk⟩, hkeq⟩, Or.inr (Or.inr (Or.inl rfl))⟩
        · obtain ⟨k, hk, hkeq⟩ := hM0.1.exists_lt_faceLength_of_sameFaceOrbit ho2
          let L := M0.faceLength r
          have hLpos : 0 < L := hM0.1.faceLength_pos r
          let km := (k + L - 1) % L
          have hkm_lt : km < L := Nat.mod_lt _ hLpos
          have hkm_eq : M0.faceStep^[km] r = M0.t0 (M0.t2 p.1) := by
            have hnext : M0.t1 (M0.t0 (M0.faceStep^[km] r)) = M0.t1 (M0.t2 p.1) := by
              change M0.faceStep (M0.faceStep^[km] r) = M0.t1 (M0.t2 p.1)
              rw [show M0.faceStep (M0.faceStep^[km] r) = M0.faceStep^[km + 1] r from
                (Function.iterate_succ_apply' M0.faceStep km r).symm,
                ← M0.toMap.faceStep_iterate_mod_faceLength r]
              have hmod : (km + 1) % L = k := by
                dsimp only [km]
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                  show k + L - 1 + 1 = k + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
              rw [hmod, hkeq]
            have h0 := hM0.1.t1_injective hnext
            exact hM0.1.t0_injective (by rw [h0, hM0.1.t0_t0])
          exact hhit ⟨M0.t0 (M0.t2 p.1), by simp only [Map.faceFlags, List.mem_ofFn]; exact ⟨⟨km, hkm_lt⟩, hkm_eq⟩, Or.inr (Or.inr (Or.inr rfl))⟩
      obtain ⟨hfl2, hS2⟩ := subdivideEdgeList_faceFlags_untouched hV1 (emb1 p.1) (emb1 r) p.2 hnd_all.2.1 hfr_p hSr1
        (fun h => hnot_sf1 ((hSF1 _ _).mp h))
        (by rw [hp_t2]; exact fun h => hnot_sf2 ((hSF1 _ _).mp h))
      refine ⟨fun u => (blocks u).map e', hS2, ?_, fun u hu => ?_⟩
      · rw [hfl2]; dsimp only [M1, emb1]; rw [hfl1, List.map_flatMap]
        exact List.flatMap_congr fun u _ => by simp [e', M1, emb1]
      · have hnot_p : ¬ (u = p.1 ∨ u = M0.t0 p.1 ∨ u = M0.t2 p.1 ∨ u = M0.t0 (M0.t2 p.1)) :=
          fun h => hhit ⟨u, hu, h⟩
        simp only [List.map_cons, List.map_map, Function.comp_def]
        rw [show (M1.subdivideEdgeList (emb1 p.1) p.2).lab (M1.subListEmb (emb1 p.1) p.2 (emb1 u)) = M1.lab (emb1 u) from hlab' (emb1 u),
            show (fun x => (M1.subdivideEdgeList (emb1 p.1) p.2).lab (e' x)) = M1.lab from funext hlab']
        have h1 : M1.lab (emb1 u) :: (blocks u).map M1.lab = expandFlag M0 es u := by
          simpa [M1, emb1, List.map_cons] using hbl1 u hu
        rw [h1]
        unfold expandFlag
        rw [List.find?_append]
        cases es.find? (fun q => decide (u = q.1 ∨ u = M0.t0 q.1 ∨ u = M0.t2 q.1 ∨ u = M0.t0 (M0.t2 q.1))) <;>
          simp [hnot_p]

/-- Evaluate `expandFlag M0 edges u` directly when `u` lies on the `k`-th edge of `edges`
(which has flags `{4*k, 4*k+1, 4*k+2, 4*k+3}` in our `mkBaseMap` skeletons), without ever
unfolding `List.find?` inside `simp`. -/
private lemma expandFlag_at_edge (M0 : NodeMap) (edges : List (Fin M0.F × List ℕ))
    (hidx : ∀ i : Fin edges.length, edges[i].1.1 = 4 * i.1)
    (ht0 : ∀ z : Fin M0.F, (M0.t0 z).1 / 4 = z.1 / 4)
    (ht2 : ∀ z : Fin M0.F, (M0.t2 z).1 / 4 = z.1 / 4)
    (u : Fin M0.F) (k : ℕ) (hk : k < edges.length)
    (hmatch : u = edges[k].1 ∨ u = M0.t0 edges[k].1 ∨ u = M0.t2 edges[k].1 ∨ u = M0.t0 (M0.t2 edges[k].1)) :
    expandFlag M0 edges u =
      if u = edges[k].1 ∨ u = M0.t2 edges[k].1 then M0.lab u :: edges[k].2.map some
      else M0.lab u :: edges[k].2.reverse.map some := by
  let pred : Fin M0.F × List ℕ → Bool :=
    fun p => decide (u = p.1 ∨ u = M0.t0 p.1 ∨ u = M0.t2 p.1 ∨ u = M0.t0 (M0.t2 p.1))
  have hdiv_u : u.1 / 4 = k := by
    have hk0 : edges[k].1.1 = 4 * k := hidx ⟨k, hk⟩
    rcases hmatch with h | h | h | h
    · rw [h, hk0]; omega
    · rw [h, ht0, hk0]; omega
    · rw [h, ht2, hk0]; omega
    · rw [h, ht0, ht2, hk0]; omega
  have hpred_iff : ∀ i : Fin edges.length, pred edges[i] = true ↔ i.1 = k := by
    intro i
    simp only [pred, decide_eq_true_eq]
    constructor
    · intro h
      have hdiv_i : u.1 / 4 = i.1 := by
        rcases h with h | h | h | h
        · rw [h, hidx i]; omega
        · rw [h, ht0, hidx i]; omega
        · rw [h, ht2, hidx i]; omega
        · rw [h, ht0, ht2, hidx i]; omega
      omega
    · intro hik; subst hik; exact hmatch
  have hfind : edges.find? pred = some edges[k] := by
    rw [List.find?_eq_some_iff_getElem]
    exact ⟨(hpred_iff ⟨k, hk⟩).mpr rfl, k, hk, rfl, fun j hj => by
      have hf : pred edges[j] = false := Bool.eq_false_iff.mpr fun ht => by
        have hjk := (hpred_iff ⟨j, by omega⟩).mp ht; dsimp only at hjk; omega
      simp [hf]⟩
  unfold expandFlag
  rw [hfind]

private lemma expandFlag_fwd (M0 : NodeMap) (edges : List (Fin M0.F × List ℕ))
    (hidx : ∀ i : Fin edges.length, edges[i].1.1 = 4 * i.1)
    (ht0 : ∀ z : Fin M0.F, (M0.t0 z).1 / 4 = z.1 / 4)
    (ht2 : ∀ z : Fin M0.F, (M0.t2 z).1 / 4 = z.1 / 4)
    (ht2_val : ∀ z : Fin M0.F, z.1 % 4 = 0 → (M0.t2 z).1 = z.1 + 2)
    (u : Fin M0.F) (k : ℕ) (hk : k < edges.length) (hu : u.1 = 4 * k ∨ u.1 = 4 * k + 2) :
    expandFlag M0 edges u = M0.lab u :: edges[k].2.map some := by
  have hk0 : edges[k].1.1 = 4 * k := hidx ⟨k, hk⟩
  have hfwd : u = edges[k].1 ∨ u = M0.t2 edges[k].1 := by
    rcases hu with h | h
    · exact Or.inl (Fin.ext (by omega))
    · exact Or.inr (Fin.ext (by have := ht2_val edges[k].1 (by omega); omega))
  have hm : u = edges[k].1 ∨ u = M0.t0 edges[k].1 ∨ u = M0.t2 edges[k].1 ∨ u = M0.t0 (M0.t2 edges[k].1) := by
    rcases hfwd with h | h; exact Or.inl h; exact Or.inr (Or.inr (Or.inl h))
  rw [expandFlag_at_edge M0 edges hidx ht0 ht2 u k hk hm, ite_eq_left_iff]
  intro h; exact absurd hfwd h

private lemma expandFlag_bwd (M0 : NodeMap) (edges : List (Fin M0.F × List ℕ))
    (hidx : ∀ i : Fin edges.length, edges[i].1.1 = 4 * i.1)
    (ht0 : ∀ z : Fin M0.F, (M0.t0 z).1 / 4 = z.1 / 4)
    (ht2 : ∀ z : Fin M0.F, (M0.t2 z).1 / 4 = z.1 / 4)
    (ht0_val : ∀ z : Fin M0.F, z.1 % 4 = 0 → (M0.t0 z).1 = z.1 + 1)
    (ht2_val : ∀ z : Fin M0.F, z.1 % 4 = 0 → (M0.t2 z).1 = z.1 + 2)
    (ht02_val : ∀ z : Fin M0.F, z.1 % 4 = 0 → (M0.t0 (M0.t2 z)).1 = z.1 + 3)
    (u : Fin M0.F) (k : ℕ) (hk : k < edges.length) (hu : u.1 = 4 * k + 1 ∨ u.1 = 4 * k + 3) :
    expandFlag M0 edges u = M0.lab u :: edges[k].2.reverse.map some := by
  have hk0 : edges[k].1.1 = 4 * k := hidx ⟨k, hk⟩
  have hbwd : u = M0.t0 edges[k].1 ∨ u = M0.t0 (M0.t2 edges[k].1) := by
    rcases hu with h | h
    · exact Or.inl (Fin.ext (by have := ht0_val edges[k].1 (by omega); omega))
    · exact Or.inr (Fin.ext (by have := ht02_val edges[k].1 (by omega); omega))
  have hnfwd : ¬ (u = edges[k].1 ∨ u = M0.t2 edges[k].1) := by
    rintro (h | h)
    · have := congrArg Fin.val h; omega
    · have := congrArg Fin.val h; have := ht2_val edges[k].1 (by omega); omega
  have hm : u = edges[k].1 ∨ u = M0.t0 edges[k].1 ∨ u = M0.t2 edges[k].1 ∨ u = M0.t0 (M0.t2 edges[k].1) := by
    rcases hbwd with h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr h))
  rw [expandFlag_at_edge M0 edges hidx ht0 ht2 u k hk hm, ite_eq_right_iff]
  intro h; exact absurd h hnfwd

/-- **Planar band skeleton (`AA^R`, Lemma 10.7):** subdivides `planarBaseMap` with the given corner
nodes `c0, c1, c2, c3` and interior node lists `inX, inG1, inY, inG2, inR, inL` (all pairwise
distinct). Yields a valid sphere `NodeMap` (`χ = 2`, orientable) with four pairwise distinct
simple faces `f_outer, f_rect, f_open₁, f_open₂`, exact `faceLabs`, and vertex-disjoint openings
`f_open₁, f_open₂`. -/
private lemma subdivideEdgeSeq_face_cover {M : NodeMap} (x : Fin M.F) (vs : List ℕ)
    (hM : M.IsValid) (hnd : vs.Nodup) (hfresh : ∀ v ∈ vs, ¬ M.IsNode v) :
    ∀ z : Fin (M.subdivideEdgeSeq x vs).F,
      ∃ u : Fin M.F, (M.subdivideEdgeSeq x vs).SameFace (M.subSeqEmb x vs u) z := by
  induction vs generalizing M with
  | nil => intro z; exact ⟨z, M.sameFace_refl z⟩
  | cons v rest ih =>
    intro z
    have hM1 : (M.subdivideEdge x (some v)).IsValid :=
      nodeMap_subdivideEdge_isValid hM x v (hfresh v (List.mem_cons_self ..))
    have hfr1 : ∀ w ∈ rest, ¬ (M.subdivideEdge x (some v)).IsNode w := fun w hw hn => by
      rcases (nodeMap_subdivideEdge_isNode_iff M x v w).mp hn with h0 | rfl
      · exact hfresh w (List.mem_cons_of_mem _ hw) h0
      · exact (List.nodup_cons.mp hnd).1 hw
    dsimp only [NodeMap.subdivideEdgeSeq, NodeMap.subSeqEmb] at z ⊢
    obtain ⟨w, hw⟩ := ih (M.toMap.oldFlag x) hM1 (List.nodup_cons.mp hnd).2 hfr1 z
    obtain ⟨_, _, _, _, _, _, hSF, _, _⟩ :=
      subdivideEdgeSeq_props hM1 (M.toMap.oldFlag x) rest (List.nodup_cons.mp hnd).2 hfr1
    obtain ⟨hs0, hs1, hs2, hs3⟩ := subdivideEdge_sameFace_newFlag M.toMap x
    rcases M.toMap.cases_add4 w with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
    · exact ⟨u, hw⟩
    · exact ⟨x, ((hSF _ _).mpr hs0.symm).trans hw⟩
    · exact ⟨x, ((hSF _ _).mpr hs1.symm).trans hw⟩
    · exact ⟨M.t2 x, ((hSF _ _).mpr hs2.symm).trans hw⟩
    · exact ⟨M.t2 x, ((hSF _ _).mpr hs3.symm).trans hw⟩

private lemma subEdgesUpTo_face_cover (M0 : NodeMap) (hM0 : M0.IsValid)
    (edges : List (Fin M0.F × List ℕ))
    (hnd_all : (edges.flatMap Prod.snd).Nodup)
    (hfresh : ∀ p ∈ edges, ∀ v ∈ p.2, ¬ M0.IsNode v)
    (hdisj_e : ∀ i j : Fin edges.length, i ≠ j →
      edges[i].1 ≠ edges[j].1 ∧ edges[i].1 ≠ M0.t0 edges[j].1 ∧
      edges[i].1 ≠ M0.t2 edges[j].1 ∧ edges[i].1 ≠ M0.t0 (M0.t2 edges[j].1)) :
    ∀ z : Fin (subEdgesUpTo M0 edges).1.F,
      ∃ u : Fin M0.F, (subEdgesUpTo M0 edges).1.SameFace ((subEdgesUpTo M0 edges).2 u) z := by
  induction edges using List.reverseRecOn with
  | nil => intro z; exact ⟨z, M0.sameFace_refl z⟩
  | append_singleton es p ih =>
    have hflat : (es ++ [p]).flatMap Prod.snd = es.flatMap Prod.snd ++ p.2 := by simp
    rw [hflat, List.nodup_append] at hnd_all
    have hdisj_es : ∀ i j : Fin es.length, i ≠ j →
        es[i].1 ≠ es[j].1 ∧ es[i].1 ≠ M0.t0 es[j].1 ∧
        es[i].1 ≠ M0.t2 es[j].1 ∧ es[i].1 ≠ M0.t0 (M0.t2 es[j].1) := by
      intro i j hij
      have h := hdisj_e ⟨i.1, by simp only [List.length_append, List.length_singleton]; omega⟩
        ⟨j.1, by simp only [List.length_append, List.length_singleton]; omega⟩ (fun heq => hij (Fin.ext (Fin.mk.inj heq)))
      simpa [List.getElem_append_left i.2, List.getElem_append_left j.2] using h
    obtain ⟨hV1, _, _, hN1, _, _, _, _, _⟩ :=
      subEdgesUpTo_props M0 hM0 es hnd_all.1 (fun q hq => hfresh q (List.mem_append_left _ hq)) hdisj_es
    let M1 := (subEdgesUpTo M0 es).1
    let emb1 := (subEdgesUpTo M0 es).2
    have hfr_p : ∀ v ∈ p.2, ¬ M1.IsNode v := by
      intro v hv hn
      rcases (hN1 v).mp hn with h0 | h1
      · exact hfresh p (List.mem_append_right _ (List.mem_singleton_self p)) v hv h0
      · exact hnd_all.2.2 v h1 v hv rfl
    have hres : subEdgesUpTo M0 (es ++ [p]) =
        ⟨M1.subdivideEdgeList (emb1 p.1) p.2, fun u => M1.subListEmb (emb1 p.1) p.2 (emb1 u)⟩ := by
      simp [subEdgesUpTo, M1, emb1]
    rw [hres]
    intro z
    obtain ⟨w, hw⟩ := subdivideEdgeSeq_face_cover (emb1 p.1) p.2.reverse hV1
      (List.nodup_reverse.mpr hnd_all.2.1) (fun v hv => hfr_p v (List.mem_reverse.mp hv)) z
    obtain ⟨u, hu⟩ := ih hnd_all.1 (fun q hq => hfresh q (List.mem_append_left _ hq)) hdisj_es w
    obtain ⟨_, _, _, _, _, _, hSF_p, _, _⟩ := subdivideEdgeList_props hV1 (emb1 p.1) p.2 hnd_all.2.1 hfr_p
    exact ⟨u, ((hSF_p (emb1 u) w).mpr hu).trans hw⟩

/-- **Planar split band skeleton (`AA^R`, Lemma 10.7):** a valid orientable sphere with the given
nodes and four distinct simple faces `f_outer, f_rect, f_open₁, f_open₂` with the given labels.
The two opening faces are vertex-disjoint, and the four faces are all the faces. -/
public theorem planarBandSkeleton_full (c0 c1 c2 c3 : ℕ) (inX inG1 inY inG2 inR inL : List ℕ)
    (hnd : ([c0, c1, c2, c3] ++ inX ++ inG1 ++ inY ++ inG2 ++ inR ++ inL).Nodup) :
    ∃ (B : NodeMap) (f_outer f_rect f_open₁ f_open₂ : Fin B.F),
      B.IsValid ∧ B.eulerChar = 2 ∧ B.IsOrientable ∧
      (∀ v, B.IsNode v ↔ v ∈ [c0, c1, c2, c3] ++ inX ++ inG1 ++ inY ++ inG2 ++ inR ++ inL) ∧
      B.IsSimpleFace f_outer ∧ B.IsSimpleFace f_rect ∧
      B.IsSimpleFace f_open₁ ∧ B.IsSimpleFace f_open₂ ∧
      ¬ B.SameFace f_outer f_rect ∧ ¬ B.SameFace f_outer f_open₁ ∧ ¬ B.SameFace f_outer f_open₂ ∧
      ¬ B.SameFace f_rect f_open₁ ∧ ¬ B.SameFace f_rect f_open₂ ∧ ¬ B.SameFace f_open₁ f_open₂ ∧
      (∀ z₁ z₂, B.SameFace f_open₁ z₁ → B.SameFace f_open₂ z₂ → ¬ B.SameVertex z₁ z₂) ∧
      B.faceLabs f_outer = ([c0] ++ inX ++ [c1] ++ inG1 ++ [c2] ++ inY ++ [c3] ++ inG2).map some ∧
      B.faceLabs f_rect = ([c0] ++ inX ++ [c1] ++ inR ++ [c2] ++ inY ++ [c3] ++ inL).map some ∧
      B.faceLabs f_open₁ = ([c1] ++ inR ++ [c2] ++ inG1.reverse).map some ∧
      B.faceLabs f_open₂ = ([c3] ++ inL ++ [c0] ++ inG2.reverse).map some ∧
      (∀ z : Fin B.F, B.SameFace f_outer z ∨ B.SameFace f_rect z ∨ B.SameFace f_open₁ z ∨ B.SameFace f_open₂ z) := by
  let cornersL : List ℕ := [c0, c1, c2, c3]
  let restL : List ℕ := inX ++ inG1 ++ inY ++ inG2 ++ inR ++ inL
  have hnd' : (cornersL ++ restL).Nodup := by simpa [cornersL, restL, List.append_assoc] using hnd
  obtain ⟨hc_nd, hrest_nd, hcr_disj⟩ := list_nodup_append_disj hnd'
  let corners : Fin 4 → ℕ := fun i => cornersL[i.1]
  have hcinj : Function.Injective corners := by
    intro i j hij
    have hinj := List.nodup_iff_injective_getElem.mp hc_nd
    exact Fin.ext (Fin.mk.inj (hinj (show cornersL[(⟨i.1, i.2⟩ : Fin cornersL.length)] =
      cornersL[(⟨j.1, j.2⟩ : Fin cornersL.length)] from hij)))
  let M0 := mkBaseNodeMap planarBaseMap pVCls corners
  have hM0 : M0.IsValid := mkBaseNodeMap_isValid planarBaseMap_isClosed pVCls planarBaseMap_vStep_quot.2 corners hcinj
  have hM0_node : ∀ v, M0.IsNode v ↔ v ∈ cornersL := by
    intro v; constructor
    · rintro ⟨z, hz⟩
      simp only [M0, Option.some.injEq] at hz
      rw [← hz]; exact List.getElem_mem (pVCls z).2
    · intro hv
      simp only [cornersL, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact ⟨(⟨0, by decide⟩ : Fin 24), rfl⟩
      · exact ⟨(⟨1, by decide⟩ : Fin 24), rfl⟩
      · exact ⟨(⟨5, by decide⟩ : Fin 24), rfl⟩
      · exact ⟨(⟨9, by decide⟩ : Fin 24), rfl⟩
  let edges : List (Fin M0.F × List ℕ) :=
    [((⟨0, by decide⟩ : Fin 24), inX), ((⟨4, by decide⟩ : Fin 24), inG1), ((⟨8, by decide⟩ : Fin 24), inY),
     ((⟨12, by decide⟩ : Fin 24), inG2), ((⟨16, by decide⟩ : Fin 24), inR), ((⟨20, by decide⟩ : Fin 24), inL)]
  have hflat : edges.flatMap Prod.snd = restL := by simp [edges, restL, List.append_assoc]
  have hnd_e : (edges.flatMap Prod.snd).Nodup := hflat ▸ hrest_nd
  have hfr_e : ∀ p ∈ edges, ∀ v ∈ p.2, ¬ M0.IsNode v := by
    intro p hp v hv hn
    exact hcr_disj v ((hM0_node v).mp hn) (by rw [← hflat, List.mem_flatMap]; exact ⟨p, hp, hv⟩)
  have hdisj_e : ∀ i j : Fin edges.length, i ≠ j →
      edges[i].1 ≠ edges[j].1 ∧ edges[i].1 ≠ M0.t0 edges[j].1 ∧
      edges[i].1 ≠ M0.t2 edges[j].1 ∧ edges[i].1 ≠ M0.t0 (M0.t2 edges[j].1) := by
    intro i j hij
    have hflags : ∀ a b : Fin 6, a ≠ b →
        let fa : Fin 24 := ⟨4 * a.1, by have := a.2; omega⟩
        let fb : Fin 24 := ⟨4 * b.1, by have := b.2; omega⟩
        fa ≠ fb ∧ fa ≠ planarBaseMap.t0 fb ∧ fa ≠ planarBaseMap.t2 fb ∧ fa ≠ planarBaseMap.t0 (planarBaseMap.t2 fb) := by decide
    have hidx : ∀ k : Fin edges.length, edges[k].1 = (⟨4 * k.1, by have hk := k.2; change k.1 < 6 at hk; omega⟩ : Fin 24) := by
      intro k; fin_cases k <;> rfl
    rw [hidx i, hidx j]
    exact hflags ⟨i.1, i.2⟩ ⟨j.1, j.2⟩ (fun h => hij (Fin.ext (Fin.mk.inj h)))
  have hM0_disj : ∀ z₁ z₂, M0.SameFace (⟨16, by decide⟩ : Fin 24) z₁ → M0.SameFace (⟨20, by decide⟩ : Fin 24) z₂ → ¬ M0.SameVertex z₁ z₂ := by
    intro z₁ z₂ h1 h2 hv
    have hcheck : ∀ a b : Fin 24, pFCls ⟨16, by decide⟩ = pFCls a → pFCls ⟨20, by decide⟩ = pFCls b → pVCls a ≠ pVCls b := by decide
    exact hcheck z₁ z₂ (planarBaseMap_fStep_quot.2 _ _ |>.mp h1) (planarBaseMap_fStep_quot.2 _ _ |>.mp h2)
      (planarBaseMap_vStep_quot.2 _ _ |>.mp hv)
  have hno_shared : ∀ p ∈ edges,
      ¬ (M0.SameFace (⟨16, by decide⟩ : Fin 24) p.1 ∧ M0.SameFace (⟨20, by decide⟩ : Fin 24) (M0.t2 p.1)) ∧
      ¬ (M0.SameFace (⟨20, by decide⟩ : Fin 24) p.1 ∧ M0.SameFace (⟨16, by decide⟩ : Fin 24) (M0.t2 p.1)) := by
    have hchk : ∀ a : Fin 6,
        let f : Fin 24 := ⟨4 * a.1, by have := a.2; omega⟩
        ¬ (pFCls ⟨16, by decide⟩ = pFCls f ∧ pFCls ⟨20, by decide⟩ = pFCls (planarBaseMap.t2 f)) ∧
        ¬ (pFCls ⟨20, by decide⟩ = pFCls f ∧ pFCls ⟨16, by decide⟩ = pFCls (planarBaseMap.t2 f)) := by decide
    intro p hp
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
    have hk6 : k < 6 := by simpa [edges] using hk
    have hidx : edges[k].1 = (⟨4 * k, by omega⟩ : Fin 24) := by
      match k, hk6 with
      | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl
    have h := hchk ⟨k, hk6⟩
    rw [hidx]
    exact ⟨fun ⟨h1, h2⟩ => h.1 ⟨planarBaseMap_fStep_quot.2 _ _ |>.mp h1, planarBaseMap_fStep_quot.2 _ _ |>.mp h2⟩,
           fun ⟨h1, h2⟩ => h.2 ⟨planarBaseMap_fStep_quot.2 _ _ |>.mp h1, planarBaseMap_fStep_quot.2 _ _ |>.mp h2⟩⟩
  obtain ⟨hV, hχ, ho, hN, _, hSF, _, _, _⟩ := subEdgesUpTo_props M0 hM0 edges hnd_e hfr_e hdisj_e
  have hdisj := subEdgesUpTo_faces_vertexDisjoint M0 hM0 edges (⟨16, by decide⟩ : Fin 24) (⟨20, by decide⟩ : Fin 24) hnd_e hfr_e hdisj_e hM0_disj hno_shared
  obtain ⟨hS0_0, hS0_2, hS0_16, hS0_20, hfl0_0, hfl0_2, hfl0_16, hfl0_20⟩ := planarBaseMap_faces
  obtain ⟨hS_0, hL_0⟩ := subEdgesUpTo_faceLabs M0 hM0 edges hnd_e hfr_e hdisj_e (⟨0, by decide⟩ : Fin 24) hS0_0
  obtain ⟨hS_2, hL_2⟩ := subEdgesUpTo_faceLabs M0 hM0 edges hnd_e hfr_e hdisj_e (⟨2, by decide⟩ : Fin 24) hS0_2
  obtain ⟨hS_16, hL_16⟩ := subEdgesUpTo_faceLabs M0 hM0 edges hnd_e hfr_e hdisj_e (⟨16, by decide⟩ : Fin 24) hS0_16
  obtain ⟨hS_20, hL_20⟩ := subEdgesUpTo_faceLabs M0 hM0 edges hnd_e hfr_e hdisj_e (⟨20, by decide⟩ : Fin 24) hS0_20
  have hidx_e : ∀ i : Fin edges.length, edges[i].1.1 = 4 * i.1 := by intro i; fin_cases i <;> rfl
  have ht0_div : ∀ z : Fin 24, (planarBaseMap.t0 z).1 / 4 = z.1 / 4 := by decide
  have ht2_div : ∀ z : Fin 24, (planarBaseMap.t2 z).1 / 4 = z.1 / 4 := by decide
  have ht0_v : ∀ z : Fin 24, z.1 % 4 = 0 → (planarBaseMap.t0 z).1 = z.1 + 1 := by decide
  have ht2_v : ∀ z : Fin 24, z.1 % 4 = 0 → (planarBaseMap.t2 z).1 = z.1 + 2 := by decide
  have ht02_v : ∀ z : Fin 24, z.1 % 4 = 0 → (planarBaseMap.t0 (planarBaseMap.t2 z)).1 = z.1 + 3 := by decide
  let res := subEdgesUpTo M0 edges
  refine ⟨res.1, res.2 (⟨0, by decide⟩ : Fin 24), res.2 (⟨2, by decide⟩ : Fin 24),
    res.2 (⟨16, by decide⟩ : Fin 24), res.2 (⟨20, by decide⟩ : Fin 24),
    hV, hχ.trans planarBaseMap_eulerChar, ho.mpr planarBaseMap_isOrientable,
    fun v => by rw [hN v, hM0_node, hflat]; simp [cornersL, restL, List.mem_append, List.append_assoc, or_assoc],
    hS_0, hS_2, hS_16, hS_20,
    fun h => absurd (planarBaseMap_fStep_quot.2 _ _ |>.mp ((hSF _ _).mp h)) (by decide),
    fun h => absurd (planarBaseMap_fStep_quot.2 _ _ |>.mp ((hSF _ _).mp h)) (by decide),
    fun h => absurd (planarBaseMap_fStep_quot.2 _ _ |>.mp ((hSF _ _).mp h)) (by decide),
    fun h => absurd (planarBaseMap_fStep_quot.2 _ _ |>.mp ((hSF _ _).mp h)) (by decide),
    fun h => absurd (planarBaseMap_fStep_quot.2 _ _ |>.mp ((hSF _ _).mp h)) (by decide),
    fun h => absurd (planarBaseMap_fStep_quot.2 _ _ |>.mp ((hSF _ _).mp h)) (by decide),
    hdisj, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hL_0, hfl0_0]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨0, by decide⟩ : Fin 24) 0 (by show 0 < 6; decide) (Or.inl rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨4, by decide⟩ : Fin 24) 1 (by show 1 < 6; decide) (Or.inl rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨8, by decide⟩ : Fin 24) 2 (by show 2 < 6; decide) (Or.inl rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨12, by decide⟩ : Fin 24) 3 (by show 3 < 6; decide) (Or.inl rfl)]
    simp [M0, edges, corners, cornersL, List.append_assoc]; repeat (first | exact rfl | constructor)
  · rw [hL_2, hfl0_2]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨2, by decide⟩ : Fin 24) 0 (by show 0 < 6; decide) (Or.inr rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨18, by decide⟩ : Fin 24) 4 (by show 4 < 6; decide) (Or.inr rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨10, by decide⟩ : Fin 24) 2 (by show 2 < 6; decide) (Or.inr rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨22, by decide⟩ : Fin 24) 5 (by show 5 < 6; decide) (Or.inr rfl)]
    simp [M0, edges, corners, cornersL, List.append_assoc]; repeat (first | exact rfl | constructor)
  · rw [hL_16, hfl0_16]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨16, by decide⟩ : Fin 24) 4 (by show 4 < 6; decide) (Or.inl rfl),
      expandFlag_bwd M0 edges hidx_e ht0_div ht2_div ht0_v ht2_v ht02_v (⟨7, by decide⟩ : Fin 24) 1 (by show 1 < 6; decide) (Or.inr rfl)]
    simp [M0, edges, corners, cornersL, List.append_assoc]; repeat (first | exact rfl | constructor)
  · rw [hL_20, hfl0_20]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨20, by decide⟩ : Fin 24) 5 (by show 5 < 6; decide) (Or.inl rfl),
      expandFlag_bwd M0 edges hidx_e ht0_div ht2_div ht0_v ht2_v ht02_v (⟨15, by decide⟩ : Fin 24) 3 (by show 3 < 6; decide) (Or.inr rfl)]
    simp [M0, edges, corners, cornersL, List.append_assoc]; repeat (first | exact rfl | constructor)
  · intro z
    obtain ⟨u, hu⟩ := subEdgesUpTo_face_cover M0 hM0 edges hnd_e hfr_e hdisj_e z
    have h4 : ∀ w : Fin 24, pFCls w = pFCls ⟨0, by decide⟩ ∨ pFCls w = pFCls ⟨2, by decide⟩ ∨
        pFCls w = pFCls ⟨16, by decide⟩ ∨ pFCls w = pFCls ⟨20, by decide⟩ := by decide
    rcases h4 u with h | h | h | h
    · exact Or.inl (((hSF _ _).mpr (planarBaseMap_fStep_quot.2 _ _ |>.mpr h.symm)).trans hu)
    · exact Or.inr (Or.inl (((hSF _ _).mpr (planarBaseMap_fStep_quot.2 _ _ |>.mpr h.symm)).trans hu))
    · exact Or.inr (Or.inr (Or.inl (((hSF _ _).mpr (planarBaseMap_fStep_quot.2 _ _ |>.mpr h.symm)).trans hu)))
    · exact Or.inr (Or.inr (Or.inr (((hSF _ _).mpr (planarBaseMap_fStep_quot.2 _ _ |>.mpr h.symm)).trans hu)))

/-- **Crosscap band skeleton (`AA`, Lemma 10.7):** a valid non-orientable map of Euler
characteristic `1` with the given nodes and three distinct simple faces `f_outer, f_rect, f_open`
with the given labels. The three faces are all the faces. -/
public theorem crosscapBandSkeleton_full (c0 c1 c2 c3 : ℕ) (inX inG1 inY inG2 inR inL : List ℕ)
    (hnd : ([c0, c1, c2, c3] ++ inX ++ inG1 ++ inY ++ inG2 ++ inR ++ inL).Nodup) :
    ∃ (B : NodeMap) (f_outer f_rect f_open : Fin B.F),
      B.IsValid ∧ B.eulerChar = 1 ∧ ¬ B.IsOrientable ∧
      (∀ v, B.IsNode v ↔ v ∈ [c0, c1, c2, c3] ++ inX ++ inG1 ++ inY ++ inG2 ++ inR ++ inL) ∧
      B.IsSimpleFace f_outer ∧ B.IsSimpleFace f_rect ∧ B.IsSimpleFace f_open ∧
      ¬ B.SameFace f_outer f_rect ∧ ¬ B.SameFace f_outer f_open ∧ ¬ B.SameFace f_rect f_open ∧
      B.faceLabs f_outer = ([c0] ++ inX ++ [c1] ++ inG1 ++ [c2] ++ inY ++ [c3] ++ inG2).map some ∧
      B.faceLabs f_rect = ([c0] ++ inX ++ [c1] ++ inR ++ [c3] ++ inY.reverse ++ [c2] ++ inL).map some ∧
      B.faceLabs f_open = ([c1] ++ inR ++ [c3] ++ inG2 ++ [c0] ++ inL.reverse ++ [c2] ++ inG1.reverse).map some ∧
      (∀ z : Fin B.F, B.SameFace f_outer z ∨ B.SameFace f_rect z ∨ B.SameFace f_open z) := by
  let cornersL : List ℕ := [c0, c1, c2, c3]
  let restL : List ℕ := inX ++ inG1 ++ inY ++ inG2 ++ inR ++ inL
  have hnd' : (cornersL ++ restL).Nodup := by simpa [cornersL, restL, List.append_assoc] using hnd
  obtain ⟨hc_nd, hrest_nd, hcr_disj⟩ := list_nodup_append_disj hnd'
  let corners : Fin 4 → ℕ := fun i => cornersL[i.1]
  have hcinj : Function.Injective corners := by
    intro i j hij
    have hinj := List.nodup_iff_injective_getElem.mp hc_nd
    exact Fin.ext (Fin.mk.inj (hinj (show cornersL[(⟨i.1, i.2⟩ : Fin cornersL.length)] =
      cornersL[(⟨j.1, j.2⟩ : Fin cornersL.length)] from hij)))
  let M0 := mkBaseNodeMap crosscapBaseMap cVCls corners
  have hM0 : M0.IsValid := mkBaseNodeMap_isValid crosscapBaseMap_isClosed cVCls crosscapBaseMap_vStep_quot.2 corners hcinj
  have hM0_node : ∀ v, M0.IsNode v ↔ v ∈ cornersL := by
    intro v; constructor
    · rintro ⟨z, hz⟩
      simp only [M0, Option.some.injEq] at hz
      rw [← hz]; exact List.getElem_mem (cVCls z).2
    · intro hv
      simp only [cornersL, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact ⟨(⟨0, by decide⟩ : Fin 24), rfl⟩
      · exact ⟨(⟨1, by decide⟩ : Fin 24), rfl⟩
      · exact ⟨(⟨5, by decide⟩ : Fin 24), rfl⟩
      · exact ⟨(⟨9, by decide⟩ : Fin 24), rfl⟩
  let edges : List (Fin M0.F × List ℕ) :=
    [((⟨0, by decide⟩ : Fin 24), inX), ((⟨4, by decide⟩ : Fin 24), inG1), ((⟨8, by decide⟩ : Fin 24), inY),
     ((⟨12, by decide⟩ : Fin 24), inG2), ((⟨16, by decide⟩ : Fin 24), inR), ((⟨20, by decide⟩ : Fin 24), inL)]
  have hflat : edges.flatMap Prod.snd = restL := by simp [edges, restL, List.append_assoc]
  have hnd_e : (edges.flatMap Prod.snd).Nodup := hflat ▸ hrest_nd
  have hfr_e : ∀ p ∈ edges, ∀ v ∈ p.2, ¬ M0.IsNode v := by
    intro p hp v hv hn
    exact hcr_disj v ((hM0_node v).mp hn) (by rw [← hflat, List.mem_flatMap]; exact ⟨p, hp, hv⟩)
  have hdisj_e : ∀ i j : Fin edges.length, i ≠ j →
      edges[i].1 ≠ edges[j].1 ∧ edges[i].1 ≠ M0.t0 edges[j].1 ∧
      edges[i].1 ≠ M0.t2 edges[j].1 ∧ edges[i].1 ≠ M0.t0 (M0.t2 edges[j].1) := by
    intro i j hij
    have hflags : ∀ a b : Fin 6, a ≠ b →
        let fa : Fin 24 := ⟨4 * a.1, by have := a.2; omega⟩
        let fb : Fin 24 := ⟨4 * b.1, by have := b.2; omega⟩
        fa ≠ fb ∧ fa ≠ crosscapBaseMap.t0 fb ∧ fa ≠ crosscapBaseMap.t2 fb ∧ fa ≠ crosscapBaseMap.t0 (crosscapBaseMap.t2 fb) := by decide
    have hidx : ∀ k : Fin edges.length, edges[k].1 = (⟨4 * k.1, by have hk := k.2; change k.1 < 6 at hk; omega⟩ : Fin 24) := by
      intro k; fin_cases k <;> rfl
    rw [hidx i, hidx j]
    exact hflags ⟨i.1, i.2⟩ ⟨j.1, j.2⟩ (fun h => hij (Fin.ext (Fin.mk.inj h)))
  obtain ⟨hV, hχ, ho, hN, _, hSF, _, _, _⟩ := subEdgesUpTo_props M0 hM0 edges hnd_e hfr_e hdisj_e
  obtain ⟨hS0_0, hS0_2, hS0_16, hfl0_0, hfl0_2, hfl0_16⟩ := crosscapBaseMap_faces
  obtain ⟨hS_0, hL_0⟩ := subEdgesUpTo_faceLabs M0 hM0 edges hnd_e hfr_e hdisj_e (⟨0, by decide⟩ : Fin 24) hS0_0
  obtain ⟨hS_2, hL_2⟩ := subEdgesUpTo_faceLabs M0 hM0 edges hnd_e hfr_e hdisj_e (⟨2, by decide⟩ : Fin 24) hS0_2
  obtain ⟨hS_16, hL_16⟩ := subEdgesUpTo_faceLabs M0 hM0 edges hnd_e hfr_e hdisj_e (⟨16, by decide⟩ : Fin 24) hS0_16
  have hidx_e : ∀ i : Fin edges.length, edges[i].1.1 = 4 * i.1 := by intro i; fin_cases i <;> rfl
  have ht0_div : ∀ z : Fin 24, (crosscapBaseMap.t0 z).1 / 4 = z.1 / 4 := by decide
  have ht2_div : ∀ z : Fin 24, (crosscapBaseMap.t2 z).1 / 4 = z.1 / 4 := by decide
  have ht0_v : ∀ z : Fin 24, z.1 % 4 = 0 → (crosscapBaseMap.t0 z).1 = z.1 + 1 := by decide
  have ht2_v : ∀ z : Fin 24, z.1 % 4 = 0 → (crosscapBaseMap.t2 z).1 = z.1 + 2 := by decide
  have ht02_v : ∀ z : Fin 24, z.1 % 4 = 0 → (crosscapBaseMap.t0 (crosscapBaseMap.t2 z)).1 = z.1 + 3 := by decide
  let res := subEdgesUpTo M0 edges
  refine ⟨res.1, res.2 (⟨0, by decide⟩ : Fin 24), res.2 (⟨2, by decide⟩ : Fin 24), res.2 (⟨16, by decide⟩ : Fin 24),
    hV, hχ.trans crosscapBaseMap_eulerChar, fun h => crosscapBaseMap_not_isOrientable (ho.mp h),
    fun v => by rw [hN v, hM0_node, hflat]; simp [cornersL, restL, List.mem_append, List.append_assoc, or_assoc],
    hS_0, hS_2, hS_16,
    fun h => absurd (crosscapBaseMap_fStep_quot.2 _ _ |>.mp ((hSF _ _).mp h)) (by decide),
    fun h => absurd (crosscapBaseMap_fStep_quot.2 _ _ |>.mp ((hSF _ _).mp h)) (by decide),
    fun h => absurd (crosscapBaseMap_fStep_quot.2 _ _ |>.mp ((hSF _ _).mp h)) (by decide), ?_, ?_, ?_, ?_⟩
  · rw [hL_0, hfl0_0]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨0, by decide⟩ : Fin 24) 0 (by show 0 < 6; decide) (Or.inl rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨4, by decide⟩ : Fin 24) 1 (by show 1 < 6; decide) (Or.inl rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨8, by decide⟩ : Fin 24) 2 (by show 2 < 6; decide) (Or.inl rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨12, by decide⟩ : Fin 24) 3 (by show 3 < 6; decide) (Or.inl rfl)]
    simp [M0, edges, corners, cornersL, List.append_assoc]; repeat (first | exact rfl | constructor)
  · rw [hL_2, hfl0_2]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨2, by decide⟩ : Fin 24) 0 (by show 0 < 6; decide) (Or.inr rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨18, by decide⟩ : Fin 24) 4 (by show 4 < 6; decide) (Or.inr rfl),
      expandFlag_bwd M0 edges hidx_e ht0_div ht2_div ht0_v ht2_v ht02_v (⟨11, by decide⟩ : Fin 24) 2 (by show 2 < 6; decide) (Or.inr rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨22, by decide⟩ : Fin 24) 5 (by show 5 < 6; decide) (Or.inr rfl)]
    simp [M0, edges, corners, cornersL, List.append_assoc]; repeat (first | exact rfl | constructor)
  · rw [hL_16, hfl0_16]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨16, by decide⟩ : Fin 24) 4 (by show 4 < 6; decide) (Or.inl rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨14, by decide⟩ : Fin 24) 3 (by show 3 < 6; decide) (Or.inr rfl),
      expandFlag_bwd M0 edges hidx_e ht0_div ht2_div ht0_v ht2_v ht02_v (⟨21, by decide⟩ : Fin 24) 5 (by show 5 < 6; decide) (Or.inl rfl),
      expandFlag_bwd M0 edges hidx_e ht0_div ht2_div ht0_v ht2_v ht02_v (⟨7, by decide⟩ : Fin 24) 1 (by show 1 < 6; decide) (Or.inr rfl)]
    simp [M0, edges, corners, cornersL, List.append_assoc]; repeat (first | exact rfl | constructor)
  · intro z
    obtain ⟨u, hu⟩ := subEdgesUpTo_face_cover M0 hM0 edges hnd_e hfr_e hdisj_e z
    have h3 : ∀ w : Fin 24, cFCls w = cFCls ⟨0, by decide⟩ ∨ cFCls w = cFCls ⟨2, by decide⟩ ∨
        cFCls w = cFCls ⟨16, by decide⟩ := by decide
    rcases h3 u with h | h | h
    · exact Or.inl (((hSF _ _).mpr (crosscapBaseMap_fStep_quot.2 _ _ |>.mpr h.symm)).trans hu)
    · exact Or.inr (Or.inl (((hSF _ _).mpr (crosscapBaseMap_fStep_quot.2 _ _ |>.mpr h.symm)).trans hu))
    · exact Or.inr (Or.inr (((hSF _ _).mpr (crosscapBaseMap_fStep_quot.2 _ _ |>.mpr h.symm)).trans hu))

/-- **Handle band skeleton (`ABA^R B^R`, Lemma 10.7):** a valid orientable map of Euler
characteristic `0` with the given nodes and four distinct simple faces
`f_outer, f_rect₁, f_rect₂, f_open` with the given labels. The four faces are all the faces. -/
public theorem handleBandSkeleton_full (c0 c1 c2 c3 c4 c5 c6 c7 : ℕ)
    (inX1 inG1 inX2 inG2 inY1 inG3 inY2 inG4 inR1 inL1 inR2 inL2 : List ℕ)
    (hnd : ([c0, c1, c2, c3, c4, c5, c6, c7] ++
      inX1 ++ inG1 ++ inX2 ++ inG2 ++ inY1 ++ inG3 ++ inY2 ++ inG4 ++
      inR1 ++ inL1 ++ inR2 ++ inL2).Nodup) :
    ∃ (B : NodeMap) (f_outer f_rect₁ f_rect₂ f_open : Fin B.F),
      B.IsValid ∧ B.eulerChar = 0 ∧ B.IsOrientable ∧
      (∀ v, B.IsNode v ↔ v ∈ [c0, c1, c2, c3, c4, c5, c6, c7] ++
        inX1 ++ inG1 ++ inX2 ++ inG2 ++ inY1 ++ inG3 ++ inY2 ++ inG4 ++
        inR1 ++ inL1 ++ inR2 ++ inL2) ∧
      B.IsSimpleFace f_outer ∧ B.IsSimpleFace f_rect₁ ∧ B.IsSimpleFace f_rect₂ ∧ B.IsSimpleFace f_open ∧
      ¬ B.SameFace f_outer f_rect₁ ∧ ¬ B.SameFace f_outer f_rect₂ ∧ ¬ B.SameFace f_outer f_open ∧
      ¬ B.SameFace f_rect₁ f_rect₂ ∧ ¬ B.SameFace f_rect₁ f_open ∧ ¬ B.SameFace f_rect₂ f_open ∧
      B.faceLabs f_outer =
        ([c0] ++ inX1 ++ [c1] ++ inG1 ++ [c2] ++ inX2 ++ [c3] ++ inG2 ++
         [c4] ++ inY1 ++ [c5] ++ inG3 ++ [c6] ++ inY2 ++ [c7] ++ inG4).map some ∧
      B.faceLabs f_rect₁ = ([c0] ++ inX1 ++ [c1] ++ inR1 ++ [c4] ++ inY1 ++ [c5] ++ inL1).map some ∧
      B.faceLabs f_rect₂ = ([c2] ++ inX2 ++ [c3] ++ inR2 ++ [c6] ++ inY2 ++ [c7] ++ inL2).map some ∧
      B.faceLabs f_open =
        ([c1] ++ inR1 ++ [c4] ++ inG2.reverse ++ [c3] ++ inR2 ++ [c6] ++ inG3.reverse ++
         [c5] ++ inL1 ++ [c0] ++ inG4.reverse ++ [c7] ++ inL2 ++ [c2] ++ inG1.reverse).map some ∧
      (∀ z : Fin B.F, B.SameFace f_outer z ∨ B.SameFace f_rect₁ z ∨ B.SameFace f_rect₂ z ∨ B.SameFace f_open z) := by
  let cornersL : List ℕ := [c0, c1, c2, c3, c4, c5, c6, c7]
  let restL : List ℕ := inX1 ++ inG1 ++ inX2 ++ inG2 ++ inY1 ++ inG3 ++ inY2 ++ inG4 ++ inR1 ++ inL1 ++ inR2 ++ inL2
  have hnd' : (cornersL ++ restL).Nodup := by simpa [cornersL, restL, List.append_assoc] using hnd
  obtain ⟨hc_nd, hrest_nd, hcr_disj⟩ := list_nodup_append_disj hnd'
  let corners : Fin 8 → ℕ := fun i => cornersL[i.1]
  have hcinj : Function.Injective corners := by
    intro i j hij
    have hinj := List.nodup_iff_injective_getElem.mp hc_nd
    exact Fin.ext (Fin.mk.inj (hinj (show cornersL[(⟨i.1, i.2⟩ : Fin cornersL.length)] =
      cornersL[(⟨j.1, j.2⟩ : Fin cornersL.length)] from hij)))
  let M0 := mkBaseNodeMap handleBaseMap hVCls corners
  have hM0 : M0.IsValid := mkBaseNodeMap_isValid handleBaseMap_isClosed hVCls handleBaseMap_vStep_quot.2 corners hcinj
  have hM0_node : ∀ v, M0.IsNode v ↔ v ∈ cornersL := by
    intro v; constructor
    · rintro ⟨z, hz⟩
      simp only [M0, Option.some.injEq] at hz
      rw [← hz]; exact List.getElem_mem (hVCls z).2
    · intro hv
      simp only [cornersL, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨(⟨0, by decide⟩ : Fin 48), rfl⟩
      · exact ⟨(⟨1, by decide⟩ : Fin 48), rfl⟩
      · exact ⟨(⟨5, by decide⟩ : Fin 48), rfl⟩
      · exact ⟨(⟨9, by decide⟩ : Fin 48), rfl⟩
      · exact ⟨(⟨13, by decide⟩ : Fin 48), rfl⟩
      · exact ⟨(⟨17, by decide⟩ : Fin 48), rfl⟩
      · exact ⟨(⟨21, by decide⟩ : Fin 48), rfl⟩
      · exact ⟨(⟨25, by decide⟩ : Fin 48), rfl⟩
  let edges : List (Fin M0.F × List ℕ) :=
    [((⟨0, by decide⟩ : Fin 48), inX1), ((⟨4, by decide⟩ : Fin 48), inG1),
     ((⟨8, by decide⟩ : Fin 48), inX2), ((⟨12, by decide⟩ : Fin 48), inG2),
     ((⟨16, by decide⟩ : Fin 48), inY1), ((⟨20, by decide⟩ : Fin 48), inG3),
     ((⟨24, by decide⟩ : Fin 48), inY2), ((⟨28, by decide⟩ : Fin 48), inG4),
     ((⟨32, by decide⟩ : Fin 48), inR1), ((⟨36, by decide⟩ : Fin 48), inL1),
     ((⟨40, by decide⟩ : Fin 48), inR2), ((⟨44, by decide⟩ : Fin 48), inL2)]
  have hflat : edges.flatMap Prod.snd = restL := by
    simp [edges, restL, List.append_assoc]
  have hnd_e : (edges.flatMap Prod.snd).Nodup := hflat ▸ hrest_nd
  have hfr_e : ∀ p ∈ edges, ∀ v ∈ p.2, ¬ M0.IsNode v := by
    intro p hp v hv hn
    exact hcr_disj v ((hM0_node v).mp hn) (by rw [← hflat, List.mem_flatMap]; exact ⟨p, hp, hv⟩)
  have hdisj_e : ∀ i j : Fin edges.length, i ≠ j →
      edges[i].1 ≠ edges[j].1 ∧ edges[i].1 ≠ M0.t0 edges[j].1 ∧
      edges[i].1 ≠ M0.t2 edges[j].1 ∧ edges[i].1 ≠ M0.t0 (M0.t2 edges[j].1) := by
    intro i j hij
    have hflags : ∀ a b : Fin 12, a ≠ b →
        let fa : Fin 48 := ⟨4 * a.1, by have := a.2; omega⟩
        let fb : Fin 48 := ⟨4 * b.1, by have := b.2; omega⟩
        fa ≠ fb ∧ fa ≠ handleBaseMap.t0 fb ∧ fa ≠ handleBaseMap.t2 fb ∧ fa ≠ handleBaseMap.t0 (handleBaseMap.t2 fb) := by decide
    have hidx : ∀ k : Fin edges.length, edges[k].1 = (⟨4 * k.1, by have hk := k.2; change k.1 < 12 at hk; omega⟩ : Fin 48) := by
      intro k; fin_cases k <;> rfl
    rw [hidx i, hidx j]
    exact hflags ⟨i.1, i.2⟩ ⟨j.1, j.2⟩ (fun h => hij (Fin.ext (Fin.mk.inj h)))
  obtain ⟨hV, hχ, ho, hN, _, hSF, _, _, _⟩ := subEdgesUpTo_props M0 hM0 edges hnd_e hfr_e hdisj_e
  obtain ⟨hS0_0, hS0_2, hS0_10, hS0_32, hfl0_0, hfl0_2, hfl0_10, hfl0_32⟩ := handleBaseMap_faces
  obtain ⟨hS_0, hL_0⟩ := subEdgesUpTo_faceLabs M0 hM0 edges hnd_e hfr_e hdisj_e (⟨0, by decide⟩ : Fin 48) hS0_0
  obtain ⟨hS_2, hL_2⟩ := subEdgesUpTo_faceLabs M0 hM0 edges hnd_e hfr_e hdisj_e (⟨2, by decide⟩ : Fin 48) hS0_2
  obtain ⟨hS_10, hL_10⟩ := subEdgesUpTo_faceLabs M0 hM0 edges hnd_e hfr_e hdisj_e (⟨10, by decide⟩ : Fin 48) hS0_10
  obtain ⟨hS_32, hL_32⟩ := subEdgesUpTo_faceLabs M0 hM0 edges hnd_e hfr_e hdisj_e (⟨32, by decide⟩ : Fin 48) hS0_32
  have hidx_e : ∀ i : Fin edges.length, edges[i].1.1 = 4 * i.1 := by intro i; fin_cases i <;> rfl
  have ht0_div : ∀ z : Fin 48, (handleBaseMap.t0 z).1 / 4 = z.1 / 4 := by decide
  have ht2_div : ∀ z : Fin 48, (handleBaseMap.t2 z).1 / 4 = z.1 / 4 := by decide
  have ht0_v : ∀ z : Fin 48, z.1 % 4 = 0 → (handleBaseMap.t0 z).1 = z.1 + 1 := by decide
  have ht2_v : ∀ z : Fin 48, z.1 % 4 = 0 → (handleBaseMap.t2 z).1 = z.1 + 2 := by decide
  have ht02_v : ∀ z : Fin 48, z.1 % 4 = 0 → (handleBaseMap.t0 (handleBaseMap.t2 z)).1 = z.1 + 3 := by decide
  let res := subEdgesUpTo M0 edges
  refine ⟨res.1, res.2 (⟨0, by decide⟩ : Fin 48), res.2 (⟨2, by decide⟩ : Fin 48),
    res.2 (⟨10, by decide⟩ : Fin 48), res.2 (⟨32, by decide⟩ : Fin 48),
    hV, hχ.trans handleBaseMap_eulerChar, ho.mpr handleBaseMap_isOrientable,
    fun v => by
      rw [hN v, hM0_node, hflat]
      simp [cornersL, restL, List.mem_append, List.append_assoc, or_assoc],
    hS_0, hS_2, hS_10, hS_32,
    fun h => absurd (handleBaseMap_fStep_quot.2 _ _ |>.mp ((hSF _ _).mp h)) (by decide),
    fun h => absurd (handleBaseMap_fStep_quot.2 _ _ |>.mp ((hSF _ _).mp h)) (by decide),
    fun h => absurd (handleBaseMap_fStep_quot.2 _ _ |>.mp ((hSF _ _).mp h)) (by decide),
    fun h => absurd (handleBaseMap_fStep_quot.2 _ _ |>.mp ((hSF _ _).mp h)) (by decide),
    fun h => absurd (handleBaseMap_fStep_quot.2 _ _ |>.mp ((hSF _ _).mp h)) (by decide),
    fun h => absurd (handleBaseMap_fStep_quot.2 _ _ |>.mp ((hSF _ _).mp h)) (by decide),
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [hL_0, hfl0_0]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨0, by decide⟩ : Fin 48) 0 (by show 0 < 12; decide) (Or.inl rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨4, by decide⟩ : Fin 48) 1 (by show 1 < 12; decide) (Or.inl rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨8, by decide⟩ : Fin 48) 2 (by show 2 < 12; decide) (Or.inl rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨12, by decide⟩ : Fin 48) 3 (by show 3 < 12; decide) (Or.inl rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨16, by decide⟩ : Fin 48) 4 (by show 4 < 12; decide) (Or.inl rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨20, by decide⟩ : Fin 48) 5 (by show 5 < 12; decide) (Or.inl rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨24, by decide⟩ : Fin 48) 6 (by show 6 < 12; decide) (Or.inl rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨28, by decide⟩ : Fin 48) 7 (by show 7 < 12; decide) (Or.inl rfl)]
    simp [M0, edges, corners, cornersL, List.append_assoc]; repeat (first | exact rfl | constructor)
  · rw [hL_2, hfl0_2]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨2, by decide⟩ : Fin 48) 0 (by show 0 < 12; decide) (Or.inr rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨34, by decide⟩ : Fin 48) 8 (by show 8 < 12; decide) (Or.inr rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨18, by decide⟩ : Fin 48) 4 (by show 4 < 12; decide) (Or.inr rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨38, by decide⟩ : Fin 48) 9 (by show 9 < 12; decide) (Or.inr rfl)]
    simp [M0, edges, corners, cornersL, List.append_assoc]; repeat (first | exact rfl | constructor)
  · rw [hL_10, hfl0_10]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨10, by decide⟩ : Fin 48) 2 (by show 2 < 12; decide) (Or.inr rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨42, by decide⟩ : Fin 48) 10 (by show 10 < 12; decide) (Or.inr rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨26, by decide⟩ : Fin 48) 6 (by show 6 < 12; decide) (Or.inr rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨46, by decide⟩ : Fin 48) 11 (by show 11 < 12; decide) (Or.inr rfl)]
    simp [M0, edges, corners, cornersL, List.append_assoc]; repeat (first | exact rfl | constructor)
  · rw [hL_32, hfl0_32]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨32, by decide⟩ : Fin 48) 8 (by show 8 < 12; decide) (Or.inl rfl),
      expandFlag_bwd M0 edges hidx_e ht0_div ht2_div ht0_v ht2_v ht02_v (⟨15, by decide⟩ : Fin 48) 3 (by show 3 < 12; decide) (Or.inr rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨40, by decide⟩ : Fin 48) 10 (by show 10 < 12; decide) (Or.inl rfl),
      expandFlag_bwd M0 edges hidx_e ht0_div ht2_div ht0_v ht2_v ht02_v (⟨23, by decide⟩ : Fin 48) 5 (by show 5 < 12; decide) (Or.inr rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨36, by decide⟩ : Fin 48) 9 (by show 9 < 12; decide) (Or.inl rfl),
      expandFlag_bwd M0 edges hidx_e ht0_div ht2_div ht0_v ht2_v ht02_v (⟨31, by decide⟩ : Fin 48) 7 (by show 7 < 12; decide) (Or.inr rfl),
      expandFlag_fwd M0 edges hidx_e ht0_div ht2_div ht2_v (⟨44, by decide⟩ : Fin 48) 11 (by show 11 < 12; decide) (Or.inl rfl),
      expandFlag_bwd M0 edges hidx_e ht0_div ht2_div ht0_v ht2_v ht02_v (⟨7, by decide⟩ : Fin 48) 1 (by show 1 < 12; decide) (Or.inr rfl)]
    simp [M0, edges, corners, cornersL, List.append_assoc]; repeat (first | exact rfl | constructor)
  · intro z
    obtain ⟨u, hu⟩ := subEdgesUpTo_face_cover M0 hM0 edges hnd_e hfr_e hdisj_e z
    have h4 : ∀ w : Fin 48, hFCls w = hFCls ⟨0, by decide⟩ ∨ hFCls w = hFCls ⟨2, by decide⟩ ∨
        hFCls w = hFCls ⟨10, by decide⟩ ∨ hFCls w = hFCls ⟨32, by decide⟩ := by decide
    rcases h4 u with h | h | h | h
    · exact Or.inl (((hSF _ _).mpr (handleBaseMap_fStep_quot.2 _ _ |>.mpr h.symm)).trans hu)
    · exact Or.inr (Or.inl (((hSF _ _).mpr (handleBaseMap_fStep_quot.2 _ _ |>.mpr h.symm)).trans hu))
    · exact Or.inr (Or.inr (Or.inl (((hSF _ _).mpr (handleBaseMap_fStep_quot.2 _ _ |>.mpr h.symm)).trans hu)))
    · exact Or.inr (Or.inr (Or.inr (((hSF _ _).mpr (handleBaseMap_fStep_quot.2 _ _ |>.mpr h.symm)).trans hu)))

end BandSkeletons

end MinorDecomp
