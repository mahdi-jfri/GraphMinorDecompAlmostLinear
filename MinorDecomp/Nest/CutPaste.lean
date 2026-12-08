module

public import MinorDecomp.Nest.CutGraph
import MinorDecomp.Maps.KeepSurface
import MinorDecomp.Maps.Surfaces
import MinorDecomp.Planar.Statement
import MinorDecomp.Wram.FastArithHook

/-!
# Cut-and-paste operations on cut-graphs (`CutData`)

This file completes the combinatorial classification of cut-graphs on closed surfaces needed for
Lemma 10.9 (`lem:surface-constants`):

1. `cutData_subdivideNonK`: subdividing a non-`K` edge lifts `CutData M U` and preserves
   `eulerChar`, `IsOrientable`, and `(graphOfMap M).HasMinor (graphOfMap M')`.
2. `exists_simple_dualPath`: using `slit_inl_connected`, extracts a simple (distinct-face) dual path
   of non-`K` edges between any two flags of `M`.
3. `subdivide_along_path`: folds `cutData_subdivideNonK` along a simple dual path.
4. `addChordEdges`: iteratively inserts edges inside pairwise distinct faces via `Map.addEdge`,
   giving explicit formulas for `t0`, `t1`, `t2`, `SameVertex`, `eulerChar`, `IsOrientable`, and
   `graphOfMap` minor containment.
5. `CutData.cutPasteOpp` and `CutData.cutPasteSame`: realize the two cut-and-paste moves of
   `WStepNoZip` on a `CutData M U`.
6. `exists_surfaceWord_cutData`: combines `exists_initial_cutData`, `pairedWord_reaches_canonical`,
   the canonical surface invariants in `CutGraph.lean`, and `(surfaceWord_to_nf_noZip W).symm` to
   realize any `SurfaceWord W` matching `(M.eulerChar, M.IsOrientable)` on a minor-extension `M'`
   of `M`.
-/

namespace MinorDecomp

public section

/-! ## 0. Small helper lemmas -/

private lemma getElem_eq_of_eq {α : Type*} {l : List α} {i j : ℕ} (hi : i < l.length)
    (hj : j < l.length) (h : i = j) : l[i]'hi = l[j]'hj := by
  subst h; rfl

private lemma bool_ne2' {a b c : Bool} (h1 : a ≠ b) (h2 : b ≠ c) : a = c := by
  cases a <;> cases b <;> cases c <;> simp_all

private lemma flatten_map_map {α β : Type*} (f : α → β) (L : List (List α)) :
    (L.map (List.map f)).flatten = L.flatten.map f := by
  induction L with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.flatten_cons, List.map_append, ih]

private lemma fin4_cases (k : Fin 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
  fin_cases k <;> simp

private lemma sameVertex_vertexStep_iter (M : Map) (x : Fin M.F) (k : ℕ) :
    M.SameVertex x (M.vertexStep^[k] x) := by
  induction k with
  | zero => exact M.sameVertex_refl x
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans ((M.sameVertex_t1 _).trans (M.sameVertex_t2 _))

private lemma eqvGen_map' {α β : Type*} {r : α → α → Prop} {s : β → β → Prop} (f : α → β)
    (hf : ∀ a b, r a b → s (f a) (f b)) {a b : α} (h : Relation.EqvGen r a b) :
    Relation.EqvGen s (f a) (f b) := by
  induction h with
  | refl x => exact Relation.EqvGen.refl _
  | rel x y hxy => exact Relation.EqvGen.rel _ _ (hf x y hxy)
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

private lemma eqvGen_map_eqvGen' {α β : Type*} {r : α → α → Prop} {s : β → β → Prop} (f : α → β)
    (hf : ∀ a b, r a b → Relation.EqvGen s (f a) (f b)) {a b : α} (h : Relation.EqvGen r a b) :
    Relation.EqvGen s (f a) (f b) := by
  induction h with
  | refl x => exact Relation.EqvGen.refl _
  | rel x y hxy => exact hf x y hxy
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

/-- A valid 2-coloring of a closed map. -/
private def IsColoring (M : Map) (c : Fin M.F → Bool) : Prop :=
  ∀ z : Fin M.F, c (M.t0 z) ≠ c z ∧ c (M.t1 z) ≠ c z ∧ c (M.t2 z) ≠ c z

/-- Along a `CutData`'s boundary cycle, a normalized 2-coloring of `C.slitMap` is `false` on every
`inr` cycle flag and `true` on every `inl` cycle flag. -/
private lemma exists_normalized_slit_coloring {M : Map} {U : List PLetter}
    (C : CutData M U) (hU : U ≠ []) :
    ∃ c : Fin C.slitMap.F → Bool, IsColoring C.slitMap c ∧
      (∀ z (hz : z ∈ C.bCycle), c (slitInr M C.hM C.K C.hKt0 C.hKt2 ⟨z, C.hcycle_K z hz⟩) = false) ∧
      (∀ z ∈ C.bCycle, c (slitInl M C.hM C.K C.hKt0 C.hKt2 z) = true) := by
  obtain ⟨c0, hc0⟩ := Map.isOrientable_of_eulerChar_eq_two C.hS_closed C.hS_chi
  have hpos : 0 < C.bCycle.length := List.length_pos_of_ne_nil (C.bCycle_ne_nil hU)
  let z0 : { z // C.K z = true } := ⟨C.bCycle[0]'hpos, C.hcycle_K _ (List.getElem_mem hpos)⟩
  let flip : Bool := c0 (slitInr M C.hM C.K C.hKt0 C.hKt2 z0)
  let c : Fin C.slitMap.F → Bool := fun z => xor (c0 z) flip
  have hc : IsColoring C.slitMap c := fun z => by
    have hz := hc0 z
    refine ⟨?_, ?_, ?_⟩
    · intro h; exact hz.1 (by cases h1 : c0 (C.slitMap.t0 z) <;> cases h2 : c0 z <;> cases flip <;> simp_all [c])
    · intro h; exact hz.2.1 (by cases h1 : c0 (C.slitMap.t1 z) <;> cases h2 : c0 z <;> cases flip <;> simp_all [c])
    · intro h; exact hz.2.2 (by cases h1 : c0 (C.slitMap.t2 z) <;> cases h2 : c0 z <;> cases flip <;> simp_all [c])
  have hc_step : ∀ x : Fin C.slitMap.F, c (C.slitMap.faceStep x) = c x := fun x =>
    bool_ne2' (hc (C.slitMap.t0 x)).2.1 (hc x).1
  have hc_iter : ∀ (x : Fin C.slitMap.F) (k : ℕ), c (C.slitMap.faceStep^[k] x) = c x := by
    intro x k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', hc_step, ih]
  have hz0_false : c (slitInr M C.hM C.K C.hKt0 C.hKt2 z0) = false := by
    simp [c, flip]
  have hinr : ∀ z (hz : z ∈ C.bCycle),
      c (slitInr M C.hM C.K C.hKt0 C.hKt2 ⟨z, C.hcycle_K z hz⟩) = false := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hz
    have hiter := C.faceStep_iter_bCycle ⟨0, hpos⟩ i
    simp only [Nat.zero_add, Nat.mod_eq_of_lt hi] at hiter
    have hc_eq := hc_iter (slitInr M C.hM C.K C.hKt0 C.hKt2 z0) i
    rw [hiter] at hc_eq
    exact hc_eq.trans hz0_false
  have hinl : ∀ z (hz : z ∈ C.bCycle), c (slitInl M C.hM C.K C.hKt0 C.hKt2 z) = true := by
    intro z hz
    have h1 := (hc (slitInr M C.hM C.K C.hKt0 C.hKt2 ⟨z, C.hcycle_K z hz⟩)).2.2
    rw [slit_t2_inr, hinr z hz] at h1
    cases h2 : c (slitInl M C.hM C.K C.hKt0 C.hKt2 z) <;> simp_all
  exact ⟨c, hc, hinr, hinl⟩

/-- If `c` is a 2-coloring of `C.slitMap` and `M.SameFace x y` with `c (inl x) = c (inl y)`,
then `M.SameFaceOrbit x y`. -/
private lemma sameFaceOrbit_of_sameFace_coloring {M : Map} {U : List PLetter}
    (C : CutData M U) {c : Fin C.slitMap.F → Bool} (hc : IsColoring C.slitMap c)
    {x y : Fin M.F} (hsf : M.SameFace x y)
    (hcol : c (slitInl M C.hM C.K C.hKt0 C.hKt2 x) = c (slitInl M C.hM C.K C.hKt0 C.hKt2 y)) :
    M.SameFaceOrbit x y := by
  have hc_step : ∀ u : Fin M.F,
      c (slitInl M C.hM C.K C.hKt0 C.hKt2 (M.faceStep u)) =
        c (slitInl M C.hM C.K C.hKt0 C.hKt2 u) := by
    intro u
    have h1 := (hc (slitInl M C.hM C.K C.hKt0 C.hKt2 u)).1
    have h2 := (hc (slitInl M C.hM C.K C.hKt0 C.hKt2 (M.t0 u))).2.1
    rw [slit_t0_inl] at h1
    rw [slit_t1_inl] at h2
    exact bool_ne2' h2 h1
  have hc_iter : ∀ (u : Fin M.F) (k : ℕ),
      c (slitInl M C.hM C.K C.hKt0 C.hKt2 (M.faceStep^[k] u)) =
        c (slitInl M C.hM C.K C.hKt0 C.hKt2 u) := by
    intro u k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', hc_step, ih]
  rcases C.hM.sameFace_iff_orbits.mp hsf with horb | horb
  · exact horb
  · exfalso
    obtain ⟨k, hk⟩ := horb
    have h1 := hc_iter (M.t0 x) k
    rw [hk] at h1
    have h2 := (hc (slitInl M C.hM C.K C.hKt0 C.hKt2 x)).1
    rw [slit_t0_inl] at h2
    exact h2 (h1.symm.trans hcol.symm)

/-- The four corner flags `x, t1 x, y, t1 y` of an `addEdge` pair are pairwise distinct. -/
private lemma corners_distinct {M : Map} (hM : M.IsClosed) {x y : Fin M.F}
    (hxy : M.SameFaceOrbit x y) (hne : x ≠ y) :
    x ≠ M.t1 x ∧ x ≠ M.t1 y ∧ M.t1 x ≠ y ∧ M.t1 x ≠ M.t1 y ∧ y ≠ M.t1 y := by
  have hx1 : x ≠ M.t1 x := (hM.t1_ne x).symm
  have hy1 : y ≠ M.t1 y := (hM.t1_ne y).symm
  have ht1ne : M.t1 x ≠ M.t1 y := fun h => hne (hM.t1_injective h)
  have hx_t1y : x ≠ M.t1 y := by
    intro h
    have h1 : M.SameFaceOrbit (M.t0 x) (M.t1 y) := by
      have ht0 : M.SameFaceOrbit (M.t0 x) (M.t0 y) :=
        hM.sameFaceOrbit_t0_iff.mpr (by rw [hM.t0_t0]; exact hxy)
      exact Map.sameFaceOrbit_trans ht0 (hM.sameFaceOrbit_t0_t1 y)
    rw [← h] at h1
    exact hM.sameFaceOrbit_disjoint_t0 x x ⟨M.sameFaceOrbit_refl x, h1⟩
  have ht1x_y : M.t1 x ≠ y := by
    intro h
    rw [← h] at hxy
    exact hM.not_sameFaceOrbit_t1 x hxy
  exact ⟨hx1, hx_t1y, ht1x_y, ht1ne, hy1⟩

/-! ## 1. Subdividing a non-`K` edge (`cutData_subdivideNonK`) -/

private lemma sub_t0_old_of_ne (M : Map) (e u : Fin M.F)
    (h1 : u ≠ e) (h2 : u ≠ M.t0 e) (h3 : u ≠ M.t2 e) (h4 : u ≠ M.t0 (M.t2 e)) :
    (M.subdivideEdge e).t0 (M.oldFlag u) = M.oldFlag (M.t0 u) := by
  simp [Map.subdivideEdge, Map.oldFlag, u.2, h1, h2, h3, h4]

private lemma sub_t1_old' (M : Map) (e u : Fin M.F) :
    (M.subdivideEdge e).t1 (M.oldFlag u) = M.oldFlag (M.t1 u) := by
  simp [Map.subdivideEdge, Map.oldFlag, u.2]

private lemma sub_t2_old' (M : Map) (e u : Fin M.F) :
    (M.subdivideEdge e).t2 (M.oldFlag u) = M.oldFlag (M.t2 u) :=
  M.extT2_old u

private lemma sub_vertexStep_iter (M : Map) (e u : Fin M.F) (k : ℕ) :
    (M.subdivideEdge e).vertexStep^[k] (M.oldFlag u) = M.oldFlag (M.vertexStep^[k] u) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    change (M.subdivideEdge e).t2 ((M.subdivideEdge e).t1 (M.oldFlag _)) = M.oldFlag (M.t2 (M.t1 _))
    rw [sub_t1_old', sub_t2_old']

private lemma sub_sameVertex_new_iff (M : Map) (e : Fin M.F) (z : Fin (M.subdivideEdge e).F) :
    (M.subdivideEdge e).SameVertex z M.newFlag1 ↔
      z = M.newFlag1 ∨ z = M.newFlag0 ∨ z = M.newFlag2 ∨ z = M.newFlag3 := by
  let M' := M.subdivideEdge e
  let isNew : Fin M'.F → Bool := fun w => decide (M.F ≤ w.1)
  have hinv : ∀ a b, M'.vStep a b → isNew a = isNew b := by
    intro a b hab
    rcases hab with rfl | rfl
    · rcases M.cases_add4 a with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
      · rw [sub_t1_old']; simp [isNew, Map.oldFlag, Nat.not_le.mpr u.2, Nat.not_le.mpr (M.t1 u).2]
      · rw [show M'.t1 M.newFlag0 = M.newFlag1 by simp [M', Map.subdivideEdge, Map.newFlag0]]
        simp [isNew, Map.newFlag0, Map.newFlag1]
      · rw [show M'.t1 M.newFlag1 = M.newFlag0 by simp [M', Map.subdivideEdge, Map.newFlag1]]
        simp [isNew, Map.newFlag0, Map.newFlag1]
      · rw [show M'.t1 M.newFlag2 = M.newFlag3 by simp [M', Map.subdivideEdge, Map.newFlag2]]
        simp [isNew, Map.newFlag2, Map.newFlag3]
      · rw [show M'.t1 M.newFlag3 = M.newFlag2 by simp [M', Map.subdivideEdge, Map.newFlag3]]
        simp [isNew, Map.newFlag2, Map.newFlag3]
    · rcases M.cases_add4 a with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
      · rw [sub_t2_old']; simp [isNew, Map.oldFlag, Nat.not_le.mpr u.2, Nat.not_le.mpr (M.t2 u).2]
      · change isNew M.newFlag0 = isNew (M.extT2 M.newFlag0); rw [M.extT2_new0]
        simp [isNew, Map.newFlag0, Map.newFlag2]
      · change isNew M.newFlag1 = isNew (M.extT2 M.newFlag1); rw [M.extT2_new1]
        simp [isNew, Map.newFlag1, Map.newFlag3]
      · change isNew M.newFlag2 = isNew (M.extT2 M.newFlag2); rw [M.extT2_new2]
        simp [isNew, Map.newFlag0, Map.newFlag2]
      · change isNew M.newFlag3 = isNew (M.extT2 M.newFlag3); rw [M.extT2_new3]
        simp [isNew, Map.newFlag1, Map.newFlag3]
  have heqv : ∀ a b, Relation.EqvGen M'.vStep a b → isNew a = isNew b := by
    intro a b h
    induction h with
    | refl _ => rfl
    | rel _ _ hr => exact hinv _ _ hr
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  constructor
  · intro hsv
    have hn : isNew z = true := (heqv z M.newFlag1 (Map.sameVertex_iff_eqvGen.mp hsv)).trans (by simp [isNew, Map.newFlag1])
    rcases M.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
    · simp [isNew, Map.oldFlag, Nat.not_le.mpr u.2] at hn
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (rfl | rfl | rfl | rfl)
    · exact M'.sameVertex_refl _
    · exact (show M'.t1 M.newFlag0 = M.newFlag1 by simp [M', Map.subdivideEdge, Map.newFlag0]) ▸
        M'.sameVertex_t1 M.newFlag0
    · have h1 : M'.SameVertex M.newFlag2 M.newFlag0 :=
        (show M'.t2 M.newFlag2 = M.newFlag0 from M.extT2_new2) ▸ M'.sameVertex_t2 M.newFlag2
      have h2 : M'.SameVertex M.newFlag0 M.newFlag1 :=
        (show M'.t1 M.newFlag0 = M.newFlag1 by simp [M', Map.subdivideEdge, Map.newFlag0]) ▸
          M'.sameVertex_t1 M.newFlag0
      exact h1.trans h2
    · exact (show M'.t2 M.newFlag3 = M.newFlag1 from M.extT2_new3) ▸ M'.sameVertex_t2 M.newFlag3

private lemma sub_sameVertex_old_only (M : Map) (e : Fin M.F) {u : Fin M.F}
    {z : Fin (M.subdivideEdge e).F} (hsv : (M.subdivideEdge e).SameVertex z (M.oldFlag u)) :
    ∃ w : Fin M.F, z = M.oldFlag w := by
  rcases M.cases_add4 z with ⟨w, rfl⟩ | h | h | h | h
  · exact ⟨w, rfl⟩
  all_goals
    exfalso
    have hnew : (M.subdivideEdge e).SameVertex z M.newFlag1 :=
      (sub_sameVertex_new_iff M e z).mpr (by tauto)
    have h1 := (sub_sameVertex_new_iff M e (M.oldFlag u)).mp (hsv.symm.trans hnew)
    rcases h1 with h1 | h1 | h1 | h1
    · exact M.oldFlag_ne_newFlag1 u h1
    · exact M.oldFlag_ne_newFlag0 u h1
    · exact M.oldFlag_ne_newFlag2 u h1
    · exact M.oldFlag_ne_newFlag3 u h1

/-- Subdividing a non-`K` edge `e` lifts `CutData M U` and its slit 2-coloring to
`M' = M.subdivideEdge e`. -/
private lemma cutData_subdivideNonK {M : Map} {U : List PLetter} (C : CutData M U)
    (hU : U ≠ []) {c : Fin C.slitMap.F → Bool} (hc : IsColoring C.slitMap c)
    (e : Fin M.F) (he : C.K e = false) :
    let M' := M.subdivideEdge e
    ∃ (C' : CutData M' U) (c' : Fin C'.slitMap.F → Bool),
      IsColoring C'.slitMap c' ∧
      (∀ u : Fin M.F, C'.K (M.oldFlag u) = C.K u) ∧
      (∀ z : Fin M'.F, ¬ z.1 < M.F → C'.K z = false) ∧
      C'.arcs = C.arcs.map (List.map M.oldFlag) ∧
      (∀ u : Fin M.F, c' (slitInl M' C'.hM C'.K C'.hKt0 C'.hKt2 (M.oldFlag u)) =
        c (slitInl M C.hM C.K C.hKt0 C.hKt2 u)) ∧
      c' (slitInl M' C'.hM C'.K C'.hKt0 C'.hKt2 M.newFlag1) =
        c (slitInl M C.hM C.K C.hKt0 C.hKt2 e) ∧
      c' (slitInl M' C'.hM C'.K C'.hKt0 C'.hKt2 M.newFlag2) =
        c (slitInl M C.hM C.K C.hKt0 C.hKt2 e) := by
  classical
  let M' := M.subdivideEdge e
  have hM' : M'.IsClosed := M.subdivideEdge_isClosed C.hM e
  let K' : Fin M'.F → Bool := fun z => if h : z.1 < M.F then C.K ⟨z.1, h⟩ else false
  have hK'_old : ∀ u : Fin M.F, K' (M.oldFlag u) = C.K u := fun u => by
    simp [K', Map.oldFlag, u.2]
  have hK'_new : ∀ z : Fin M'.F, ¬ z.1 < M.F → K' z = false := fun z hz => by
    simp [K', hz]
  have hK_not_e : ∀ u : Fin M.F, C.K u = true →
      u ≠ e ∧ u ≠ M.t0 e ∧ u ≠ M.t2 e ∧ u ≠ M.t0 (M.t2 e) := by
    intro u hu
    refine ⟨(fun h => by rw [h, he] at hu; cases hu),
            (fun h => by rw [h, C.hKt0, he] at hu; cases hu),
            (fun h => by rw [h, C.hKt2, he] at hu; cases hu),
            (fun h => by rw [h, C.hKt0, C.hKt2, he] at hu; cases hu)⟩
  have hK't0 : ∀ z : Fin M'.F, K' (M'.t0 z) = K' z := by
    intro z
    rcases M.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
    · by_cases h1 : u = e
      · subst h1
        have h0 : M'.t0 (M.oldFlag u) = M.newFlag0 := by simp [M', Map.subdivideEdge, Map.oldFlag, u.2]
        rw [h0, hK'_new _ (by simp [Map.newFlag0]), hK'_old, he]
      · by_cases h2 : u = M.t0 e
        · subst h2
          have h0 : M'.t0 (M.oldFlag (M.t0 e)) = M.newFlag1 := by
            simp [M', Map.subdivideEdge, Map.oldFlag, (M.t0 e).2, C.hM.t0_ne e]
          rw [h0, hK'_new _ (by simp [Map.newFlag1]), hK'_old, C.hKt0, he]
        · by_cases h3 : u = M.t2 e
          · subst h3
            have h0 : M'.t0 (M.oldFlag (M.t2 e)) = M.newFlag2 := by
              simp [M', Map.subdivideEdge, Map.oldFlag, (M.t2 e).2, C.hM.t2_ne e, C.hM.t2_ne_t0 e]
            rw [h0, hK'_new _ (by simp [Map.newFlag2]), hK'_old, C.hKt2, he]
          · by_cases h4 : u = M.t0 (M.t2 e)
            · subst h4
              have h0 : M'.t0 (M.oldFlag (M.t0 (M.t2 e))) = M.newFlag3 := by
                have ha : M.t0 (M.t2 e) ≠ e := C.hM.t0_t2_ne e
                have hb : M.t0 (M.t2 e) ≠ M.t0 e := fun h => C.hM.t2_ne e (C.hM.t0_injective h)
                have hd : M.t0 (M.t2 e) ≠ M.t2 e := C.hM.t0_ne (M.t2 e)
                simp [M', Map.subdivideEdge, Map.oldFlag, (M.t0 (M.t2 e)).2, ha, hb, hd]
              rw [h0, hK'_new _ (by simp [Map.newFlag3]), hK'_old, C.hKt0, C.hKt2, he]
            · rw [sub_t0_old_of_ne M e u h1 h2 h3 h4, hK'_old, hK'_old, C.hKt0]
    · have h0 : M'.t0 M.newFlag0 = M.oldFlag e := by simp [M', Map.subdivideEdge, Map.newFlag0]
      rw [h0, hK'_old, hK'_new _ (by simp [Map.newFlag0]), he]
    · have h0 : M'.t0 M.newFlag1 = M.oldFlag (M.t0 e) := by simp [M', Map.subdivideEdge, Map.newFlag1]
      rw [h0, hK'_old, hK'_new _ (by simp [Map.newFlag1]), C.hKt0, he]
    · have h0 : M'.t0 M.newFlag2 = M.oldFlag (M.t2 e) := by simp [M', Map.subdivideEdge, Map.newFlag2]
      rw [h0, hK'_old, hK'_new _ (by simp [Map.newFlag2]), C.hKt2, he]
    · have h0 : M'.t0 M.newFlag3 = M.oldFlag (M.t0 (M.t2 e)) := by simp [M', Map.subdivideEdge, Map.newFlag3]
      rw [h0, hK'_old, hK'_new _ (by simp [Map.newFlag3]), C.hKt0, C.hKt2, he]
  have hK't2 : ∀ z : Fin M'.F, K' (M'.t2 z) = K' z := by
    intro z
    rcases M.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
    · rw [sub_t2_old', hK'_old, hK'_old, C.hKt2]
    · change K' (M.extT2 M.newFlag0) = _; rw [M.extT2_new0]; simp [K', Map.newFlag0, Map.newFlag2]
    · change K' (M.extT2 M.newFlag1) = _; rw [M.extT2_new1]; simp [K', Map.newFlag1, Map.newFlag3]
    · change K' (M.extT2 M.newFlag2) = _; rw [M.extT2_new2]; simp [K', Map.newFlag0, Map.newFlag2]
    · change K' (M.extT2 M.newFlag3) = _; rw [M.extT2_new3]; simp [K', Map.newFlag1, Map.newFlag3]
  have hS'_closed : (M'.slit hM' K' hK't0 hK't2).IsClosed := by
    apply slit_isClosed_of_inl_connected
    have hold : ∀ u v : Fin M.F, Relation.EqvGen (inlStep M' K') (M.oldFlag u) (M.oldFlag v) := by
      intro u v
      refine eqvGen_map_eqvGen' M.oldFlag (fun a b hab => ?_)
        (slit_inl_connected C.hM C.K C.hKt0 C.hKt2 C.hS_closed u v)
      rcases hab with rfl | rfl | ⟨hKa, rfl⟩
      · by_cases h1 : a = e
        · subst h1
          have h0 : M'.t0 (M.oldFlag a) = M.newFlag0 := by simp [M', Map.subdivideEdge, Map.oldFlag, a.2]
          have h1' : M'.t1 M.newFlag0 = M.newFlag1 := by simp [M', Map.subdivideEdge, Map.newFlag0]
          have h2' : M'.t0 M.newFlag1 = M.oldFlag (M.t0 a) := by simp [M', Map.subdivideEdge, Map.newFlag1]
          exact Relation.EqvGen.trans _ M.newFlag0 _ (Relation.EqvGen.rel _ _ (Or.inl h0.symm))
            (Relation.EqvGen.trans _ M.newFlag1 _ (Relation.EqvGen.rel _ _ (Or.inr (Or.inl h1'.symm)))
              (Relation.EqvGen.rel _ _ (Or.inl h2'.symm)))
        · by_cases h2 : a = M.t0 e
          · subst h2; rw [C.hM.t0_t0]
            have h0 : M'.t0 (M.oldFlag (M.t0 e)) = M.newFlag1 := by
              simp [M', Map.subdivideEdge, Map.oldFlag, (M.t0 e).2, C.hM.t0_ne e]
            have h1' : M'.t1 M.newFlag1 = M.newFlag0 := by simp [M', Map.subdivideEdge, Map.newFlag1]
            have h2' : M'.t0 M.newFlag0 = M.oldFlag e := by simp [M', Map.subdivideEdge, Map.newFlag0]
            exact Relation.EqvGen.trans _ M.newFlag1 _ (Relation.EqvGen.rel _ _ (Or.inl h0.symm))
              (Relation.EqvGen.trans _ M.newFlag0 _ (Relation.EqvGen.rel _ _ (Or.inr (Or.inl h1'.symm)))
                (Relation.EqvGen.rel _ _ (Or.inl h2'.symm)))
          · by_cases h3 : a = M.t2 e
            · subst h3
              have h0 : M'.t0 (M.oldFlag (M.t2 e)) = M.newFlag2 := by
                simp [M', Map.subdivideEdge, Map.oldFlag, (M.t2 e).2, C.hM.t2_ne e, C.hM.t2_ne_t0 e]
              have h1' : M'.t1 M.newFlag2 = M.newFlag3 := by simp [M', Map.subdivideEdge, Map.newFlag2]
              have h2' : M'.t0 M.newFlag3 = M.oldFlag (M.t0 (M.t2 e)) := by simp [M', Map.subdivideEdge, Map.newFlag3]
              exact Relation.EqvGen.trans _ M.newFlag2 _ (Relation.EqvGen.rel _ _ (Or.inl h0.symm))
                (Relation.EqvGen.trans _ M.newFlag3 _ (Relation.EqvGen.rel _ _ (Or.inr (Or.inl h1'.symm)))
                  (Relation.EqvGen.rel _ _ (Or.inl h2'.symm)))
            · by_cases h4 : a = M.t0 (M.t2 e)
              · subst h4; rw [C.hM.t0_t0]
                have h0 : M'.t0 (M.oldFlag (M.t0 (M.t2 e))) = M.newFlag3 := by
                  have ha : M.t0 (M.t2 e) ≠ e := C.hM.t0_t2_ne e
                  have hb : M.t0 (M.t2 e) ≠ M.t0 e := fun h => C.hM.t2_ne e (C.hM.t0_injective h)
                  have hd : M.t0 (M.t2 e) ≠ M.t2 e := C.hM.t0_ne (M.t2 e)
                  simp [M', Map.subdivideEdge, Map.oldFlag, (M.t0 (M.t2 e)).2, ha, hb, hd]
                have h1' : M'.t1 M.newFlag3 = M.newFlag2 := by simp [M', Map.subdivideEdge, Map.newFlag3]
                have h2' : M'.t0 M.newFlag2 = M.oldFlag (M.t2 e) := by simp [M', Map.subdivideEdge, Map.newFlag2]
                exact Relation.EqvGen.trans _ M.newFlag3 _ (Relation.EqvGen.rel _ _ (Or.inl h0.symm))
                  (Relation.EqvGen.trans _ M.newFlag2 _ (Relation.EqvGen.rel _ _ (Or.inr (Or.inl h1'.symm)))
                    (Relation.EqvGen.rel _ _ (Or.inl h2'.symm)))
              · exact Relation.EqvGen.rel _ _ (Or.inl (sub_t0_old_of_ne M e a h1 h2 h3 h4).symm)
      · exact Relation.EqvGen.rel _ _ (Or.inr (Or.inl (sub_t1_old' M e a).symm))
      · exact Relation.EqvGen.rel _ _ (Or.inr (Or.inr ⟨by rw [hK'_old]; exact hKa, (sub_t2_old' M e a).symm⟩))
    have hto : ∀ z : Fin M'.F, Relation.EqvGen (inlStep M' K') z (M.oldFlag e) := by
      intro z
      rcases M.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
      · exact hold u e
      · exact Relation.EqvGen.rel _ _ (Or.inl (show M'.t0 M.newFlag0 = M.oldFlag e by simp [M', Map.subdivideEdge, Map.newFlag0]).symm)
      · exact Relation.EqvGen.trans _ (M.oldFlag (M.t0 e)) _
          (Relation.EqvGen.rel _ _ (Or.inl (show M'.t0 M.newFlag1 = M.oldFlag (M.t0 e) by simp [M', Map.subdivideEdge, Map.newFlag1]).symm)) (hold _ e)
      · exact Relation.EqvGen.trans _ (M.oldFlag (M.t2 e)) _
          (Relation.EqvGen.rel _ _ (Or.inl (show M'.t0 M.newFlag2 = M.oldFlag (M.t2 e) by simp [M', Map.subdivideEdge, Map.newFlag2]).symm)) (hold _ e)
      · exact Relation.EqvGen.trans _ (M.oldFlag (M.t0 (M.t2 e))) _
          (Relation.EqvGen.rel _ _ (Or.inl (show M'.t0 M.newFlag3 = M.oldFlag (M.t0 (M.t2 e)) by simp [M', Map.subdivideEdge, Map.newFlag3]).symm)) (hold _ e)
    intro a b
    exact Relation.EqvGen.trans _ (M.oldFlag e) _ (hto a) (hto b).symm
  have hwo_eq : ∀ x : { z : Fin M.F // C.K z = true },
      (walkOut M' hM' K' hK't2 ⟨M.oldFlag x.1, by rw [hK'_old]; exact x.2⟩).1 =
        M.oldFlag (walkOut M C.hM C.K C.hKt2 x).1 := by
    intro x
    let x' : { z : Fin M'.F // K' z = true } := ⟨M.oldFlag x.1, by rw [hK'_old]; exact x.2⟩
    have hsteps : walkOutSteps M' hM' K' x' = walkOutSteps M C.hM C.K x := by
      apply le_antisymm
      · apply Nat.find_min'
        refine ⟨walkOutSteps_pos C.hM C.K x, ?_⟩
        rw [sub_vertexStep_iter, hK'_old]; exact walkOutSteps_hit C.hM C.K x
      · apply Nat.find_min'
        refine ⟨walkOutSteps_pos hM' K' x', ?_⟩
        have h := walkOutSteps_hit hM' K' x'
        rwa [sub_vertexStep_iter, hK'_old] at h
    show M'.t1 (M'.vertexStep^[walkOutSteps M' hM' K' x' - 1] (M.oldFlag x.1)) =
      M.oldFlag (M.t1 (M.vertexStep^[walkOutSteps M C.hM C.K x - 1] x.1))
    rw [hsteps, sub_vertexStep_iter, sub_t1_old']
  let arcs' := C.arcs.map (List.map M.oldFlag)
  have hfl : arcs'.flatten = C.bCycle.map M.oldFlag := flatten_map_map M.oldFlag C.arcs
  have hcycle_K' : ∀ z ∈ arcs'.flatten, K' z = true := by
    intro z hz
    rw [hfl, List.mem_map] at hz
    obtain ⟨u, hu, rfl⟩ := hz
    rw [hK'_old]; exact C.hcycle_K u hu
  have hcycle_step' : ∀ (i : Fin arcs'.flatten.length),
      let S' := M'.slit hM' K' hK't0 hK't2
      let z := arcs'.flatten[i.1]'i.2
      let z' := arcs'.flatten[(i.1 + 1) % arcs'.flatten.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2))
      S'.faceStep (slitInr M' hM' K' hK't0 hK't2 ⟨z, hcycle_K' z (List.getElem_mem i.2)⟩) =
        slitInr M' hM' K' hK't0 hK't2 ⟨z', hcycle_K' z' (List.getElem_mem _)⟩ := by
    intro i
    have hlen : arcs'.flatten.length = C.bCycle.length := by rw [hfl, List.length_map]
    have hi : i.1 < C.bCycle.length := hlen ▸ i.2
    have hget1 : arcs'.flatten[i.1]'i.2 = M.oldFlag (C.bCycle[i.1]'hi) := by
      simp only [hfl, List.getElem_map]
    have hget2 : arcs'.flatten[(i.1 + 1) % arcs'.flatten.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)) =
        M.oldFlag (C.bCycle[(i.1 + 1) % C.bCycle.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hi))) := by
      simp only [hfl, List.getElem_map, List.length_map]
    change (M'.slit hM' K' hK't0 hK't2).t1 ((M'.slit hM' K' hK't0 hK't2).t0 _) = _
    rw [slit_t0_inr, slit_t1_inr]
    congr 1; apply Subtype.ext
    have hK_bi : C.K (C.bCycle[i.1]'hi) = true := C.hcycle_K _ (List.getElem_mem hi)
    have hne := hK_not_e _ hK_bi
    have ht0_eq : M'.t0 (arcs'.flatten[i.1]'i.2) = M.oldFlag (M.t0 (C.bCycle[i.1]'hi)) := by
      rw [hget1]; exact sub_t0_old_of_ne M e _ hne.1 hne.2.1 hne.2.2.1 hne.2.2.2
    have harg : (⟨M'.t0 (arcs'.flatten[i.1]'i.2), by rw [hK't0]; exact hcycle_K' _ (List.getElem_mem i.2)⟩ :
          { z // K' z = true }) =
        ⟨M.oldFlag (M.t0 (C.bCycle[i.1]'hi)), by rw [hK'_old, C.hKt0]; exact hK_bi⟩ :=
      Subtype.ext ht0_eq
    have hstep_val := (hwo_eq ⟨M.t0 (C.bCycle[i.1]'hi), by rw [C.hKt0]; exact hK_bi⟩).trans
      (congrArg M.oldFlag (C.walkOut_bCycle_step ⟨i.1, hi⟩))
    rw [harg]; exact hstep_val.trans hget2.symm
  have hcycle_cover' : ∀ z : Fin M'.F, K' z = true →
      (z ∈ arcs'.flatten ∧ M'.t0 z ∉ arcs'.flatten) ∨ (z ∉ arcs'.flatten ∧ M'.t0 z ∈ arcs'.flatten) := by
    intro z hz
    rcases M.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
    · rw [hK'_old] at hz
      have hne := hK_not_e u hz
      rw [sub_t0_old_of_ne M e u hne.1 hne.2.1 hne.2.2.1 hne.2.2.2, hfl]
      simp only [List.mem_map, M.oldFlag_injective.eq_iff, exists_eq_right]
      exact C.hcycle_cover u hz
    all_goals rw [hK'_new _ (by simp [Map.newFlag0, Map.newFlag1, Map.newFlag2, Map.newFlag3])] at hz; cases hz
  have hS'_chi : (M'.slit hM' K' hK't0 hK't2).eulerChar = 2 := by
    have hpos : 0 < C.bCycle.length := List.length_pos_of_ne_nil (C.bCycle_ne_nil hU)
    have hpos' : 0 < arcs'.flatten.length := by rw [hfl, List.length_map]; exact hpos
    let x0' : { z : Fin M'.F // K' z = true } := ⟨arcs'.flatten[0]'hpos', hcycle_K' _ (List.getElem_mem hpos')⟩
    have h1face : ∀ y : { z : Fin M'.F // K' z = true },
        (M'.slit hM' K' hK't0 hK't2).SameFace
          (slitInr M' hM' K' hK't0 hK't2 x0') (slitInr M' hM' K' hK't0 hK't2 y) := by
      let S' := M'.slit hM' K' hK't0 hK't2
      have hiter : ∀ (k : ℕ), S'.faceStep^[k] (slitInr M' hM' K' hK't0 hK't2 x0') =
          slitInr M' hM' K' hK't0 hK't2 ⟨arcs'.flatten[k % arcs'.flatten.length]'(Nat.mod_lt _ hpos'),
            hcycle_K' _ (List.getElem_mem _)⟩ := by
        intro k; induction k with
        | zero => simp only [Function.iterate_zero, id_eq, Nat.zero_mod]; rfl
        | succ k ih =>
          rw [Function.iterate_succ_apply', ih]
          refine (hcycle_step' ⟨k % arcs'.flatten.length, Nat.mod_lt _ hpos'⟩).trans ?_
          congr 1; apply Subtype.ext
          exact getElem_eq_of_eq _ _ (by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod])
      intro y
      rcases hcycle_cover' y.1 y.2 with ⟨hy, _⟩ | ⟨_, hty⟩
      · obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hy
        have h := S'.sameFace_faceStep_iterate (slitInr M' hM' K' hK't0 hK't2 x0') i
        rw [hiter i] at h
        have hsub : (⟨arcs'.flatten[i % arcs'.flatten.length]'(Nat.mod_lt _ hpos'),
            hcycle_K' _ (List.getElem_mem _)⟩ : { z // K' z = true }) = y :=
          Subtype.ext ((getElem_eq_of_eq _ hi (Nat.mod_eq_of_lt hi)).trans hget)
        rwa [hsub] at h
      · obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hty
        have h := S'.sameFace_faceStep_iterate (slitInr M' hM' K' hK't0 hK't2 x0') i
        rw [hiter i] at h
        have hsub : (⟨arcs'.flatten[i % arcs'.flatten.length]'(Nat.mod_lt _ hpos'),
            hcycle_K' _ (List.getElem_mem _)⟩ : { z // K' z = true }) =
            ⟨M'.t0 y.1, by rw [hK't0]; exact y.2⟩ :=
          Subtype.ext ((getElem_eq_of_eq _ hi (Nat.mod_eq_of_lt hi)).trans hget)
        rw [hsub, ← slit_t0_inr hM' K' hK't0 hK't2 y] at h
        exact h.trans (S'.sameFace_t0 _).symm
    have hchi' := slit_eulerChar hM' K' hK't0 hK't2 hS'_closed x0' h1face
    have hchiM := M.eulerChar_subdivideEdge C.hM e
    have hchi_eq := C.map_eulerChar_eq hU
    have hE_eq : kEdgeCount M' K' = kEdgeCount M C.K := by
      have h1 := card_kFlags_eq_four_mul C.hM C.K C.hKt0 C.hKt2
      have h2 := card_kFlags_eq_four_mul hM' K' hK't0 hK't2
      let f : { z : Fin M.F // C.K z = true } → { z : Fin M'.F // K' z = true } :=
        fun x => ⟨M.oldFlag x.1, by rw [hK'_old]; exact x.2⟩
      have hbij : Function.Bijective f := by
        refine ⟨fun a b h => Subtype.ext (M.oldFlag_injective (congrArg Subtype.val h)), ?_⟩
        rintro ⟨z, hz⟩
        rcases M.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
        · exact ⟨⟨u, by rwa [hK'_old] at hz⟩, rfl⟩
        all_goals rw [hK'_new _ (by simp [Map.newFlag0, Map.newFlag1, Map.newFlag2, Map.newFlag3])] at hz; cases hz
      have hcard := Nat.card_congr (Equiv.ofBijective f hbij)
      omega
    have hV_eq : kVertCount M' K' = kVertCount M C.K := by
      let g : { v : Quot M.vStep // ∃ z, Quot.mk M.vStep z = v ∧ C.K z = true } →
              { v : Quot M'.vStep // ∃ z, Quot.mk M'.vStep z = v ∧ K' z = true } := fun v =>
        ⟨Quot.mk M'.vStep (M.oldFlag v.2.choose),
          ⟨M.oldFlag v.2.choose, rfl, by rw [hK'_old]; exact v.2.choose_spec.2⟩⟩
      have hbij : Function.Bijective g := by
        refine ⟨?_, ?_⟩
        · intro a b hab
          have hsv' : M'.SameVertex (M.oldFlag a.2.choose) (M.oldFlag b.2.choose) :=
            congrArg Subtype.val hab
          have hsv := (M.sameVertex_subdivideEdge_old_iff e).mp hsv'
          exact Subtype.ext (a.2.choose_spec.1.symm.trans (hsv.trans b.2.choose_spec.1))
        · rintro ⟨v, z, rfl, hKz⟩
          rcases M.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
          · have hKu : C.K u = true := by rwa [hK'_old] at hKz
            let a : { w : Quot M.vStep // ∃ x, Quot.mk M.vStep x = w ∧ C.K x = true } :=
              ⟨Quot.mk M.vStep u, ⟨u, rfl, hKu⟩⟩
            refine ⟨a, Subtype.ext ?_⟩
            exact (M.sameVertex_subdivideEdge_old_iff e).mpr a.2.choose_spec.1
          all_goals rw [hK'_new _ (by simp [Map.newFlag0, Map.newFlag1, Map.newFlag2, Map.newFlag3])] at hKz; cases hKz
      exact (Nat.card_congr (Equiv.ofBijective g hbij)).symm
    change (M'.slit hM' K' hK't0 hK't2).eulerChar = 2
    have hchiM' : M'.eulerChar = M.eulerChar := hchiM
    have hE_eq' : (kEdgeCount M' K' : ℤ) = (kEdgeCount M C.K : ℤ) := congrArg Nat.cast hE_eq
    have hV_eq' : (kVertCount M' K' : ℤ) = (kVertCount M C.K : ℤ) := congrArg Nat.cast hV_eq
    omega
  let C' : CutData M' U :=
    { hM := hM'
      K := K'
      hKt0 := hK't0
      hKt2 := hK't2
      hS_closed := hS'_closed
      hS_chi := hS'_chi
      arcs := arcs'
      harcs_len := by simp [arcs', C.harcs_len]
      harcs_ne := fun A hA => by
        simp only [arcs', List.mem_map] at hA
        obtain ⟨B, hB, rfl⟩ := hA
        exact fun h => C.harcs_ne B hB (List.map_eq_nil_iff.mp h)
      hcycle_K := hcycle_K'
      hcycle_nd := by rw [hfl]; exact C.hcycle_nd.map M.oldFlag_injective
      hcycle_step := hcycle_step'
      hcycle_cover := hcycle_cover'
      hpair := fun i j hlt hlab => by
        have hp := C.hpair i j hlt hlab
        have hAi : arcs'[i.1]'(by simp [arcs', C.harcs_len]) =
            (C.arcs[i.1]'(C.harcs_len.symm ▸ i.2)).map M.oldFlag := by simp [arcs']
        have hAj : arcs'[j.1]'(by simp [arcs', C.harcs_len]) =
            (C.arcs[j.1]'(C.harcs_len.symm ▸ j.2)).map M.oldFlag := by simp [arcs']
        constructor
        · intro hs
          rw [hAi, hAj, hp.1 hs, List.map_map, List.map_map]
          congr 1; funext u; exact (sub_t2_old' M e u).symm
        · intro hs
          rw [hAi, hAj, hp.2 hs, List.map_reverse, List.map_map, List.map_map]
          congr 1
          apply List.map_congr_left
          intro u hu
          have hKu : C.K u = true := C.hcycle_K u (List.mem_flatten.mpr ⟨_, List.getElem_mem _, hu⟩)
          have hK2 : C.K (M.t2 u) = true := by rw [C.hKt2]; exact hKu
          have hne := hK_not_e (M.t2 u) hK2
          simp only [Function.comp_apply]
          rw [sub_t2_old', sub_t0_old_of_ne M e (M.t2 u) hne.1 hne.2.1 hne.2.2.1 hne.2.2.2] }
  let c0 := c (slitInl M C.hM C.K C.hKt0 C.hKt2 e)
  have hc_t0e : c (slitInl M C.hM C.K C.hKt0 C.hKt2 (M.t0 e)) = !c0 := by
    have h := (hc (slitInl M C.hM C.K C.hKt0 C.hKt2 e)).1
    rw [slit_t0_inl] at h
    cases h1 : c (slitInl M C.hM C.K C.hKt0 C.hKt2 (M.t0 e)) <;> cases h2 : c0 <;> simp_all [c0]
  have hc_t2e : c (slitInl M C.hM C.K C.hKt0 C.hKt2 (M.t2 e)) = !c0 := by
    have h := (hc (slitInl M C.hM C.K C.hKt0 C.hKt2 e)).2.2
    rw [slit_t2_inl_neg C.hM C.K C.hKt0 C.hKt2 he] at h
    cases h1 : c (slitInl M C.hM C.K C.hKt0 C.hKt2 (M.t2 e)) <;> cases h2 : c0 <;> simp_all [c0]
  have hc_t02e : c (slitInl M C.hM C.K C.hKt0 C.hKt2 (M.t0 (M.t2 e))) = c0 := by
    have h := (hc (slitInl M C.hM C.K C.hKt0 C.hKt2 (M.t2 e))).1
    rw [slit_t0_inl, hc_t2e] at h
    cases h1 : c (slitInl M C.hM C.K C.hKt0 C.hKt2 (M.t0 (M.t2 e))) <;> cases h2 : c0 <;> simp_all [c0]
  let c' : Fin C'.slitMap.F → Bool := fun z =>
    match slitEquiv M' K' z with
    | Sum.inl w =>
      if h : w.1 < M.F then c (slitInl M C.hM C.K C.hKt0 C.hKt2 ⟨w.1, h⟩)
      else if w.1 = M.F then !c0
      else if w.1 = M.F + 1 then c0
      else if w.1 = M.F + 2 then c0
      else !c0
    | Sum.inr w =>
      if h : w.1.1 < M.F then c (slitInr M C.hM C.K C.hKt0 C.hKt2 ⟨⟨w.1.1, h⟩, by
        have hw := w.2; simpa [K', h] using hw⟩)
      else false
  have hc'_inl_old : ∀ u : Fin M.F, c' (slitInl M' C'.hM C'.K C'.hKt0 C'.hKt2 (M.oldFlag u)) =
      c (slitInl M C.hM C.K C.hKt0 C.hKt2 u) := fun u => by
    change c' (slitInl M' hM' K' hK't0 hK't2 (M.oldFlag u)) = _
    simp [c', slitInl, Map.oldFlag, u.2]
  have hc'_inr_old : ∀ (u : Fin M.F) (hu : C.K u = true),
      c' (slitInr M' C'.hM C'.K C'.hKt0 C'.hKt2 ⟨M.oldFlag u, by change K' (M.oldFlag u) = true; rw [hK'_old]; exact hu⟩) =
      c (slitInr M C.hM C.K C.hKt0 C.hKt2 ⟨u, hu⟩) := fun u hu => by
    change c' (slitInr M' hM' K' hK't0 hK't2 ⟨M.oldFlag u, _⟩) = _
    simp [c', slitInr, Map.oldFlag, u.2]
  have hc'_new0 : c' (slitInl M' C'.hM C'.K C'.hKt0 C'.hKt2 M.newFlag0) = !c0 := by
    change c' (slitInl M' hM' K' hK't0 hK't2 M.newFlag0) = _; simp [c', slitInl, Map.newFlag0]
  have hc'_new1 : c' (slitInl M' C'.hM C'.K C'.hKt0 C'.hKt2 M.newFlag1) = c0 := by
    change c' (slitInl M' hM' K' hK't0 hK't2 M.newFlag1) = _; simp [c', slitInl, Map.newFlag1]
  have hc'_new2 : c' (slitInl M' C'.hM C'.K C'.hKt0 C'.hKt2 M.newFlag2) = c0 := by
    change c' (slitInl M' hM' K' hK't0 hK't2 M.newFlag2) = _; simp [c', slitInl, Map.newFlag2]
  have hc'_new3 : c' (slitInl M' C'.hM C'.K C'.hKt0 C'.hKt2 M.newFlag3) = !c0 := by
    change c' (slitInl M' hM' K' hK't0 hK't2 M.newFlag3) = _; simp [c', slitInl, Map.newFlag3]
  have hc' : IsColoring C'.slitMap c' := by
    intro z
    rcases slit_cases hM' K' hK't0 hK't2 z with ⟨w, rfl⟩ | ⟨⟨w, hw⟩, rfl⟩
    · refine ⟨?_, ?_, ?_⟩
      · rw [slit_t0_inl]
        rcases M.cases_add4 w with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
        · by_cases h1 : u = e
          · subst h1
            rw [show M'.t0 (M.oldFlag u) = M.newFlag0 by simp [M', Map.subdivideEdge, Map.oldFlag, u.2],
                hc'_new0, hc'_inl_old]; simp [c0]
          · by_cases h2 : u = M.t0 e
            · subst h2
              rw [show M'.t0 (M.oldFlag (M.t0 e)) = M.newFlag1 by
                    simp [M', Map.subdivideEdge, Map.oldFlag, (M.t0 e).2, C.hM.t0_ne e],
                  hc'_new1, hc'_inl_old, hc_t0e]; simp
            · by_cases h3 : u = M.t2 e
              · subst h3
                rw [show M'.t0 (M.oldFlag (M.t2 e)) = M.newFlag2 by
                      simp [M', Map.subdivideEdge, Map.oldFlag, (M.t2 e).2, C.hM.t2_ne e, C.hM.t2_ne_t0 e],
                    hc'_new2, hc'_inl_old, hc_t2e]; simp
              · by_cases h4 : u = M.t0 (M.t2 e)
                · subst h4
                  have h0 : M'.t0 (M.oldFlag (M.t0 (M.t2 e))) = M.newFlag3 := by
                    have ha : M.t0 (M.t2 e) ≠ e := C.hM.t0_t2_ne e
                    have hb : M.t0 (M.t2 e) ≠ M.t0 e := fun h => C.hM.t2_ne e (C.hM.t0_injective h)
                    have hd : M.t0 (M.t2 e) ≠ M.t2 e := C.hM.t0_ne (M.t2 e)
                    simp [M', Map.subdivideEdge, Map.oldFlag, (M.t0 (M.t2 e)).2, ha, hb, hd]
                  rw [h0, hc'_new3, hc'_inl_old, hc_t02e]; simp
                · rw [sub_t0_old_of_ne M e u h1 h2 h3 h4, hc'_inl_old, hc'_inl_old]
                  have h := (hc (slitInl M C.hM C.K C.hKt0 C.hKt2 u)).1
                  rwa [slit_t0_inl] at h
        · rw [show M'.t0 M.newFlag0 = M.oldFlag e by simp [M', Map.subdivideEdge, Map.newFlag0],
              hc'_inl_old, hc'_new0]; simp [c0]
        · rw [show M'.t0 M.newFlag1 = M.oldFlag (M.t0 e) by simp [M', Map.subdivideEdge, Map.newFlag1],
              hc'_inl_old, hc'_new1, hc_t0e]; simp
        · rw [show M'.t0 M.newFlag2 = M.oldFlag (M.t2 e) by simp [M', Map.subdivideEdge, Map.newFlag2],
              hc'_inl_old, hc'_new2, hc_t2e]; simp
        · rw [show M'.t0 M.newFlag3 = M.oldFlag (M.t0 (M.t2 e)) by simp [M', Map.subdivideEdge, Map.newFlag3],
              hc'_inl_old, hc'_new3, hc_t02e]; simp
      · rw [slit_t1_inl]
        rcases M.cases_add4 w with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
        · rw [sub_t1_old', hc'_inl_old, hc'_inl_old]
          have h := (hc (slitInl M C.hM C.K C.hKt0 C.hKt2 u)).2.1
          rwa [slit_t1_inl] at h
        · rw [show M'.t1 M.newFlag0 = M.newFlag1 by simp [M', Map.subdivideEdge, Map.newFlag0],
              hc'_new1, hc'_new0]; simp
        · rw [show M'.t1 M.newFlag1 = M.newFlag0 by simp [M', Map.subdivideEdge, Map.newFlag1],
              hc'_new0, hc'_new1]; simp
        · rw [show M'.t1 M.newFlag2 = M.newFlag3 by simp [M', Map.subdivideEdge, Map.newFlag2],
              hc'_new3, hc'_new2]; simp
        · rw [show M'.t1 M.newFlag3 = M.newFlag2 by simp [M', Map.subdivideEdge, Map.newFlag3],
              hc'_new2, hc'_new3]; simp
      · rcases M.cases_add4 w with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
        · cases hKu : C.K u
          · have hKu' : K' (M.oldFlag u) = false := by rw [hK'_old]; exact hKu
            rw [slit_t2_inl_neg hM' K' hK't0 hK't2 hKu', sub_t2_old', hc'_inl_old, hc'_inl_old]
            have h := (hc (slitInl M C.hM C.K C.hKt0 C.hKt2 u)).2.2
            rwa [slit_t2_inl_neg C.hM C.K C.hKt0 C.hKt2 hKu] at h
          · have hKu' : K' (M.oldFlag u) = true := by rw [hK'_old]; exact hKu
            rw [slit_t2_inl_pos hM' K' hK't0 hK't2 hKu', hc'_inr_old u hKu, hc'_inl_old]
            have h := (hc (slitInl M C.hM C.K C.hKt0 C.hKt2 u)).2.2
            rwa [slit_t2_inl_pos C.hM C.K C.hKt0 C.hKt2 hKu] at h
        · rw [slit_t2_inl_neg hM' K' hK't0 hK't2 (hK'_new _ (by simp [Map.newFlag0])),
              show M'.t2 M.newFlag0 = M.newFlag2 from M.extT2_new0, hc'_new2, hc'_new0]; simp
        · rw [slit_t2_inl_neg hM' K' hK't0 hK't2 (hK'_new _ (by simp [Map.newFlag1])),
              show M'.t2 M.newFlag1 = M.newFlag3 from M.extT2_new1, hc'_new3, hc'_new1]; simp
        · rw [slit_t2_inl_neg hM' K' hK't0 hK't2 (hK'_new _ (by simp [Map.newFlag2])),
              show M'.t2 M.newFlag2 = M.newFlag0 from M.extT2_new2, hc'_new0, hc'_new2]; simp
        · rw [slit_t2_inl_neg hM' K' hK't0 hK't2 (hK'_new _ (by simp [Map.newFlag3])),
              show M'.t2 M.newFlag3 = M.newFlag1 from M.extT2_new3, hc'_new1, hc'_new3]; simp
    · rcases M.cases_add4 w with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
      · have hKu : C.K u = true := by rwa [hK'_old] at hw
        have hne := hK_not_e u hKu
        refine ⟨?_, ?_, ?_⟩
        · rw [slit_t0_inr]
          have hsub : (⟨M'.t0 (M.oldFlag u), by rw [hK't0]; exact hw⟩ : { z // K' z = true }) =
              ⟨M.oldFlag (M.t0 u), by rw [hK'_old, C.hKt0]; exact hKu⟩ :=
            Subtype.ext (sub_t0_old_of_ne M e u hne.1 hne.2.1 hne.2.2.1 hne.2.2.2)
          rw [hsub, hc'_inr_old _ (by rw [C.hKt0]; exact hKu), hc'_inr_old u hKu]
          have h := (hc (slitInr M C.hM C.K C.hKt0 C.hKt2 ⟨u, hKu⟩)).1
          rwa [slit_t0_inr] at h
        · rw [slit_t1_inr]
          have hsub : walkOut M' hM' K' hK't2 ⟨M.oldFlag u, hw⟩ =
              ⟨M.oldFlag (walkOut M C.hM C.K C.hKt2 ⟨u, hKu⟩).1,
                by rw [hK'_old]; exact (walkOut M C.hM C.K C.hKt2 ⟨u, hKu⟩).2⟩ :=
            Subtype.ext (hwo_eq ⟨u, hKu⟩)
          rw [hsub, hc'_inr_old _ (walkOut M C.hM C.K C.hKt2 ⟨u, hKu⟩).2, hc'_inr_old u hKu]
          have h := (hc (slitInr M C.hM C.K C.hKt0 C.hKt2 ⟨u, hKu⟩)).2.1
          rwa [slit_t1_inr] at h
        · rw [slit_t2_inr, hc'_inl_old, hc'_inr_old u hKu]
          have h := (hc (slitInr M C.hM C.K C.hKt0 C.hKt2 ⟨u, hKu⟩)).2.2
          rwa [slit_t2_inr] at h
      all_goals rw [hK'_new _ (by simp [Map.newFlag0, Map.newFlag1, Map.newFlag2, Map.newFlag3])] at hw; cases hw
  exact ⟨C', c', hc', hK'_old, hK'_new, rfl, hc'_inl_old, hc'_new1, hc'_new2⟩

/-! ## 2. Shortest (distinct-face) dual path of non-`K` edges -/

/-- A dual path of non-`K` edges from `u` to `v` in `M`. -/
private def IsDualPath {M : Map} {U : List PLetter} (C : CutData M U)
    (c : Fin C.slitMap.F → Bool) (u v : Fin M.F) : List (Fin M.F) → Prop
  | [] => M.SameFace u v
  | e :: rest =>
      C.K e = false ∧ c (slitInl M C.hM C.K C.hKt0 C.hKt2 e) = true ∧
      M.SameFace u e ∧ IsDualPath C c (M.t2 e) v rest

/-- The list of faces visited by a dual path starting at `u`. -/
private def dualPathFaces (M : Map) (u : Fin M.F) (es : List (Fin M.F)) : List (Quot M.fStep) :=
  Quot.mk M.fStep u :: es.map (fun e => Quot.mk M.fStep (M.t2 e))

private lemma exists_dualPath {M : Map} {U : List PLetter} (C : CutData M U)
    {c : Fin C.slitMap.F → Bool} (hc : IsColoring C.slitMap c) (u v : Fin M.F) :
    ∃ es : List (Fin M.F), IsDualPath C c u v es := by
  have hconn := slit_inl_connected C.hM C.K C.hKt0 C.hKt2 C.hS_closed u v
  have htrans : ∀ x y z es₁ es₂, IsDualPath C c x y es₁ → IsDualPath C c y z es₂ →
      IsDualPath C c x z (es₁ ++ es₂) := by
    intro x y z es₁ es₂ h1 h2
    induction es₁ generalizing x with
    | nil =>
      cases es₂ with
      | nil => exact h1.trans h2
      | cons e r => exact ⟨h2.1, h2.2.1, h1.trans h2.2.2.1, h2.2.2.2⟩
    | cons e r ih =>
      exact ⟨h1.1, h1.2.1, h1.2.2.1, ih (M.t2 e) h1.2.2.2⟩
  have hsymm : ∀ x y es, IsDualPath C c x y es → ∃ es', IsDualPath C c y x es' := by
    intro x y es h
    induction es generalizing x with
    | nil => exact ⟨[], h.symm⟩
    | cons e r ih =>
      obtain ⟨r', hr'⟩ := ih (M.t2 e) h.2.2.2
      have hK2 : C.K (M.t2 e) = false := by rw [C.hKt2]; exact h.1
      have hc2 : c (slitInl M C.hM C.K C.hKt0 C.hKt2 (M.t2 e)) = false := by
        have h1 := (hc (slitInl M C.hM C.K C.hKt0 C.hKt2 e)).2.2
        rw [slit_t2_inl_neg C.hM C.K C.hKt0 C.hKt2 h.1, h.2.1] at h1
        cases h2 : c (slitInl M C.hM C.K C.hKt0 C.hKt2 (M.t2 e)) <;> simp_all
      let e' := M.t0 (M.t2 e)
      have hKe' : C.K e' = false := by rw [C.hKt0]; exact hK2
      have hce' : c (slitInl M C.hM C.K C.hKt0 C.hKt2 e') = true := by
        have h1 := (hc (slitInl M C.hM C.K C.hKt0 C.hKt2 (M.t2 e))).1
        rw [slit_t0_inl, hc2] at h1
        cases h2 : c (slitInl M C.hM C.K C.hKt0 C.hKt2 e') <;> simp_all [e']
      have hstep1 : IsDualPath C c (M.t2 e) x [e'] := by
        refine ⟨hKe', hce', M.sameFace_t0 (M.t2 e), ?_⟩
        have hsf : M.SameFace (M.t2 e') e := by
          show M.SameFace (M.t2 (M.t0 (M.t2 e))) e
          rw [C.hM.t0_t2, C.hM.t2_t2]; exact (M.sameFace_t0 e).symm
        exact hsf.trans h.2.2.1.symm
      exact ⟨r' ++ [e'], htrans _ _ _ _ _ hr' hstep1⟩
  induction hconn with
  | refl x => exact ⟨[], M.sameFace_refl x⟩
  | symm _ _ _ ih => obtain ⟨es, hes⟩ := ih; exact hsymm _ _ es hes
  | trans _ _ _ _ _ ih1 ih2 =>
    obtain ⟨es₁, h1⟩ := ih1; obtain ⟨es₂, h2⟩ := ih2
    exact ⟨es₁ ++ es₂, htrans _ _ _ _ _ h1 h2⟩
  | rel x y hxy =>
    unfold inlStep at hxy
    rcases hxy with rfl | rfl | ⟨hKx, rfl⟩
    · exact ⟨[], M.sameFace_t0 x⟩
    · exact ⟨[], M.sameFace_t1 x⟩
    · by_cases hcx : c (slitInl M C.hM C.K C.hKt0 C.hKt2 x) = true
      · exact ⟨[x], hKx, hcx, M.sameFace_refl x, M.sameFace_refl (M.t2 x)⟩
      · have hcx' : c (slitInl M C.hM C.K C.hKt0 C.hKt2 (M.t0 x)) = true := by
          have h1 := (hc (slitInl M C.hM C.K C.hKt0 C.hKt2 x)).1
          rw [slit_t0_inl] at h1
          cases h2 : c (slitInl M C.hM C.K C.hKt0 C.hKt2 x) <;>
            cases h3 : c (slitInl M C.hM C.K C.hKt0 C.hKt2 (M.t0 x)) <;> simp_all
        refine ⟨[M.t0 x], by rw [C.hKt0]; exact hKx, hcx', M.sameFace_t0 x, ?_⟩
        rw [← C.hM.t0_t2]; exact (M.sameFace_t0 (M.t2 x)).symm

private lemma isDualPath_drop {M : Map} {U : List PLetter} (C : CutData M U)
    (c : Fin C.slitMap.F → Bool) {u v : Fin M.F} {es : List (Fin M.F)}
    (h : IsDualPath C c u v es) (k : ℕ) (hk : k < es.length) :
    IsDualPath C c (M.t2 (es[k]'hk)) v (es.drop (k + 1)) := by
  induction es generalizing u k with
  | nil => simp at hk
  | cons e r ih =>
    cases k with
    | zero => simpa using h.2.2.2
    | succ k' => exact ih h.2.2.2 k' (by simpa using hk)

private lemma isDualPath_replace_head {M : Map} {U : List PLetter} (C : CutData M U)
    (c : Fin C.slitMap.F → Bool) {u u' v : Fin M.F} {es : List (Fin M.F)}
    (hsf : M.SameFace u' u) (h : IsDualPath C c u v es) :
    IsDualPath C c u' v es := by
  cases es with
  | nil => exact hsf.trans h
  | cons e r => exact ⟨h.1, h.2.1, hsf.trans h.2.2.1, h.2.2.2⟩

private lemma isDualPath_take_append {M : Map} {U : List PLetter} (C : CutData M U)
    (c : Fin C.slitMap.F → Bool) {u v w : Fin M.F} {es₁ es₂ : List (Fin M.F)}
    (h1 : IsDualPath C c u v es₁) (h2 : IsDualPath C c v w es₂) :
    IsDualPath C c u w (es₁ ++ es₂) := by
  induction es₁ generalizing u with
  | nil => exact isDualPath_replace_head C c h1 h2
  | cons e r ih => exact ⟨h1.1, h1.2.1, h1.2.2.1, ih h1.2.2.2⟩

private lemma isDualPath_take {M : Map} {U : List PLetter} (C : CutData M U)
    (c : Fin C.slitMap.F → Bool) {u v : Fin M.F} {es : List (Fin M.F)}
    (h : IsDualPath C c u v es) (k : ℕ) (hk : k < es.length) :
    IsDualPath C c u (M.t2 (es[k]'hk)) (es.take (k + 1)) := by
  induction es generalizing u k with
  | nil => simp at hk
  | cons e r ih =>
    cases k with
    | zero => exact ⟨h.1, h.2.1, h.2.2.1, M.sameFace_refl (M.t2 e)⟩
    | succ k' => exact ⟨h.1, h.2.1, h.2.2.1, ih h.2.2.2 k' (by simpa using hk)⟩

/-- Every pair of flags `u, v` is joined by a simple (distinct-face) dual path of non-`K` edges. -/
private lemma exists_simple_dualPath {M : Map} {U : List PLetter} (C : CutData M U)
    {c : Fin C.slitMap.F → Bool} (hc : IsColoring C.slitMap c) (u v : Fin M.F) :
    ∃ es : List (Fin M.F), IsDualPath C c u v es ∧ (dualPathFaces M u es).Nodup := by
  classical
  have hex : ∃ n : ℕ, ∃ es : List (Fin M.F), es.length = n ∧ IsDualPath C c u v es := by
    obtain ⟨es, hes⟩ := exists_dualPath C hc u v
    exact ⟨es.length, es, rfl, hes⟩
  let n0 := Nat.find hex
  obtain ⟨es, hlen, hes⟩ := Nat.find_spec hex
  refine ⟨es, hes, ?_⟩
  by_contra hnot
  have hdup : ∃ i j : Fin (dualPathFaces M u es).length, i < j ∧
      (dualPathFaces M u es)[i.1]'i.2 = (dualPathFaces M u es)[j.1]'j.2 := by
    by_contra hno
    apply hnot
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hno ⟨i, j, hlt, hij⟩
    · exact hno ⟨j, i, hgt, hij.symm⟩
  obtain ⟨i, j, hlt, hij⟩ := hdup
  have hfl_len : (dualPathFaces M u es).length = es.length + 1 := by simp [dualPathFaces]
  have hj_lt : j.1 - 1 < es.length := by
    have : i.1 < j.1 := hlt; have : j.1 < es.length + 1 := hfl_len ▸ j.2; omega
  have hgj : (dualPathFaces M u es)[j.1]'j.2 = Quot.mk M.fStep (M.t2 (es[j.1 - 1]'hj_lt)) := by
    have hjpos : 0 < j.1 := by have : i.1 < j.1 := hlt; omega
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : j.1 ≠ 0) with ⟨j', hj'⟩
    have h1 := getElem_eq_of_eq (l := dualPathFaces M u es) j.2 (by rw [← hj']; exact j.2) hj'
    rw [h1]
    simp only [dualPathFaces, List.getElem_cons_succ, List.getElem_map]
    congr 2; exact getElem_eq_of_eq _ _ (by omega)
  cases hi0 : i.1 with
  | zero =>
    have hgi : (dualPathFaces M u es)[i.1]'i.2 = Quot.mk M.fStep u := by
      simp [dualPathFaces, hi0]
    have hsf : M.SameFace u (M.t2 (es[j.1 - 1]'hj_lt)) := hgi.symm.trans (hij.trans hgj)
    have hshort := isDualPath_replace_head C c hsf (isDualPath_drop C c hes (j.1 - 1) hj_lt)
    have hlt_len : (es.drop (j.1 - 1 + 1)).length < n0 := by simp [hlen]; omega
    exact Nat.find_min hex hlt_len ⟨es.drop (j.1 - 1 + 1), rfl, hshort⟩
  | succ i' =>
    have hi_lt : i' < es.length := by have : i.1 < j.1 := hlt; omega
    have hgi : (dualPathFaces M u es)[i.1]'i.2 = Quot.mk M.fStep (M.t2 (es[i']'hi_lt)) := by
      simp [dualPathFaces, hi0]
    have hsf : M.SameFace (M.t2 (es[i']'hi_lt)) (M.t2 (es[j.1 - 1]'hj_lt)) :=
      hgi.symm.trans (hij.trans hgj)
    have hp1 := isDualPath_take C c hes i' hi_lt
    have hp2 := isDualPath_replace_head C c hsf (isDualPath_drop C c hes (j.1 - 1) hj_lt)
    let es' := es.take (i' + 1) ++ es.drop (j.1 - 1 + 1)
    have hshort := isDualPath_take_append C c hp1 hp2
    have hlt_len : es'.length < n0 := by
      have : i.1 < j.1 := hlt
      simp only [es', List.length_append, List.length_take, List.length_drop]
      omega
    exact Nat.find_min hex hlt_len ⟨es', rfl, hshort⟩

/-! ## 3. Subdividing along a simple dual path -/

/-- Output of subdividing a cut-graph along a simple dual path `es` from `u₀` to `v₀`. -/
private structure SubdivPathResult {M : Map} {U : List PLetter} (C : CutData M U)
    (c : Fin C.slitMap.F → Bool) (u₀ v₀ : Fin M.F) (es : List (Fin M.F)) where
  M₁ : Map
  C₁ : CutData M₁ U
  c₁ : Fin C₁.slitMap.F → Bool
  hc₁ : IsColoring C₁.slitMap c₁
  hminor : (graphOfMap M).HasMinor (graphOfMap M₁)
  heuler : M₁.eulerChar = M.eulerChar
  hori : M₁.IsOrientable ↔ M.IsOrientable
  emb : Fin M.F → Fin M₁.F
  hemb_inj : Function.Injective emb
  hemb_t1 : ∀ u, M₁.t1 (emb u) = emb (M.t1 u)
  hemb_t2 : ∀ u, M₁.t2 (emb u) = emb (M.t2 u)
  hemb_K : ∀ u, C₁.K (emb u) = C.K u
  hemb_sf : ∀ u v, M₁.SameFace (emb u) (emb v) ↔ M.SameFace u v
  hemb_sv : ∀ u v, M₁.SameVertex (emb u) (emb v) ↔ M.SameVertex u v
  hemb_sv_closed : ∀ u z, M₁.SameVertex z (emb u) → ∃ w, z = emb w
  hemb_col : ∀ u, c₁ (slitInl M₁ C₁.hM C₁.K C₁.hKt0 C₁.hKt2 (emb u)) =
    c (slitInl M C.hM C.K C.hKt0 C.hKt2 u)
  harcs : C₁.arcs = C.arcs.map (List.map emb)
  pairs : List (Fin M₁.F × Fin M₁.F)
  hplen : pairs.length = es.length + 1
  hp0 : (pairs[0]'(by rw [hplen]; omega)).1 = emb u₀
  hplast : (pairs[es.length]'(by rw [hplen]; omega)).2 = emb v₀
  hpair_valid : ∀ t (ht : t < pairs.length),
    M₁.SameFaceOrbit (pairs[t]'ht).1 (pairs[t]'ht).2 ∧ (pairs[t]'ht).1 ≠ (pairs[t]'ht).2
  hpair_face : ∀ t (ht : t < pairs.length),
    M₁.SameFace (pairs[t]'ht).1
      (emb (if h0 : t = 0 then u₀ else M.t2 (es[t - 1]'(by omega))))
  hpair_nd : (pairs.map (fun p => Quot.mk M₁.fStep p.1)).Nodup
  hmid : ∀ t (ht : t + 1 < pairs.length),
    let β := (pairs[t]'(by omega)).2
    let α := (pairs[t + 1]'ht).1
    C₁.K β = false ∧ C₁.K (M₁.t1 β) = false ∧ C₁.K α = false ∧ C₁.K (M₁.t1 α) = false ∧
    M₁.t2 (M₁.t1 β) = α ∧ M₁.t2 β = M₁.t1 α ∧
    (∀ z : Fin M₁.F, M₁.SameVertex z β ↔ z = β ∨ z = M₁.t1 β ∨ z = α ∨ z = M₁.t1 α)

/-- Fold `cutData_subdivideNonK` over a simple dual path `es` from `u₀` to `v₀`. -/
private lemma subdivide_along_path {U : List PLetter} (hU : U ≠ [])
    {M : Map} (C : CutData M U) {c : Fin C.slitMap.F → Bool} (hc : IsColoring C.slitMap c)
    {u₀ v₀ : Fin M.F} (huv_ne : u₀ ≠ v₀)
    (hcu : c (slitInl M C.hM C.K C.hKt0 C.hKt2 u₀) = true)
    (hcv : c (slitInl M C.hM C.K C.hKt0 C.hKt2 v₀) = true)
    (es : List (Fin M.F)) (hes : IsDualPath C c u₀ v₀ es)
    (hnd : (dualPathFaces M u₀ es).Nodup) :
    Nonempty (SubdivPathResult C c u₀ v₀ es) := by
  suffices h : ∀ (n : ℕ) {M : Map} (C : CutData M U) {c : Fin C.slitMap.F → Bool}
      (hc : IsColoring C.slitMap c) {u₀ v₀ : Fin M.F}, u₀ ≠ v₀ →
      c (slitInl M C.hM C.K C.hKt0 C.hKt2 u₀) = true →
      c (slitInl M C.hM C.K C.hKt0 C.hKt2 v₀) = true →
      ∀ (es : List (Fin M.F)), es.length = n → IsDualPath C c u₀ v₀ es →
      (dualPathFaces M u₀ es).Nodup → Nonempty (SubdivPathResult C c u₀ v₀ es) by
    exact h es.length C hc huv_ne hcu hcv es rfl hes hnd
  intro n
  induction n with
  | zero =>
    intro M C c hc u₀ v₀ huv_ne hcu hcv es hlen hes hnd
    have hnil : es = [] := List.eq_nil_of_length_eq_zero hlen
    subst hnil
    have horb : M.SameFaceOrbit u₀ v₀ :=
      sameFaceOrbit_of_sameFace_coloring C hc hes (hcu.trans hcv.symm)
    refine ⟨{
      M₁ := M, C₁ := C, c₁ := c, hc₁ := hc
      hminor := Graph.HasMinor.refl (graphOfMap_isValid M), heuler := rfl, hori := Iff.rfl
      emb := id, hemb_inj := Function.injective_id
      hemb_t1 := fun _ => rfl, hemb_t2 := fun _ => rfl, hemb_K := fun _ => rfl
      hemb_sf := fun _ _ => Iff.rfl, hemb_sv := fun _ _ => Iff.rfl
      hemb_sv_closed := fun _ z _ => ⟨z, rfl⟩
      hemb_col := fun _ => rfl
      harcs := by simp
      pairs := [(u₀, v₀)], hplen := rfl, hp0 := rfl, hplast := rfl
      hpair_valid := fun t ht => by
        have ht0 : t = 0 := by simpa using ht
        subst ht0; exact ⟨horb, huv_ne⟩
      hpair_face := fun t ht => by
        have ht0 : t = 0 := by simpa using ht
        subst ht0; exact M.sameFace_refl u₀
      hpair_nd := by simp
      hmid := fun t ht => by simp at ht }⟩
  | succ n ih =>
    intro M C c hc u₀ v₀ huv_ne hcu hcv es hlen hes hnd
    rcases List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (by omega : 0 < es.length)) with ⟨e, rest, rfl⟩
    have hrest_len : rest.length = n := by simpa using hlen
    rcases hes with ⟨hKe, hce, hsf_ue, hrest⟩
    obtain ⟨C', c', hc', hK'_old, hK'_new, harcs', hc'_old, hc'_new1, hc'_new2⟩ :=
      cutData_subdivideNonK C hU hc e hKe
    let M' := M.subdivideEdge e
    have hrest_lift : ∀ (x y : Fin M.F) (l : List (Fin M.F)),
        IsDualPath C c x y l → IsDualPath C' c' (M.oldFlag x) (M.oldFlag y) (l.map M.oldFlag) := by
      intro x y l hl
      induction l generalizing x with
      | nil => exact (M.sameFace_subdivideEdge_old_iff C.hM e).mpr hl
      | cons a rs ihl =>
        refine ⟨by rw [hK'_old]; exact hl.1, by rw [hc'_old]; exact hl.2.1,
          (M.sameFace_subdivideEdge_old_iff C.hM e).mpr hl.2.2.1, ?_⟩
        have h := ihl (M.t2 a) hl.2.2.2
        rwa [← sub_t2_old' M e a] at h
    have hsf_new2 : M'.SameFace M.newFlag2 (M.oldFlag (M.t2 e)) := by
      have h0 : M'.t0 M.newFlag2 = M.oldFlag (M.t2 e) := by simp [M', Map.subdivideEdge, Map.newFlag2]
      rw [← h0]; exact M'.sameFace_t0 M.newFlag2
    have hsf_new1 : M'.SameFace (M.oldFlag u₀) M.newFlag1 := by
      have h1 : M'.SameFace (M.oldFlag u₀) (M.oldFlag e) :=
        (M.sameFace_subdivideEdge_old_iff C.hM e).mpr hsf_ue
      have h2 : M'.SameFace (M.oldFlag e) M.newFlag0 := by
        have h0 : M'.t0 (M.oldFlag e) = M.newFlag0 := by simp [M', Map.subdivideEdge, Map.oldFlag, e.2]
        rw [← h0]; exact M'.sameFace_t0 _
      have h3 : M'.SameFace M.newFlag0 M.newFlag1 := by
        have h0 : M'.t1 M.newFlag0 = M.newFlag1 := by simp [M', Map.subdivideEdge, Map.newFlag0]
        rw [← h0]; exact M'.sameFace_t1 _
      exact h1.trans (h2.trans h3)
    have hdp' : IsDualPath C' c' M.newFlag2 (M.oldFlag v₀) (rest.map M.oldFlag) :=
      isDualPath_replace_head C' c' hsf_new2 (hrest_lift (M.t2 e) v₀ rest hrest)
    have hnd_tail : (dualPathFaces M (M.t2 e) rest).Nodup := (List.nodup_cons.mp hnd).2
    have hnot_u0 : Quot.mk M.fStep u₀ ∉ (dualPathFaces M (M.t2 e) rest) := (List.nodup_cons.mp hnd).1
    have hnd' : (dualPathFaces M' M.newFlag2 (rest.map M.oldFlag)).Nodup := by
      have heq : dualPathFaces M' M.newFlag2 (rest.map M.oldFlag) =
          (dualPathFaces M (M.t2 e) rest).map
            (Quot.lift (fun a => Quot.mk M'.fStep (M.oldFlag a)) (fun a b hab =>
              (M.sameFace_subdivideEdge_old_iff C.hM e).mpr (Quot.sound hab))) := by
        simp only [dualPathFaces, List.map_cons, List.map_map, Function.comp_def]
        refine congrArg₂ List.cons hsf_new2 (List.map_congr_left fun a _ => ?_)
        rw [sub_t2_old']
      rw [heq]
      refine hnd_tail.map ?_
      intro q₁ q₂ hq
      obtain ⟨a, rfl⟩ := Quot.exists_rep q₁
      obtain ⟨b, rfl⟩ := Quot.exists_rep q₂
      exact (M.sameFace_subdivideEdge_old_iff C.hM e).mp hq
    obtain ⟨R⟩ := ih C' hc' (M.oldFlag_ne_newFlag2 v₀).symm (hc'_new2.trans hce)
      (by rw [hc'_old]; exact hcv) (rest.map M.oldFlag) (by simp [hrest_len]) hdp' hnd'
    have hplen' : R.pairs.length = rest.length + 1 := by simpa using R.hplen
    let emb : Fin M.F → Fin R.M₁.F := fun u => R.emb (M.oldFlag u)
    let pairs := (emb u₀, R.emb M.newFlag1) :: R.pairs
    have hpair0_valid : R.M₁.SameFaceOrbit (emb u₀) (R.emb M.newFlag1) ∧ emb u₀ ≠ R.emb M.newFlag1 := by
      refine ⟨sameFaceOrbit_of_sameFace_coloring R.C₁ R.hc₁ ((R.hemb_sf _ _).mpr hsf_new1) ?_,
        fun h => M.oldFlag_ne_newFlag1 u₀ (R.hemb_inj h)⟩
      rw [R.hemb_col, R.hemb_col, hc'_old, hc'_new1, hcu, hce]
    have hpair_face : ∀ t (ht : t < pairs.length),
        R.M₁.SameFace (pairs[t]'ht).1
          (emb (if h0 : t = 0 then u₀ else M.t2 ((e :: rest)[t - 1]'(by simp [pairs, hplen'] at ht; omega)))) := by
      intro t ht
      cases t with
      | zero => exact R.M₁.sameFace_refl _
      | succ t' =>
        simp only [pairs, List.getElem_cons_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          ↓reduceDIte, Nat.add_sub_cancel]
        have ht' : t' < R.pairs.length := by simpa [pairs] using ht
        have hf := R.hpair_face t' ht'
        cases t' with
        | zero =>
          simp only [↓reduceDIte, List.getElem_cons_zero] at hf ⊢
          exact hf.trans ((R.hemb_sf _ _).mpr hsf_new2)
        | succ t'' =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel,
            List.getElem_map, List.getElem_cons_succ] at hf ⊢
          rwa [M.extT2_old] at hf
    have hpair_nd : (pairs.map (fun p => Quot.mk R.M₁.fStep p.1)).Nodup := by
      rw [show pairs.map (fun p => Quot.mk R.M₁.fStep p.1) =
          Quot.mk R.M₁.fStep (emb u₀) :: R.pairs.map (fun p => Quot.mk R.M₁.fStep p.1) from rfl]
      rw [List.nodup_cons]
      refine ⟨?_, R.hpair_nd⟩
      intro hmem
      rw [List.mem_map] at hmem
      obtain ⟨p, hp, hpeq⟩ := hmem
      obtain ⟨t', ht', rfl⟩ := List.mem_iff_getElem.mp hp
      have hsf_t := hpair_face (t' + 1) (by simpa [pairs] using Nat.succ_lt_succ ht')
      simp only [pairs, List.getElem_cons_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceDIte, Nat.add_sub_cancel] at hsf_t
      have hsf_all : R.M₁.SameFace (emb u₀) (emb (M.t2 ((e :: rest)[t']'(by simp [hplen'] at ht'; omega)))) :=
        hpeq.symm.trans hsf_t
      have hsfM : M.SameFace u₀ (M.t2 ((e :: rest)[t']'(by simp [hplen'] at ht'; omega))) :=
        (M.sameFace_subdivideEdge_old_iff C.hM e).mp ((R.hemb_sf _ _).mp hsf_all)
      apply hnot_u0
      cases t' with
      | zero =>
        simp only [List.getElem_cons_zero] at hsfM
        rw [show Quot.mk M.fStep u₀ = Quot.mk M.fStep (M.t2 e) from hsfM]
        exact List.mem_cons_self
      | succ t'' =>
        simp only [List.getElem_cons_succ] at hsfM
        refine List.mem_cons_of_mem _ (List.mem_map.mpr ⟨rest[t'']'(by omega), List.getElem_mem _, hsfM.symm⟩)
    refine ⟨{
      M₁ := R.M₁, C₁ := R.C₁, c₁ := R.c₁, hc₁ := R.hc₁
      hminor := Graph.HasMinor.trans (graphOfMap_isValid M) (graphOfMap_hasMinor_subdivideEdge C.hM e) R.hminor
      heuler := R.heuler.trans (M.eulerChar_subdivideEdge C.hM e)
      hori := R.hori.trans (M.isOrientable_subdivideEdge_iff C.hM e)
      emb := emb
      hemb_inj := R.hemb_inj.comp M.oldFlag_injective
      hemb_t1 := fun u => by dsimp only [emb]; rw [R.hemb_t1, sub_t1_old']
      hemb_t2 := fun u => by dsimp only [emb]; rw [R.hemb_t2, sub_t2_old']
      hemb_K := fun u => by simp [emb, R.hemb_K, hK'_old]
      hemb_sf := fun u v => (R.hemb_sf _ _).trans (M.sameFace_subdivideEdge_old_iff C.hM e)
      hemb_sv := fun u v => (R.hemb_sv _ _).trans (M.sameVertex_subdivideEdge_old_iff e)
      hemb_sv_closed := fun u z hsv => by
        obtain ⟨w', rfl⟩ := R.hemb_sv_closed (M.oldFlag u) z hsv
        obtain ⟨w, rfl⟩ := sub_sameVertex_old_only M e ((R.hemb_sv _ _).mp hsv)
        exact ⟨w, rfl⟩
      hemb_col := fun u => by simp [emb, R.hemb_col, hc'_old]
      harcs := by
        rw [R.harcs, harcs', List.map_map]
        apply List.map_congr_left; intro A _; exact List.map_map
      pairs := pairs
      hplen := by simp [pairs, hplen']
      hp0 := rfl
      hplast := by
        simp only [pairs, List.length_cons, List.getElem_cons_succ]
        have hlen_m : (rest.map M.oldFlag).length = rest.length := List.length_map _
        exact (congrArg Prod.snd (getElem_eq_of_eq _ (by rw [R.hplen]; omega) hlen_m.symm)).trans R.hplast
      hpair_valid := fun t ht => by
        cases t with
        | zero => exact hpair0_valid
        | succ t' => exact R.hpair_valid t' (by simpa [pairs] using ht)
      hpair_face := hpair_face
      hpair_nd := hpair_nd
      hmid := fun t ht => by
        cases t with
        | zero =>
          simp only [pairs, List.getElem_cons_zero, List.getElem_cons_succ]
          have hα : (R.pairs[0]'(by omega)).1 = R.emb M.newFlag2 := R.hp0
          rw [hα]
          have ht1_n1 : M'.t1 M.newFlag1 = M.newFlag0 := by simp [M', Map.subdivideEdge, Map.newFlag1]
          have ht1_n2 : M'.t1 M.newFlag2 = M.newFlag3 := by simp [M', Map.subdivideEdge, Map.newFlag2]
          refine ⟨by rw [R.hemb_K, hK'_new _ (by simp [Map.newFlag1])],
            by rw [R.hemb_t1, ht1_n1, R.hemb_K, hK'_new _ (by simp [Map.newFlag0])],
            by rw [R.hemb_K, hK'_new _ (by simp [Map.newFlag2])],
            by rw [R.hemb_t1, ht1_n2, R.hemb_K, hK'_new _ (by simp [Map.newFlag3])],
            by rw [R.hemb_t1, ht1_n1, R.hemb_t2]; exact congrArg R.emb M.extT2_new0,
            by rw [R.hemb_t2, R.hemb_t1, ht1_n2]; exact congrArg R.emb M.extT2_new1,
            fun z => ?_⟩
          constructor
          · intro hsv
            obtain ⟨w, rfl⟩ := R.hemb_sv_closed M.newFlag1 z hsv
            rcases (sub_sameVertex_new_iff M e w).mp ((R.hemb_sv _ _).mp hsv) with rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl (by rw [R.hemb_t1, ht1_n1]))
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr (by rw [R.hemb_t1, ht1_n2])))
          · rintro (rfl | rfl | rfl | rfl)
            · exact R.M₁.sameVertex_refl _
            · exact (R.M₁.sameVertex_t1 _).symm
            · exact (R.hemb_sv _ _).mpr ((sub_sameVertex_new_iff M e M.newFlag2).mpr (by tauto))
            · rw [R.hemb_t1, ht1_n2]
              exact (R.hemb_sv _ _).mpr ((sub_sameVertex_new_iff M e M.newFlag3).mpr (by tauto))
        | succ t' =>
          exact R.hmid t' (by simpa [pairs] using ht) }⟩

/-! ## 4. Iteratively adding chord edges in pairwise distinct faces (`addChordEdges`) -/

private lemma addEdge_faceStep_iter_untouched {M : Map} (hM : M.IsClosed) {x y u : Fin M.F}
    (hxy : M.SameFaceOrbit x y) (hu : ¬ M.SameFace x u) (k : ℕ) :
    (M.addEdge x y).faceStep^[k] (M.oldFlag u) = M.oldFlag (M.faceStep^[k] u) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact M.addEdge_faceStep_untouched hM hxy (fun h => hu (h.trans (M.sameFace_faceStep_iterate u k).symm))

/-- Output of iteratively adding `pairs.length` edges inside pairwise distinct faces of `M₁`. -/
private structure ChordAddResult (M₁ : Map) (pairs : List (Fin M₁.F × Fin M₁.F)) where
  M' : Map
  hM' : M'.IsClosed
  hF : M'.F = M₁.F + 4 * pairs.length
  hminor : (graphOfMap M₁).HasMinor (graphOfMap M')
  heuler : M'.eulerChar = M₁.eulerChar
  hori : M'.IsOrientable ↔ M₁.IsOrientable
  ht0_old : ∀ u : Fin M₁.F, M'.t0 ⟨u.1, by omega⟩ = ⟨(M₁.t0 u).1, by omega⟩
  ht2_old : ∀ u : Fin M₁.F, M'.t2 ⟨u.1, by omega⟩ = ⟨(M₁.t2 u).1, by omega⟩
  ht1_a : ∀ t : Fin pairs.length,
    M'.t1 ⟨(pairs[t.1]'t.2).1.1, by omega⟩ = ⟨M₁.F + 4 * t.1, by omega⟩
  ht1_t1a : ∀ t : Fin pairs.length,
    M'.t1 ⟨(M₁.t1 (pairs[t.1]'t.2).1).1, by omega⟩ = ⟨M₁.F + 4 * t.1 + 2, by omega⟩
  ht1_b : ∀ t : Fin pairs.length,
    M'.t1 ⟨(pairs[t.1]'t.2).2.1, by omega⟩ = ⟨M₁.F + 4 * t.1 + 3, by omega⟩
  ht1_t1b : ∀ t : Fin pairs.length,
    M'.t1 ⟨(M₁.t1 (pairs[t.1]'t.2).2).1, by omega⟩ = ⟨M₁.F + 4 * t.1 + 1, by omega⟩
  ht1_other : ∀ u : Fin M₁.F,
    (∀ t : Fin pairs.length, u ≠ (pairs[t.1]'t.2).1 ∧ u ≠ M₁.t1 (pairs[t.1]'t.2).1 ∧
      u ≠ (pairs[t.1]'t.2).2 ∧ u ≠ M₁.t1 (pairs[t.1]'t.2).2) →
    M'.t1 ⟨u.1, by omega⟩ = ⟨(M₁.t1 u).1, by omega⟩
  ht0_g0 : ∀ t : Fin pairs.length, M'.t0 ⟨M₁.F + 4 * t.1, by omega⟩ = ⟨M₁.F + 4 * t.1 + 1, by omega⟩
  ht0_g1 : ∀ t : Fin pairs.length, M'.t0 ⟨M₁.F + 4 * t.1 + 1, by omega⟩ = ⟨M₁.F + 4 * t.1, by omega⟩
  ht0_g2 : ∀ t : Fin pairs.length, M'.t0 ⟨M₁.F + 4 * t.1 + 2, by omega⟩ = ⟨M₁.F + 4 * t.1 + 3, by omega⟩
  ht0_g3 : ∀ t : Fin pairs.length, M'.t0 ⟨M₁.F + 4 * t.1 + 3, by omega⟩ = ⟨M₁.F + 4 * t.1 + 2, by omega⟩
  ht2_g0 : ∀ t : Fin pairs.length, M'.t2 ⟨M₁.F + 4 * t.1, by omega⟩ = ⟨M₁.F + 4 * t.1 + 2, by omega⟩
  ht2_g1 : ∀ t : Fin pairs.length, M'.t2 ⟨M₁.F + 4 * t.1 + 1, by omega⟩ = ⟨M₁.F + 4 * t.1 + 3, by omega⟩
  ht2_g2 : ∀ t : Fin pairs.length, M'.t2 ⟨M₁.F + 4 * t.1 + 2, by omega⟩ = ⟨M₁.F + 4 * t.1, by omega⟩
  ht2_g3 : ∀ t : Fin pairs.length, M'.t2 ⟨M₁.F + 4 * t.1 + 3, by omega⟩ = ⟨M₁.F + 4 * t.1 + 1, by omega⟩
  ht1_g0 : ∀ t : Fin pairs.length, M'.t1 ⟨M₁.F + 4 * t.1, by omega⟩ = ⟨(pairs[t.1]'t.2).1.1, by omega⟩
  ht1_g1 : ∀ t : Fin pairs.length, M'.t1 ⟨M₁.F + 4 * t.1 + 1, by omega⟩ = ⟨(M₁.t1 (pairs[t.1]'t.2).2).1, by omega⟩
  ht1_g2 : ∀ t : Fin pairs.length, M'.t1 ⟨M₁.F + 4 * t.1 + 2, by omega⟩ = ⟨(M₁.t1 (pairs[t.1]'t.2).1).1, by omega⟩
  ht1_g3 : ∀ t : Fin pairs.length, M'.t1 ⟨M₁.F + 4 * t.1 + 3, by omega⟩ = ⟨(pairs[t.1]'t.2).2.1, by omega⟩
  hsameV_old : ∀ u v : Fin M₁.F, M'.SameVertex ⟨u.1, by omega⟩ ⟨v.1, by omega⟩ ↔ M₁.SameVertex u v
  hsameF_untouched : ∀ u : Fin M₁.F,
    (∀ p ∈ pairs, ¬ M₁.SameFace p.1 u) →
    ∀ k : ℕ, M'.faceStep^[k] ⟨u.1, by omega⟩ = ⟨(M₁.faceStep^[k] u).1, by omega⟩

/-- Add edges between all pairs in `pairs` (whose faces are pairwise distinct). -/
private lemma addChordEdges {M₁ : Map} (hM₁ : M₁.IsClosed) (pairs : List (Fin M₁.F × Fin M₁.F))
    (hvalid : ∀ p ∈ pairs, M₁.SameFaceOrbit p.1 p.2 ∧ p.1 ≠ p.2)
    (hnd : (pairs.map (fun p => Quot.mk M₁.fStep p.1)).Nodup) :
    Nonempty (ChordAddResult M₁ pairs) := by
  induction pairs using List.reverseRecOn with
  | nil =>
    refine ⟨{
      M' := M₁, hM' := hM₁, hF := by simp
      hminor := Graph.HasMinor.refl (graphOfMap_isValid M₁), heuler := rfl, hori := Iff.rfl
      ht0_old := fun _ => rfl, ht2_old := fun _ => rfl
      ht1_a := fun t => Fin.elim0 t, ht1_t1a := fun t => Fin.elim0 t
      ht1_b := fun t => Fin.elim0 t, ht1_t1b := fun t => Fin.elim0 t
      ht1_other := fun _ _ => rfl
      ht0_g0 := fun t => Fin.elim0 t, ht0_g1 := fun t => Fin.elim0 t
      ht0_g2 := fun t => Fin.elim0 t, ht0_g3 := fun t => Fin.elim0 t
      ht2_g0 := fun t => Fin.elim0 t, ht2_g1 := fun t => Fin.elim0 t
      ht2_g2 := fun t => Fin.elim0 t, ht2_g3 := fun t => Fin.elim0 t
      ht1_g0 := fun t => Fin.elim0 t, ht1_g1 := fun t => Fin.elim0 t
      ht1_g2 := fun t => Fin.elim0 t, ht1_g3 := fun t => Fin.elim0 t
      hsameV_old := fun _ _ => Iff.rfl
      hsameF_untouched := fun _ _ _ => rfl }⟩
  | append_singleton init ab ih =>
    rcases ab with ⟨α, β⟩
    have hnd_app : (init.map (fun p => Quot.mk M₁.fStep p.1) ++ [Quot.mk M₁.fStep α]).Nodup := by
      simpa [List.map_append] using hnd
    have hnd_init : (init.map (fun p => Quot.mk M₁.fStep p.1)).Nodup := (List.nodup_append.mp hnd_app).1
    have hα_fresh : ∀ p ∈ init, ¬ M₁.SameFace p.1 α := by
      intro p hp hsf
      exact (List.nodup_append.mp hnd_app).2.2 (Quot.mk M₁.fStep p.1) (List.mem_map.mpr ⟨p, hp, rfl⟩)
        (Quot.mk M₁.fStep α) (by simp) hsf
    obtain ⟨R⟩ := ih (fun p hp => hvalid p (by simp [hp])) hnd_init
    have hαβ := hvalid (α, β) (by simp)
    have hαβ_sf : M₁.SameFace α β := Map.IsClosed.sameFace_of_sameFaceOrbit hαβ.1
    have hR_F : R.M'.F = M₁.F + 4 * init.length := R.hF
    let emb₀ : Fin M₁.F → Fin R.M'.F := fun u => ⟨u.1, by omega⟩
    have horb₀ : R.M'.SameFaceOrbit (emb₀ α) (emb₀ β) := by
      obtain ⟨k, hk⟩ := hαβ.1
      refine ⟨k, ?_⟩
      have hs := R.hsameF_untouched α hα_fresh k
      exact hs.trans (Fin.ext (by simp [emb₀, hk]))
    have hne₀ : emb₀ α ≠ emb₀ β := fun h => hαβ.2 (Fin.ext (by simpa [emb₀] using congrArg Fin.val h))
    have hnot_corner : ∀ u : Fin M₁.F, M₁.SameFace α u →
        ∀ t : Fin init.length, u ≠ (init[t.1]'t.2).1 ∧ u ≠ M₁.t1 (init[t.1]'t.2).1 ∧
          u ≠ (init[t.1]'t.2).2 ∧ u ≠ M₁.t1 (init[t.1]'t.2).2 := by
      intro u hu t
      have hp := hα_fresh _ (List.getElem_mem t.2)
      have hsf_t : M₁.SameFace (init[t.1]'t.2).1 (init[t.1]'t.2).2 :=
        Map.IsClosed.sameFace_of_sameFaceOrbit (hvalid _ (by simp [List.getElem_mem t.2])).1
      refine ⟨fun h => hp (by rw [← h]; exact hu.symm),
        fun h => hp ((M₁.sameFace_t1 _).trans (by rw [← h]; exact hu.symm)),
        fun h => hp (hsf_t.trans (by rw [← h]; exact hu.symm)),
        fun h => hp ((hsf_t.trans (M₁.sameFace_t1 _)).trans (by rw [← h]; exact hu.symm))⟩
    have ht1_α₀ : R.M'.t1 (emb₀ α) = emb₀ (M₁.t1 α) :=
      R.ht1_other α (hnot_corner α (M₁.sameFace_refl α))
    have ht1_β₀ : R.M'.t1 (emb₀ β) = emb₀ (M₁.t1 β) :=
      R.ht1_other β (hnot_corner β hαβ_sf)
    let M' := R.M'.addEdge (emb₀ α) (emb₀ β)
    have hM' : M'.IsClosed := R.M'.addEdge_isClosed R.hM' horb₀ hne₀
    have hF' : M'.F = M₁.F + 4 * (init ++ [(α, β)]).length := by
      change R.M'.F + 4 = _; simp [R.hF]; omega
    have hd_αβ := corners_distinct hM₁ hαβ.1 hαβ.2
    have hne_g_αβ : ∀ (z : Fin R.M'.F), R.M'.F - 4 * init.length ≤ z.1 →
        z ≠ emb₀ α ∧ z ≠ R.M'.t1 (emb₀ α) ∧ z ≠ emb₀ β ∧ z ≠ R.M'.t1 (emb₀ β) := by
      intro z hz
      rw [ht1_α₀, ht1_β₀]
      have hle : M₁.F ≤ z.1 := by have := R.hF; omega
      refine ⟨fun h => by have := congrArg Fin.val h; simp [emb₀] at this; omega,
        fun h => by have := congrArg Fin.val h; simp [emb₀] at this; omega,
        fun h => by have := congrArg Fin.val h; simp [emb₀] at this; omega,
        fun h => by have := congrArg Fin.val h; simp [emb₀] at this; omega⟩
    have ht1_M'_other : ∀ z : Fin R.M'.F,
        z ≠ emb₀ α → z ≠ R.M'.t1 (emb₀ α) → z ≠ emb₀ β → z ≠ R.M'.t1 (emb₀ β) →
        M'.t1 (R.M'.oldFlag z) = R.M'.oldFlag (R.M'.t1 z) := by
      intro z h1 h2 h3 h4
      simp [M', Map.addEdge, Map.oldFlag, z.2, h1, h2, h3, h4]
    have hne_old_of_ne : ∀ {u v : Fin M₁.F}, u ≠ v → emb₀ u ≠ emb₀ v := fun h he =>
      h (Fin.ext (by simpa [emb₀] using congrArg Fin.val he))
    refine ⟨{
      M' := M', hM' := hM', hF := hF'
      hminor := Graph.HasMinor.trans (graphOfMap_isValid M₁) R.hminor (graphOfMap_hasMinor_addEdge R.hM' horb₀ hne₀)
      heuler := (R.M'.eulerChar_addEdge R.hM' horb₀ hne₀).trans R.heuler
      hori := (R.M'.isOrientable_addEdge_iff R.hM' horb₀ hne₀).trans R.hori
      ht0_old := fun u => by
        apply Fin.ext
        have h := congrArg Fin.val (R.M'.extT0_old (emb₀ u))
        have hr := congrArg Fin.val (R.ht0_old u)
        simpa [M', Map.addEdge, Map.oldFlag, emb₀] using h.trans hr
      ht2_old := fun u => by
        apply Fin.ext
        have h := congrArg Fin.val (R.M'.extT2_old (emb₀ u))
        have hr := congrArg Fin.val (R.ht2_old u)
        simpa [M', Map.addEdge, Map.oldFlag, emb₀] using h.trans hr
      ht1_a := fun t => by
        by_cases hlt : t.1 < init.length
        · have hget : ((init ++ [(α, β)])[t.1]'t.2) = init[t.1]'hlt := List.getElem_append_left hlt
          have h1 : (init[t.1]'hlt).1 ≠ α := fun h => hα_fresh _ (List.getElem_mem hlt) (by rw [h]; exact M₁.sameFace_refl _)
          have h2 : (init[t.1]'hlt).1 ≠ M₁.t1 α := fun h => hα_fresh _ (List.getElem_mem hlt) (by rw [h]; exact (M₁.sameFace_t1 _).symm)
          have h3 : (init[t.1]'hlt).1 ≠ β := fun h => hα_fresh _ (List.getElem_mem hlt) (by rw [h]; exact hαβ_sf.symm)
          have h4 : (init[t.1]'hlt).1 ≠ M₁.t1 β := fun h => hα_fresh _ (List.getElem_mem hlt) (by rw [h]; exact (hαβ_sf.trans (M₁.sameFace_t1 _)).symm)
          have hst := ht1_M'_other (emb₀ (init[t.1]'hlt).1) (hne_old_of_ne h1)
            (by rw [ht1_α₀]; exact hne_old_of_ne h2) (hne_old_of_ne h3) (by rw [ht1_β₀]; exact hne_old_of_ne h4)
          have he := congrArg Fin.val (R.ht1_a ⟨t.1, hlt⟩)
          apply Fin.ext; simpa [hget, Map.oldFlag, emb₀, he] using congrArg Fin.val hst
        · have hteq : t.1 = init.length := by have := t.2; simp at this; omega
          have hget : ((init ++ [(α, β)])[t.1]'t.2) = (α, β) := by
            simp [List.getElem_append_right (Nat.le_of_eq hteq.symm), hteq]
          have h0 : M'.t1 (R.M'.oldFlag (emb₀ α)) = R.M'.newFlag0 := by
            simp [M', Map.addEdge, Map.oldFlag, (emb₀ α).2]
          apply Fin.ext
          have := congrArg Fin.val h0
          simp only [Map.oldFlag, Map.newFlag0, emb₀, hR_F] at this
          simpa [hget, hteq] using this
      ht1_t1a := fun t => by
        by_cases hlt : t.1 < init.length
        · have hget : ((init ++ [(α, β)])[t.1]'t.2) = init[t.1]'hlt := List.getElem_append_left hlt
          have hsf1 : M₁.SameFace (init[t.1]'hlt).1 (M₁.t1 (init[t.1]'hlt).1) := M₁.sameFace_t1 _
          have h1 : M₁.t1 (init[t.1]'hlt).1 ≠ α := fun h => hα_fresh _ (List.getElem_mem hlt) (hsf1.trans (by rw [h]))
          have h2 : M₁.t1 (init[t.1]'hlt).1 ≠ M₁.t1 α := fun h => hα_fresh _ (List.getElem_mem hlt) (hsf1.trans (by rw [h]; exact (M₁.sameFace_t1 _).symm))
          have h3 : M₁.t1 (init[t.1]'hlt).1 ≠ β := fun h => hα_fresh _ (List.getElem_mem hlt) (hsf1.trans (by rw [h]; exact hαβ_sf.symm))
          have h4 : M₁.t1 (init[t.1]'hlt).1 ≠ M₁.t1 β := fun h => hα_fresh _ (List.getElem_mem hlt) (hsf1.trans (by rw [h]; exact (hαβ_sf.trans (M₁.sameFace_t1 _)).symm))
          have hst := ht1_M'_other (emb₀ (M₁.t1 (init[t.1]'hlt).1)) (hne_old_of_ne h1)
            (by rw [ht1_α₀]; exact hne_old_of_ne h2) (hne_old_of_ne h3) (by rw [ht1_β₀]; exact hne_old_of_ne h4)
          have he := congrArg Fin.val (R.ht1_t1a ⟨t.1, hlt⟩)
          apply Fin.ext; simpa [hget, Map.oldFlag, emb₀, he] using congrArg Fin.val hst
        · have hteq : t.1 = init.length := by have := t.2; simp at this; omega
          have hget : ((init ++ [(α, β)])[t.1]'t.2) = (α, β) := by
            simp [List.getElem_append_right (Nat.le_of_eq hteq.symm), hteq]
          have h0 : M'.t1 (R.M'.oldFlag (R.M'.t1 (emb₀ α))) = R.M'.newFlag2 := by
            simp [M', Map.addEdge, Map.oldFlag, (R.M'.t1 (emb₀ α)).2, R.hM'.t1_ne (emb₀ α)]
          rw [ht1_α₀] at h0
          apply Fin.ext
          have := congrArg Fin.val h0
          simp only [Map.oldFlag, Map.newFlag2, emb₀, hR_F] at this
          simpa [hget, hteq] using this
      ht1_b := fun t => by
        by_cases hlt : t.1 < init.length
        · have hget : ((init ++ [(α, β)])[t.1]'t.2) = init[t.1]'hlt := List.getElem_append_left hlt
          have hsf1 : M₁.SameFace (init[t.1]'hlt).1 (init[t.1]'hlt).2 :=
            Map.IsClosed.sameFace_of_sameFaceOrbit (hvalid _ (by simp [List.getElem_mem hlt])).1
          have h1 : (init[t.1]'hlt).2 ≠ α := fun h => hα_fresh _ (List.getElem_mem hlt) (hsf1.trans (by rw [h]))
          have h2 : (init[t.1]'hlt).2 ≠ M₁.t1 α := fun h => hα_fresh _ (List.getElem_mem hlt) (hsf1.trans (by rw [h]; exact (M₁.sameFace_t1 _).symm))
          have h3 : (init[t.1]'hlt).2 ≠ β := fun h => hα_fresh _ (List.getElem_mem hlt) (hsf1.trans (by rw [h]; exact hαβ_sf.symm))
          have h4 : (init[t.1]'hlt).2 ≠ M₁.t1 β := fun h => hα_fresh _ (List.getElem_mem hlt) (hsf1.trans (by rw [h]; exact (hαβ_sf.trans (M₁.sameFace_t1 _)).symm))
          have hst := ht1_M'_other (emb₀ (init[t.1]'hlt).2) (hne_old_of_ne h1)
            (by rw [ht1_α₀]; exact hne_old_of_ne h2) (hne_old_of_ne h3) (by rw [ht1_β₀]; exact hne_old_of_ne h4)
          have he := congrArg Fin.val (R.ht1_b ⟨t.1, hlt⟩)
          apply Fin.ext; simpa [hget, Map.oldFlag, emb₀, he] using congrArg Fin.val hst
        · have hteq : t.1 = init.length := by have := t.2; simp at this; omega
          have hget : ((init ++ [(α, β)])[t.1]'t.2) = (α, β) := by
            simp [List.getElem_append_right (Nat.le_of_eq hteq.symm), hteq]
          have h0 : M'.t1 (R.M'.oldFlag (emb₀ β)) = R.M'.newFlag3 := by
            have hd := corners_distinct R.hM' horb₀ hne₀
            simp [M', Map.addEdge, Map.oldFlag, (emb₀ β).2, hne₀.symm, hd.2.2.1.symm]
          apply Fin.ext
          have := congrArg Fin.val h0
          simp only [Map.oldFlag, Map.newFlag3, emb₀, hR_F] at this
          simpa [hget, hteq] using this
      ht1_t1b := fun t => by
        by_cases hlt : t.1 < init.length
        · have hget : ((init ++ [(α, β)])[t.1]'t.2) = init[t.1]'hlt := List.getElem_append_left hlt
          have hsf1 : M₁.SameFace (init[t.1]'hlt).1 (M₁.t1 (init[t.1]'hlt).2) :=
            (Map.IsClosed.sameFace_of_sameFaceOrbit (hvalid _ (by simp [List.getElem_mem hlt])).1).trans (M₁.sameFace_t1 _)
          have h1 : M₁.t1 (init[t.1]'hlt).2 ≠ α := fun h => hα_fresh _ (List.getElem_mem hlt) (hsf1.trans (by rw [h]))
          have h2 : M₁.t1 (init[t.1]'hlt).2 ≠ M₁.t1 α := fun h => hα_fresh _ (List.getElem_mem hlt) (hsf1.trans (by rw [h]; exact (M₁.sameFace_t1 _).symm))
          have h3 : M₁.t1 (init[t.1]'hlt).2 ≠ β := fun h => hα_fresh _ (List.getElem_mem hlt) (hsf1.trans (by rw [h]; exact hαβ_sf.symm))
          have h4 : M₁.t1 (init[t.1]'hlt).2 ≠ M₁.t1 β := fun h => hα_fresh _ (List.getElem_mem hlt) (hsf1.trans (by rw [h]; exact (hαβ_sf.trans (M₁.sameFace_t1 _)).symm))
          have hst := ht1_M'_other (emb₀ (M₁.t1 (init[t.1]'hlt).2)) (hne_old_of_ne h1)
            (by rw [ht1_α₀]; exact hne_old_of_ne h2) (hne_old_of_ne h3) (by rw [ht1_β₀]; exact hne_old_of_ne h4)
          have he := congrArg Fin.val (R.ht1_t1b ⟨t.1, hlt⟩)
          apply Fin.ext; simpa [hget, Map.oldFlag, emb₀, he] using congrArg Fin.val hst
        · have hteq : t.1 = init.length := by have := t.2; simp at this; omega
          have hget : ((init ++ [(α, β)])[t.1]'t.2) = (α, β) := by
            simp [List.getElem_append_right (Nat.le_of_eq hteq.symm), hteq]
          have h0 : M'.t1 (R.M'.oldFlag (R.M'.t1 (emb₀ β))) = R.M'.newFlag1 := by
            have hd := corners_distinct R.hM' horb₀ hne₀
            simp [M', Map.addEdge, Map.oldFlag, (R.M'.t1 (emb₀ β)).2, hd.2.1.symm, hd.2.2.2.1.symm, hd.2.2.2.2.symm]
          rw [ht1_β₀] at h0
          apply Fin.ext
          have := congrArg Fin.val h0
          simp only [Map.oldFlag, Map.newFlag1, emb₀, hR_F] at this
          simpa [hget, hteq] using this
      ht1_other := fun u hu => by
        have hlast := hu ⟨init.length, by simp⟩
        simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero] at hlast
        have hinit : ∀ t : Fin init.length, u ≠ (init[t.1]'t.2).1 ∧ u ≠ M₁.t1 (init[t.1]'t.2).1 ∧
            u ≠ (init[t.1]'t.2).2 ∧ u ≠ M₁.t1 (init[t.1]'t.2).2 := fun t => by
          have h := hu ⟨t.1, by simp [Nat.lt_succ_of_lt t.2]⟩
          simpa [List.getElem_append_left t.2] using h
        have hst := ht1_M'_other (emb₀ u) (hne_old_of_ne hlast.1)
          (by rw [ht1_α₀]; exact hne_old_of_ne hlast.2.1)
          (hne_old_of_ne hlast.2.2.1) (by rw [ht1_β₀]; exact hne_old_of_ne hlast.2.2.2)
        have he := congrArg Fin.val (R.ht1_other u hinit)
        apply Fin.ext; simpa [Map.oldFlag, emb₀, he] using congrArg Fin.val hst
      ht0_g0 := fun t => by
        by_cases hlt : t.1 < init.length
        · have h := congrArg Fin.val (R.M'.extT0_old ⟨M₁.F + 4 * t.1, by omega⟩)
          have hr := congrArg Fin.val (R.ht0_g0 ⟨t.1, hlt⟩)
          apply Fin.ext; simpa [M', Map.addEdge, Map.oldFlag] using h.trans hr
        · have hteq : t.1 = init.length := by have := t.2; simp at this; omega
          apply Fin.ext; have := congrArg Fin.val R.M'.extT0_new0
          simp only [Map.newFlag0, Map.newFlag1, hR_F] at this; simpa [M', Map.addEdge, hteq] using this
      ht0_g1 := fun t => by
        by_cases hlt : t.1 < init.length
        · have h := congrArg Fin.val (R.M'.extT0_old ⟨M₁.F + 4 * t.1 + 1, by omega⟩)
          have hr := congrArg Fin.val (R.ht0_g1 ⟨t.1, hlt⟩)
          apply Fin.ext; simpa [M', Map.addEdge, Map.oldFlag] using h.trans hr
        · have hteq : t.1 = init.length := by have := t.2; simp at this; omega
          apply Fin.ext; have := congrArg Fin.val R.M'.extT0_new1
          simp only [Map.newFlag0, Map.newFlag1, hR_F] at this; simpa [M', Map.addEdge, hteq] using this
      ht0_g2 := fun t => by
        by_cases hlt : t.1 < init.length
        · have h := congrArg Fin.val (R.M'.extT0_old ⟨M₁.F + 4 * t.1 + 2, by omega⟩)
          have hr := congrArg Fin.val (R.ht0_g2 ⟨t.1, hlt⟩)
          apply Fin.ext; simpa [M', Map.addEdge, Map.oldFlag] using h.trans hr
        · have hteq : t.1 = init.length := by have := t.2; simp at this; omega
          apply Fin.ext; have := congrArg Fin.val R.M'.extT0_new2
          simp only [Map.newFlag2, Map.newFlag3, hR_F] at this; simpa [M', Map.addEdge, hteq] using this
      ht0_g3 := fun t => by
        by_cases hlt : t.1 < init.length
        · have h := congrArg Fin.val (R.M'.extT0_old ⟨M₁.F + 4 * t.1 + 3, by omega⟩)
          have hr := congrArg Fin.val (R.ht0_g3 ⟨t.1, hlt⟩)
          apply Fin.ext; simpa [M', Map.addEdge, Map.oldFlag] using h.trans hr
        · have hteq : t.1 = init.length := by have := t.2; simp at this; omega
          apply Fin.ext; have := congrArg Fin.val R.M'.extT0_new3
          simp only [Map.newFlag2, Map.newFlag3, hR_F] at this; simpa [M', Map.addEdge, hteq] using this
      ht2_g0 := fun t => by
        by_cases hlt : t.1 < init.length
        · have h := congrArg Fin.val (R.M'.extT2_old ⟨M₁.F + 4 * t.1, by omega⟩)
          have hr := congrArg Fin.val (R.ht2_g0 ⟨t.1, hlt⟩)
          apply Fin.ext; simpa [M', Map.addEdge, Map.oldFlag] using h.trans hr
        · have hteq : t.1 = init.length := by have := t.2; simp at this; omega
          apply Fin.ext; have := congrArg Fin.val R.M'.extT2_new0
          simp only [Map.newFlag0, Map.newFlag2, hR_F] at this; simpa [M', Map.addEdge, hteq] using this
      ht2_g1 := fun t => by
        by_cases hlt : t.1 < init.length
        · have h := congrArg Fin.val (R.M'.extT2_old ⟨M₁.F + 4 * t.1 + 1, by omega⟩)
          have hr := congrArg Fin.val (R.ht2_g1 ⟨t.1, hlt⟩)
          apply Fin.ext; simpa [M', Map.addEdge, Map.oldFlag] using h.trans hr
        · have hteq : t.1 = init.length := by have := t.2; simp at this; omega
          apply Fin.ext; have := congrArg Fin.val R.M'.extT2_new1
          simp only [Map.newFlag1, Map.newFlag3, hR_F] at this; simpa [M', Map.addEdge, hteq] using this
      ht2_g2 := fun t => by
        by_cases hlt : t.1 < init.length
        · have h := congrArg Fin.val (R.M'.extT2_old ⟨M₁.F + 4 * t.1 + 2, by omega⟩)
          have hr := congrArg Fin.val (R.ht2_g2 ⟨t.1, hlt⟩)
          apply Fin.ext; simpa [M', Map.addEdge, Map.oldFlag] using h.trans hr
        · have hteq : t.1 = init.length := by have := t.2; simp at this; omega
          apply Fin.ext; have := congrArg Fin.val R.M'.extT2_new2
          simp only [Map.newFlag0, Map.newFlag2, hR_F] at this; simpa [M', Map.addEdge, hteq] using this
      ht2_g3 := fun t => by
        by_cases hlt : t.1 < init.length
        · have h := congrArg Fin.val (R.M'.extT2_old ⟨M₁.F + 4 * t.1 + 3, by omega⟩)
          have hr := congrArg Fin.val (R.ht2_g3 ⟨t.1, hlt⟩)
          apply Fin.ext; simpa [M', Map.addEdge, Map.oldFlag] using h.trans hr
        · have hteq : t.1 = init.length := by have := t.2; simp at this; omega
          apply Fin.ext; have := congrArg Fin.val R.M'.extT2_new3
          simp only [Map.newFlag1, Map.newFlag3, hR_F] at this; simpa [M', Map.addEdge, hteq] using this
      ht1_g0 := fun t => by
        by_cases hlt : t.1 < init.length
        · have hget : ((init ++ [(α, β)])[t.1]'t.2) = init[t.1]'hlt := List.getElem_append_left hlt
          have hne := hne_g_αβ ⟨M₁.F + 4 * t.1, by rw [hR_F]; omega⟩ (by dsimp only; omega)
          have hst := congrArg Fin.val (ht1_M'_other ⟨M₁.F + 4 * t.1, by rw [hR_F]; omega⟩ hne.1 hne.2.1 hne.2.2.1 hne.2.2.2)
          have hr := congrArg Fin.val (R.ht1_g0 ⟨t.1, hlt⟩)
          apply Fin.ext; simpa [hget, Map.oldFlag] using hst.trans hr
        · have hteq : t.1 = init.length := by have := t.2; simp at this; omega
          have hget : ((init ++ [(α, β)])[t.1]'t.2) = (α, β) := by
            simp [List.getElem_append_right (Nat.le_of_eq hteq.symm), hteq]
          have h0 := congrArg Fin.val (R.M'.addEdge_t1_new0 (emb₀ α) (emb₀ β))
          apply Fin.ext
          change (M'.t1 ⟨M₁.F + 4 * t.1, _⟩).1 = ((init ++ [(α, β)])[t.1]'t.2).1.1
          have harg : (⟨M₁.F + 4 * t.1, by omega⟩ : Fin M'.F) = R.M'.newFlag0 := Fin.ext (by simp [Map.newFlag0, hR_F, hteq])
          rw [harg, hget]; simpa [M', Map.oldFlag, emb₀] using h0
      ht1_g1 := fun t => by
        by_cases hlt : t.1 < init.length
        · have hget : ((init ++ [(α, β)])[t.1]'t.2) = init[t.1]'hlt := List.getElem_append_left hlt
          have hne := hne_g_αβ ⟨M₁.F + 4 * t.1 + 1, by rw [hR_F]; omega⟩ (by dsimp only; omega)
          have hst := congrArg Fin.val (ht1_M'_other ⟨M₁.F + 4 * t.1 + 1, by rw [hR_F]; omega⟩ hne.1 hne.2.1 hne.2.2.1 hne.2.2.2)
          have hr := congrArg Fin.val (R.ht1_g1 ⟨t.1, hlt⟩)
          apply Fin.ext; simpa [hget, Map.oldFlag] using hst.trans hr
        · have hteq : t.1 = init.length := by have := t.2; simp at this; omega
          have hget : ((init ++ [(α, β)])[t.1]'t.2) = (α, β) := by
            simp [List.getElem_append_right (Nat.le_of_eq hteq.symm), hteq]
          have h0 := congrArg Fin.val (R.M'.addEdge_t1_new1 (emb₀ α) (emb₀ β))
          rw [ht1_β₀] at h0
          apply Fin.ext
          change (M'.t1 ⟨M₁.F + 4 * t.1 + 1, _⟩).1 = (M₁.t1 ((init ++ [(α, β)])[t.1]'t.2).2).1
          have harg : (⟨M₁.F + 4 * t.1 + 1, by omega⟩ : Fin M'.F) = R.M'.newFlag1 := Fin.ext (by simp [Map.newFlag1, hR_F, hteq])
          rw [harg, hget]; simpa [M', Map.oldFlag, emb₀] using h0
      ht1_g2 := fun t => by
        by_cases hlt : t.1 < init.length
        · have hget : ((init ++ [(α, β)])[t.1]'t.2) = init[t.1]'hlt := List.getElem_append_left hlt
          have hne := hne_g_αβ ⟨M₁.F + 4 * t.1 + 2, by rw [hR_F]; omega⟩ (by dsimp only; omega)
          have hst := congrArg Fin.val (ht1_M'_other ⟨M₁.F + 4 * t.1 + 2, by rw [hR_F]; omega⟩ hne.1 hne.2.1 hne.2.2.1 hne.2.2.2)
          have hr := congrArg Fin.val (R.ht1_g2 ⟨t.1, hlt⟩)
          apply Fin.ext; simpa [hget, Map.oldFlag] using hst.trans hr
        · have hteq : t.1 = init.length := by have := t.2; simp at this; omega
          have hget : ((init ++ [(α, β)])[t.1]'t.2) = (α, β) := by
            simp [List.getElem_append_right (Nat.le_of_eq hteq.symm), hteq]
          have h0 := congrArg Fin.val (R.M'.addEdge_t1_new2 (emb₀ α) (emb₀ β))
          rw [ht1_α₀] at h0
          apply Fin.ext
          change (M'.t1 ⟨M₁.F + 4 * t.1 + 2, _⟩).1 = (M₁.t1 ((init ++ [(α, β)])[t.1]'t.2).1).1
          have harg : (⟨M₁.F + 4 * t.1 + 2, by omega⟩ : Fin M'.F) = R.M'.newFlag2 := Fin.ext (by simp [Map.newFlag2, hR_F, hteq])
          rw [harg, hget]; simpa [M', Map.oldFlag, emb₀] using h0
      ht1_g3 := fun t => by
        by_cases hlt : t.1 < init.length
        · have hget : ((init ++ [(α, β)])[t.1]'t.2) = init[t.1]'hlt := List.getElem_append_left hlt
          have hne := hne_g_αβ ⟨M₁.F + 4 * t.1 + 3, by rw [hR_F]; omega⟩ (by dsimp only; omega)
          have hst := congrArg Fin.val (ht1_M'_other ⟨M₁.F + 4 * t.1 + 3, by rw [hR_F]; omega⟩ hne.1 hne.2.1 hne.2.2.1 hne.2.2.2)
          have hr := congrArg Fin.val (R.ht1_g3 ⟨t.1, hlt⟩)
          apply Fin.ext; simpa [hget, Map.oldFlag] using hst.trans hr
        · have hteq : t.1 = init.length := by have := t.2; simp at this; omega
          have hget : ((init ++ [(α, β)])[t.1]'t.2) = (α, β) := by
            simp [List.getElem_append_right (Nat.le_of_eq hteq.symm), hteq]
          have h0 := congrArg Fin.val (R.M'.addEdge_t1_new3 (emb₀ α) (emb₀ β))
          apply Fin.ext
          change (M'.t1 ⟨M₁.F + 4 * t.1 + 3, _⟩).1 = ((init ++ [(α, β)])[t.1]'t.2).2.1
          have harg : (⟨M₁.F + 4 * t.1 + 3, by omega⟩ : Fin M'.F) = R.M'.newFlag3 := Fin.ext (by simp [Map.newFlag3, hR_F, hteq])
          rw [harg, hget]; simpa [M', Map.oldFlag, emb₀] using h0
      hsameV_old := fun u v =>
        (R.M'.sameVertex_addEdge_old_iff R.hM' horb₀ hne₀).trans (R.hsameV_old u v)
      hsameF_untouched := fun u hu k => by
        have hu_init : ∀ p ∈ init, ¬ M₁.SameFace p.1 u := fun p hp => hu p (by simp [hp])
        have hu_α : ¬ M₁.SameFace α u := hu (α, β) (by simp)
        have hnot_sf₀ : ¬ R.M'.SameFace (emb₀ α) (emb₀ u) := by
          intro hsf
          rcases R.hM'.sameFace_iff_orbits.mp hsf with ⟨j, hj⟩ | ⟨j, hj⟩
          · have hs := R.hsameF_untouched α hα_fresh j
            have heq : M₁.faceStep^[j] α = u := Fin.ext (by
              have h1 := congrArg Fin.val (hs.symm.trans hj); simpa [emb₀] using h1)
            exact hu_α (heq ▸ M₁.sameFace_faceStep_iterate α j)
          · have hαt0 : ∀ p ∈ init, ¬ M₁.SameFace p.1 (M₁.t0 α) := fun p hp h =>
              hα_fresh p hp (h.trans (M₁.sameFace_t0 α).symm)
            have ht0_eq : R.M'.t0 (emb₀ α) = emb₀ (M₁.t0 α) := R.ht0_old α
            rw [ht0_eq] at hj
            have hs := R.hsameF_untouched (M₁.t0 α) hαt0 j
            have heq : M₁.faceStep^[j] (M₁.t0 α) = u := Fin.ext (by
              have h1 := congrArg Fin.val (hs.symm.trans hj); simpa [emb₀] using h1)
            exact hu_α ((M₁.sameFace_t0 α).trans (heq ▸ M₁.sameFace_faceStep_iterate (M₁.t0 α) j))
        have h1 := congrArg Fin.val (addEdge_faceStep_iter_untouched R.hM' horb₀ hnot_sf₀ k)
        have h2 := congrArg Fin.val (R.hsameF_untouched u hu_init k)
        apply Fin.ext; simpa [M', Map.oldFlag, emb₀] using h1.trans h2 }⟩

/-! ## 5. General `walkOut` deletion lemmas & `cutPasteOpp` / `cutPasteSame` -/

/-- When deleting a `t2`-invariant set `D` from `K₀` (`K' z = K₀ z && !D z`), if `walkOut K₀ x`
survives in `K'`, then `walkOut K' x = walkOut K₀ x`. -/
private lemma walkOut_delete_keep {M : Map} (hM : M.IsClosed) (K₀ D : Fin M.F → Bool)
    (hK₀t2 : ∀ z, K₀ (M.t2 z) = K₀ z) (hDt2 : ∀ z, D (M.t2 z) = D z)
    (x : Fin M.F) (hx₀ : K₀ x = true) (hDx : D x = false)
    (hDy : D (walkOut M hM K₀ hK₀t2 ⟨x, hx₀⟩).1 = false) :
    let K' := fun z => K₀ z && !D z
    have hK't2 : ∀ z, K' (M.t2 z) = K' z := fun z => by simp [K', hK₀t2, hDt2]
    (walkOut M hM K' hK't2 ⟨x, by simp [K', hx₀, hDx]⟩).1 =
      (walkOut M hM K₀ hK₀t2 ⟨x, hx₀⟩).1 := by
  intro K' hK't2
  let k := walkOutSteps M hM K₀ ⟨x, hx₀⟩
  have hk : 1 ≤ k := walkOutSteps_pos hM K₀ ⟨x, hx₀⟩
  have hhit₀ := walkOutSteps_hit hM K₀ ⟨x, hx₀⟩
  have hvk : M.vertexStep^[k] x = M.t2 (walkOut M hM K₀ hK₀t2 ⟨x, hx₀⟩).1 := by
    have hk' : (k - 1) + 1 = k := by omega
    conv_lhs => rw [← hk', Function.iterate_succ_apply']
    rfl
  have hsteps : walkOutSteps M hM K' ⟨x, by simp [K', hx₀, hDx]⟩ = k := by
    apply le_antisymm
    · by_contra hgt
      have hmin := walkOutSteps_min hM K' ⟨x, by simp [K', hx₀, hDx]⟩ hk (Nat.lt_of_not_le hgt)
      change (K₀ (M.vertexStep^[k] x) && !D (M.vertexStep^[k] x)) = false at hmin
      have hK0 : K₀ (M.vertexStep^[k] x) = true := hhit₀
      rw [hK0, hvk, hDt2, hDy] at hmin
      cases hmin
    · by_contra hlt; push_neg at hlt
      have hmin := walkOutSteps_min hM K₀ ⟨x, hx₀⟩
        (walkOutSteps_pos hM K' ⟨x, by simp [K', hx₀, hDx]⟩) hlt
      have hhit' := walkOutSteps_hit hM K' ⟨x, by simp [K', hx₀, hDx]⟩
      simp [K', hmin] at hhit'
  show M.t1 (M.vertexStep^[walkOutSteps M hM K' ⟨x, _⟩ - 1] x) =
    M.t1 (M.vertexStep^[k - 1] x)
  rw [hsteps]

/-- When deleting `D` from `K₀`, if `y = walkOut K₀ x` is deleted (`D y = true`) while
`z = walkOut K₀ (M.t2 y)` survives (`D z = false`), then `walkOut K' x = z`. -/
private lemma walkOut_delete_skip {M : Map} (hM : M.IsClosed) (K₀ D : Fin M.F → Bool)
    (hK₀t2 : ∀ z, K₀ (M.t2 z) = K₀ z) (hDt2 : ∀ z, D (M.t2 z) = D z)
    (x : Fin M.F) (hx₀ : K₀ x = true) (hDx : D x = false)
    (hDy : D (walkOut M hM K₀ hK₀t2 ⟨x, hx₀⟩).1 = true)
    (hDz : D (walkOut M hM K₀ hK₀t2
      ⟨M.t2 (walkOut M hM K₀ hK₀t2 ⟨x, hx₀⟩).1,
        by rw [hK₀t2]; exact (walkOut M hM K₀ hK₀t2 ⟨x, hx₀⟩).2⟩).1 = false) :
    let K' := fun z => K₀ z && !D z
    have hK't2 : ∀ z, K' (M.t2 z) = K' z := fun z => by simp [K', hK₀t2, hDt2]
    let y := walkOut M hM K₀ hK₀t2 ⟨x, hx₀⟩
    (walkOut M hM K' hK't2 ⟨x, by simp [K', hx₀, hDx]⟩).1 =
      (walkOut M hM K₀ hK₀t2 ⟨M.t2 y.1, by rw [hK₀t2]; exact y.2⟩).1 := by
  intro K' hK't2 y
  let k₁ := walkOutSteps M hM K₀ ⟨x, hx₀⟩
  let y2 : { z // K₀ z = true } := ⟨M.t2 y.1, by rw [hK₀t2]; exact y.2⟩
  let k₂ := walkOutSteps M hM K₀ y2
  have hk₁ : 1 ≤ k₁ := walkOutSteps_pos hM K₀ ⟨x, hx₀⟩
  have hk₂ : 1 ≤ k₂ := walkOutSteps_pos hM K₀ y2
  have hvk₁ : M.vertexStep^[k₁] x = y2.1 := by
    have hk' : (k₁ - 1) + 1 = k₁ := by omega
    conv_lhs => rw [← hk', Function.iterate_succ_apply']
    rfl
  have hvk₂ : M.vertexStep^[k₂] y2.1 = M.t2 (walkOut M hM K₀ hK₀t2 y2).1 := by
    have hk' : (k₂ - 1) + 1 = k₂ := by omega
    conv_lhs => rw [← hk', Function.iterate_succ_apply']
    rfl
  have hvk12 : M.vertexStep^[k₁ + k₂] x = M.t2 (walkOut M hM K₀ hK₀t2 y2).1 := by
    rw [Nat.add_comm, Function.iterate_add_apply, hvk₁, hvk₂]
  have hsteps : walkOutSteps M hM K' ⟨x, by simp [K', hx₀, hDx]⟩ = k₁ + k₂ := by
    apply le_antisymm
    · apply Nat.find_min'
      refine ⟨by omega, ?_⟩
      change K' (M.vertexStep^[k₁ + k₂] x) = true
      rw [hvk12]
      have hK2 : K₀ (M.t2 (walkOut M hM K₀ hK₀t2 y2).1) = true := by rw [hK₀t2]; exact (walkOut M hM K₀ hK₀t2 y2).2
      have hD2 : D (M.t2 (walkOut M hM K₀ hK₀t2 y2).1) = false := by rw [hDt2]; exact hDz
      simp only [K', hK2, hD2, Bool.not_false, Bool.and_self]
    · by_contra hlt; push_neg at hlt
      let j := walkOutSteps M hM K' ⟨x, by simp [K', hx₀, hDx]⟩
      have hj1 : 1 ≤ j := walkOutSteps_pos hM K' ⟨x, by simp [K', hx₀, hDx]⟩
      have hhit : K' (M.vertexStep^[j] x) = true := walkOutSteps_hit hM K' ⟨x, by simp [K', hx₀, hDx]⟩
      have hjlt : j < k₁ + k₂ := hlt
      rcases lt_trichotomy j k₁ with hlt1 | heq1 | hgt1
      · have hmin := walkOutSteps_min hM K₀ ⟨x, hx₀⟩ hj1 hlt1
        simp [K', hmin] at hhit
      · rw [heq1, hvk₁] at hhit
        have hDy2 : D y2.1 = true := by dsimp only [y2]; rw [hDt2]; exact hDy
        simp [K', hDy2] at hhit
      · have hj_eq : j = (j - k₁) + k₁ := by omega
        have hstep : M.vertexStep^[j] x = M.vertexStep^[j - k₁] y2.1 := by
          conv_lhs => rw [hj_eq]
          rw [Function.iterate_add_apply, hvk₁]
        have hmin := walkOutSteps_min hM K₀ y2 (by omega : 1 ≤ j - k₁) (by omega : j - k₁ < k₂)
        rw [hstep] at hhit
        simp [K', hmin] at hhit
  show M.t1 (M.vertexStep^[walkOutSteps M hM K' ⟨x, _⟩ - 1] x) =
    M.t1 (M.vertexStep^[k₂ - 1] y2.1)
  rw [hsteps]
  have hsub : k₁ + k₂ - 1 = (k₂ - 1) + k₁ := by omega
  rw [hsub, Function.iterate_add_apply, hvk₁]

/-- Helper: given a `CutData M U` with `C.bCycle = B₁ ++ B₂` (`B₁ ≠ []`, `B₂ ≠ []`), subdividing
along a simple dual path from `B₁[0]` to `B₂[0]` and inserting the chord edges `γ_0, ..., γ_r`
produces `M'`, `K_plus`, and two chord arcs `C₁_arc` and `C₂_arc` splitting the boundary into
two cycles `B₁' ++ C₁_arc` and `B₂' ++ C₂_arc`. -/
private structure ChordSplitData {M : Map} {U : List PLetter} (C : CutData M U)
    (B₁ B₂ : List (Fin M.F)) (hbc : C.bCycle = B₁ ++ B₂) where
  M' : Map
  hM' : M'.IsClosed
  hminor : (graphOfMap M).HasMinor (graphOfMap M')
  heuler : M'.eulerChar = M.eulerChar
  hori : M'.IsOrientable ↔ M.IsOrientable
  M₁ : Map
  C₁ : CutData M₁ U
  heuler₁ : M₁.eulerChar = M.eulerChar
  emb₁ : Fin M.F → Fin M₁.F
  hemb₁_inj : Function.Injective emb₁
  hemb₁_t2 : ∀ u, M₁.t2 (emb₁ u) = emb₁ (M.t2 u)
  hemb₁_K : ∀ u, C₁.K (emb₁ u) = C.K u
  harcs₁ : C₁.arcs = C.arcs.map (List.map emb₁)
  r : ℕ
  hF' : M'.F = M₁.F + 4 * (r + 1)
  emb' : Fin M₁.F → Fin M'.F
  hemb'_val : ∀ u, (emb' u).1 = u.1
  ht0_emb' : ∀ u, M'.t0 (emb' u) = emb' (M₁.t0 u)
  ht2_emb' : ∀ u, M'.t2 (emb' u) = emb' (M₁.t2 u)
  hsameV_emb' : ∀ u v, M'.SameVertex (emb' u) (emb' v) ↔ M₁.SameVertex u v
  K_plus : Fin M'.F → Bool
  hKpt0 : ∀ z, K_plus (M'.t0 z) = K_plus z
  hKpt2 : ∀ z, K_plus (M'.t2 z) = K_plus z
  hKp_emb' : ∀ u, K_plus (emb' u) = C₁.K u
  hKp_new : ∀ z : Fin M'.F, M₁.F ≤ z.1 → K_plus z = true
  C₁_arc : List (Fin M'.F)
  C₂_arc : List (Fin M'.F)
  hC₁_len : C₁_arc.length = r + 1
  hC₂_eq : C₂_arc = (C₁_arc.map (fun z => M'.t0 (M'.t2 z))).reverse
  hC₁_new : ∀ z ∈ C₁_arc, M₁.F ≤ z.1
  hC₂_new : ∀ z ∈ C₂_arc, M₁.F ≤ z.1
  hC₁_nd : C₁_arc.Nodup
  hC₂_nd : C₂_arc.Nodup
  hC₁₂_disj : ∀ z ∈ C₁_arc, z ∉ C₂_arc
  hC_cover : ∀ z : Fin M'.F, M₁.F ≤ z.1 →
    (z ∈ C₁_arc ++ C₂_arc ∧ M'.t0 z ∉ C₁_arc ++ C₂_arc) ∨
    (z ∉ C₁_arc ++ C₂_arc ∧ M'.t0 z ∈ C₁_arc ++ C₂_arc)
  hcyc1_K : ∀ z ∈ B₁.map (emb' ∘ emb₁) ++ C₁_arc, K_plus z = true
  hcyc2_K : ∀ z ∈ B₂.map (emb' ∘ emb₁) ++ C₂_arc, K_plus z = true
  hcyc1_step : ∀ i : Fin (B₁.map (emb' ∘ emb₁) ++ C₁_arc).length,
    let cyc := B₁.map (emb' ∘ emb₁) ++ C₁_arc
    let z := cyc[i.1]'i.2
    let z' := cyc[(i.1 + 1) % cyc.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2))
    (walkOut M' hM' K_plus hKpt2 ⟨M'.t0 z, by rw [hKpt0]; exact hcyc1_K z (List.getElem_mem i.2)⟩).1 = z'
  hcyc2_step : ∀ i : Fin (B₂.map (emb' ∘ emb₁) ++ C₂_arc).length,
    let cyc := B₂.map (emb' ∘ emb₁) ++ C₂_arc
    let z := cyc[i.1]'i.2
    let z' := cyc[(i.1 + 1) % cyc.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2))
    (walkOut M' hM' K_plus hKpt2 ⟨M'.t0 z, by rw [hKpt0]; exact hcyc2_K z (List.getElem_mem i.2)⟩).1 = z'
  -- Every flag of `M'` is `inlStep M' K_plus`-connected to either `C₁_arc[0]` or `C₂_arc[0]`.
  hinl_two_comp : ∀ z : Fin M'.F,
    Relation.EqvGen (inlStep M' K_plus) z (C₁_arc[0]'(by rw [hC₁_len]; omega)) ∨
    Relation.EqvGen (inlStep M' K_plus) z (C₂_arc[0]'(by rw [hC₂_eq]; simp [hC₁_len]))
  -- Every flag in `cyc1` connects to `C₁_arc[0]` and every flag in `cyc2` connects to `C₂_arc[0]`.
  hcyc1_conn : ∀ z ∈ B₁.map (emb' ∘ emb₁) ++ C₁_arc,
    Relation.EqvGen (inlStep M' K_plus) z (C₁_arc[0]'(by rw [hC₁_len]; omega))
  hcyc2_conn : ∀ z ∈ B₂.map (emb' ∘ emb₁) ++ C₂_arc,
    Relation.EqvGen (inlStep M' K_plus) z (C₂_arc[0]'(by rw [hC₂_eq]; simp [hC₁_len]))
  -- Every `K_plus`-vertex is either a `C₁.K`-vertex (embedded) or one of `r` new subdivided vertices.
  wVert : Fin r → Fin M₁.F
  hwVert_all_notK : ∀ (t : Fin r) (u : Fin M₁.F), M₁.SameVertex u (wVert t) → C₁.K u = false
  hnew_vert : ∀ (z : Fin M'.F), M₁.F ≤ z.1 →
    (∃ (h1 : 0 < B₁.length), M'.SameVertex z (emb' (emb₁ (B₁[0]'h1)))) ∨
    (∃ (h2 : 0 < B₂.length), M'.SameVertex z (emb' (emb₁ (B₂[0]'h2)))) ∨
    (∃ t : Fin r, M'.SameVertex z (emb' (wVert t)))
  hKp_vert_cover : ∀ z : Fin M'.F, K_plus z = true →
    (∃ u : Fin M₁.F, C₁.K u = true ∧ M'.SameVertex z (emb' u)) ∨
    (∃ t : Fin r, M'.SameVertex z (emb' (wVert t)))

/-- Helper: `walkOut` moves along `inlStep`. -/
private lemma inlStep_of_walkOut {M : Map} (hM : M.IsClosed) (K : Fin M.F → Bool)
    (hKt2 : ∀ z, K (M.t2 z) = K z) (x : { z : Fin M.F // K z = true }) :
    Relation.EqvGen (inlStep M K) x.1 (walkOut M hM K hKt2 x).1 := by
  let k := walkOutSteps M hM K x
  have hk : 1 ≤ k := walkOutSteps_pos hM K x
  have hiter : ∀ j ≤ k - 1, Relation.EqvGen (inlStep M K) x.1 (M.vertexStep^[j] x.1) := by
    intro j hj
    induction j with
    | zero => exact Relation.EqvGen.refl _
    | succ j ih =>
      have h1 := ih (by omega)
      have hK_false : K (M.t1 (M.vertexStep^[j] x.1)) = false := by
        have hm := walkOutSteps_min hM K x (by omega : 1 ≤ j + 1) (by omega)
        rw [Function.iterate_succ_apply'] at hm
        change K (M.t2 (M.t1 (M.vertexStep^[j] x.1))) = false at hm
        rwa [hKt2] at hm
      rw [Function.iterate_succ_apply']
      have s1 : inlStep M K (M.vertexStep^[j] x.1) (M.t1 (M.vertexStep^[j] x.1)) := Or.inr (Or.inl rfl)
      have s2 : inlStep M K (M.t1 (M.vertexStep^[j] x.1)) (M.vertexStep (M.vertexStep^[j] x.1)) :=
        Or.inr (Or.inr ⟨hK_false, rfl⟩)
      exact Relation.EqvGen.trans _ _ _ h1
        (Relation.EqvGen.trans _ (M.t1 (M.vertexStep^[j] x.1)) _
          (Relation.EqvGen.rel _ _ s1) (Relation.EqvGen.rel _ _ s2))
  have slast : inlStep M K (M.vertexStep^[k - 1] x.1) (walkOut M hM K hKt2 x).1 := Or.inr (Or.inl rfl)
  exact Relation.EqvGen.trans _ (M.vertexStep^[k - 1] x.1) _ (hiter (k - 1) (le_refl _))
    (Relation.EqvGen.rel _ _ slast)

/-- Build `ChordSplitData` from `CutData M U` and a split `C.bCycle = B₁ ++ B₂` (`B₁, B₂ ≠ []`). -/
private lemma buildChordSplit {M : Map} {U : List PLetter} (C : CutData M U) (hU : U ≠ [])
    {B₁ B₂ : List (Fin M.F)} (hbc : C.bCycle = B₁ ++ B₂) (hB₁ : B₁ ≠ []) (hB₂ : B₂ ≠ []) :
    Nonempty (ChordSplitData C B₁ B₂ hbc) := by
  classical
  have hB₁_pos : 0 < B₁.length := List.length_pos_of_ne_nil hB₁
  have hB₂_pos : 0 < B₂.length := List.length_pos_of_ne_nil hB₂
  let u₀ := B₁[0]'hB₁_pos
  let v₀ := B₂[0]'hB₂_pos
  have hu₀_mem : u₀ ∈ C.bCycle := by rw [hbc]; exact List.mem_append_left _ (List.getElem_mem hB₁_pos)
  have hv₀_mem : v₀ ∈ C.bCycle := by rw [hbc]; exact List.mem_append_right _ (List.getElem_mem hB₂_pos)
  have huv_ne : u₀ ≠ v₀ := by
    have hnd : (B₁ ++ B₂).Nodup := by rw [← hbc]; exact C.hcycle_nd
    exact (List.nodup_append.mp hnd).2.2 u₀ (List.getElem_mem hB₁_pos) v₀ (List.getElem_mem hB₂_pos)
  obtain ⟨c, hc, _, hcinl⟩ := exists_normalized_slit_coloring C hU
  obtain ⟨es, hes, hnd_es⟩ := exists_simple_dualPath C hc u₀ v₀
  obtain ⟨S⟩ := subdivide_along_path hU C hc huv_ne (hcinl u₀ hu₀_mem) (hcinl v₀ hv₀_mem) es hes hnd_es
  obtain ⟨A⟩ := addChordEdges S.C₁.hM S.pairs
    (fun p hp => by obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hp; exact S.hpair_valid t ht)
    S.hpair_nd
  let r := es.length
  have hplen : S.pairs.length = r + 1 := S.hplen
  let M₁ := S.M₁
  let C₁ := S.C₁
  let M' := A.M'
  have hF' : M'.F = M₁.F + 4 * (r + 1) := by rw [A.hF, hplen]
  let emb' : Fin M₁.F → Fin M'.F := fun u => ⟨u.1, by omega⟩
  let gFlag : Fin (r + 1) → Fin 4 → Fin M'.F := fun t k => ⟨M₁.F + 4 * t.1 + k.1, by omega⟩
  let K_plus : Fin M'.F → Bool := fun z => if h : z.1 < M₁.F then C₁.K ⟨z.1, h⟩ else true
  have hKp_emb' : ∀ u : Fin M₁.F, K_plus (emb' u) = C₁.K u := fun u => by simp [K_plus, emb', u.2]
  have hKp_new : ∀ z : Fin M'.F, M₁.F ≤ z.1 → K_plus z = true := fun z hz => by
    simp [K_plus, Nat.not_lt.mpr hz]
  have hKp_g : ∀ (t : Fin (r + 1)) (k : Fin 4), K_plus (gFlag t k) = true := fun t k =>
    hKp_new _ (by dsimp only [gFlag]; omega)
  have hcases_M' : ∀ z : Fin M'.F, (∃ u : Fin M₁.F, z = emb' u) ∨
      ∃ (t : Fin (r + 1)) (k : Fin 4), z = gFlag t k := by
    intro z
    by_cases h : z.1 < M₁.F
    · exact Or.inl ⟨⟨z.1, h⟩, Fin.ext rfl⟩
    · right
      have hsub : z.1 - M₁.F < 4 * (r + 1) := by omega
      refine ⟨⟨(z.1 - M₁.F) / 4, by omega⟩, ⟨(z.1 - M₁.F) % 4, by omega⟩, Fin.ext ?_⟩
      simp only [gFlag]; omega
  have ht0_g : ∀ t : Fin (r + 1),
      M'.t0 (gFlag t 0) = gFlag t 1 ∧ M'.t0 (gFlag t 1) = gFlag t 0 ∧
      M'.t0 (gFlag t 2) = gFlag t 3 ∧ M'.t0 (gFlag t 3) = gFlag t 2 := fun t => by
    let t' : Fin S.pairs.length := ⟨t.1, by omega⟩
    exact ⟨A.ht0_g0 t', A.ht0_g1 t', A.ht0_g2 t', A.ht0_g3 t'⟩
  have ht2_g : ∀ t : Fin (r + 1),
      M'.t2 (gFlag t 0) = gFlag t 2 ∧ M'.t2 (gFlag t 1) = gFlag t 3 ∧
      M'.t2 (gFlag t 2) = gFlag t 0 ∧ M'.t2 (gFlag t 3) = gFlag t 1 := fun t => by
    let t' : Fin S.pairs.length := ⟨t.1, by omega⟩
    exact ⟨A.ht2_g0 t', A.ht2_g1 t', A.ht2_g2 t', A.ht2_g3 t'⟩
  have hKpt0 : ∀ z : Fin M'.F, K_plus (M'.t0 z) = K_plus z := by
    intro z
    rcases hcases_M' z with ⟨u, rfl⟩ | ⟨t, k, rfl⟩
    · rw [A.ht0_old u, hKp_emb', hKp_emb', C₁.hKt0]
    · rcases fin4_cases k with rfl | rfl | rfl | rfl
      · rw [(ht0_g t).1, hKp_g, hKp_g]
      · rw [(ht0_g t).2.1, hKp_g, hKp_g]
      · rw [(ht0_g t).2.2.1, hKp_g, hKp_g]
      · rw [(ht0_g t).2.2.2, hKp_g, hKp_g]
  have hKpt2 : ∀ z : Fin M'.F, K_plus (M'.t2 z) = K_plus z := by
    intro z
    rcases hcases_M' z with ⟨u, rfl⟩ | ⟨t, k, rfl⟩
    · rw [A.ht2_old u, hKp_emb', hKp_emb', C₁.hKt2]
    · rcases fin4_cases k with rfl | rfl | rfl | rfl
      · rw [(ht2_g t).1, hKp_g, hKp_g]
      · rw [(ht2_g t).2.1, hKp_g, hKp_g]
      · rw [(ht2_g t).2.2.1, hKp_g, hKp_g]
      · rw [(ht2_g t).2.2.2, hKp_g, hKp_g]
  let C₁_arc : List (Fin M'.F) := (List.finRange (r + 1)).reverse.map (fun t => gFlag t 1)
  let C₂_arc : List (Fin M'.F) := (List.finRange (r + 1)).map (fun t => gFlag t 2)
  have hC₁_len : C₁_arc.length = r + 1 := by simp [C₁_arc]
  have hC₂_len : C₂_arc.length = r + 1 := by simp [C₂_arc]
  have hC₂_eq : C₂_arc = (C₁_arc.map (fun z => M'.t0 (M'.t2 z))).reverse := by
    simp only [C₁_arc, C₂_arc, List.map_map, List.map_reverse, List.reverse_reverse]
    apply List.map_congr_left
    intro t _
    simp only [Function.comp_apply, (ht2_g t).2.1, (ht0_g t).2.2.2]
  have hgFlag_inj : ∀ {t₁ t₂ : Fin (r + 1)} {k₁ k₂ : Fin 4},
      gFlag t₁ k₁ = gFlag t₂ k₂ → t₁ = t₂ ∧ k₁ = k₂ := by
    intro t₁ t₂ k₁ k₂ h
    have hv := congrArg Fin.val h; simp only [gFlag] at hv
    exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  have hC₁_nd : C₁_arc.Nodup :=
    (List.nodup_reverse.mpr (List.nodup_finRange _)).map (fun _ _ h => (hgFlag_inj h).1)
  have hC₂_nd : C₂_arc.Nodup :=
    (List.nodup_finRange _).map (fun _ _ h => (hgFlag_inj h).1)
  have hC₁₂_disj : ∀ z ∈ C₁_arc, z ∉ C₂_arc := by
    intro z h1 h2
    simp only [C₁_arc, C₂_arc, List.mem_map, List.mem_reverse, List.mem_finRange, true_and] at h1 h2
    obtain ⟨t₁, rfl⟩ := h1; obtain ⟨t₂, h2⟩ := h2
    have := (hgFlag_inj h2).2; simp at this
  have hC_cover : ∀ z : Fin M'.F, M₁.F ≤ z.1 →
      (z ∈ C₁_arc ++ C₂_arc ∧ M'.t0 z ∉ C₁_arc ++ C₂_arc) ∨
      (z ∉ C₁_arc ++ C₂_arc ∧ M'.t0 z ∈ C₁_arc ++ C₂_arc) := by
    intro z hz
    rcases hcases_M' z with ⟨u, rfl⟩ | ⟨t, k, rfl⟩
    · simp [emb'] at hz; omega
    · have hnot : ∀ (t' : Fin (r + 1)) (k' : Fin 4), k' = 0 ∨ k' = 3 → gFlag t' k' ∉ C₁_arc ++ C₂_arc := by
        intro t' k' hk' hm
        rcases List.mem_append.mp hm with hm | hm
        · simp only [C₁_arc, List.mem_map, List.mem_reverse, List.mem_finRange, true_and] at hm
          obtain ⟨s, hs⟩ := hm; have := (hgFlag_inj hs).2; rcases hk' with rfl | rfl <;> simp at this
        · simp only [C₂_arc, List.mem_map, List.mem_finRange, true_and] at hm
          obtain ⟨s, hs⟩ := hm; have := (hgFlag_inj hs).2; rcases hk' with rfl | rfl <;> simp at this
      rcases fin4_cases k with rfl | rfl | rfl | rfl
      · right; refine ⟨hnot t 0 (Or.inl rfl), ?_⟩
        rw [(ht0_g t).1]; exact List.mem_append_left _ (by simp [C₁_arc])
      · left; refine ⟨List.mem_append_left _ (by simp [C₁_arc]), ?_⟩
        rw [(ht0_g t).2.1]; exact hnot t 0 (Or.inl rfl)
      · left; refine ⟨List.mem_append_right _ (by simp [C₂_arc]), ?_⟩
        rw [(ht0_g t).2.2.1]; exact hnot t 3 (Or.inr rfl)
      · right; refine ⟨hnot t 3 (Or.inr rfl), ?_⟩
        rw [(ht0_g t).2.2.2]; exact List.mem_append_right _ (by simp [C₂_arc])
  -- Lift `B₁`, `B₂` into `M₁` and `M'`.
  let B₁₁ := B₁.map S.emb
  let B₂₁ := B₂.map S.emb
  have hbc₁ : C₁.bCycle = B₁₁ ++ B₂₁ := by
    have hfl : C₁.arcs.flatten = C.bCycle.map S.emb := by
      have ha : C₁.arcs = C.arcs.map (List.map S.emb) := S.harcs
      rw [ha]; exact flatten_map_map S.emb C.arcs
    rw [CutData.bCycle, hfl, hbc, List.map_append]
  have hB₁₁_len : B₁₁.length = B₁.length := List.length_map _
  have hB₂₁_len : B₂₁.length = B₂.length := List.length_map _
  have hB₁_K : ∀ z ∈ B₁.map (emb' ∘ S.emb) ++ C₁_arc, K_plus z = true := by
    intro z hz
    rcases List.mem_append.mp hz with hm | hm
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hm
      rw [Function.comp_apply, hKp_emb', S.hemb_K]
      exact C.hcycle_K u (show u ∈ C.bCycle by rw [hbc]; exact List.mem_append_left _ hu)
    · simp only [C₁_arc, List.mem_map, List.mem_reverse, List.mem_finRange, true_and] at hm
      obtain ⟨t, rfl⟩ := hm; exact hKp_g t 1
  have hB₂_K : ∀ z ∈ B₂.map (emb' ∘ S.emb) ++ C₂_arc, K_plus z = true := by
    intro z hz
    rcases List.mem_append.mp hz with hm | hm
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hm
      rw [Function.comp_apply, hKp_emb', S.hemb_K]
      exact C.hcycle_K u (show u ∈ C.bCycle by rw [hbc]; exact List.mem_append_right _ hu)
    · simp only [C₂_arc, List.mem_map, List.mem_finRange, true_and] at hm
      obtain ⟨t, rfl⟩ := hm; exact hKp_g t 2
  have hno_mid_corner : ∀ (x : { z : Fin M₁.F // C₁.K z = true }) (y : Fin M₁.F),
      M₁.SameVertex x.1 y →
      (∀ t : Fin S.pairs.length, (0 < t.1 → y ≠ (S.pairs[t.1]'t.2).1 ∧ y ≠ M₁.t1 (S.pairs[t.1]'t.2).1) ∧
        (t.1 < r → y ≠ (S.pairs[t.1]'t.2).2 ∧ y ≠ M₁.t1 (S.pairs[t.1]'t.2).2)) := by
    intro x y hsv t
    have hx2 := x.2
    constructor
    · intro ht0
      have hm := S.hmid (t.1 - 1) (by omega)
      have hα_eq : (S.pairs[(t.1 - 1) + 1]'(by omega)).1 = (S.pairs[t.1]'t.2).1 := by
        congr 1; exact getElem_eq_of_eq _ _ (by omega)
      refine ⟨fun hy => ?_, fun hy => ?_⟩
      · have hsv_x : M₁.SameVertex x.1 (S.pairs[t.1 - 1]'(by omega)).2 :=
          hsv.trans (by rw [hy, ← hα_eq]; exact (hm.2.2.2.2.2.2 _).mpr (Or.inr (Or.inr (Or.inl rfl))))
        rcases (hm.2.2.2.2.2.2 x.1).mp hsv_x with h | h | h | h
        · rw [h, hm.1] at hx2; exact Bool.false_ne_true hx2
        · rw [h, hm.2.1] at hx2; exact Bool.false_ne_true hx2
        · rw [h, hm.2.2.1] at hx2; exact Bool.false_ne_true hx2
        · rw [h, hm.2.2.2.1] at hx2; exact Bool.false_ne_true hx2
      · have hsv_x : M₁.SameVertex x.1 (S.pairs[t.1 - 1]'(by omega)).2 :=
          hsv.trans (by rw [hy, ← hα_eq]; exact (hm.2.2.2.2.2.2 _).mpr (Or.inr (Or.inr (Or.inr rfl))))
        rcases (hm.2.2.2.2.2.2 x.1).mp hsv_x with h | h | h | h
        · rw [h, hm.1] at hx2; exact Bool.false_ne_true hx2
        · rw [h, hm.2.1] at hx2; exact Bool.false_ne_true hx2
        · rw [h, hm.2.2.1] at hx2; exact Bool.false_ne_true hx2
        · rw [h, hm.2.2.2.1] at hx2; exact Bool.false_ne_true hx2
    · intro htr
      have hm := S.hmid t.1 (by omega)
      refine ⟨fun hy => ?_, fun hy => ?_⟩
      · have hsv_x : M₁.SameVertex x.1 (S.pairs[t.1]'t.2).2 := by rwa [← hy]
        rcases (hm.2.2.2.2.2.2 x.1).mp hsv_x with h | h | h | h
        · rw [h, hm.1] at hx2; exact Bool.false_ne_true hx2
        · rw [h, hm.2.1] at hx2; exact Bool.false_ne_true hx2
        · rw [h, hm.2.2.1] at hx2; exact Bool.false_ne_true hx2
        · rw [h, hm.2.2.2.1] at hx2; exact Bool.false_ne_true hx2
      · have hsv_x : M₁.SameVertex x.1 (S.pairs[t.1]'t.2).2 :=
          hsv.trans (by rw [hy]; exact (M₁.sameVertex_t1 _).symm)
        rcases (hm.2.2.2.2.2.2 x.1).mp hsv_x with h | h | h | h
        · rw [h, hm.1] at hx2; exact Bool.false_ne_true hx2
        · rw [h, hm.2.1] at hx2; exact Bool.false_ne_true hx2
        · rw [h, hm.2.2.1] at hx2; exact Bool.false_ne_true hx2
        · rw [h, hm.2.2.2.1] at hx2; exact Bool.false_ne_true hx2
  -- Helper: trace `M'.vertexStep^[j] (emb' x)` for `x = M₁.t0 z` (`z ∈ C₁.bCycle`).
  have htrace_old : ∀ (z : Fin M₁.F) (hz : z ∈ C₁.bCycle),
      let x : { w // C₁.K w = true } := ⟨M₁.t0 z, by rw [C₁.hKt0]; exact C₁.hcycle_K z hz⟩
      let k := walkOutSteps M₁ C₁.hM C₁.K x
      let w := walkOut M₁ C₁.hM C₁.K C₁.hKt2 x
      (∀ j ≤ k - 1, M'.vertexStep^[j] (emb' x.1) = emb' (M₁.vertexStep^[j] x.1)) ∧
      (w.1 ≠ S.emb u₀ → w.1 ≠ S.emb v₀ →
        (walkOut M' A.hM' K_plus hKpt2 ⟨emb' x.1, by rw [hKp_emb']; exact x.2⟩).1 = emb' w.1) ∧
      (w.1 = S.emb u₀ →
        (walkOut M' A.hM' K_plus hKpt2 ⟨emb' x.1, by rw [hKp_emb']; exact x.2⟩).1 = gFlag ⟨0, by omega⟩ 2) ∧
      (w.1 = S.emb v₀ →
        (walkOut M' A.hM' K_plus hKpt2 ⟨emb' x.1, by rw [hKp_emb']; exact x.2⟩).1 = gFlag ⟨r, by omega⟩ 1) := by
    intro z hz x k w
    have hk : 1 ≤ k := walkOutSteps_pos C₁.hM C₁.K x
    have hnot_c : ∀ j < k - 1, ∀ t : Fin S.pairs.length,
        M₁.vertexStep^[j] x.1 ≠ (S.pairs[t.1]'t.2).1 ∧
        M₁.vertexStep^[j] x.1 ≠ M₁.t1 (S.pairs[t.1]'t.2).1 ∧
        M₁.vertexStep^[j] x.1 ≠ (S.pairs[t.1]'t.2).2 ∧
        M₁.vertexStep^[j] x.1 ≠ M₁.t1 (S.pairs[t.1]'t.2).2 := by
      intro j hj t
      have hsv_j : M₁.SameVertex x.1 (M₁.vertexStep^[j] x.1) := sameVertex_vertexStep_iter M₁ x.1 j
      have hmid_j := hno_mid_corner x (M₁.vertexStep^[j] x.1) hsv_j t
      have hne_end : ∀ (q : Fin M₁.F), q ∈ C₁.bCycle →
          M₁.vertexStep^[j] x.1 ≠ q ∧ M₁.vertexStep^[j] x.1 ≠ M₁.t1 q := by
        intro q hq
        constructor
        · intro heq
          cases j with
          | zero =>
            simp only [Function.iterate_zero, id_eq] at heq
            rcases C₁.hcycle_cover z (C₁.hcycle_K z hz) with ⟨_, hno⟩ | ⟨hno, _⟩
            · exact hno (by change M₁.t0 z ∈ C₁.bCycle; rw [show M₁.t0 z = q from heq]; exact hq)
            · exact hno hz
          | succ j' =>
            have hmin := walkOutSteps_min C₁.hM C₁.K x (by omega : 1 ≤ j' + 1) (show j' + 1 < k by omega)
            rw [heq, C₁.hcycle_K q hq] at hmin; cases hmin
        · intro heq
          have hhit_next : C₁.K (M₁.vertexStep^[j + 1] x.1) = true := by
            rw [Function.iterate_succ_apply']
            change C₁.K (M₁.t2 (M₁.t1 (M₁.vertexStep^[j] x.1))) = true
            rw [heq, C₁.hM.t1_t1, C₁.hKt2]; exact C₁.hcycle_K q hq
          have hmin := walkOutSteps_min C₁.hM C₁.K x (by omega : 1 ≤ j + 1) (show j + 1 < k by omega)
          rw [hmin] at hhit_next; cases hhit_next
      have hu0_mem₁ : S.emb u₀ ∈ C₁.bCycle := by rw [hbc₁]; exact List.mem_append_left _ (List.mem_map.mpr ⟨u₀, List.getElem_mem hB₁_pos, rfl⟩)
      have hv0_mem₁ : S.emb v₀ ∈ C₁.bCycle := by rw [hbc₁]; exact List.mem_append_right _ (List.mem_map.mpr ⟨v₀, List.getElem_mem hB₂_pos, rfl⟩)
      refine ⟨?_, ?_, ?_, ?_⟩
      · by_cases ht0 : t.1 = 0
        · have heq : (S.pairs[t.1]'t.2).1 = S.emb u₀ := (congrArg Prod.fst (getElem_eq_of_eq _ _ ht0)).trans S.hp0
          rw [heq]; exact (hne_end _ hu0_mem₁).1
        · exact (hmid_j.1 (by omega)).1
      · by_cases ht0 : t.1 = 0
        · have heq : (S.pairs[t.1]'t.2).1 = S.emb u₀ := (congrArg Prod.fst (getElem_eq_of_eq _ _ ht0)).trans S.hp0
          rw [heq]; exact (hne_end _ hu0_mem₁).2
        · exact (hmid_j.1 (by omega)).2
      · by_cases htr : t.1 = r
        · have heq : (S.pairs[t.1]'t.2).2 = S.emb v₀ := (congrArg Prod.snd (getElem_eq_of_eq _ _ htr)).trans S.hplast
          rw [heq]; exact (hne_end _ hv0_mem₁).1
        · exact (hmid_j.2 (by omega)).1
      · by_cases htr : t.1 = r
        · have heq : (S.pairs[t.1]'t.2).2 = S.emb v₀ := (congrArg Prod.snd (getElem_eq_of_eq _ _ htr)).trans S.hplast
          rw [heq]; exact (hne_end _ hv0_mem₁).2
        · exact (hmid_j.2 (by omega)).2
    have hiter : ∀ j ≤ k - 1, M'.vertexStep^[j] (emb' x.1) = emb' (M₁.vertexStep^[j] x.1) := by
      intro j hj
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
        change M'.t2 (M'.t1 (emb' (M₁.vertexStep^[j] x.1))) = emb' (M₁.t2 (M₁.t1 (M₁.vertexStep^[j] x.1)))
        rw [A.ht1_other _ (hnot_c j (by omega)), A.ht2_old]
    have hkm1_eq : M₁.vertexStep^[k - 1] x.1 = M₁.t1 w.1 := by
      show M₁.vertexStep^[k - 1] x.1 = M₁.t1 (M₁.t1 (M₁.vertexStep^[k - 1] x.1))
      rw [C₁.hM.t1_t1]
    have hsteps_eq : ∀ y : Fin M'.F, M'.t1 (emb' (M₁.vertexStep^[k - 1] x.1)) = y →
        K_plus y = true →
        (walkOut M' A.hM' K_plus hKpt2 ⟨emb' x.1, by rw [hKp_emb']; exact x.2⟩).1 = y := by
      intro y hy hKy
      let x' : { u // K_plus u = true } := ⟨emb' x.1, by rw [hKp_emb']; exact x.2⟩
      have hst : walkOutSteps M' A.hM' K_plus x' = k := by
        apply le_antisymm
        · apply Nat.find_min'
          refine ⟨hk, ?_⟩
          have hk' : (k - 1) + 1 = k := by omega
          conv_lhs => rw [← hk', Function.iterate_succ_apply']
          change K_plus (M'.t2 (M'.t1 (M'.vertexStep^[k - 1] (emb' x.1)))) = true
          rw [hiter (k - 1) (le_refl _), hy, hKpt2]; exact hKy
        · by_contra hlt; push_neg at hlt
          set j := walkOutSteps M' A.hM' K_plus x'
          have hj1 : 1 ≤ j := walkOutSteps_pos A.hM' K_plus x'
          have hhit := walkOutSteps_hit A.hM' K_plus x'
          rw [hiter j (by omega), hKp_emb'] at hhit
          have hmin := walkOutSteps_min C₁.hM C₁.K x hj1 hlt
          rw [hmin] at hhit; cases hhit
      show M'.t1 (M'.vertexStep^[walkOutSteps M' A.hM' K_plus x' - 1] (emb' x.1)) = y
      rw [hst, hiter (k - 1) (le_refl _), hy]
    refine ⟨hiter, ?_, ?_, ?_⟩
    · intro hwu hwv
      apply hsteps_eq (emb' w.1) _ (by rw [hKp_emb']; exact w.2)
      have hnot_last : ∀ t : Fin S.pairs.length,
          M₁.vertexStep^[k - 1] x.1 ≠ (S.pairs[t.1]'t.2).1 ∧
          M₁.vertexStep^[k - 1] x.1 ≠ M₁.t1 (S.pairs[t.1]'t.2).1 ∧
          M₁.vertexStep^[k - 1] x.1 ≠ (S.pairs[t.1]'t.2).2 ∧
          M₁.vertexStep^[k - 1] x.1 ≠ M₁.t1 (S.pairs[t.1]'t.2).2 := by
        intro t
        have hmid_k := hno_mid_corner x (M₁.vertexStep^[k - 1] x.1) (sameVertex_vertexStep_iter M₁ x.1 (k - 1)) t
        have hne_end : ∀ q : Fin M₁.F, q ∈ C₁.bCycle → w.1 ≠ q →
            M₁.vertexStep^[k - 1] x.1 ≠ q ∧ M₁.vertexStep^[k - 1] x.1 ≠ M₁.t1 q := by
          intro q hq hne
          refine ⟨?_, fun h => hne (C₁.hM.t1_injective (hkm1_eq.symm.trans h))⟩
          intro heq
          cases hk1 : k - 1 with
          | zero =>
            rw [hk1] at heq; simp only [Function.iterate_zero, id_eq] at heq
            rcases C₁.hcycle_cover z (C₁.hcycle_K z hz) with ⟨_, hno⟩ | ⟨hno, _⟩
            · exact hno (by change M₁.t0 z ∈ C₁.bCycle; rw [show M₁.t0 z = q from heq]; exact hq)
            · exact hno hz
          | succ m =>
            rw [hk1] at heq
            have hmin := walkOutSteps_min C₁.hM C₁.K x (by omega : 1 ≤ m + 1) (show m + 1 < k by omega)
            rw [heq, C₁.hcycle_K q hq] at hmin; cases hmin
        have hu0_mem₁ : S.emb u₀ ∈ C₁.bCycle := by rw [hbc₁]; exact List.mem_append_left _ (List.mem_map.mpr ⟨u₀, List.getElem_mem hB₁_pos, rfl⟩)
        have hv0_mem₁ : S.emb v₀ ∈ C₁.bCycle := by rw [hbc₁]; exact List.mem_append_right _ (List.mem_map.mpr ⟨v₀, List.getElem_mem hB₂_pos, rfl⟩)
        refine ⟨?_, ?_, ?_, ?_⟩
        · by_cases ht0 : t.1 = 0
          · rw [(congrArg Prod.fst (getElem_eq_of_eq _ _ ht0)).trans S.hp0]; exact (hne_end _ hu0_mem₁ hwu).1
          · exact (hmid_k.1 (by omega)).1
        · by_cases ht0 : t.1 = 0
          · rw [(congrArg Prod.fst (getElem_eq_of_eq _ _ ht0)).trans S.hp0]; exact (hne_end _ hu0_mem₁ hwu).2
          · exact (hmid_k.1 (by omega)).2
        · by_cases htr : t.1 = r
          · rw [(congrArg Prod.snd (getElem_eq_of_eq _ _ htr)).trans S.hplast]; exact (hne_end _ hv0_mem₁ hwv).1
          · exact (hmid_k.2 (by omega)).1
        · by_cases htr : t.1 = r
          · rw [(congrArg Prod.snd (getElem_eq_of_eq _ _ htr)).trans S.hplast]; exact (hne_end _ hv0_mem₁ hwv).2
          · exact (hmid_k.2 (by omega)).2
      exact (A.ht1_other _ hnot_last).trans (congrArg emb' rfl)
    · intro hwu
      apply hsteps_eq (gFlag ⟨0, by omega⟩ 2) _ (hKp_g _ _)
      rw [hkm1_eq, hwu, ← S.hp0]
      exact A.ht1_t1a ⟨0, by omega⟩
    · intro hwv
      apply hsteps_eq (gFlag ⟨r, by omega⟩ 1) _ (hKp_g _ _)
      rw [hkm1_eq, hwv, ← S.hplast]
      exact A.ht1_t1b ⟨r, by omega⟩
  -- Helper: `walkOut` along `C₁_arc` and `C₂_arc`.
  have hwo_g0_0 : (walkOut M' A.hM' K_plus hKpt2 ⟨gFlag ⟨0, by omega⟩ 0, hKp_g _ _⟩).1 = emb' (S.emb u₀) := by
    let x' : { z // K_plus z = true } := ⟨gFlag ⟨0, by omega⟩ 0, hKp_g _ _⟩
    have ht1 : M'.t1 (gFlag ⟨0, by omega⟩ 0) = emb' (S.emb u₀) :=
      (A.ht1_g0 ⟨0, by omega⟩).trans (Fin.ext (by simp [emb', S.hp0]))
    have hK_u0 : K_plus (emb' (S.emb u₀)) = true := by
      rw [hKp_emb', S.hemb_K]; exact C.hcycle_K u₀ hu₀_mem
    have hst : walkOutSteps M' A.hM' K_plus x' = 1 := by
      apply le_antisymm
      · apply Nat.find_min'
        refine ⟨le_refl 1, ?_⟩
        change K_plus (M'.t2 (M'.t1 (gFlag ⟨0, by omega⟩ 0))) = true
        rw [ht1, hKpt2]; exact hK_u0
      · exact walkOutSteps_pos A.hM' K_plus x'
    show M'.t1 (M'.vertexStep^[walkOutSteps M' A.hM' K_plus x' - 1] (gFlag ⟨0, by omega⟩ 0)) = _
    rw [hst]; simpa using ht1
  have hwo_gr_3 : (walkOut M' A.hM' K_plus hKpt2 ⟨gFlag ⟨r, by omega⟩ 3, hKp_g _ _⟩).1 = emb' (S.emb v₀) := by
    let x' : { z // K_plus z = true } := ⟨gFlag ⟨r, by omega⟩ 3, hKp_g _ _⟩
    have ht1 : M'.t1 (gFlag ⟨r, by omega⟩ 3) = emb' (S.emb v₀) := by
      refine (A.ht1_g3 ⟨r, by omega⟩).trans ?_
      apply Fin.ext; dsimp only [emb', r]; rw [S.hplast]
    have hK_v0 : K_plus (emb' (S.emb v₀)) = true := by
      rw [hKp_emb', S.hemb_K]; exact C.hcycle_K v₀ hv₀_mem
    have hst : walkOutSteps M' A.hM' K_plus x' = 1 := by
      apply le_antisymm
      · refine Nat.find_min' _ ⟨le_refl 1, ?_⟩
        change K_plus (M'.t2 (M'.t1 (gFlag ⟨r, by omega⟩ 3))) = true
        rw [ht1, hKpt2]; exact hK_v0
      · exact walkOutSteps_pos A.hM' K_plus x'
    show M'.t1 (M'.vertexStep^[walkOutSteps M' A.hM' K_plus x' - 1] (gFlag ⟨r, by omega⟩ 3)) = _
    rw [hst]; simpa using ht1
  have hwo_mid1 : ∀ (t : ℕ) (ht : t < r),
      (walkOut M' A.hM' K_plus hKpt2 ⟨gFlag ⟨t + 1, by omega⟩ 0, hKp_g _ _⟩).1 = gFlag ⟨t, by omega⟩ 1 := by
    intro t ht
    have hm := S.hmid t (by omega)
    let x' : { z // K_plus z = true } := ⟨gFlag ⟨t + 1, by omega⟩ 0, hKp_g _ _⟩
    have hv1 : M'.vertexStep (gFlag ⟨t + 1, by omega⟩ 0) = emb' (M₁.t1 (S.pairs[t]'(by omega)).2) := by
      change M'.t2 (M'.t1 (gFlag ⟨t + 1, by omega⟩ 0)) = _
      have hg0 : gFlag ⟨t + 1, by omega⟩ 0 = ⟨M₁.F + 4 * (t + 1), by omega⟩ := Fin.ext (by dsimp only [gFlag]; omega)
      rw [hg0, A.ht1_g0 ⟨t + 1, by omega⟩, A.ht2_old]
      exact congrArg emb' (by rw [← hm.2.2.2.2.1, C₁.hM.t2_t2])
    have ht1_v1 : M'.t1 (emb' (M₁.t1 (S.pairs[t]'(by omega)).2)) = gFlag ⟨t, by omega⟩ 1 :=
      A.ht1_t1b ⟨t, by omega⟩
    have hK_v1 : K_plus (emb' (M₁.t1 (S.pairs[t]'(by omega)).2)) = false := by
      rw [hKp_emb']; exact hm.2.1
    have hst : walkOutSteps M' A.hM' K_plus x' = 2 := by
      apply le_antisymm
      · unfold walkOutSteps
        refine Nat.find_min' _ ⟨by omega, ?_⟩
        show K_plus (M'.vertexStep (M'.vertexStep (gFlag ⟨t + 1, by omega⟩ 0))) = true
        rw [hv1]; change K_plus (M'.t2 (M'.t1 _)) = true
        rw [ht1_v1, hKpt2]; exact hKp_g _ _
      · have hpos : 1 ≤ walkOutSteps M' A.hM' K_plus x' := walkOutSteps_pos A.hM' K_plus x'
        by_contra hlt; push_neg at hlt
        have heq1 : walkOutSteps M' A.hM' K_plus x' = 1 := by omega
        have hhit := walkOutSteps_hit A.hM' K_plus x'
        rw [heq1, Function.iterate_one, hv1, hK_v1] at hhit; cases hhit
    show M'.t1 (M'.vertexStep^[walkOutSteps M' A.hM' K_plus x' - 1] (gFlag ⟨t + 1, by omega⟩ 0)) = _
    rw [hst]; simp only [Nat.reduceSub, Function.iterate_one, hv1, ht1_v1]
  have hwo_mid2 : ∀ (t : ℕ) (ht : t < r),
      (walkOut M' A.hM' K_plus hKpt2 ⟨gFlag ⟨t, by omega⟩ 3, hKp_g _ _⟩).1 = gFlag ⟨t + 1, by omega⟩ 2 := by
    intro t ht
    have hm := S.hmid t (by omega)
    let x' : { z // K_plus z = true } := ⟨gFlag ⟨t, by omega⟩ 3, hKp_g _ _⟩
    have hv1 : M'.vertexStep (gFlag ⟨t, by omega⟩ 3) = emb' (M₁.t1 (S.pairs[t + 1]'(by omega)).1) := by
      change M'.t2 (M'.t1 (gFlag ⟨t, by omega⟩ 3)) = _
      have hg3 : gFlag ⟨t, by omega⟩ 3 = ⟨M₁.F + 4 * t + 3, by omega⟩ := Fin.ext (by dsimp only [gFlag]; omega)
      rw [hg3, A.ht1_g3 ⟨t, by omega⟩, A.ht2_old]
      exact congrArg emb' hm.2.2.2.2.2.1
    have ht1_v1 : M'.t1 (emb' (M₁.t1 (S.pairs[t + 1]'(by omega)).1)) = gFlag ⟨t + 1, by omega⟩ 2 :=
      A.ht1_t1a ⟨t + 1, by omega⟩
    have hK_v1 : K_plus (emb' (M₁.t1 (S.pairs[t + 1]'(by omega)).1)) = false := by
      rw [hKp_emb']; exact hm.2.2.2.1
    have hst : walkOutSteps M' A.hM' K_plus x' = 2 := by
      apply le_antisymm
      · unfold walkOutSteps
        refine Nat.find_min' _ ⟨by omega, ?_⟩
        show K_plus (M'.vertexStep (M'.vertexStep (gFlag ⟨t, by omega⟩ 3))) = true
        rw [hv1]; change K_plus (M'.t2 (M'.t1 _)) = true
        rw [ht1_v1, hKpt2]; exact hKp_g _ _
      · have hpos : 1 ≤ walkOutSteps M' A.hM' K_plus x' := walkOutSteps_pos A.hM' K_plus x'
        by_contra hlt; push_neg at hlt
        have heq1 : walkOutSteps M' A.hM' K_plus x' = 1 := by omega
        have hhit := walkOutSteps_hit A.hM' K_plus x'
        rw [heq1, Function.iterate_one, hv1, hK_v1] at hhit; cases hhit
    show M'.t1 (M'.vertexStep^[walkOutSteps M' A.hM' K_plus x' - 1] (gFlag ⟨t, by omega⟩ 3)) = _
    rw [hst]; simp only [Nat.reduceSub, Function.iterate_one, hv1, ht1_v1]
  -- Prove `hcyc1_step` and `hcyc2_step`!
  have hC₁_get : ∀ (j : ℕ) (hj : j < r + 1), C₁_arc[j]'(by rw [hC₁_len]; exact hj) = gFlag ⟨r - j, by omega⟩ 1 := by
    intro j hj
    dsimp only [C₁_arc]
    rw [List.getElem_map, List.getElem_reverse, List.getElem_finRange]
    exact congrArg (fun a => gFlag a 1) (Fin.ext (by change (List.finRange (r + 1)).length - 1 - j = r - j; rw [List.length_finRange]; omega))
  have hC₂_get : ∀ (j : ℕ) (hj : j < r + 1), C₂_arc[j]'(by rw [hC₂_len]; exact hj) = gFlag ⟨j, hj⟩ 2 := by
    intro j hj
    simp only [C₂_arc, List.getElem_map, List.getElem_finRange]
    rfl
  have hcyc1_step : ∀ i : Fin (B₁.map (emb' ∘ S.emb) ++ C₁_arc).length,
      let cyc := B₁.map (emb' ∘ S.emb) ++ C₁_arc
      let z := cyc[i.1]'i.2
      let z' := cyc[(i.1 + 1) % cyc.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2))
      (walkOut M' A.hM' K_plus hKpt2 ⟨M'.t0 z, by rw [hKpt0]; exact hB₁_K z (List.getElem_mem i.2)⟩).1 = z' := by
    intro i
    have hclen : (B₁.map (emb' ∘ S.emb) ++ C₁_arc).length = B₁.length + (r + 1) := by
      simp [hC₁_len]
    by_cases hi : i.1 < B₁.length
    · have hget1 : (B₁.map (emb' ∘ S.emb) ++ C₁_arc)[i.1]'i.2 = emb' (S.emb (B₁[i.1]'hi)) := by
        rw [List.getElem_append_left (by simp [hi]), List.getElem_map]; rfl
      have hmem1 : S.emb (B₁[i.1]'hi) ∈ C₁.bCycle := by
        rw [hbc₁]; exact List.mem_append_left _ (List.mem_map.mpr ⟨_, List.getElem_mem hi, rfl⟩)
      have htr := htrace_old (S.emb (B₁[i.1]'hi)) hmem1
      have harg : (⟨M'.t0 ((B₁.map (emb' ∘ S.emb) ++ C₁_arc)[i.1]'i.2), by rw [hKpt0]; exact hB₁_K _ (List.getElem_mem i.2)⟩ : { z // K_plus z = true }) =
          ⟨emb' (M₁.t0 (S.emb (B₁[i.1]'hi))), by rw [hKp_emb', C₁.hKt0]; exact C₁.hcycle_K _ hmem1⟩ :=
        Subtype.ext (by change M'.t0 _ = _; rw [hget1]; exact A.ht0_old _)
      have hbc₁_len' : C₁.bCycle.length = B₁.length + B₂.length := by
        rw [hbc₁, List.length_append, hB₁₁_len, hB₂₁_len]
      have hbc_idx : i.1 < C₁.bCycle.length := by omega
      have hget_bc : C₁.bCycle[i.1]'hbc_idx = S.emb (B₁[i.1]'hi) := by
        simp only [hbc₁, List.getElem_append_left (by rw [hB₁₁_len]; exact hi), B₁₁, List.getElem_map]
      have hwo_C1 : (walkOut M₁ C₁.hM C₁.K C₁.hKt2
            ⟨M₁.t0 (S.emb (B₁[i.1]'hi)), by rw [C₁.hKt0]; exact C₁.hcycle_K _ hmem1⟩).1 =
          C₁.bCycle[(i.1 + 1) % C₁.bCycle.length]'(Nat.mod_lt _ (by omega)) := by
        have h := C₁.walkOut_bCycle_step ⟨i.1, hbc_idx⟩
        have ha : (⟨M₁.t0 (S.emb (B₁[i.1]'hi)), by rw [C₁.hKt0]; exact C₁.hcycle_K _ hmem1⟩ : { z // C₁.K z = true }) =
            ⟨M₁.t0 (C₁.bCycle[i.1]'hbc_idx), by rw [C₁.hKt0]; exact C₁.hcycle_K _ (List.getElem_mem hbc_idx)⟩ :=
          Subtype.ext (congrArg M₁.t0 hget_bc.symm)
        rw [ha]; exact h
      have hmod1 : (i.1 + 1) % (B₁.map (emb' ∘ S.emb) ++ C₁_arc).length = i.1 + 1 :=
        Nat.mod_eq_of_lt (by omega)
      have hnd_all : (B₁ ++ B₂).Nodup := by rw [← hbc]; exact C.hcycle_nd
      by_cases hilast : i.1 + 1 < B₁.length
      · have hwo_val : (walkOut M₁ C₁.hM C₁.K C₁.hKt2
            ⟨M₁.t0 (S.emb (B₁[i.1]'hi)), by rw [C₁.hKt0]; exact C₁.hcycle_K _ hmem1⟩).1 =
            S.emb (B₁[i.1 + 1]'hilast) := by
          rw [hwo_C1]
          have hlt_bc : i.1 + 1 < C₁.bCycle.length := by omega
          rw [getElem_eq_of_eq _ hlt_bc (Nat.mod_eq_of_lt hlt_bc)]
          simp only [hbc₁, List.getElem_append_left (by rw [hB₁₁_len]; exact hilast), B₁₁, List.getElem_map]
        have hne_u : S.emb (B₁[i.1 + 1]'hilast) ≠ S.emb u₀ := fun h => by
          have heq := S.hemb_inj h
          have hnd1 : B₁.Nodup := (List.nodup_append.mp hnd_all).1
          have hfin := List.nodup_iff_injective_getElem.mp hnd1
            (a₁ := ⟨i.1 + 1, hilast⟩) (a₂ := ⟨0, hB₁_pos⟩) heq
          have hv := congrArg Fin.val hfin; simp at hv
        have hne_v : S.emb (B₁[i.1 + 1]'hilast) ≠ S.emb v₀ := fun h => by
          have heq := S.hemb_inj h
          exact (List.nodup_append.mp hnd_all).2.2 _ (List.getElem_mem hilast) _ (List.getElem_mem hB₂_pos) heq
        dsimp only
        rw [harg, htr.2.1 (by rw [hwo_val]; exact hne_u) (by rw [hwo_val]; exact hne_v), hwo_val]
        refine Eq.symm ((getElem_eq_of_eq _ (by omega) hmod1).trans ?_)
        rw [List.getElem_append_left (by simp [hilast]), List.getElem_map]; rfl
      · have hieq : i.1 + 1 = B₁.length := by omega
        have hwo_val : (walkOut M₁ C₁.hM C₁.K C₁.hKt2
            ⟨M₁.t0 (S.emb (B₁[i.1]'hi)), by rw [C₁.hKt0]; exact C₁.hcycle_K _ hmem1⟩).1 = S.emb v₀ := by
          rw [hwo_C1]
          have hlt_bc : i.1 + 1 < C₁.bCycle.length := by omega
          rw [getElem_eq_of_eq _ hlt_bc (Nat.mod_eq_of_lt hlt_bc)]
          simp only [hbc₁]
          rw [List.getElem_append_right (by rw [hB₁₁_len]; omega)]
          simp only [hB₁₁_len, hieq, Nat.sub_self, B₂₁, List.getElem_map, v₀]
        dsimp only
        rw [harg, htr.2.2.2 hwo_val]
        refine Eq.symm ((getElem_eq_of_eq _ (by omega) hmod1).trans ?_)
        rw [List.getElem_append_right (by simp; omega)]
        have h0 : (i.1 + 1) - (B₁.map (emb' ∘ S.emb)).length = 0 := by simp; omega
        refine (getElem_eq_of_eq _ (by rw [hC₁_len]; omega) h0).trans ?_
        simpa using hC₁_get 0 (by omega)
    · let j := i.1 - B₁.length
      have hj : j < r + 1 := by omega
      have hget1 : (B₁.map (emb' ∘ S.emb) ++ C₁_arc)[i.1]'i.2 = gFlag ⟨r - j, by omega⟩ 1 := by
        rw [List.getElem_append_right (by simp; omega)]
        exact (getElem_eq_of_eq _ (by rw [hC₁_len]; exact hj) (by simp [j])).trans (hC₁_get j hj)
      have harg : (⟨M'.t0 ((B₁.map (emb' ∘ S.emb) ++ C₁_arc)[i.1]'i.2), by rw [hKpt0]; exact hB₁_K _ (List.getElem_mem i.2)⟩ : { z // K_plus z = true }) =
          ⟨gFlag ⟨r - j, by omega⟩ 0, hKp_g _ _⟩ :=
        Subtype.ext (by change M'.t0 _ = _; rw [hget1]; exact (ht0_g ⟨r - j, by omega⟩).2.1)
      by_cases hjr : j < r
      · have hmod : (i.1 + 1) % (B₁.map (emb' ∘ S.emb) ++ C₁_arc).length = i.1 + 1 :=
          Nat.mod_eq_of_lt (by omega)
        have hrj : r - j = (r - j - 1) + 1 := by omega
        have harg2 : (⟨gFlag ⟨r - j, by omega⟩ 0, hKp_g _ _⟩ : { z // K_plus z = true }) =
            ⟨gFlag ⟨(r - j - 1) + 1, by omega⟩ 0, hKp_g _ _⟩ :=
          Subtype.ext (congrArg (fun a => gFlag a 0) (Fin.ext hrj))
        dsimp only
        rw [harg, harg2, hwo_mid1 (r - j - 1) (by omega)]
        refine Eq.symm ((getElem_eq_of_eq _ (by omega) hmod).trans ?_)
        rw [List.getElem_append_right (by simp; omega)]
        have hj1 : i.1 + 1 - (B₁.map (emb' ∘ S.emb)).length = j + 1 := by simp only [List.length_map, j]; omega
        refine (getElem_eq_of_eq _ (by rw [hC₁_len]; omega) hj1).trans ?_
        rw [hC₁_get (j + 1) (by omega)]
        exact congrArg (fun a => gFlag a 1) (Fin.ext (by dsimp only; omega))
      · have hjeq : j = r := by omega
        have hmod : (i.1 + 1) % (B₁.map (emb' ∘ S.emb) ++ C₁_arc).length = 0 := by
          have : i.1 + 1 = (B₁.map (emb' ∘ S.emb) ++ C₁_arc).length := by omega
          rw [this, Nat.mod_self]
        have harg2 : (⟨gFlag ⟨r - j, by omega⟩ 0, hKp_g _ _⟩ : { z // K_plus z = true }) =
            ⟨gFlag ⟨0, by omega⟩ 0, hKp_g _ _⟩ :=
          Subtype.ext (congrArg (fun a => gFlag a 0) (Fin.ext (by dsimp only; omega)))
        dsimp only
        rw [harg, harg2, hwo_g0_0]
        refine Eq.symm ((getElem_eq_of_eq _ (by omega) hmod).trans ?_)
        rw [List.getElem_append_left (by simp [hB₁_pos]), List.getElem_map]; rfl
  have hcyc2_step : ∀ i : Fin (B₂.map (emb' ∘ S.emb) ++ C₂_arc).length,
      let cyc := B₂.map (emb' ∘ S.emb) ++ C₂_arc
      let z := cyc[i.1]'i.2
      let z' := cyc[(i.1 + 1) % cyc.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2))
      (walkOut M' A.hM' K_plus hKpt2 ⟨M'.t0 z, by rw [hKpt0]; exact hB₂_K z (List.getElem_mem i.2)⟩).1 = z' := by
    intro i
    have hclen : (B₂.map (emb' ∘ S.emb) ++ C₂_arc).length = B₂.length + (r + 1) := by
      simp [hC₂_len]
    by_cases hi : i.1 < B₂.length
    · have hget1 : (B₂.map (emb' ∘ S.emb) ++ C₂_arc)[i.1]'i.2 = emb' (S.emb (B₂[i.1]'hi)) := by
        rw [List.getElem_append_left (by simp [hi]), List.getElem_map]; rfl
      have hmem1 : S.emb (B₂[i.1]'hi) ∈ C₁.bCycle := by
        rw [hbc₁]; exact List.mem_append_right _ (List.mem_map.mpr ⟨_, List.getElem_mem hi, rfl⟩)
      have htr := htrace_old (S.emb (B₂[i.1]'hi)) hmem1
      have harg : (⟨M'.t0 ((B₂.map (emb' ∘ S.emb) ++ C₂_arc)[i.1]'i.2), by rw [hKpt0]; exact hB₂_K _ (List.getElem_mem i.2)⟩ : { z // K_plus z = true }) =
          ⟨emb' (M₁.t0 (S.emb (B₂[i.1]'hi))), by rw [hKp_emb', C₁.hKt0]; exact C₁.hcycle_K _ hmem1⟩ :=
        Subtype.ext (by change M'.t0 _ = _; rw [hget1]; exact A.ht0_old _)
      have hbc₁_len' : C₁.bCycle.length = B₁.length + B₂.length := by
        rw [hbc₁, List.length_append, hB₁₁_len, hB₂₁_len]
      have hbc_idx : B₁.length + i.1 < C₁.bCycle.length := by omega
      have hget_bc : C₁.bCycle[B₁.length + i.1]'hbc_idx = S.emb (B₂[i.1]'hi) := by
        simp only [hbc₁, List.getElem_append_right (by rw [hB₁₁_len]; exact Nat.le_add_right _ _ : B₁₁.length ≤ B₁.length + i.1),
          hB₁₁_len, Nat.add_sub_cancel_left, B₂₁, List.getElem_map]
      have hwo_C1 : (walkOut M₁ C₁.hM C₁.K C₁.hKt2
            ⟨M₁.t0 (S.emb (B₂[i.1]'hi)), by rw [C₁.hKt0]; exact C₁.hcycle_K _ hmem1⟩).1 =
          C₁.bCycle[(B₁.length + i.1 + 1) % C₁.bCycle.length]'(Nat.mod_lt _ (by omega)) := by
        have h := C₁.walkOut_bCycle_step ⟨B₁.length + i.1, hbc_idx⟩
        have ha : (⟨M₁.t0 (S.emb (B₂[i.1]'hi)), by rw [C₁.hKt0]; exact C₁.hcycle_K _ hmem1⟩ : { z // C₁.K z = true }) =
            ⟨M₁.t0 (C₁.bCycle[B₁.length + i.1]'hbc_idx), by rw [C₁.hKt0]; exact C₁.hcycle_K _ (List.getElem_mem hbc_idx)⟩ :=
          Subtype.ext (congrArg M₁.t0 hget_bc.symm)
        rw [ha]; exact h
      have hmod1 : (i.1 + 1) % (B₂.map (emb' ∘ S.emb) ++ C₂_arc).length = i.1 + 1 :=
        Nat.mod_eq_of_lt (by omega)
      have hnd_all : (B₁ ++ B₂).Nodup := by rw [← hbc]; exact C.hcycle_nd
      by_cases hilast : i.1 + 1 < B₂.length
      · have hwo_val : (walkOut M₁ C₁.hM C₁.K C₁.hKt2
            ⟨M₁.t0 (S.emb (B₂[i.1]'hi)), by rw [C₁.hKt0]; exact C₁.hcycle_K _ hmem1⟩).1 =
            S.emb (B₂[i.1 + 1]'hilast) := by
          rw [hwo_C1]
          have hlt_bc : B₁.length + i.1 + 1 < C₁.bCycle.length := by omega
          rw [getElem_eq_of_eq _ hlt_bc (Nat.mod_eq_of_lt hlt_bc)]
          simp only [hbc₁, List.getElem_append_right (by rw [hB₁₁_len]; omega : B₁₁.length ≤ B₁.length + i.1 + 1),
            hB₁₁_len, B₂₁, List.getElem_map]
          congr 1; exact getElem_eq_of_eq _ hilast (by omega)
        have hne_u : S.emb (B₂[i.1 + 1]'hilast) ≠ S.emb u₀ := fun h => by
          have heq := S.hemb_inj h
          exact (List.nodup_append.mp hnd_all).2.2 _ (List.getElem_mem hB₁_pos) _ (List.getElem_mem hilast) heq.symm
        have hne_v : S.emb (B₂[i.1 + 1]'hilast) ≠ S.emb v₀ := fun h => by
          have heq := S.hemb_inj h
          have hnd2 : B₂.Nodup := (List.nodup_append.mp hnd_all).2.1
          have hfin := List.nodup_iff_injective_getElem.mp hnd2
            (a₁ := ⟨i.1 + 1, hilast⟩) (a₂ := ⟨0, hB₂_pos⟩) heq
          have hv := congrArg Fin.val hfin; simp at hv
        dsimp only
        rw [harg, htr.2.1 (by rw [hwo_val]; exact hne_u) (by rw [hwo_val]; exact hne_v), hwo_val]
        refine Eq.symm ((getElem_eq_of_eq _ (by omega) hmod1).trans ?_)
        rw [List.getElem_append_left (by simp [hilast]), List.getElem_map]; rfl
      · have hieq : i.1 + 1 = B₂.length := by omega
        have hwo_val : (walkOut M₁ C₁.hM C₁.K C₁.hKt2
            ⟨M₁.t0 (S.emb (B₂[i.1]'hi)), by rw [C₁.hKt0]; exact C₁.hcycle_K _ hmem1⟩).1 = S.emb u₀ := by
          rw [hwo_C1]
          have hmod0 : (B₁.length + i.1 + 1) % C₁.bCycle.length = 0 := by
            have : B₁.length + i.1 + 1 = C₁.bCycle.length := by omega
            rw [this, Nat.mod_self]
          rw [getElem_eq_of_eq _ (by omega) hmod0]
          simp only [hbc₁, List.getElem_append_left (by rw [hB₁₁_len]; exact hB₁_pos), B₁₁, List.getElem_map, u₀]
        dsimp only
        rw [harg, htr.2.2.1 hwo_val]
        refine Eq.symm ((getElem_eq_of_eq _ (by omega) hmod1).trans ?_)
        rw [List.getElem_append_right (by simp; omega)]
        have h0 : (i.1 + 1) - (B₂.map (emb' ∘ S.emb)).length = 0 := by simp; omega
        exact (getElem_eq_of_eq _ (by rw [hC₂_len]; omega) h0).trans (hC₂_get 0 (by omega))
    · let j := i.1 - B₂.length
      have hj : j < r + 1 := by omega
      have hget1 : (B₂.map (emb' ∘ S.emb) ++ C₂_arc)[i.1]'i.2 = gFlag ⟨j, hj⟩ 2 := by
        rw [List.getElem_append_right (by simp; omega)]
        exact (getElem_eq_of_eq _ (by rw [hC₂_len]; exact hj) (by simp [j])).trans (hC₂_get j hj)
      have harg : (⟨M'.t0 ((B₂.map (emb' ∘ S.emb) ++ C₂_arc)[i.1]'i.2), by rw [hKpt0]; exact hB₂_K _ (List.getElem_mem i.2)⟩ : { z // K_plus z = true }) =
          ⟨gFlag ⟨j, hj⟩ 3, hKp_g _ _⟩ :=
        Subtype.ext (by change M'.t0 _ = _; rw [hget1]; exact (ht0_g ⟨j, hj⟩).2.2.1)
      by_cases hjr : j < r
      · have hmod : (i.1 + 1) % (B₂.map (emb' ∘ S.emb) ++ C₂_arc).length = i.1 + 1 :=
          Nat.mod_eq_of_lt (by omega)
        dsimp only
        rw [harg, hwo_mid2 j hjr]
        refine Eq.symm ((getElem_eq_of_eq _ (by omega) hmod).trans ?_)
        rw [List.getElem_append_right (by simp; omega)]
        exact (getElem_eq_of_eq _ (by rw [hC₂_len]; omega) (by simp [j]; omega)).trans (hC₂_get (j + 1) (by omega))
      · have hjeq : j = r := by omega
        have hmod : (i.1 + 1) % (B₂.map (emb' ∘ S.emb) ++ C₂_arc).length = 0 := by
          have : i.1 + 1 = (B₂.map (emb' ∘ S.emb) ++ C₂_arc).length := by omega
          rw [this, Nat.mod_self]
        have harg2 : (⟨gFlag ⟨j, hj⟩ 3, hKp_g _ _⟩ : { z // K_plus z = true }) =
            ⟨gFlag ⟨r, by omega⟩ 3, hKp_g _ _⟩ :=
          Subtype.ext (congrArg (fun a => gFlag a 3) (Fin.ext hjeq))
        dsimp only
        rw [harg, harg2, hwo_gr_3]
        refine Eq.symm ((getElem_eq_of_eq _ (by omega) hmod).trans ?_)
        rw [List.getElem_append_left (by simp [hB₂_pos]), List.getElem_map]; rfl
  -- Two-component `inlStep M' K_plus` connectivity!
  have hC1_0 : C₁_arc[0]'(by rw [hC₁_len]; omega) = gFlag ⟨r, by omega⟩ 1 := by
    simpa using hC₁_get 0 (by omega)
  have hC2_0 : C₂_arc[0]'(by rw [hC₂_len]; omega) = gFlag ⟨0, by omega⟩ 2 := hC₂_get 0 (by omega)
  have hg_conn1 : ∀ t : Fin (r + 1),
      Relation.EqvGen (inlStep M' K_plus) (gFlag t 0) (C₁_arc[0]'(by rw [hC₁_len]; omega)) ∧
      Relation.EqvGen (inlStep M' K_plus) (gFlag t 1) (C₁_arc[0]'(by rw [hC₁_len]; omega)) := by
    have hstep1 : ∀ (k : ℕ) (hk : k ≤ r),
        Relation.EqvGen (inlStep M' K_plus) (gFlag ⟨r - k, by omega⟩ 1) (gFlag ⟨r, by omega⟩ 1) := by
      intro k
      induction k with
      | zero => intro _; exact Relation.EqvGen.refl _
      | succ k ih =>
        intro hk
        have h1 : Relation.EqvGen (inlStep M' K_plus) (gFlag ⟨r - k, by omega⟩ 1) (gFlag ⟨r - k, by omega⟩ 0) :=
          Relation.EqvGen.rel _ _ (Or.inl (ht0_g ⟨r - k, by omega⟩).2.1.symm)
        have hwo := inlStep_of_walkOut A.hM' K_plus hKpt2 ⟨gFlag ⟨r - k, by omega⟩ 0, hKp_g _ _⟩
        have hrk : r - k = (r - (k + 1)) + 1 := by omega
        have hwo_eq : (walkOut M' A.hM' K_plus hKpt2 ⟨gFlag ⟨r - k, by omega⟩ 0, hKp_g _ _⟩).1 =
            gFlag ⟨r - (k + 1), by omega⟩ 1 := by
          have ha : (⟨gFlag ⟨r - k, by omega⟩ 0, hKp_g _ _⟩ : { z // K_plus z = true }) =
              ⟨gFlag ⟨(r - (k + 1)) + 1, by omega⟩ 0, hKp_g _ _⟩ :=
            Subtype.ext (congrArg (fun a => gFlag a 0) (Fin.ext hrk))
          rw [ha]; exact hwo_mid1 (r - (k + 1)) (by omega)
        rw [hwo_eq] at hwo
        exact Relation.EqvGen.trans _ _ _ hwo.symm (Relation.EqvGen.trans _ _ _ h1.symm (ih (by omega)))
    intro t
    have h1 : Relation.EqvGen (inlStep M' K_plus) (gFlag t 1) (C₁_arc[0]'(by rw [hC₁_len]; omega)) := by
      rw [hC1_0]
      have ht_le : t.1 ≤ r := by have := t.2; omega
      have h := hstep1 (r - t.1) (by omega)
      have heq : (⟨r - (r - t.1), by omega⟩ : Fin (r + 1)) = t := Fin.ext (by dsimp only; omega)
      rwa [heq] at h
    exact ⟨Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inl (ht0_g t).1.symm)) h1, h1⟩
  have hg_conn2 : ∀ t : Fin (r + 1),
      Relation.EqvGen (inlStep M' K_plus) (gFlag t 2) (C₂_arc[0]'(by rw [hC₂_len]; omega)) ∧
      Relation.EqvGen (inlStep M' K_plus) (gFlag t 3) (C₂_arc[0]'(by rw [hC₂_len]; omega)) := by
    have hstep2 : ∀ (k : ℕ) (hk : k ≤ r),
        Relation.EqvGen (inlStep M' K_plus) (gFlag ⟨k, by omega⟩ 2) (gFlag ⟨0, by omega⟩ 2) := by
      intro k
      induction k with
      | zero => intro _; exact Relation.EqvGen.refl _
      | succ k ih =>
        intro hk
        have h1 : Relation.EqvGen (inlStep M' K_plus) (gFlag ⟨k, by omega⟩ 2) (gFlag ⟨k, by omega⟩ 3) :=
          Relation.EqvGen.rel _ _ (Or.inl (ht0_g ⟨k, by omega⟩).2.2.1.symm)
        have hwo := inlStep_of_walkOut A.hM' K_plus hKpt2 ⟨gFlag ⟨k, by omega⟩ 3, hKp_g _ _⟩
        rw [hwo_mid2 k (by omega)] at hwo
        exact Relation.EqvGen.trans _ _ _ hwo.symm (Relation.EqvGen.trans _ _ _ h1.symm (ih (by omega)))
    intro t
    have h2 : Relation.EqvGen (inlStep M' K_plus) (gFlag t 2) (C₂_arc[0]'(by rw [hC₂_len]; omega)) := by
      rw [hC2_0]; exact hstep2 t.1 (by omega)
    exact ⟨h2, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inl (ht0_g t).2.2.2.symm)) h2⟩
  let P (u : Fin M₁.F) : Prop :=
    Relation.EqvGen (inlStep M' K_plus) (emb' u) (C₁_arc[0]'(by rw [hC₁_len]; omega)) ∨
    Relation.EqvGen (inlStep M' K_plus) (emb' u) (C₂_arc[0]'(by rw [hC₂_len]; omega))
  have hP_corner : ∀ (t : Fin S.pairs.length),
      P (S.pairs[t.1]'t.2).1 ∧ P (M₁.t1 (S.pairs[t.1]'t.2).1) ∧
      P (S.pairs[t.1]'t.2).2 ∧ P (M₁.t1 (S.pairs[t.1]'t.2).2) := by
    intro t
    let t' : Fin (r + 1) := ⟨t.1, by omega⟩
    refine ⟨Or.inl (Relation.EqvGen.trans _ (gFlag t' 0) _
        (Relation.EqvGen.rel _ _ (Or.inr (Or.inl (A.ht1_a t).symm))) (hg_conn1 t').1),
      Or.inr (Relation.EqvGen.trans _ (gFlag t' 2) _
        (Relation.EqvGen.rel _ _ (Or.inr (Or.inl (A.ht1_t1a t).symm))) (hg_conn2 t').1),
      Or.inr (Relation.EqvGen.trans _ (gFlag t' 3) _
        (Relation.EqvGen.rel _ _ (Or.inr (Or.inl (A.ht1_b t).symm))) (hg_conn2 t').2),
      Or.inl (Relation.EqvGen.trans _ (gFlag t' 1) _
        (Relation.EqvGen.rel _ _ (Or.inr (Or.inl (A.ht1_t1b t).symm))) (hg_conn1 t').2)⟩
  have hP_iff : ∀ a b : Fin M₁.F, Relation.EqvGen (inlStep M₁ C₁.K) a b → (P a ↔ P b) := by
    intro a b hab
    induction hab with
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    | rel u v huv =>
      rcases huv with rfl | rfl | ⟨hKu, rfl⟩
      · have hs : Relation.EqvGen (inlStep M' K_plus) (emb' u) (emb' (M₁.t0 u)) :=
          Relation.EqvGen.rel _ _ (Or.inl (A.ht0_old u).symm)
        exact ⟨fun h => h.imp (fun h1 => Relation.EqvGen.trans _ _ _ hs.symm h1)
                              (fun h2 => Relation.EqvGen.trans _ _ _ hs.symm h2),
               fun h => h.imp (fun h1 => Relation.EqvGen.trans _ _ _ hs h1)
                              (fun h2 => Relation.EqvGen.trans _ _ _ hs h2)⟩
      · by_cases hc : ∃ t : Fin S.pairs.length, u = (S.pairs[t.1]'t.2).1 ∨ u = M₁.t1 (S.pairs[t.1]'t.2).1 ∨
            u = (S.pairs[t.1]'t.2).2 ∨ u = M₁.t1 (S.pairs[t.1]'t.2).2
        · obtain ⟨t, ht⟩ := hc
          have hp := hP_corner t
          rcases ht with rfl | rfl | rfl | rfl
          · exact ⟨fun _ => hp.2.1, fun _ => hp.1⟩
          · rw [C₁.hM.t1_t1]; exact ⟨fun _ => hp.1, fun _ => hp.2.1⟩
          · exact ⟨fun _ => hp.2.2.2, fun _ => hp.2.2.1⟩
          · rw [C₁.hM.t1_t1]; exact ⟨fun _ => hp.2.2.1, fun _ => hp.2.2.2⟩
        · push_neg at hc
          have hs : Relation.EqvGen (inlStep M' K_plus) (emb' u) (emb' (M₁.t1 u)) :=
            Relation.EqvGen.rel _ _ (Or.inr (Or.inl (A.ht1_other u hc).symm))
          exact ⟨fun h => h.imp (fun h1 => Relation.EqvGen.trans _ _ _ hs.symm h1)
                                (fun h2 => Relation.EqvGen.trans _ _ _ hs.symm h2),
                 fun h => h.imp (fun h1 => Relation.EqvGen.trans _ _ _ hs h1)
                                (fun h2 => Relation.EqvGen.trans _ _ _ hs h2)⟩
      · have hs : Relation.EqvGen (inlStep M' K_plus) (emb' u) (emb' (M₁.t2 u)) :=
          Relation.EqvGen.rel _ _ (Or.inr (Or.inr ⟨by rw [hKp_emb']; exact hKu, (A.ht2_old u).symm⟩))
        exact ⟨fun h => h.imp (fun h1 => Relation.EqvGen.trans _ _ _ hs.symm h1)
                              (fun h2 => Relation.EqvGen.trans _ _ _ hs.symm h2),
               fun h => h.imp (fun h1 => Relation.EqvGen.trans _ _ _ hs h1)
                              (fun h2 => Relation.EqvGen.trans _ _ _ hs h2)⟩
  have hP_all : ∀ u : Fin M₁.F, P u := fun u =>
    (hP_iff u (S.pairs[0]'(by omega)).1
      (slit_inl_connected C₁.hM C₁.K C₁.hKt0 C₁.hKt2 C₁.hS_closed _ _)).mpr (hP_corner ⟨0, by omega⟩).1
  have hinl_two_comp : ∀ z : Fin M'.F,
      Relation.EqvGen (inlStep M' K_plus) z (C₁_arc[0]'(by rw [hC₁_len]; omega)) ∨
      Relation.EqvGen (inlStep M' K_plus) z (C₂_arc[0]'(by rw [hC₂_len]; omega)) := by
    intro z
    rcases hcases_M' z with ⟨u, rfl⟩ | ⟨t, k, rfl⟩
    · exact hP_all u
    · rcases fin4_cases k with rfl | rfl | rfl | rfl
      · exact Or.inl (hg_conn1 t).1
      · exact Or.inl (hg_conn1 t).2
      · exact Or.inr (hg_conn2 t).1
      · exact Or.inr (hg_conn2 t).2
  -- Walk around `cyc1` and `cyc2` to prove `hcyc1_conn` and `hcyc2_conn`!
  have hcyc_conn_gen : ∀ (cyc : List (Fin M'.F)) (hK : ∀ z ∈ cyc, K_plus z = true)
      (hstep : ∀ i : Fin cyc.length,
        (walkOut M' A.hM' K_plus hKpt2 ⟨M'.t0 (cyc[i.1]'i.2), by rw [hKpt0]; exact hK _ (List.getElem_mem i.2)⟩).1 =
        cyc[(i.1 + 1) % cyc.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)))
      (j₀ : Fin cyc.length) (z : Fin M'.F) (hz : z ∈ cyc),
      Relation.EqvGen (inlStep M' K_plus) z (cyc[j₀.1]'j₀.2) := by
    intro cyc hK hstep j₀ z hz
    have hpos : 0 < cyc.length := Nat.lt_of_le_of_lt (Nat.zero_le _) j₀.2
    have hreach : ∀ k : ℕ, Relation.EqvGen (inlStep M' K_plus)
        (cyc[(j₀.1 + k) % cyc.length]'(Nat.mod_lt _ hpos)) (cyc[j₀.1]'j₀.2) := by
      intro k
      induction k with
      | zero =>
        rw [Nat.add_zero, getElem_eq_of_eq _ j₀.2 (Nat.mod_eq_of_lt j₀.2)]
        exact Relation.EqvGen.refl _
      | succ k ih =>
        let idx : Fin cyc.length := ⟨(j₀.1 + k) % cyc.length, Nat.mod_lt _ hpos⟩
        have h1 : Relation.EqvGen (inlStep M' K_plus) (cyc[idx.1]'idx.2) (M'.t0 (cyc[idx.1]'idx.2)) :=
          Relation.EqvGen.rel _ _ (Or.inl rfl)
        have h2 := inlStep_of_walkOut A.hM' K_plus hKpt2
          ⟨M'.t0 (cyc[idx.1]'idx.2), by rw [hKpt0]; exact hK _ (List.getElem_mem idx.2)⟩
        rw [hstep idx] at h2
        have hmod : (idx.1 + 1) % cyc.length = (j₀.1 + (k + 1)) % cyc.length := by
          dsimp only [idx]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
        rw [getElem_eq_of_eq _ (Nat.mod_lt _ hpos) hmod] at h2
        exact Relation.EqvGen.trans _ _ _ h2.symm (Relation.EqvGen.trans _ _ _ h1.symm ih)
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hz
    let d := (m + cyc.length - j₀.1) % cyc.length
    have hd : (j₀.1 + d) % cyc.length = m := by
      dsimp only [d]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [show j₀.1 + (m + cyc.length - j₀.1) = m + cyc.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hm]
    simpa [hd] using hreach d
  have hcyc1_conn : ∀ z ∈ B₁.map (emb' ∘ S.emb) ++ C₁_arc,
      Relation.EqvGen (inlStep M' K_plus) z (C₁_arc[0]'(by rw [hC₁_len]; omega)) := by
    intro z hz
    have hidx : B₁.length < (B₁.map (emb' ∘ S.emb) ++ C₁_arc).length := by simp [hC₁_len]
    have hget : (B₁.map (emb' ∘ S.emb) ++ C₁_arc)[B₁.length]'hidx = C₁_arc[0]'(by rw [hC₁_len]; omega) := by
      rw [List.getElem_append_right (by simp)]; simp
    rw [← hget]
    exact hcyc_conn_gen _ hB₁_K hcyc1_step ⟨B₁.length, hidx⟩ z hz
  have hcyc2_conn : ∀ z ∈ B₂.map (emb' ∘ S.emb) ++ C₂_arc,
      Relation.EqvGen (inlStep M' K_plus) z (C₂_arc[0]'(by rw [hC₂_eq]; simp [hC₁_len])) := by
    intro z hz
    have hidx : B₂.length < (B₂.map (emb' ∘ S.emb) ++ C₂_arc).length := by simp [hC₂_len]
    have hget : (B₂.map (emb' ∘ S.emb) ++ C₂_arc)[B₂.length]'hidx =
        C₂_arc[0]'(by rw [hC₂_eq]; simp [hC₁_len]) := by
      rw [List.getElem_append_right (by simp)]; simp
    rw [← hget]
    exact hcyc_conn_gen _ hB₂_K hcyc2_step ⟨B₂.length, hidx⟩ z hz
  -- `wVert`, `hwVert_all_notK`, `hnew_vert`, and `hKp_vert_cover`
  let wVert : Fin r → Fin M₁.F := fun t => (S.pairs[t.1]'(by omega)).2
  have hwVert_all_notK : ∀ (t : Fin r) (u : Fin M₁.F), M₁.SameVertex u (wVert t) → C₁.K u = false := by
    intro t u hsv
    have hm := S.hmid t.1 (by omega)
    rcases (hm.2.2.2.2.2.2 u).mp hsv with rfl | rfl | rfl | rfl
    · exact hm.1
    · exact hm.2.1
    · exact hm.2.2.1
    · exact hm.2.2.2.1
  have hnew_vert : ∀ z : Fin M'.F, M₁.F ≤ z.1 →
      (∃ (h1 : 0 < B₁.length), M'.SameVertex z (emb' (S.emb (B₁[0]'h1)))) ∨
      (∃ (h2 : 0 < B₂.length), M'.SameVertex z (emb' (S.emb (B₂[0]'h2)))) ∨
      (∃ t : Fin r, M'.SameVertex z (emb' (wVert t))) := by
    intro z hz
    rcases hcases_M' z with ⟨u, rfl⟩ | ⟨t, k, rfl⟩
    · simp [emb'] at hz; omega
    · have h02 : M'.SameVertex (gFlag t 0) (emb' (S.pairs[t.1]'(by omega)).1) ∧
          M'.SameVertex (gFlag t 2) (emb' (S.pairs[t.1]'(by omega)).1) := by
        have h0 : M'.SameVertex (gFlag t 0) (emb' (S.pairs[t.1]'(by omega)).1) := by
          rw [show emb' (S.pairs[t.1]'(by omega)).1 = M'.t1 (gFlag t 0) from (A.ht1_g0 ⟨t.1, by omega⟩).symm]
          exact M'.sameVertex_t1 _
        have h2 : M'.SameVertex (gFlag t 2) (gFlag t 0) := by
          rw [show gFlag t 0 = M'.t2 (gFlag t 2) from (ht2_g t).2.2.1.symm]
          exact M'.sameVertex_t2 _
        exact ⟨h0, h2.trans h0⟩
      have h13 : M'.SameVertex (gFlag t 1) (emb' (S.pairs[t.1]'(by omega)).2) ∧
          M'.SameVertex (gFlag t 3) (emb' (S.pairs[t.1]'(by omega)).2) := by
        have h3 : M'.SameVertex (gFlag t 3) (emb' (S.pairs[t.1]'(by omega)).2) := by
          rw [show emb' (S.pairs[t.1]'(by omega)).2 = M'.t1 (gFlag t 3) from (A.ht1_g3 ⟨t.1, by omega⟩).symm]
          exact M'.sameVertex_t1 _
        have h1 : M'.SameVertex (gFlag t 1) (gFlag t 3) := by
          rw [show gFlag t 3 = M'.t2 (gFlag t 1) from (ht2_g t).2.1.symm]
          exact M'.sameVertex_t2 _
        exact ⟨h1.trans h3, h3⟩
      have ha_cov : (∃ h1 : 0 < B₁.length, M'.SameVertex (emb' (S.pairs[t.1]'(by omega)).1) (emb' (S.emb (B₁[0]'h1)))) ∨
          (∃ h2 : 0 < B₂.length, M'.SameVertex (emb' (S.pairs[t.1]'(by omega)).1) (emb' (S.emb (B₂[0]'h2)))) ∨
          (∃ s : Fin r, M'.SameVertex (emb' (S.pairs[t.1]'(by omega)).1) (emb' (wVert s))) := by
        by_cases ht0 : t.1 = 0
        · left; refine ⟨hB₁_pos, ?_⟩
          have heq : (S.pairs[t.1]'(by omega)).1 = S.emb u₀ :=
            (congrArg Prod.fst (getElem_eq_of_eq _ _ ht0)).trans S.hp0
          rw [heq]; exact M'.sameVertex_refl _
        · right; right
          refine ⟨⟨t.1 - 1, by omega⟩, (A.hsameV_old _ _).mpr ?_⟩
          have hm := S.hmid (t.1 - 1) (by omega)
          have hα_eq : (S.pairs[(t.1 - 1) + 1]'(by omega)).1 = (S.pairs[t.1]'(by omega)).1 :=
            congrArg Prod.fst (getElem_eq_of_eq _ _ (by omega))
          rw [← hα_eq]
          exact (hm.2.2.2.2.2.2 _).mpr (Or.inr (Or.inr (Or.inl rfl)))
      have hb_cov : (∃ h1 : 0 < B₁.length, M'.SameVertex (emb' (S.pairs[t.1]'(by omega)).2) (emb' (S.emb (B₁[0]'h1)))) ∨
          (∃ h2 : 0 < B₂.length, M'.SameVertex (emb' (S.pairs[t.1]'(by omega)).2) (emb' (S.emb (B₂[0]'h2)))) ∨
          (∃ s : Fin r, M'.SameVertex (emb' (S.pairs[t.1]'(by omega)).2) (emb' (wVert s))) := by
        by_cases htr : t.1 = r
        · right; left; refine ⟨hB₂_pos, ?_⟩
          have heq : (S.pairs[t.1]'(by omega)).2 = S.emb v₀ :=
            (congrArg Prod.snd (getElem_eq_of_eq _ _ htr)).trans S.hplast
          rw [heq]; exact M'.sameVertex_refl _
        · right; right; exact ⟨⟨t.1, by omega⟩, M'.sameVertex_refl _⟩
      rcases fin4_cases k with rfl | rfl | rfl | rfl
      · exact ha_cov.imp (fun ⟨h1, h⟩ => ⟨h1, h02.1.trans h⟩)
          (fun h => h.imp (fun ⟨h2, h⟩ => ⟨h2, h02.1.trans h⟩) (fun ⟨s, h⟩ => ⟨s, h02.1.trans h⟩))
      · exact hb_cov.imp (fun ⟨h1, h⟩ => ⟨h1, h13.1.trans h⟩)
          (fun h => h.imp (fun ⟨h2, h⟩ => ⟨h2, h13.1.trans h⟩) (fun ⟨s, h⟩ => ⟨s, h13.1.trans h⟩))
      · exact ha_cov.imp (fun ⟨h1, h⟩ => ⟨h1, h02.2.trans h⟩)
          (fun h => h.imp (fun ⟨h2, h⟩ => ⟨h2, h02.2.trans h⟩) (fun ⟨s, h⟩ => ⟨s, h02.2.trans h⟩))
      · exact hb_cov.imp (fun ⟨h1, h⟩ => ⟨h1, h13.2.trans h⟩)
          (fun h => h.imp (fun ⟨h2, h⟩ => ⟨h2, h13.2.trans h⟩) (fun ⟨s, h⟩ => ⟨s, h13.2.trans h⟩))
  have hKp_vert_cover : ∀ z : Fin M'.F, K_plus z = true →
      (∃ u : Fin M₁.F, C₁.K u = true ∧ M'.SameVertex z (emb' u)) ∨
      (∃ t : Fin r, M'.SameVertex z (emb' (wVert t))) := by
    intro z hz
    by_cases hlt : z.1 < M₁.F
    · have heq : z = emb' ⟨z.1, hlt⟩ := Fin.ext rfl
      rw [heq, hKp_emb'] at hz
      exact Or.inl ⟨⟨z.1, hlt⟩, hz, heq ▸ M'.sameVertex_refl _⟩
    · rcases hnew_vert z (by omega) with ⟨h1, h⟩ | ⟨h2, h⟩ | ⟨t, h⟩
      · exact Or.inl ⟨S.emb (B₁[0]'h1), by rw [S.hemb_K]; exact C.hcycle_K _ hu₀_mem, h⟩
      · exact Or.inl ⟨S.emb (B₂[0]'h2), by rw [S.hemb_K]; exact C.hcycle_K _ hv₀_mem, h⟩
      · exact Or.inr ⟨t, h⟩
  refine ⟨{
    M' := M', hM' := A.hM'
    hminor := Graph.HasMinor.trans (graphOfMap_isValid M) S.hminor A.hminor
    heuler := A.heuler.trans S.heuler
    hori := A.hori.trans S.hori
    M₁ := M₁, C₁ := C₁, heuler₁ := S.heuler, emb₁ := S.emb, hemb₁_inj := S.hemb_inj
    hemb₁_t2 := S.hemb_t2, hemb₁_K := S.hemb_K, harcs₁ := S.harcs
    r := r, hF' := hF', emb' := emb', hemb'_val := fun _ => rfl
    ht0_emb' := A.ht0_old, ht2_emb' := A.ht2_old, hsameV_emb' := A.hsameV_old
    K_plus := K_plus, hKpt0 := hKpt0, hKpt2 := hKpt2, hKp_emb' := hKp_emb', hKp_new := hKp_new
    C₁_arc := C₁_arc, C₂_arc := C₂_arc, hC₁_len := hC₁_len, hC₂_eq := hC₂_eq
    hC₁_new := fun z hz => by
      simp only [C₁_arc, List.mem_map, List.mem_reverse, List.mem_finRange, true_and] at hz
      obtain ⟨t, rfl⟩ := hz; dsimp only [gFlag]; omega
    hC₂_new := fun z hz => by
      simp only [C₂_arc, List.mem_map, List.mem_finRange, true_and] at hz
      obtain ⟨t, rfl⟩ := hz; dsimp only [gFlag]; omega
    hC₁_nd := hC₁_nd, hC₂_nd := hC₂_nd, hC₁₂_disj := hC₁₂_disj, hC_cover := hC_cover
    hcyc1_K := hB₁_K, hcyc2_K := hB₂_K
    hcyc1_step := hcyc1_step, hcyc2_step := hcyc2_step
    hinl_two_comp := hinl_two_comp
    hcyc1_conn := hcyc1_conn
    hcyc2_conn := hcyc2_conn
    wVert := wVert, hwVert_all_notK := hwVert_all_notK, hnew_vert := hnew_vert, hKp_vert_cover := hKp_vert_cover }⟩

/-- Helper: splitting a list of arcs along `P₁ ++ (a, b) :: P₂ ++ Q₁ ++ (a, b') :: Q₂`. -/
private lemma split_arcs_six {α : Type*} (L : List α) {P₁ P₂ Q₁ Q₂ : List PLetter}
    {l₁ l₂ : PLetter} (hlen : L.length = (P₁ ++ l₁ :: P₂ ++ Q₁ ++ l₂ :: Q₂).length) :
    ∃ (As₁ As₂ As₃ As₄ : List α) (A₁ A₂ : α),
      L = As₁ ++ [A₁] ++ As₂ ++ As₃ ++ [A₂] ++ As₄ ∧
      As₁.length = P₁.length ∧ As₂.length = P₂.length ∧
      As₃.length = Q₁.length ∧ As₄.length = Q₂.length := by
  have h1 : P₁.length + 1 + P₂.length + Q₁.length + 1 + Q₂.length = L.length := by
    rw [hlen]; simp; omega
  let As₁ := L.take P₁.length
  let L₁ := L.drop P₁.length
  have hL₁_pos : 0 < L₁.length := by simp [L₁]; omega
  let A₁ := L₁[0]'hL₁_pos
  let L₂ := L₁.drop 1
  let As₂ := L₂.take P₂.length
  let L₃ := L₂.drop P₂.length
  let As₃ := L₃.take Q₁.length
  let L₄ := L₃.drop Q₁.length
  have hL₄_pos : 0 < L₄.length := by simp [L₄, L₃, L₂, L₁]; omega
  let A₂ := L₄[0]'hL₄_pos
  let As₄ := L₄.drop 1
  refine ⟨As₁, As₂, As₃, As₄, A₁, A₂, ?_, ?_, ?_, ?_, ?_⟩
  · have hcons1 : L₁ = A₁ :: L₂ := by
      cases h : L₁ with
      | nil => simp [h] at hL₁_pos
      | cons x xs => simp [A₁, L₂, h]
    have hcons4 : L₄ = A₂ :: As₄ := by
      cases h : L₄ with
      | nil => simp [h] at hL₄_pos
      | cons x xs => simp [A₂, As₄, h]
    calc L = As₁ ++ L₁ := (List.take_append_drop _ _).symm
      _ = As₁ ++ [A₁] ++ L₂ := by rw [hcons1]; simp [List.append_assoc]
      _ = As₁ ++ [A₁] ++ As₂ ++ L₃ := by rw [← List.take_append_drop P₂.length L₂]; simp [As₂, L₃, List.append_assoc]
      _ = As₁ ++ [A₁] ++ As₂ ++ As₃ ++ L₄ := by rw [← List.take_append_drop Q₁.length L₃]; simp [As₃, L₄, List.append_assoc]
      _ = As₁ ++ [A₁] ++ As₂ ++ As₃ ++ [A₂] ++ As₄ := by rw [hcons4]; simp [List.append_assoc]
  · simp [As₁]; omega
  · simp [As₂, L₂, L₁]; omega
  · simp [As₃, L₃, L₂, L₁]; omega
  · simp [As₄, L₄, L₃, L₂, L₁]; omega

/-- Helper: flattening `(L.map fun A => (A.map M.t0).reverse).reverse` equals `(L.flatten.map M.t0).reverse`. -/
private lemma flatten_rev_arcs' (M : Map) (L : List (List (Fin M.F))) :
    (L.map fun A => (A.map M.t0).reverse).reverse.flatten = (L.flatten.map M.t0).reverse := by
  induction L with
  | nil => simp
  | cons A rest ih =>
    simp [List.reverse_cons, List.flatten_append, ih, List.map_append, List.reverse_append]

open Classical in
/-- Helper: Euler characteristic equals 2 when removing arc `A₁` (with `A₂` opposite- or same-sign)
from `K_plus` of a `ChordSplitData`. -/
private lemma cutPaste_eulerChar_two {M : Map} {U : List PLetter} (C : CutData M U) (hU : U ≠ [])
    {B₁ B₂ : List (Fin M.F)} (hbc : C.bCycle = B₁ ++ B₂)
    (D : ChordSplitData C B₁ B₂ hbc)
    {A₁ : List (Fin M.F)} (hA₁_ne : A₁ ≠ [])
    (hA₁_consec : ∃ off : ℕ, ∃ _ : off + A₁.length ≤ B₁.length,
      ∀ j (hj : j < A₁.length), B₁[off + j]'(by omega) = A₁[j]'hj)
    (hA₂_consec :
      (∃ off2 : ℕ, ∃ _ : off2 + A₁.length ≤ B₂.length,
        ∀ j (hj : j < A₁.length), D.emb₁ (B₂[off2 + j]'(by omega)) = D.M₁.t2 (D.emb₁ (A₁[j]'hj))) ∨
      (∃ off2 : ℕ, ∃ _ : off2 + A₁.length ≤ B₂.length,
        ∀ j (hj : j < A₁.length), D.emb₁ (B₂[off2 + j]'(by omega)) =
          D.M₁.t0 (D.M₁.t2 (D.emb₁ (A₁[A₁.length - 1 - j]'(by have := List.length_pos_of_ne_nil hA₁_ne; omega))))))
    (K' : Fin D.M'.F → Bool)
    (hK't0 : ∀ z, K' (D.M'.t0 z) = K' z) (hK't2 : ∀ z, K' (D.M'.t2 z) = K' z)
    (hK'_def : ∀ z : Fin D.M'.F, K' z = (D.K_plus z && !decide (∃ u ∈ A₁, D.M'.SameEdge (D.emb' (D.emb₁ u)) z)))
    (hS'_closed : (D.M'.slit D.hM' K' hK't0 hK't2).IsClosed)
    (h1face : ∀ x y : { z : Fin D.M'.F // K' z = true },
      (D.M'.slit D.hM' K' hK't0 hK't2).SameFace
        (slitInr D.M' D.hM' K' hK't0 hK't2 x) (slitInr D.M' D.hM' K' hK't0 hK't2 y))
    (hE_eq : kEdgeCount D.M' K' + A₁.length = kEdgeCount D.M₁ D.C₁.K + (D.r + 1)) :
    (D.M'.slit D.hM' K' hK't0 hK't2).eulerChar = 2 := by
  classical
  have hA₁_pos : 0 < A₁.length := List.length_pos_of_ne_nil hA₁_ne
  obtain ⟨off, hoff_le, hoff_get⟩ := hA₁_consec
  have hB₁_pos : 0 < B₁.length := by omega
  have hB₂_pos : 0 < B₂.length := by
    rcases hA₂_consec with ⟨off2, h2, _⟩ | ⟨off2, h2, _⟩ <;> omega
  let A₁₁ := A₁.map D.emb₁
  have hbc₁ : D.C₁.bCycle = B₁.map D.emb₁ ++ B₂.map D.emb₁ := by
    have hfl : D.C₁.arcs.flatten = C.bCycle.map D.emb₁ := by
      rw [D.harcs₁]; exact flatten_map_map D.emb₁ C.arcs
    rw [CutData.bCycle, hfl, hbc, List.map_append]
  have hbc₁_len : D.C₁.bCycle.length = B₁.length + B₂.length := by
    rw [hbc₁, List.length_append, List.length_map, List.length_map]
  -- Helper: any `C₁.K`-flag at an interior vertex `v_j = D.M₁.t0 (D.emb₁ A₁[j])` (`j + 1 < A₁.length`)
  -- lies on `{D.emb₁ A₁[j], D.emb₁ A₁[j + 1]}` (by `kFlags_two_sector`).
  have hint_kflags : ∀ (j : ℕ) (hj : j + 1 < A₁.length) (z : Fin D.M₁.F),
      D.M₁.SameVertex (D.M₁.t0 (D.emb₁ (A₁[j]'(by omega)))) z → D.C₁.K z = true →
      z = D.M₁.t0 (D.emb₁ (A₁[j]'(by omega))) ∨ z = D.M₁.t2 (D.M₁.t0 (D.emb₁ (A₁[j]'(by omega)))) ∨
      z = D.M₁.t2 (D.emb₁ (A₁[j + 1]'hj)) ∨ z = D.emb₁ (A₁[j + 1]'hj) := by
    intro j hj z hsv hKz
    have hmem_j : D.emb₁ (A₁[j]'(by omega)) ∈ D.C₁.bCycle := by
      rw [hbc₁]; apply List.mem_append_left; rw [← hoff_get j (by omega)]
      exact List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩
    have hmem_j1 : D.emb₁ (A₁[j + 1]'hj) ∈ D.C₁.bCycle := by
      rw [hbc₁]; apply List.mem_append_left; rw [← hoff_get (j + 1) hj]
      exact List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩
    let px : { w // D.C₁.K w = true } := ⟨D.M₁.t0 (D.emb₁ (A₁[j]'(by omega))), by rw [D.C₁.hKt0]; exact D.C₁.hcycle_K _ hmem_j⟩
    have hstep1 : (walkOut D.M₁ D.C₁.hM D.C₁.K D.C₁.hKt2 px).1 = D.emb₁ (A₁[j + 1]'hj) := by
      have hidx : off + j < D.C₁.bCycle.length := by rw [hbc₁_len]; omega
      have hget0 : D.C₁.bCycle[off + j]'hidx = D.emb₁ (A₁[j]'(by omega)) := by
        simp only [hbc₁, List.getElem_append_left (by simp; omega : off + j < (B₁.map D.emb₁).length),
          List.getElem_map, hoff_get j (by omega)]
      have hget1 : D.C₁.bCycle[(off + j + 1) % D.C₁.bCycle.length]'(Nat.mod_lt _ (by omega)) =
          D.emb₁ (A₁[j + 1]'hj) := by
        have hlt : off + j + 1 < D.C₁.bCycle.length := by rw [hbc₁_len]; omega
        rw [getElem_eq_of_eq _ hlt (Nat.mod_eq_of_lt hlt)]
        simp only [hbc₁, List.getElem_append_left (by simp; omega : off + j + 1 < (B₁.map D.emb₁).length),
          List.getElem_map]
        congr 1; exact (getElem_eq_of_eq _ _ (by omega)).trans (hoff_get (j + 1) hj)
      have hw := D.C₁.walkOut_bCycle_step ⟨off + j, hidx⟩
      have ha : px = ⟨D.M₁.t0 (D.C₁.bCycle[off + j]'hidx), by rw [D.C₁.hKt0]; exact D.C₁.hcycle_K _ (List.getElem_mem hidx)⟩ :=
        Subtype.ext (congrArg D.M₁.t0 hget0.symm)
      rw [ha, hw, hget1]
    rcases hA₂_consec with ⟨off2, hoff2_le, hoff2_get⟩ | ⟨off2, hoff2_le, hoff2_get⟩
    · -- Same-sign: `B₂[off2 + j] ↦ t2 (emb₁ A₁[j])` and `B₂[off2 + j + 1] ↦ t2 (emb₁ A₁[j + 1])`.
      have hidx2 : B₁.length + (off2 + j) < D.C₁.bCycle.length := by rw [hbc₁_len]; omega
      have hget2_0 : D.C₁.bCycle[B₁.length + (off2 + j)]'hidx2 = D.M₁.t2 (D.emb₁ (A₁[j]'(by omega))) := by
        simp only [hbc₁, List.getElem_append_right (by simp : (B₁.map D.emb₁).length ≤ B₁.length + (off2 + j)),
          List.length_map, Nat.add_sub_cancel_left, List.getElem_map, hoff2_get j (by omega)]
      have hget2_1 : D.C₁.bCycle[(B₁.length + (off2 + j) + 1) % D.C₁.bCycle.length]'(Nat.mod_lt _ (by omega)) =
          D.M₁.t2 (D.emb₁ (A₁[j + 1]'hj)) := by
        have hlt : B₁.length + (off2 + j) + 1 < D.C₁.bCycle.length := by rw [hbc₁_len]; omega
        rw [getElem_eq_of_eq _ hlt (Nat.mod_eq_of_lt hlt)]
        simp only [hbc₁, List.getElem_append_right (by simp; omega : (B₁.map D.emb₁).length ≤ B₁.length + (off2 + j) + 1),
          List.length_map, List.getElem_map]
        have heq : B₁.length + (off2 + j) + 1 - B₁.length = off2 + (j + 1) := by omega
        exact (congrArg D.emb₁ (getElem_eq_of_eq _ (by omega) heq)).trans (hoff2_get (j + 1) hj)
      let py : { w // D.C₁.K w = true } := ⟨D.M₁.t2 (D.emb₁ (A₁[j + 1]'hj)), by rw [D.C₁.hKt2]; exact D.C₁.hcycle_K _ hmem_j1⟩
      have hwo2 : (walkOut D.M₁ D.C₁.hM D.C₁.K D.C₁.hKt2
            ⟨D.M₁.t0 (D.M₁.t2 (D.emb₁ (A₁[j]'(by omega)))), by rw [D.C₁.hKt0, D.C₁.hKt2]; exact D.C₁.hcycle_K _ hmem_j⟩).1 =
          D.M₁.t2 (D.emb₁ (A₁[j + 1]'hj)) := by
        have hw := D.C₁.walkOut_bCycle_step ⟨B₁.length + (off2 + j), hidx2⟩
        have ha : (⟨D.M₁.t0 (D.M₁.t2 (D.emb₁ (A₁[j]'(by omega)))), by rw [D.C₁.hKt0, D.C₁.hKt2]; exact D.C₁.hcycle_K _ hmem_j⟩ : { w // D.C₁.K w = true }) =
            ⟨D.M₁.t0 (D.C₁.bCycle[B₁.length + (off2 + j)]'hidx2), by rw [D.C₁.hKt0]; exact D.C₁.hcycle_K _ (List.getElem_mem hidx2)⟩ :=
          Subtype.ext (congrArg D.M₁.t0 hget2_0.symm)
        rw [ha, hw, hget2_1]
      have hyx : (walkOut D.M₁ D.C₁.hM D.C₁.K D.C₁.hKt2 py).1 = D.M₁.t2 px.1 := by
        have hinv := walkOut_involutive D.C₁.hM D.C₁.K D.C₁.hKt2
          ⟨D.M₁.t0 (D.M₁.t2 (D.emb₁ (A₁[j]'(by omega)))), by rw [D.C₁.hKt0, D.C₁.hKt2]; exact D.C₁.hcycle_K _ hmem_j⟩
        have hsub : walkOut D.M₁ D.C₁.hM D.C₁.K D.C₁.hKt2
            ⟨D.M₁.t0 (D.M₁.t2 (D.emb₁ (A₁[j]'(by omega)))), by rw [D.C₁.hKt0, D.C₁.hKt2]; exact D.C₁.hcycle_K _ hmem_j⟩ = py :=
          Subtype.ext hwo2
        rw [hsub] at hinv
        have hval := congrArg Subtype.val hinv
        simpa [px, D.C₁.hM.t0_t2] using hval
      have hxy : (walkOut D.M₁ D.C₁.hM D.C₁.K D.C₁.hKt2 px).1 = D.M₁.t2 py.1 := by
        rw [hstep1]; simp [py, D.C₁.hM.t2_t2]
      have h4 := kFlags_two_sector D.C₁.hM D.C₁.K D.C₁.hKt2 px py hxy hyx z hsv hKz
      simpa only [px, py, D.C₁.hM.t2_t2] using h4
    · -- Opposite-sign: `B₂[off2 + (A₁.length - 2 - j)]` and `B₂[off2 + (A₁.length - 1 - j)]`.
      let p2 := A₁.length - 2 - j
      have hp2 : p2 + 1 < A₁.length := by omega
      have hidx2 : B₁.length + (off2 + p2) < D.C₁.bCycle.length := by rw [hbc₁_len]; omega
      have hget2_0 : D.C₁.bCycle[B₁.length + (off2 + p2)]'hidx2 =
          D.M₁.t0 (D.M₁.t2 (D.emb₁ (A₁[j + 1]'hj))) := by
        simp only [hbc₁, List.getElem_append_right (by simp : (B₁.map D.emb₁).length ≤ B₁.length + (off2 + p2)),
          List.length_map, Nat.add_sub_cancel_left, List.getElem_map]
        exact (hoff2_get p2 (by omega)).trans (congrArg (fun x => D.M₁.t0 (D.M₁.t2 (D.emb₁ x)))
          (getElem_eq_of_eq _ hj (by omega)))
      have hget2_1 : D.C₁.bCycle[(B₁.length + (off2 + p2) + 1) % D.C₁.bCycle.length]'(Nat.mod_lt _ (by omega)) =
          D.M₁.t0 (D.M₁.t2 (D.emb₁ (A₁[j]'(by omega)))) := by
        have hlt : B₁.length + (off2 + p2) + 1 < D.C₁.bCycle.length := by rw [hbc₁_len]; omega
        rw [getElem_eq_of_eq _ hlt (Nat.mod_eq_of_lt hlt)]
        simp only [hbc₁, List.getElem_append_right (by simp; omega : (B₁.map D.emb₁).length ≤ B₁.length + (off2 + p2) + 1),
          List.length_map, List.getElem_map]
        have heq : B₁.length + (off2 + p2) + 1 - B₁.length = off2 + (p2 + 1) := by omega
        exact ((congrArg D.emb₁ (getElem_eq_of_eq _ (by omega) heq)).trans (hoff2_get (p2 + 1) hp2)).trans
          (congrArg (fun x => D.M₁.t0 (D.M₁.t2 (D.emb₁ x))) (getElem_eq_of_eq _ (by omega) (by omega)))
      let py : { w // D.C₁.K w = true } := ⟨D.M₁.t2 (D.emb₁ (A₁[j + 1]'hj)), by rw [D.C₁.hKt2]; exact D.C₁.hcycle_K _ hmem_j1⟩
      have hyx : (walkOut D.M₁ D.C₁.hM D.C₁.K D.C₁.hKt2 py).1 = D.M₁.t2 px.1 := by
        have hw := D.C₁.walkOut_bCycle_step ⟨B₁.length + (off2 + p2), hidx2⟩
        have ha : py = ⟨D.M₁.t0 (D.C₁.bCycle[B₁.length + (off2 + p2)]'hidx2),
            by rw [D.C₁.hKt0]; exact D.C₁.hcycle_K _ (List.getElem_mem hidx2)⟩ :=
          Subtype.ext (by change _ = D.M₁.t0 _; rw [hget2_0, D.C₁.hM.t0_t0])
        rw [ha, hw, hget2_1]
        simp only [px, D.C₁.hM.t0_t2]
      have hxy : (walkOut D.M₁ D.C₁.hM D.C₁.K D.C₁.hKt2 px).1 = D.M₁.t2 py.1 := by
        rw [hstep1]; simp [py, D.C₁.hM.t2_t2]
      have h4 := kFlags_two_sector D.C₁.hM D.C₁.K D.C₁.hKt2 px py hxy hyx z hsv hKz
      simpa only [px, py, D.C₁.hM.t2_t2] using h4
  -- No interior vertex of `A₁` carries any `K'`-flag!
  have hint_not_K' : ∀ (j : ℕ) (hj : j + 1 < A₁.length) (z : Fin D.M'.F),
      D.M'.SameVertex z (D.emb' (D.M₁.t0 (D.emb₁ (A₁[j]'(by omega))))) → K' z = false := by
    intro j hj z hsv
    by_contra hne
    have hKz : K' z = true := Bool.eq_true_of_not_eq_false hne
    have hKpz : D.K_plus z = true := by rw [hK'_def] at hKz; simp only [Bool.and_eq_true] at hKz; exact hKz.1
    have hnotA : ¬ ∃ u ∈ A₁, D.M'.SameEdge (D.emb' (D.emb₁ u)) z := by
      rw [hK'_def] at hKz; simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hKz
      exact hKz.2
    by_cases hlt : z.1 < D.M₁.F
    · obtain ⟨u, hzu⟩ : ∃ u : Fin D.M₁.F, z = D.emb' u := ⟨⟨z.1, hlt⟩, Fin.ext (by simp [D.hemb'_val])⟩
      rw [hzu, D.hKp_emb'] at hKpz
      have hsv₁ : D.M₁.SameVertex (D.M₁.t0 (D.emb₁ (A₁[j]'(by omega)))) u :=
        (D.hsameV_emb' _ _).mp (hzu ▸ hsv).symm
      rcases hint_kflags j hj u hsv₁ hKpz with rfl | rfl | rfl | rfl
      · apply hnotA; refine ⟨A₁[j]'(by omega), List.getElem_mem _, ?_⟩
        rw [hzu, ← D.ht0_emb']; exact D.M'.sameEdge_t0 _
      · apply hnotA; refine ⟨A₁[j]'(by omega), List.getElem_mem _, ?_⟩
        rw [hzu, ← D.ht2_emb', ← D.ht0_emb']
        exact (D.M'.sameEdge_t0 _).trans (D.M'.sameEdge_t2 _)
      · apply hnotA; refine ⟨A₁[j + 1]'hj, List.getElem_mem _, ?_⟩
        rw [hzu, ← D.ht2_emb']; exact D.M'.sameEdge_t2 _
      · apply hnotA; refine ⟨A₁[j + 1]'hj, List.getElem_mem _, ?_⟩
        rw [hzu]; exact D.M'.sameEdge_refl _
    · have hnd_bc₁ : D.C₁.bCycle.Nodup := D.C₁.hcycle_nd
      have hnot_u0 : ∀ (q : Fin D.M₁.F), q = D.emb₁ (B₁[0]'hB₁_pos) ∨ q = D.emb₁ (B₂[0]'hB₂_pos) →
          ¬ D.M₁.SameVertex (D.M₁.t0 (D.emb₁ (A₁[j]'(by omega)))) q := by
        intro q hq hsv₁
        have hq_mem : q ∈ D.C₁.bCycle := by
          rcases hq with rfl | rfl
          · rw [hbc₁]; exact List.mem_append_left _ (List.mem_map.mpr ⟨_, List.getElem_mem hB₁_pos, rfl⟩)
          · rw [hbc₁]; exact List.mem_append_right _ (List.mem_map.mpr ⟨_, List.getElem_mem hB₂_pos, rfl⟩)
        have hmem_j : D.emb₁ (A₁[j]'(by omega)) ∈ D.C₁.bCycle := by
          rw [hbc₁]; apply List.mem_append_left; rw [← hoff_get j (by omega)]
          exact List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩
        have hmem_j1 : D.emb₁ (A₁[j + 1]'hj) ∈ D.C₁.bCycle := by
          rw [hbc₁]; apply List.mem_append_left; rw [← hoff_get (j + 1) hj]
          exact List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩
        rcases hint_kflags j hj q hsv₁ (D.C₁.hcycle_K q hq_mem) with heq | heq | heq | heq
        · rcases D.C₁.hcycle_cover _ (D.C₁.hcycle_K _ hmem_j) with ⟨_, hno⟩ | ⟨hno, _⟩
          · exact hno (heq ▸ hq_mem)
          · exact hno hmem_j
        · rcases hA₂_consec with ⟨off2, hoff2_le, hoff2_get⟩ | ⟨off2, hoff2_le, hoff2_get⟩
          · have hmem2 : D.M₁.t2 (D.emb₁ (A₁[j]'(by omega))) ∈ D.C₁.bCycle := by
              rw [hbc₁]; apply List.mem_append_right; rw [← hoff2_get j (by omega)]
              exact List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩
            rcases D.C₁.hcycle_cover _ (D.C₁.hcycle_K _ hmem2) with ⟨_, hno⟩ | ⟨hno, _⟩
            · rw [← D.C₁.hM.t0_t2] at heq; exact hno (heq ▸ hq_mem)
            · exact hno hmem2
          · have hidx_q : B₁.length + (off2 + (A₁.length - 1 - j)) < D.C₁.bCycle.length := by
              rw [hbc₁_len]; omega
            have hget_2 : D.C₁.bCycle[B₁.length + (off2 + (A₁.length - 1 - j))]'hidx_q = q := by
              simp only [hbc₁, List.getElem_append_right (by simp : (B₁.map D.emb₁).length ≤ B₁.length + (off2 + (A₁.length - 1 - j))),
                List.length_map, Nat.add_sub_cancel_left, List.getElem_map]
              refine (hoff2_get (A₁.length - 1 - j) (by omega)).trans ?_
              have heq' : D.M₁.t0 (D.M₁.t2 (D.emb₁ (A₁[A₁.length - 1 - (A₁.length - 1 - j)]'(by omega)))) =
                  D.M₁.t2 (D.M₁.t0 (D.emb₁ (A₁[j]'(by omega)))) := by
                rw [D.C₁.hM.t0_t2]
                congr 3; exact getElem_eq_of_eq _ (by omega) (by omega)
              exact heq'.trans heq.symm
            have hinj := List.nodup_iff_injective_getElem.mp hnd_bc₁
            rcases hq with rfl | rfl
            · have hget_0 : D.C₁.bCycle[0]'(by rw [hbc₁_len]; omega) = D.emb₁ (B₁[0]'hB₁_pos) := by
                simp [hbc₁, hB₁_pos]
              have hfin := hinj (a₁ := ⟨B₁.length + (off2 + (A₁.length - 1 - j)), hidx_q⟩)
                (a₂ := ⟨0, by rw [hbc₁_len]; omega⟩) (hget_2.trans hget_0.symm)
              have hv := congrArg Fin.val hfin; dsimp only at hv; omega
            · have hget_0 : D.C₁.bCycle[B₁.length]'(by rw [hbc₁_len]; omega) = D.emb₁ (B₂[0]'hB₂_pos) := by
                simp [hbc₁, hB₂_pos]
              have hfin := hinj (a₁ := ⟨B₁.length + (off2 + (A₁.length - 1 - j)), hidx_q⟩)
                (a₂ := ⟨B₁.length, by rw [hbc₁_len]; omega⟩) (hget_2.trans hget_0.symm)
              have hv := congrArg Fin.val hfin; dsimp only at hv; omega
        · rcases hA₂_consec with ⟨off2, hoff2_le, hoff2_get⟩ | ⟨off2, hoff2_le, hoff2_get⟩
          · have hidx_q : B₁.length + (off2 + (j + 1)) < D.C₁.bCycle.length := by rw [hbc₁_len]; omega
            have hget_2 : D.C₁.bCycle[B₁.length + (off2 + (j + 1))]'hidx_q = q := by
              simp only [hbc₁, List.getElem_append_right (by simp : (B₁.map D.emb₁).length ≤ B₁.length + (off2 + (j + 1))),
                List.length_map, Nat.add_sub_cancel_left, List.getElem_map]
              exact (hoff2_get (j + 1) hj).trans heq.symm
            have hinj := List.nodup_iff_injective_getElem.mp hnd_bc₁
            rcases hq with rfl | rfl
            · have hget_0 : D.C₁.bCycle[0]'(by rw [hbc₁_len]; omega) = D.emb₁ (B₁[0]'hB₁_pos) := by
                simp [hbc₁, hB₁_pos]
              have hfin := hinj (a₁ := ⟨B₁.length + (off2 + (j + 1)), hidx_q⟩)
                (a₂ := ⟨0, by rw [hbc₁_len]; omega⟩) (hget_2.trans hget_0.symm)
              have hv := congrArg Fin.val hfin; dsimp only at hv; omega
            · have hget_0 : D.C₁.bCycle[B₁.length]'(by rw [hbc₁_len]; omega) = D.emb₁ (B₂[0]'hB₂_pos) := by
                simp [hbc₁, hB₂_pos]
              have hfin := hinj (a₁ := ⟨B₁.length + (off2 + (j + 1)), hidx_q⟩)
                (a₂ := ⟨B₁.length, by rw [hbc₁_len]; omega⟩) (hget_2.trans hget_0.symm)
              have hv := congrArg Fin.val hfin; dsimp only at hv; omega
          · have hmem2 : D.M₁.t0 (D.M₁.t2 (D.emb₁ (A₁[j + 1]'hj))) ∈ D.C₁.bCycle := by
              rw [hbc₁]; apply List.mem_append_right
              have heq' : D.M₁.t0 (D.M₁.t2 (D.emb₁ (A₁[j + 1]'hj))) = D.emb₁ (B₂[off2 + (A₁.length - 2 - j)]'(by omega)) :=
                (congrArg (fun x => D.M₁.t0 (D.M₁.t2 (D.emb₁ x))) (getElem_eq_of_eq _ (by omega) (by omega))).trans
                  (hoff2_get (A₁.length - 2 - j) (by omega)).symm
              rw [heq']; exact List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩
            rcases D.C₁.hcycle_cover _ (D.C₁.hcycle_K _ hmem2) with ⟨_, hno⟩ | ⟨hno, _⟩
            · rw [D.C₁.hM.t0_t0] at hno; exact hno (heq ▸ hq_mem)
            · exact hno hmem2
        · have hidx_q : off + (j + 1) < D.C₁.bCycle.length := by rw [hbc₁_len]; omega
          have hget_1 : D.C₁.bCycle[off + (j + 1)]'hidx_q = q := by
            simp only [hbc₁, List.getElem_append_left (by simp; omega : off + (j + 1) < (B₁.map D.emb₁).length),
              List.getElem_map, hoff_get (j + 1) hj, heq]
          have hinj := List.nodup_iff_injective_getElem.mp hnd_bc₁
          rcases hq with rfl | rfl
          · have hget_0 : D.C₁.bCycle[0]'(by rw [hbc₁_len]; omega) = D.emb₁ (B₁[0]'hB₁_pos) := by
              simp [hbc₁, hB₁_pos]
            have hfin := hinj (a₁ := ⟨off + (j + 1), hidx_q⟩)
              (a₂ := ⟨0, by rw [hbc₁_len]; omega⟩) (hget_1.trans hget_0.symm)
            have hv := congrArg Fin.val hfin; dsimp only at hv; omega
          · have hget_0 : D.C₁.bCycle[B₁.length]'(by rw [hbc₁_len]; omega) = D.emb₁ (B₂[0]'hB₂_pos) := by
              simp [hbc₁, hB₂_pos]
            have hfin := hinj (a₁ := ⟨off + (j + 1), hidx_q⟩)
              (a₂ := ⟨B₁.length, by rw [hbc₁_len]; omega⟩) (hget_1.trans hget_0.symm)
            have hv := congrArg Fin.val hfin; dsimp only at hv; omega
      rcases D.hnew_vert z (by omega) with ⟨h1, h⟩ | ⟨h2, h⟩ | ⟨t, h⟩
      · exact hnot_u0 _ (Or.inl rfl) ((D.hsameV_emb' _ _).mp (hsv.symm.trans h))
      · exact hnot_u0 _ (Or.inr rfl) ((D.hsameV_emb' _ _).mp (hsv.symm.trans h))
      · have hsv₁ := (D.hsameV_emb' _ _).mp (hsv.symm.trans h)
        have hnotK := D.hwVert_all_notK t _ hsv₁
        have hK : D.C₁.K (D.M₁.t0 (D.emb₁ (A₁[j]'(by omega)))) = true := by
          rw [D.C₁.hKt0, D.hemb₁_K]
          exact C.hcycle_K _ (by change _ ∈ C.bCycle; rw [hbc]; apply List.mem_append_left; rw [← hoff_get j (by omega)]; exact List.getElem_mem _)
        rw [hK] at hnotK; cases hnotK
  -- Distinctness of the `A₁.length - 1` interior vertices of `A₁`.
  have hint_inj : ∀ j₁ j₂ : Fin (A₁.length - 1),
      D.M₁.SameVertex (D.M₁.t0 (D.emb₁ (A₁[j₁.1]'(by omega)))) (D.M₁.t0 (D.emb₁ (A₁[j₂.1]'(by omega)))) →
      j₁ = j₂ := by
    intro j₁ j₂ hsv
    by_contra hne
    have hmem2 : D.emb₁ (A₁[j₂.1]'(by omega)) ∈ D.C₁.bCycle := by
      rw [hbc₁]; apply List.mem_append_left; rw [← hoff_get j₂.1 (by omega)]
      exact List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩
    have hK2 : D.C₁.K (D.M₁.t0 (D.emb₁ (A₁[j₂.1]'(by omega)))) = true := by
      rw [D.C₁.hKt0]; exact D.C₁.hcycle_K _ hmem2
    have hno_coll : ∀ (a b : Fin A₁.length), a ≠ b →
        ¬ D.M₁.SameEdge (D.emb₁ (A₁[a.1]'a.2)) (D.emb₁ (A₁[b.1]'b.2)) := by
      intro a b hab hse
      have ha_mem : D.emb₁ (A₁[a.1]'a.2) ∈ D.C₁.bCycle := by
        rw [hbc₁]; apply List.mem_append_left; rw [← hoff_get a.1 a.2]
        exact List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩
      have hb_mem : D.emb₁ (A₁[b.1]'b.2) ∈ D.C₁.bCycle := by
        rw [hbc₁]; apply List.mem_append_left; rw [← hoff_get b.1 b.2]
        exact List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩
      have hinj := List.nodup_iff_injective_getElem.mp D.C₁.hcycle_nd
      rcases (D.M₁.sameEdge_iff D.C₁.hM).mp hse with h | h | h | h
      · have hge : D.C₁.bCycle[off + a.1]'(by rw [hbc₁_len]; omega) = D.C₁.bCycle[off + b.1]'(by rw [hbc₁_len]; omega) := by
          simp only [hbc₁, List.getElem_append_left (by simp; omega : off + a.1 < (B₁.map D.emb₁).length),
            List.getElem_append_left (by simp; omega : off + b.1 < (B₁.map D.emb₁).length),
            List.getElem_map, hoff_get a.1 a.2, hoff_get b.1 b.2]; exact h.symm
        have hfin := hinj (a₁ := ⟨off + a.1, by rw [hbc₁_len]; omega⟩) (a₂ := ⟨off + b.1, by rw [hbc₁_len]; omega⟩) hge
        have hv := congrArg Fin.val hfin; dsimp only at hv; exact hab (Fin.ext (by omega))
      · rcases D.C₁.hcycle_cover _ (D.C₁.hcycle_K _ ha_mem) with ⟨_, hno⟩ | ⟨hno, _⟩
        · exact hno (h ▸ hb_mem)
        · exact hno ha_mem
      · rcases hA₂_consec with ⟨off2, hoff2_le, hoff2_get⟩ | ⟨off2, hoff2_le, hoff2_get⟩
        · have hge : D.C₁.bCycle[off + b.1]'(by rw [hbc₁_len]; omega) =
              D.C₁.bCycle[B₁.length + (off2 + a.1)]'(by rw [hbc₁_len]; omega) := by
            simp only [hbc₁, List.getElem_append_left (by simp; omega : off + b.1 < (B₁.map D.emb₁).length),
              List.getElem_append_right (by simp : (B₁.map D.emb₁).length ≤ B₁.length + (off2 + a.1)),
              List.length_map, Nat.add_sub_cancel_left, List.getElem_map, hoff_get b.1 b.2, hoff2_get a.1 a.2]; exact h
          have hfin := hinj (a₁ := ⟨off + b.1, by rw [hbc₁_len]; omega⟩) (a₂ := ⟨B₁.length + (off2 + a.1), by rw [hbc₁_len]; omega⟩) hge
          have hv := congrArg Fin.val hfin; dsimp only at hv; omega
        · have hmem2' : D.M₁.t0 (D.M₁.t2 (D.emb₁ (A₁[a.1]'a.2))) ∈ D.C₁.bCycle := by
            rw [hbc₁]; apply List.mem_append_right
            have heq' : D.M₁.t0 (D.M₁.t2 (D.emb₁ (A₁[a.1]'a.2))) = D.emb₁ (B₂[off2 + (A₁.length - 1 - a.1)]'(by omega)) :=
              (congrArg (fun x => D.M₁.t0 (D.M₁.t2 (D.emb₁ x))) (getElem_eq_of_eq _ (by omega) (by omega))).trans
                (hoff2_get (A₁.length - 1 - a.1) (by omega)).symm
            rw [heq']; exact List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩
          rcases D.C₁.hcycle_cover _ (D.C₁.hcycle_K _ hmem2') with ⟨_, hno⟩ | ⟨hno, _⟩
          · rw [D.C₁.hM.t0_t0] at hno; exact hno (h ▸ hb_mem)
          · exact hno hmem2'
      · rcases hA₂_consec with ⟨off2, hoff2_le, hoff2_get⟩ | ⟨off2, hoff2_le, hoff2_get⟩
        · have hmem2' : D.M₁.t2 (D.emb₁ (A₁[a.1]'a.2)) ∈ D.C₁.bCycle := by
            rw [hbc₁]; apply List.mem_append_right; rw [← hoff2_get a.1 a.2]
            exact List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩
          rcases D.C₁.hcycle_cover _ (D.C₁.hcycle_K _ hmem2') with ⟨_, hno⟩ | ⟨hno, _⟩
          · exact hno (h ▸ hb_mem)
          · exact hno hmem2'
        · have hge : D.C₁.bCycle[off + b.1]'(by rw [hbc₁_len]; omega) =
              D.C₁.bCycle[B₁.length + (off2 + (A₁.length - 1 - a.1))]'(by rw [hbc₁_len]; omega) := by
            simp only [hbc₁, List.getElem_append_left (by simp; omega : off + b.1 < (B₁.map D.emb₁).length),
              List.getElem_append_right (by simp : (B₁.map D.emb₁).length ≤ B₁.length + (off2 + (A₁.length - 1 - a.1))),
              List.length_map, Nat.add_sub_cancel_left, List.getElem_map, hoff_get b.1 b.2]
            refine h.trans ((hoff2_get (A₁.length - 1 - a.1) (by omega)).trans ?_).symm
            exact congrArg (fun x => D.M₁.t0 (D.M₁.t2 (D.emb₁ x))) (getElem_eq_of_eq _ (by omega) (by omega))
          have hfin := hinj (a₁ := ⟨off + b.1, by rw [hbc₁_len]; omega⟩)
            (a₂ := ⟨B₁.length + (off2 + (A₁.length - 1 - a.1)), by rw [hbc₁_len]; omega⟩) hge
          have hv := congrArg Fin.val hfin; dsimp only at hv; omega
    rcases hint_kflags j₁.1 (by omega) _ hsv hK2 with h | h | h | h
    · exact hno_coll ⟨j₂.1, by omega⟩ ⟨j₁.1, by omega⟩ (fun he => hne (Fin.ext (congrArg Fin.val he).symm))
        ((D.M₁.sameEdge_t0 _).trans ((show D.M₁.SameEdge _ _ by rw [h]; exact D.M₁.sameEdge_refl _).trans (D.M₁.sameEdge_t0 _).symm))
    · exact hno_coll ⟨j₂.1, by omega⟩ ⟨j₁.1, by omega⟩ (fun he => hne (Fin.ext (congrArg Fin.val he).symm))
        ((D.M₁.sameEdge_t0 _).trans ((show D.M₁.SameEdge _ _ by rw [h]; exact D.M₁.sameEdge_refl _).trans ((D.M₁.sameEdge_t0 _).trans (D.M₁.sameEdge_t2 _)).symm))
    · by_cases hjeq : j₂.1 = j₁.1 + 1
      · have heq := getElem_eq_of_eq (by omega : j₂.1 < A₁.length) (by omega : j₁.1 + 1 < A₁.length) hjeq
        rw [heq] at h; exact D.C₁.hM.t0_ne_t2 _ h
      · exact hno_coll ⟨j₂.1, by omega⟩ ⟨j₁.1 + 1, by omega⟩ (fun he => hjeq (congrArg Fin.val he))
          ((D.M₁.sameEdge_t0 _).trans ((show D.M₁.SameEdge _ _ by rw [h]; exact D.M₁.sameEdge_refl _).trans (D.M₁.sameEdge_t2 _).symm))
    · by_cases hjeq : j₂.1 = j₁.1 + 1
      · have heq := getElem_eq_of_eq (by omega : j₂.1 < A₁.length) (by omega : j₁.1 + 1 < A₁.length) hjeq
        rw [heq] at h; exact D.C₁.hM.t0_ne _ h
      · exact hno_coll ⟨j₂.1, by omega⟩ ⟨j₁.1 + 1, by omega⟩ (fun he => hjeq (congrArg Fin.val he))
          ((D.M₁.sameEdge_t0 _).trans (show D.M₁.SameEdge _ _ by rw [h]; exact D.M₁.sameEdge_refl _))
  -- Build the injection `V(K') ⊕ Fin (A₁.length - 1) ↪ V(C₁.K) ⊕ Fin D.r`!
  let VK' := { v : Quot D.M'.vStep // ∃ z, Quot.mk D.M'.vStep z = v ∧ K' z = true }
  let VK₁ := { v : Quot D.M₁.vStep // ∃ z, Quot.mk D.M₁.vStep z = v ∧ D.C₁.K z = true }
  let f : VK' ⊕ Fin (A₁.length - 1) → VK₁ ⊕ Fin D.r := fun s =>
    match s with
    | Sum.inl v =>
      have hKp : D.K_plus v.2.choose = true := by
        have h := v.2.choose_spec.2; rw [hK'_def] at h; simp only [Bool.and_eq_true] at h; exact h.1
      if h : ∃ u : Fin D.M₁.F, D.C₁.K u = true ∧ D.M'.SameVertex v.2.choose (D.emb' u) then
        Sum.inl ⟨Quot.mk D.M₁.vStep h.choose, ⟨h.choose, rfl, h.choose_spec.1⟩⟩
      else
        have hw : ∃ t : Fin D.r, D.M'.SameVertex v.2.choose (D.emb' (D.wVert t)) :=
          (D.hKp_vert_cover v.2.choose hKp).resolve_left h
        Sum.inr hw.choose
    | Sum.inr j =>
      let u := D.M₁.t0 (D.emb₁ (A₁[j.1]'(by omega)))
      Sum.inl ⟨Quot.mk D.M₁.vStep u, ⟨u, rfl, by
        rw [D.C₁.hKt0, D.hemb₁_K]
        exact C.hcycle_K _ (by change _ ∈ C.bCycle; rw [hbc]; apply List.mem_append_left; rw [← hoff_get j.1 (by omega)]; exact List.getElem_mem _)⟩⟩
  have hf_inj : Function.Injective f := by
    rintro (v₁ | j₁) (v₂ | j₂) hfeq
    · dsimp only [f] at hfeq
      by_cases h₁ : ∃ u : Fin D.M₁.F, D.C₁.K u = true ∧ D.M'.SameVertex v₁.2.choose (D.emb' u)
      · by_cases h₂ : ∃ u : Fin D.M₁.F, D.C₁.K u = true ∧ D.M'.SameVertex v₂.2.choose (D.emb' u)
        · simp only [h₁, h₂, ↓reduceDIte] at hfeq
          have hsv₁ : D.M₁.SameVertex h₁.choose h₂.choose := congrArg (fun x => Subtype.val x) (Sum.inl.inj hfeq)
          have hsv' : D.M'.SameVertex v₁.2.choose v₂.2.choose :=
            h₁.choose_spec.2.trans (((D.hsameV_emb' _ _).mpr hsv₁).trans h₂.choose_spec.2.symm)
          exact congrArg Sum.inl (Subtype.ext (v₁.2.choose_spec.1.symm.trans (hsv'.trans v₂.2.choose_spec.1)))
        · simp only [h₁, h₂, ↓reduceDIte] at hfeq; cases hfeq
      · by_cases h₂ : ∃ u : Fin D.M₁.F, D.C₁.K u = true ∧ D.M'.SameVertex v₂.2.choose (D.emb' u)
        · simp only [h₁, h₂, ↓reduceDIte] at hfeq; cases hfeq
        · simp only [h₁, h₂, ↓reduceDIte] at hfeq
          have hteq := Sum.inr.inj hfeq
          have hw1 := (D.hKp_vert_cover v₁.2.choose (by have h := v₁.2.choose_spec.2; rw [hK'_def] at h; exact (Bool.and_eq_true _ _).mp h |>.1)).resolve_left h₁
          have hw2 := (D.hKp_vert_cover v₂.2.choose (by have h := v₂.2.choose_spec.2; rw [hK'_def] at h; exact (Bool.and_eq_true _ _).mp h |>.1)).resolve_left h₂
          have hsv' : D.M'.SameVertex v₁.2.choose v₂.2.choose :=
            hw1.choose_spec.trans (hteq ▸ hw2.choose_spec.symm)
          exact congrArg Sum.inl (Subtype.ext (v₁.2.choose_spec.1.symm.trans (hsv'.trans v₂.2.choose_spec.1)))
    · exfalso; dsimp only [f] at hfeq
      by_cases h₁ : ∃ u : Fin D.M₁.F, D.C₁.K u = true ∧ D.M'.SameVertex v₁.2.choose (D.emb' u)
      · simp only [h₁, ↓reduceDIte] at hfeq
        have hsv₁ : D.M₁.SameVertex h₁.choose (D.M₁.t0 (D.emb₁ (A₁[j₂.1]'(by omega)))) :=
          congrArg Subtype.val (Sum.inl.inj hfeq)
        have hsv' : D.M'.SameVertex v₁.2.choose (D.emb' (D.M₁.t0 (D.emb₁ (A₁[j₂.1]'(by omega))))) :=
          h₁.choose_spec.2.trans ((D.hsameV_emb' _ _).mpr hsv₁)
        have hfalse := hint_not_K' j₂.1 (by omega) v₁.2.choose hsv'
        rw [v₁.2.choose_spec.2] at hfalse; cases hfalse
      · simp only [h₁, ↓reduceDIte] at hfeq; cases hfeq
    · exfalso; dsimp only [f] at hfeq
      by_cases h₂ : ∃ u : Fin D.M₁.F, D.C₁.K u = true ∧ D.M'.SameVertex v₂.2.choose (D.emb' u)
      · simp only [h₂, ↓reduceDIte] at hfeq
        have hsv₁ : D.M₁.SameVertex (D.M₁.t0 (D.emb₁ (A₁[j₁.1]'(by omega)))) h₂.choose :=
          congrArg Subtype.val (Sum.inl.inj hfeq)
        have hsv' : D.M'.SameVertex v₂.2.choose (D.emb' (D.M₁.t0 (D.emb₁ (A₁[j₁.1]'(by omega))))) :=
          h₂.choose_spec.2.trans ((D.hsameV_emb' _ _).mpr hsv₁.symm)
        have hfalse := hint_not_K' j₁.1 (by omega) v₂.2.choose hsv'
        rw [v₂.2.choose_spec.2] at hfalse; cases hfalse
      · simp only [h₂, ↓reduceDIte] at hfeq; cases hfeq
    · exact congrArg Sum.inr (hint_inj j₁ j₂ (congrArg Subtype.val (Sum.inl.inj hfeq)))
  haveI : Finite (Quot D.M₁.vStep) := Finite.of_surjective (Quot.mk D.M₁.vStep) Quot.exists_rep
  haveI : Fintype VK₁ := Fintype.ofFinite VK₁
  have hle_card : Nat.card (VK' ⊕ Fin (A₁.length - 1)) ≤ Nat.card (VK₁ ⊕ Fin D.r) :=
    Nat.card_le_card_of_injective f hf_inj
  rw [Nat.card_sum, Nat.card_sum, Nat.card_fin, Nat.card_fin] at hle_card
  have h0_lt : 0 < D.C₁_arc.length := by rw [D.hC₁_len]; omega
  let x0 : { z : Fin D.M'.F // K' z = true } := ⟨D.C₁_arc[0]'h0_lt, by
    rw [hK'_def, D.hKp_new _ (D.hC₁_new _ (List.getElem_mem h0_lt))]
    have hnot : ¬ ∃ u ∈ A₁, D.M'.SameEdge (D.emb' (D.emb₁ u)) (D.C₁_arc[0]'h0_lt) := by
      rintro ⟨u, _, hse⟩
      have hge := D.hC₁_new _ (List.getElem_mem h0_lt)
      rcases (D.M'.sameEdge_iff D.hM').mp hse with h | h | h | h
      · have := congrArg Fin.val h; rw [D.hemb'_val] at this; have := (D.emb₁ u).2; omega
      · rw [D.ht0_emb'] at h; have := congrArg Fin.val h; rw [D.hemb'_val] at this; have := (D.M₁.t0 (D.emb₁ u)).2; omega
      · rw [D.ht2_emb'] at h; have := congrArg Fin.val h; rw [D.hemb'_val] at this; have := (D.M₁.t2 (D.emb₁ u)).2; omega
      · rw [D.ht2_emb', D.ht0_emb'] at h; have := congrArg Fin.val h; rw [D.hemb'_val] at this; have := (D.M₁.t0 (D.M₁.t2 (D.emb₁ u))).2; omega
    simp [hnot]⟩
  have hchi' := slit_eulerChar D.hM' K' hK't0 hK't2 hS'_closed x0 (h1face x0)
  have hchi_M₁ := D.C₁.map_eulerChar_eq hU
  have hle2 := Map.eulerChar_le_two hS'_closed
  have hchi_eq : D.M'.eulerChar = D.M₁.eulerChar := D.heuler.trans D.heuler₁.symm
  change (D.M'.slit D.hM' K' hK't0 hK't2).eulerChar = 2
  have hV_le : kVertCount D.M' K' + (A₁.length - 1) ≤ kVertCount D.M₁ D.C₁.K + D.r := hle_card
  omega

open Classical in
/-- Helper: `kEdgeCount` after adding `r + 1` chord edges and deleting the `A₁.length` edges of `A₁`. -/
private lemma cutPaste_kEdgeCount {M : Map} {U : List PLetter} (C : CutData M U)
    {B₁ B₂ : List (Fin M.F)} (hbc : C.bCycle = B₁ ++ B₂)
    (D : ChordSplitData C B₁ B₂ hbc)
    {A₁ : List (Fin M.F)} (hA₁_sub : ∀ x ∈ A₁, x ∈ B₁)
    (hA₁_no_sameEdge : ∀ (i j : Fin A₁.length), i ≠ j →
      ¬ D.M₁.SameEdge (D.emb₁ (A₁[i.1]'i.2)) (D.emb₁ (A₁[j.1]'j.2)))
    (K' : Fin D.M'.F → Bool)
    (hK't0 : ∀ z, K' (D.M'.t0 z) = K' z) (hK't2 : ∀ z, K' (D.M'.t2 z) = K' z)
    (hK'_def : ∀ z : Fin D.M'.F, K' z = (D.K_plus z && !decide (∃ u ∈ A₁, D.M'.SameEdge (D.emb' (D.emb₁ u)) z))) :
    kEdgeCount D.M' K' + A₁.length = kEdgeCount D.M₁ D.C₁.K + (D.r + 1) := by
  classical
  have h1 := card_kFlags_eq_four_mul D.hM' K' hK't0 hK't2
  have h2 := card_kFlags_eq_four_mul D.C₁.hM D.C₁.K D.C₁.hKt0 D.C₁.hKt2
  -- Bijection between `{z // K' z = true} ⊕ (Fin A₁.length × Fin 4)` and
  -- `{z // D.C₁.K z = true} ⊕ Fin (4 * (D.r + 1))`!
  let edgeFlag : Fin A₁.length × Fin 4 → Fin D.M₁.F := fun ⟨i, k⟩ =>
    let u := D.emb₁ (A₁[i.1]'i.2)
    match k with
    | ⟨0, _⟩ => u
    | ⟨1, _⟩ => D.M₁.t0 u
    | ⟨2, _⟩ => D.M₁.t2 u
    | ⟨3, _⟩ => D.M₁.t0 (D.M₁.t2 u)
  have hA₁_K₁ : ∀ i : Fin A₁.length, D.C₁.K (D.emb₁ (A₁[i.1]'i.2)) = true := fun i => by
    rw [D.hemb₁_K]; exact C.hcycle_K _ (by change _ ∈ C.bCycle; rw [hbc]; exact List.mem_append_left _ (hA₁_sub _ (List.getElem_mem i.2)))
  have hedgeFlag_K : ∀ p, D.C₁.K (edgeFlag p) = true := fun ⟨i, k⟩ => by
    fin_cases k
    · exact hA₁_K₁ i
    · rw [D.C₁.hKt0]; exact hA₁_K₁ i
    · rw [D.C₁.hKt2]; exact hA₁_K₁ i
    · rw [D.C₁.hKt0, D.C₁.hKt2]; exact hA₁_K₁ i
  have hedgeFlag_se : ∀ p : Fin A₁.length × Fin 4,
      D.M'.SameEdge (D.emb' (D.emb₁ (A₁[p.1.1]'p.1.2))) (D.emb' (edgeFlag p)) := fun ⟨i, k⟩ => by
    fin_cases k
    · exact D.M'.sameEdge_refl _
    · rw [← D.ht0_emb']; exact D.M'.sameEdge_t0 _
    · rw [← D.ht2_emb']; exact D.M'.sameEdge_t2 _
    · rw [← D.ht0_emb', ← D.ht2_emb']; exact (D.M'.sameEdge_t2 _).trans (D.M'.sameEdge_t0 _)
  have hedgeFlag_inj : Function.Injective edgeFlag := by
    rintro ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ heq
    have hi : i₁ = i₂ := by
      by_contra hne
      have hse' : D.M'.SameEdge (D.emb' (D.emb₁ (A₁[i₁.1]'i₁.2))) (D.emb' (D.emb₁ (A₁[i₂.1]'i₂.2))) :=
        (hedgeFlag_se ⟨i₁, k₁⟩).trans ((congrArg D.emb' heq) ▸ (hedgeFlag_se ⟨i₂, k₂⟩).symm)
      have hse₁ : D.M₁.SameEdge (D.emb₁ (A₁[i₁.1]'i₁.2)) (D.emb₁ (A₁[i₂.1]'i₂.2)) := by
        rcases (D.M'.sameEdge_iff D.hM').mp hse' with h | h | h | h
        · have : D.emb₁ (A₁[i₁.1]'i₁.2) = D.emb₁ (A₁[i₂.1]'i₂.2) :=
            Fin.ext (by have := congrArg Fin.val h; simpa [D.hemb'_val] using this.symm)
          exact this ▸ D.M₁.sameEdge_refl _
        · rw [D.ht0_emb'] at h
          have : D.M₁.t0 (D.emb₁ (A₁[i₁.1]'i₁.2)) = D.emb₁ (A₁[i₂.1]'i₂.2) :=
            Fin.ext (by have := congrArg Fin.val h; simpa [D.hemb'_val] using this.symm)
          exact this ▸ D.M₁.sameEdge_t0 _
        · rw [D.ht2_emb'] at h
          have : D.M₁.t2 (D.emb₁ (A₁[i₁.1]'i₁.2)) = D.emb₁ (A₁[i₂.1]'i₂.2) :=
            Fin.ext (by have := congrArg Fin.val h; simpa [D.hemb'_val] using this.symm)
          exact this ▸ D.M₁.sameEdge_t2 _
        · rw [D.ht2_emb', D.ht0_emb'] at h
          have : D.M₁.t0 (D.M₁.t2 (D.emb₁ (A₁[i₁.1]'i₁.2))) = D.emb₁ (A₁[i₂.1]'i₂.2) :=
            Fin.ext (by have := congrArg Fin.val h; simpa [D.hemb'_val] using this.symm)
          exact this ▸ (D.M₁.sameEdge_t2 _).trans (D.M₁.sameEdge_t0 _)
      exact hA₁_no_sameEdge i₁ i₂ hne hse₁
    subst hi
    have h4 := D.C₁.hM.t0_ne (D.emb₁ (A₁[i₁.1]'i₁.2))
    have h5 := D.C₁.hM.t2_ne (D.emb₁ (A₁[i₁.1]'i₁.2))
    have h6 := D.C₁.hM.t0_ne_t2 (D.emb₁ (A₁[i₁.1]'i₁.2))
    have h7 := D.C₁.hM.t0_t2_ne (D.emb₁ (A₁[i₁.1]'i₁.2))
    fin_cases k₁ <;> fin_cases k₂ <;> simp only [edgeFlag] at heq
    all_goals first | rfl | exact absurd heq h4 | exact absurd heq.symm h4 |
      exact absurd heq h5 | exact absurd heq.symm h5 |
      exact absurd heq h6 | exact absurd heq.symm h6 |
      exact absurd heq h7 | exact absurd heq.symm h7 |
      (exfalso; exact h5 (D.C₁.hM.t0_injective heq)) |
      (exfalso; exact h5 (D.C₁.hM.t0_injective heq.symm)) |
      (exfalso; exact h4 (D.C₁.hM.t2_injective (by rw [← D.C₁.hM.t0_t2]; exact heq))) |
      (exfalso; exact h4 (D.C₁.hM.t2_injective (by rw [← D.C₁.hM.t0_t2]; exact heq.symm)))
  -- Now finish the bijection `f`!
  let f : { z : Fin D.M'.F // K' z = true } ⊕ (Fin A₁.length × Fin 4) →
          { u : Fin D.M₁.F // D.C₁.K u = true } ⊕ Fin (4 * (D.r + 1)) := fun s =>
    match s with
    | Sum.inl ⟨z, hz⟩ =>
      if h : z.1 < D.M₁.F then
        have hKp : D.K_plus z = true := by rw [hK'_def] at hz; exact (Bool.and_eq_true _ _).mp hz |>.1
        have hKu : D.C₁.K ⟨z.1, h⟩ = true := by
          have heq : z = D.emb' ⟨z.1, h⟩ := Fin.ext (by simp [D.hemb'_val])
          rwa [heq, D.hKp_emb'] at hKp
        Sum.inl ⟨⟨z.1, h⟩, hKu⟩
      else
        Sum.inr ⟨z.1 - D.M₁.F, by have := D.hF'; omega⟩
    | Sum.inr p => Sum.inl ⟨edgeFlag p, hedgeFlag_K p⟩
  have hbij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro (⟨z₁, hz₁⟩ | p₁) (⟨z₂, hz₂⟩ | p₂) hfeq
      · dsimp only [f] at hfeq
        by_cases h₁ : z₁.1 < D.M₁.F
        · by_cases h₂ : z₂.1 < D.M₁.F
          · simp only [h₁, h₂, ↓reduceDIte] at hfeq
            exact congrArg Sum.inl (Subtype.ext (Fin.ext (congrArg (fun x => x.1.1) (Sum.inl.inj hfeq))))
          · simp only [h₁, h₂, ↓reduceDIte] at hfeq; cases hfeq
        · by_cases h₂ : z₂.1 < D.M₁.F
          · simp only [h₁, h₂, ↓reduceDIte] at hfeq; cases hfeq
          · simp only [h₁, h₂, ↓reduceDIte] at hfeq
            have hv : z₁.1 - D.M₁.F = z₂.1 - D.M₁.F := congrArg Fin.val (Sum.inr.inj hfeq)
            have hge1 : D.M₁.F ≤ z₁.1 := Nat.le_of_not_lt h₁
            have hge2 : D.M₁.F ≤ z₂.1 := Nat.le_of_not_lt h₂
            have hzeq : z₁.1 = z₂.1 := by omega
            exact congrArg Sum.inl (Subtype.ext (Fin.ext hzeq))
      · exfalso; dsimp only [f] at hfeq
        by_cases h₁ : z₁.1 < D.M₁.F
        · simp only [h₁, ↓reduceDIte] at hfeq
          have hu : (⟨z₁.1, h₁⟩ : Fin D.M₁.F) = edgeFlag p₂ := congrArg Subtype.val (Sum.inl.inj hfeq)
          have hz_eq : z₁ = D.emb' (edgeFlag p₂) := Fin.ext (by rw [D.hemb'_val, ← hu])
          rw [hK'_def] at hz₁
          have hnot := (decide_eq_false_iff_not.mp (Bool.not_eq_true' _ |>.mp ((Bool.and_eq_true _ _).mp hz₁).2))
          exact hnot ⟨A₁[p₂.1.1]'p₂.1.2, List.getElem_mem _, hz_eq ▸ hedgeFlag_se p₂⟩
        · simp only [h₁, ↓reduceDIte] at hfeq; cases hfeq
      · exfalso; dsimp only [f] at hfeq
        by_cases h₂ : z₂.1 < D.M₁.F
        · simp only [h₂, ↓reduceDIte] at hfeq
          have hu : edgeFlag p₁ = ⟨z₂.1, h₂⟩ := congrArg Subtype.val (Sum.inl.inj hfeq)
          have hz_eq : z₂ = D.emb' (edgeFlag p₁) := Fin.ext (by rw [D.hemb'_val, hu])
          rw [hK'_def] at hz₂
          have hnot := (decide_eq_false_iff_not.mp (Bool.not_eq_true' _ |>.mp ((Bool.and_eq_true _ _).mp hz₂).2))
          exact hnot ⟨A₁[p₁.1.1]'p₁.1.2, List.getElem_mem _, hz_eq ▸ hedgeFlag_se p₁⟩
        · simp only [h₂, ↓reduceDIte] at hfeq; cases hfeq
      · exact congrArg Sum.inr (hedgeFlag_inj (congrArg Subtype.val (Sum.inl.inj hfeq)))
    · rintro (⟨u, hu⟩ | j)
      · by_cases hA : ∃ v ∈ A₁, D.M'.SameEdge (D.emb' (D.emb₁ v)) (D.emb' u)
        · obtain ⟨v, hv, hse⟩ := hA
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
          rcases (D.M'.sameEdge_iff D.hM').mp hse with h | h | h | h
          · refine ⟨Sum.inr (⟨i, hi⟩, ⟨0, by omega⟩), congrArg Sum.inl (Subtype.ext ?_)⟩
            exact Fin.ext (by dsimp only [edgeFlag]; have := congrArg Fin.val h; simpa [D.hemb'_val] using this.symm)
          · refine ⟨Sum.inr (⟨i, hi⟩, ⟨1, by omega⟩), congrArg Sum.inl (Subtype.ext ?_)⟩
            rw [D.ht0_emb'] at h
            exact Fin.ext (by dsimp only [edgeFlag]; have := congrArg Fin.val h; simpa [D.hemb'_val] using this.symm)
          · refine ⟨Sum.inr (⟨i, hi⟩, ⟨2, by omega⟩), congrArg Sum.inl (Subtype.ext ?_)⟩
            rw [D.ht2_emb'] at h
            exact Fin.ext (by dsimp only [edgeFlag]; have := congrArg Fin.val h; simpa [D.hemb'_val] using this.symm)
          · refine ⟨Sum.inr (⟨i, hi⟩, ⟨3, by omega⟩), congrArg Sum.inl (Subtype.ext ?_)⟩
            rw [D.ht2_emb', D.ht0_emb'] at h
            exact Fin.ext (by dsimp only [edgeFlag]; have := congrArg Fin.val h; simpa [D.hemb'_val] using this.symm)
        · refine ⟨Sum.inl ⟨D.emb' u, by rw [hK'_def, D.hKp_emb', hu]; simp [hA]⟩, ?_⟩
          simp [f, D.hemb'_val, u.2]
      · let z : Fin D.M'.F := ⟨D.M₁.F + j.1, by have := D.hF'; omega⟩
        have hz_val : z.1 = D.M₁.F + j.1 := rfl
        have hnotA : ¬ ∃ v ∈ A₁, D.M'.SameEdge (D.emb' (D.emb₁ v)) z := by
          rintro ⟨v, _, hse⟩
          rcases (D.M'.sameEdge_iff D.hM').mp hse with h | h | h | h
          · have := congrArg Fin.val h; rw [D.hemb'_val, hz_val] at this; have := (D.emb₁ v).2; omega
          · rw [D.ht0_emb'] at h; have := congrArg Fin.val h; rw [D.hemb'_val, hz_val] at this; have := (D.M₁.t0 (D.emb₁ v)).2; omega
          · rw [D.ht2_emb'] at h; have := congrArg Fin.val h; rw [D.hemb'_val, hz_val] at this; have := (D.M₁.t2 (D.emb₁ v)).2; omega
          · rw [D.ht2_emb', D.ht0_emb'] at h; have := congrArg Fin.val h; rw [D.hemb'_val, hz_val] at this; have := (D.M₁.t0 (D.M₁.t2 (D.emb₁ v))).2; omega
        refine ⟨Sum.inl ⟨z, by rw [hK'_def, D.hKp_new z (by simp [z])]; simp [hnotA]⟩, ?_⟩
        have hge : ¬ z.1 < D.M₁.F := by simp [z]
        simp [f, hge, z]
  have hc := Nat.card_congr (Equiv.ofBijective f hbij)
  rw [Nat.card_sum, Nat.card_sum, Nat.card_prod, Nat.card_fin, Nat.card_fin, Nat.card_fin] at hc
  omega

open Classical in
/-- Helper: `inlStep D.M' K'` connects all flags of `D.M'`, so `D.M'.slit K'` is closed. -/
private lemma cutPaste_slit_isClosed {M : Map} {U : List PLetter} (C : CutData M U)
    {B₁ B₂ : List (Fin M.F)} (hbc : C.bCycle = B₁ ++ B₂)
    (D : ChordSplitData C B₁ B₂ hbc)
    {A₁ : List (Fin M.F)} (hA₁_ne : A₁ ≠ [])
    (hA₁_mem1 : ∀ x ∈ A₁, x ∈ B₁)
    (hA₂_bridge : ∃ x ∈ A₁,
      D.emb' (D.M₁.t2 (D.emb₁ x)) ∈ B₂.map (D.emb' ∘ D.emb₁) ∨
      D.emb' (D.M₁.t0 (D.M₁.t2 (D.emb₁ x))) ∈ B₂.map (D.emb' ∘ D.emb₁))
    (K' : Fin D.M'.F → Bool)
    (hK't0 : ∀ z, K' (D.M'.t0 z) = K' z) (hK't2 : ∀ z, K' (D.M'.t2 z) = K' z)
    (hK'_def : ∀ z : Fin D.M'.F, K' z = (D.K_plus z && !decide (∃ u ∈ A₁, D.M'.SameEdge (D.emb' (D.emb₁ u)) z))) :
    (D.M'.slit D.hM' K' hK't0 hK't2).IsClosed := by
  apply slit_isClosed_of_inl_connected
  have hmono : ∀ a b : Fin D.M'.F,
      Relation.EqvGen (inlStep D.M' D.K_plus) a b → Relation.EqvGen (inlStep D.M' K') a b := by
    intro a b h
    refine eqvGen_map' id (fun u v huv => ?_) h
    rcases huv with rfl | rfl | ⟨hKp, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨by dsimp only [id]; rw [hK'_def, hKp]; rfl, rfl⟩)
  obtain ⟨x, hxA, hxB2⟩ := hA₂_bridge
  let z1 := D.emb' (D.emb₁ x)
  have hz1_conn : Relation.EqvGen (inlStep D.M' K') z1 (D.C₁_arc[0]'(by rw [D.hC₁_len]; omega)) :=
    hmono _ _ (D.hcyc1_conn z1 (List.mem_append_left _ (List.mem_map.mpr ⟨x, hA₁_mem1 x hxA, rfl⟩)))
  have hz1_K' : K' z1 = false := by
    rw [hK'_def]
    have hex : ∃ u ∈ A₁, D.M'.SameEdge (D.emb' (D.emb₁ u)) z1 := ⟨x, hxA, D.M'.sameEdge_refl _⟩
    simp [hex]
  have hbridge_step : Relation.EqvGen (inlStep D.M' K') z1 (D.M'.t2 z1) :=
    Relation.EqvGen.rel _ _ (Or.inr (Or.inr ⟨hz1_K', rfl⟩))
  have hz2_conn : Relation.EqvGen (inlStep D.M' K') (D.M'.t2 z1)
      (D.C₂_arc[0]'(by rw [D.hC₂_eq]; simp [D.hC₁_len])) := by
    rcases hxB2 with hm | hm
    · rw [show D.M'.t2 z1 = D.emb' (D.M₁.t2 (D.emb₁ x)) from D.ht2_emb' _]
      exact hmono _ _ (D.hcyc2_conn _ (List.mem_append_left _ hm))
    · have ht0 : Relation.EqvGen (inlStep D.M' K') (D.M'.t2 z1) (D.M'.t0 (D.M'.t2 z1)) :=
        Relation.EqvGen.rel _ _ (Or.inl rfl)
      have heq : D.M'.t0 (D.M'.t2 z1) = D.emb' (D.M₁.t0 (D.M₁.t2 (D.emb₁ x))) := by
        dsimp only [z1]; rw [D.ht2_emb', D.ht0_emb']
      rw [heq] at ht0
      exact Relation.EqvGen.trans _ _ _ ht0 (hmono _ _ (D.hcyc2_conn _ (List.mem_append_left _ hm)))
  have h12 : Relation.EqvGen (inlStep D.M' K')
      (D.C₂_arc[0]'(by rw [D.hC₂_eq]; simp [D.hC₁_len]))
      (D.C₁_arc[0]'(by rw [D.hC₁_len]; omega)) :=
    Relation.EqvGen.trans _ _ _ hz2_conn.symm (Relation.EqvGen.trans _ _ _ hbridge_step.symm hz1_conn)
  have hto : ∀ z : Fin D.M'.F,
      Relation.EqvGen (inlStep D.M' K') z (D.C₁_arc[0]'(by rw [D.hC₁_len]; omega)) := fun z => by
    rcases D.hinl_two_comp z with h1 | h2
    · exact hmono _ _ h1
    · exact Relation.EqvGen.trans _ _ _ (hmono _ _ h2) h12
  intro a b
  exact Relation.EqvGen.trans _ _ _ (hto a) (hto b).symm

/-- Helper: cyclic `walkOut` step transfers across any rotation of a list. -/
private lemma walkOut_cycle_rotate {M : Map} (hM : M.IsClosed) (K : Fin M.F → Bool)
    (hKt0 : ∀ z, K (M.t0 z) = K z) (hKt2 : ∀ z, K (M.t2 z) = K z)
    (L : List (Fin M.F)) (hK : ∀ z ∈ L, K z = true)
    (hstep : ∀ i : Fin L.length,
      (walkOut M hM K hKt2 ⟨M.t0 (L[i.1]'i.2), by rw [hKt0]; exact hK _ (List.getElem_mem i.2)⟩).1 =
      L[(i.1 + 1) % L.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)))
    (s : ℕ) (i : Fin (L.rotate s).length) :
    (walkOut M hM K hKt2 ⟨M.t0 ((L.rotate s)[i.1]'i.2),
      by rw [hKt0]; exact hK _ ((List.mem_rotate).mp (List.getElem_mem i.2))⟩).1 =
    (L.rotate s)[(i.1 + 1) % (L.rotate s).length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)) := by
  have hlen : (L.rotate s).length = L.length := List.length_rotate L s
  have hpos : 0 < L.length := by rw [← hlen]; exact Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
  have hg1 : (L.rotate s)[i.1]'i.2 = L[(i.1 + s) % L.length]'(Nat.mod_lt _ hpos) :=
    List.getElem_rotate (h := i.2)
  have hg2 : (L.rotate s)[(i.1 + 1) % (L.rotate s).length]'(Nat.mod_lt _ (by omega)) =
      L[(((i.1 + s) % L.length) + 1) % L.length]'(Nat.mod_lt _ hpos) := by
    refine (List.getElem_rotate (l := L) (n := s) (k := (i.1 + 1) % (L.rotate s).length)
      (h := Nat.mod_lt _ (by omega))).trans (getElem_eq_of_eq _ _ ?_)
    have h1 : (i.1 + 1) % (L.rotate s).length = (i.1 + 1) % L.length :=
      congrArg (fun n => (i.1 + 1) % n) hlen
    rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        Nat.add_mod ((i.1 + s) % _), Nat.mod_mod, ← Nat.add_mod]
    congr 1; omega
  have ha : (⟨M.t0 ((L.rotate s)[i.1]'i.2),
        by rw [hKt0]; exact hK _ ((List.mem_rotate).mp (List.getElem_mem i.2))⟩ : { z // K z = true }) =
      ⟨M.t0 (L[(i.1 + s) % L.length]'(Nat.mod_lt _ hpos)), by rw [hKt0]; exact hK _ (List.getElem_mem _)⟩ :=
    Subtype.ext (congrArg M.t0 hg1)
  rw [ha, hstep ⟨(i.1 + s) % L.length, Nat.mod_lt _ hpos⟩, hg2]

/-- Helper: cyclic `walkOut` step transfers to the reversed/t0-mapped cycle `(L.map M.t0).reverse`. -/
private lemma walkOut_cycle_rev {M : Map} (hM : M.IsClosed) (K : Fin M.F → Bool)
    (hKt0 : ∀ z, K (M.t0 z) = K z) (hKt2 : ∀ z, K (M.t2 z) = K z)
    (L : List (Fin M.F)) (hK : ∀ z ∈ L, K z = true)
    (hstep : ∀ i : Fin L.length,
      (walkOut M hM K hKt2 ⟨M.t0 (L[i.1]'i.2), by rw [hKt0]; exact hK _ (List.getElem_mem i.2)⟩).1 =
      L[(i.1 + 1) % L.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)))
    (i : Fin (L.map M.t0).reverse.length) :
    (walkOut M hM K hKt2 ⟨M.t0 ((L.map M.t0).reverse[i.1]'i.2), by
      rw [hKt0]; have hm := List.getElem_mem i.2
      rw [List.mem_reverse, List.mem_map] at hm; obtain ⟨u, hu, heq⟩ := hm
      rw [← heq, hKt0]; exact hK u hu⟩).1 =
    (L.map M.t0).reverse[(i.1 + 1) % (L.map M.t0).reverse.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)) := by
  have hlen : (L.map M.t0).reverse.length = L.length := by simp
  have hi : i.1 < L.length := hlen ▸ i.2
  have hpos : 0 < L.length := Nat.lt_of_le_of_lt (Nat.zero_le _) hi
  let p : Fin L.length := ⟨L.length - 1 - (i.1 + 1) % L.length, by omega⟩
  have hp_next : (p.1 + 1) % L.length = L.length - 1 - i.1 := by
    dsimp only [p]
    by_cases hlast : i.1 + 1 = L.length
    · rw [hlast, Nat.mod_self, Nat.sub_zero, show L.length - 1 + 1 = L.length by omega, Nat.mod_self]; omega
    · rw [Nat.mod_eq_of_lt (by omega : i.1 + 1 < L.length),
          show L.length - 1 - (i.1 + 1) + 1 = L.length - 1 - i.1 by omega,
          Nat.mod_eq_of_lt (by omega)]
  have hg1 : (L.map M.t0).reverse[i.1]'i.2 = M.t0 (L[L.length - 1 - i.1]'(by omega)) := by
    simp only [List.getElem_reverse, List.getElem_map, List.length_map]
  have hg2 : (L.map M.t0).reverse[(i.1 + 1) % (L.map M.t0).reverse.length]'(Nat.mod_lt _ (by omega)) =
      M.t0 (L[p.1]'p.2) := by
    simp only [List.getElem_reverse, List.getElem_map, List.length_map, List.length_reverse, p]
  have hwo_p := hstep p
  rw [getElem_eq_of_eq _ (by omega) hp_next] at hwo_p
  have hinv := walkOut_involutive hM K hKt2
    ⟨M.t0 (L[p.1]'p.2), by rw [hKt0]; exact hK _ (List.getElem_mem p.2)⟩
  have hsub : walkOut M hM K hKt2 ⟨M.t0 (L[p.1]'p.2), by rw [hKt0]; exact hK _ (List.getElem_mem p.2)⟩ =
      ⟨M.t0 ((L.map M.t0).reverse[i.1]'i.2), by rw [hg1, hM.t0_t0]; exact hK _ (List.getElem_mem _)⟩ :=
    Subtype.ext (by change _ = M.t0 _; rw [hg1, hM.t0_t0]; exact hwo_p)
  rw [hsub] at hinv
  exact (congrArg Subtype.val hinv).trans hg2.symm

/-- Helper: single `inr` face from `hcycle_step` and `hcycle_cover`. -/
private lemma single_inr_face_of_cycle {M : Map} (hM : M.IsClosed) (K : Fin M.F → Bool)
    (hKt0 : ∀ z, K (M.t0 z) = K z) (hKt2 : ∀ z, K (M.t2 z) = K z)
    (bc : List (Fin M.F)) (hbc_ne : bc ≠ []) (hK : ∀ z ∈ bc, K z = true)
    (hstep : ∀ i : Fin bc.length,
      (walkOut M hM K hKt2 ⟨M.t0 (bc[i.1]'i.2), by rw [hKt0]; exact hK _ (List.getElem_mem i.2)⟩).1 =
      bc[(i.1 + 1) % bc.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)))
    (hcov : ∀ z : Fin M.F, K z = true → (z ∈ bc ∧ M.t0 z ∉ bc) ∨ (z ∉ bc ∧ M.t0 z ∈ bc))
    (x y : { z : Fin M.F // K z = true }) :
    (M.slit hM K hKt0 hKt2).SameFace
      (slitInr M hM K hKt0 hKt2 x) (slitInr M hM K hKt0 hKt2 y) := by
  let S := M.slit hM K hKt0 hKt2
  have hpos : 0 < bc.length := List.length_pos_of_ne_nil hbc_ne
  let x0 : { z // K z = true } := ⟨bc[0]'hpos, hK _ (List.getElem_mem hpos)⟩
  have hiter : ∀ k : ℕ, S.faceStep^[k] (slitInr M hM K hKt0 hKt2 x0) =
      slitInr M hM K hKt0 hKt2 ⟨bc[k % bc.length]'(Nat.mod_lt _ hpos), hK _ (List.getElem_mem _)⟩ := by
    intro k; induction k with
    | zero => simp only [Function.iterate_zero, id_eq, Nat.zero_mod]; rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      change S.t1 (S.t0 _) = _
      rw [slit_t0_inr, slit_t1_inr]
      congr 1; apply Subtype.ext
      refine (hstep ⟨k % bc.length, Nat.mod_lt _ hpos⟩).trans ?_
      exact getElem_eq_of_eq _ _ (by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod])
  have hto : ∀ w : { z // K z = true }, S.SameFace (slitInr M hM K hKt0 hKt2 x0) (slitInr M hM K hKt0 hKt2 w) := by
    intro w
    rcases hcov w.1 w.2 with ⟨hw, _⟩ | ⟨_, htw⟩
    · obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hw
      have h := S.sameFace_faceStep_iterate (slitInr M hM K hKt0 hKt2 x0) i
      rw [hiter i] at h
      have hsub : (⟨bc[i % bc.length]'(Nat.mod_lt _ hpos), hK _ (List.getElem_mem _)⟩ : { z // K z = true }) = w :=
        Subtype.ext ((getElem_eq_of_eq _ hi (Nat.mod_eq_of_lt hi)).trans hget)
      rwa [hsub] at h
    · obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp htw
      have h := S.sameFace_faceStep_iterate (slitInr M hM K hKt0 hKt2 x0) i
      rw [hiter i] at h
      have hsub : (⟨bc[i % bc.length]'(Nat.mod_lt _ hpos), hK _ (List.getElem_mem _)⟩ : { z // K z = true }) =
          ⟨M.t0 w.1, by rw [hKt0]; exact w.2⟩ :=
        Subtype.ext ((getElem_eq_of_eq _ hi (Nat.mod_eq_of_lt hi)).trans hget)
      rw [hsub, ← slit_t0_inr hM K hKt0 hKt2 w] at h
      exact h.trans (S.sameFace_t0 _).symm
  exact (hto x).symm.trans (hto y)

/-- Helper: two cycles `A₁ ++ R₁` and `A₂ ++ R₂` (with `A₂ = (A₁.map (t0 ∘ t2)).reverse`,
opposite sign) splice into `R₂ ++ R₁` when deleting `D` (= edges of `A₁`). -/
private lemma splice_cycle_opp {M : Map} (hM : M.IsClosed) (K₀ D : Fin M.F → Bool)
    (hK₀t0 : ∀ z, K₀ (M.t0 z) = K₀ z) (hK₀t2 : ∀ z, K₀ (M.t2 z) = K₀ z)
    (hDt0 : ∀ z, D (M.t0 z) = D z) (hDt2 : ∀ z, D (M.t2 z) = D z)
    (A₁ R₁ R₂ : List (Fin M.F)) (hA₁ : A₁ ≠ []) (hR₁ : R₁ ≠ []) (hR₂ : R₂ ≠ [])
    (hA₁_K : ∀ z ∈ A₁, K₀ z = true) (hR₁_K : ∀ z ∈ R₁, K₀ z = true) (hR₂_K : ∀ z ∈ R₂, K₀ z = true)
    (hA₁_D : ∀ z ∈ A₁, D z = true) (hR₁_nD : ∀ z ∈ R₁, D z = false) (hR₂_nD : ∀ z ∈ R₂, D z = false)
    (hstep1 : ∀ i : Fin (A₁ ++ R₁).length,
      (walkOut M hM K₀ hK₀t2 ⟨M.t0 ((A₁ ++ R₁)[i.1]'i.2), by
        rw [hK₀t0]; rcases List.mem_append.mp (List.getElem_mem i.2) with h | h
        · exact hA₁_K _ h
        · exact hR₁_K _ h⟩).1 =
      (A₁ ++ R₁)[(i.1 + 1) % (A₁ ++ R₁).length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)))
    (hstep2 : let A₂ := (A₁.map (fun z => M.t0 (M.t2 z))).reverse
      ∀ i : Fin (A₂ ++ R₂).length,
      (walkOut M hM K₀ hK₀t2 ⟨M.t0 ((A₂ ++ R₂)[i.1]'i.2), by
        rw [hK₀t0]; rcases List.mem_append.mp (List.getElem_mem i.2) with h | h
        · rw [List.mem_reverse, List.mem_map] at h; obtain ⟨u, hu, heq⟩ := h
          rw [← heq, hK₀t0, hK₀t2]; exact hA₁_K u hu
        · exact hR₂_K _ h⟩).1 =
      (A₂ ++ R₂)[(i.1 + 1) % (A₂ ++ R₂).length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2))) :
    let K' := fun z => K₀ z && !D z
    have hK't0 : ∀ z, K' (M.t0 z) = K' z := fun z => by simp [K', hK₀t0, hDt0]
    have hK't2 : ∀ z, K' (M.t2 z) = K' z := fun z => by simp [K', hK₀t2, hDt2]
    ∀ i : Fin (R₂ ++ R₁).length,
      (walkOut M hM K' hK't2 ⟨M.t0 ((R₂ ++ R₁)[i.1]'i.2), by
        rw [hK't0]; rcases List.mem_append.mp (List.getElem_mem i.2) with h | h
        · simp [K', hR₂_K _ h, hR₂_nD _ h]
        · simp [K', hR₁_K _ h, hR₁_nD _ h]⟩).1 =
      (R₂ ++ R₁)[(i.1 + 1) % (R₂ ++ R₁).length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)) := by
  intro K' hK't0 hK't2 i
  have hA₁_pos : 0 < A₁.length := List.length_pos_of_ne_nil hA₁
  have hR₁_pos : 0 < R₁.length := List.length_pos_of_ne_nil hR₁
  have hR₂_pos : 0 < R₂.length := List.length_pos_of_ne_nil hR₂
  let A₂ := (A₁.map (fun z => M.t0 (M.t2 z))).reverse
  have hA₂_len : A₂.length = A₁.length := by simp [A₂]
  have hlen : (R₂ ++ R₁).length = R₂.length + R₁.length := List.length_append
  have hK'i : K' (M.t0 ((R₂ ++ R₁)[i.1]'i.2)) = true := by
    rw [hK't0]; rcases List.mem_append.mp (List.getElem_mem i.2) with h | h
    · simp [K', hR₂_K _ h, hR₂_nD _ h]
    · simp [K', hR₁_K _ h, hR₁_nD _ h]
  by_cases hi : i.1 < R₂.length
  · have hget1 : (R₂ ++ R₁)[i.1]'i.2 = R₂[i.1]'hi := List.getElem_append_left hi
    have hidx2 : A₂.length + i.1 < (A₂ ++ R₂).length := by simp; omega
    have hg2 : (A₂ ++ R₂)[A₂.length + i.1]'hidx2 = R₂[i.1]'hi := by simp
    have hK0 : K₀ (M.t0 (R₂[i.1]'hi)) = true := by rw [hK₀t0]; exact hR₂_K _ (List.getElem_mem hi)
    have hD0 : D (M.t0 (R₂[i.1]'hi)) = false := by rw [hDt0]; exact hR₂_nD _ (List.getElem_mem hi)
    have hwo2 := hstep2 ⟨A₂.length + i.1, hidx2⟩
    have ha2 : (⟨M.t0 ((A₂ ++ R₂)[A₂.length + i.1]'hidx2), by
        rw [hK₀t0]; rcases List.mem_append.mp (List.getElem_mem hidx2) with h | h
        · rw [List.mem_reverse, List.mem_map] at h; obtain ⟨u, hu, heq⟩ := h
          rw [← heq, hK₀t0, hK₀t2]; exact hA₁_K u hu
        · exact hR₂_K _ h⟩ : { z // K₀ z = true }) = ⟨M.t0 (R₂[i.1]'hi), hK0⟩ :=
      Subtype.ext (congrArg M.t0 hg2)
    rw [ha2] at hwo2
    by_cases hil : i.1 + 1 < R₂.length
    · have hnext : (A₂ ++ R₂)[(A₂.length + i.1 + 1) % (A₂ ++ R₂).length]'(Nat.mod_lt _ (by omega)) = R₂[i.1 + 1]'hil := by
        have hlt : A₂.length + i.1 + 1 < (A₂ ++ R₂).length := by simp; omega
        rw [getElem_eq_of_eq _ hlt (Nat.mod_eq_of_lt hlt),
            List.getElem_append_right (by omega : A₂.length ≤ A₂.length + i.1 + 1)]
        exact getElem_eq_of_eq _ hil (by omega)
      rw [hnext] at hwo2
      have harg : (⟨M.t0 ((R₂ ++ R₁)[i.1]'i.2), hK'i⟩ : { z // K' z = true }) =
          ⟨M.t0 (R₂[i.1]'hi), by simp [K', hK0, hD0]⟩ := Subtype.ext (congrArg M.t0 hget1)
      rw [harg, walkOut_delete_keep hM K₀ D hK₀t2 hDt2 _ hK0 hD0 (by rw [hwo2]; exact hR₂_nD _ (List.getElem_mem hil)), hwo2]
      refine Eq.symm ((getElem_eq_of_eq _ (by omega) (Nat.mod_eq_of_lt (by omega))).trans ?_)
      exact List.getElem_append_left hil
    · have hieq : i.1 + 1 = R₂.length := by omega
      have hnext : (A₂ ++ R₂)[(A₂.length + i.1 + 1) % (A₂ ++ R₂).length]'(Nat.mod_lt _ (by omega)) = A₂[0]'(by omega) := by
        have hm0 : (A₂.length + i.1 + 1) % (A₂ ++ R₂).length = 0 := by
          rw [show A₂.length + i.1 + 1 = (A₂ ++ R₂).length by simp; omega, Nat.mod_self]
        rw [getElem_eq_of_eq _ (by simp; omega) hm0, List.getElem_append_left (by omega)]
      rw [hnext] at hwo2
      have hA2_0 : A₂[0]'(by omega) = M.t0 (M.t2 (A₁[A₁.length - 1]'(by omega))) := by
        simp [A₂]
      have hwo_A1_last : (walkOut M hM K₀ hK₀t2
            ⟨M.t2 (A₂[0]'(by omega)), by rw [hK₀t2, hA2_0, hK₀t0, hK₀t2]; exact hA₁_K _ (List.getElem_mem _)⟩).1 =
          R₁[0]'hR₁_pos := by
        have h1 := hstep1 ⟨A₁.length - 1, by simp; omega⟩
        have harg1 : (⟨M.t0 ((A₁ ++ R₁)[A₁.length - 1]'(by simp; omega)), by
            rw [hK₀t0, List.getElem_append_left (by omega)]; exact hA₁_K _ (List.getElem_mem _)⟩ : { z // K₀ z = true }) =
            ⟨M.t2 (A₂[0]'(by omega)), by rw [hK₀t2, hA2_0, hK₀t0, hK₀t2]; exact hA₁_K _ (List.getElem_mem _)⟩ := by
          apply Subtype.ext
          change M.t0 ((A₁ ++ R₁)[A₁.length - 1]'(by simp; omega)) = M.t2 (A₂[0]'(by omega))
          rw [List.getElem_append_left (by omega), hA2_0, hM.t0_t2, hM.t2_t2]
        rw [harg1] at h1
        refine h1.trans ?_
        have hlt : A₁.length - 1 + 1 < (A₁ ++ R₁).length := by simp; omega
        rw [getElem_eq_of_eq _ hlt (Nat.mod_eq_of_lt hlt),
            List.getElem_append_right (by omega : A₁.length ≤ A₁.length - 1 + 1)]
        exact getElem_eq_of_eq _ hR₁_pos (by omega)
      have hDy : D (walkOut M hM K₀ hK₀t2 ⟨M.t0 (R₂[i.1]'hi), hK0⟩).1 = true := by
        rw [hwo2, hA2_0, hDt0, hDt2]; exact hA₁_D _ (List.getElem_mem _)
      have hwo_t2 : (walkOut M hM K₀ hK₀t2
            ⟨M.t2 (walkOut M hM K₀ hK₀t2 ⟨M.t0 (R₂[i.1]'hi), hK0⟩).1,
              by rw [hK₀t2]; exact (walkOut M hM K₀ hK₀t2 ⟨M.t0 (R₂[i.1]'hi), hK0⟩).2⟩).1 = R₁[0]'hR₁_pos := by
        have ha : (⟨M.t2 (walkOut M hM K₀ hK₀t2 ⟨M.t0 (R₂[i.1]'hi), hK0⟩).1,
              by rw [hK₀t2]; exact (walkOut M hM K₀ hK₀t2 ⟨M.t0 (R₂[i.1]'hi), hK0⟩).2⟩ : { z // K₀ z = true }) =
            ⟨M.t2 (A₂[0]'(by omega)), by rw [hK₀t2, hA2_0, hK₀t0, hK₀t2]; exact hA₁_K _ (List.getElem_mem _)⟩ :=
          Subtype.ext (congrArg M.t2 hwo2)
        rw [ha]; exact hwo_A1_last
      have harg : (⟨M.t0 ((R₂ ++ R₁)[i.1]'i.2), hK'i⟩ : { z // K' z = true }) =
          ⟨M.t0 (R₂[i.1]'hi), by simp [K', hK0, hD0]⟩ := Subtype.ext (congrArg M.t0 hget1)
      rw [harg, walkOut_delete_skip hM K₀ D hK₀t2 hDt2 _ hK0 hD0 hDy (by rw [hwo_t2]; exact hR₁_nD _ (List.getElem_mem _)), hwo_t2]
      refine Eq.symm ((getElem_eq_of_eq _ (by omega) (Nat.mod_eq_of_lt (by omega))).trans ?_)
      rw [List.getElem_append_right (by omega : R₂.length ≤ i.1 + 1)]
      exact getElem_eq_of_eq _ hR₁_pos (by omega)
  · let j := i.1 - R₂.length
    have hj : j < R₁.length := by omega
    have hget1 : (R₂ ++ R₁)[i.1]'i.2 = R₁[j]'hj := List.getElem_append_right (by omega)
    have hidx1 : A₁.length + j < (A₁ ++ R₁).length := by simp; omega
    have hg1 : (A₁ ++ R₁)[A₁.length + j]'hidx1 = R₁[j]'hj := by simp
    have hK0 : K₀ (M.t0 (R₁[j]'hj)) = true := by rw [hK₀t0]; exact hR₁_K _ (List.getElem_mem hj)
    have hD0 : D (M.t0 (R₁[j]'hj)) = false := by rw [hDt0]; exact hR₁_nD _ (List.getElem_mem hj)
    have hwo1 := hstep1 ⟨A₁.length + j, hidx1⟩
    have ha1 : (⟨M.t0 ((A₁ ++ R₁)[A₁.length + j]'hidx1), by rw [hg1]; exact hK0⟩ : { z // K₀ z = true }) =
        ⟨M.t0 (R₁[j]'hj), hK0⟩ :=
      Subtype.ext (congrArg M.t0 hg1)
    rw [ha1] at hwo1
    by_cases hjl : j + 1 < R₁.length
    · have hnext : (A₁ ++ R₁)[(A₁.length + j + 1) % (A₁ ++ R₁).length]'(Nat.mod_lt _ (by omega)) = R₁[j + 1]'hjl := by
        have hlt : A₁.length + j + 1 < (A₁ ++ R₁).length := by simp; omega
        rw [getElem_eq_of_eq _ hlt (Nat.mod_eq_of_lt hlt),
            List.getElem_append_right (by omega : A₁.length ≤ A₁.length + j + 1)]
        exact getElem_eq_of_eq _ hjl (by omega)
      rw [hnext] at hwo1
      have harg : (⟨M.t0 ((R₂ ++ R₁)[i.1]'i.2), hK'i⟩ : { z // K' z = true }) =
          ⟨M.t0 (R₁[j]'hj), by simp [K', hK0, hD0]⟩ := Subtype.ext (congrArg M.t0 hget1)
      rw [harg, walkOut_delete_keep hM K₀ D hK₀t2 hDt2 _ hK0 hD0 (by rw [hwo1]; exact hR₁_nD _ (List.getElem_mem hjl)), hwo1]
      refine Eq.symm ((getElem_eq_of_eq _ (by omega) (Nat.mod_eq_of_lt (by omega))).trans ?_)
      rw [List.getElem_append_right (by omega : R₂.length ≤ i.1 + 1)]
      exact getElem_eq_of_eq _ hjl (by omega)
    · have hjeq : j + 1 = R₁.length := by omega
      have hnext : (A₁ ++ R₁)[(A₁.length + j + 1) % (A₁ ++ R₁).length]'(Nat.mod_lt _ (by omega)) = A₁[0]'hA₁_pos := by
        have hm0 : (A₁.length + j + 1) % (A₁ ++ R₁).length = 0 := by
          rw [show A₁.length + j + 1 = (A₁ ++ R₁).length by simp; omega, Nat.mod_self]
        rw [getElem_eq_of_eq _ (by simp; omega) hm0, List.getElem_append_left hA₁_pos]
      rw [hnext] at hwo1
      have hA2_last : A₂[A₂.length - 1]'(by omega) = M.t0 (M.t2 (A₁[0]'hA₁_pos)) := by
        simp only [A₂, List.getElem_reverse, List.getElem_map, List.length_map, List.length_reverse]
        congr 2; exact getElem_eq_of_eq _ hA₁_pos (by omega)
      have hwo_A2_last : (walkOut M hM K₀ hK₀t2
            ⟨M.t2 (A₁[0]'hA₁_pos), by rw [hK₀t2]; exact hA₁_K _ (List.getElem_mem _)⟩).1 = R₂[0]'hR₂_pos := by
        have h2 := hstep2 ⟨A₂.length - 1, by simp; omega⟩
        have harg2 : (⟨M.t0 ((A₂ ++ R₂)[A₂.length - 1]'(by simp; omega)), by
            rw [List.getElem_append_left (by omega), hA2_last, hM.t0_t0, hK₀t2]
            exact hA₁_K _ (List.getElem_mem _)⟩ : { z // K₀ z = true }) =
            ⟨M.t2 (A₁[0]'hA₁_pos), by rw [hK₀t2]; exact hA₁_K _ (List.getElem_mem _)⟩ := by
          apply Subtype.ext
          change M.t0 ((A₂ ++ R₂)[A₂.length - 1]'(by simp; omega)) = M.t2 (A₁[0]'hA₁_pos)
          rw [List.getElem_append_left (by omega), hA2_last, hM.t0_t0]
        rw [harg2] at h2
        refine h2.trans ?_
        have hlt : A₂.length - 1 + 1 < (A₂ ++ R₂).length := by simp; omega
        rw [getElem_eq_of_eq _ hlt (Nat.mod_eq_of_lt hlt),
            List.getElem_append_right (by omega : A₂.length ≤ A₂.length - 1 + 1)]
        exact getElem_eq_of_eq _ hR₂_pos (by omega)
      have hDy : D (walkOut M hM K₀ hK₀t2 ⟨M.t0 (R₁[j]'hj), hK0⟩).1 = true := by
        rw [hwo1]; exact hA₁_D _ (List.getElem_mem _)
      have hwo_t2 : (walkOut M hM K₀ hK₀t2
            ⟨M.t2 (walkOut M hM K₀ hK₀t2 ⟨M.t0 (R₁[j]'hj), hK0⟩).1,
              by rw [hK₀t2]; exact (walkOut M hM K₀ hK₀t2 ⟨M.t0 (R₁[j]'hj), hK0⟩).2⟩).1 = R₂[0]'hR₂_pos := by
        have ha : (⟨M.t2 (walkOut M hM K₀ hK₀t2 ⟨M.t0 (R₁[j]'hj), hK0⟩).1,
              by rw [hK₀t2]; exact (walkOut M hM K₀ hK₀t2 ⟨M.t0 (R₁[j]'hj), hK0⟩).2⟩ : { z // K₀ z = true }) =
            ⟨M.t2 (A₁[0]'hA₁_pos), by rw [hK₀t2]; exact hA₁_K _ (List.getElem_mem _)⟩ :=
          Subtype.ext (congrArg M.t2 hwo1)
        rw [ha]; exact hwo_A2_last
      have harg : (⟨M.t0 ((R₂ ++ R₁)[i.1]'i.2), hK'i⟩ : { z // K' z = true }) =
          ⟨M.t0 (R₁[j]'hj), by simp [K', hK0, hD0]⟩ := Subtype.ext (congrArg M.t0 hget1)
      rw [harg, walkOut_delete_skip hM K₀ D hK₀t2 hDt2 _ hK0 hD0 hDy (by rw [hwo_t2]; exact hR₂_nD _ (List.getElem_mem _)), hwo_t2]
      have hm0 : (i.1 + 1) % (R₂ ++ R₁).length = 0 := by
        rw [show i.1 + 1 = (R₂ ++ R₁).length by omega, Nat.mod_self]
      refine Eq.symm ((getElem_eq_of_eq _ (by omega) hm0).trans ?_)
      exact List.getElem_append_left hR₂_pos

private lemma perm_six {α : Type*} (a b c d e f : List α) :
    List.Perm ((a ++ b ++ c) ++ (d ++ e ++ f)) ((a ++ c ++ d ++ f) ++ (b ++ e)) := by
  have h1 : List.Perm ((a ++ b ++ c) ++ (d ++ e ++ f))
      ((a ++ (c ++ b)) ++ (d ++ (f ++ e))) := by
    refine List.Perm.append ?_ ?_
    · rw [List.append_assoc]; exact List.Perm.append_left a List.perm_append_comm
    · rw [List.append_assoc]; exact List.Perm.append_left d List.perm_append_comm
  have h2 : List.Perm ((a ++ c) ++ (b ++ (d ++ f)) ++ e)
      ((a ++ c) ++ ((d ++ f) ++ b) ++ e) :=
    (List.Perm.append_left (a ++ c) List.perm_append_comm).append_right e
  refine h1.trans ?_
  simpa only [List.append_assoc] using h2

private lemma getElem_append_cons' {α : Type*} {L l₁ l₂ : List α} {x : α} {i : ℕ}
    (hi : i < L.length) (hL : L = l₁ ++ x :: l₂) (heq : i = l₁.length) :
    L[i]'hi = x := by
  subst hL heq; simp

private lemma getElem_append_mid' {α : Type*} {L l₁ l₂ l₃ : List α} {i d : ℕ}
    (hi : i < L.length) (hL : L = l₁ ++ l₂ ++ l₃) (hd : d < l₂.length) (heq : i = l₁.length + d) :
    L[i]'hi = l₂[d]'hd := by
  subst hL heq
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
  simp

private lemma arcs_disj_of_flatten_nodup {α : Type*} (L : List (List α)) (hL : L.flatten.Nodup)
    (p q : Fin L.length) (hpq : p < q) (z : α) (hzp : z ∈ L[p.1]'p.2) (hzq : z ∈ L[q.1]'q.2) :
    False := by
  induction L with
  | nil => exact Fin.elim0 p
  | cons a ls ih =>
    rw [List.flatten_cons, List.nodup_append] at hL
    cases hp : p.1 with
    | zero =>
      cases hq : q.1 with
      | zero => have : p.1 < q.1 := hpq; omega
      | succ q' =>
        simp only [hp, List.getElem_cons_zero] at hzp
        simp only [hq, List.getElem_cons_succ] at hzq
        exact hL.2.2 z hzp z (List.mem_flatten.mpr ⟨_, List.getElem_mem _, hzq⟩) rfl
    | succ p' =>
      cases hq : q.1 with
      | zero => have : p.1 < q.1 := hpq; omega
      | succ q' =>
        simp only [hp, List.getElem_cons_succ] at hzp
        simp only [hq, List.getElem_cons_succ] at hzq
        exact ih hL.2.1 ⟨p', by simpa [hp] using p.2⟩ ⟨q', by simpa [hq] using q.2⟩
          (by have : p.1 < q.1 := hpq; simp [Fin.lt_def]; omega) hzp hzq

private lemma cutPasteSame_pair_cases {M : Map} (hM : M.IsClosed)
    (Xi Xj : List (Fin M.F)) (bi bj fli flj : Bool)
    (hsame : bi = bj → Xj = Xi.map M.t2)
    (hopp : bi ≠ bj → Xj = (Xi.map (fun z => M.t0 (M.t2 z))).reverse) :
    let revArc : List (Fin M.F) → List (Fin M.F) := fun A => (A.map M.t0).reverse
    let Ai := if fli then revArc Xi else Xi
    let Aj := if flj then revArc Xj else Xj
    (xor bi fli = xor bj flj → Aj = Ai.map M.t2) ∧
    (xor bi fli ≠ xor bj flj → Aj = (Ai.map (fun z => M.t0 (M.t2 z))).reverse) := by
  intro revArc Ai Aj
  cases fli <;> cases flj
  · dsimp only [Ai, Aj]; simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false]; exact ⟨hsame, hopp⟩
  · dsimp only [Ai, Aj, revArc]; simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false, Bool.xor_true]
    refine ⟨fun hs => ?_, fun hs => ?_⟩
    · have hs' : bi ≠ bj := by cases bi <;> cases bj <;> simp at hs ⊢
      rw [hopp hs', List.map_reverse, List.map_map, List.reverse_reverse]
      apply List.map_congr_left; intro z _; simp [hM.t0_t0]
    · have hs' : bi = bj := by cases bi <;> cases bj <;> simp at hs ⊢
      rw [hsame hs', List.map_map]; rfl
  · dsimp only [Ai, Aj, revArc]; simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false, Bool.xor_true]
    refine ⟨fun hs => ?_, fun hs => ?_⟩
    · have hs' : bi ≠ bj := by cases bi <;> cases bj <;> simp at hs ⊢
      rw [hopp hs', List.map_reverse, List.map_map]
      congr 1; apply List.map_congr_left; intro z _; exact hM.t0_t2 z
    · have hs' : bi = bj := by cases bi <;> cases bj <;> simp at hs ⊢
      rw [hsame hs', List.map_reverse, List.map_map, List.reverse_reverse]
      apply List.map_congr_left; intro z _
      simp only [Function.comp_apply]; rw [← hM.t0_t2, hM.t0_t0]
  · dsimp only [Ai, Aj, revArc]; simp only [↓reduceIte, Bool.xor_true]
    refine ⟨fun hs => ?_, fun hs => ?_⟩
    · have hs' : bi = bj := by cases bi <;> cases bj <;> simp at hs ⊢
      rw [hsame hs', List.map_reverse, List.map_map, List.map_map]
      congr 1; apply List.map_congr_left; intro z _
      simp only [Function.comp_apply]; exact hM.t0_t2 z
    · have hs' : bi ≠ bj := by cases bi <;> cases bj <;> simp at hs ⊢
      rw [hopp hs', List.map_reverse, List.map_reverse, List.map_map,
          List.map_map, List.reverse_reverse, List.reverse_reverse]
      apply List.map_congr_left; intro z _
      simp only [Function.comp_apply]; rw [hM.t0_t0, ← hM.t0_t2, hM.t0_t0]

/-- Realize `WStepNoZip.cutPasteOpp` on a `CutData M U`. -/
theorem CutData.cutPasteOpp {M : Map} {P₁ P₂ Q₁ Q₂ : List PLetter} {a c : ℕ} {b : Bool}
    (C : CutData M (P₁ ++ (a, b) :: P₂ ++ Q₁ ++ (a, !b) :: Q₂))
    (ha : countLab (P₁ ++ P₂ ++ Q₁ ++ Q₂) a = 0)
    (hc : countLab (P₁ ++ (a, b) :: P₂ ++ Q₁ ++ (a, !b) :: Q₂) c = 0) :
    ∃ M' : Map, M'.IsClosed ∧ M'.eulerChar = M.eulerChar ∧ (M'.IsOrientable ↔ M.IsOrientable) ∧
      (graphOfMap M).HasMinor (graphOfMap M') ∧
      Nonempty (CutData M' (P₁ ++ Q₂ ++ (c, false) :: Q₁ ++ P₂ ++ [(c, true)])) := by
  classical
  let U := P₁ ++ (a, b) :: P₂ ++ Q₁ ++ (a, !b) :: Q₂
  have hU_ne : U ≠ [] := by simp [U]
  obtain ⟨As₁, As₂, As₃, As₄, A₁, A₂, harcs_eq, hL1, hL2, hL3, hL4⟩ := split_arcs_six C.arcs C.harcs_len
  let B₁ := (As₁ ++ [A₁] ++ As₂).flatten
  let B₂ := (As₃ ++ [A₂] ++ As₄).flatten
  have hbc : C.bCycle = B₁ ++ B₂ := by
    show C.arcs.flatten = _; rw [harcs_eq]; simp [B₁, B₂, List.append_assoc]
  have hA₁_ne : A₁ ≠ [] := C.harcs_ne A₁ (by rw [harcs_eq]; simp)
  have hA₂_ne : A₂ ≠ [] := C.harcs_ne A₂ (by rw [harcs_eq]; simp)
  have hB₁_ne : B₁ ≠ [] := by
    intro h; simp only [B₁, List.flatten_append, List.flatten_singleton, List.append_eq_nil_iff] at h
    exact hA₁_ne h.1.2
  have hB₂_ne : B₂ ≠ [] := by
    intro h; simp only [B₂, List.flatten_append, List.flatten_singleton, List.append_eq_nil_iff] at h
    exact hA₂_ne h.1.2
  obtain ⟨D⟩ := buildChordSplit C hU_ne hbc hB₁_ne hB₂_ne
  -- Get `A₂₁ = (A₁₁.map (t0 ∘ t2)).reverse` from `D.C₁.hpair`!
  let iA₁ : Fin U.length := ⟨P₁.length, by simp [U]⟩
  let iA₂ : Fin U.length := ⟨P₁.length + 1 + P₂.length + Q₁.length, by simp [U]; omega⟩
  have hUi1 : U[iA₁.1]'iA₁.2 = (a, b) := by
    simp [U, iA₁, List.append_assoc]
  have hUi2 : U[iA₂.1]'iA₂.2 = (a, !b) := by
    have hrew : U = (P₁ ++ (a, b) :: P₂ ++ Q₁) ++ (a, !b) :: Q₂ := by simp [U, List.append_assoc]
    have hidx : iA₂.1 = (P₁ ++ (a, b) :: P₂ ++ Q₁).length := by simp [iA₂]; omega
    have hlt2 : iA₂.1 < ((P₁ ++ (a, b) :: P₂ ++ Q₁) ++ (a, !b) :: Q₂).length := by simp [iA₂]; omega
    have hg : U[iA₂.1]'iA₂.2 = ((P₁ ++ (a, b) :: P₂ ++ Q₁) ++ (a, !b) :: Q₂)[iA₂.1]'hlt2 := by
      congr 1
    rw [hg, getElem_eq_of_eq hlt2 (by simp) hidx]
    simp
  have hA1_get : C.arcs[iA₁.1]'(C.harcs_len.symm ▸ iA₁.2) = A₁ := by
    have hrew : C.arcs = As₁ ++ A₁ :: (As₂ ++ As₃ ++ [A₂] ++ As₄) := by rw [harcs_eq]; simp [List.append_assoc]
    simp only [hrew, iA₁, ← hL1, List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]
  have hA2_get : C.arcs[iA₂.1]'(C.harcs_len.symm ▸ iA₂.2) = A₂ := by
    have hrew : C.arcs = (As₁ ++ [A₁] ++ As₂ ++ As₃) ++ A₂ :: As₄ := by rw [harcs_eq]; simp [List.append_assoc]
    have hidx : iA₂.1 = (As₁ ++ [A₁] ++ As₂ ++ As₃).length := by simp [iA₂, hL1, hL2, hL3]; omega
    simp only [hrew, hidx, List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]
  have hpairA₁ : D.C₁.arcs[iA₂.1]'(D.C₁.harcs_len.symm ▸ iA₂.2) =
      ((D.C₁.arcs[iA₁.1]'(D.C₁.harcs_len.symm ▸ iA₁.2)).map (fun z => D.M₁.t0 (D.M₁.t2 z))).reverse := by
    have hp := D.C₁.hpair iA₁ iA₂ (show iA₁ < iA₂ by simp [Fin.lt_def, iA₁, iA₂]; omega) (by rw [hUi1, hUi2])
    exact hp.2 (by rw [hUi1, hUi2]; cases b <;> simp)
  have hA₂₁_eq : A₂.map D.emb₁ = ((A₁.map D.emb₁).map (fun z => D.M₁.t0 (D.M₁.t2 z))).reverse := by
    have h1 : D.C₁.arcs[iA₁.1]'(D.C₁.harcs_len.symm ▸ iA₁.2) = A₁.map D.emb₁ := by
      simp only [D.harcs₁, List.getElem_map, hA1_get]
    have h2 : D.C₁.arcs[iA₂.1]'(D.C₁.harcs_len.symm ▸ iA₂.2) = A₂.map D.emb₁ := by
      simp only [D.harcs₁, List.getElem_map, hA2_get]
    rwa [h1, h2] at hpairA₁
  -- Lifted arcs into `D.M'` via `φ := D.emb' ∘ D.emb₁`.
  let φ : Fin M.F → Fin D.M'.F := D.emb' ∘ D.emb₁
  have hφ_inj : Function.Injective φ := fun x y h =>
    D.hemb₁_inj (Fin.ext (by have := congrArg Fin.val h; simpa [φ, D.hemb'_val] using this))
  let As₁' := As₁.map (List.map φ)
  let As₂' := As₂.map (List.map φ)
  let As₃' := As₃.map (List.map φ)
  let As₄' := As₄.map (List.map φ)
  let A₁' := A₁.map φ
  let A₂' := A₂.map φ
  have hA₂'_eq : A₂' = (A₁'.map (fun z => D.M'.t0 (D.M'.t2 z))).reverse := by
    have h1 : A₂' = (A₂.map D.emb₁).map D.emb' := by simp [A₂', φ, List.map_map]
    rw [h1, hA₂₁_eq, List.map_reverse, List.map_map, List.map_map]
    simp only [A₁', φ, List.map_map]; congr 1
    apply List.map_congr_left; intro u _
    simp only [Function.comp_apply, D.ht2_emb', D.ht0_emb']
  -- Define `D_del` and `K'`.
  let D_del : Fin D.M'.F → Bool := fun z => decide (∃ u ∈ A₁, D.M'.SameEdge (φ u) z)
  let K' : Fin D.M'.F → Bool := fun z => D.K_plus z && !D_del z
  have hDt0 : ∀ z, D_del (D.M'.t0 z) = D_del z := fun z => by
    simp only [D_del]; congr 1; apply propext
    exact ⟨fun ⟨u, hu, hse⟩ => ⟨u, hu, hse.trans (D.M'.sameEdge_t0 z).symm⟩,
           fun ⟨u, hu, hse⟩ => ⟨u, hu, hse.trans (D.M'.sameEdge_t0 z)⟩⟩
  have hDt2 : ∀ z, D_del (D.M'.t2 z) = D_del z := fun z => by
    simp only [D_del]; congr 1; apply propext
    exact ⟨fun ⟨u, hu, hse⟩ => ⟨u, hu, hse.trans (D.M'.sameEdge_t2 z).symm⟩,
           fun ⟨u, hu, hse⟩ => ⟨u, hu, hse.trans (D.M'.sameEdge_t2 z)⟩⟩
  have hK't0 : ∀ z, K' (D.M'.t0 z) = K' z := fun z => by simp [K', D.hKpt0, hDt0]
  have hK't2 : ∀ z, K' (D.M'.t2 z) = K' z := fun z => by simp [K', D.hKpt2, hDt2]
  -- `R₁ = As₂'.flatten ++ D.C₁_arc ++ As₁'.flatten`, `R₂ = As₄'.flatten ++ D.C₂_arc ++ As₃'.flatten`.
  let arcs_rot := As₄' ++ [D.C₂_arc] ++ As₃' ++ As₂' ++ [D.C₁_arc] ++ As₁'
  let U_rot := Q₂ ++ (c, false) :: Q₁ ++ P₂ ++ [(c, true)] ++ P₁
  let R₁ := As₂'.flatten ++ D.C₁_arc ++ As₁'.flatten
  let R₂ := As₄'.flatten ++ D.C₂_arc ++ As₃'.flatten
  have hfl_rot : arcs_rot.flatten = R₂ ++ R₁ := by
    simp [arcs_rot, R₁, R₂, List.append_assoc]
  have hfl_map : ∀ L : List (List (Fin M.F)), (L.map (List.map φ)).flatten = L.flatten.map φ :=
    flatten_map_map φ
  have hB₁'_eq : B₁.map φ = As₁'.flatten ++ A₁' ++ As₂'.flatten := by
    change (As₁ ++ [A₁] ++ As₂).flatten.map φ = As₁'.flatten ++ A₁' ++ As₂'.flatten
    rw [List.flatten_append, List.flatten_append, List.flatten_singleton,
      List.map_append, List.map_append, hfl_map, hfl_map]
  have hB₂'_eq : B₂.map φ = As₃'.flatten ++ A₂' ++ As₄'.flatten := by
    change (As₃ ++ [A₂] ++ As₄).flatten.map φ = As₃'.flatten ++ A₂' ++ As₄'.flatten
    rw [List.flatten_append, List.flatten_append, List.flatten_singleton,
      List.map_append, List.map_append, hfl_map, hfl_map]
  have hcyc1_rot : (B₁.map φ ++ D.C₁_arc).rotate As₁'.flatten.length = A₁' ++ R₁ := by
    rw [hB₁'_eq]
    simpa [R₁, List.append_assoc] using List.rotate_append_length_eq As₁'.flatten (A₁' ++ As₂'.flatten ++ D.C₁_arc)
  have hcyc2_rot : (B₂.map φ ++ D.C₂_arc).rotate As₃'.flatten.length = A₂' ++ R₂ := by
    rw [hB₂'_eq]
    simpa [R₂, List.append_assoc] using List.rotate_append_length_eq As₃'.flatten (A₂' ++ As₄'.flatten ++ D.C₂_arc)
  -- No flag in `As₁', As₂', As₃', As₄', C₁_arc, C₂_arc` has `D_del = true`!
  have hbc₁_eq : D.C₁.bCycle = (As₁.flatten ++ A₁ ++ As₂.flatten ++ As₃.flatten ++ A₂ ++ As₄.flatten).map D.emb₁ := by
    have hfl : D.C₁.arcs.flatten = C.bCycle.map D.emb₁ := by
      rw [D.harcs₁]; exact flatten_map_map D.emb₁ C.arcs
    rw [CutData.bCycle, hfl, hbc]; simp [B₁, B₂, List.append_assoc]
  have hsameEdge_A1_in : ∀ u ∈ A₁, ∀ v ∈ As₁.flatten ++ As₂.flatten ++ As₃.flatten ++ As₄.flatten,
      ¬ D.M₁.SameEdge (D.emb₁ u) (D.emb₁ v) := by
    intro u hu v hv hse
    have hu_mem : D.emb₁ u ∈ D.C₁.bCycle := by
      rw [hbc₁_eq]; exact List.mem_map.mpr ⟨u, by simp [hu], rfl⟩
    have hv_mem : D.emb₁ v ∈ D.C₁.bCycle := by
      rw [hbc₁_eq]; refine List.mem_map.mpr ⟨v, ?_, rfl⟩
      simp only [List.mem_append] at hv ⊢
      rcases hv with ((h | h) | h) | h
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inr h
    have hnd₁ : (As₁.flatten ++ A₁ ++ As₂.flatten ++ As₃.flatten ++ A₂ ++ As₄.flatten).Nodup := by
      have h := C.hcycle_nd
      rw [show C.arcs.flatten = As₁.flatten ++ A₁ ++ As₂.flatten ++ As₃.flatten ++ A₂ ++ As₄.flatten by
        rw [harcs_eq]; simp [List.flatten_append, List.append_assoc]] at h
      exact h
    have hv_notA1 : v ∉ A₁ := by
      intro hv1
      simp only [List.mem_append] at hv
      have h1 := List.nodup_append.mp hnd₁
      have h2 := List.nodup_append.mp h1.1
      have h3 := List.nodup_append.mp h2.1
      have h4 := List.nodup_append.mp h3.1
      have h5 := List.nodup_append.mp h4.1
      rcases hv with ((h | h) | h) | h
      · exact h5.2.2 v h v hv1 rfl
      · exact h4.2.2 v (List.mem_append_right _ hv1) v h rfl
      · exact h3.2.2 v (List.mem_append_left _ (List.mem_append_right _ hv1)) v h rfl
      · exact h1.2.2 v (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hv1)))) v h rfl
    have hv_notA2 : v ∉ A₂ := by
      intro hv2
      simp only [List.mem_append] at hv
      have h1 := List.nodup_append.mp hnd₁
      have h2 := List.nodup_append.mp h1.1
      rcases hv with ((h | h) | h) | h
      · exact h2.2.2 v (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h))) v hv2 rfl
      · exact h2.2.2 v (List.mem_append_left _ (List.mem_append_right _ h)) v hv2 rfl
      · exact h2.2.2 v (List.mem_append_right _ h) v hv2 rfl
      · exact h1.2.2 v (List.mem_append_right _ hv2) v h rfl
    rcases (D.M₁.sameEdge_iff D.C₁.hM).mp hse with h | h | h | h
    · exact hv_notA1 (D.hemb₁_inj h ▸ hu)
    · rcases D.C₁.hcycle_cover _ (D.C₁.hcycle_K _ hu_mem) with ⟨_, hno⟩ | ⟨hno, _⟩
      · exact hno (h ▸ hv_mem)
      · exact hno hu_mem
    · have hm2 : D.M₁.t0 (D.M₁.t2 (D.emb₁ u)) ∈ A₂.map D.emb₁ := by
        rw [hA₂₁_eq, List.mem_reverse, List.mem_map]; exact ⟨D.emb₁ u, List.mem_map.mpr ⟨u, hu, rfl⟩, rfl⟩
      have hm2_bc : D.M₁.t0 (D.M₁.t2 (D.emb₁ u)) ∈ D.C₁.bCycle := by
        rw [hbc₁_eq]; obtain ⟨w, hw, hweq⟩ := List.mem_map.mp hm2
        exact List.mem_map.mpr ⟨w, by simp [hw], hweq⟩
      rcases D.C₁.hcycle_cover _ (D.C₁.hcycle_K _ hm2_bc) with ⟨_, hno⟩ | ⟨hno, _⟩
      · rw [D.C₁.hM.t0_t0] at hno; exact hno (h ▸ hv_mem)
      · exact hno hm2_bc
    · have hm2 : D.M₁.t0 (D.M₁.t2 (D.emb₁ u)) ∈ A₂.map D.emb₁ := by
        rw [hA₂₁_eq, List.mem_reverse, List.mem_map]; exact ⟨D.emb₁ u, List.mem_map.mpr ⟨u, hu, rfl⟩, rfl⟩
      rw [← h] at hm2
      obtain ⟨w, hw, hweq⟩ := List.mem_map.mp hm2
      exact hv_notA2 (D.hemb₁_inj hweq ▸ hw)
  have hnotD_new : ∀ z : Fin D.M'.F, D.M₁.F ≤ z.1 → D_del z = false := by
    intro z hz
    simp only [D_del, decide_eq_false_iff_not]; rintro ⟨u, _, hse⟩
    rcases (D.M'.sameEdge_iff D.hM').mp hse with h | h | h | h
    · have := congrArg Fin.val h; rw [show (φ u).1 = (D.emb₁ u).1 from D.hemb'_val _] at this; have := (D.emb₁ u).2; omega
    · rw [show D.M'.t0 (φ u) = D.emb' (D.M₁.t0 (D.emb₁ u)) from D.ht0_emb' _] at h
      have := congrArg Fin.val h; rw [D.hemb'_val] at this; have := (D.M₁.t0 (D.emb₁ u)).2; omega
    · rw [show D.M'.t2 (φ u) = D.emb' (D.M₁.t2 (D.emb₁ u)) from D.ht2_emb' _] at h
      have := congrArg Fin.val h; rw [D.hemb'_val] at this; have := (D.M₁.t2 (D.emb₁ u)).2; omega
    · rw [show D.M'.t2 (φ u) = D.emb' (D.M₁.t2 (D.emb₁ u)) from D.ht2_emb' _, D.ht0_emb'] at h
      have := congrArg Fin.val h; rw [D.hemb'_val] at this; have := (D.M₁.t0 (D.M₁.t2 (D.emb₁ u))).2; omega
  have hnotD_old : ∀ v ∈ As₁.flatten ++ As₂.flatten ++ As₃.flatten ++ As₄.flatten, D_del (φ v) = false := by
    intro v hv
    simp only [D_del, decide_eq_false_iff_not]; rintro ⟨u, hu, hse⟩
    apply hsameEdge_A1_in u hu v hv
    rcases (D.M'.sameEdge_iff D.hM').mp hse with h | h | h | h
    · exact (Fin.ext (by have := congrArg Fin.val h; simpa [φ, D.hemb'_val] using this)) ▸ D.M₁.sameEdge_refl _
    · rw [show D.M'.t0 (φ u) = D.emb' (D.M₁.t0 (D.emb₁ u)) from D.ht0_emb' _] at h
      exact (Fin.ext (by have := congrArg Fin.val h; simpa [φ, D.hemb'_val] using this)) ▸ D.M₁.sameEdge_t0 _
    · rw [show D.M'.t2 (φ u) = D.emb' (D.M₁.t2 (D.emb₁ u)) from D.ht2_emb' _] at h
      exact (Fin.ext (by have := congrArg Fin.val h; simpa [φ, D.hemb'_val] using this)) ▸ D.M₁.sameEdge_t2 _
    · rw [show D.M'.t2 (φ u) = D.emb' (D.M₁.t2 (D.emb₁ u)) from D.ht2_emb' _, D.ht0_emb'] at h
      exact (Fin.ext (by have := congrArg Fin.val h; simpa [φ, D.hemb'_val] using this)) ▸
        (D.M₁.sameEdge_t2 _).trans (D.M₁.sameEdge_t0 _)
  have hR₁_nD : ∀ z ∈ R₁, D_del z = false := by
    intro z hz
    simp only [R₁, As₁', As₂', hfl_map, List.mem_append, List.mem_map] at hz
    rcases hz with (⟨v, hv, rfl⟩ | hC) | ⟨v, hv, rfl⟩
    · exact hnotD_old v (by simp [hv])
    · exact hnotD_new z (D.hC₁_new z hC)
    · exact hnotD_old v (by simp [hv])
  have hR₂_nD : ∀ z ∈ R₂, D_del z = false := by
    intro z hz
    simp only [R₂, As₃', As₄', hfl_map, List.mem_append, List.mem_map] at hz
    rcases hz with (⟨v, hv, rfl⟩ | hC) | ⟨v, hv, rfl⟩
    · exact hnotD_old v (by simp [hv])
    · exact hnotD_new z (D.hC₂_new z hC)
    · exact hnotD_old v (by simp [hv])
  have hA₁'_K : ∀ z ∈ A₁', D.K_plus z = true := fun z hz => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz
    exact D.hcyc1_K _ (List.mem_append_left _ (List.mem_map.mpr ⟨u, by simp [B₁, hu], rfl⟩))
  have hR₁_K : ∀ z ∈ R₁, D.K_plus z = true := fun z hz => by
    have hm : z ∈ (B₁.map φ ++ D.C₁_arc).rotate As₁'.flatten.length := by
      rw [hcyc1_rot]; exact List.mem_append_right _ hz
    exact D.hcyc1_K z (List.mem_rotate.mp hm)
  have hR₂_K : ∀ z ∈ R₂, D.K_plus z = true := fun z hz => by
    have hm : z ∈ (B₂.map φ ++ D.C₂_arc).rotate As₃'.flatten.length := by
      rw [hcyc2_rot]; exact List.mem_append_right _ hz
    exact D.hcyc2_K z (List.mem_rotate.mp hm)
  have hA₁'_D : ∀ z ∈ A₁', D_del z = true := fun z hz => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz
    simp only [D_del, decide_eq_true_eq]; exact ⟨u, hu, D.M'.sameEdge_refl _⟩
  have hR₁_ne : R₁ ≠ [] := by
    intro h; simp only [R₁, List.append_eq_nil_iff] at h
    have := congrArg List.length h.1.2; rw [D.hC₁_len] at this; simp at this
  have hR₂_ne : R₂ ≠ [] := by
    intro h; simp only [R₂, List.append_eq_nil_iff] at h
    have := congrArg List.length h.1.2; rw [D.hC₂_eq] at this; simp [D.hC₁_len] at this
  -- Splice `walkOut`!
  have hstep1_rot : ∀ i : Fin (A₁' ++ R₁).length,
      (walkOut D.M' D.hM' D.K_plus D.hKpt2 ⟨D.M'.t0 ((A₁' ++ R₁)[i.1]'i.2), by
        rw [D.hKpt0]; rcases List.mem_append.mp (List.getElem_mem i.2) with h | h
        · exact hA₁'_K _ h
        · exact hR₁_K _ h⟩).1 =
      (A₁' ++ R₁)[(i.1 + 1) % (A₁' ++ R₁).length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)) := by
    intro i
    have h := walkOut_cycle_rotate D.hM' D.K_plus D.hKpt0 D.hKpt2 (B₁.map φ ++ D.C₁_arc)
      D.hcyc1_K D.hcyc1_step As₁'.flatten.length ⟨i.1, by rw [hcyc1_rot]; exact i.2⟩
    simpa only [hcyc1_rot] using h
  have hstep2_rot : ∀ i : Fin ((A₁'.map (fun z => D.M'.t0 (D.M'.t2 z))).reverse ++ R₂).length,
      (walkOut D.M' D.hM' D.K_plus D.hKpt2 ⟨D.M'.t0 (((A₁'.map (fun z => D.M'.t0 (D.M'.t2 z))).reverse ++ R₂)[i.1]'i.2), by
        rw [D.hKpt0]; rcases List.mem_append.mp (List.getElem_mem i.2) with h | h
        · rw [List.mem_reverse, List.mem_map] at h; obtain ⟨u, hu, heq⟩ := h
          rw [← heq, D.hKpt0, D.hKpt2]; exact hA₁'_K u hu
        · exact hR₂_K _ h⟩).1 =
      ((A₁'.map (fun z => D.M'.t0 (D.M'.t2 z))).reverse ++ R₂)[(i.1 + 1) % _]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)) := by
    intro i
    have h := walkOut_cycle_rotate D.hM' D.K_plus D.hKpt0 D.hKpt2 (B₂.map φ ++ D.C₂_arc)
      D.hcyc2_K D.hcyc2_step As₃'.flatten.length ⟨i.1, by rw [hcyc2_rot, hA₂'_eq]; exact i.2⟩
    simpa only [hcyc2_rot, hA₂'_eq] using h
  have hstep_R21 := splice_cycle_opp D.hM' D.K_plus D_del D.hKpt0 D.hKpt2 hDt0 hDt2
    A₁' R₁ R₂ (mt List.map_eq_nil_iff.mp hA₁_ne) hR₁_ne hR₂_ne hA₁'_K hR₁_K hR₂_K
    hA₁'_D hR₁_nD hR₂_nD hstep1_rot hstep2_rot
  -- `hS'_closed`, `hcycle_cover'`, `hcycle_nd'`, `hS'_chi`!
  have hS'_closed : (D.M'.slit D.hM' K' hK't0 hK't2).IsClosed := by
    apply cutPaste_slit_isClosed C hbc D hA₁_ne (fun x hx => by simp [B₁, hx]) _ K' hK't0 hK't2 (fun _ => rfl)
    have hpos : 0 < A₁.length := List.length_pos_of_ne_nil hA₁_ne
    refine ⟨A₁[0]'hpos, List.getElem_mem hpos, Or.inr ?_⟩
    have hm : D.M₁.t0 (D.M₁.t2 (D.emb₁ (A₁[0]'hpos))) ∈ A₂.map D.emb₁ := by
      rw [hA₂₁_eq, List.mem_reverse, List.mem_map]; exact ⟨D.emb₁ (A₁[0]'hpos), List.mem_map.mpr ⟨_, List.getElem_mem hpos, rfl⟩, rfl⟩
    obtain ⟨w, hw, hweq⟩ := List.mem_map.mp hm
    rw [← hweq]; exact List.mem_map.mpr ⟨w, by simp [B₂, hw], rfl⟩
  have hcycle_K' : ∀ z ∈ R₂ ++ R₁, K' z = true := fun z hz => by
    rcases List.mem_append.mp hz with h | h
    · simp [K', hR₂_K z h, hR₂_nD z h]
    · simp [K', hR₁_K z h, hR₁_nD z h]
  have hcycle_cover' : ∀ z : Fin D.M'.F, K' z = true →
      (z ∈ R₂ ++ R₁ ∧ D.M'.t0 z ∉ R₂ ++ R₁) ∨ (z ∉ R₂ ++ R₁ ∧ D.M'.t0 z ∈ R₂ ++ R₁) := by
    intro z hz
    have hKp : D.K_plus z = true := (Bool.and_eq_true _ _).mp hz |>.1
    have hnD : D_del z = false := by have h := (Bool.and_eq_true _ _).mp hz |>.2; simpa using h
    by_cases hlt : z.1 < D.M₁.F
    · let u : Fin D.M₁.F := ⟨z.1, hlt⟩
      have hzu : z = D.emb' u := Fin.ext (by simp [u, D.hemb'_val])
      rw [hzu, D.hKp_emb'] at hKp
      have hnot_new : ∀ w : Fin D.M₁.F, D.emb' w ∉ D.C₁_arc ∧ D.emb' w ∉ D.C₂_arc := fun w =>
        ⟨fun h => by have := D.hC₁_new _ h; rw [D.hemb'_val] at this; exact absurd this (Nat.not_le.mpr w.2),
         fun h => by have := D.hC₂_new _ h; rw [D.hemb'_val] at this; exact absurd this (Nat.not_le.mpr w.2)⟩
      have hnot_A12 : ∀ w : Fin D.M₁.F, D_del (D.emb' w) = false → w ∉ A₁.map D.emb₁ ∧ w ∉ A₂.map D.emb₁ := by
        intro w hdw
        refine ⟨fun hw => ?_, fun hw => ?_⟩
        · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
          have hT : D_del (φ v) = true := hA₁'_D _ (List.mem_map.mpr ⟨v, hv, rfl⟩)
          change D_del (φ v) = false at hdw
          rw [hT] at hdw; cases hdw
        · rw [hA₂₁_eq, List.mem_reverse, List.mem_map] at hw
          obtain ⟨w0, hw0, rfl⟩ := hw
          obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw0
          have hT : D_del (D.emb' (D.M₁.t0 (D.M₁.t2 (D.emb₁ v)))) = true := by
            rw [← D.ht0_emb', ← D.ht2_emb', hDt0, hDt2]; exact hA₁'_D _ (List.mem_map.mpr ⟨v, hv, rfl⟩)
          rw [hT] at hdw; cases hdw
      have hmem_iff : ∀ w : Fin D.M₁.F, D_del (D.emb' w) = false →
          (D.emb' w ∈ R₂ ++ R₁ ↔ w ∈ D.C₁.bCycle) := by
        intro w hdw
        have h12 := hnot_A12 w hdw
        have hnn := hnot_new w
        have hemb'_inj : Function.Injective D.emb' := fun a b h =>
          Fin.ext (by have := congrArg Fin.val h; rwa [D.hemb'_val, D.hemb'_val] at this)
        simp only [R₂, R₁, As₁', As₂', As₃', As₄', hfl_map, List.mem_append, hnn.1, hnn.2, or_false, false_or]
        rw [hbc₁_eq]
        simp only [List.mem_map, List.mem_append, φ, Function.comp_apply, hemb'_inj.eq_iff]
        constructor
        · rintro ((⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩) | (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩))
          · exact ⟨v, Or.inr hv, rfl⟩
          · exact ⟨v, Or.inl (Or.inl (Or.inr hv)), rfl⟩
          · exact ⟨v, Or.inl (Or.inl (Or.inl (Or.inr hv))), rfl⟩
          · exact ⟨v, Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hv)))), rfl⟩
        · rintro ⟨v, hv, rfl⟩
          rcases hv with ((((hv | hv) | hv) | hv) | hv) | hv
          · exact Or.inr (Or.inr ⟨v, hv, rfl⟩)
          · exact absurd (List.mem_map.mpr ⟨v, hv, rfl⟩) h12.1
          · exact Or.inr (Or.inl ⟨v, hv, rfl⟩)
          · exact Or.inl (Or.inr ⟨v, hv, rfl⟩)
          · exact absurd (List.mem_map.mpr ⟨v, hv, rfl⟩) h12.2
          · exact Or.inl (Or.inl ⟨v, hv, rfl⟩)
      rw [hzu, D.ht0_emb', hmem_iff u (hzu ▸ hnD), hmem_iff (D.M₁.t0 u) (by rw [← D.ht0_emb', ← hzu, hDt0]; exact hnD)]
      exact D.C₁.hcycle_cover u hKp
    · have hge : D.M₁.F ≤ z.1 := Nat.le_of_not_lt hlt
      have hnot_old : ∀ w : Fin D.M'.F, D.M₁.F ≤ w.1 →
          (w ∈ R₂ ++ R₁ ↔ w ∈ D.C₁_arc ++ D.C₂_arc) := by
        intro w hw
        have hno_φ : ∀ L : List (Fin M.F), w ∉ L.map φ := fun L hm => by
          obtain ⟨v, _, rfl⟩ := List.mem_map.mp hm
          have : (φ v).1 < D.M₁.F := by rw [show (φ v).1 = (D.emb₁ v).1 from D.hemb'_val _]; exact (D.emb₁ v).2
          omega
        simp only [R₂, R₁, As₁', As₂', As₃', As₄', hfl_map, List.mem_append, hno_φ, false_or, or_false]
        exact or_comm
      have hge0 : D.M₁.F ≤ (D.M'.t0 z).1 := by
        by_contra hlt0; push_neg at hlt0
        have heq : D.M'.t0 z = D.emb' ⟨(D.M'.t0 z).1, hlt0⟩ := Fin.ext (by simp [D.hemb'_val])
        have hz2 : z = D.emb' (D.M₁.t0 ⟨(D.M'.t0 z).1, hlt0⟩) := by
          rw [← D.ht0_emb', ← heq, D.hM'.t0_t0]
        have : z.1 < D.M₁.F := by rw [hz2, D.hemb'_val]; exact (D.M₁.t0 _).2
        omega
      rw [hnot_old z hge, hnot_old (D.M'.t0 z) hge0]
      exact D.hC_cover z hge
  have hcycle_nd' : (R₂ ++ R₁).Nodup := by
    have hnd_old : (As₄'.flatten ++ As₃'.flatten ++ As₂'.flatten ++ As₁'.flatten).Nodup := by
      have h : (As₄.flatten ++ As₃.flatten ++ As₂.flatten ++ As₁.flatten).Nodup := by
        have h1 : (As₁.flatten ++ A₁ ++ As₂.flatten ++ As₃.flatten ++ A₂ ++ As₄.flatten).Nodup := by
          have := C.hcycle_nd
          rw [show C.arcs.flatten = As₁.flatten ++ A₁ ++ As₂.flatten ++ As₃.flatten ++ A₂ ++ As₄.flatten by
            rw [harcs_eq]; simp [List.flatten_append, List.append_assoc]] at this
          exact this
        have ha := List.nodup_append.mp h1
        have hb := List.nodup_append.mp ha.1
        have hc' := List.nodup_append.mp hb.1
        have hd := List.nodup_append.mp hc'.1
        have he := List.nodup_append.mp hd.1
        rw [List.nodup_append, List.nodup_append, List.nodup_append]
        refine ⟨⟨⟨ha.2.1, hc'.2.1, fun x hx y hy hxy => ha.2.2 y (by simp [hy]) x hx hxy.symm⟩,
          hd.2.1, fun x hx y hy hxy => by
            rcases List.mem_append.mp hx with hx | hx
            · exact ha.2.2 y (by simp [hy]) x hx hxy.symm
            · exact hc'.2.2 y (by simp [hy]) x hx hxy.symm⟩,
          he.1, fun x hx y hy hxy => by
            rcases List.mem_append.mp hx with hx | hx
            · rcases List.mem_append.mp hx with hx | hx
              · exact ha.2.2 y (by simp [hy]) x hx hxy.symm
              · exact hc'.2.2 y (by simp [hy]) x hx hxy.symm
            · exact hd.2.2 y (by simp [hy]) x hx hxy.symm⟩
      simpa only [As₁', As₂', As₃', As₄', hfl_map, List.map_append] using h.map hφ_inj
    have hnd_C : (D.C₂_arc ++ D.C₁_arc).Nodup :=
      List.nodup_append.mpr ⟨D.hC₂_nd, D.hC₁_nd, fun x hx y hy hxy => D.hC₁₂_disj y hy (hxy ▸ hx)⟩
    have hperm : List.Perm (R₂ ++ R₁) ((As₄'.flatten ++ As₃'.flatten ++ As₂'.flatten ++ As₁'.flatten) ++ (D.C₂_arc ++ D.C₁_arc)) :=
      perm_six As₄'.flatten D.C₂_arc As₃'.flatten As₂'.flatten D.C₁_arc As₁'.flatten
    rw [hperm.nodup_iff, List.nodup_append]
    refine ⟨hnd_old, hnd_C, fun x hx y hy hxy => ?_⟩
    subst hxy
    have hlt : x.1 < D.M₁.F := by
      simp only [As₁', As₂', As₃', As₄', hfl_map, List.mem_append, List.mem_map] at hx
      rcases hx with ((⟨v, _, rfl⟩ | ⟨v, _, rfl⟩) | ⟨v, _, rfl⟩) | ⟨v, _, rfl⟩ <;>
        (rw [show (φ v).1 = (D.emb₁ v).1 from D.hemb'_val _]; exact (D.emb₁ v).2)
    have hge : D.M₁.F ≤ x.1 := by
      rcases List.mem_append.mp hy with h | h
      · exact D.hC₂_new x h
      · exact D.hC₁_new x h
    omega
  have h1face' := single_inr_face_of_cycle D.hM' K' hK't0 hK't2 (R₂ ++ R₁)
    (fun h => hR₂_ne (List.append_eq_nil_iff.mp h).1) hcycle_K' hstep_R21 hcycle_cover'
  have hA₁_consec : ∃ off : ℕ, ∃ _ : off + A₁.length ≤ B₁.length,
      ∀ j (hj : j < A₁.length), B₁[off + j]'(by omega) = A₁[j]'hj := by
    refine ⟨As₁.flatten.length, by simp [B₁], fun j hj => ?_⟩
    simp [B₁, List.getElem_append_right (le_refl _), List.getElem_append_left hj]
  have hA₂_consec : ∃ off2 : ℕ, ∃ _ : off2 + A₁.length ≤ B₂.length,
      ∀ j (hj : j < A₁.length), D.emb₁ (B₂[off2 + j]'(by omega)) =
        D.M₁.t0 (D.M₁.t2 (D.emb₁ (A₁[A₁.length - 1 - j]'(by have := List.length_pos_of_ne_nil hA₁_ne; omega)))) := by
    have hA₂_len : A₂.length = A₁.length := by
      have := congrArg List.length hA₂₁_eq; simp at this; exact this
    refine ⟨As₃.flatten.length, by simp [B₂, hA₂_len], fun j hj => ?_⟩
    have hg : B₂[As₃.flatten.length + j]'(by simp [B₂, hA₂_len]; omega) = A₂[j]'(by omega) := by
      simp [B₂, List.getElem_append_right (le_refl _), List.getElem_append_left (by omega : j < A₂.length)]
    rw [hg]
    have hget := congrArg (fun l => l[j]?) hA₂₁_eq
    simp only [List.getElem?_eq_getElem (by simp; omega : j < (A₂.map D.emb₁).length),
      List.getElem?_eq_getElem (by simp; omega : j < ((A₁.map D.emb₁).map _).reverse.length),
      Option.some.injEq, List.getElem_map, List.getElem_reverse, List.length_map] at hget
    exact hget
  have hA₁_no_se : ∀ (i j : Fin A₁.length), i ≠ j →
      ¬ D.M₁.SameEdge (D.emb₁ (A₁[i.1]'i.2)) (D.emb₁ (A₁[j.1]'j.2)) := by
    intro i j hij hse
    have hA₂_len : A₂.length = A₁.length := by have := congrArg List.length hA₂₁_eq; simp at this; exact this
    have hi_mem : D.emb₁ (A₁[i.1]'i.2) ∈ D.C₁.bCycle := by
      rw [hbc₁_eq]; exact List.mem_map.mpr ⟨_, by simp [List.getElem_mem], rfl⟩
    have hj_mem : D.emb₁ (A₁[j.1]'j.2) ∈ D.C₁.bCycle := by
      rw [hbc₁_eq]; exact List.mem_map.mpr ⟨_, by simp [List.getElem_mem], rfl⟩
    have hnd_all : (As₁.flatten ++ A₁ ++ As₂.flatten ++ As₃.flatten ++ A₂ ++ As₄.flatten).Nodup := by
      have h := C.hcycle_nd
      rw [show C.arcs.flatten = As₁.flatten ++ A₁ ++ As₂.flatten ++ As₃.flatten ++ A₂ ++ As₄.flatten by
        rw [harcs_eq]; simp [List.flatten_append, List.append_assoc]] at h
      exact h
    have hndA : A₁.Nodup :=
      (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp hnd_all).1).1).1).1).2.1
    rcases (D.M₁.sameEdge_iff D.C₁.hM).mp hse with h | h | h | h
    · exact hij (List.nodup_iff_injective_getElem.mp hndA (D.hemb₁_inj h.symm))
    · rcases D.C₁.hcycle_cover _ (D.C₁.hcycle_K _ hi_mem) with ⟨_, hno⟩ | ⟨hno, _⟩
      · exact hno (h ▸ hj_mem)
      · exact hno hi_mem
    · have hm2 : D.M₁.t0 (D.M₁.t2 (D.emb₁ (A₁[i.1]'i.2))) ∈ D.C₁.bCycle := by
        have h1 : D.M₁.t0 (D.M₁.t2 (D.emb₁ (A₁[i.1]'i.2))) ∈ A₂.map D.emb₁ := by
          rw [hA₂₁_eq, List.mem_reverse, List.mem_map]; exact ⟨_, List.mem_map.mpr ⟨_, List.getElem_mem i.2, rfl⟩, rfl⟩
        obtain ⟨w, hw, hweq⟩ := List.mem_map.mp h1
        rw [hbc₁_eq]; exact List.mem_map.mpr ⟨w, by simp [hw], hweq⟩
      rcases D.C₁.hcycle_cover _ (D.C₁.hcycle_K _ hm2) with ⟨_, hno⟩ | ⟨hno, _⟩
      · rw [D.C₁.hM.t0_t0] at hno; exact hno (h ▸ hj_mem)
      · exact hno hm2
    · have h1 : D.M₁.t0 (D.M₁.t2 (D.emb₁ (A₁[i.1]'i.2))) ∈ A₂.map D.emb₁ := by
        rw [hA₂₁_eq, List.mem_reverse, List.mem_map]; exact ⟨_, List.mem_map.mpr ⟨_, List.getElem_mem i.2, rfl⟩, rfl⟩
      rw [← h] at h1
      obtain ⟨w, hw, hweq⟩ := List.mem_map.mp h1
      have hw_eq := D.hemb₁_inj hweq
      exact (List.nodup_append.mp (List.nodup_append.mp hnd_all).1).2.2 _
        (by simp [List.getElem_mem j.2]) w hw hw_eq.symm
  have hE_eq := cutPaste_kEdgeCount C hbc D (fun x hx => by simp [B₁, hx]) hA₁_no_se K' hK't0 hK't2 (fun _ => rfl)
  have hS'_chi := cutPaste_eulerChar_two C hU_ne hbc D hA₁_ne hA₁_consec (Or.inr hA₂_consec)
    K' hK't0 hK't2 (fun _ => rfl) hS'_closed h1face' hE_eq
  -- Assemble `C_rot : CutData D.M' U_rot`, then rotate `P₁` to front!
  have hU_rot_len : arcs_rot.length = U_rot.length := by simp [arcs_rot, U_rot, As₁', As₂', As₃', As₄', hL1, hL2, hL3, hL4]
  let C_rot : CutData D.M' U_rot :=
    { hM := D.hM', K := K', hKt0 := hK't0, hKt2 := hK't2, hS_closed := hS'_closed, hS_chi := hS'_chi
      arcs := arcs_rot, harcs_len := hU_rot_len
      harcs_ne := fun A hA => by
        simp only [arcs_rot, As₁', As₂', As₃', As₄', List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hA
        rcases hA with (((((⟨B, hB, rfl⟩ | rfl) | ⟨B, hB, rfl⟩) | ⟨B, hB, rfl⟩) | rfl) | ⟨B, hB, rfl⟩)
        · exact mt List.map_eq_nil_iff.mp (C.harcs_ne B (by rw [harcs_eq]; simp [hB]))
        · intro h; have := congrArg List.length h; rw [D.hC₂_eq] at this; simp [D.hC₁_len] at this
        · exact mt List.map_eq_nil_iff.mp (C.harcs_ne B (by rw [harcs_eq]; simp [hB]))
        · exact mt List.map_eq_nil_iff.mp (C.harcs_ne B (by rw [harcs_eq]; simp [hB]))
        · intro h; have := congrArg List.length h; rw [D.hC₁_len] at this; simp at this
        · exact mt List.map_eq_nil_iff.mp (C.harcs_ne B (by rw [harcs_eq]; simp [hB]))
      hcycle_K := fun z hz => hcycle_K' z (hfl_rot ▸ hz)
      hcycle_nd := hfl_rot.symm ▸ hcycle_nd'
      hcycle_step := fun i => by
        have hi' : i.1 < (R₂ ++ R₁).length := by rw [← hfl_rot]; exact i.2
        have h := hstep_R21 ⟨i.1, hi'⟩
        change (D.M'.slit D.hM' K' hK't0 hK't2).t1 ((D.M'.slit D.hM' K' hK't0 hK't2).t0 _) = _
        rw [slit_t0_inr, slit_t1_inr]
        congr 1; apply Subtype.ext
        have heq1 : arcs_rot.flatten[i.1]'i.2 = (R₂ ++ R₁)[i.1]'hi' := by simp [hfl_rot]
        have heq2 : arcs_rot.flatten[(i.1 + 1) % arcs_rot.flatten.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)) =
            (R₂ ++ R₁)[(i.1 + 1) % (R₂ ++ R₁).length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hi')) := by
          simp [hfl_rot]
        have ha : (⟨D.M'.t0 (arcs_rot.flatten[i.1]'i.2), by rw [hK't0]; exact hcycle_K' _ (hfl_rot ▸ List.getElem_mem i.2)⟩ : { z // K' z = true }) =
            ⟨D.M'.t0 ((R₂ ++ R₁)[i.1]'hi'), by rw [hK't0]; exact hcycle_K' _ (List.getElem_mem hi')⟩ :=
          Subtype.ext (congrArg D.M'.t0 heq1)
        change (walkOut D.M' D.hM' K' hK't2 _).1 = arcs_rot.flatten[(i.1 + 1) % arcs_rot.flatten.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2))
        rw [ha, h, ← heq2]
      hcycle_cover := fun z hz => by rw [hfl_rot]; exact hcycle_cover' z hz
      hpair := fun i j hlt hlab => by
        let posC1 := Q₂.length
        let posC2 := Q₂.length + 1 + Q₁.length + P₂.length
        have hposC1_lt : posC1 < U_rot.length := by simp [U_rot, posC1]
        have hposC2_lt : posC2 < U_rot.length := by simp [U_rot, posC2]; omega
        have hposC1 : U_rot[posC1]'hposC1_lt = (c, false) :=
          getElem_append_cons' (l₁ := Q₂) (l₂ := Q₁ ++ P₂ ++ [(c, true)] ++ P₁) hposC1_lt
            (by simp [U_rot, List.append_assoc]) rfl
        have hposC2 : U_rot[posC2]'hposC2_lt = (c, true) :=
          getElem_append_cons' (l₁ := Q₂ ++ (c, false) :: Q₁ ++ P₂) (l₂ := P₁) hposC2_lt
            (by simp [U_rot, List.append_assoc]) (by simp [posC2]; omega)
        have hA_C1 : arcs_rot[posC1]'(hU_rot_len.symm ▸ hposC1_lt) = D.C₂_arc :=
          getElem_append_cons' (l₁ := As₄') (l₂ := As₃' ++ As₂' ++ [D.C₁_arc] ++ As₁') (hU_rot_len.symm ▸ hposC1_lt)
            (by simp [arcs_rot, List.append_assoc]) (by simp [posC1, As₄', hL4])
        have hA_C2 : arcs_rot[posC2]'(hU_rot_len.symm ▸ hposC2_lt) = D.C₁_arc :=
          getElem_append_cons' (l₁ := As₄' ++ [D.C₂_arc] ++ As₃' ++ As₂') (l₂ := As₁') (hU_rot_len.symm ▸ hposC2_lt)
            (by simp [arcs_rot, List.append_assoc])
            (by simp [posC2, As₄', As₃', As₂', hL4, hL3, hL2]; omega)
        have hmap_old : ∀ k : Fin U_rot.length, k.1 ≠ posC1 → k.1 ≠ posC2 →
            ∃ k₀ : Fin U.length, U_rot[k.1]'k.2 = U[k₀.1]'k₀.2 ∧
              arcs_rot[k.1]'(hU_rot_len.symm ▸ k.2) = (D.C₁.arcs[k₀.1]'(D.C₁.harcs_len.symm ▸ k₀.2)).map D.emb' ∧
              (U[k₀.1]'k₀.2).1 ≠ c := by
          intro k hk1 hk2
          have hlen_ur : U_rot.length = Q₂.length + 1 + Q₁.length + P₂.length + 1 + P₁.length := by simp [U_rot]; omega
          have hc_ne : ∀ x ∈ U, x.1 ≠ c := countLab_eq_zero_iff.mp hc
          by_cases hq2 : k.1 < Q₂.length
          · let k₀ : Fin U.length := ⟨P₁.length + 1 + P₂.length + Q₁.length + 1 + k.1, by simp [U]; omega⟩
            refine ⟨k₀, ?_, ?_, hc_ne _ (List.getElem_mem _)⟩
            · have hu1 : U_rot[k.1]'k.2 = Q₂[k.1]'hq2 :=
                getElem_append_mid' k.2 (l₁ := []) (l₂ := Q₂) (l₃ := (c, false) :: Q₁ ++ P₂ ++ [(c, true)] ++ P₁)
                  (by simp [U_rot, List.append_assoc]) hq2 (by simp)
              have hu2 : U[k₀.1]'k₀.2 = Q₂[k.1]'hq2 :=
                getElem_append_mid' k₀.2 (l₁ := P₁ ++ (a, b) :: P₂ ++ Q₁ ++ [(a, !b)]) (l₂ := Q₂) (l₃ := [])
                  (by simp [U, List.append_assoc]) hq2 (by simp [k₀]; omega)
              exact hu1.trans hu2.symm
            · have ha1 : arcs_rot[k.1]'(hU_rot_len.symm ▸ k.2) = (As₄[k.1]'(by omega)).map φ := by
                have h := getElem_append_mid' (L := arcs_rot) (l₁ := []) (l₂ := As₄')
                  (l₃ := [D.C₂_arc] ++ As₃' ++ As₂' ++ [D.C₁_arc] ++ As₁') (by rw [hU_rot_len]; exact k.2)
                  (by simp [arcs_rot, List.append_assoc]) (by simp [As₄', hL4]; exact hq2) (by simp)
                simpa [As₄'] using h
              have ha2 : D.C₁.arcs[k₀.1]'(D.C₁.harcs_len.symm ▸ k₀.2) = (As₄[k.1]'(by omega)).map D.emb₁ := by
                have h := getElem_append_mid' (L := C.arcs) (l₁ := As₁ ++ [A₁] ++ As₂ ++ As₃ ++ [A₂]) (l₂ := As₄) (l₃ := [])
                  (d := k.1) (by rw [C.harcs_len]; exact k₀.2) (by rw [harcs_eq]; simp [List.append_assoc])
                  (by omega) (by simp [k₀, hL1, hL2, hL3]; omega)
                simp only [D.harcs₁, List.getElem_map, h]
              rw [ha1, ha2, List.map_map]
          · by_cases hq1 : k.1 < Q₂.length + 1 + Q₁.length
            · let d := k.1 - (Q₂.length + 1)
              have hd : d < Q₁.length := by omega
              let k₀ : Fin U.length := ⟨P₁.length + 1 + P₂.length + d, by simp [U]; omega⟩
              refine ⟨k₀, ?_, ?_, hc_ne _ (List.getElem_mem _)⟩
              · have hu1 : U_rot[k.1]'k.2 = Q₁[d]'hd :=
                  getElem_append_mid' k.2 (l₁ := Q₂ ++ [(c, false)]) (l₂ := Q₁) (l₃ := P₂ ++ [(c, true)] ++ P₁)
                    (by simp [U_rot, List.append_assoc]) hd (by simp [d]; omega)
                have hu2 : U[k₀.1]'k₀.2 = Q₁[d]'hd :=
                  getElem_append_mid' k₀.2 (l₁ := P₁ ++ (a, b) :: P₂) (l₂ := Q₁) (l₃ := (a, !b) :: Q₂)
                    (by simp [U, List.append_assoc]) hd (by simp [k₀]; omega)
                exact hu1.trans hu2.symm
              · have ha1 : arcs_rot[k.1]'(hU_rot_len.symm ▸ k.2) = (As₃[d]'(by omega)).map φ := by
                  have h := getElem_append_mid' (L := arcs_rot) (l₁ := As₄' ++ [D.C₂_arc]) (l₂ := As₃')
                    (l₃ := As₂' ++ [D.C₁_arc] ++ As₁') (by rw [hU_rot_len]; exact k.2)
                    (by simp [arcs_rot, List.append_assoc]) (by simp [As₃', hL3]; exact hd)
                    (by simp [As₄', hL4, d]; omega)
                  simpa [As₃'] using h
                have ha2 : D.C₁.arcs[k₀.1]'(D.C₁.harcs_len.symm ▸ k₀.2) = (As₃[d]'(by omega)).map D.emb₁ := by
                  have h := getElem_append_mid' (L := C.arcs) (l₁ := As₁ ++ [A₁] ++ As₂) (l₂ := As₃)
                    (l₃ := [A₂] ++ As₄) (d := d) (by rw [C.harcs_len]; exact k₀.2)
                    (by rw [harcs_eq]; simp [List.append_assoc]) (by omega) (by simp [k₀, hL1, hL2]; omega)
                  simp only [D.harcs₁, List.getElem_map, h]
                rw [ha1, ha2, List.map_map]
            · by_cases hp2 : k.1 < posC2
              · let d := k.1 - (Q₂.length + 1 + Q₁.length)
                have hd : d < P₂.length := by omega
                let k₀ : Fin U.length := ⟨P₁.length + 1 + d, by simp [U]; omega⟩
                refine ⟨k₀, ?_, ?_, hc_ne _ (List.getElem_mem _)⟩
                · have hu1 : U_rot[k.1]'k.2 = P₂[d]'hd :=
                    getElem_append_mid' k.2 (l₁ := Q₂ ++ (c, false) :: Q₁) (l₂ := P₂) (l₃ := [(c, true)] ++ P₁)
                      (by simp [U_rot, List.append_assoc]) hd (by simp [d]; omega)
                  have hu2 : U[k₀.1]'k₀.2 = P₂[d]'hd :=
                    getElem_append_mid' k₀.2 (l₁ := P₁ ++ [(a, b)]) (l₂ := P₂) (l₃ := Q₁ ++ (a, !b) :: Q₂)
                      (by simp [U, List.append_assoc]) hd (by simp [k₀])
                  exact hu1.trans hu2.symm
                · have ha1 : arcs_rot[k.1]'(hU_rot_len.symm ▸ k.2) = (As₂[d]'(by omega)).map φ := by
                    have h := getElem_append_mid' (L := arcs_rot) (l₁ := As₄' ++ [D.C₂_arc] ++ As₃') (l₂ := As₂')
                      (l₃ := [D.C₁_arc] ++ As₁') (by rw [hU_rot_len]; exact k.2)
                      (by simp [arcs_rot, List.append_assoc]) (by simp [As₂', hL2]; exact hd)
                      (by simp [As₄', As₃', hL4, hL3, d]; omega)
                    simpa [As₂'] using h
                  have ha2 : D.C₁.arcs[k₀.1]'(D.C₁.harcs_len.symm ▸ k₀.2) = (As₂[d]'(by omega)).map D.emb₁ := by
                    have h := getElem_append_mid' (L := C.arcs) (l₁ := As₁ ++ [A₁]) (l₂ := As₂)
                      (l₃ := As₃ ++ [A₂] ++ As₄) (d := d) (by rw [C.harcs_len]; exact k₀.2)
                      (by rw [harcs_eq]; simp [List.append_assoc]) (by omega) (by simp [k₀, hL1])
                    simp only [D.harcs₁, List.getElem_map, h]
                  rw [ha1, ha2, List.map_map]
              · let d := k.1 - (posC2 + 1)
                have hd : d < P₁.length := by omega
                let k₀ : Fin U.length := ⟨d, by simp [U]; omega⟩
                refine ⟨k₀, ?_, ?_, hc_ne _ (List.getElem_mem _)⟩
                · have hu1 : U_rot[k.1]'k.2 = P₁[d]'hd :=
                    getElem_append_mid' k.2 (l₁ := Q₂ ++ (c, false) :: Q₁ ++ P₂ ++ [(c, true)]) (l₂ := P₁) (l₃ := [])
                      (by simp [U_rot, List.append_assoc]) hd (by simp [posC2, d]; omega)
                  have hu2 : U[k₀.1]'k₀.2 = P₁[d]'hd :=
                    getElem_append_mid' k₀.2 (l₁ := []) (l₂ := P₁) (l₃ := (a, b) :: P₂ ++ Q₁ ++ (a, !b) :: Q₂)
                      (by simp [U, List.append_assoc]) hd (by simp [k₀])
                  exact hu1.trans hu2.symm
                · have ha1 : arcs_rot[k.1]'(hU_rot_len.symm ▸ k.2) = (As₁[d]'(by omega)).map φ := by
                    have h := getElem_append_mid' (L := arcs_rot)
                      (l₁ := As₄' ++ [D.C₂_arc] ++ As₃' ++ As₂' ++ [D.C₁_arc]) (l₂ := As₁') (l₃ := [])
                      (by rw [hU_rot_len]; exact k.2) (by simp [arcs_rot, List.append_assoc])
                      (by simp [As₁', hL1]; exact hd) (by simp [As₄', As₃', As₂', hL4, hL3, hL2, posC2, d]; omega)
                    simpa [As₁'] using h
                  have ha2 : D.C₁.arcs[k₀.1]'(D.C₁.harcs_len.symm ▸ k₀.2) = (As₁[d]'(by omega)).map D.emb₁ := by
                    have h := getElem_append_mid' (L := C.arcs) (l₁ := []) (l₂ := As₁)
                      (l₃ := [A₁] ++ As₂ ++ As₃ ++ [A₂] ++ As₄) (d := d) (by rw [C.harcs_len]; exact k₀.2)
                      (by rw [harcs_eq]; simp [List.append_assoc]) (by omega) (by simp [k₀])
                    simp only [D.harcs₁, List.getElem_map, h]
                  rw [ha1, ha2, List.map_map]
        have hlab' : (U_rot[i.1]'i.2).1 = (U_rot[j.1]'j.2).1 := hlab
        by_cases hiC : i.1 = posC1 ∨ i.1 = posC2
        · rcases hiC with hi1 | hi2
          · have hUi : U_rot[i.1]'i.2 = (c, false) := (getElem_eq_of_eq i.2 hposC1_lt hi1).trans hposC1
            have hj2 : j.1 = posC2 := by
              by_contra hne
              have hj1 : j.1 ≠ posC1 := by have : i.1 < j.1 := hlt; omega
              obtain ⟨k₀, hUk, _, hnc⟩ := hmap_old j hj1 hne
              rw [hUi, hUk] at hlab'; exact hnc hlab'.symm
            have hUj : U_rot[j.1]'j.2 = (c, true) := (getElem_eq_of_eq j.2 hposC2_lt hj2).trans hposC2
            have hAi : arcs_rot[i.1]'(hU_rot_len.symm ▸ i.2) = D.C₂_arc := (getElem_eq_of_eq _ _ hi1).trans hA_C1
            have hAj : arcs_rot[j.1]'(hU_rot_len.symm ▸ j.2) = D.C₁_arc := (getElem_eq_of_eq _ _ hj2).trans hA_C2
            change ((U_rot[i.1]'i.2).2 = (U_rot[j.1]'j.2).2 → _) ∧ ((U_rot[i.1]'i.2).2 ≠ (U_rot[j.1]'j.2).2 → _)
            rw [hUi, hUj, hAi, hAj]
            refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
            rw [D.hC₂_eq, List.map_reverse, List.map_map, List.reverse_reverse]
            have hid : ((fun z => D.M'.t0 (D.M'.t2 z)) ∘ (fun z => D.M'.t0 (D.M'.t2 z))) = id := funext fun z => by
              simp only [Function.comp_apply, id_eq]; rw [D.hM'.t0_t2, D.hM'.t0_t0, D.hM'.t2_t2]
            rw [hid, List.map_id]
          · exfalso
            have hj1 : j.1 ≠ posC1 := by have : i.1 < j.1 := hlt; omega
            have hj2 : j.1 ≠ posC2 := by have : i.1 < j.1 := hlt; omega
            obtain ⟨k₀, hUk, _, hnc⟩ := hmap_old j hj1 hj2
            have hUi : U_rot[i.1]'i.2 = (c, true) := (getElem_eq_of_eq i.2 hposC2_lt hi2).trans hposC2
            rw [hUi, hUk] at hlab'; exact hnc hlab'.symm
        · push_neg at hiC
          obtain ⟨i₀, hUi, hAi, hni⟩ := hmap_old i hiC.1 hiC.2
          have hj1 : j.1 ≠ posC1 := fun h => hni (by rw [← hUi, hlab', (getElem_eq_of_eq j.2 hposC1_lt h).trans hposC1])
          have hj2 : j.1 ≠ posC2 := fun h => hni (by rw [← hUi, hlab', (getElem_eq_of_eq j.2 hposC2_lt h).trans hposC2])
          obtain ⟨j₀, hUj, hAj, _⟩ := hmap_old j hj1 hj2
          have hne₀ : i₀ ≠ j₀ := by
            intro heq; subst heq
            have heqA : arcs_rot[i.1]'(hU_rot_len.symm ▸ i.2) = arcs_rot[j.1]'(hU_rot_len.symm ▸ j.2) := hAi.trans hAj.symm
            have hneA : arcs_rot[i.1]'(hU_rot_len.symm ▸ i.2) ≠ [] := by
              rw [hAi]; exact mt List.map_eq_nil_iff.mp (D.C₁.harcs_ne _ (List.getElem_mem _))
            have hposA : 0 < (arcs_rot[i.1]'(hU_rot_len.symm ▸ i.2)).length := List.length_pos_of_ne_nil hneA
            exact arcs_disj_of_flatten_nodup arcs_rot (hfl_rot.symm ▸ hcycle_nd')
              ⟨i.1, hU_rot_len.symm ▸ i.2⟩ ⟨j.1, hU_rot_len.symm ▸ j.2⟩ hlt
              ((arcs_rot[i.1]'(hU_rot_len.symm ▸ i.2))[0]'hposA) (List.getElem_mem hposA)
              (by rw [← heqA]; exact List.getElem_mem hposA)
          have hlab0 : (U[i₀.1]'i₀.2).1 = (U[j₀.1]'j₀.2).1 := by rw [← hUi, ← hUj]; exact hlab'
          have hp := D.C₁.pair_arcs_eq hne₀ hlab0
          change ((U_rot[i.1]'i.2).2 = (U_rot[j.1]'j.2).2 → _) ∧ ((U_rot[i.1]'i.2).2 ≠ (U_rot[j.1]'j.2).2 → _)
          rw [hUi, hUj, hAi, hAj]
          refine ⟨fun hs => ?_, fun hs => ?_⟩
          · rw [hp.1 hs, List.map_map, List.map_map]; congr 1; funext u; exact (D.ht2_emb' u).symm
          · rw [hp.2 hs, List.map_reverse, List.map_map, List.map_map]; congr 1
            congr 1; funext u; simp only [Function.comp_apply, D.ht2_emb', D.ht0_emb'] }
  -- Rotate `P₁` from the back of `U_rot` to the front!
  let s := (Q₂ ++ (c, false) :: Q₁ ++ P₂ ++ [(c, true)]).length
  have hrot_eq : U_rot.rotate s = P₁ ++ Q₂ ++ (c, false) :: Q₁ ++ P₂ ++ [(c, true)] := by
    have h1 : U_rot = (Q₂ ++ (c, false) :: Q₁ ++ P₂ ++ [(c, true)]) ++ P₁ := by simp [U_rot, List.append_assoc]
    rw [h1, List.rotate_append_length_eq]; simp [List.append_assoc]
  exact ⟨D.M', D.hM', D.heuler, D.hori, D.hminor, ⟨hrot_eq ▸ C_rot.rot s⟩⟩

/-- Realize `WStepNoZip.cutPasteSame` on a `CutData M U`. -/
theorem CutData.cutPasteSame {M : Map} {P₁ P₂ Q₁ Q₂ : List PLetter} {a c : ℕ} {b : Bool}
    (C : CutData M (P₁ ++ (a, b) :: P₂ ++ Q₁ ++ (a, b) :: Q₂))
    (ha : countLab (P₁ ++ P₂ ++ Q₁ ++ Q₂) a = 0)
    (hc : countLab (P₁ ++ (a, b) :: P₂ ++ Q₁ ++ (a, b) :: Q₂) c = 0) :
    ∃ M' : Map, M'.IsClosed ∧ M'.eulerChar = M.eulerChar ∧ (M'.IsOrientable ↔ M.IsOrientable) ∧
      (graphOfMap M).HasMinor (graphOfMap M') ∧
      Nonempty (CutData M' (P₁ ++ wInv Q₁ ++ (c, true) :: wInv Q₂ ++ P₂ ++ [(c, true)])) := by
  classical
  let U := P₁ ++ (a, b) :: P₂ ++ Q₁ ++ (a, b) :: Q₂
  have hU_ne : U ≠ [] := by simp [U]
  obtain ⟨As₁, As₂, As₃, As₄, A₁, A₂, harcs_eq, hL1, hL2, hL3, hL4⟩ := split_arcs_six C.arcs C.harcs_len
  let B₁ := (As₁ ++ [A₁] ++ As₂).flatten
  let B₂ := (As₃ ++ [A₂] ++ As₄).flatten
  have hbc : C.bCycle = B₁ ++ B₂ := by
    show C.arcs.flatten = _; rw [harcs_eq]; simp [B₁, B₂, List.append_assoc]
  have hA₁_ne : A₁ ≠ [] := C.harcs_ne A₁ (by rw [harcs_eq]; simp)
  have hA₂_ne : A₂ ≠ [] := C.harcs_ne A₂ (by rw [harcs_eq]; simp)
  have hB₁_ne : B₁ ≠ [] := by
    intro h; simp only [B₁, List.flatten_append, List.flatten_singleton, List.append_eq_nil_iff] at h
    exact hA₁_ne h.1.2
  have hB₂_ne : B₂ ≠ [] := by
    intro h; simp only [B₂, List.flatten_append, List.flatten_singleton, List.append_eq_nil_iff] at h
    exact hA₂_ne h.1.2
  obtain ⟨D⟩ := buildChordSplit C hU_ne hbc hB₁_ne hB₂_ne
  let iA₁ : Fin U.length := ⟨P₁.length, by simp [U]⟩
  let iA₂ : Fin U.length := ⟨P₁.length + 1 + P₂.length + Q₁.length, by simp [U]; omega⟩
  have hUi1 : U[iA₁.1]'iA₁.2 = (a, b) := by
    simp [U, iA₁, List.append_assoc]
  have hUi2 : U[iA₂.1]'iA₂.2 = (a, b) := by
    have hrew : U = (P₁ ++ (a, b) :: P₂ ++ Q₁) ++ (a, b) :: Q₂ := by simp [U, List.append_assoc]
    have hidx : iA₂.1 = (P₁ ++ (a, b) :: P₂ ++ Q₁).length := by simp [iA₂]; omega
    have hlt2 : iA₂.1 < ((P₁ ++ (a, b) :: P₂ ++ Q₁) ++ (a, b) :: Q₂).length := by simp [iA₂]; omega
    have hg : U[iA₂.1]'iA₂.2 = ((P₁ ++ (a, b) :: P₂ ++ Q₁) ++ (a, b) :: Q₂)[iA₂.1]'hlt2 := by
      congr 1
    rw [hg, getElem_eq_of_eq hlt2 (by simp) hidx]
    simp
  have hA1_get : C.arcs[iA₁.1]'(C.harcs_len.symm ▸ iA₁.2) = A₁ := by
    have hrew : C.arcs = As₁ ++ A₁ :: (As₂ ++ As₃ ++ [A₂] ++ As₄) := by rw [harcs_eq]; simp [List.append_assoc]
    simp only [hrew, iA₁, ← hL1, List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]
  have hA2_get : C.arcs[iA₂.1]'(C.harcs_len.symm ▸ iA₂.2) = A₂ := by
    have hrew : C.arcs = (As₁ ++ [A₁] ++ As₂ ++ As₃) ++ A₂ :: As₄ := by rw [harcs_eq]; simp [List.append_assoc]
    have hidx : iA₂.1 = (As₁ ++ [A₁] ++ As₂ ++ As₃).length := by simp [iA₂, hL1, hL2, hL3]; omega
    simp only [hrew, hidx, List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]
  have hA₂₁_eq : A₂.map D.emb₁ = (A₁.map D.emb₁).map D.M₁.t2 := by
    have hp := D.C₁.hpair iA₁ iA₂ (show iA₁ < iA₂ by simp [Fin.lt_def, iA₁, iA₂]; omega) (by rw [hUi1, hUi2])
    have h := hp.1 (by rw [hUi1, hUi2])
    have h1 : D.C₁.arcs[iA₁.1]'(D.C₁.harcs_len.symm ▸ iA₁.2) = A₁.map D.emb₁ := by
      simp only [D.harcs₁, List.getElem_map, hA1_get]
    have h2 : D.C₁.arcs[iA₂.1]'(D.C₁.harcs_len.symm ▸ iA₂.2) = A₂.map D.emb₁ := by
      simp only [D.harcs₁, List.getElem_map, hA2_get]
    rwa [h1, h2] at h
  let φ : Fin M.F → Fin D.M'.F := D.emb' ∘ D.emb₁
  have hφ_inj : Function.Injective φ := fun x y h =>
    D.hemb₁_inj (Fin.ext (by have := congrArg Fin.val h; simpa [φ, D.hemb'_val] using this))
  let revArc : List (Fin D.M'.F) → List (Fin D.M'.F) := fun A => (A.map D.M'.t0).reverse
  let As₁' := As₁.map (List.map φ)
  let As₂' := As₂.map (List.map φ)
  let As₃' := As₃.map (List.map φ)
  let As₄' := As₄.map (List.map φ)
  let A₁' := A₁.map φ
  let A₂' := A₂.map φ
  have hA₂'_eq : A₂' = A₁'.map D.M'.t2 := by
    have h1 : A₂' = (A₂.map D.emb₁).map D.emb' := by simp [A₂', φ, List.map_map]
    rw [h1, hA₂₁_eq, List.map_map]; simp only [A₁', φ, List.map_map]
    apply List.map_congr_left; intro u _; simp only [Function.comp_apply, D.ht2_emb']
  have hC₂_rev : revArc D.C₂_arc = D.C₁_arc.map D.M'.t2 := by
    dsimp only [revArc]
    rw [D.hC₂_eq, List.map_reverse, List.map_map, List.reverse_reverse]
    apply List.map_congr_left; intro z _; simp [D.hM'.t0_t0]
  -- Define `D_del` and `K'`.
  let D_del : Fin D.M'.F → Bool := fun z => decide (∃ u ∈ A₁, D.M'.SameEdge (φ u) z)
  let K' : Fin D.M'.F → Bool := fun z => D.K_plus z && !D_del z
  have hDt0 : ∀ z, D_del (D.M'.t0 z) = D_del z := fun z => by
    simp only [D_del]; congr 1; apply propext
    exact ⟨fun ⟨u, hu, hse⟩ => ⟨u, hu, hse.trans (D.M'.sameEdge_t0 z).symm⟩,
           fun ⟨u, hu, hse⟩ => ⟨u, hu, hse.trans (D.M'.sameEdge_t0 z)⟩⟩
  have hDt2 : ∀ z, D_del (D.M'.t2 z) = D_del z := fun z => by
    simp only [D_del]; congr 1; apply propext
    exact ⟨fun ⟨u, hu, hse⟩ => ⟨u, hu, hse.trans (D.M'.sameEdge_t2 z).symm⟩,
           fun ⟨u, hu, hse⟩ => ⟨u, hu, hse.trans (D.M'.sameEdge_t2 z)⟩⟩
  have hK't0 : ∀ z, K' (D.M'.t0 z) = K' z := fun z => by simp [K', D.hKpt0, hDt0]
  have hK't2 : ∀ z, K' (D.M'.t2 z) = K' z := fun z => by simp [K', D.hKpt2, hDt2]
  let R₁ := As₂'.flatten ++ D.C₁_arc ++ As₁'.flatten
  let R₂_orig := As₄'.flatten ++ D.C₂_arc ++ As₃'.flatten
  let R₂ := (R₂_orig.map D.M'.t0).reverse
  let As₃_rev := (As₃'.map revArc).reverse
  let As₄_rev := (As₄'.map revArc).reverse
  let arcs_rot := As₃_rev ++ [D.C₁_arc.map D.M'.t2] ++ As₄_rev ++ As₂' ++ [D.C₁_arc] ++ As₁'
  let U_rot := wInv Q₁ ++ (c, true) :: wInv Q₂ ++ P₂ ++ [(c, true)] ++ P₁
  have hfl_map : ∀ L : List (List (Fin M.F)), (L.map (List.map φ)).flatten = L.flatten.map φ :=
    flatten_map_map φ
  have hR₂_eq : R₂ = As₃_rev.flatten ++ D.C₁_arc.map D.M'.t2 ++ As₄_rev.flatten := by
    dsimp only [R₂, R₂_orig, As₃_rev, As₄_rev]
    rw [flatten_rev_arcs', flatten_rev_arcs', ← hC₂_rev]
    simp [revArc, List.map_append, List.reverse_append, List.append_assoc]
  have hfl_rot : arcs_rot.flatten = R₂ ++ R₁ := by
    rw [hR₂_eq]; simp [arcs_rot, R₁, List.append_assoc]
  have hB₁'_eq : B₁.map φ = As₁'.flatten ++ A₁' ++ As₂'.flatten := by
    change (As₁ ++ [A₁] ++ As₂).flatten.map φ = As₁'.flatten ++ A₁' ++ As₂'.flatten
    rw [List.flatten_append, List.flatten_append, List.flatten_singleton,
      List.map_append, List.map_append, hfl_map, hfl_map]
  have hB₂'_eq : B₂.map φ = As₃'.flatten ++ A₂' ++ As₄'.flatten := by
    change (As₃ ++ [A₂] ++ As₄).flatten.map φ = As₃'.flatten ++ A₂' ++ As₄'.flatten
    rw [List.flatten_append, List.flatten_append, List.flatten_singleton,
      List.map_append, List.map_append, hfl_map, hfl_map]
  have hcyc1_rot : (B₁.map φ ++ D.C₁_arc).rotate As₁'.flatten.length = A₁' ++ R₁ := by
    rw [hB₁'_eq]
    simpa [R₁, List.append_assoc] using List.rotate_append_length_eq As₁'.flatten (A₁' ++ As₂'.flatten ++ D.C₁_arc)
  have hcyc2_rot : (B₂.map φ ++ D.C₂_arc).rotate As₃'.flatten.length = A₂' ++ R₂_orig := by
    rw [hB₂'_eq]
    simpa [R₂_orig, List.append_assoc] using List.rotate_append_length_eq As₃'.flatten (A₂' ++ As₄'.flatten ++ D.C₂_arc)
  have hcyc2_rev_rot : (((B₂.map φ ++ D.C₂_arc).rotate As₃'.flatten.length).map D.M'.t0).reverse.rotate R₂.length =
      (A₁'.map (fun z => D.M'.t0 (D.M'.t2 z))).reverse ++ R₂ := by
    rw [hcyc2_rot, List.map_append, List.reverse_append]
    have heq : (A₂'.map D.M'.t0).reverse = (A₁'.map (fun z => D.M'.t0 (D.M'.t2 z))).reverse := by
      rw [hA₂'_eq, List.map_map]; rfl
    rw [heq]
    exact List.rotate_append_length_eq R₂ (A₁'.map (fun z => D.M'.t0 (D.M'.t2 z))).reverse
  -- Same `D_del = false` checks as in `cutPasteOpp`!
  have hbc₁_eq : D.C₁.bCycle = (As₁.flatten ++ A₁ ++ As₂.flatten ++ As₃.flatten ++ A₂ ++ As₄.flatten).map D.emb₁ := by
    have hfl : D.C₁.arcs.flatten = C.bCycle.map D.emb₁ := by
      rw [D.harcs₁]; exact flatten_map_map D.emb₁ C.arcs
    rw [CutData.bCycle, hfl, hbc]; simp [B₁, B₂, List.append_assoc]
  have hsameEdge_A1_in : ∀ u ∈ A₁, ∀ v ∈ As₁.flatten ++ As₂.flatten ++ As₃.flatten ++ As₄.flatten,
      ¬ D.M₁.SameEdge (D.emb₁ u) (D.emb₁ v) := by
    intro u hu v hv hse
    have hu_mem : D.emb₁ u ∈ D.C₁.bCycle := by
      rw [hbc₁_eq]; exact List.mem_map.mpr ⟨u, by simp [hu], rfl⟩
    have hv_mem : D.emb₁ v ∈ D.C₁.bCycle := by
      rw [hbc₁_eq]; refine List.mem_map.mpr ⟨v, ?_, rfl⟩
      simp only [List.mem_append] at hv ⊢
      rcases hv with ((h | h) | h) | h
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inr h
    have hnd₁ : (As₁.flatten ++ A₁ ++ As₂.flatten ++ As₃.flatten ++ A₂ ++ As₄.flatten).Nodup := by
      have h := C.hcycle_nd
      rw [show C.arcs.flatten = As₁.flatten ++ A₁ ++ As₂.flatten ++ As₃.flatten ++ A₂ ++ As₄.flatten by
        rw [harcs_eq]; simp [List.flatten_append, List.append_assoc]] at h
      exact h
    have hv_notA1 : v ∉ A₁ := by
      intro hv1; simp only [List.mem_append] at hv
      have h1 := List.nodup_append.mp hnd₁; have h2 := List.nodup_append.mp h1.1
      have h3 := List.nodup_append.mp h2.1; have h4 := List.nodup_append.mp h3.1
      have h5 := List.nodup_append.mp h4.1
      rcases hv with ((h | h) | h) | h
      · exact h5.2.2 v h v hv1 rfl
      · exact h4.2.2 v (List.mem_append_right _ hv1) v h rfl
      · exact h3.2.2 v (List.mem_append_left _ (List.mem_append_right _ hv1)) v h rfl
      · exact h1.2.2 v (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hv1)))) v h rfl
    have hv_notA2 : v ∉ A₂ := by
      intro hv2; simp only [List.mem_append] at hv
      have h1 := List.nodup_append.mp hnd₁; have h2 := List.nodup_append.mp h1.1
      rcases hv with ((h | h) | h) | h
      · exact h2.2.2 v (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h))) v hv2 rfl
      · exact h2.2.2 v (List.mem_append_left _ (List.mem_append_right _ h)) v hv2 rfl
      · exact h2.2.2 v (List.mem_append_right _ h) v hv2 rfl
      · exact h1.2.2 v (List.mem_append_right _ hv2) v h rfl
    rcases (D.M₁.sameEdge_iff D.C₁.hM).mp hse with h | h | h | h
    · exact hv_notA1 (D.hemb₁_inj h ▸ hu)
    · rcases D.C₁.hcycle_cover _ (D.C₁.hcycle_K _ hu_mem) with ⟨_, hno⟩ | ⟨hno, _⟩
      · exact hno (h ▸ hv_mem)
      · exact hno hu_mem
    · have hm2 : D.M₁.t2 (D.emb₁ u) ∈ A₂.map D.emb₁ := by
        rw [hA₂₁_eq, List.mem_map]; exact ⟨D.emb₁ u, List.mem_map.mpr ⟨u, hu, rfl⟩, rfl⟩
      rw [← h] at hm2; obtain ⟨w, hw, hweq⟩ := List.mem_map.mp hm2
      exact hv_notA2 (D.hemb₁_inj hweq ▸ hw)
    · have hm2 : D.M₁.t2 (D.emb₁ u) ∈ D.C₁.bCycle := by
        have h1 : D.M₁.t2 (D.emb₁ u) ∈ A₂.map D.emb₁ := by
          rw [hA₂₁_eq, List.mem_map]; exact ⟨D.emb₁ u, List.mem_map.mpr ⟨u, hu, rfl⟩, rfl⟩
        obtain ⟨w, hw, hweq⟩ := List.mem_map.mp h1
        rw [hbc₁_eq]; exact List.mem_map.mpr ⟨w, by simp [hw], hweq⟩
      rcases D.C₁.hcycle_cover _ (D.C₁.hcycle_K _ hm2) with ⟨_, hno⟩ | ⟨hno, _⟩
      · exact hno (h ▸ hv_mem)
      · exact hno hm2
  have hnotD_new : ∀ z : Fin D.M'.F, D.M₁.F ≤ z.1 → D_del z = false := by
    intro z hz
    simp only [D_del, decide_eq_false_iff_not]; rintro ⟨u, _, hse⟩
    rcases (D.M'.sameEdge_iff D.hM').mp hse with h | h | h | h
    · have := congrArg Fin.val h; rw [show (φ u).1 = (D.emb₁ u).1 from D.hemb'_val _] at this; have := (D.emb₁ u).2; omega
    · rw [show D.M'.t0 (φ u) = D.emb' (D.M₁.t0 (D.emb₁ u)) from D.ht0_emb' _] at h
      have := congrArg Fin.val h; rw [D.hemb'_val] at this; have := (D.M₁.t0 (D.emb₁ u)).2; omega
    · rw [show D.M'.t2 (φ u) = D.emb' (D.M₁.t2 (D.emb₁ u)) from D.ht2_emb' _] at h
      have := congrArg Fin.val h; rw [D.hemb'_val] at this; have := (D.M₁.t2 (D.emb₁ u)).2; omega
    · rw [show D.M'.t2 (φ u) = D.emb' (D.M₁.t2 (D.emb₁ u)) from D.ht2_emb' _, D.ht0_emb'] at h
      have := congrArg Fin.val h; rw [D.hemb'_val] at this; have := (D.M₁.t0 (D.M₁.t2 (D.emb₁ u))).2; omega
  have hnotD_old : ∀ v ∈ As₁.flatten ++ As₂.flatten ++ As₃.flatten ++ As₄.flatten, D_del (φ v) = false := by
    intro v hv
    simp only [D_del, decide_eq_false_iff_not]; rintro ⟨u, hu, hse⟩
    apply hsameEdge_A1_in u hu v hv
    rcases (D.M'.sameEdge_iff D.hM').mp hse with h | h | h | h
    · exact (Fin.ext (by have := congrArg Fin.val h; simpa [φ, D.hemb'_val] using this)) ▸ D.M₁.sameEdge_refl _
    · rw [show D.M'.t0 (φ u) = D.emb' (D.M₁.t0 (D.emb₁ u)) from D.ht0_emb' _] at h
      exact (Fin.ext (by have := congrArg Fin.val h; simpa [φ, D.hemb'_val] using this)) ▸ D.M₁.sameEdge_t0 _
    · rw [show D.M'.t2 (φ u) = D.emb' (D.M₁.t2 (D.emb₁ u)) from D.ht2_emb' _] at h
      exact (Fin.ext (by have := congrArg Fin.val h; simpa [φ, D.hemb'_val] using this)) ▸ D.M₁.sameEdge_t2 _
    · rw [show D.M'.t2 (φ u) = D.emb' (D.M₁.t2 (D.emb₁ u)) from D.ht2_emb' _, D.ht0_emb'] at h
      exact (Fin.ext (by have := congrArg Fin.val h; simpa [φ, D.hemb'_val] using this)) ▸
        (D.M₁.sameEdge_t2 _).trans (D.M₁.sameEdge_t0 _)
  have hR₁_nD : ∀ z ∈ R₁, D_del z = false := by
    intro z hz
    simp only [R₁, As₁', As₂', hfl_map, List.mem_append, List.mem_map] at hz
    rcases hz with (⟨v, hv, rfl⟩ | hC) | ⟨v, hv, rfl⟩
    · exact hnotD_old v (by simp [hv])
    · exact hnotD_new z (D.hC₁_new z hC)
    · exact hnotD_old v (by simp [hv])
  have hR₂_orig_nD : ∀ z ∈ R₂_orig, D_del z = false := by
    intro z hz
    simp only [R₂_orig, As₃', As₄', hfl_map, List.mem_append, List.mem_map] at hz
    rcases hz with (⟨v, hv, rfl⟩ | hC) | ⟨v, hv, rfl⟩
    · exact hnotD_old v (by simp [hv])
    · exact hnotD_new z (D.hC₂_new z hC)
    · exact hnotD_old v (by simp [hv])
  have hR₂_nD : ∀ z ∈ R₂, D_del z = false := by
    intro z hz
    simp only [R₂, List.mem_reverse, List.mem_map] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    rw [hDt0]; exact hR₂_orig_nD w hw
  have hA₁'_K : ∀ z ∈ A₁', D.K_plus z = true := fun z hz => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz
    exact D.hcyc1_K _ (List.mem_append_left _ (List.mem_map.mpr ⟨u, by simp [B₁, hu], rfl⟩))
  have hR₁_K : ∀ z ∈ R₁, D.K_plus z = true := fun z hz => by
    have hm : z ∈ (B₁.map φ ++ D.C₁_arc).rotate As₁'.flatten.length := by
      rw [hcyc1_rot]; exact List.mem_append_right _ hz
    exact D.hcyc1_K z (List.mem_rotate.mp hm)
  have hR₂_orig_K : ∀ z ∈ R₂_orig, D.K_plus z = true := fun z hz => by
    have hm : z ∈ (B₂.map φ ++ D.C₂_arc).rotate As₃'.flatten.length := by
      rw [hcyc2_rot]; exact List.mem_append_right _ hz
    exact D.hcyc2_K z (List.mem_rotate.mp hm)
  have hR₂_K : ∀ z ∈ R₂, D.K_plus z = true := fun z hz => by
    simp only [R₂, List.mem_reverse, List.mem_map] at hz
    obtain ⟨w, hw, rfl⟩ := hz; rw [D.hKpt0]; exact hR₂_orig_K w hw
  have hA₁'_D : ∀ z ∈ A₁', D_del z = true := fun z hz => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz
    simp only [D_del, decide_eq_true_eq]; exact ⟨u, hu, D.M'.sameEdge_refl _⟩
  have hR₁_ne : R₁ ≠ [] := by
    intro h; simp only [R₁, List.append_eq_nil_iff] at h
    have := congrArg List.length h.1.2; rw [D.hC₁_len] at this; simp at this
  have hR₂_ne : R₂ ≠ [] := by
    intro h; have h1 := List.map_eq_nil_iff.mp (List.reverse_eq_nil_iff.mp h)
    simp only [R₂_orig, List.append_eq_nil_iff] at h1
    have := congrArg List.length h1.1.2; rw [D.hC₂_eq] at this; simp [D.hC₁_len] at this
  -- Splice `walkOut` via `splice_cycle_opp` on Cycle 1 and Reversed Cycle 2!
  have hstep1_rot : ∀ i : Fin (A₁' ++ R₁).length,
      (walkOut D.M' D.hM' D.K_plus D.hKpt2 ⟨D.M'.t0 ((A₁' ++ R₁)[i.1]'i.2), by
        rw [D.hKpt0]; rcases List.mem_append.mp (List.getElem_mem i.2) with h | h
        · exact hA₁'_K _ h
        · exact hR₁_K _ h⟩).1 =
      (A₁' ++ R₁)[(i.1 + 1) % (A₁' ++ R₁).length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)) := by
    intro i
    have h := walkOut_cycle_rotate D.hM' D.K_plus D.hKpt0 D.hKpt2 (B₁.map φ ++ D.C₁_arc)
      D.hcyc1_K D.hcyc1_step As₁'.flatten.length ⟨i.1, by rw [hcyc1_rot]; exact i.2⟩
    simpa only [hcyc1_rot] using h
  have hstep2_rev_rot : ∀ i : Fin ((A₁'.map (fun z => D.M'.t0 (D.M'.t2 z))).reverse ++ R₂).length,
      (walkOut D.M' D.hM' D.K_plus D.hKpt2 ⟨D.M'.t0 (((A₁'.map (fun z => D.M'.t0 (D.M'.t2 z))).reverse ++ R₂)[i.1]'i.2), by
        rw [D.hKpt0]; rcases List.mem_append.mp (List.getElem_mem i.2) with h | h
        · rw [List.mem_reverse, List.mem_map] at h; obtain ⟨u, hu, heq⟩ := h
          rw [← heq, D.hKpt0, D.hKpt2]; exact hA₁'_K u hu
        · exact hR₂_K _ h⟩).1 =
      ((A₁'.map (fun z => D.M'.t0 (D.M'.t2 z))).reverse ++ R₂)[(i.1 + 1) % _]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)) := by
    intro i
    let L2 := (B₂.map φ ++ D.C₂_arc).rotate As₃'.flatten.length
    have hL2_K : ∀ z ∈ L2, D.K_plus z = true := fun z hz => D.hcyc2_K z (List.mem_rotate.mp hz)
    have hL2_step := walkOut_cycle_rotate D.hM' D.K_plus D.hKpt0 D.hKpt2 (B₂.map φ ++ D.C₂_arc)
      D.hcyc2_K D.hcyc2_step As₃'.flatten.length
    have hL2_rev_K : ∀ z ∈ (L2.map D.M'.t0).reverse, D.K_plus z = true := fun z hz => by
      rw [List.mem_reverse, List.mem_map] at hz; obtain ⟨u, hu, heq⟩ := hz
      rw [← heq, D.hKpt0]; exact hL2_K u hu
    have hL2_rev_step := walkOut_cycle_rev D.hM' D.K_plus D.hKpt0 D.hKpt2 L2 hL2_K hL2_step
    have h := walkOut_cycle_rotate D.hM' D.K_plus D.hKpt0 D.hKpt2 (L2.map D.M'.t0).reverse
      hL2_rev_K hL2_rev_step R₂.length ⟨i.1, by rw [show (L2.map D.M'.t0).reverse.rotate R₂.length = _ from hcyc2_rev_rot]; exact i.2⟩
    simpa only [L2, hcyc2_rev_rot] using h
  have hstep_R21 := splice_cycle_opp D.hM' D.K_plus D_del D.hKpt0 D.hKpt2 hDt0 hDt2
    A₁' R₁ R₂ (mt List.map_eq_nil_iff.mp hA₁_ne) hR₁_ne hR₂_ne hA₁'_K hR₁_K hR₂_K
    hA₁'_D hR₁_nD hR₂_nD hstep1_rot hstep2_rev_rot
  -- `hS'_closed`, `hcycle_cover'`, `hcycle_nd'`, `hS'_chi`!
  have hS'_closed : (D.M'.slit D.hM' K' hK't0 hK't2).IsClosed := by
    apply cutPaste_slit_isClosed C hbc D hA₁_ne (fun x hx => by simp [B₁, hx]) _ K' hK't0 hK't2 (fun _ => rfl)
    have hpos : 0 < A₁.length := List.length_pos_of_ne_nil hA₁_ne
    refine ⟨A₁[0]'hpos, List.getElem_mem hpos, Or.inl ?_⟩
    have hm : D.M₁.t2 (D.emb₁ (A₁[0]'hpos)) ∈ A₂.map D.emb₁ := by
      rw [hA₂₁_eq, List.mem_map]; exact ⟨D.emb₁ (A₁[0]'hpos), List.mem_map.mpr ⟨_, List.getElem_mem hpos, rfl⟩, rfl⟩
    obtain ⟨w, hw, hweq⟩ := List.mem_map.mp hm
    rw [← hweq]; exact List.mem_map.mpr ⟨w, by simp [B₂, hw], rfl⟩
  have hcycle_K' : ∀ z ∈ R₂ ++ R₁, K' z = true := fun z hz => by
    rcases List.mem_append.mp hz with h | h
    · simp [K', hR₂_K z h, hR₂_nD z h]
    · simp [K', hR₁_K z h, hR₁_nD z h]
  -- Membership characterization of `R₂ ++ R₁` for `hcycle_cover'` and `hcycle_nd'`!
  have hR₂_mem_iff : ∀ z : Fin D.M'.F, z ∈ R₂ ↔ D.M'.t0 z ∈ R₂_orig := fun z => by
    simp only [R₂, List.mem_reverse, List.mem_map]
    exact ⟨fun ⟨w, hw, h⟩ => by rw [← h, D.hM'.t0_t0]; exact hw, fun h => ⟨D.M'.t0 z, h, D.hM'.t0_t0 z⟩⟩
  have hcycle_cover' : ∀ z : Fin D.M'.F, K' z = true →
      (z ∈ R₂ ++ R₁ ∧ D.M'.t0 z ∉ R₂ ++ R₁) ∨ (z ∉ R₂ ++ R₁ ∧ D.M'.t0 z ∈ R₂ ++ R₁) := by
    intro z hz
    have hKp : D.K_plus z = true := (Bool.and_eq_true _ _).mp hz |>.1
    have hnD : D_del z = false := by have h := (Bool.and_eq_true _ _).mp hz |>.2; simpa using h
    -- Note: `R₂_orig ++ R₁` covers every `K'`-flag once (each `{z, t0 z}` has one in `R₂_orig ++ R₁`),
    -- and replacing `R₂_orig` by `R₂ = (R₂_orig.map t0).reverse` swaps `z ↔ t0 z` on the `R₂_orig` edges,
    -- which STILL covers every `{z, t0 z}` once since `R₂_orig` and `R₁` are disjoint in `{z, t0 z}`!
    have hR12_cov : (z ∈ R₂_orig ++ R₁ ∧ D.M'.t0 z ∉ R₂_orig ++ R₁) ∨
        (z ∉ R₂_orig ++ R₁ ∧ D.M'.t0 z ∈ R₂_orig ++ R₁) := by
      by_cases hlt : z.1 < D.M₁.F
      · let u : Fin D.M₁.F := ⟨z.1, hlt⟩
        have hzu : z = D.emb' u := Fin.ext (by simp [u, D.hemb'_val])
        rw [hzu, D.hKp_emb'] at hKp
        have hnot_new : ∀ w : Fin D.M₁.F, D.emb' w ∉ D.C₁_arc ∧ D.emb' w ∉ D.C₂_arc := fun w =>
          ⟨fun h => by have := D.hC₁_new _ h; rw [D.hemb'_val] at this; exact absurd this (Nat.not_le.mpr w.2),
           fun h => by have := D.hC₂_new _ h; rw [D.hemb'_val] at this; exact absurd this (Nat.not_le.mpr w.2)⟩
        have hnot_A12 : ∀ w : Fin D.M₁.F, D_del (D.emb' w) = false → w ∉ A₁.map D.emb₁ ∧ w ∉ A₂.map D.emb₁ := by
          intro w hdw
          refine ⟨fun hw => ?_, fun hw => ?_⟩
          · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
            have hT : D_del (φ v) = true := hA₁'_D _ (List.mem_map.mpr ⟨v, hv, rfl⟩)
            change D_del (φ v) = false at hdw
            rw [hT] at hdw; cases hdw
          · rw [hA₂₁_eq, List.mem_map] at hw
            obtain ⟨w0, hw0, rfl⟩ := hw
            obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw0
            have hT : D_del (D.emb' (D.M₁.t2 (D.emb₁ v))) = true := by
              rw [← D.ht2_emb', hDt2]; exact hA₁'_D _ (List.mem_map.mpr ⟨v, hv, rfl⟩)
            rw [hT] at hdw; cases hdw
        have hmem_iff : ∀ w : Fin D.M₁.F, D_del (D.emb' w) = false →
            (D.emb' w ∈ R₂_orig ++ R₁ ↔ w ∈ D.C₁.bCycle) := by
          intro w hdw
          have h12 := hnot_A12 w hdw
          have hnn := hnot_new w
          have hemb'_inj : Function.Injective D.emb' := fun a b h =>
            Fin.ext (by have := congrArg Fin.val h; rwa [D.hemb'_val, D.hemb'_val] at this)
          simp only [R₂_orig, R₁, As₁', As₂', As₃', As₄', hfl_map, List.mem_append, hnn.1, hnn.2, or_false, false_or]
          rw [hbc₁_eq]
          simp only [List.mem_map, List.mem_append, φ, Function.comp_apply, hemb'_inj.eq_iff]
          constructor
          · rintro ((⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩) | (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩))
            · exact ⟨v, Or.inr hv, rfl⟩
            · exact ⟨v, Or.inl (Or.inl (Or.inr hv)), rfl⟩
            · exact ⟨v, Or.inl (Or.inl (Or.inl (Or.inr hv))), rfl⟩
            · exact ⟨v, Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hv)))), rfl⟩
          · rintro ⟨v, hv, rfl⟩
            rcases hv with ((((hv | hv) | hv) | hv) | hv) | hv
            · exact Or.inr (Or.inr ⟨v, hv, rfl⟩)
            · exact absurd (List.mem_map.mpr ⟨v, hv, rfl⟩) h12.1
            · exact Or.inr (Or.inl ⟨v, hv, rfl⟩)
            · exact Or.inl (Or.inr ⟨v, hv, rfl⟩)
            · exact absurd (List.mem_map.mpr ⟨v, hv, rfl⟩) h12.2
            · exact Or.inl (Or.inl ⟨v, hv, rfl⟩)
        rw [hzu, D.ht0_emb', hmem_iff u (hzu ▸ hnD), hmem_iff (D.M₁.t0 u) (by rw [← D.ht0_emb', ← hzu, hDt0]; exact hnD)]
        exact D.C₁.hcycle_cover u hKp
      · have hge : D.M₁.F ≤ z.1 := Nat.le_of_not_lt hlt
        have hnot_old : ∀ w : Fin D.M'.F, D.M₁.F ≤ w.1 →
            (w ∈ R₂_orig ++ R₁ ↔ w ∈ D.C₁_arc ++ D.C₂_arc) := by
          intro w hw
          have hno_φ : ∀ L : List (Fin M.F), w ∉ L.map φ := fun L hm => by
            obtain ⟨v, _, rfl⟩ := List.mem_map.mp hm
            have : (φ v).1 < D.M₁.F := by rw [show (φ v).1 = (D.emb₁ v).1 from D.hemb'_val _]; exact (D.emb₁ v).2
            omega
          simp only [R₂_orig, R₁, As₁', As₂', As₃', As₄', hfl_map, List.mem_append, hno_φ, false_or, or_false]
          exact or_comm
        have hge0 : D.M₁.F ≤ (D.M'.t0 z).1 := by
          by_contra hlt0; push_neg at hlt0
          have heq : D.M'.t0 z = D.emb' ⟨(D.M'.t0 z).1, hlt0⟩ := Fin.ext (by simp [D.hemb'_val])
          have hz2 : z = D.emb' (D.M₁.t0 ⟨(D.M'.t0 z).1, hlt0⟩) := by
            rw [← D.ht0_emb', ← heq, D.hM'.t0_t0]
          have : z.1 < D.M₁.F := by rw [hz2, D.hemb'_val]; exact (D.M₁.t0 _).2
          omega
        rw [hnot_old z hge, hnot_old (D.M'.t0 z) hge0]
        exact D.hC_cover z hge
    -- Now transfer `hR12_cov` to `R₂ ++ R₁` using `z ∈ R₂ ↔ t0 z ∈ R₂_orig`!
    have hdisj_orig : ∀ w, w ∈ R₂_orig → w ∉ R₁ := by
      intro w h2 h1
      simp only [R₂_orig, R₁, As₁', As₂', As₃', As₄', hfl_map, List.mem_append] at h1 h2
      have hnd_C : ∀ x ∈ D.C₂_arc, x ∉ D.C₁_arc := fun x hx h1 => D.hC₁₂_disj x h1 hx
      have hno_cross : ∀ (L : List (Fin M.F)) (x : Fin D.M'.F), x ∈ L.map φ → x ∉ D.C₁_arc ∧ x ∉ D.C₂_arc := by
        intro L x hx; obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
        have hlt : (φ v).1 < D.M₁.F := by rw [show (φ v).1 = (D.emb₁ v).1 from D.hemb'_val _]; exact (D.emb₁ v).2
        exact ⟨fun h => by have := D.hC₁_new _ h; omega, fun h => by have := D.hC₂_new _ h; omega⟩
      have hnd_all := C.hcycle_nd
      rw [show C.arcs.flatten = As₁.flatten ++ A₁ ++ As₂.flatten ++ As₃.flatten ++ A₂ ++ As₄.flatten by
        rw [harcs_eq]; simp [List.flatten_append, List.append_assoc]] at hnd_all
      have ha := List.nodup_append.mp hnd_all; have hb := List.nodup_append.mp ha.1
      have hc' := List.nodup_append.mp hb.1; have hd := List.nodup_append.mp hc'.1
      have he := List.nodup_append.mp hd.1
      rcases h2 with (h2 | h2) | h2
      · obtain ⟨v2, hv2, rfl⟩ := List.mem_map.mp h2
        rcases h1 with (h1 | h1) | h1
        · obtain ⟨v1, hv1, hv⟩ := List.mem_map.mp h1
          exact ha.2.2 v1 (by simp [hv1]) v2 hv2 (hφ_inj hv)
        · exact (hno_cross _ _ (List.mem_map.mpr ⟨v2, hv2, rfl⟩)).1 h1
        · obtain ⟨v1, hv1, hv⟩ := List.mem_map.mp h1
          exact ha.2.2 v1 (by simp [hv1]) v2 hv2 (hφ_inj hv)
      · rcases h1 with (h1 | h1) | h1
        · exact (hno_cross _ _ h1).2 h2
        · exact hnd_C w h2 h1
        · exact (hno_cross _ _ h1).2 h2
      · obtain ⟨v2, hv2, rfl⟩ := List.mem_map.mp h2
        rcases h1 with (h1 | h1) | h1
        · obtain ⟨v1, hv1, hv⟩ := List.mem_map.mp h1
          exact hc'.2.2 v1 (by simp [hv1]) v2 hv2 (hφ_inj hv)
        · exact (hno_cross _ _ (List.mem_map.mpr ⟨v2, hv2, rfl⟩)).1 h1
        · obtain ⟨v1, hv1, hv⟩ := List.mem_map.mp h1
          exact hc'.2.2 v1 (by simp [hv1]) v2 hv2 (hφ_inj hv)
    simp only [List.mem_append, hR₂_mem_iff, D.hM'.t0_t0] at hR12_cov ⊢
    rcases hR12_cov with ⟨h2 | h1, hno⟩ | ⟨hno, h2 | h1⟩
    · right; refine ⟨?_, Or.inl h2⟩
      rintro (ht2 | h1)
      · exact hno (Or.inl ht2)
      · exact hdisj_orig z h2 h1
    · left; refine ⟨Or.inr h1, ?_⟩
      rintro (h2 | ht1)
      · exact hdisj_orig z h2 h1
      · exact hno (Or.inr ht1)
    · left; refine ⟨Or.inl h2, ?_⟩
      rintro (hz2 | ht1)
      · exact hno (Or.inl hz2)
      · exact hdisj_orig (D.M'.t0 z) h2 ht1
    · right; refine ⟨?_, Or.inr h1⟩
      rintro (ht2 | hz1)
      · exact hdisj_orig (D.M'.t0 z) ht2 h1
      · exact hno (Or.inr hz1)
  have hcycle_nd' : (R₂ ++ R₁).Nodup := by
    have hnd_orig : (R₂_orig ++ R₁).Nodup := by
      have hnd_old : (As₄'.flatten ++ As₃'.flatten ++ As₂'.flatten ++ As₁'.flatten).Nodup := by
        have h : (As₄.flatten ++ As₃.flatten ++ As₂.flatten ++ As₁.flatten).Nodup := by
          have h1 : (As₁.flatten ++ A₁ ++ As₂.flatten ++ As₃.flatten ++ A₂ ++ As₄.flatten).Nodup := by
            have := C.hcycle_nd
            rw [show C.arcs.flatten = As₁.flatten ++ A₁ ++ As₂.flatten ++ As₃.flatten ++ A₂ ++ As₄.flatten by
              rw [harcs_eq]; simp [List.flatten_append, List.append_assoc]] at this
            exact this
          have ha := List.nodup_append.mp h1; have hb := List.nodup_append.mp ha.1
          have hc' := List.nodup_append.mp hb.1; have hd := List.nodup_append.mp hc'.1
          have he := List.nodup_append.mp hd.1
          rw [List.nodup_append, List.nodup_append, List.nodup_append]
          refine ⟨⟨⟨ha.2.1, hc'.2.1, fun x hx y hy hxy => ha.2.2 y (by simp [hy]) x hx hxy.symm⟩,
            hd.2.1, fun x hx y hy hxy => by
              rcases List.mem_append.mp hx with hx | hx
              · exact ha.2.2 y (by simp [hy]) x hx hxy.symm
              · exact hc'.2.2 y (by simp [hy]) x hx hxy.symm⟩,
            he.1, fun x hx y hy hxy => by
              rcases List.mem_append.mp hx with hx | hx
              · rcases List.mem_append.mp hx with hx | hx
                · exact ha.2.2 y (by simp [hy]) x hx hxy.symm
                · exact hc'.2.2 y (by simp [hy]) x hx hxy.symm
              · exact hd.2.2 y (by simp [hy]) x hx hxy.symm⟩
        simpa only [As₁', As₂', As₃', As₄', hfl_map, List.map_append] using h.map hφ_inj
      have hnd_C : (D.C₂_arc ++ D.C₁_arc).Nodup :=
        List.nodup_append.mpr ⟨D.hC₂_nd, D.hC₁_nd, fun x hx y hy hxy => D.hC₁₂_disj y hy (hxy ▸ hx)⟩
      have hperm : List.Perm (R₂_orig ++ R₁) ((As₄'.flatten ++ As₃'.flatten ++ As₂'.flatten ++ As₁'.flatten) ++ (D.C₂_arc ++ D.C₁_arc)) :=
        perm_six As₄'.flatten D.C₂_arc As₃'.flatten As₂'.flatten D.C₁_arc As₁'.flatten
      rw [hperm.nodup_iff, List.nodup_append]
      refine ⟨hnd_old, hnd_C, fun x hx y hy hxy => ?_⟩
      subst hxy
      have hlt : x.1 < D.M₁.F := by
        simp only [As₁', As₂', As₃', As₄', hfl_map, List.mem_append, List.mem_map] at hx
        rcases hx with ((⟨v, _, rfl⟩ | ⟨v, _, rfl⟩) | ⟨v, _, rfl⟩) | ⟨v, _, rfl⟩ <;>
          (rw [show (φ v).1 = (D.emb₁ v).1 from D.hemb'_val _]; exact (D.emb₁ v).2)
      have hge : D.M₁.F ≤ x.1 := by
        rcases List.mem_append.mp hy with h | h
        · exact D.hC₂_new x h
        · exact D.hC₁_new x h
      omega
    have hnd1 := (List.nodup_append.mp hnd_orig).2.1
    have hnd2_orig := (List.nodup_append.mp hnd_orig).1
    have hnd2 : R₂.Nodup := List.nodup_reverse.mpr (hnd2_orig.map D.hM'.t0_injective)
    rw [List.nodup_append]
    refine ⟨hnd2, hnd1, fun x hx y hy hxy => ?_⟩
    subst hxy
    have hx_orig : D.M'.t0 x ∈ R₂_orig := (hR₂_mem_iff x).mp hx
    have hKx : K' x = true := hcycle_K' x (List.mem_append_left _ hx)
    rcases hcycle_cover' x hKx with ⟨_, hno⟩ | ⟨hno, _⟩
    · -- Use `D.C₁.hcycle_cover` / `D.hC_cover`: `x ∈ R₁ ⊆ R₂_orig ++ R₁` and
      -- `t0 x ∈ R₂_orig ⊆ R₂_orig ++ R₁`.
      have hcov_x := hcycle_cover' x hKx
      -- Check: `x ∈ R₁` implies `x ∈ R₂_orig ++ R₁`, and `t0 x ∈ R₂_orig` implies `t0 x ∈ R₂_orig ++ R₁`!
      by_cases hlt : x.1 < D.M₁.F
      · let u : Fin D.M₁.F := ⟨x.1, hlt⟩
        have hxu : x = D.emb' u := Fin.ext (by simp [u, D.hemb'_val])
        have hnoC : D.emb' u ∉ D.C₁_arc ∧ D.emb' u ∉ D.C₂_arc :=
          ⟨fun h => by have := D.hC₁_new _ h; rw [D.hemb'_val] at this; exact absurd this (Nat.not_le.mpr u.2),
           fun h => by have := D.hC₂_new _ h; rw [D.hemb'_val] at this; exact absurd this (Nat.not_le.mpr u.2)⟩
        have hnoC0 : D.emb' (D.M₁.t0 u) ∉ D.C₂_arc := fun h => by
          have := D.hC₂_new _ h; rw [D.hemb'_val] at this; exact absurd this (Nat.not_le.mpr (D.M₁.t0 u).2)
        have hu1 : u ∈ D.C₁.bCycle := by
          rw [hxu] at hy
          simp only [R₁, As₁', As₂', hfl_map, List.mem_append, hnoC.1, or_false] at hy
          rcases hy with hm | hm
          · obtain ⟨v, hv, hve⟩ := List.mem_map.mp hm
            have : u = D.emb₁ v := Fin.ext (by have := congrArg Fin.val hve; simpa [φ, D.hemb'_val] using this.symm)
            rw [this, hbc₁_eq]; exact List.mem_map.mpr ⟨v, by simp [hv], rfl⟩
          · obtain ⟨v, hv, hve⟩ := List.mem_map.mp hm
            have : u = D.emb₁ v := Fin.ext (by have := congrArg Fin.val hve; simpa [φ, D.hemb'_val] using this.symm)
            rw [this, hbc₁_eq]; exact List.mem_map.mpr ⟨v, by simp [hv], rfl⟩
        have hu2 : D.M₁.t0 u ∈ D.C₁.bCycle := by
          rw [hxu, D.ht0_emb'] at hx_orig
          simp only [R₂_orig, As₃', As₄', hfl_map, List.mem_append, hnoC0, or_false] at hx_orig
          rcases hx_orig with hm | hm
          · obtain ⟨v, hv, hve⟩ := List.mem_map.mp hm
            have : D.M₁.t0 u = D.emb₁ v := Fin.ext (by have := congrArg Fin.val hve; simpa [φ, D.hemb'_val] using this.symm)
            rw [this, hbc₁_eq]; exact List.mem_map.mpr ⟨v, by simp [hv], rfl⟩
          · obtain ⟨v, hv, hve⟩ := List.mem_map.mp hm
            have : D.M₁.t0 u = D.emb₁ v := Fin.ext (by have := congrArg Fin.val hve; simpa [φ, D.hemb'_val] using this.symm)
            rw [this, hbc₁_eq]; exact List.mem_map.mpr ⟨v, by simp [hv], rfl⟩
        rcases D.C₁.hcycle_cover u (D.C₁.hcycle_K u hu1) with ⟨_, hno1⟩ | ⟨hno1, _⟩
        · exact hno1 hu2
        · exact hno1 hu1
      · have hge : D.M₁.F ≤ x.1 := Nat.le_of_not_lt hlt
        have hno_φ : ∀ L : List (Fin M.F), x ∉ L.map φ := fun L hm => by
          obtain ⟨v, _, rfl⟩ := List.mem_map.mp hm
          have : (φ v).1 < D.M₁.F := by rw [show (φ v).1 = (D.emb₁ v).1 from D.hemb'_val _]; exact (D.emb₁ v).2
          omega
        have hge0 : D.M₁.F ≤ (D.M'.t0 x).1 := by
          by_contra hlt0; push_neg at hlt0
          have heq : D.M'.t0 x = D.emb' ⟨(D.M'.t0 x).1, hlt0⟩ := Fin.ext (by simp [D.hemb'_val])
          have hz2 : x = D.emb' (D.M₁.t0 ⟨(D.M'.t0 x).1, hlt0⟩) := by rw [← D.ht0_emb', ← heq, D.hM'.t0_t0]
          have : x.1 < D.M₁.F := by rw [hz2, D.hemb'_val]; exact (D.M₁.t0 _).2
          omega
        have hno_φ0 : ∀ L : List (Fin M.F), D.M'.t0 x ∉ L.map φ := fun L hm => by
          obtain ⟨v, _, hve⟩ := List.mem_map.mp hm
          have : (φ v).1 < D.M₁.F := by rw [show (φ v).1 = (D.emb₁ v).1 from D.hemb'_val _]; exact (D.emb₁ v).2
          rw [← hve] at hge0; omega
        have hx1 : x ∈ D.C₁_arc := by
          simp only [R₁, As₁', As₂', hfl_map, List.mem_append, hno_φ, false_or, or_false] at hy; exact hy
        have hx2 : D.M'.t0 x ∈ D.C₂_arc := by
          simp only [R₂_orig, As₃', As₄', hfl_map, List.mem_append, hno_φ0, false_or, or_false] at hx_orig; exact hx_orig
        rcases D.hC_cover x hge with ⟨_, hno1⟩ | ⟨hno1, _⟩
        · exact hno1 (List.mem_append_right _ hx2)
        · exact hno1 (List.mem_append_left _ hx1)
    · exact hno (List.mem_append_left _ hx)
  have h1face' := single_inr_face_of_cycle D.hM' K' hK't0 hK't2 (R₂ ++ R₁)
    (fun h => hR₂_ne (List.append_eq_nil_iff.mp h).1) hcycle_K' hstep_R21 hcycle_cover'
  have hA₁_consec : ∃ off : ℕ, ∃ _ : off + A₁.length ≤ B₁.length,
      ∀ j (hj : j < A₁.length), B₁[off + j]'(by omega) = A₁[j]'hj := by
    refine ⟨As₁.flatten.length, by simp [B₁], fun j hj => ?_⟩
    simp [B₁, List.getElem_append_right (le_refl _), List.getElem_append_left hj]
  have hA₂_consec : ∃ off2 : ℕ, ∃ _ : off2 + A₁.length ≤ B₂.length,
      ∀ j (hj : j < A₁.length), D.emb₁ (B₂[off2 + j]'(by omega)) = D.M₁.t2 (D.emb₁ (A₁[j]'hj)) := by
    have hA₂_len : A₂.length = A₁.length := by have := congrArg List.length hA₂₁_eq; simp at this; exact this
    refine ⟨As₃.flatten.length, by simp [B₂, hA₂_len], fun j hj => ?_⟩
    have hg : B₂[As₃.flatten.length + j]'(by simp [B₂, hA₂_len]; omega) = A₂[j]'(by omega) := by
      simp [B₂, List.getElem_append_right (le_refl _), List.getElem_append_left (by omega : j < A₂.length)]
    rw [hg]
    have hget := congrArg (fun l => l[j]?) hA₂₁_eq
    simp only [List.getElem?_eq_getElem (by simp; omega : j < (A₂.map D.emb₁).length),
      List.getElem?_eq_getElem (by simp; omega : j < ((A₁.map D.emb₁).map _).length),
      Option.some.injEq, List.getElem_map] at hget
    exact hget
  have hA₁_no_se : ∀ (i j : Fin A₁.length), i ≠ j →
      ¬ D.M₁.SameEdge (D.emb₁ (A₁[i.1]'i.2)) (D.emb₁ (A₁[j.1]'j.2)) := by
    intro i j hij hse
    have hi_mem : D.emb₁ (A₁[i.1]'i.2) ∈ D.C₁.bCycle := by
      rw [hbc₁_eq]; exact List.mem_map.mpr ⟨_, by simp [List.getElem_mem], rfl⟩
    have hj_mem : D.emb₁ (A₁[j.1]'j.2) ∈ D.C₁.bCycle := by
      rw [hbc₁_eq]; exact List.mem_map.mpr ⟨_, by simp [List.getElem_mem], rfl⟩
    have hnd_all : (As₁.flatten ++ A₁ ++ As₂.flatten ++ As₃.flatten ++ A₂ ++ As₄.flatten).Nodup := by
      have h := C.hcycle_nd
      rw [show C.arcs.flatten = As₁.flatten ++ A₁ ++ As₂.flatten ++ As₃.flatten ++ A₂ ++ As₄.flatten by
        rw [harcs_eq]; simp [List.flatten_append, List.append_assoc]] at h
      exact h
    have hndA : A₁.Nodup :=
      (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp hnd_all).1).1).1).1).2.1
    rcases (D.M₁.sameEdge_iff D.C₁.hM).mp hse with h | h | h | h
    · exact hij (List.nodup_iff_injective_getElem.mp hndA (D.hemb₁_inj h.symm))
    · rcases D.C₁.hcycle_cover _ (D.C₁.hcycle_K _ hi_mem) with ⟨_, hno⟩ | ⟨hno, _⟩
      · exact hno (h ▸ hj_mem)
      · exact hno hi_mem
    · have h1 : D.M₁.t2 (D.emb₁ (A₁[i.1]'i.2)) ∈ A₂.map D.emb₁ := by
        rw [hA₂₁_eq, List.mem_map]; exact ⟨_, List.mem_map.mpr ⟨_, List.getElem_mem i.2, rfl⟩, rfl⟩
      rw [← h] at h1; obtain ⟨w, hw, hweq⟩ := List.mem_map.mp h1
      have hw_eq := D.hemb₁_inj hweq
      exact (List.nodup_append.mp (List.nodup_append.mp hnd_all).1).2.2 _
        (by simp [List.getElem_mem j.2]) w hw hw_eq.symm
    · have hm2 : D.M₁.t2 (D.emb₁ (A₁[i.1]'i.2)) ∈ D.C₁.bCycle := by
        have h1 : D.M₁.t2 (D.emb₁ (A₁[i.1]'i.2)) ∈ A₂.map D.emb₁ := by
          rw [hA₂₁_eq, List.mem_map]; exact ⟨_, List.mem_map.mpr ⟨_, List.getElem_mem i.2, rfl⟩, rfl⟩
        obtain ⟨w, hw, hweq⟩ := List.mem_map.mp h1
        rw [hbc₁_eq]; exact List.mem_map.mpr ⟨w, by simp [hw], hweq⟩
      rcases D.C₁.hcycle_cover _ (D.C₁.hcycle_K _ hm2) with ⟨_, hno⟩ | ⟨hno, _⟩
      · exact hno (h ▸ hj_mem)
      · exact hno hm2
  have hE_eq := cutPaste_kEdgeCount C hbc D (fun x hx => by simp [B₁, hx]) hA₁_no_se K' hK't0 hK't2 (fun _ => rfl)
  have hS'_chi := cutPaste_eulerChar_two C hU_ne hbc D hA₁_ne hA₁_consec (Or.inl hA₂_consec)
    K' hK't0 hK't2 (fun _ => rfl) hS'_closed h1face' hE_eq
  -- Assemble `C_rot : CutData D.M' U_rot`, then rotate `P₁` to front!
  have hU_rot_len : arcs_rot.length = U_rot.length := by
    simp [arcs_rot, U_rot, As₃_rev, As₄_rev, As₁', As₂', As₃', As₄', wInv_length, hL1, hL2, hL3, hL4]
  let C_rot : CutData D.M' U_rot :=
    { hM := D.hM', K := K', hKt0 := hK't0, hKt2 := hK't2, hS_closed := hS'_closed, hS_chi := hS'_chi
      arcs := arcs_rot, harcs_len := hU_rot_len
      harcs_ne := fun A hA => by
        simp only [arcs_rot, As₃_rev, As₄_rev, As₁', As₂', As₃', As₄', List.mem_append, List.mem_cons,
          List.mem_reverse, List.mem_map, List.not_mem_nil, or_false] at hA
        rcases hA with (((((⟨B, ⟨B0, hB0, rfl⟩, rfl⟩ | rfl) | ⟨B, ⟨B0, hB0, rfl⟩, rfl⟩) | ⟨B, hB, rfl⟩) | rfl) | ⟨B, hB, rfl⟩)
        · exact mt List.reverse_eq_nil_iff.mp (mt List.map_eq_nil_iff.mp (mt List.map_eq_nil_iff.mp (C.harcs_ne B0 (by rw [harcs_eq]; simp [hB0]))))
        · intro h; have := congrArg List.length h; simp [D.hC₁_len] at this
        · exact mt List.reverse_eq_nil_iff.mp (mt List.map_eq_nil_iff.mp (mt List.map_eq_nil_iff.mp (C.harcs_ne B0 (by rw [harcs_eq]; simp [hB0]))))
        · exact mt List.map_eq_nil_iff.mp (C.harcs_ne B (by rw [harcs_eq]; simp [hB]))
        · intro h; have := congrArg List.length h; rw [D.hC₁_len] at this; simp at this
        · exact mt List.map_eq_nil_iff.mp (C.harcs_ne B (by rw [harcs_eq]; simp [hB]))
      hcycle_K := fun z hz => hcycle_K' z (hfl_rot ▸ hz)
      hcycle_nd := hfl_rot.symm ▸ hcycle_nd'
      hcycle_step := fun i => by
        have hi' : i.1 < (R₂ ++ R₁).length := by rw [← hfl_rot]; exact i.2
        have h := hstep_R21 ⟨i.1, hi'⟩
        change (D.M'.slit D.hM' K' hK't0 hK't2).t1 ((D.M'.slit D.hM' K' hK't0 hK't2).t0 _) = _
        rw [slit_t0_inr, slit_t1_inr]
        congr 1; apply Subtype.ext
        have heq1 : arcs_rot.flatten[i.1]'i.2 = (R₂ ++ R₁)[i.1]'hi' := by simp [hfl_rot]
        have heq2 : arcs_rot.flatten[(i.1 + 1) % arcs_rot.flatten.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)) =
            (R₂ ++ R₁)[(i.1 + 1) % (R₂ ++ R₁).length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hi')) := by
          simp [hfl_rot]
        have ha : (⟨D.M'.t0 (arcs_rot.flatten[i.1]'i.2), by rw [hK't0]; exact hcycle_K' _ (hfl_rot ▸ List.getElem_mem i.2)⟩ : { z // K' z = true }) =
            ⟨D.M'.t0 ((R₂ ++ R₁)[i.1]'hi'), by rw [hK't0]; exact hcycle_K' _ (List.getElem_mem hi')⟩ :=
          Subtype.ext (congrArg D.M'.t0 heq1)
        change (walkOut D.M' D.hM' K' hK't2 _).1 = arcs_rot.flatten[(i.1 + 1) % arcs_rot.flatten.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2))
        rw [ha, h, ← heq2]
      hcycle_cover := fun z hz => by rw [hfl_rot]; exact hcycle_cover' z hz
      hpair := fun i j hlt hlab => by
        let posC1 := Q₁.length
        let posC2 := Q₁.length + 1 + Q₂.length + P₂.length
        have hposC1_lt : posC1 < U_rot.length := by simp [U_rot, posC1, wInv_length]
        have hposC2_lt : posC2 < U_rot.length := by simp [U_rot, posC2, wInv_length]; omega
        have hposC1 : U_rot[posC1]'hposC1_lt = (c, true) :=
          getElem_append_cons' (l₁ := wInv Q₁) (l₂ := wInv Q₂ ++ P₂ ++ [(c, true)] ++ P₁) hposC1_lt
            (by simp [U_rot, List.append_assoc]) (by simp [posC1, wInv_length])
        have hposC2 : U_rot[posC2]'hposC2_lt = (c, true) :=
          getElem_append_cons' (l₁ := wInv Q₁ ++ (c, true) :: wInv Q₂ ++ P₂) (l₂ := P₁) hposC2_lt
            (by simp [U_rot, List.append_assoc]) (by simp [posC2, wInv_length]; omega)
        have hA_C1 : arcs_rot[posC1]'(hU_rot_len.symm ▸ hposC1_lt) = D.C₁_arc.map D.M'.t2 :=
          getElem_append_cons' (l₁ := As₃_rev) (l₂ := As₄_rev ++ As₂' ++ [D.C₁_arc] ++ As₁') (hU_rot_len.symm ▸ hposC1_lt)
            (by simp [arcs_rot, List.append_assoc])
            (by simp [posC1, As₃_rev, As₃', hL3])
        have hA_C2 : arcs_rot[posC2]'(hU_rot_len.symm ▸ hposC2_lt) = D.C₁_arc :=
          getElem_append_cons' (l₁ := As₃_rev ++ [D.C₁_arc.map D.M'.t2] ++ As₄_rev ++ As₂') (l₂ := As₁') (hU_rot_len.symm ▸ hposC2_lt)
            (by simp [arcs_rot, List.append_assoc])
            (by simp [posC2, As₃_rev, As₄_rev, As₃', As₄', As₂', hL3, hL4, hL2]; omega)
        have hmap_old : ∀ k : Fin U_rot.length, k.1 ≠ posC1 → k.1 ≠ posC2 →
            ∃ (k₀ : Fin U.length) (fl : Bool),
              U_rot[k.1]'k.2 = ((U[k₀.1]'k₀.2).1, xor (U[k₀.1]'k₀.2).2 fl) ∧
              arcs_rot[k.1]'(hU_rot_len.symm ▸ k.2) =
                (if fl then revArc ((D.C₁.arcs[k₀.1]'(D.C₁.harcs_len.symm ▸ k₀.2)).map D.emb')
                 else (D.C₁.arcs[k₀.1]'(D.C₁.harcs_len.symm ▸ k₀.2)).map D.emb') ∧
              (U[k₀.1]'k₀.2).1 ≠ c := by
          intro k hk1 hk2
          have hlen_ur : U_rot.length = Q₁.length + 1 + Q₂.length + P₂.length + 1 + P₁.length := by
            simp [U_rot, wInv_length]; omega
          have hc_ne : ∀ x ∈ U, x.1 ≠ c := countLab_eq_zero_iff.mp hc
          by_cases hq1 : k.1 < Q₁.length
          · let d := Q₁.length - 1 - k.1
            have hd : d < Q₁.length := by omega
            let k₀ : Fin U.length := ⟨P₁.length + 1 + P₂.length + d, by simp [U]; omega⟩
            refine ⟨k₀, true, ?_, ?_, hc_ne _ (List.getElem_mem _)⟩
            · have hu1 : U_rot[k.1]'k.2 = pInv (Q₁[d]'hd) := by
                have h := getElem_append_mid' k.2 (l₁ := []) (l₂ := wInv Q₁)
                  (l₃ := (c, true) :: wInv Q₂ ++ P₂ ++ [(c, true)] ++ P₁)
                  (by simp [U_rot, List.append_assoc]) (by rw [wInv_length]; exact hq1) (by simp)
                rw [h]; simp only [wInv, List.getElem_map, List.getElem_reverse]; rfl
              have hu2 : U[k₀.1]'k₀.2 = Q₁[d]'hd :=
                getElem_append_mid' k₀.2 (l₁ := P₁ ++ (a, b) :: P₂) (l₂ := Q₁) (l₃ := (a, b) :: Q₂)
                  (by simp [U, List.append_assoc]) hd (by simp [k₀]; omega)
              rw [hu1, hu2]; cases Q₁[d]'hd with | mk x y => cases y <;> simp [pInv]
            · have ha1 : arcs_rot[k.1]'(hU_rot_len.symm ▸ k.2) = revArc ((As₃[d]'(by omega)).map φ) := by
                have h := getElem_append_mid' (L := arcs_rot) (l₁ := []) (l₂ := As₃_rev)
                  (l₃ := [D.C₁_arc.map D.M'.t2] ++ As₄_rev ++ As₂' ++ [D.C₁_arc] ++ As₁') (by rw [hU_rot_len]; exact k.2)
                  (by simp [arcs_rot, List.append_assoc]) (by simp [As₃_rev, As₃', hL3]; exact hq1) (by simp)
                rw [h]; simp only [As₃_rev, As₃', List.getElem_reverse, List.getElem_map, List.length_map]
                congr 2; exact getElem_eq_of_eq _ (by omega) (by dsimp only [d]; omega)
              have ha2 : D.C₁.arcs[k₀.1]'(D.C₁.harcs_len.symm ▸ k₀.2) = (As₃[d]'(by omega)).map D.emb₁ := by
                have h := getElem_append_mid' (L := C.arcs) (l₁ := As₁ ++ [A₁] ++ As₂) (l₂ := As₃)
                  (l₃ := [A₂] ++ As₄) (d := d) (by rw [C.harcs_len]; exact k₀.2)
                  (by rw [harcs_eq]; simp [List.append_assoc]) (by omega) (by simp [k₀, hL1, hL2]; omega)
                simp only [D.harcs₁, List.getElem_map, h]
              rw [ha1, ha2, List.map_map]; simp only [↓reduceIte]; rfl
          · by_cases hq2 : k.1 < Q₁.length + 1 + Q₂.length
            · let j2 := k.1 - (Q₁.length + 1)
              have hj2 : j2 < Q₂.length := by omega
              let d := Q₂.length - 1 - j2
              have hd : d < Q₂.length := by omega
              let k₀ : Fin U.length := ⟨P₁.length + 1 + P₂.length + Q₁.length + 1 + d, by simp [U]; omega⟩
              refine ⟨k₀, true, ?_, ?_, hc_ne _ (List.getElem_mem _)⟩
              · have hu1 : U_rot[k.1]'k.2 = pInv (Q₂[d]'hd) := by
                  have h := getElem_append_mid' k.2 (l₁ := wInv Q₁ ++ [(c, true)]) (l₂ := wInv Q₂)
                    (l₃ := P₂ ++ [(c, true)] ++ P₁) (by simp [U_rot, List.append_assoc])
                    (by rw [wInv_length]; exact hj2) (by simp [wInv_length, j2]; omega)
                  rw [h]; simp only [wInv, List.getElem_map, List.getElem_reverse]; rfl
                have hu2 : U[k₀.1]'k₀.2 = Q₂[d]'hd :=
                  getElem_append_mid' k₀.2 (l₁ := P₁ ++ (a, b) :: P₂ ++ Q₁ ++ [(a, b)]) (l₂ := Q₂) (l₃ := [])
                    (by simp [U, List.append_assoc]) hd (by simp [k₀]; omega)
                rw [hu1, hu2]; cases Q₂[d]'hd with | mk x y => cases y <;> simp [pInv]
              · have ha1 : arcs_rot[k.1]'(hU_rot_len.symm ▸ k.2) = revArc ((As₄[d]'(by omega)).map φ) := by
                  have h := getElem_append_mid' (L := arcs_rot) (l₁ := As₃_rev ++ [D.C₁_arc.map D.M'.t2])
                    (l₂ := As₄_rev) (l₃ := As₂' ++ [D.C₁_arc] ++ As₁') (by rw [hU_rot_len]; exact k.2)
                    (by simp [arcs_rot, List.append_assoc]) (by simp [As₄_rev, As₄', hL4]; exact hj2)
                    (by simp [As₃_rev, As₃', hL3, j2]; omega)
                  rw [h]; simp only [As₄_rev, As₄', List.getElem_reverse, List.getElem_map, List.length_map]
                  congr 2; exact getElem_eq_of_eq _ (by omega) (by dsimp only [d]; omega)
                have ha2 : D.C₁.arcs[k₀.1]'(D.C₁.harcs_len.symm ▸ k₀.2) = (As₄[d]'(by omega)).map D.emb₁ := by
                  have h := getElem_append_mid' (L := C.arcs)
                    (l₁ := As₁ ++ [A₁] ++ As₂ ++ As₃ ++ [A₂]) (l₂ := As₄) (l₃ := [])
                    (d := d) (by rw [C.harcs_len]; exact k₀.2) (by rw [harcs_eq]; simp [List.append_assoc])
                    (by omega) (by simp [k₀, hL1, hL2, hL3]; omega)
                  simp only [D.harcs₁, List.getElem_map, h]
                rw [ha1, ha2, List.map_map]; simp only [↓reduceIte]; rfl
            · by_cases hp2 : k.1 < posC2
              · let d := k.1 - (Q₁.length + 1 + Q₂.length)
                have hd : d < P₂.length := by omega
                let k₀ : Fin U.length := ⟨P₁.length + 1 + d, by simp [U]; omega⟩
                refine ⟨k₀, false, ?_, ?_, hc_ne _ (List.getElem_mem _)⟩
                · have hu1 : U_rot[k.1]'k.2 = P₂[d]'hd :=
                    getElem_append_mid' k.2 (l₁ := wInv Q₁ ++ (c, true) :: wInv Q₂) (l₂ := P₂)
                      (l₃ := [(c, true)] ++ P₁) (by simp [U_rot, List.append_assoc]) hd
                      (by simp [wInv_length, d]; omega)
                  have hu2 : U[k₀.1]'k₀.2 = P₂[d]'hd :=
                    getElem_append_mid' k₀.2 (l₁ := P₁ ++ [(a, b)]) (l₂ := P₂) (l₃ := Q₁ ++ (a, b) :: Q₂)
                      (by simp [U, List.append_assoc]) hd (by simp [k₀])
                  rw [hu1, hu2]; simp
                · have ha1 : arcs_rot[k.1]'(hU_rot_len.symm ▸ k.2) = (As₂[d]'(by omega)).map φ := by
                    have h := getElem_append_mid' (L := arcs_rot)
                      (l₁ := As₃_rev ++ [D.C₁_arc.map D.M'.t2] ++ As₄_rev) (l₂ := As₂') (l₃ := [D.C₁_arc] ++ As₁')
                      (by rw [hU_rot_len]; exact k.2) (by simp [arcs_rot, List.append_assoc])
                      (by simp [As₂', hL2]; exact hd) (by simp [As₃_rev, As₄_rev, As₃', As₄', hL3, hL4, d]; omega)
                    simpa [As₂'] using h
                  have ha2 : D.C₁.arcs[k₀.1]'(D.C₁.harcs_len.symm ▸ k₀.2) = (As₂[d]'(by omega)).map D.emb₁ := by
                    have h := getElem_append_mid' (L := C.arcs) (l₁ := As₁ ++ [A₁]) (l₂ := As₂)
                      (l₃ := As₃ ++ [A₂] ++ As₄) (d := d) (by rw [C.harcs_len]; exact k₀.2)
                      (by rw [harcs_eq]; simp [List.append_assoc]) (by omega) (by simp [k₀, hL1])
                    simp only [D.harcs₁, List.getElem_map, h]
                  rw [ha1, ha2, List.map_map]; simp only [Bool.false_eq_true, ↓reduceIte]; rfl
              · let d := k.1 - (posC2 + 1)
                have hd : d < P₁.length := by omega
                let k₀ : Fin U.length := ⟨d, by simp [U]; omega⟩
                refine ⟨k₀, false, ?_, ?_, hc_ne _ (List.getElem_mem _)⟩
                · have hu1 : U_rot[k.1]'k.2 = P₁[d]'hd :=
                    getElem_append_mid' k.2 (l₁ := wInv Q₁ ++ (c, true) :: wInv Q₂ ++ P₂ ++ [(c, true)])
                      (l₂ := P₁) (l₃ := []) (by simp [U_rot, List.append_assoc]) hd
                      (by simp [wInv_length, posC2, d]; omega)
                  have hu2 : U[k₀.1]'k₀.2 = P₁[d]'hd :=
                    getElem_append_mid' k₀.2 (l₁ := []) (l₂ := P₁) (l₃ := (a, b) :: P₂ ++ Q₁ ++ (a, b) :: Q₂)
                      (by simp [U, List.append_assoc]) hd (by simp [k₀])
                  rw [hu1, hu2]; simp
                · have ha1 : arcs_rot[k.1]'(hU_rot_len.symm ▸ k.2) = (As₁[d]'(by omega)).map φ := by
                    have h := getElem_append_mid' (L := arcs_rot)
                      (l₁ := As₃_rev ++ [D.C₁_arc.map D.M'.t2] ++ As₄_rev ++ As₂' ++ [D.C₁_arc]) (l₂ := As₁') (l₃ := [])
                      (by rw [hU_rot_len]; exact k.2) (by simp [arcs_rot, List.append_assoc])
                      (by simp [As₁', hL1]; exact hd) (by simp [As₃_rev, As₄_rev, As₃', As₄', As₂', hL3, hL4, hL2, posC2, d]; omega)
                    simpa [As₁'] using h
                  have ha2 : D.C₁.arcs[k₀.1]'(D.C₁.harcs_len.symm ▸ k₀.2) = (As₁[d]'(by omega)).map D.emb₁ := by
                    have h := getElem_append_mid' (L := C.arcs) (l₁ := []) (l₂ := As₁)
                      (l₃ := [A₁] ++ As₂ ++ As₃ ++ [A₂] ++ As₄) (d := d) (by rw [C.harcs_len]; exact k₀.2)
                      (by rw [harcs_eq]; simp [List.append_assoc]) (by omega) (by simp [k₀])
                    simp only [D.harcs₁, List.getElem_map, h]
                  rw [ha1, ha2, List.map_map]; simp only [Bool.false_eq_true, ↓reduceIte]; rfl
        have hlab' : (U_rot[i.1]'i.2).1 = (U_rot[j.1]'j.2).1 := hlab
        by_cases hiC : i.1 = posC1 ∨ i.1 = posC2
        · rcases hiC with hi1 | hi2
          · have hUi : U_rot[i.1]'i.2 = (c, true) := (getElem_eq_of_eq i.2 hposC1_lt hi1).trans hposC1
            have hj2 : j.1 = posC2 := by
              by_contra hne
              have hj1 : j.1 ≠ posC1 := by have : i.1 < j.1 := hlt; omega
              obtain ⟨k₀, fl, hUk, _, hnc⟩ := hmap_old j hj1 hne
              rw [hUi, hUk] at hlab'; exact hnc hlab'.symm
            have hUj : U_rot[j.1]'j.2 = (c, true) := (getElem_eq_of_eq j.2 hposC2_lt hj2).trans hposC2
            have hAi : arcs_rot[i.1]'(hU_rot_len.symm ▸ i.2) = D.C₁_arc.map D.M'.t2 := (getElem_eq_of_eq _ _ hi1).trans hA_C1
            have hAj : arcs_rot[j.1]'(hU_rot_len.symm ▸ j.2) = D.C₁_arc := (getElem_eq_of_eq _ _ hj2).trans hA_C2
            change ((U_rot[i.1]'i.2).2 = (U_rot[j.1]'j.2).2 → _) ∧ ((U_rot[i.1]'i.2).2 ≠ (U_rot[j.1]'j.2).2 → _)
            rw [hUi, hUj, hAi, hAj]
            refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
            rw [List.map_map, show (D.M'.t2 ∘ D.M'.t2) = id from funext D.hM'.t2_t2, List.map_id]
          · exfalso
            have hj1 : j.1 ≠ posC1 := by have : i.1 < j.1 := hlt; omega
            have hj2 : j.1 ≠ posC2 := by have : i.1 < j.1 := hlt; omega
            obtain ⟨k₀, _, hUk, _, hnc⟩ := hmap_old j hj1 hj2
            have hUi : U_rot[i.1]'i.2 = (c, true) := (getElem_eq_of_eq i.2 hposC2_lt hi2).trans hposC2
            rw [hUi, hUk] at hlab'; exact hnc hlab'.symm
        · push_neg at hiC
          obtain ⟨i₀, fli, hUi, hAi, hni⟩ := hmap_old i hiC.1 hiC.2
          have hj1 : j.1 ≠ posC1 := fun h => hni (by
            have h1 := congrArg Prod.fst hUi
            have h2 := congrArg Prod.fst ((getElem_eq_of_eq j.2 hposC1_lt h).trans hposC1)
            dsimp only at h1 h2; rw [← h1, hlab', h2])
          have hj2 : j.1 ≠ posC2 := fun h => hni (by
            have h1 := congrArg Prod.fst hUi
            have h2 := congrArg Prod.fst ((getElem_eq_of_eq j.2 hposC2_lt h).trans hposC2)
            dsimp only at h1 h2; rw [← h1, hlab', h2])
          obtain ⟨j₀, flj, hUj, hAj, _⟩ := hmap_old j hj1 hj2
          have hne₀ : i₀ ≠ j₀ := by
            intro heq; subst heq
            have hfl_eq : fli = flj := by
              by_contra hflne
              have hneA : ((D.C₁.arcs[i₀.1]'(D.C₁.harcs_len.symm ▸ i₀.2)).map D.emb') ≠ [] :=
                mt List.map_eq_nil_iff.mp (D.C₁.harcs_ne _ (List.getElem_mem _))
              have hposA : 0 < ((D.C₁.arcs[i₀.1]'(D.C₁.harcs_len.symm ▸ i₀.2)).map D.emb').length :=
                List.length_pos_of_ne_nil hneA
              let x := ((D.C₁.arcs[i₀.1]'(D.C₁.harcs_len.symm ▸ i₀.2)).map D.emb')[0]'hposA
              have hx_mem : x ∈ ((D.C₁.arcs[i₀.1]'(D.C₁.harcs_len.symm ▸ i₀.2)).map D.emb') := List.getElem_mem hposA
              have htx_mem : D.M'.t0 x ∈ revArc ((D.C₁.arcs[i₀.1]'(D.C₁.harcs_len.symm ▸ i₀.2)).map D.emb') := by
                dsimp only [revArc]; rw [List.mem_reverse, List.mem_map]; exact ⟨x, hx_mem, rfl⟩
              cases fli <;> cases flj
              · exact hflne rfl
              · simp only [Bool.false_eq_true, ↓reduceIte] at hAi hAj
                have h1 : x ∈ R₂ ++ R₁ := by
                  rw [← hfl_rot]; exact List.mem_flatten.mpr ⟨_, List.getElem_mem (by rw [hU_rot_len]; exact i.2), by rw [hAi]; exact hx_mem⟩
                have h2 : D.M'.t0 x ∈ R₂ ++ R₁ := by
                  rw [← hfl_rot]; exact List.mem_flatten.mpr ⟨_, List.getElem_mem (by rw [hU_rot_len]; exact j.2), by rw [hAj]; exact htx_mem⟩
                rcases hcycle_cover' x (hcycle_K' x h1) with ⟨_, hno⟩ | ⟨hno, _⟩
                · exact hno h2
                · exact hno h1
              · simp only [Bool.false_eq_true, ↓reduceIte] at hAi hAj
                have h1 : x ∈ R₂ ++ R₁ := by
                  rw [← hfl_rot]; exact List.mem_flatten.mpr ⟨_, List.getElem_mem (by rw [hU_rot_len]; exact j.2), by rw [hAj]; exact hx_mem⟩
                have h2 : D.M'.t0 x ∈ R₂ ++ R₁ := by
                  rw [← hfl_rot]; exact List.mem_flatten.mpr ⟨_, List.getElem_mem (by rw [hU_rot_len]; exact i.2), by rw [hAi]; exact htx_mem⟩
                rcases hcycle_cover' x (hcycle_K' x h1) with ⟨_, hno⟩ | ⟨hno, _⟩
                · exact hno h2
                · exact hno h1
              · exact hflne rfl
            subst hfl_eq
            have heqA : arcs_rot[i.1]'(hU_rot_len.symm ▸ i.2) = arcs_rot[j.1]'(hU_rot_len.symm ▸ j.2) := hAi.trans hAj.symm
            have hneA : arcs_rot[i.1]'(hU_rot_len.symm ▸ i.2) ≠ [] := by
              rw [hAi]; cases fli <;> simp [revArc, D.C₁.harcs_ne _ (List.getElem_mem _)]
            have hposA : 0 < (arcs_rot[i.1]'(hU_rot_len.symm ▸ i.2)).length := List.length_pos_of_ne_nil hneA
            exact arcs_disj_of_flatten_nodup arcs_rot (hfl_rot.symm ▸ hcycle_nd')
              ⟨i.1, hU_rot_len.symm ▸ i.2⟩ ⟨j.1, hU_rot_len.symm ▸ j.2⟩ hlt
              ((arcs_rot[i.1]'(hU_rot_len.symm ▸ i.2))[0]'hposA) (List.getElem_mem hposA)
              (by rw [← heqA]; exact List.getElem_mem hposA)
          have hlab0 : (U[i₀.1]'i₀.2).1 = (U[j₀.1]'j₀.2).1 := by
            have h1 := congrArg Prod.fst hUi; have h2 := congrArg Prod.fst hUj
            dsimp only at h1 h2; rw [← h1, ← h2]; exact hlab'
          have hp := D.C₁.pair_arcs_eq hne₀ hlab0
          change ((U_rot[i.1]'i.2).2 = (U_rot[j.1]'j.2).2 → _) ∧ ((U_rot[i.1]'i.2).2 ≠ (U_rot[j.1]'j.2).2 → _)
          rw [hUi, hUj, hAi, hAj]
          exact cutPasteSame_pair_cases D.hM'
            ((D.C₁.arcs[i₀.1]'(D.C₁.harcs_len.symm ▸ i₀.2)).map D.emb')
            ((D.C₁.arcs[j₀.1]'(D.C₁.harcs_len.symm ▸ j₀.2)).map D.emb')
            (U[i₀.1]'i₀.2).2 (U[j₀.1]'j₀.2).2 fli flj
            (fun hs => by rw [hp.1 hs, List.map_map, List.map_map]; congr 1; funext u; exact (D.ht2_emb' u).symm)
            (fun hs => by rw [hp.2 hs, List.map_reverse, List.map_map, List.map_map]; congr 1; congr 1; funext u; simp only [Function.comp_apply, D.ht2_emb', D.ht0_emb']) }
  let s := (wInv Q₁ ++ (c, true) :: wInv Q₂ ++ P₂ ++ [(c, true)]).length
  have hrot_eq : U_rot.rotate s = P₁ ++ wInv Q₁ ++ (c, true) :: wInv Q₂ ++ P₂ ++ [(c, true)] := by
    have h1 : U_rot = (wInv Q₁ ++ (c, true) :: wInv Q₂ ++ P₂ ++ [(c, true)]) ++ P₁ := by simp [U_rot, List.append_assoc]
    rw [h1, List.rotate_append_length_eq]; simp [List.append_assoc]
  exact ⟨D.M', D.hM', D.heuler, D.hori, D.hminor, ⟨hrot_eq ▸ C_rot.rot s⟩⟩

/-! ## 6. Full reachability & `exists_surfaceWord_cutData` -/

/-- Lift a single `WStepNoZip` move to `CutData`, preserving surface invariants and minor containment. -/
theorem cutData_of_wStepNoZip {M : Map} {U V : List PLetter} (C : CutData M U)
    (hstep : WStepNoZip U V) :
    ∃ M' : Map, M'.IsClosed ∧ M'.eulerChar = M.eulerChar ∧ (M'.IsOrientable ↔ M.IsOrientable) ∧
      (graphOfMap M).HasMinor (graphOfMap M') ∧ Nonempty (CutData M' V) := by
  cases hstep with
  | rot U k => exact ⟨M, C.hM, rfl, Iff.rfl, Graph.HasMinor.refl (graphOfMap_isValid M), ⟨C.rot k⟩⟩
  | rev U => exact ⟨M, C.hM, rfl, Iff.rfl, Graph.HasMinor.refl (graphOfMap_isValid M), ⟨C.rev⟩⟩
  | rename U f σ hf => exact ⟨M, C.hM, rfl, Iff.rfl, Graph.HasMinor.refl (graphOfMap_isValid M), ⟨C.rename f σ hf⟩⟩
  | cutPasteOpp P₁ P₂ Q₁ Q₂ a c b ha hc => exact C.cutPasteOpp ha hc
  | cutPasteSame P₁ P₂ Q₁ Q₂ a c b ha hc => exact C.cutPasteSame ha hc

/-- Lift a single `WStep` move to `CutData`. -/
theorem cutData_of_wStep {M : Map} {U V : List PLetter} (C : CutData M U)
    (hstep : WStep U V) :
    ∃ M' : Map, M'.IsClosed ∧ M'.eulerChar = M.eulerChar ∧ (M'.IsOrientable ↔ M.IsOrientable) ∧
      (graphOfMap M).HasMinor (graphOfMap M') ∧ Nonempty (CutData M' V) := by
  cases hstep with
  | noZip h => exact cutData_of_wStepNoZip C h
  | zip R a b hR ha => exact ⟨M, C.hM, rfl, Iff.rfl, Graph.HasMinor.refl (graphOfMap_isValid M), ⟨C.zip hR ha⟩⟩

/-- Lift `WReach` to `CutData`. -/
theorem cutData_of_wReach {M : Map} {U V : List PLetter} (C : CutData M U)
    (hreach : WReach U V) :
    ∃ M' : Map, M'.IsClosed ∧ M'.eulerChar = M.eulerChar ∧ (M'.IsOrientable ↔ M.IsOrientable) ∧
      (graphOfMap M).HasMinor (graphOfMap M') ∧ Nonempty (CutData M' V) := by
  induction hreach with
  | refl => exact ⟨M, C.hM, rfl, Iff.rfl, Graph.HasMinor.refl (graphOfMap_isValid M), ⟨C⟩⟩
  | tail _ hstep ih =>
    obtain ⟨M₁, _, heul₁, hori₁, hmin₁, ⟨C₁⟩⟩ := ih
    obtain ⟨M₂, hM₂, heul₂, hori₂, hmin₂, ⟨C₂⟩⟩ := cutData_of_wStep C₁ hstep
    exact ⟨M₂, hM₂, heul₂.trans heul₁, hori₂.trans hori₁,
      Graph.HasMinor.trans (graphOfMap_isValid M) hmin₁ hmin₂, ⟨C₂⟩⟩

/-- **Main Cut-and-Paste Classification Theorem:** for every closed map `M` with `M.eulerChar ≤ 1`
and every `SurfaceWord W` matching `(M.eulerChar, M.IsOrientable)`, there exists a closed map `M'`
such that `(graphOfMap M).HasMinor (graphOfMap M')` and `M'` admits a `CutData` reading
`surfaceWordToPaired W`. -/
theorem exists_surfaceWord_cutData {M : Map} (hM : M.IsClosed) (hχ : M.eulerChar ≤ 1)
    (W : SurfaceWord) (hWχ : W.eulerChar = M.eulerChar)
    (hWo : W.isOrientable = true ↔ M.IsOrientable) :
    ∃ M' : Map, M'.IsClosed ∧ (graphOfMap M).HasMinor (graphOfMap M') ∧
      Nonempty (CutData M' (surfaceWordToPaired W)) := by
  obtain ⟨U₀, hU₀_paired, hU₀_ne, ⟨C₀⟩⟩ := exists_initial_cutData hM hχ
  rcases pairedWord_reaches_canonical hU₀_paired hU₀_ne with hsph | ⟨h, hh, hhan⟩ | ⟨g, hg, hcap⟩
  · exfalso
    obtain ⟨M₁, _, heul₁, _, _, ⟨C₁⟩⟩ := cutData_of_wReach C₀ hsph
    have h2 := C₁.canonical_sphere_eulerChar
    omega
  · obtain ⟨M₁, _, heul₁, hori₁, hmin₁, ⟨C₁⟩⟩ := cutData_of_wReach C₀ hhan
    have ⟨hchi₁, hori_M₁⟩ := C₁.canonical_handles_invariants hh
    have hM_ori : M.IsOrientable := hori₁.mp hori_M₁
    have hW_ori : W.isOrientable = true := hWo.mpr hM_ori
    have hW_nc : W.numCrosscaps = 0 := (SurfaceWord.isOrientable_iff W).mp hW_ori
    have hW_h : W.numHandles = h := by
      have : W.eulerChar = 2 - (2 * W.numHandles + W.numCrosscaps : ℕ) := by
        simp [SurfaceWord.eulerChar, SurfaceWord.eulerGenus]
      omega
    have hback : WReach (canonicalHandles h) (surfaceWordToPaired W) := by
      rw [← hW_h]
      exact ((surfaceWord_to_nf_noZip W).1 hW_ori).symm.toWReach
    obtain ⟨M₂, hM₂, _, _, hmin₂, ⟨C₂⟩⟩ := cutData_of_wReach C₁ hback
    exact ⟨M₂, hM₂, Graph.HasMinor.trans (graphOfMap_isValid M) hmin₁ hmin₂, ⟨C₂⟩⟩
  · obtain ⟨M₁, _, heul₁, hori₁, hmin₁, ⟨C₁⟩⟩ := cutData_of_wReach C₀ hcap
    have ⟨hchi₁, hnot_M₁⟩ := C₁.canonical_crosscaps_invariants hg
    have hnot_M : ¬ M.IsOrientable := fun h => hnot_M₁ (hori₁.mpr h)
    have hW_no : W.isOrientable = false := by
      cases h : W.isOrientable
      · rfl
      · exact absurd (hWo.mp h) hnot_M
    have hW_g : W.eulerGenus = g := by
      have : W.eulerChar = 2 - (W.eulerGenus : ℤ) := rfl
      omega
    have hback : WReach (canonicalCrosscaps g) (surfaceWordToPaired W) := by
      rw [← hW_g]
      exact ((surfaceWord_to_nf_noZip W).2 hW_no).symm.toWReach
    obtain ⟨M₂, hM₂, _, _, hmin₂, ⟨C₂⟩⟩ := cutData_of_wReach C₁ hback
    exact ⟨M₂, hM₂, Graph.HasMinor.trans (graphOfMap_isValid M) hmin₁ hmin₂, ⟨C₂⟩⟩

end

end MinorDecomp


