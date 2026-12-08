module

public import MinorDecomp.Maps.KeepSurface
import Mathlib.Logic.Equiv.Option
import MinorDecomp.Wram.FastArithHook

/-!
# Surface-changing map operations: handles, crosscaps, and bridge joins

This file defines three operations on closed maps that change the underlying surface:

- `Map.addCrosscap M x`: attach a crosscap (a single twisted loop, 4 flags) inside the face of `x`
  at corner `x`. Preserves `IsClosed`, drops `eulerChar` by `1` (`V' = V`, `E' = E + 1`, `F' = F`),
  and makes the map nonorientable (`¬ (M.addCrosscap x).IsOrientable`).
- `Map.addHandle M x`: attach a handle (two interlocking untwisted loops, 8 flags) inside the face
  of `x` at corner `x`. Preserves `IsClosed`, drops `eulerChar` by `2` (`V' = V`, `E' = E + 2`,
  `F' = F`), and preserves orientability (`(M.addHandle x).IsOrientable ↔ M.IsOrientable`).
- `Map.joinBridge M₁ M₂ x₁ x₂`: take the disjoint union of two closed maps `M₁` and `M₂` and join
  corner `x₁` of `M₁` to corner `x₂` of `M₂` by a new bridge edge. Produces a closed map with
  `eulerChar = M₁.eulerChar + M₂.eulerChar - 2` (`V' = V₁ + V₂`, `E' = E₁ + E₂ + 1`,
  `F' = F₁ + F₂ - 1`) that is orientable if and only if both `M₁` and `M₂` are orientable.
-/

namespace MinorDecomp

public section

namespace Map

private theorem vRel_t1 {A : Map} {a b : Fin A.F} (h : A.t1 a = b) : Relation.EqvGen A.vStep a b :=
  Relation.EqvGen.rel _ _ (Or.inl h.symm)

private theorem vRel_t2 {A : Map} {a b : Fin A.F} (h : A.t2 a = b) : Relation.EqvGen A.vStep a b :=
  Relation.EqvGen.rel _ _ (Or.inr h.symm)

private theorem fRel_t0 {A : Map} {a b : Fin A.F} (h : A.t0 a = b) : Relation.EqvGen A.fStep a b :=
  Relation.EqvGen.rel _ _ (Or.inl h.symm)

private theorem fRel_t1 {A : Map} {a b : Fin A.F} (h : A.t1 a = b) : Relation.EqvGen A.fStep a b :=
  Relation.EqvGen.rel _ _ (Or.inr h.symm)

private theorem sRel_t0 {A : Map} {a b : Fin A.F} (h : A.t0 a = b) : Relation.EqvGen A.step a b :=
  Relation.EqvGen.rel _ _ (Or.inl h.symm)

private theorem sRel_t1 {A : Map} {a b : Fin A.F} (h : A.t1 a = b) : Relation.EqvGen A.step a b :=
  Relation.EqvGen.rel _ _ (Or.inr (Or.inl h.symm))

private theorem sRel_t2 {A : Map} {a b : Fin A.F} (h : A.t2 a = b) : Relation.EqvGen A.step a b :=
  Relation.EqvGen.rel _ _ (Or.inr (Or.inr h.symm))

/-! ## 1. Adding a crosscap inside a face (`addCrosscap`) -/

/-- Add a crosscap (one twisted loop, 4 flags) inside the face of `x` at corner `x`. -/
abbrev addCrosscap (M : Map) (x : Fin M.F) : Map where
  F := M.F + 4
  t0 := M.extT0
  t1 z :=
    if h : z.1 < M.F then
      let u : Fin M.F := ⟨z.1, h⟩
      if u = x then M.newFlag0
      else if u = M.t1 x then M.newFlag3
      else M.oldFlag (M.t1 u)
    else if z.1 = M.F then M.oldFlag x
    else if z.1 = M.F + 1 then M.newFlag2
    else if z.1 = M.F + 2 then M.newFlag1
    else M.oldFlag (M.t1 x)
  t2 := M.extT2

section AddCrosscap

variable {M : Map} {x : Fin M.F}

private theorem cc_t1_x (M : Map) (x : Fin M.F) :
    (M.addCrosscap x).t1 (M.oldFlag x) = M.newFlag0 := by simp [addCrosscap, oldFlag, x.2]

private theorem cc_t1_t1x (hM : M.IsClosed) (x : Fin M.F) :
    (M.addCrosscap x).t1 (M.oldFlag (M.t1 x)) = M.newFlag3 := by
  simp [addCrosscap, oldFlag, (M.t1 x).2, hM.t1_ne x]

private theorem cc_t1_other (M : Map) (x u : Fin M.F) (h1 : u ≠ x) (h2 : u ≠ M.t1 x) :
    (M.addCrosscap x).t1 (M.oldFlag u) = M.oldFlag (M.t1 u) := by
  simp [addCrosscap, oldFlag, u.2, h1, h2]

private theorem cc_t1_new0 (M : Map) (x : Fin M.F) : (M.addCrosscap x).t1 M.newFlag0 = M.oldFlag x := by
  simp [addCrosscap, newFlag0]
private theorem cc_t1_new1 (M : Map) (x : Fin M.F) : (M.addCrosscap x).t1 M.newFlag1 = M.newFlag2 := by
  simp [addCrosscap, newFlag1]
private theorem cc_t1_new2 (M : Map) (x : Fin M.F) : (M.addCrosscap x).t1 M.newFlag2 = M.newFlag1 := by
  simp [addCrosscap, newFlag2]
private theorem cc_t1_new3 (M : Map) (x : Fin M.F) : (M.addCrosscap x).t1 M.newFlag3 = M.oldFlag (M.t1 x) := by
  simp [addCrosscap, newFlag3]

private theorem cc_vStep_old_t1 (hM : M.IsClosed) (x u : Fin M.F) :
    Relation.EqvGen (M.addCrosscap x).vStep (M.oldFlag u) (M.oldFlag (M.t1 u)) := by
  have hx_to_t1x : Relation.EqvGen (M.addCrosscap x).vStep (M.oldFlag x) (M.oldFlag (M.t1 x)) :=
    Relation.EqvGen.trans _ M.newFlag0 _ (vRel_t1 (cc_t1_x M x))
      (Relation.EqvGen.trans _ M.newFlag2 _ (vRel_t2 M.extT2_new0)
        (Relation.EqvGen.trans _ M.newFlag1 _ (vRel_t1 (cc_t1_new2 M x))
          (Relation.EqvGen.trans _ M.newFlag3 _ (vRel_t2 M.extT2_new1) (vRel_t1 (cc_t1_new3 M x)))))
  by_cases h1 : u = x
  · subst h1; exact hx_to_t1x
  · by_cases h2 : u = M.t1 x
    · subst h2; rw [hM.t1_t1]; exact hx_to_t1x.symm
    · exact vRel_t1 (cc_t1_other M x u h1 h2)

private theorem cc_fStep_old_t1 (hM : M.IsClosed) (x u : Fin M.F) :
    Relation.EqvGen (M.addCrosscap x).fStep (M.oldFlag u) (M.oldFlag (M.t1 u)) := by
  have hx_to_t1x : Relation.EqvGen (M.addCrosscap x).fStep (M.oldFlag x) (M.oldFlag (M.t1 x)) :=
    Relation.EqvGen.trans _ M.newFlag0 _ (fRel_t1 (cc_t1_x M x))
      (Relation.EqvGen.trans _ M.newFlag1 _ (fRel_t0 M.extT0_new0)
        (Relation.EqvGen.trans _ M.newFlag2 _ (fRel_t1 (cc_t1_new1 M x))
          (Relation.EqvGen.trans _ M.newFlag3 _ (fRel_t0 M.extT0_new2) (fRel_t1 (cc_t1_new3 M x)))))
  by_cases h1 : u = x
  · subst h1; exact hx_to_t1x
  · by_cases h2 : u = M.t1 x
    · subst h2; rw [hM.t1_t1]; exact hx_to_t1x.symm
    · exact fRel_t1 (cc_t1_other M x u h1 h2)

theorem addCrosscap_isClosed (hM : M.IsClosed) (x : Fin M.F) : (M.addCrosscap x).IsClosed := by
  refine ⟨by dsimp [addCrosscap]; omega, ?_, ?_, ?_, ?_⟩
  · intro z
    refine ⟨?_, ?_, ?_⟩
    · rcases M.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl <;> simp [addCrosscap, hM.t0_t0]
    · rcases M.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
      · by_cases h1 : u = x
        · subst h1; rw [cc_t1_x, cc_t1_new0]
        · by_cases h2 : u = M.t1 x
          · subst h2; rw [cc_t1_t1x hM, cc_t1_new3]
          · rw [cc_t1_other M x u h1 h2,
                cc_t1_other M x (M.t1 u) (fun h => h2 (by rw [← h, hM.t1_t1]))
                  (fun h => h1 (hM.t1_injective h)), hM.t1_t1]
      · rw [cc_t1_new0, cc_t1_x]
      · rw [cc_t1_new1, cc_t1_new2]
      · rw [cc_t1_new2, cc_t1_new1]
      · rw [cc_t1_new3, cc_t1_t1x hM]
    · rcases M.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl <;> simp [addCrosscap, hM.t2_t2]
  · intro z
    refine ⟨?_, ?_, ?_⟩
    · rcases M.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
      · change M.extT0 (M.oldFlag u) ≠ _; simp [hM.t0_ne]
      all_goals
        change M.extT0 _ ≠ _
        simp only [extT0_new0, extT0_new1, extT0_new2, extT0_new3]
        intro h; have := congrArg Fin.val h; simp [newFlag0, newFlag1, newFlag2, newFlag3] at this
    · rcases M.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
      · by_cases h1 : u = x
        · subst h1; rw [cc_t1_x]; exact (M.oldFlag_ne_newFlag0 _).symm
        · by_cases h2 : u = M.t1 x
          · subst h2; rw [cc_t1_t1x hM]; exact (M.oldFlag_ne_newFlag3 _).symm
          · rw [cc_t1_other M x u h1 h2]; exact M.oldFlag_injective.ne (hM.t1_ne u)
      · rw [cc_t1_new0]; exact M.oldFlag_ne_newFlag0 _
      · rw [cc_t1_new1]; intro h; have := congrArg Fin.val h; simp [newFlag1, newFlag2] at this
      · rw [cc_t1_new2]; intro h; have := congrArg Fin.val h; simp [newFlag1, newFlag2] at this
      · rw [cc_t1_new3]; exact M.oldFlag_ne_newFlag3 _
    · rcases M.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
      · change M.extT2 (M.oldFlag u) ≠ _; simp [hM.t2_ne]
      all_goals
        change M.extT2 _ ≠ _
        simp only [extT2_new0, extT2_new1, extT2_new2, extT2_new3]
        intro h; have := congrArg Fin.val h; simp [newFlag0, newFlag1, newFlag2, newFlag3] at this
  · intro z
    refine ⟨?_, ?_⟩
    · rcases M.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl <;> simp [addCrosscap, hM.t0_t2]
    · rcases M.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
      · change M.extT0 (M.oldFlag u) ≠ M.extT2 (M.oldFlag u); simp [hM.t0_ne_t2]
      all_goals
        change M.extT0 _ ≠ M.extT2 _
        simp only [extT0_new0, extT0_new1, extT0_new2, extT0_new3, extT2_new0, extT2_new1, extT2_new2, extT2_new3]
        intro h; have := congrArg Fin.val h; simp [newFlag0, newFlag1, newFlag2, newFlag3] at this
  · intro z₁ z₂
    have hold : ∀ u v : Fin M.F, Relation.EqvGen (M.addCrosscap x).step (M.oldFlag u) (M.oldFlag v) := by
      intro u v
      exact eqvGen_map_eqvGen M.oldFlag (fun a b hab => by
        rcases hab with rfl | rfl | rfl
        · exact sRel_t0 (M.extT0_old a)
        · exact (cc_vStep_old_t1 hM x a).mono (fun _ _ hr => by rcases hr with rfl | rfl <;> simp [Map.step])
        · exact sRel_t2 (M.extT2_old a)) (hM.connected u v)
    have hto : ∀ z : Fin (M.addCrosscap x).F,
        Relation.EqvGen (M.addCrosscap x).step z (M.oldFlag x) := by
      intro z
      rcases M.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
      · exact hold u x
      · exact sRel_t1 (cc_t1_new0 M x)
      · exact Relation.EqvGen.trans _ M.newFlag0 _ (sRel_t0 M.extT0_new1) (sRel_t1 (cc_t1_new0 M x))
      · exact Relation.EqvGen.trans _ M.newFlag0 _ (sRel_t2 M.extT2_new2) (sRel_t1 (cc_t1_new0 M x))
      · exact Relation.EqvGen.trans _ (M.oldFlag (M.t1 x)) _ (sRel_t1 (cc_t1_new3 M x)) (hold _ x)
    exact Relation.EqvGen.trans _ (M.oldFlag x) _ (hto z₁) (hto z₂).symm

theorem card_vStep_addCrosscap (hM : M.IsClosed) (x : Fin M.F) :
    Nat.card (Quot (M.addCrosscap x).vStep) = Nat.card (Quot M.vStep) := by
  let cls : Fin (M.addCrosscap x).F → Quot M.vStep := fun z =>
    if h : z.1 < M.F then Quot.mk M.vStep ⟨z.1, h⟩ else Quot.mk M.vStep x
  have hcls_old : ∀ u : Fin M.F, cls (M.oldFlag u) = Quot.mk M.vStep u := fun u => by
    simp [cls, oldFlag, u.2]
  have hsurj : Function.Surjective cls := fun q =>
    let ⟨u, hu⟩ := Quot.exists_rep q; ⟨M.oldFlag u, by rw [hcls_old, hu]⟩
  have hinv : ∀ a b, (M.addCrosscap x).vStep a b → cls a = cls b := by
    intro a b hab
    rcases hab with rfl | rfl
    · rcases M.cases_add4 a with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
      · by_cases h1 : u = x
        · subst h1; rw [cc_t1_x, hcls_old]; simp [cls, newFlag0]
        · by_cases h2 : u = M.t1 x
          · subst h2; rw [cc_t1_t1x hM, hcls_old]; simp [cls, newFlag3]; exact (M.sameVertex_t1 x).symm
          · rw [cc_t1_other M x u h1 h2, hcls_old, hcls_old]; exact M.sameVertex_t1 u
      · rw [cc_t1_new0, hcls_old]; simp [cls, newFlag0]
      · rw [cc_t1_new1]; simp [cls, newFlag1, newFlag2]
      · rw [cc_t1_new2]; simp [cls, newFlag1, newFlag2]
      · rw [cc_t1_new3, hcls_old]; simp [cls, newFlag3]; exact M.sameVertex_t1 x
    · rcases M.cases_add4 a with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
      · change cls (M.oldFlag u) = cls (M.extT2 (M.oldFlag u))
        rw [extT2_old, hcls_old, hcls_old]; exact M.sameVertex_t2 u
      all_goals change cls _ = cls (M.extT2 _); simp [cls, extT2, newFlag0, newFlag1, newFlag2, newFlag3]
  have hold_conn : ∀ u v : Fin M.F, M.SameVertex u v →
      Relation.EqvGen (M.addCrosscap x).vStep (M.oldFlag u) (M.oldFlag v) := fun u v huv =>
    eqvGen_map_eqvGen M.oldFlag (fun a b hab => by
      rcases hab with rfl | rfl
      · exact cc_vStep_old_t1 hM x a
      · exact vRel_t2 (M.extT2_old a)) (sameVertex_iff_eqvGen.mp huv)
  have hto_old : ∀ z : Fin (M.addCrosscap x).F,
      ∃ u : Fin M.F, cls z = Quot.mk M.vStep u ∧ Relation.EqvGen (M.addCrosscap x).vStep z (M.oldFlag u) := by
    intro z
    rcases M.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
    · exact ⟨u, hcls_old u, Relation.EqvGen.refl _⟩
    · exact ⟨x, by simp [cls, newFlag0], vRel_t1 (cc_t1_new0 M x)⟩
    · exact ⟨M.t1 x, by simp [cls, newFlag1]; exact M.sameVertex_t1 x,
        Relation.EqvGen.trans _ M.newFlag3 _ (vRel_t2 M.extT2_new1) (vRel_t1 (cc_t1_new3 M x))⟩
    · exact ⟨x, by simp [cls, newFlag2],
        Relation.EqvGen.trans _ M.newFlag0 _ (vRel_t2 M.extT2_new2) (vRel_t1 (cc_t1_new0 M x))⟩
    · exact ⟨M.t1 x, by simp [cls, newFlag3]; exact M.sameVertex_t1 x, vRel_t1 (cc_t1_new3 M x)⟩
  have hconn : ∀ a b, cls a = cls b → Relation.EqvGen (M.addCrosscap x).vStep a b := by
    intro a b hab
    obtain ⟨u, hu, hau⟩ := hto_old a
    obtain ⟨v, hv, hbv⟩ := hto_old b
    exact Relation.EqvGen.trans _ (M.oldFlag u) _ hau
      (Relation.EqvGen.trans _ (M.oldFlag v) _ (hold_conn u v (hu.symm.trans (hab.trans hv))) hbv.symm)
  exact card_quot_eq_of_cls cls hsurj hinv hconn

theorem card_fStep_addCrosscap (hM : M.IsClosed) (x : Fin M.F) :
    Nat.card (Quot (M.addCrosscap x).fStep) = Nat.card (Quot M.fStep) := by
  let cls : Fin (M.addCrosscap x).F → Quot M.fStep := fun z =>
    if h : z.1 < M.F then Quot.mk M.fStep ⟨z.1, h⟩ else Quot.mk M.fStep x
  have hcls_old : ∀ u : Fin M.F, cls (M.oldFlag u) = Quot.mk M.fStep u := fun u => by
    simp [cls, oldFlag, u.2]
  have hsurj : Function.Surjective cls := fun q =>
    let ⟨u, hu⟩ := Quot.exists_rep q; ⟨M.oldFlag u, by rw [hcls_old, hu]⟩
  have hinv : ∀ a b, (M.addCrosscap x).fStep a b → cls a = cls b := by
    intro a b hab
    rcases hab with rfl | rfl
    · rcases M.cases_add4 a with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
      · change cls (M.oldFlag u) = cls (M.extT0 (M.oldFlag u))
        rw [extT0_old, hcls_old, hcls_old]; exact M.sameFace_t0 u
      all_goals change cls _ = cls (M.extT0 _); simp [cls, extT0, newFlag0, newFlag1, newFlag2, newFlag3]
    · rcases M.cases_add4 a with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
      · by_cases h1 : u = x
        · subst h1; rw [cc_t1_x, hcls_old]; simp [cls, newFlag0]
        · by_cases h2 : u = M.t1 x
          · subst h2; rw [cc_t1_t1x hM, hcls_old]; simp [cls, newFlag3]; exact (M.sameFace_t1 x).symm
          · rw [cc_t1_other M x u h1 h2, hcls_old, hcls_old]; exact M.sameFace_t1 u
      · rw [cc_t1_new0, hcls_old]; simp [cls, newFlag0]
      · rw [cc_t1_new1]; simp [cls, newFlag1, newFlag2]
      · rw [cc_t1_new2]; simp [cls, newFlag1, newFlag2]
      · rw [cc_t1_new3, hcls_old]; simp [cls, newFlag3]; exact M.sameFace_t1 x
  have hold_conn : ∀ u v : Fin M.F, M.SameFace u v →
      Relation.EqvGen (M.addCrosscap x).fStep (M.oldFlag u) (M.oldFlag v) := fun u v huv =>
    eqvGen_map_eqvGen M.oldFlag (fun a b hab => by
      rcases hab with rfl | rfl
      · exact fRel_t0 (M.extT0_old a)
      · exact cc_fStep_old_t1 hM x a) (sameFace_iff_eqvGen.mp huv)
  have hto_old : ∀ z : Fin (M.addCrosscap x).F,
      ∃ u : Fin M.F, cls z = Quot.mk M.fStep u ∧ Relation.EqvGen (M.addCrosscap x).fStep z (M.oldFlag u) := by
    intro z
    rcases M.cases_add4 z with ⟨u, rfl⟩ | rfl | rfl | rfl | rfl
    · exact ⟨u, hcls_old u, Relation.EqvGen.refl _⟩
    · exact ⟨x, by simp [cls, newFlag0], fRel_t1 (cc_t1_new0 M x)⟩
    · exact ⟨x, by simp [cls, newFlag1],
        Relation.EqvGen.trans _ M.newFlag0 _ (fRel_t0 M.extT0_new1) (fRel_t1 (cc_t1_new0 M x))⟩
    · exact ⟨M.t1 x, by simp [cls, newFlag2]; exact M.sameFace_t1 x,
        Relation.EqvGen.trans _ M.newFlag3 _ (fRel_t0 M.extT0_new2) (fRel_t1 (cc_t1_new3 M x))⟩
    · exact ⟨M.t1 x, by simp [cls, newFlag3]; exact M.sameFace_t1 x, fRel_t1 (cc_t1_new3 M x)⟩
  have hconn : ∀ a b, cls a = cls b → Relation.EqvGen (M.addCrosscap x).fStep a b := by
    intro a b hab
    obtain ⟨u, hu, hau⟩ := hto_old a
    obtain ⟨v, hv, hbv⟩ := hto_old b
    exact Relation.EqvGen.trans _ (M.oldFlag u) _ hau
      (Relation.EqvGen.trans _ (M.oldFlag v) _ (hold_conn u v (hu.symm.trans (hab.trans hv))) hbv.symm)
  exact card_quot_eq_of_cls cls hsurj hinv hconn

/-- Adding a crosscap decreases the Euler characteristic by `1`. -/
theorem eulerChar_addCrosscap (hM : M.IsClosed) (x : Fin M.F) :
    (M.addCrosscap x).eulerChar = M.eulerChar - 1 := by
  have hM' := addCrosscap_isClosed hM x
  unfold eulerChar
  rw [card_vStep_addCrosscap hM, card_eStep_add4 hM hM' rfl, card_fStep_addCrosscap hM]
  omega

/-- Adding a crosscap always yields a nonorientable map. -/
theorem not_isOrientable_addCrosscap (M : Map) (x : Fin M.F) :
    ¬ (M.addCrosscap x).IsOrientable := by
  rintro ⟨c, hc⟩
  have h01 : c M.newFlag1 ≠ c M.newFlag0 := by
    have := (hc M.newFlag0).1
    rwa [show (M.addCrosscap x).t0 M.newFlag0 = M.newFlag1 from M.extT0_new0] at this
  have h12 : c M.newFlag2 ≠ c M.newFlag1 := by
    have := (hc M.newFlag1).2.1
    rwa [cc_t1_new1] at this
  have h02 : c M.newFlag2 ≠ c M.newFlag0 := by
    have := (hc M.newFlag0).2.2
    rwa [show (M.addCrosscap x).t2 M.newFlag0 = M.newFlag2 from M.extT2_new0] at this
  exact h02 (bool_ne2 h01 h12)

end AddCrosscap

/-! ## 2. Adding a handle inside a face (`addHandle`) -/

/-- Add a handle (two interlocking untwisted loops, 8 flags) inside the face of `x` at corner `x`. -/
abbrev addHandle (M : Map) (x : Fin M.F) : Map where
  F := M.F + 8
  t0 z :=
    if h : z.1 < M.F then ⟨(M.t0 ⟨z.1, h⟩).1, by omega⟩
    else if z.1 = M.F then ⟨M.F + 1, by omega⟩
    else if z.1 = M.F + 1 then ⟨M.F, by omega⟩
    else if z.1 = M.F + 2 then ⟨M.F + 3, by omega⟩
    else if z.1 = M.F + 3 then ⟨M.F + 2, by omega⟩
    else if z.1 = M.F + 4 then ⟨M.F + 5, by omega⟩
    else if z.1 = M.F + 5 then ⟨M.F + 4, by omega⟩
    else if z.1 = M.F + 6 then ⟨M.F + 7, by omega⟩
    else ⟨M.F + 6, by omega⟩
  t1 z :=
    if h : z.1 < M.F then
      let u : Fin M.F := ⟨z.1, h⟩
      if u = x then ⟨M.F, by omega⟩
      else if u = M.t1 x then ⟨M.F + 5, by omega⟩
      else ⟨(M.t1 u).1, by omega⟩
    else if z.1 = M.F then ⟨x.1, by omega⟩
    else if z.1 = M.F + 1 then ⟨M.F + 7, by omega⟩
    else if z.1 = M.F + 2 then ⟨M.F + 4, by omega⟩
    else if z.1 = M.F + 3 then ⟨M.F + 6, by omega⟩
    else if z.1 = M.F + 4 then ⟨M.F + 2, by omega⟩
    else if z.1 = M.F + 5 then ⟨(M.t1 x).1, by omega⟩
    else if z.1 = M.F + 6 then ⟨M.F + 3, by omega⟩
    else ⟨M.F + 1, by omega⟩
  t2 z :=
    if h : z.1 < M.F then ⟨(M.t2 ⟨z.1, h⟩).1, by omega⟩
    else if z.1 = M.F then ⟨M.F + 2, by omega⟩
    else if z.1 = M.F + 1 then ⟨M.F + 3, by omega⟩
    else if z.1 = M.F + 2 then ⟨M.F, by omega⟩
    else if z.1 = M.F + 3 then ⟨M.F + 1, by omega⟩
    else if z.1 = M.F + 4 then ⟨M.F + 6, by omega⟩
    else if z.1 = M.F + 5 then ⟨M.F + 7, by omega⟩
    else if z.1 = M.F + 6 then ⟨M.F + 4, by omega⟩
    else ⟨M.F + 5, by omega⟩

section AddHandle

variable {M : Map} {x : Fin M.F}

private abbrev hOld (M : Map) (u : Fin M.F) : Fin (M.F + 8) := ⟨u.1, by omega⟩
private abbrev hNew (M : Map) (k : Fin 8) : Fin (M.F + 8) := ⟨M.F + k.1, by omega⟩

private theorem cases_add8 (M : Map) (z : Fin (M.F + 8)) :
    (∃ u : Fin M.F, z = hOld M u) ∨ (∃ k : Fin 8, z = hNew M k) := by
  by_cases h : z.1 < M.F
  · exact Or.inl ⟨⟨z.1, h⟩, Fin.ext rfl⟩
  · exact Or.inr ⟨⟨z.1 - M.F, by omega⟩, Fin.ext (by dsimp [hNew]; omega)⟩

private theorem hOld_inj (M : Map) {a b : Fin M.F} : hOld M a = hOld M b ↔ a = b :=
  ⟨fun h => Fin.ext (by simpa [hOld] using congrArg Fin.val h), fun h => by rw [h]⟩

private theorem hOld_ne_hNew (M : Map) (u : Fin M.F) (k : Fin 8) : hOld M u ≠ hNew M k := by
  intro h; have := congrArg Fin.val h; simp [hOld, hNew] at this; omega

private theorem h_t0_old (M : Map) (x u : Fin M.F) :
    (M.addHandle x).t0 (hOld M u) = hOld M (M.t0 u) := by simp [addHandle, hOld, u.2]

private theorem h_t2_old (M : Map) (x u : Fin M.F) :
    (M.addHandle x).t2 (hOld M u) = hOld M (M.t2 u) := by simp [addHandle, hOld, u.2]

private theorem h_t1_x (M : Map) (x : Fin M.F) :
    (M.addHandle x).t1 (hOld M x) = hNew M 0 := by simp [addHandle, hOld, hNew, x.2]

private theorem h_t1_t1x (hM : M.IsClosed) (x : Fin M.F) :
    (M.addHandle x).t1 (hOld M (M.t1 x)) = hNew M 5 := by
  simp [addHandle, hOld, hNew, (M.t1 x).2, hM.t1_ne x]

private theorem h_t1_other (M : Map) (x u : Fin M.F) (h1 : u ≠ x) (h2 : u ≠ M.t1 x) :
    (M.addHandle x).t1 (hOld M u) = hOld M (M.t1 u) := by
  simp [addHandle, hOld, u.2, h1, h2]

private theorem h_t1_new0 (M : Map) (x : Fin M.F) : (M.addHandle x).t1 (hNew M 0) = hOld M x := by
  simp [addHandle, hOld, hNew]
private theorem h_t1_new5 (M : Map) (x : Fin M.F) : (M.addHandle x).t1 (hNew M 5) = hOld M (M.t1 x) := by
  simp [addHandle, hOld, hNew]

private theorem handle_vStep_old_t1 (hM : M.IsClosed) (x u : Fin M.F) :
    Relation.EqvGen (M.addHandle x).vStep (hOld M u) (hOld M (M.t1 u)) := by
  have hx_to_t1x : Relation.EqvGen (M.addHandle x).vStep (hOld M x) (hOld M (M.t1 x)) := by
    refine Relation.EqvGen.trans _ (hNew M 0) _ (vRel_t1 (h_t1_x M x)) ?_
    refine Relation.EqvGen.trans _ (hNew M 2) _ (vRel_t2 (by simp [addHandle, hNew])) ?_
    refine Relation.EqvGen.trans _ (hNew M 4) _ (vRel_t1 (by simp [addHandle, hNew])) ?_
    refine Relation.EqvGen.trans _ (hNew M 6) _ (vRel_t2 (by simp [addHandle, hNew])) ?_
    refine Relation.EqvGen.trans _ (hNew M 3) _ (vRel_t1 (by simp [addHandle, hNew])) ?_
    refine Relation.EqvGen.trans _ (hNew M 1) _ (vRel_t2 (by simp [addHandle, hNew])) ?_
    refine Relation.EqvGen.trans _ (hNew M 7) _ (vRel_t1 (by simp [addHandle, hNew])) ?_
    refine Relation.EqvGen.trans _ (hNew M 5) _ (vRel_t2 (by simp [addHandle, hNew])) ?_
    exact vRel_t1 (h_t1_new5 M x)
  by_cases h1 : u = x
  · subst h1; exact hx_to_t1x
  · by_cases h2 : u = M.t1 x
    · subst h2; rw [hM.t1_t1]; exact hx_to_t1x.symm
    · exact vRel_t1 (h_t1_other M x u h1 h2)

private theorem handle_fStep_old_t1 (hM : M.IsClosed) (x u : Fin M.F) :
    Relation.EqvGen (M.addHandle x).fStep (hOld M u) (hOld M (M.t1 u)) := by
  have hx_to_t1x : Relation.EqvGen (M.addHandle x).fStep (hOld M x) (hOld M (M.t1 x)) := by
    refine Relation.EqvGen.trans _ (hNew M 0) _ (fRel_t1 (h_t1_x M x)) ?_
    refine Relation.EqvGen.trans _ (hNew M 1) _ (fRel_t0 (by simp [addHandle, hNew])) ?_
    refine Relation.EqvGen.trans _ (hNew M 7) _ (fRel_t1 (by simp [addHandle, hNew])) ?_
    refine Relation.EqvGen.trans _ (hNew M 6) _ (fRel_t0 (by simp [addHandle, hNew])) ?_
    refine Relation.EqvGen.trans _ (hNew M 3) _ (fRel_t1 (by simp [addHandle, hNew])) ?_
    refine Relation.EqvGen.trans _ (hNew M 2) _ (fRel_t0 (by simp [addHandle, hNew])) ?_
    refine Relation.EqvGen.trans _ (hNew M 4) _ (fRel_t1 (by simp [addHandle, hNew])) ?_
    refine Relation.EqvGen.trans _ (hNew M 5) _ (fRel_t0 (by simp [addHandle, hNew])) ?_
    exact fRel_t1 (h_t1_new5 M x)
  by_cases h1 : u = x
  · subst h1; exact hx_to_t1x
  · by_cases h2 : u = M.t1 x
    · subst h2; rw [hM.t1_t1]; exact hx_to_t1x.symm
    · exact fRel_t1 (h_t1_other M x u h1 h2)

theorem addHandle_isClosed (hM : M.IsClosed) (x : Fin M.F) : (M.addHandle x).IsClosed := by
  refine ⟨by dsimp [addHandle]; omega, ?_, ?_, ?_, ?_⟩
  · intro z
    refine ⟨?_, ?_, ?_⟩
    · rcases cases_add8 M z with ⟨u, rfl⟩ | ⟨k, rfl⟩
      · rw [h_t0_old, h_t0_old, hM.t0_t0]
      · fin_cases k <;> simp [addHandle, hNew]
    · rcases cases_add8 M z with ⟨u, rfl⟩ | ⟨k, rfl⟩
      · by_cases h1 : u = x
        · subst h1; rw [h_t1_x, h_t1_new0]
        · by_cases h2 : u = M.t1 x
          · subst h2; rw [h_t1_t1x hM, h_t1_new5]
          · rw [h_t1_other M x u h1 h2,
                h_t1_other M x (M.t1 u) (fun h => h2 (by rw [← h, hM.t1_t1]))
                  (fun h => h1 (hM.t1_injective h)), hM.t1_t1]
      · fin_cases k
        · change (M.addHandle x).t1 ((M.addHandle x).t1 (hNew M 0)) = hNew M 0; rw [h_t1_new0, h_t1_x]
        · simp [addHandle, hNew]
        · simp [addHandle, hNew]
        · simp [addHandle, hNew]
        · simp [addHandle, hNew]
        · change (M.addHandle x).t1 ((M.addHandle x).t1 (hNew M 5)) = hNew M 5; rw [h_t1_new5, h_t1_t1x hM]
        · simp [addHandle, hNew]
        · simp [addHandle, hNew]
    · rcases cases_add8 M z with ⟨u, rfl⟩ | ⟨k, rfl⟩
      · rw [h_t2_old, h_t2_old, hM.t2_t2]
      · fin_cases k <;> simp [addHandle, hNew]
  · intro z
    refine ⟨?_, ?_, ?_⟩
    · rcases cases_add8 M z with ⟨u, rfl⟩ | ⟨k, rfl⟩
      · rw [h_t0_old]; exact (hOld_inj M).ne.mpr (hM.t0_ne u)
      · fin_cases k <;> (intro h; have := congrArg Fin.val h; simp [addHandle, hNew] at this)
    · rcases cases_add8 M z with ⟨u, rfl⟩ | ⟨k, rfl⟩
      · by_cases h1 : u = x
        · subst h1; rw [h_t1_x]; exact (hOld_ne_hNew M u 0).symm
        · by_cases h2 : u = M.t1 x
          · subst h2; rw [h_t1_t1x hM]; exact (hOld_ne_hNew M _ 5).symm
          · rw [h_t1_other M x u h1 h2]; exact (hOld_inj M).ne.mpr (hM.t1_ne u)
      · fin_cases k
        · change (M.addHandle x).t1 (hNew M 0) ≠ hNew M 0; rw [h_t1_new0]; exact hOld_ne_hNew M x 0
        · intro h; have := congrArg Fin.val h; simp [addHandle, hNew] at this
        · intro h; have := congrArg Fin.val h; simp [addHandle, hNew] at this
        · intro h; have := congrArg Fin.val h; simp [addHandle, hNew] at this
        · intro h; have := congrArg Fin.val h; simp [addHandle, hNew] at this
        · change (M.addHandle x).t1 (hNew M 5) ≠ hNew M 5; rw [h_t1_new5]; exact hOld_ne_hNew M (M.t1 x) 5
        · intro h; have := congrArg Fin.val h; simp [addHandle, hNew] at this
        · intro h; have := congrArg Fin.val h; simp [addHandle, hNew] at this
    · rcases cases_add8 M z with ⟨u, rfl⟩ | ⟨k, rfl⟩
      · rw [h_t2_old]; exact (hOld_inj M).ne.mpr (hM.t2_ne u)
      · fin_cases k <;> (intro h; have := congrArg Fin.val h; simp [addHandle, hNew] at this)
  · intro z
    refine ⟨?_, ?_⟩
    · rcases cases_add8 M z with ⟨u, rfl⟩ | ⟨k, rfl⟩
      · rw [h_t2_old, h_t0_old, h_t0_old, h_t2_old, hM.t0_t2]
      · fin_cases k <;> simp [addHandle, hNew]
    · rcases cases_add8 M z with ⟨u, rfl⟩ | ⟨k, rfl⟩
      · rw [h_t0_old, h_t2_old]; exact (hOld_inj M).ne.mpr (hM.t0_ne_t2 u)
      · fin_cases k <;> (intro h; have := congrArg Fin.val h; simp [addHandle, hNew] at this)
  · intro z₁ z₂
    have hold : ∀ u v : Fin M.F, Relation.EqvGen (M.addHandle x).step (hOld M u) (hOld M v) := fun u v =>
      eqvGen_map_eqvGen (hOld M) (fun a b hab => by
        rcases hab with rfl | rfl | rfl
        · exact sRel_t0 (h_t0_old M x a)
        · exact (handle_vStep_old_t1 hM x a).mono (fun _ _ hr => by rcases hr with rfl | rfl <;> simp [Map.step])
        · exact sRel_t2 (h_t2_old M x a)) (hM.connected u v)
    have hnew_to_x : ∀ k : Fin 8, Relation.EqvGen (M.addHandle x).vStep (hNew M k) (hOld M x) := by
      have p0 : Relation.EqvGen (M.addHandle x).vStep (hNew M 0) (hOld M x) := vRel_t1 (h_t1_new0 M x)
      have p2 : Relation.EqvGen (M.addHandle x).vStep (hNew M 2) (hOld M x) :=
        Relation.EqvGen.trans _ (hNew M 0) _ (vRel_t2 (by simp [addHandle, hNew])) p0
      have p4 : Relation.EqvGen (M.addHandle x).vStep (hNew M 4) (hOld M x) :=
        Relation.EqvGen.trans _ (hNew M 2) _ (vRel_t1 (by simp [addHandle, hNew])) p2
      have p6 : Relation.EqvGen (M.addHandle x).vStep (hNew M 6) (hOld M x) :=
        Relation.EqvGen.trans _ (hNew M 4) _ (vRel_t2 (by simp [addHandle, hNew])) p4
      have p3 : Relation.EqvGen (M.addHandle x).vStep (hNew M 3) (hOld M x) :=
        Relation.EqvGen.trans _ (hNew M 6) _ (vRel_t1 (by simp [addHandle, hNew])) p6
      have p1 : Relation.EqvGen (M.addHandle x).vStep (hNew M 1) (hOld M x) :=
        Relation.EqvGen.trans _ (hNew M 3) _ (vRel_t2 (by simp [addHandle, hNew])) p3
      have p7 : Relation.EqvGen (M.addHandle x).vStep (hNew M 7) (hOld M x) :=
        Relation.EqvGen.trans _ (hNew M 1) _ (vRel_t1 (by simp [addHandle, hNew])) p1
      have p5 : Relation.EqvGen (M.addHandle x).vStep (hNew M 5) (hOld M x) :=
        Relation.EqvGen.trans _ (hNew M 7) _ (vRel_t2 (by simp [addHandle, hNew])) p7
      intro k; fin_cases k <;> assumption
    have hto : ∀ z : Fin (M.addHandle x).F,
        Relation.EqvGen (M.addHandle x).step z (hOld M x) := by
      intro z
      rcases cases_add8 M z with ⟨u, rfl⟩ | ⟨k, rfl⟩
      · exact hold u x
      · exact (hnew_to_x k).mono (fun _ _ hr => by rcases hr with rfl | rfl <;> simp [Map.step])
    exact Relation.EqvGen.trans _ (hOld M x) _ (hto z₁) (hto z₂).symm

theorem card_vStep_addHandle (hM : M.IsClosed) (x : Fin M.F) :
    Nat.card (Quot (M.addHandle x).vStep) = Nat.card (Quot M.vStep) := by
  let cls : Fin (M.addHandle x).F → Quot M.vStep := fun z =>
    if h : z.1 < M.F then Quot.mk M.vStep ⟨z.1, h⟩ else Quot.mk M.vStep x
  have hcls_old : ∀ u : Fin M.F, cls (hOld M u) = Quot.mk M.vStep u := fun u => by simp [cls, hOld, u.2]
  have hcls_new : ∀ k : Fin 8, cls (hNew M k) = Quot.mk M.vStep x := fun k => by
    simp [cls, hNew, show ¬ M.F + k.1 < M.F by omega]
  have hsurj : Function.Surjective cls := fun q =>
    let ⟨u, hu⟩ := Quot.exists_rep q; ⟨hOld M u, by rw [hcls_old, hu]⟩
  have hinv : ∀ a b, (M.addHandle x).vStep a b → cls a = cls b := by
    intro a b hab
    rcases hab with rfl | rfl
    · rcases cases_add8 M a with ⟨u, rfl⟩ | ⟨k, rfl⟩
      · by_cases h1 : u = x
        · subst h1; rw [h_t1_x, hcls_old, hcls_new]
        · by_cases h2 : u = M.t1 x
          · subst h2; rw [h_t1_t1x hM, hcls_old, hcls_new]; exact (M.sameVertex_t1 x).symm
          · rw [h_t1_other M x u h1 h2, hcls_old, hcls_old]; exact M.sameVertex_t1 u
      · fin_cases k
        · change cls (hNew M 0) = cls ((M.addHandle x).t1 (hNew M 0)); rw [h_t1_new0, hcls_old, hcls_new]
        · simp [addHandle, cls, hNew]
        · simp [addHandle, cls, hNew]
        · simp [addHandle, cls, hNew]
        · simp [addHandle, cls, hNew]
        · change cls (hNew M 5) = cls ((M.addHandle x).t1 (hNew M 5)); rw [h_t1_new5, hcls_old, hcls_new]; exact M.sameVertex_t1 x
        · simp [addHandle, cls, hNew]
        · simp [addHandle, cls, hNew]
    · rcases cases_add8 M a with ⟨u, rfl⟩ | ⟨k, rfl⟩
      · rw [h_t2_old, hcls_old, hcls_old]; exact M.sameVertex_t2 u
      · fin_cases k <;> simp [addHandle, cls, hNew]
  have hold_conn : ∀ u v : Fin M.F, M.SameVertex u v →
      Relation.EqvGen (M.addHandle x).vStep (hOld M u) (hOld M v) := fun u v huv =>
    eqvGen_map_eqvGen (hOld M) (fun a b hab => by
      rcases hab with rfl | rfl
      · exact handle_vStep_old_t1 hM x a
      · exact vRel_t2 (h_t2_old M x a)) (sameVertex_iff_eqvGen.mp huv)
  have hnew_to_x : ∀ k : Fin 8, Relation.EqvGen (M.addHandle x).vStep (hNew M k) (hOld M x) := by
    have p0 : Relation.EqvGen (M.addHandle x).vStep (hNew M 0) (hOld M x) := vRel_t1 (h_t1_new0 M x)
    have p2 : Relation.EqvGen (M.addHandle x).vStep (hNew M 2) (hOld M x) :=
      Relation.EqvGen.trans _ (hNew M 0) _ (vRel_t2 (by simp [addHandle, hNew])) p0
    have p4 : Relation.EqvGen (M.addHandle x).vStep (hNew M 4) (hOld M x) :=
      Relation.EqvGen.trans _ (hNew M 2) _ (vRel_t1 (by simp [addHandle, hNew])) p2
    have p6 : Relation.EqvGen (M.addHandle x).vStep (hNew M 6) (hOld M x) :=
      Relation.EqvGen.trans _ (hNew M 4) _ (vRel_t2 (by simp [addHandle, hNew])) p4
    have p3 : Relation.EqvGen (M.addHandle x).vStep (hNew M 3) (hOld M x) :=
      Relation.EqvGen.trans _ (hNew M 6) _ (vRel_t1 (by simp [addHandle, hNew])) p6
    have p1 : Relation.EqvGen (M.addHandle x).vStep (hNew M 1) (hOld M x) :=
      Relation.EqvGen.trans _ (hNew M 3) _ (vRel_t2 (by simp [addHandle, hNew])) p3
    have p7 : Relation.EqvGen (M.addHandle x).vStep (hNew M 7) (hOld M x) :=
      Relation.EqvGen.trans _ (hNew M 1) _ (vRel_t1 (by simp [addHandle, hNew])) p1
    have p5 : Relation.EqvGen (M.addHandle x).vStep (hNew M 5) (hOld M x) :=
      Relation.EqvGen.trans _ (hNew M 7) _ (vRel_t2 (by simp [addHandle, hNew])) p7
    intro k; fin_cases k <;> assumption
  have hto_old : ∀ z : Fin (M.addHandle x).F,
      ∃ u : Fin M.F, cls z = Quot.mk M.vStep u ∧ Relation.EqvGen (M.addHandle x).vStep z (hOld M u) := by
    intro z
    rcases cases_add8 M z with ⟨u, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨u, hcls_old u, Relation.EqvGen.refl _⟩
    · exact ⟨x, hcls_new k, hnew_to_x k⟩
  have hconn : ∀ a b, cls a = cls b → Relation.EqvGen (M.addHandle x).vStep a b := by
    intro a b hab
    obtain ⟨u, hu, hau⟩ := hto_old a
    obtain ⟨v, hv, hbv⟩ := hto_old b
    exact Relation.EqvGen.trans _ (hOld M u) _ hau
      (Relation.EqvGen.trans _ (hOld M v) _ (hold_conn u v (hu.symm.trans (hab.trans hv))) hbv.symm)
  exact card_quot_eq_of_cls cls hsurj hinv hconn

theorem card_eStep_addHandle (hM : M.IsClosed) (x : Fin M.F) :
    Nat.card (Quot (M.addHandle x).eStep) = Nat.card (Quot M.eStep) + 2 := by
  have hM' := addHandle_isClosed hM x
  have h1 := M.F_eq_four_mul_edges hM
  have h2 := (M.addHandle x).F_eq_four_mul_edges hM'
  change M.F + 8 = 4 * Nat.card (Quot (M.addHandle x).eStep) at h2
  omega

theorem card_fStep_addHandle (hM : M.IsClosed) (x : Fin M.F) :
    Nat.card (Quot (M.addHandle x).fStep) = Nat.card (Quot M.fStep) := by
  let cls : Fin (M.addHandle x).F → Quot M.fStep := fun z =>
    if h : z.1 < M.F then Quot.mk M.fStep ⟨z.1, h⟩ else Quot.mk M.fStep x
  have hcls_old : ∀ u : Fin M.F, cls (hOld M u) = Quot.mk M.fStep u := fun u => by simp [cls, hOld, u.2]
  have hcls_new : ∀ k : Fin 8, cls (hNew M k) = Quot.mk M.fStep x := fun k => by
    simp [cls, hNew, show ¬ M.F + k.1 < M.F by omega]
  have hsurj : Function.Surjective cls := fun q =>
    let ⟨u, hu⟩ := Quot.exists_rep q; ⟨hOld M u, by rw [hcls_old, hu]⟩
  have hinv : ∀ a b, (M.addHandle x).fStep a b → cls a = cls b := by
    intro a b hab
    rcases hab with rfl | rfl
    · rcases cases_add8 M a with ⟨u, rfl⟩ | ⟨k, rfl⟩
      · rw [h_t0_old, hcls_old, hcls_old]; exact M.sameFace_t0 u
      · fin_cases k <;> simp [addHandle, cls, hNew]
    · rcases cases_add8 M a with ⟨u, rfl⟩ | ⟨k, rfl⟩
      · by_cases h1 : u = x
        · subst h1; rw [h_t1_x, hcls_old, hcls_new]
        · by_cases h2 : u = M.t1 x
          · subst h2; rw [h_t1_t1x hM, hcls_old, hcls_new]; exact (M.sameFace_t1 x).symm
          · rw [h_t1_other M x u h1 h2, hcls_old, hcls_old]; exact M.sameFace_t1 u
      · fin_cases k
        · change cls (hNew M 0) = cls ((M.addHandle x).t1 (hNew M 0)); rw [h_t1_new0, hcls_old, hcls_new]
        · simp [addHandle, cls, hNew]
        · simp [addHandle, cls, hNew]
        · simp [addHandle, cls, hNew]
        · simp [addHandle, cls, hNew]
        · change cls (hNew M 5) = cls ((M.addHandle x).t1 (hNew M 5)); rw [h_t1_new5, hcls_old, hcls_new]; exact M.sameFace_t1 x
        · simp [addHandle, cls, hNew]
        · simp [addHandle, cls, hNew]
  have hold_conn : ∀ u v : Fin M.F, M.SameFace u v →
      Relation.EqvGen (M.addHandle x).fStep (hOld M u) (hOld M v) := fun u v huv =>
    eqvGen_map_eqvGen (hOld M) (fun a b hab => by
      rcases hab with rfl | rfl
      · exact fRel_t0 (h_t0_old M x a)
      · exact handle_fStep_old_t1 hM x a) (sameFace_iff_eqvGen.mp huv)
  have hnew_to_x : ∀ k : Fin 8, Relation.EqvGen (M.addHandle x).fStep (hNew M k) (hOld M x) := by
    have p0 : Relation.EqvGen (M.addHandle x).fStep (hNew M 0) (hOld M x) := fRel_t1 (h_t1_new0 M x)
    have p1 : Relation.EqvGen (M.addHandle x).fStep (hNew M 1) (hOld M x) :=
      Relation.EqvGen.trans _ (hNew M 0) _ (fRel_t0 (by simp [addHandle, hNew])) p0
    have p7 : Relation.EqvGen (M.addHandle x).fStep (hNew M 7) (hOld M x) :=
      Relation.EqvGen.trans _ (hNew M 1) _ (fRel_t1 (by simp [addHandle, hNew])) p1
    have p6 : Relation.EqvGen (M.addHandle x).fStep (hNew M 6) (hOld M x) :=
      Relation.EqvGen.trans _ (hNew M 7) _ (fRel_t0 (by simp [addHandle, hNew])) p7
    have p3 : Relation.EqvGen (M.addHandle x).fStep (hNew M 3) (hOld M x) :=
      Relation.EqvGen.trans _ (hNew M 6) _ (fRel_t1 (by simp [addHandle, hNew])) p6
    have p2 : Relation.EqvGen (M.addHandle x).fStep (hNew M 2) (hOld M x) :=
      Relation.EqvGen.trans _ (hNew M 3) _ (fRel_t0 (by simp [addHandle, hNew])) p3
    have p4 : Relation.EqvGen (M.addHandle x).fStep (hNew M 4) (hOld M x) :=
      Relation.EqvGen.trans _ (hNew M 2) _ (fRel_t1 (by simp [addHandle, hNew])) p2
    have p5 : Relation.EqvGen (M.addHandle x).fStep (hNew M 5) (hOld M x) :=
      Relation.EqvGen.trans _ (hNew M 4) _ (fRel_t0 (by simp [addHandle, hNew])) p4
    intro k; fin_cases k <;> assumption
  have hto_old : ∀ z : Fin (M.addHandle x).F,
      ∃ u : Fin M.F, cls z = Quot.mk M.fStep u ∧ Relation.EqvGen (M.addHandle x).fStep z (hOld M u) := by
    intro z
    rcases cases_add8 M z with ⟨u, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨u, hcls_old u, Relation.EqvGen.refl _⟩
    · exact ⟨x, hcls_new k, hnew_to_x k⟩
  have hconn : ∀ a b, cls a = cls b → Relation.EqvGen (M.addHandle x).fStep a b := by
    intro a b hab
    obtain ⟨u, hu, hau⟩ := hto_old a
    obtain ⟨v, hv, hbv⟩ := hto_old b
    exact Relation.EqvGen.trans _ (hOld M u) _ hau
      (Relation.EqvGen.trans _ (hOld M v) _ (hold_conn u v (hu.symm.trans (hab.trans hv))) hbv.symm)
  exact card_quot_eq_of_cls cls hsurj hinv hconn

/-- Adding a handle decreases the Euler characteristic by `2`. -/
theorem eulerChar_addHandle (hM : M.IsClosed) (x : Fin M.F) :
    (M.addHandle x).eulerChar = M.eulerChar - 2 := by
  unfold eulerChar
  rw [card_vStep_addHandle hM, card_eStep_addHandle hM, card_fStep_addHandle hM]
  omega

/-- Adding a handle preserves orientability. -/
theorem isOrientable_addHandle_iff (hM : M.IsClosed) (x : Fin M.F) :
    (M.addHandle x).IsOrientable ↔ M.IsOrientable := by
  constructor
  · rintro ⟨c, hc⟩
    have hne_not : ∀ a b : Bool, a ≠ b → a = !b := by decide
    have flip_t1 : ∀ z, c ((M.addHandle x).t1 z) = !c z := fun z => hne_not _ _ (hc z).2.1
    have flip_t2 : ∀ z, c ((M.addHandle x).t2 z) = !c z := fun z => hne_not _ _ (hc z).2.2
    have ht1x_color : c (hOld M (M.t1 x)) = !c (hOld M x) := by
      have s0 : c (hNew M 0) = !c (hOld M x) := by rw [← h_t1_x M x]; exact flip_t1 (hOld M x)
      have s2 : c (hNew M 2) = !c (hNew M 0) := by
        rw [show hNew M 2 = (M.addHandle x).t2 (hNew M 0) by simp [addHandle, hNew]]; exact flip_t2 _
      have s4 : c (hNew M 4) = !c (hNew M 2) := by
        rw [show hNew M 4 = (M.addHandle x).t1 (hNew M 2) by simp [addHandle, hNew]]; exact flip_t1 _
      have s6 : c (hNew M 6) = !c (hNew M 4) := by
        rw [show hNew M 6 = (M.addHandle x).t2 (hNew M 4) by simp [addHandle, hNew]]; exact flip_t2 _
      have s3 : c (hNew M 3) = !c (hNew M 6) := by
        rw [show hNew M 3 = (M.addHandle x).t1 (hNew M 6) by simp [addHandle, hNew]]; exact flip_t1 _
      have s1 : c (hNew M 1) = !c (hNew M 3) := by
        rw [show hNew M 1 = (M.addHandle x).t2 (hNew M 3) by simp [addHandle, hNew]]; exact flip_t2 _
      have s7 : c (hNew M 7) = !c (hNew M 1) := by
        rw [show hNew M 7 = (M.addHandle x).t1 (hNew M 1) by simp [addHandle, hNew]]; exact flip_t1 _
      have s5 : c (hNew M 5) = !c (hNew M 7) := by
        rw [show hNew M 5 = (M.addHandle x).t2 (hNew M 7) by simp [addHandle, hNew]]; exact flip_t2 _
      have sx : c (hOld M (M.t1 x)) = !c (hNew M 5) := by rw [← h_t1_new5 M x]; exact flip_t1 _
      rw [sx, s5, s7, s1, s3, s6, s4, s2, s0]
      cases c (hOld M x) <;> rfl
    refine ⟨fun u => c (hOld M u), fun u => ?_⟩
    refine ⟨?_, ?_, ?_⟩
    · have := (hc (hOld M u)).1; rwa [h_t0_old] at this
    · by_cases h1 : u = x
      · rcases h1.symm with rfl; dsimp only; rw [ht1x_color]; cases c (hOld M x) <;> simp
      · by_cases h2 : u = M.t1 x
        · rcases h2 with rfl; dsimp only; rw [hM.t1_t1, ht1x_color]; cases c (hOld M x) <;> simp
        · have := (hc (hOld M u)).2.1; rwa [h_t1_other M x u h1 h2] at this
    · have := (hc (hOld M u)).2.2; rwa [h_t2_old] at this
  · rintro ⟨c, hc⟩
    let c' : Fin (M.addHandle x).F → Bool := fun z =>
      if h : z.1 < M.F then c ⟨z.1, h⟩
      else if z.1 = M.F ∨ z.1 = M.F + 3 ∨ z.1 = M.F + 4 ∨ z.1 = M.F + 7 then !c x
      else c x
    have hc'_old : ∀ u : Fin M.F, c' (hOld M u) = c u := fun u => by simp [c', hOld, u.2]
    refine ⟨c', fun z => ?_⟩
    rcases cases_add8 M z with ⟨u, rfl⟩ | ⟨k, rfl⟩
    · refine ⟨?_, ?_, ?_⟩
      · rw [h_t0_old, hc'_old, hc'_old]; exact (hc u).1
      · by_cases h1 : u = x
        · rcases h1.symm with rfl; rw [h_t1_x, hc'_old]; simp [c', hNew]
        · by_cases h2 : u = M.t1 x
          · rcases h2 with rfl; rw [h_t1_t1x hM, hc'_old]; simp [c', hNew]; exact (hc x).2.1.symm
          · rw [h_t1_other M x u h1 h2, hc'_old, hc'_old]; exact (hc u).2.1
      · rw [h_t2_old, hc'_old, hc'_old]; exact (hc u).2.2
    · fin_cases k
      · refine ⟨by simp [addHandle, c', hNew], ?_, by simp [addHandle, c', hNew]⟩
        change c' ((M.addHandle x).t1 (hNew M 0)) ≠ c' (hNew M 0); rw [h_t1_new0, hc'_old]; simp [c', hNew]
      · exact ⟨by simp [addHandle, c', hNew], by simp [addHandle, c', hNew], by simp [addHandle, c', hNew]⟩
      · exact ⟨by simp [addHandle, c', hNew], by simp [addHandle, c', hNew], by simp [addHandle, c', hNew]⟩
      · exact ⟨by simp [addHandle, c', hNew], by simp [addHandle, c', hNew], by simp [addHandle, c', hNew]⟩
      · exact ⟨by simp [addHandle, c', hNew], by simp [addHandle, c', hNew], by simp [addHandle, c', hNew]⟩
      · refine ⟨by simp [addHandle, c', hNew], ?_, by simp [addHandle, c', hNew]⟩
        change c' ((M.addHandle x).t1 (hNew M 5)) ≠ c' (hNew M 5); rw [h_t1_new5, hc'_old]; simp [c', hNew]; exact (hc x).2.1
      · exact ⟨by simp [addHandle, c', hNew], by simp [addHandle, c', hNew], by simp [addHandle, c', hNew]⟩
      · exact ⟨by simp [addHandle, c', hNew], by simp [addHandle, c', hNew], by simp [addHandle, c', hNew]⟩

end AddHandle

/-! ## 3. Disjoint union joined by a bridge edge (`joinBridge`) -/

/-- Disjoint union of two maps `M₁` and `M₂`, joined by a new bridge edge between corner `x₁` of
`M₁` and corner `x₂` of `M₂`. -/
abbrev joinBridge (M₁ M₂ : Map) (x₁ : Fin M₁.F) (x₂ : Fin M₂.F) : Map where
  F := M₁.F + M₂.F + 4
  t0 z :=
    if h1 : z.1 < M₁.F then ⟨(M₁.t0 ⟨z.1, h1⟩).1, by omega⟩
    else if h2 : z.1 < M₁.F + M₂.F then ⟨M₁.F + (M₂.t0 ⟨z.1 - M₁.F, by omega⟩).1, by omega⟩
    else if z.1 = M₁.F + M₂.F then ⟨M₁.F + M₂.F + 1, by omega⟩
    else if z.1 = M₁.F + M₂.F + 1 then ⟨M₁.F + M₂.F, by omega⟩
    else if z.1 = M₁.F + M₂.F + 2 then ⟨M₁.F + M₂.F + 3, by omega⟩
    else ⟨M₁.F + M₂.F + 2, by omega⟩
  t1 z :=
    if h1 : z.1 < M₁.F then
      let u : Fin M₁.F := ⟨z.1, h1⟩
      if u = x₁ then ⟨M₁.F + M₂.F, by omega⟩
      else if u = M₁.t1 x₁ then ⟨M₁.F + M₂.F + 2, by omega⟩
      else ⟨(M₁.t1 u).1, by omega⟩
    else if h2 : z.1 < M₁.F + M₂.F then
      let v : Fin M₂.F := ⟨z.1 - M₁.F, by omega⟩
      if v = x₂ then ⟨M₁.F + M₂.F + 3, by omega⟩
      else if v = M₂.t1 x₂ then ⟨M₁.F + M₂.F + 1, by omega⟩
      else ⟨M₁.F + (M₂.t1 v).1, by omega⟩
    else if z.1 = M₁.F + M₂.F then ⟨x₁.1, by omega⟩
    else if z.1 = M₁.F + M₂.F + 1 then ⟨M₁.F + (M₂.t1 x₂).1, by omega⟩
    else if z.1 = M₁.F + M₂.F + 2 then ⟨(M₁.t1 x₁).1, by omega⟩
    else ⟨M₁.F + x₂.1, by omega⟩
  t2 z :=
    if h1 : z.1 < M₁.F then ⟨(M₁.t2 ⟨z.1, h1⟩).1, by omega⟩
    else if h2 : z.1 < M₁.F + M₂.F then ⟨M₁.F + (M₂.t2 ⟨z.1 - M₁.F, by omega⟩).1, by omega⟩
    else if z.1 = M₁.F + M₂.F then ⟨M₁.F + M₂.F + 2, by omega⟩
    else if z.1 = M₁.F + M₂.F + 1 then ⟨M₁.F + M₂.F + 3, by omega⟩
    else if z.1 = M₁.F + M₂.F + 2 then ⟨M₁.F + M₂.F, by omega⟩
    else ⟨M₁.F + M₂.F + 1, by omega⟩

section JoinBridge

variable {M₁ M₂ : Map} {x₁ : Fin M₁.F} {x₂ : Fin M₂.F}

private abbrev jbL (M₁ M₂ : Map) (u : Fin M₁.F) : Fin (M₁.F + M₂.F + 4) := ⟨u.1, by omega⟩
private abbrev jbR (M₁ M₂ : Map) (v : Fin M₂.F) : Fin (M₁.F + M₂.F + 4) := ⟨M₁.F + v.1, by omega⟩
private abbrev jbN (M₁ M₂ : Map) (k : Fin 4) : Fin (M₁.F + M₂.F + 4) := ⟨M₁.F + M₂.F + k.1, by omega⟩

private theorem cases_jb (M₁ M₂ : Map) (z : Fin (M₁.F + M₂.F + 4)) :
    (∃ u : Fin M₁.F, z = jbL M₁ M₂ u) ∨ (∃ v : Fin M₂.F, z = jbR M₁ M₂ v) ∨
      (∃ k : Fin 4, z = jbN M₁ M₂ k) := by
  by_cases h1 : z.1 < M₁.F
  · exact Or.inl ⟨⟨z.1, h1⟩, Fin.ext rfl⟩
  · by_cases h2 : z.1 < M₁.F + M₂.F
    · exact Or.inr (Or.inl ⟨⟨z.1 - M₁.F, by omega⟩, Fin.ext (by dsimp [jbR]; omega)⟩)
    · exact Or.inr (Or.inr ⟨⟨z.1 - (M₁.F + M₂.F), by omega⟩, Fin.ext (by dsimp [jbN]; omega)⟩)

private theorem jbL_inj (M₁ M₂ : Map) {a b : Fin M₁.F} : jbL M₁ M₂ a = jbL M₁ M₂ b ↔ a = b :=
  ⟨fun h => Fin.ext (by simpa [jbL] using congrArg Fin.val h), fun h => by rw [h]⟩

private theorem jbR_inj (M₁ M₂ : Map) {a b : Fin M₂.F} : jbR M₁ M₂ a = jbR M₁ M₂ b ↔ a = b :=
  ⟨fun h => Fin.ext (by have := congrArg Fin.val h; simp [jbR] at this; omega), fun h => by rw [h]⟩

private theorem jbL_ne_jbN (M₁ M₂ : Map) (u : Fin M₁.F) (k : Fin 4) : jbL M₁ M₂ u ≠ jbN M₁ M₂ k := by
  intro h; have := congrArg Fin.val h; simp [jbL, jbN] at this; omega

private theorem jbR_ne_jbN (M₁ M₂ : Map) (v : Fin M₂.F) (k : Fin 4) : jbR M₁ M₂ v ≠ jbN M₁ M₂ k := by
  intro h; have := congrArg Fin.val h; simp [jbR, jbN] at this; omega

private theorem jb_t0_L (u : Fin M₁.F) :
    (M₁.joinBridge M₂ x₁ x₂).t0 (jbL M₁ M₂ u) = jbL M₁ M₂ (M₁.t0 u) := by simp [joinBridge, jbL, u.2]

private theorem jb_t0_R (v : Fin M₂.F) :
    (M₁.joinBridge M₂ x₁ x₂).t0 (jbR M₁ M₂ v) = jbR M₁ M₂ (M₂.t0 v) := by
  simp [joinBridge, jbR, show ¬ M₁.F + v.1 < M₁.F by omega, v.2]

private theorem jb_t2_L (u : Fin M₁.F) :
    (M₁.joinBridge M₂ x₁ x₂).t2 (jbL M₁ M₂ u) = jbL M₁ M₂ (M₁.t2 u) := by simp [joinBridge, jbL, u.2]

private theorem jb_t2_R (v : Fin M₂.F) :
    (M₁.joinBridge M₂ x₁ x₂).t2 (jbR M₁ M₂ v) = jbR M₁ M₂ (M₂.t2 v) := by
  simp [joinBridge, jbR, show ¬ M₁.F + v.1 < M₁.F by omega, v.2]

private theorem jb_t1_x1 :
    (M₁.joinBridge M₂ x₁ x₂).t1 (jbL M₁ M₂ x₁) = jbN M₁ M₂ 0 := by simp [joinBridge, jbL, jbN, x₁.2]

private theorem jb_t1_t1x1 (h1 : M₁.IsClosed) :
    (M₁.joinBridge M₂ x₁ x₂).t1 (jbL M₁ M₂ (M₁.t1 x₁)) = jbN M₁ M₂ 2 := by
  simp [joinBridge, jbL, jbN, (M₁.t1 x₁).2, h1.t1_ne x₁]

private theorem jb_t1_L_other (u : Fin M₁.F) (hu1 : u ≠ x₁) (hu2 : u ≠ M₁.t1 x₁) :
    (M₁.joinBridge M₂ x₁ x₂).t1 (jbL M₁ M₂ u) = jbL M₁ M₂ (M₁.t1 u) := by
  simp [joinBridge, jbL, u.2, hu1, hu2]

private theorem jb_t1_x2 :
    (M₁.joinBridge M₂ x₁ x₂).t1 (jbR M₁ M₂ x₂) = jbN M₁ M₂ 3 := by
  simp [joinBridge, jbR, jbN, show ¬ M₁.F + x₂.1 < M₁.F by omega, x₂.2]

private theorem jb_t1_t1x2 (h2 : M₂.IsClosed) :
    (M₁.joinBridge M₂ x₁ x₂).t1 (jbR M₁ M₂ (M₂.t1 x₂)) = jbN M₁ M₂ 1 := by
  simp [joinBridge, jbR, jbN, show ¬ M₁.F + (M₂.t1 x₂).1 < M₁.F by omega, (M₂.t1 x₂).2, h2.t1_ne x₂]

private theorem jb_t1_R_other (v : Fin M₂.F) (hv1 : v ≠ x₂) (hv2 : v ≠ M₂.t1 x₂) :
    (M₁.joinBridge M₂ x₁ x₂).t1 (jbR M₁ M₂ v) = jbR M₁ M₂ (M₂.t1 v) := by
  simp [joinBridge, jbR, show ¬ M₁.F + v.1 < M₁.F by omega, v.2, hv1, hv2]

private theorem jb_t0_N0 : (M₁.joinBridge M₂ x₁ x₂).t0 (jbN M₁ M₂ 0) = jbN M₁ M₂ 1 := by
  apply Fin.ext; change ((M₁.joinBridge M₂ x₁ x₂).t0 ⟨M₁.F + M₂.F + 0, _⟩).1 = M₁.F + M₂.F + 1
  dsimp [joinBridge]; split_ifs <;> dsimp <;> omega
private theorem jb_t0_N1 : (M₁.joinBridge M₂ x₁ x₂).t0 (jbN M₁ M₂ 1) = jbN M₁ M₂ 0 := by
  apply Fin.ext; change ((M₁.joinBridge M₂ x₁ x₂).t0 ⟨M₁.F + M₂.F + 1, _⟩).1 = M₁.F + M₂.F + 0
  dsimp [joinBridge]; split_ifs <;> dsimp <;> omega
private theorem jb_t0_N2 : (M₁.joinBridge M₂ x₁ x₂).t0 (jbN M₁ M₂ 2) = jbN M₁ M₂ 3 := by
  apply Fin.ext; change ((M₁.joinBridge M₂ x₁ x₂).t0 ⟨M₁.F + M₂.F + 2, _⟩).1 = M₁.F + M₂.F + 3
  dsimp [joinBridge]; split_ifs <;> dsimp <;> omega
private theorem jb_t0_N3 : (M₁.joinBridge M₂ x₁ x₂).t0 (jbN M₁ M₂ 3) = jbN M₁ M₂ 2 := by
  apply Fin.ext; change ((M₁.joinBridge M₂ x₁ x₂).t0 ⟨M₁.F + M₂.F + 3, _⟩).1 = M₁.F + M₂.F + 2
  dsimp [joinBridge]; split_ifs <;> dsimp <;> omega

private theorem jb_t2_N0 : (M₁.joinBridge M₂ x₁ x₂).t2 (jbN M₁ M₂ 0) = jbN M₁ M₂ 2 := by
  apply Fin.ext; change ((M₁.joinBridge M₂ x₁ x₂).t2 ⟨M₁.F + M₂.F + 0, _⟩).1 = M₁.F + M₂.F + 2
  dsimp [joinBridge]; split_ifs <;> dsimp <;> omega
private theorem jb_t2_N1 : (M₁.joinBridge M₂ x₁ x₂).t2 (jbN M₁ M₂ 1) = jbN M₁ M₂ 3 := by
  apply Fin.ext; change ((M₁.joinBridge M₂ x₁ x₂).t2 ⟨M₁.F + M₂.F + 1, _⟩).1 = M₁.F + M₂.F + 3
  dsimp [joinBridge]; split_ifs <;> dsimp <;> omega
private theorem jb_t2_N2 : (M₁.joinBridge M₂ x₁ x₂).t2 (jbN M₁ M₂ 2) = jbN M₁ M₂ 0 := by
  apply Fin.ext; change ((M₁.joinBridge M₂ x₁ x₂).t2 ⟨M₁.F + M₂.F + 2, _⟩).1 = M₁.F + M₂.F + 0
  dsimp [joinBridge]; split_ifs <;> dsimp <;> omega
private theorem jb_t2_N3 : (M₁.joinBridge M₂ x₁ x₂).t2 (jbN M₁ M₂ 3) = jbN M₁ M₂ 1 := by
  apply Fin.ext; change ((M₁.joinBridge M₂ x₁ x₂).t2 ⟨M₁.F + M₂.F + 3, _⟩).1 = M₁.F + M₂.F + 1
  dsimp [joinBridge]; split_ifs <;> dsimp <;> omega

private theorem jb_t1_N0 : (M₁.joinBridge M₂ x₁ x₂).t1 (jbN M₁ M₂ 0) = jbL M₁ M₂ x₁ := by
  apply Fin.ext; change ((M₁.joinBridge M₂ x₁ x₂).t1 ⟨M₁.F + M₂.F + 0, _⟩).1 = x₁.1
  dsimp [joinBridge]; split_ifs <;> dsimp <;> omega
private theorem jb_t1_N1 : (M₁.joinBridge M₂ x₁ x₂).t1 (jbN M₁ M₂ 1) = jbR M₁ M₂ (M₂.t1 x₂) := by
  apply Fin.ext; change ((M₁.joinBridge M₂ x₁ x₂).t1 ⟨M₁.F + M₂.F + 1, _⟩).1 = M₁.F + (M₂.t1 x₂).1
  dsimp [joinBridge]; split_ifs <;> dsimp <;> omega
private theorem jb_t1_N2 : (M₁.joinBridge M₂ x₁ x₂).t1 (jbN M₁ M₂ 2) = jbL M₁ M₂ (M₁.t1 x₁) := by
  apply Fin.ext; change ((M₁.joinBridge M₂ x₁ x₂).t1 ⟨M₁.F + M₂.F + 2, _⟩).1 = (M₁.t1 x₁).1
  dsimp [joinBridge]; split_ifs <;> dsimp <;> omega
private theorem jb_t1_N3 : (M₁.joinBridge M₂ x₁ x₂).t1 (jbN M₁ M₂ 3) = jbR M₁ M₂ x₂ := by
  apply Fin.ext; change ((M₁.joinBridge M₂ x₁ x₂).t1 ⟨M₁.F + M₂.F + 3, _⟩).1 = M₁.F + x₂.1
  dsimp [joinBridge]; split_ifs <;> dsimp <;> omega

private theorem jb_vStep_L_t1 (h1 : M₁.IsClosed) (u : Fin M₁.F) :
    Relation.EqvGen (M₁.joinBridge M₂ x₁ x₂).vStep (jbL M₁ M₂ u) (jbL M₁ M₂ (M₁.t1 u)) := by
  have hx : Relation.EqvGen (M₁.joinBridge M₂ x₁ x₂).vStep (jbL M₁ M₂ x₁) (jbL M₁ M₂ (M₁.t1 x₁)) :=
    Relation.EqvGen.trans _ (jbN M₁ M₂ 0) _ (vRel_t1 jb_t1_x1)
      (Relation.EqvGen.trans _ (jbN M₁ M₂ 2) _ (vRel_t2 jb_t2_N0) (vRel_t1 jb_t1_N2))
  by_cases ha : u = x₁
  · subst ha; exact hx
  · by_cases hb : u = M₁.t1 x₁
    · subst hb; rw [h1.t1_t1]; exact hx.symm
    · exact vRel_t1 (jb_t1_L_other u ha hb)

private theorem jb_vStep_R_t1 (h2 : M₂.IsClosed) (v : Fin M₂.F) :
    Relation.EqvGen (M₁.joinBridge M₂ x₁ x₂).vStep (jbR M₁ M₂ v) (jbR M₁ M₂ (M₂.t1 v)) := by
  have hx : Relation.EqvGen (M₁.joinBridge M₂ x₁ x₂).vStep (jbR M₁ M₂ x₂) (jbR M₁ M₂ (M₂.t1 x₂)) :=
    Relation.EqvGen.trans _ (jbN M₁ M₂ 3) _ (vRel_t1 jb_t1_x2)
      (Relation.EqvGen.trans _ (jbN M₁ M₂ 1) _ (vRel_t2 jb_t2_N3) (vRel_t1 jb_t1_N1))
  by_cases ha : v = x₂
  · subst ha; exact hx
  · by_cases hb : v = M₂.t1 x₂
    · subst hb; rw [h2.t1_t1]; exact hx.symm
    · exact vRel_t1 (jb_t1_R_other v ha hb)

/-- In any closed map `M`, `x` and `M.t1 x` are joined by an `fStep`-path avoiding the single
`t1`-step between `x` and `M.t1 x` (by walking around the rest of the face cycle). -/
private theorem fStep_avoiding_corner {M M' : Map} (hM : M.IsClosed) (x : Fin M.F)
    (ι : Fin M.F → Fin M'.F)
    (ht0 : ∀ u, M'.t0 (ι u) = ι (M.t0 u))
    (ht1 : ∀ u, u ≠ x → u ≠ M.t1 x → M'.t1 (ι u) = ι (M.t1 u)) :
    Relation.EqvGen M'.fStep (ι x) (ι (M.t1 x)) := by
  let L := M.faceLength x
  have hLpos : 0 < L := hM.faceLength_pos x
  have hpref : ∀ j ≤ L - 1, Relation.EqvGen M'.fStep (ι x) (ι (M.faceStep^[j] x)) := by
    intro j hj
    induction j with
    | zero => exact Relation.EqvGen.refl _
    | succ j ih =>
      have hne1 : M.t0 (M.faceStep^[j] x) ≠ x := fun h =>
        hM.not_sameFaceOrbit_t0 x ⟨j, hM.t0_injective (by rw [h, hM.t0_t0])⟩
      have hne2 : M.t0 (M.faceStep^[j] x) ≠ M.t1 x := by
        intro h
        have h1 : M.faceStep^[j + 1] x = x := by
          rw [Function.iterate_succ_apply']; change M.t1 (M.t0 _) = x; rw [h, hM.t1_t1]
        have := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (by omega : j + 1 < L) hLpos).mp h1
        omega
      refine Relation.EqvGen.trans _ (ι (M.faceStep^[j] x)) _ (ih (by omega)) ?_
      refine Relation.EqvGen.trans _ (ι (M.t0 (M.faceStep^[j] x))) _ (fRel_t0 (ht0 _)) ?_
      rw [Function.iterate_succ_apply']
      exact fRel_t1 (ht1 _ hne1 hne2)
  have ht0_end : M.t0 (M.faceStep^[L - 1] x) = M.t1 x := by
    have hL1 : L = (L - 1) + 1 := by omega
    have hper : M.faceStep^[L - 1 + 1] x = x := by rw [← hL1]; exact M.faceStep_iterate_faceLength x
    rw [Function.iterate_succ_apply'] at hper
    exact hM.t1_injective (by rw [hM.t1_t1]; exact hper)
  refine Relation.EqvGen.trans _ (ι (M.faceStep^[L - 1] x)) _ (hpref (L - 1) (le_refl _)) ?_
  rw [← ht0_end]
  exact fRel_t0 (ht0 _)

theorem joinBridge_isClosed (h1 : M₁.IsClosed) (h2 : M₂.IsClosed) :
    (M₁.joinBridge M₂ x₁ x₂).IsClosed := by
  refine ⟨by dsimp [joinBridge]; omega, ?_, ?_, ?_, ?_⟩
  · intro z
    refine ⟨?_, ?_, ?_⟩
    · rcases cases_jb M₁ M₂ z with ⟨u, rfl⟩ | ⟨v, rfl⟩ | ⟨k, rfl⟩
      · rw [jb_t0_L, jb_t0_L, h1.t0_t0]
      · rw [jb_t0_R, jb_t0_R, h2.t0_t0]
      · fin_cases k
        · change (M₁.joinBridge M₂ x₁ x₂).t0 ((M₁.joinBridge M₂ x₁ x₂).t0 (jbN M₁ M₂ 0)) = jbN M₁ M₂ 0; rw [jb_t0_N0, jb_t0_N1]
        · change (M₁.joinBridge M₂ x₁ x₂).t0 ((M₁.joinBridge M₂ x₁ x₂).t0 (jbN M₁ M₂ 1)) = jbN M₁ M₂ 1; rw [jb_t0_N1, jb_t0_N0]
        · change (M₁.joinBridge M₂ x₁ x₂).t0 ((M₁.joinBridge M₂ x₁ x₂).t0 (jbN M₁ M₂ 2)) = jbN M₁ M₂ 2; rw [jb_t0_N2, jb_t0_N3]
        · change (M₁.joinBridge M₂ x₁ x₂).t0 ((M₁.joinBridge M₂ x₁ x₂).t0 (jbN M₁ M₂ 3)) = jbN M₁ M₂ 3; rw [jb_t0_N3, jb_t0_N2]
    · rcases cases_jb M₁ M₂ z with ⟨u, rfl⟩ | ⟨v, rfl⟩ | ⟨k, rfl⟩
      · by_cases ha : u = x₁
        · subst ha; rw [jb_t1_x1, jb_t1_N0]
        · by_cases hb : u = M₁.t1 x₁
          · subst hb; rw [jb_t1_t1x1 h1, jb_t1_N2]
          · rw [jb_t1_L_other u ha hb,
                jb_t1_L_other (M₁.t1 u) (fun h => hb (by rw [← h, h1.t1_t1]))
                  (fun h => ha (h1.t1_injective h)), h1.t1_t1]
      · by_cases ha : v = x₂
        · subst ha; rw [jb_t1_x2, jb_t1_N3]
        · by_cases hb : v = M₂.t1 x₂
          · subst hb; rw [jb_t1_t1x2 h2, jb_t1_N1]
          · rw [jb_t1_R_other v ha hb,
                jb_t1_R_other (M₂.t1 v) (fun h => hb (by rw [← h, h2.t1_t1]))
                  (fun h => ha (h2.t1_injective h)), h2.t1_t1]
      · fin_cases k
        · change (M₁.joinBridge M₂ x₁ x₂).t1 ((M₁.joinBridge M₂ x₁ x₂).t1 (jbN M₁ M₂ 0)) = jbN M₁ M₂ 0; rw [jb_t1_N0, jb_t1_x1]
        · change (M₁.joinBridge M₂ x₁ x₂).t1 ((M₁.joinBridge M₂ x₁ x₂).t1 (jbN M₁ M₂ 1)) = jbN M₁ M₂ 1; rw [jb_t1_N1, jb_t1_t1x2 h2]
        · change (M₁.joinBridge M₂ x₁ x₂).t1 ((M₁.joinBridge M₂ x₁ x₂).t1 (jbN M₁ M₂ 2)) = jbN M₁ M₂ 2; rw [jb_t1_N2, jb_t1_t1x1 h1]
        · change (M₁.joinBridge M₂ x₁ x₂).t1 ((M₁.joinBridge M₂ x₁ x₂).t1 (jbN M₁ M₂ 3)) = jbN M₁ M₂ 3; rw [jb_t1_N3, jb_t1_x2]
    · rcases cases_jb M₁ M₂ z with ⟨u, rfl⟩ | ⟨v, rfl⟩ | ⟨k, rfl⟩
      · rw [jb_t2_L, jb_t2_L, h1.t2_t2]
      · rw [jb_t2_R, jb_t2_R, h2.t2_t2]
      · fin_cases k
        · change (M₁.joinBridge M₂ x₁ x₂).t2 ((M₁.joinBridge M₂ x₁ x₂).t2 (jbN M₁ M₂ 0)) = jbN M₁ M₂ 0; rw [jb_t2_N0, jb_t2_N2]
        · change (M₁.joinBridge M₂ x₁ x₂).t2 ((M₁.joinBridge M₂ x₁ x₂).t2 (jbN M₁ M₂ 1)) = jbN M₁ M₂ 1; rw [jb_t2_N1, jb_t2_N3]
        · change (M₁.joinBridge M₂ x₁ x₂).t2 ((M₁.joinBridge M₂ x₁ x₂).t2 (jbN M₁ M₂ 2)) = jbN M₁ M₂ 2; rw [jb_t2_N2, jb_t2_N0]
        · change (M₁.joinBridge M₂ x₁ x₂).t2 ((M₁.joinBridge M₂ x₁ x₂).t2 (jbN M₁ M₂ 3)) = jbN M₁ M₂ 3; rw [jb_t2_N3, jb_t2_N1]
  · intro z
    refine ⟨?_, ?_, ?_⟩
    · rcases cases_jb M₁ M₂ z with ⟨u, rfl⟩ | ⟨v, rfl⟩ | ⟨k, rfl⟩
      · rw [jb_t0_L]; exact (jbL_inj M₁ M₂).ne.mpr (h1.t0_ne u)
      · rw [jb_t0_R]; exact (jbR_inj M₁ M₂).ne.mpr (h2.t0_ne v)
      · fin_cases k
        · change (M₁.joinBridge M₂ x₁ x₂).t0 (jbN M₁ M₂ 0) ≠ jbN M₁ M₂ 0; rw [jb_t0_N0]; intro h; have := congrArg Fin.val h; dsimp at this; omega
        · change (M₁.joinBridge M₂ x₁ x₂).t0 (jbN M₁ M₂ 1) ≠ jbN M₁ M₂ 1; rw [jb_t0_N1]; intro h; have := congrArg Fin.val h; dsimp at this; omega
        · change (M₁.joinBridge M₂ x₁ x₂).t0 (jbN M₁ M₂ 2) ≠ jbN M₁ M₂ 2; rw [jb_t0_N2]; intro h; have := congrArg Fin.val h; dsimp at this; omega
        · change (M₁.joinBridge M₂ x₁ x₂).t0 (jbN M₁ M₂ 3) ≠ jbN M₁ M₂ 3; rw [jb_t0_N3]; intro h; have := congrArg Fin.val h; dsimp at this; omega
    · rcases cases_jb M₁ M₂ z with ⟨u, rfl⟩ | ⟨v, rfl⟩ | ⟨k, rfl⟩
      · by_cases ha : u = x₁
        · subst ha; rw [jb_t1_x1]; exact (jbL_ne_jbN M₁ M₂ _ 0).symm
        · by_cases hb : u = M₁.t1 x₁
          · subst hb; rw [jb_t1_t1x1 h1]; exact (jbL_ne_jbN M₁ M₂ _ 2).symm
          · rw [jb_t1_L_other u ha hb]; exact (jbL_inj M₁ M₂).ne.mpr (h1.t1_ne u)
      · by_cases ha : v = x₂
        · subst ha; rw [jb_t1_x2]; exact (jbR_ne_jbN M₁ M₂ _ 3).symm
        · by_cases hb : v = M₂.t1 x₂
          · subst hb; rw [jb_t1_t1x2 h2]; exact (jbR_ne_jbN M₁ M₂ _ 1).symm
          · rw [jb_t1_R_other v ha hb]; exact (jbR_inj M₁ M₂).ne.mpr (h2.t1_ne v)
      · fin_cases k
        · change (M₁.joinBridge M₂ x₁ x₂).t1 (jbN M₁ M₂ 0) ≠ jbN M₁ M₂ 0; rw [jb_t1_N0]; exact jbL_ne_jbN M₁ M₂ _ 0
        · change (M₁.joinBridge M₂ x₁ x₂).t1 (jbN M₁ M₂ 1) ≠ jbN M₁ M₂ 1; rw [jb_t1_N1]; exact jbR_ne_jbN M₁ M₂ _ 1
        · change (M₁.joinBridge M₂ x₁ x₂).t1 (jbN M₁ M₂ 2) ≠ jbN M₁ M₂ 2; rw [jb_t1_N2]; exact jbL_ne_jbN M₁ M₂ _ 2
        · change (M₁.joinBridge M₂ x₁ x₂).t1 (jbN M₁ M₂ 3) ≠ jbN M₁ M₂ 3; rw [jb_t1_N3]; exact jbR_ne_jbN M₁ M₂ _ 3
    · rcases cases_jb M₁ M₂ z with ⟨u, rfl⟩ | ⟨v, rfl⟩ | ⟨k, rfl⟩
      · rw [jb_t2_L]; exact (jbL_inj M₁ M₂).ne.mpr (h1.t2_ne u)
      · rw [jb_t2_R]; exact (jbR_inj M₁ M₂).ne.mpr (h2.t2_ne v)
      · fin_cases k
        · change (M₁.joinBridge M₂ x₁ x₂).t2 (jbN M₁ M₂ 0) ≠ jbN M₁ M₂ 0; rw [jb_t2_N0]; intro h; have := congrArg Fin.val h; dsimp at this; omega
        · change (M₁.joinBridge M₂ x₁ x₂).t2 (jbN M₁ M₂ 1) ≠ jbN M₁ M₂ 1; rw [jb_t2_N1]; intro h; have := congrArg Fin.val h; dsimp at this; omega
        · change (M₁.joinBridge M₂ x₁ x₂).t2 (jbN M₁ M₂ 2) ≠ jbN M₁ M₂ 2; rw [jb_t2_N2]; intro h; have := congrArg Fin.val h; dsimp at this; omega
        · change (M₁.joinBridge M₂ x₁ x₂).t2 (jbN M₁ M₂ 3) ≠ jbN M₁ M₂ 3; rw [jb_t2_N3]; intro h; have := congrArg Fin.val h; dsimp at this; omega
  · intro z
    refine ⟨?_, ?_⟩
    · rcases cases_jb M₁ M₂ z with ⟨u, rfl⟩ | ⟨v, rfl⟩ | ⟨k, rfl⟩
      · rw [jb_t2_L, jb_t0_L, jb_t0_L, jb_t2_L, h1.t0_t2]
      · rw [jb_t2_R, jb_t0_R, jb_t0_R, jb_t2_R, h2.t0_t2]
      · fin_cases k
        · change (M₁.joinBridge M₂ x₁ x₂).t0 ((M₁.joinBridge M₂ x₁ x₂).t2 (jbN M₁ M₂ 0)) = (M₁.joinBridge M₂ x₁ x₂).t2 ((M₁.joinBridge M₂ x₁ x₂).t0 (jbN M₁ M₂ 0))
          rw [jb_t2_N0, jb_t0_N2, jb_t0_N0, jb_t2_N1]
        · change (M₁.joinBridge M₂ x₁ x₂).t0 ((M₁.joinBridge M₂ x₁ x₂).t2 (jbN M₁ M₂ 1)) = (M₁.joinBridge M₂ x₁ x₂).t2 ((M₁.joinBridge M₂ x₁ x₂).t0 (jbN M₁ M₂ 1))
          rw [jb_t2_N1, jb_t0_N3, jb_t0_N1, jb_t2_N0]
        · change (M₁.joinBridge M₂ x₁ x₂).t0 ((M₁.joinBridge M₂ x₁ x₂).t2 (jbN M₁ M₂ 2)) = (M₁.joinBridge M₂ x₁ x₂).t2 ((M₁.joinBridge M₂ x₁ x₂).t0 (jbN M₁ M₂ 2))
          rw [jb_t2_N2, jb_t0_N0, jb_t0_N2, jb_t2_N3]
        · change (M₁.joinBridge M₂ x₁ x₂).t0 ((M₁.joinBridge M₂ x₁ x₂).t2 (jbN M₁ M₂ 3)) = (M₁.joinBridge M₂ x₁ x₂).t2 ((M₁.joinBridge M₂ x₁ x₂).t0 (jbN M₁ M₂ 3))
          rw [jb_t2_N3, jb_t0_N1, jb_t0_N3, jb_t2_N2]
    · rcases cases_jb M₁ M₂ z with ⟨u, rfl⟩ | ⟨v, rfl⟩ | ⟨k, rfl⟩
      · rw [jb_t0_L, jb_t2_L]; exact (jbL_inj M₁ M₂).ne.mpr (h1.t0_ne_t2 u)
      · rw [jb_t0_R, jb_t2_R]; exact (jbR_inj M₁ M₂).ne.mpr (h2.t0_ne_t2 v)
      · fin_cases k
        · change (M₁.joinBridge M₂ x₁ x₂).t0 (jbN M₁ M₂ 0) ≠ (M₁.joinBridge M₂ x₁ x₂).t2 (jbN M₁ M₂ 0); rw [jb_t0_N0, jb_t2_N0]; intro h; have := congrArg Fin.val h; dsimp at this; omega
        · change (M₁.joinBridge M₂ x₁ x₂).t0 (jbN M₁ M₂ 1) ≠ (M₁.joinBridge M₂ x₁ x₂).t2 (jbN M₁ M₂ 1); rw [jb_t0_N1, jb_t2_N1]; intro h; have := congrArg Fin.val h; dsimp at this; omega
        · change (M₁.joinBridge M₂ x₁ x₂).t0 (jbN M₁ M₂ 2) ≠ (M₁.joinBridge M₂ x₁ x₂).t2 (jbN M₁ M₂ 2); rw [jb_t0_N2, jb_t2_N2]; intro h; have := congrArg Fin.val h; dsimp at this; omega
        · change (M₁.joinBridge M₂ x₁ x₂).t0 (jbN M₁ M₂ 3) ≠ (M₁.joinBridge M₂ x₁ x₂).t2 (jbN M₁ M₂ 3); rw [jb_t0_N3, jb_t2_N3]; intro h; have := congrArg Fin.val h; dsimp at this; omega
  · intro z₁ z₂
    have hL : ∀ u₁ u₂ : Fin M₁.F,
        Relation.EqvGen (M₁.joinBridge M₂ x₁ x₂).step (jbL M₁ M₂ u₁) (jbL M₁ M₂ u₂) := fun u₁ u₂ =>
      eqvGen_map_eqvGen (jbL M₁ M₂) (fun a b hab => by
        rcases hab with rfl | rfl | rfl
        · exact sRel_t0 (jb_t0_L a)
        · exact (jb_vStep_L_t1 h1 a).mono (fun _ _ hr => by rcases hr with rfl | rfl <;> simp [Map.step])
        · exact sRel_t2 (jb_t2_L a)) (h1.connected u₁ u₂)
    have hR : ∀ v₁ v₂ : Fin M₂.F,
        Relation.EqvGen (M₁.joinBridge M₂ x₁ x₂).step (jbR M₁ M₂ v₁) (jbR M₁ M₂ v₂) := fun v₁ v₂ =>
      eqvGen_map_eqvGen (jbR M₁ M₂) (fun a b hab => by
        rcases hab with rfl | rfl | rfl
        · exact sRel_t0 (jb_t0_R a)
        · exact (jb_vStep_R_t1 h2 a).mono (fun _ _ hr => by rcases hr with rfl | rfl <;> simp [Map.step])
        · exact sRel_t2 (jb_t2_R a)) (h2.connected v₁ v₂)
    have hbridge : Relation.EqvGen (M₁.joinBridge M₂ x₁ x₂).step (jbR M₁ M₂ (M₂.t1 x₂)) (jbL M₁ M₂ x₁) :=
      Relation.EqvGen.trans _ (jbN M₁ M₂ 1) _ (sRel_t1 (jb_t1_t1x2 h2))
        (Relation.EqvGen.trans _ (jbN M₁ M₂ 0) _ (sRel_t0 jb_t0_N1) (sRel_t1 jb_t1_N0))
    have hto : ∀ z : Fin (M₁.joinBridge M₂ x₁ x₂).F,
        Relation.EqvGen (M₁.joinBridge M₂ x₁ x₂).step z (jbL M₁ M₂ x₁) := by
      intro z
      rcases cases_jb M₁ M₂ z with ⟨u, rfl⟩ | ⟨v, rfl⟩ | ⟨k, rfl⟩
      · exact hL u x₁
      · exact Relation.EqvGen.trans _ (jbR M₁ M₂ (M₂.t1 x₂)) _ (hR v (M₂.t1 x₂)) hbridge
      · fin_cases k
        · exact sRel_t1 jb_t1_N0
        · exact Relation.EqvGen.trans _ (jbN M₁ M₂ 0) _ (sRel_t0 jb_t0_N1) (sRel_t1 jb_t1_N0)
        · exact Relation.EqvGen.trans _ (jbL M₁ M₂ (M₁.t1 x₁)) _ (sRel_t1 jb_t1_N2) (hL _ x₁)
        · exact Relation.EqvGen.trans _ (jbR M₁ M₂ x₂) _ (sRel_t1 jb_t1_N3)
            (Relation.EqvGen.trans _ (jbR M₁ M₂ (M₂.t1 x₂)) _ (hR x₂ (M₂.t1 x₂)) hbridge)
    exact Relation.EqvGen.trans _ (jbL M₁ M₂ x₁) _ (hto z₁) (hto z₂).symm

theorem card_vStep_joinBridge (h1 : M₁.IsClosed) (h2 : M₂.IsClosed) :
    Nat.card (Quot (M₁.joinBridge M₂ x₁ x₂).vStep) =
      Nat.card (Quot M₁.vStep) + Nat.card (Quot M₂.vStep) := by
  let cls : Fin (M₁.joinBridge M₂ x₁ x₂).F → Quot M₁.vStep ⊕ Quot M₂.vStep := fun z =>
    if h1' : z.1 < M₁.F then Sum.inl (Quot.mk M₁.vStep ⟨z.1, h1'⟩)
    else if h2' : z.1 < M₁.F + M₂.F then Sum.inr (Quot.mk M₂.vStep ⟨z.1 - M₁.F, by omega⟩)
    else if z.1 = M₁.F + M₂.F ∨ z.1 = M₁.F + M₂.F + 2 then Sum.inl (Quot.mk M₁.vStep x₁)
    else Sum.inr (Quot.mk M₂.vStep x₂)
  have hcls_L : ∀ u : Fin M₁.F, cls (jbL M₁ M₂ u) = Sum.inl (Quot.mk M₁.vStep u) := fun u => by
    simp [cls, jbL, u.2]
  have hcls_R : ∀ v : Fin M₂.F, cls (jbR M₁ M₂ v) = Sum.inr (Quot.mk M₂.vStep v) := fun v => by
    simp [cls, jbR, show ¬ M₁.F + v.1 < M₁.F by omega, v.2]
  have hcls_N0 : cls (jbN M₁ M₂ 0) = Sum.inl (Quot.mk M₁.vStep x₁) := by
    dsimp only [cls, jbN]; split_ifs <;> first | rfl | omega
  have hcls_N1 : cls (jbN M₁ M₂ 1) = Sum.inr (Quot.mk M₂.vStep x₂) := by
    dsimp only [cls, jbN]; split_ifs <;> first | rfl | omega
  have hcls_N2 : cls (jbN M₁ M₂ 2) = Sum.inl (Quot.mk M₁.vStep x₁) := by
    dsimp only [cls, jbN]; split_ifs <;> first | rfl | omega
  have hcls_N3 : cls (jbN M₁ M₂ 3) = Sum.inr (Quot.mk M₂.vStep x₂) := by
    dsimp only [cls, jbN]; split_ifs <;> first | rfl | omega
  have hsurj : Function.Surjective cls := by
    rintro (q | q)
    · obtain ⟨u, rfl⟩ := Quot.exists_rep q; exact ⟨jbL M₁ M₂ u, hcls_L u⟩
    · obtain ⟨v, rfl⟩ := Quot.exists_rep q; exact ⟨jbR M₁ M₂ v, hcls_R v⟩
  have hinv : ∀ a b, (M₁.joinBridge M₂ x₁ x₂).vStep a b → cls a = cls b := by
    intro a b hab
    rcases hab with rfl | rfl
    · rcases cases_jb M₁ M₂ a with ⟨u, rfl⟩ | ⟨v, rfl⟩ | ⟨k, rfl⟩
      · by_cases ha : u = x₁
        · subst ha; rw [jb_t1_x1, hcls_L, hcls_N0]
        · by_cases hb : u = M₁.t1 x₁
          · subst hb; rw [jb_t1_t1x1 h1, hcls_L, hcls_N2]; exact congrArg Sum.inl (M₁.sameVertex_t1 x₁).symm
          · rw [jb_t1_L_other u ha hb, hcls_L, hcls_L]; congr 1; exact M₁.sameVertex_t1 u
      · by_cases ha : v = x₂
        · subst ha; rw [jb_t1_x2, hcls_R, hcls_N3]
        · by_cases hb : v = M₂.t1 x₂
          · subst hb; rw [jb_t1_t1x2 h2, hcls_R, hcls_N1]; exact congrArg Sum.inr (M₂.sameVertex_t1 x₂).symm
          · rw [jb_t1_R_other v ha hb, hcls_R, hcls_R]; congr 1; exact M₂.sameVertex_t1 v
      · fin_cases k
        · change cls (jbN M₁ M₂ 0) = cls ((M₁.joinBridge M₂ x₁ x₂).t1 (jbN M₁ M₂ 0)); rw [jb_t1_N0, hcls_N0, hcls_L]
        · change cls (jbN M₁ M₂ 1) = cls ((M₁.joinBridge M₂ x₁ x₂).t1 (jbN M₁ M₂ 1)); rw [jb_t1_N1, hcls_N1, hcls_R]; exact congrArg Sum.inr (M₂.sameVertex_t1 x₂)
        · change cls (jbN M₁ M₂ 2) = cls ((M₁.joinBridge M₂ x₁ x₂).t1 (jbN M₁ M₂ 2)); rw [jb_t1_N2, hcls_N2, hcls_L]; exact congrArg Sum.inl (M₁.sameVertex_t1 x₁)
        · change cls (jbN M₁ M₂ 3) = cls ((M₁.joinBridge M₂ x₁ x₂).t1 (jbN M₁ M₂ 3)); rw [jb_t1_N3, hcls_N3, hcls_R]
    · rcases cases_jb M₁ M₂ a with ⟨u, rfl⟩ | ⟨v, rfl⟩ | ⟨k, rfl⟩
      · rw [jb_t2_L, hcls_L, hcls_L]; congr 1; exact M₁.sameVertex_t2 u
      · rw [jb_t2_R, hcls_R, hcls_R]; congr 1; exact M₂.sameVertex_t2 v
      · fin_cases k
        · change cls (jbN M₁ M₂ 0) = cls ((M₁.joinBridge M₂ x₁ x₂).t2 (jbN M₁ M₂ 0)); rw [jb_t2_N0, hcls_N0, hcls_N2]
        · change cls (jbN M₁ M₂ 1) = cls ((M₁.joinBridge M₂ x₁ x₂).t2 (jbN M₁ M₂ 1)); rw [jb_t2_N1, hcls_N1, hcls_N3]
        · change cls (jbN M₁ M₂ 2) = cls ((M₁.joinBridge M₂ x₁ x₂).t2 (jbN M₁ M₂ 2)); rw [jb_t2_N2, hcls_N2, hcls_N0]
        · change cls (jbN M₁ M₂ 3) = cls ((M₁.joinBridge M₂ x₁ x₂).t2 (jbN M₁ M₂ 3)); rw [jb_t2_N3, hcls_N3, hcls_N1]
  have hL_conn : ∀ u₁ u₂ : Fin M₁.F, M₁.SameVertex u₁ u₂ →
      Relation.EqvGen (M₁.joinBridge M₂ x₁ x₂).vStep (jbL M₁ M₂ u₁) (jbL M₁ M₂ u₂) := fun u₁ u₂ h =>
    eqvGen_map_eqvGen (jbL M₁ M₂) (fun a b hab => by
      rcases hab with rfl | rfl
      · exact jb_vStep_L_t1 h1 a
      · exact vRel_t2 (jb_t2_L a)) (sameVertex_iff_eqvGen.mp h)
  have hR_conn : ∀ v₁ v₂ : Fin M₂.F, M₂.SameVertex v₁ v₂ →
      Relation.EqvGen (M₁.joinBridge M₂ x₁ x₂).vStep (jbR M₁ M₂ v₁) (jbR M₁ M₂ v₂) := fun v₁ v₂ h =>
    eqvGen_map_eqvGen (jbR M₁ M₂) (fun a b hab => by
      rcases hab with rfl | rfl
      · exact jb_vStep_R_t1 h2 a
      · exact vRel_t2 (jb_t2_R a)) (sameVertex_iff_eqvGen.mp h)
  have hto_side : ∀ z : Fin (M₁.joinBridge M₂ x₁ x₂).F,
      (∃ u : Fin M₁.F, cls z = Sum.inl (Quot.mk M₁.vStep u) ∧
        Relation.EqvGen (M₁.joinBridge M₂ x₁ x₂).vStep z (jbL M₁ M₂ u)) ∨
      (∃ v : Fin M₂.F, cls z = Sum.inr (Quot.mk M₂.vStep v) ∧
        Relation.EqvGen (M₁.joinBridge M₂ x₁ x₂).vStep z (jbR M₁ M₂ v)) := by
    intro z
    rcases cases_jb M₁ M₂ z with ⟨u, rfl⟩ | ⟨v, rfl⟩ | ⟨k, rfl⟩
    · exact Or.inl ⟨u, hcls_L u, Relation.EqvGen.refl _⟩
    · exact Or.inr ⟨v, hcls_R v, Relation.EqvGen.refl _⟩
    · fin_cases k
      · exact Or.inl ⟨x₁, hcls_N0, vRel_t1 jb_t1_N0⟩
      · exact Or.inr ⟨M₂.t1 x₂, hcls_N1.trans (congrArg Sum.inr (M₂.sameVertex_t1 x₂)), vRel_t1 jb_t1_N1⟩
      · exact Or.inl ⟨M₁.t1 x₁, hcls_N2.trans (congrArg Sum.inl (M₁.sameVertex_t1 x₁)), vRel_t1 jb_t1_N2⟩
      · exact Or.inr ⟨x₂, hcls_N3, vRel_t1 jb_t1_N3⟩
  have hconn : ∀ a b, cls a = cls b → Relation.EqvGen (M₁.joinBridge M₂ x₁ x₂).vStep a b := by
    intro a b hab
    rcases hto_side a with ⟨u₁, hu₁, ha⟩ | ⟨v₁, hv₁, ha⟩ <;>
    rcases hto_side b with ⟨u₂, hu₂, hb⟩ | ⟨v₂, hv₂, hb⟩
    · rw [hu₁, hu₂] at hab
      exact Relation.EqvGen.trans _ (jbL M₁ M₂ u₁) _ ha
        (Relation.EqvGen.trans _ (jbL M₁ M₂ u₂) _ (hL_conn u₁ u₂ (Sum.inl.inj hab)) hb.symm)
    · rw [hu₁, hv₂] at hab; cases hab
    · rw [hv₁, hu₂] at hab; cases hab
    · rw [hv₁, hv₂] at hab
      exact Relation.EqvGen.trans _ (jbR M₁ M₂ v₁) _ ha
        (Relation.EqvGen.trans _ (jbR M₁ M₂ v₂) _ (hR_conn v₁ v₂ (Sum.inr.inj hab)) hb.symm)
  rw [card_quot_eq_of_cls cls hsurj hinv hconn, card_sum_eq]

theorem card_eStep_joinBridge (h1 : M₁.IsClosed) (h2 : M₂.IsClosed) :
    Nat.card (Quot (M₁.joinBridge M₂ x₁ x₂).eStep) =
      Nat.card (Quot M₁.eStep) + Nat.card (Quot M₂.eStep) + 1 := by
  have hM' := joinBridge_isClosed (x₁ := x₁) (x₂ := x₂) h1 h2
  have he1 := M₁.F_eq_four_mul_edges h1
  have he2 := M₂.F_eq_four_mul_edges h2
  have he' := (M₁.joinBridge M₂ x₁ x₂).F_eq_four_mul_edges hM'
  change M₁.F + M₂.F + 4 = 4 * Nat.card (Quot (M₁.joinBridge M₂ x₁ x₂).eStep) at he'
  omega

theorem card_fStep_joinBridge (h1 : M₁.IsClosed) (h2 : M₂.IsClosed) :
    Nat.card (Quot (M₁.joinBridge M₂ x₁ x₂).fStep) + 1 =
      Nat.card (Quot M₁.fStep) + Nat.card (Quot M₂.fStep) := by
  classical
  let f2 := Quot.mk M₂.fStep x₂
  let cls : Fin (M₁.joinBridge M₂ x₁ x₂).F → Quot M₁.fStep ⊕ { q : Quot M₂.fStep // q ≠ f2 } := fun z =>
    if h1' : z.1 < M₁.F then Sum.inl (Quot.mk M₁.fStep ⟨z.1, h1'⟩)
    else if h2' : z.1 < M₁.F + M₂.F then
      let q := Quot.mk M₂.fStep ⟨z.1 - M₁.F, by omega⟩
      if hq : q = f2 then Sum.inl (Quot.mk M₁.fStep x₁) else Sum.inr ⟨q, hq⟩
    else Sum.inl (Quot.mk M₁.fStep x₁)
  have hcls_L : ∀ u : Fin M₁.F, cls (jbL M₁ M₂ u) = Sum.inl (Quot.mk M₁.fStep u) := fun u => by
    simp [cls, jbL, u.2]
  have hcls_R_eq : ∀ v : Fin M₂.F, M₂.SameFace x₂ v → cls (jbR M₁ M₂ v) = Sum.inl (Quot.mk M₁.fStep x₁) := by
    intro v hv
    simp [cls, jbR, show ¬ M₁.F + v.1 < M₁.F by omega, v.2, f2, hv.symm]
  have hcls_R_ne : ∀ v : Fin M₂.F, ∀ hne : Quot.mk M₂.fStep v ≠ f2,
      cls (jbR M₁ M₂ v) = Sum.inr ⟨Quot.mk M₂.fStep v, hne⟩ := by
    intro v hne
    simp [cls, jbR, show ¬ M₁.F + v.1 < M₁.F by omega, v.2, hne]
  have hcls_N : ∀ k : Fin 4, cls (jbN M₁ M₂ k) = Sum.inl (Quot.mk M₁.fStep x₁) := fun k => by
    simp [cls, jbN, show ¬ M₁.F + M₂.F + k.1 < M₁.F by omega, show ¬ M₁.F + M₂.F + k.1 < M₁.F + M₂.F by omega]
  have hsurj : Function.Surjective cls := by
    rintro (q | ⟨q, hq⟩)
    · obtain ⟨u, rfl⟩ := Quot.exists_rep q; exact ⟨jbL M₁ M₂ u, hcls_L u⟩
    · obtain ⟨v, rfl⟩ := Quot.exists_rep q; exact ⟨jbR M₁ M₂ v, hcls_R_ne v hq⟩
  have hinv : ∀ a b, (M₁.joinBridge M₂ x₁ x₂).fStep a b → cls a = cls b := by
    intro a b hab
    rcases hab with rfl | rfl
    · rcases cases_jb M₁ M₂ a with ⟨u, rfl⟩ | ⟨v, rfl⟩ | ⟨k, rfl⟩
      · rw [jb_t0_L, hcls_L, hcls_L]; congr 1; exact M₁.sameFace_t0 u
      · rw [jb_t0_R]
        by_cases hfv : M₂.SameFace x₂ v
        · rw [hcls_R_eq v hfv, hcls_R_eq (M₂.t0 v) (hfv.trans (M₂.sameFace_t0 v))]
        · have hne1 : Quot.mk M₂.fStep v ≠ f2 := fun h => hfv h.symm
          have hne2 : Quot.mk M₂.fStep (M₂.t0 v) ≠ f2 := fun h => hfv ((M₂.sameFace_t0 v).trans h).symm
          rw [hcls_R_ne v hne1, hcls_R_ne (M₂.t0 v) hne2]
          congr 1; exact Subtype.ext (M₂.sameFace_t0 v)
      · fin_cases k
        · change cls (jbN M₁ M₂ 0) = cls ((M₁.joinBridge M₂ x₁ x₂).t0 (jbN M₁ M₂ 0)); rw [jb_t0_N0, hcls_N, hcls_N]
        · change cls (jbN M₁ M₂ 1) = cls ((M₁.joinBridge M₂ x₁ x₂).t0 (jbN M₁ M₂ 1)); rw [jb_t0_N1, hcls_N, hcls_N]
        · change cls (jbN M₁ M₂ 2) = cls ((M₁.joinBridge M₂ x₁ x₂).t0 (jbN M₁ M₂ 2)); rw [jb_t0_N2, hcls_N, hcls_N]
        · change cls (jbN M₁ M₂ 3) = cls ((M₁.joinBridge M₂ x₁ x₂).t0 (jbN M₁ M₂ 3)); rw [jb_t0_N3, hcls_N, hcls_N]
    · rcases cases_jb M₁ M₂ a with ⟨u, rfl⟩ | ⟨v, rfl⟩ | ⟨k, rfl⟩
      · by_cases ha : u = x₁
        · subst ha; rw [jb_t1_x1, hcls_L, hcls_N]
        · by_cases hb : u = M₁.t1 x₁
          · subst hb; rw [jb_t1_t1x1 h1, hcls_L, hcls_N]; exact congrArg Sum.inl (M₁.sameFace_t1 x₁).symm
          · rw [jb_t1_L_other u ha hb, hcls_L, hcls_L]; congr 1; exact M₁.sameFace_t1 u
      · by_cases ha : v = x₂
        · rcases ha.symm with rfl; rw [jb_t1_x2, hcls_R_eq x₂ (M₂.sameFace_refl x₂), hcls_N]
        · by_cases hb : v = M₂.t1 x₂
          · rcases hb with rfl; rw [jb_t1_t1x2 h2, hcls_R_eq (M₂.t1 x₂) (M₂.sameFace_t1 x₂), hcls_N]
          · rw [jb_t1_R_other v ha hb]
            by_cases hfv : M₂.SameFace x₂ v
            · rw [hcls_R_eq v hfv, hcls_R_eq (M₂.t1 v) (hfv.trans (M₂.sameFace_t1 v))]
            · have hne1 : Quot.mk M₂.fStep v ≠ f2 := fun h => hfv h.symm
              have hne2 : Quot.mk M₂.fStep (M₂.t1 v) ≠ f2 := fun h => hfv ((M₂.sameFace_t1 v).trans h).symm
              rw [hcls_R_ne v hne1, hcls_R_ne (M₂.t1 v) hne2]
              congr 1; exact Subtype.ext (M₂.sameFace_t1 v)
      · fin_cases k
        · change cls (jbN M₁ M₂ 0) = cls ((M₁.joinBridge M₂ x₁ x₂).t1 (jbN M₁ M₂ 0)); rw [jb_t1_N0, hcls_N, hcls_L]
        · change cls (jbN M₁ M₂ 1) = cls ((M₁.joinBridge M₂ x₁ x₂).t1 (jbN M₁ M₂ 1)); rw [jb_t1_N1, hcls_N, hcls_R_eq (M₂.t1 x₂) (M₂.sameFace_t1 x₂)]
        · change cls (jbN M₁ M₂ 2) = cls ((M₁.joinBridge M₂ x₁ x₂).t1 (jbN M₁ M₂ 2)); rw [jb_t1_N2, hcls_N, hcls_L]; exact congrArg Sum.inl (M₁.sameFace_t1 x₁)
        · change cls (jbN M₁ M₂ 3) = cls ((M₁.joinBridge M₂ x₁ x₂).t1 (jbN M₁ M₂ 3)); rw [jb_t1_N3, hcls_N, hcls_R_eq x₂ (M₂.sameFace_refl x₂)]
  have hL_fStep_t1 : ∀ u : Fin M₁.F,
      Relation.EqvGen (M₁.joinBridge M₂ x₁ x₂).fStep (jbL M₁ M₂ u) (jbL M₁ M₂ (M₁.t1 u)) := by
    have hx : Relation.EqvGen (M₁.joinBridge M₂ x₁ x₂).fStep (jbL M₁ M₂ x₁) (jbL M₁ M₂ (M₁.t1 x₁)) :=
      fStep_avoiding_corner (M' := M₁.joinBridge M₂ x₁ x₂) h1 x₁ (jbL M₁ M₂) jb_t0_L jb_t1_L_other
    intro u
    by_cases ha : u = x₁
    · subst ha; exact hx
    · by_cases hb : u = M₁.t1 x₁
      · subst hb; rw [h1.t1_t1]; exact hx.symm
      · exact fRel_t1 (jb_t1_L_other u ha hb)
  have hR_fStep_t1 : ∀ v : Fin M₂.F,
      Relation.EqvGen (M₁.joinBridge M₂ x₁ x₂).fStep (jbR M₁ M₂ v) (jbR M₁ M₂ (M₂.t1 v)) := by
    have hx : Relation.EqvGen (M₁.joinBridge M₂ x₁ x₂).fStep (jbR M₁ M₂ x₂) (jbR M₁ M₂ (M₂.t1 x₂)) :=
      fStep_avoiding_corner (M' := M₁.joinBridge M₂ x₁ x₂) h2 x₂ (jbR M₁ M₂) jb_t0_R jb_t1_R_other
    intro v
    by_cases ha : v = x₂
    · subst ha; exact hx
    · by_cases hb : v = M₂.t1 x₂
      · subst hb; rw [h2.t1_t1]; exact hx.symm
      · exact fRel_t1 (jb_t1_R_other v ha hb)
  have hL_conn : ∀ u₁ u₂ : Fin M₁.F, M₁.SameFace u₁ u₂ →
      Relation.EqvGen (M₁.joinBridge M₂ x₁ x₂).fStep (jbL M₁ M₂ u₁) (jbL M₁ M₂ u₂) := fun u₁ u₂ h =>
    eqvGen_map_eqvGen (jbL M₁ M₂) (fun a b hab => by
      rcases hab with rfl | rfl
      · exact fRel_t0 (jb_t0_L a)
      · exact hL_fStep_t1 a) (sameFace_iff_eqvGen.mp h)
  have hR_conn : ∀ v₁ v₂ : Fin M₂.F, M₂.SameFace v₁ v₂ →
      Relation.EqvGen (M₁.joinBridge M₂ x₁ x₂).fStep (jbR M₁ M₂ v₁) (jbR M₁ M₂ v₂) := fun v₁ v₂ h =>
    eqvGen_map_eqvGen (jbR M₁ M₂) (fun a b hab => by
      rcases hab with rfl | rfl
      · exact fRel_t0 (jb_t0_R a)
      · exact hR_fStep_t1 a) (sameFace_iff_eqvGen.mp h)
  have hbridge : Relation.EqvGen (M₁.joinBridge M₂ x₁ x₂).fStep (jbR M₁ M₂ x₂) (jbL M₁ M₂ x₁) :=
    Relation.EqvGen.trans _ (jbR M₁ M₂ (M₂.t1 x₂)) _ (hR_fStep_t1 x₂)
      (Relation.EqvGen.trans _ (jbN M₁ M₂ 1) _ (fRel_t1 (jb_t1_t1x2 h2))
        (Relation.EqvGen.trans _ (jbN M₁ M₂ 0) _ (fRel_t0 jb_t0_N1) (fRel_t1 jb_t1_N0)))
  have hto_rep : ∀ z : Fin (M₁.joinBridge M₂ x₁ x₂).F,
      (∃ u : Fin M₁.F, cls z = Sum.inl (Quot.mk M₁.fStep u) ∧
        Relation.EqvGen (M₁.joinBridge M₂ x₁ x₂).fStep z (jbL M₁ M₂ u)) ∨
      (∃ v : Fin M₂.F, ∃ hne : Quot.mk M₂.fStep v ≠ f2, cls z = Sum.inr ⟨Quot.mk M₂.fStep v, hne⟩ ∧
        Relation.EqvGen (M₁.joinBridge M₂ x₁ x₂).fStep z (jbR M₁ M₂ v)) := by
    intro z
    rcases cases_jb M₁ M₂ z with ⟨u, rfl⟩ | ⟨v, rfl⟩ | ⟨k, rfl⟩
    · exact Or.inl ⟨u, hcls_L u, Relation.EqvGen.refl _⟩
    · by_cases hfv : M₂.SameFace x₂ v
      · exact Or.inl ⟨x₁, hcls_R_eq v hfv,
          Relation.EqvGen.trans _ (jbR M₁ M₂ x₂) _ (hR_conn v x₂ hfv.symm) hbridge⟩
      · have hne : Quot.mk M₂.fStep v ≠ f2 := fun h => hfv h.symm
        exact Or.inr ⟨v, hne, hcls_R_ne v hne, Relation.EqvGen.refl _⟩
    · fin_cases k
      · exact Or.inl ⟨x₁, hcls_N 0, fRel_t1 jb_t1_N0⟩
      · exact Or.inl ⟨x₁, hcls_N 1,
          Relation.EqvGen.trans _ (jbN M₁ M₂ 0) _ (fRel_t0 jb_t0_N1) (fRel_t1 jb_t1_N0)⟩
      · exact Or.inl ⟨M₁.t1 x₁, by rw [hcls_N _]; exact congrArg Sum.inl (M₁.sameFace_t1 x₁), fRel_t1 jb_t1_N2⟩
      · exact Or.inl ⟨x₁, hcls_N 3, Relation.EqvGen.trans _ (jbR M₁ M₂ x₂) _ (fRel_t1 jb_t1_N3) hbridge⟩
  have hconn : ∀ a b, cls a = cls b → Relation.EqvGen (M₁.joinBridge M₂ x₁ x₂).fStep a b := by
    intro a b hab
    rcases hto_rep a with ⟨u₁, hu₁, ha⟩ | ⟨v₁, hne₁, hv₁, ha⟩ <;>
    rcases hto_rep b with ⟨u₂, hu₂, hb⟩ | ⟨v₂, hne₂, hv₂, hb⟩
    · rw [hu₁, hu₂] at hab
      exact Relation.EqvGen.trans _ (jbL M₁ M₂ u₁) _ ha
        (Relation.EqvGen.trans _ (jbL M₁ M₂ u₂) _ (hL_conn u₁ u₂ (Sum.inl.inj hab)) hb.symm)
    · rw [hu₁, hv₂] at hab; cases hab
    · rw [hv₁, hu₂] at hab; cases hab
    · rw [hv₁, hv₂] at hab
      have hq : M₂.SameFace v₁ v₂ := congrArg Subtype.val (Sum.inr.inj hab)
      exact Relation.EqvGen.trans _ (jbR M₁ M₂ v₁) _ ha
        (Relation.EqvGen.trans _ (jbR M₁ M₂ v₂) _ (hR_conn v₁ v₂ hq) hb.symm)
  have hcard_ne : Nat.card { q : Quot M₂.fStep // q ≠ f2 } + 1 = Nat.card (Quot M₂.fStep) := by
    rw [← card_option_eq { q : Quot M₂.fStep // q ≠ f2 }]
    exact Nat.card_congr (Equiv.optionSubtypeNe f2)
  rw [card_quot_eq_of_cls cls hsurj hinv hconn, card_sum_eq]
  omega

/-- Joining two closed maps by a bridge edge gives `χ = χ₁ + χ₂ - 2`. -/
theorem eulerChar_joinBridge (h1 : M₁.IsClosed) (h2 : M₂.IsClosed) :
    (M₁.joinBridge M₂ x₁ x₂).eulerChar = M₁.eulerChar + M₂.eulerChar - 2 := by
  have hv := card_vStep_joinBridge (x₁ := x₁) (x₂ := x₂) h1 h2
  have he := card_eStep_joinBridge (x₁ := x₁) (x₂ := x₂) h1 h2
  have hf := card_fStep_joinBridge (x₁ := x₁) (x₂ := x₂) h1 h2
  unfold eulerChar
  omega

end JoinBridge

end Map

end

end MinorDecomp
