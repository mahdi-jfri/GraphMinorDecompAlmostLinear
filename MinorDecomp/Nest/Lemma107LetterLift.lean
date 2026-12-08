module

public import MinorDecomp.Nest.BandSurface
public import MinorDecomp.Nest.Lemma107LetterChord
import MinorDecomp.Wram.FastArithHook

/-!
# Lifts of flags into a pasted map (Lemma 10.7 for one letter)

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026), for a crosscap or a handle,
reads the closed inside of `D_{3n+2}` as a cycle of pieces around the opening. We build it as a
sphere by pasting the pieces, one by one, into the faces of a prism. To follow the flags of a piece
through several pastes, we use a *lift*: a map of the flags of `M` outside some faces into the flags
of the result `A`, which keeps the labels and commutes with `t0`, `t1`, and with `t2` away from
those faces.

* `LetterLift`: the lift, and its laws.
* `LetterLift.face_mem`, `LetterLift.sameFace_iff`: a lifted face is the lift of a face.
* `LetterLift.faceStep_iterate`, `LetterLift.faceLength_eq`, `LetterLift.faceLabs_eq`: walking
  around a lifted face.
* `LetterLift.comp`: lifts compose.
* `letterLiftL`, `letterLiftR`: the two lifts of a paste.
-/

namespace MinorDecomp

@[expose] public section

/-- A lift of the flags of `M` outside the faces where `U` holds, into the flags of `A`. The set
`U` is a union of faces (it is closed under `t0` and `t1`). The lift keeps labels, is injective,
and commutes with `t0`, `t1`, and with `t2` when both flags of the edge side are outside `U`. -/
structure LetterLift (M A : NodeMap) (U : Fin M.F → Prop) where
  /-- The map on flags (its values on `U` do not matter). -/
  f : Fin M.F → Fin A.F
  U_t0 : ∀ a, ¬ U a → ¬ U (M.t0 a)
  U_t1 : ∀ a, ¬ U a → ¬ U (M.t1 a)
  inj : ∀ a b, ¬ U a → ¬ U b → f a = f b → a = b
  lab : ∀ a, ¬ U a → A.lab (f a) = M.lab a
  t0 : ∀ a, ¬ U a → A.t0 (f a) = f (M.t0 a)
  t1 : ∀ a, ¬ U a → A.t1 (f a) = f (M.t1 a)
  t2 : ∀ a, ¬ U a → ¬ U (M.t2 a) → A.t2 (f a) = f (M.t2 a)

namespace LetterLift

variable {M A : NodeMap} {U : Fin M.F → Prop}

/-- The faces outside `U` are whole faces: a flag in the face of a flag outside `U` is outside
`U`. -/
theorem not_U_of_sameFace (e : LetterLift M A U) (hM : M.IsClosed) {a b : Fin M.F}
    (ha : ¬ U a) (hab : M.SameFace a b) : ¬ U b := by
  have key : ∀ x y, Relation.EqvGen M.fStep x y → (U x ↔ U y) := by
    intro x y h
    induction h with
    | rel x y hxy =>
      constructor
      · intro hx
        by_contra hy
        rcases hxy with rfl | rfl
        · exact e.U_t0 _ hy (by rw [hM.t0_t0]; exact hx)
        · exact e.U_t1 _ hy (by rw [hM.t1_t1]; exact hx)
      · intro hy
        by_contra hx
        rcases hxy with rfl | rfl
        · exact e.U_t0 _ hx hy
        · exact e.U_t1 _ hx hy
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  exact fun hb => ha ((key _ _ (Map.sameFace_iff_eqvGen.mp hab)).mpr hb)

/-- The face of a lifted flag is made of lifted flags of its face. -/
theorem face_mem (e : LetterLift M A U) (hA : A.IsClosed) {a : Fin M.F} (ha : ¬ U a)
    {z : Fin A.F} (hz : A.SameFace (e.f a) z) :
    ∃ b, ¬ U b ∧ e.f b = z ∧ M.SameFace a b := by
  have key : ∀ x y, Relation.EqvGen A.fStep x y →
      ((∃ b, ¬ U b ∧ e.f b = x ∧ M.SameFace a b) ↔
        (∃ b, ¬ U b ∧ e.f b = y ∧ M.SameFace a b)) := by
    intro x y h
    induction h with
    | rel x y hxy =>
      constructor
      · rintro ⟨b, hb, rfl, hab⟩
        rcases hxy with rfl | rfl
        · exact ⟨M.t0 b, e.U_t0 b hb, (e.t0 b hb).symm, hab.trans (M.sameFace_t0 b)⟩
        · exact ⟨M.t1 b, e.U_t1 b hb, (e.t1 b hb).symm, hab.trans (M.sameFace_t1 b)⟩
      · rintro ⟨b, hb, hfb, hab⟩
        rcases hxy with rfl | rfl
        · refine ⟨M.t0 b, e.U_t0 b hb, ?_, hab.trans (M.sameFace_t0 b)⟩
          rw [← e.t0 b hb, hfb, hA.t0_t0]
        · refine ⟨M.t1 b, e.U_t1 b hb, ?_, hab.trans (M.sameFace_t1 b)⟩
          rw [← e.t1 b hb, hfb, hA.t1_t1]
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  exact (key _ _ (Map.sameFace_iff_eqvGen.mp hz)).mp ⟨a, ha, rfl, M.sameFace_refl a⟩

/-- Lifting keeps faces: two flags outside `U` are in the same face exactly when their lifts
are. -/
theorem sameFace_iff (e : LetterLift M A U) (hM : M.IsClosed) (hA : A.IsClosed) {a b : Fin M.F}
    (ha : ¬ U a) (hb : ¬ U b) : A.SameFace (e.f a) (e.f b) ↔ M.SameFace a b := by
  constructor
  · intro h
    obtain ⟨b', _, hfb, hab'⟩ := e.face_mem hA ha h
    have hbb : b' = b := e.inj _ _ (e.not_U_of_sameFace hM ha hab') hb hfb
    exact hbb ▸ hab'
  · intro h
    have key : ∀ x y, Relation.EqvGen M.fStep x y → ¬ U x → A.SameFace (e.f x) (e.f y) := by
      intro x y hxy
      induction hxy with
      | rel x y hxy =>
        intro hx
        rcases hxy with rfl | rfl
        · rw [← e.t0 x hx]; exact A.sameFace_t0 _
        · rw [← e.t1 x hx]; exact A.sameFace_t1 _
      | refl => intro _; exact A.sameFace_refl _
      | symm x y hxy ih =>
        intro hy
        have hx : ¬ U x :=
          e.not_U_of_sameFace hM hy (Map.sameFace_iff_eqvGen.mpr hxy).symm
        exact (ih hx).symm
      | trans x y z hxy _ ih1 ih2 =>
        intro hx
        have hy : ¬ U y := e.not_U_of_sameFace hM hx (Map.sameFace_iff_eqvGen.mpr hxy)
        exact (ih1 hx).trans (ih2 hy)
    exact key a b (Map.sameFace_iff_eqvGen.mp h) ha

/-- Walking around a lifted face is the lift of the walk. -/
theorem faceStep_iterate (e : LetterLift M A U) {a : Fin M.F} (ha : ¬ U a) (m : ℕ) :
    A.faceStep^[m] (e.f a) = e.f (M.faceStep^[m] a) ∧ ¬ U (M.faceStep^[m] a) := by
  induction m with
  | zero => exact ⟨rfl, ha⟩
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h1]
    change A.t1 (A.t0 (e.f _)) = e.f (M.t1 (M.t0 _)) ∧ ¬ U (M.t1 (M.t0 _))
    rw [e.t0 _ h2, e.t1 _ (e.U_t0 _ h2)]
    exact ⟨rfl, e.U_t1 _ (e.U_t0 _ h2)⟩

/-- A lifted face has the same number of corners. -/
theorem faceLength_eq (e : LetterLift M A U) {a : Fin M.F} (ha : ¬ U a) :
    A.faceLength (e.f a) = M.faceLength a := by
  unfold Map.faceLength
  rw [Function.minimalPeriod_eq_minimalPeriod_iff]
  intro m
  change A.faceStep^[m] (e.f a) = e.f a ↔ M.faceStep^[m] a = a
  obtain ⟨h1, h2⟩ := e.faceStep_iterate ha m
  rw [h1]
  exact ⟨fun h => e.inj _ _ h2 ha h, fun h => by rw [h]⟩

/-- A lifted face has the same labels. -/
theorem faceLabs_eq (e : LetterLift M A U) {a : Fin M.F} (ha : ¬ U a) :
    A.faceLabs (e.f a) = M.faceLabs a := by
  have hfl := e.faceLength_eq ha
  apply List.ext_getElem
  · simp [NodeMap.faceLabs, Map.faceFlags, hfl]
  · intro m hm1 hm2
    simp only [NodeMap.faceLabs, Map.faceFlags, List.getElem_map, List.getElem_ofFn]
    obtain ⟨h1, h2⟩ := e.faceStep_iterate ha m
    rw [h1, e.lab _ h2]

/-- A lifted face is simple when the face is simple, all its corners are labelled, and `t2` of a
lifted flag of the face never lands back in the lifted face. -/
theorem isSimpleFace (e : LetterLift M A U) (hM : M.IsValid) (hA : A.IsValid) {a : Fin M.F}
    (ha : ¬ U a) (hS : M.IsSimpleFace a)
    (hlab : ∀ m : ℕ, ∃ v, M.lab (M.faceStep^[m] a) = some v)
    (ht2 : ∀ b, M.SameFace a b → U (M.t2 b) → ¬ A.SameFace (e.f a) (A.t2 (e.f b))) :
    A.IsSimpleFace (e.f a) := by
  refine ⟨fun z hz hz2 => ?_, fun i j hij => ?_⟩
  · obtain ⟨b, hb, rfl, hab⟩ := e.face_mem hA.1 ha hz
    by_cases hU : U (M.t2 b)
    · exact ht2 b hab hU hz2
    · rw [e.t2 b hb hU] at hz2
      exact hS.1 b hab ((e.sameFace_iff hM.1 hA.1 ha hU).mp hz2)
  · have hi : i.1 < M.faceLength a := e.faceLength_eq ha ▸ i.2
    have hj : j.1 < M.faceLength a := e.faceLength_eq ha ▸ j.2
    obtain ⟨hi1, hi2⟩ := e.faceStep_iterate ha i.1
    obtain ⟨hj1, hj2⟩ := e.faceStep_iterate ha j.1
    rw [hi1, hj1] at hij
    have hl := letterLab_eq_of_sameVertex hA hij
    rw [e.lab _ hi2, e.lab _ hj2] at hl
    obtain ⟨v, hv⟩ := hlab i.1
    have hsv : M.SameVertex (M.faceStep^[i.1] a) (M.faceStep^[j.1] a) :=
      hM.2.2 _ _ v hv (hl ▸ hv)
    have h := congrArg Fin.val (hS.2 ⟨i.1, hi⟩ ⟨j.1, hj⟩ hsv)
    exact Fin.ext h

/-- Lifts compose: a lift of `M` into `A` followed by a lift of `A` into `A'` is a lift of `M`
into `A'`, outside `U` and the flags whose lift is in `U'`. -/
def comp {A' : NodeMap} {U' : Fin A.F → Prop} (e : LetterLift M A U) (e' : LetterLift A A' U') :
    LetterLift M A' (fun a => U a ∨ U' (e.f a)) where
  f := fun a => e'.f (e.f a)
  U_t0 := fun a ha => by
    simp only [not_or] at ha ⊢
    refine ⟨e.U_t0 a ha.1, ?_⟩
    rw [← e.t0 a ha.1]; exact e'.U_t0 _ ha.2
  U_t1 := fun a ha => by
    simp only [not_or] at ha ⊢
    refine ⟨e.U_t1 a ha.1, ?_⟩
    rw [← e.t1 a ha.1]; exact e'.U_t1 _ ha.2
  inj := fun a b ha hb h => by
    simp only [not_or] at ha hb
    exact e.inj a b ha.1 hb.1 (e'.inj _ _ ha.2 hb.2 h)
  lab := fun a ha => by
    simp only [not_or] at ha
    rw [e'.lab _ ha.2, e.lab _ ha.1]
  t0 := fun a ha => by
    simp only [not_or] at ha
    rw [e'.t0 _ ha.2, e.t0 _ ha.1]
  t1 := fun a ha => by
    simp only [not_or] at ha
    rw [e'.t1 _ ha.2, e.t1 _ ha.1]
  t2 := fun a ha ha2 => by
    simp only [not_or] at ha ha2
    have h2 : ¬ U' (A.t2 (e.f a)) := by rw [e.t2 _ ha.1 ha2.1]; exact ha2.2
    rw [e'.t2 _ ha.2 h2, e.t2 _ ha.1 ha2.1]

/-- A lift outside a larger set. -/
def mono {U' : Fin M.F → Prop} (e : LetterLift M A U) (hUU : ∀ a, U a → U' a)
    (hU'0 : ∀ a, ¬ U' a → ¬ U' (M.t0 a)) (hU'1 : ∀ a, ¬ U' a → ¬ U' (M.t1 a)) :
    LetterLift M A U' where
  f := e.f
  U_t0 := hU'0
  U_t1 := hU'1
  inj := fun a b ha hb => e.inj a b (fun h => ha (hUU a h)) (fun h => hb (hUU b h))
  lab := fun a ha => e.lab a (fun h => ha (hUU a h))
  t0 := fun a ha => e.t0 a (fun h => ha (hUU a h))
  t1 := fun a ha => e.t1 a (fun h => ha (hUU a h))
  t2 := fun a ha ha2 => e.t2 a (fun h => ha (hUU a h)) (fun h => ha2 (hUU _ h))

end LetterLift

/-! ## The two lifts of a paste -/

section PasteLift

/-- The `else` branch of a `dite` whose condition fails. -/
theorem letter_dite_neg {α : Sort*} {c : Prop} {_ : Decidable c} {t : c → α} {e : ¬ c → α}
    (h : ¬ c) : dite c t e = e h := by
  simp [h]

variable {M₁ M₂ : NodeMap} {x₁ : Fin M₁.F} {x₂ : Fin M₂.F}

/-- The lift of the flags of `M₁` outside the face of `x₁` into the paste. -/
noncomputable def letterLiftL (h1 : M₁.IsClosed) (h2 : M₂.IsClosed)
    (hL : M₁.faceLength x₁ = M₂.faceLength x₂) (hS₂ : M₂.IsSimpleFace x₂)
    (hP : 0 < (M₁.pasteSimpleFace M₂ x₁ x₂ h1 h2 hL hS₂).F) :
    LetterLift M₁ (M₁.pasteSimpleFace M₂ x₁ x₂ h1 h2 hL hS₂) (M₁.SameFace x₁) where
  f := fun z => open Classical in if h : M₁.SameFace x₁ z then ⟨0, hP⟩
    else Map.pasteInL M₁.toMap M₂.toMap x₁ x₂ h1 h2 hL hS₂ z h
  U_t0 := fun a ha h => ha (h.trans (M₁.sameFace_t0 a).symm)
  U_t1 := fun a ha h => ha (h.trans (M₁.sameFace_t1 a).symm)
  inj := fun a b ha hb h => by
    rw [letter_dite_neg ha, letter_dite_neg hb] at h
    have h' := congrArg (Map.pasteEquiv M₁.toMap M₂.toMap x₁ x₂) h
    rw [Map.pasteInL_eq, Map.pasteInL_eq, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply] at h'
    exact congrArg Subtype.val (Sum.inl.inj h')
  lab := fun a ha => by
    rw [letter_dite_neg ha]
    simp [Map.pasteInL_eq]
  t0 := fun a ha => by
    have ha' : ¬ M₁.SameFace x₁ (M₁.t0 a) := fun h => ha (h.trans (M₁.sameFace_t0 a).symm)
    rw [letter_dite_neg ha, letter_dite_neg ha']
    exact Map.pasteFace_t0_L h1 h2 hL hS₂ a ha
  t1 := fun a ha => by
    have ha' : ¬ M₁.SameFace x₁ (M₁.t1 a) := fun h => ha (h.trans (M₁.sameFace_t1 a).symm)
    rw [letter_dite_neg ha, letter_dite_neg ha']
    exact Map.pasteFace_t1_L h1 h2 hL hS₂ a ha
  t2 := fun a ha ha2 => by
    rw [letter_dite_neg ha, letter_dite_neg ha2]
    exact Map.pasteFace_t2_L_out h1 h2 hL hS₂ a ha ha2

/-- The lift of the flags of `M₂` outside the face of `x₂` into the paste. -/
noncomputable def letterLiftR (h1 : M₁.IsClosed) (h2 : M₂.IsClosed)
    (hL : M₁.faceLength x₁ = M₂.faceLength x₂) (hS₂ : M₂.IsSimpleFace x₂)
    (hP : 0 < (M₁.pasteSimpleFace M₂ x₁ x₂ h1 h2 hL hS₂).F) :
    LetterLift M₂ (M₁.pasteSimpleFace M₂ x₁ x₂ h1 h2 hL hS₂) (M₂.SameFace x₂) where
  f := fun z => open Classical in if h : M₂.SameFace x₂ z then ⟨0, hP⟩
    else Map.pasteInR M₁.toMap M₂.toMap x₁ x₂ h1 h2 hL hS₂ z h
  U_t0 := fun a ha h => ha (h.trans (M₂.sameFace_t0 a).symm)
  U_t1 := fun a ha h => ha (h.trans (M₂.sameFace_t1 a).symm)
  inj := fun a b ha hb h => by
    rw [letter_dite_neg ha, letter_dite_neg hb] at h
    have h' := congrArg (Map.pasteEquiv M₁.toMap M₂.toMap x₁ x₂) h
    rw [Map.pasteInR_eq, Map.pasteInR_eq, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply] at h'
    exact congrArg Subtype.val (Sum.inr.inj h')
  lab := fun a ha => by
    rw [letter_dite_neg ha]
    simp [Map.pasteInR_eq]
  t0 := fun a ha => by
    have ha' : ¬ M₂.SameFace x₂ (M₂.t0 a) := fun h => ha (h.trans (M₂.sameFace_t0 a).symm)
    rw [letter_dite_neg ha, letter_dite_neg ha']
    exact Map.pasteFace_t0_R h1 h2 hL hS₂ a ha
  t1 := fun a ha => by
    have ha' : ¬ M₂.SameFace x₂ (M₂.t1 a) := fun h => ha (h.trans (M₂.sameFace_t1 a).symm)
    rw [letter_dite_neg ha, letter_dite_neg ha']
    exact Map.pasteFace_t1_R h1 h2 hL hS₂ a ha
  t2 := fun a ha ha2 => by
    rw [letter_dite_neg ha, letter_dite_neg ha2]
    exact Map.pasteFace_t2_R_out h1 h2 hL hS₂ a ha ha2

theorem letterLiftL_f (h1 : M₁.IsClosed) (h2 : M₂.IsClosed)
    (hL : M₁.faceLength x₁ = M₂.faceLength x₂) (hS₂ : M₂.IsSimpleFace x₂)
    (hP : 0 < (M₁.pasteSimpleFace M₂ x₁ x₂ h1 h2 hL hS₂).F) {w : Fin M₁.F}
    (hw : ¬ M₁.SameFace x₁ w) :
    (letterLiftL h1 h2 hL hS₂ hP).f w = Map.pasteInL M₁.toMap M₂.toMap x₁ x₂ h1 h2 hL hS₂ w hw :=
  letter_dite_neg hw

theorem letterLiftR_f (h1 : M₁.IsClosed) (h2 : M₂.IsClosed)
    (hL : M₁.faceLength x₁ = M₂.faceLength x₂) (hS₂ : M₂.IsSimpleFace x₂)
    (hP : 0 < (M₁.pasteSimpleFace M₂ x₁ x₂ h1 h2 hL hS₂).F) {b : Fin M₂.F}
    (hb : ¬ M₂.SameFace x₂ b) :
    (letterLiftR h1 h2 hL hS₂ hP).f b = Map.pasteInR M₁.toMap M₂.toMap x₁ x₂ h1 h2 hL hS₂ b hb :=
  letter_dite_neg hb

/-- Every flag of the paste is a lift from one of the two sides. -/
theorem letterLift_cover (h1 : M₁.IsClosed) (h2 : M₂.IsClosed)
    (hL : M₁.faceLength x₁ = M₂.faceLength x₂) (hS₂ : M₂.IsSimpleFace x₂)
    (hP : 0 < (M₁.pasteSimpleFace M₂ x₁ x₂ h1 h2 hL hS₂).F)
    (z : Fin (M₁.pasteSimpleFace M₂ x₁ x₂ h1 h2 hL hS₂).F) :
    (∃ w, ¬ M₁.SameFace x₁ w ∧ (letterLiftL h1 h2 hL hS₂ hP).f w = z) ∨
      ∃ b, ¬ M₂.SameFace x₂ b ∧ (letterLiftR h1 h2 hL hS₂ hP).f b = z := by
  rcases he : Map.pasteEquiv M₁.toMap M₂.toMap x₁ x₂ z with ⟨w, hw⟩ | ⟨b, hb⟩
  · refine Or.inl ⟨w, hw, ?_⟩
    rw [letterLiftL_f h1 h2 hL hS₂ hP hw, Map.pasteInL_eq, ← he, Equiv.symm_apply_apply]
  · refine Or.inr ⟨b, hb, ?_⟩
    rw [letterLiftR_f h1 h2 hL hS₂ hP hb, Map.pasteInR_eq, ← he, Equiv.symm_apply_apply]

/-- The two lifts of a paste have disjoint images. -/
theorem letterLift_LR_ne (h1 : M₁.IsClosed) (h2 : M₂.IsClosed)
    (hL : M₁.faceLength x₁ = M₂.faceLength x₂) (hS₂ : M₂.IsSimpleFace x₂)
    (hP : 0 < (M₁.pasteSimpleFace M₂ x₁ x₂ h1 h2 hL hS₂).F) {w : Fin M₁.F} {b : Fin M₂.F}
    (hw : ¬ M₁.SameFace x₁ w) (hb : ¬ M₂.SameFace x₂ b) :
    (letterLiftL h1 h2 hL hS₂ hP).f w ≠ (letterLiftR h1 h2 hL hS₂ hP).f b := by
  rw [letterLiftL_f h1 h2 hL hS₂ hP hw, letterLiftR_f h1 h2 hL hS₂ hP hb]
  intro h
  have h' := congrArg (Map.pasteEquiv M₁.toMap M₂.toMap x₁ x₂) h
  rw [Map.pasteInL_eq, Map.pasteInR_eq, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h'
  exact Sum.inl_ne_inr h'

/-- `t2` across the seam of a paste, from the side of `M₁`. -/
theorem letterLiftL_t2_in (h1 : M₁.IsClosed) (h2 : M₂.IsClosed)
    (hL : M₁.faceLength x₁ = M₂.faceLength x₂) (hS₂ : M₂.IsSimpleFace x₂)
    (hP : 0 < (M₁.pasteSimpleFace M₂ x₁ x₂ h1 h2 hL hS₂).F) {w : Fin M₁.F}
    (hw : ¬ M₁.SameFace x₁ w) (hin : M₁.SameFace x₁ (M₁.t2 w)) :
    (M₁.pasteSimpleFace M₂ x₁ x₂ h1 h2 hL hS₂).t2 ((letterLiftL h1 h2 hL hS₂ hP).f w) =
      (letterLiftR h1 h2 hL hS₂ hP).f
        (M₂.t2 (Map.faceBij h1 h2 x₁ x₂ hL ⟨M₁.t2 w, hin⟩).1) := by
  rw [letterLiftL_f h1 h2 hL hS₂ hP hw,
    letterLiftR_f h1 h2 hL hS₂ hP (hS₂.1 _ (Map.faceBij h1 h2 x₁ x₂ hL ⟨M₁.t2 w, hin⟩).2)]
  exact Map.pasteFace_t2_L_in h1 h2 hL hS₂ w hw hin

end PasteLift

end

end MinorDecomp
