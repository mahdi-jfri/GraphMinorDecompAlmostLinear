module

public import MinorDecomp.Nest.Lemma107LetterLift
import MinorDecomp.Wram.FastArithHook

/-!
# The cycle paste of the child sphere (Lemma 10.7 for one letter)

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026), for a crosscap or a handle,
reads the closed inside of the last face cycle `D_{3n+2}` as a cycle of `k` pieces around the
opening: `k = 4` for a crosscap and `k = 8` for a handle. Each piece is a sphere with one sealing
face (`Nest/Lemma107LetterChord.lean`). The skeleton is a prism over a `k`-gon
(`Nest/Lemma107LetterSkel.lean`): faces `0` (the opening) and `1` (the outside), and the
quadrilaterals `2, …, k + 1`. We paste piece `i` into quadrilateral `i`, one at a time.

`LetterRingData` holds the skeleton, the pieces and the conditions of the pastes.
`LetterRingData.State j` is the map after the first `j` pastes, with the lifts of the skeleton
and of the pasted pieces, and the rules for `t2` across each seam. `LetterRingData.build k` is the
result after all pastes.
-/

namespace MinorDecomp

@[expose] public section

/-- Flag `m` of the face of `x`, read forward (`bb = false`), or its `t0` (`bb = true`). -/
def letterFaceFlag (M : Map) (x : Fin M.F) (m : ℕ) (bb : Bool) : Fin M.F :=
  if bb then M.t0 (M.faceStep^[m] x) else M.faceStep^[m] x

theorem letterFaceFlag_sameFace (M : Map) (x : Fin M.F) (m : ℕ) (bb : Bool) :
    M.SameFace x (letterFaceFlag M x m bb) := by
  unfold letterFaceFlag
  cases bb
  · exact M.sameFace_faceStep_iterate x m
  · exact (M.sameFace_faceStep_iterate x m).trans (M.sameFace_t0 _)

/-- Every flag of the face of `x` is a flag `m` of it, with `m` below the number of corners. -/
theorem exists_letterFaceFlag {M : Map} (hM : M.IsClosed) {x z : Fin M.F} (hz : M.SameFace x z) :
    ∃ m, m < M.faceLength x ∧ ∃ bb, letterFaceFlag M x m bb = z := by
  obtain ⟨⟨i, bb⟩, hi⟩ := (Map.faceFlagsEquiv hM x).surjective ⟨z, hz⟩
  refine ⟨i.1, i.2, bb, ?_⟩
  have h := congrArg Subtype.val hi
  cases bb
  · rw [Map.faceFlagsEquiv_apply_false] at h; exact h
  · rw [Map.faceFlagsEquiv_apply_true] at h; exact h

/-- The face bijection of a paste sends flag `m` of one face to flag `m` of the other. -/
theorem faceBij_letterFaceFlag {M₁ M₂ : Map} (h1 : M₁.IsClosed) (h2 : M₂.IsClosed)
    {x₁ : Fin M₁.F} {x₂ : Fin M₂.F} (hL : M₁.faceLength x₁ = M₂.faceLength x₂) {m : ℕ}
    (hm : m < M₁.faceLength x₁) (bb : Bool) :
    (Map.faceBij h1 h2 x₁ x₂ hL
      ⟨letterFaceFlag M₁ x₁ m bb, letterFaceFlag_sameFace M₁ x₁ m bb⟩).1 =
      letterFaceFlag M₂ x₂ m bb := by
  cases bb
  · exact Map.faceBij_apply_false h1 h2 x₁ x₂ hL ⟨m, hm⟩
  · exact Map.faceBij_apply_true h1 h2 x₁ x₂ hL ⟨m, hm⟩

/-- A lift sends flag `m` of a face to flag `m` of the lifted face. -/
theorem LetterLift.f_letterFaceFlag {M A : NodeMap} {U : Fin M.F → Prop} (e : LetterLift M A U)
    {a : Fin M.F} (ha : ¬ U a) (m : ℕ) (bb : Bool) :
    e.f (letterFaceFlag M.toMap a m bb) = letterFaceFlag A.toMap (e.f a) m bb := by
  obtain ⟨h1, h2⟩ := e.faceStep_iterate ha m
  cases bb
  · exact h1.symm
  · change e.f (M.t0 (M.faceStep^[m] a)) = A.t0 (A.faceStep^[m] (e.f a))
    rw [h1, e.t0 _ h2]

/-- In a simple face, `t2` of a flag of the face leaves the face. -/
theorem letterSimple_t2_faceFlag {M : Map} {x : Fin M.F} (hS : M.IsSimpleFace x)
    (m : ℕ) (bb : Bool) : ¬ M.SameFace x (M.t2 (letterFaceFlag M x m bb)) :=
  hS.1 _ (letterFaceFlag_sameFace M x m bb)

/-- The data of the cycle paste: a sphere skeleton `B` with faces `fs` (all simple, distinct, and
covering every flag, with every flag labelled), and `k` sphere pieces `P i` with a simple face
`g i` labelled as the quadrilateral `i`. Two pieces, or a piece and the skeleton, share only
nodes of the quadrilateral. -/
structure LetterRingData (k : ℕ) where
  B : NodeMap
  fs : Fin (k + 2) → Fin B.F
  P : Fin k → NodeMap
  g : (i : Fin k) → Fin (P i).F
  hB : B.IsValid
  hBχ : B.eulerChar = 2
  hfs_simple : ∀ i, B.IsSimpleFace (fs i)
  hfs_ne : ∀ i j, B.SameFace (fs i) (fs j) → i = j
  hfs_cover : ∀ z, ∃ i, B.SameFace (fs i) z
  hB_lab : ∀ z, ∃ v, B.lab z = some v
  hP : ∀ i, (P i).IsValid
  hPχ : ∀ i, (P i).eulerChar = 2
  hg_simple : ∀ i, (P i).IsSimpleFace (g i)
  hg_labs : ∀ i : Fin k, (P i).faceLabs (g i) = B.faceLabs (fs ⟨i.1 + 2, by omega⟩)
  hnodesB : ∀ (i : Fin k) v, B.IsNode v → (P i).IsNode v →
    some v ∈ B.faceLabs (fs ⟨i.1 + 2, by omega⟩)
  hnodesP : ∀ (i i' : Fin k) v, i ≠ i' → (P i).IsNode v → (P i').IsNode v →
    some v ∈ B.faceLabs (fs ⟨i.1 + 2, by omega⟩)
  hOT : ∀ a, B.SameFace (fs 0) a → ¬ B.SameFace (fs 1) (B.t2 a)

namespace LetterRingData

variable {k : ℕ} (D : LetterRingData k)

/-- The quadrilateral `i` of the skeleton. -/
def q (i : Fin k) : Fin D.B.F := D.fs ⟨i.1 + 2, by omega⟩

/-- The flags of the quadrilaterals pasted before step `j`. -/
def glued (j : ℕ) (a : Fin D.B.F) : Prop :=
  ∃ i : Fin k, i.1 < j ∧ D.B.SameFace (D.q i) a

theorem glued_t0 {j : ℕ} {a : Fin D.B.F} (ha : ¬ D.glued j a) : ¬ D.glued j (D.B.t0 a) := by
  rintro ⟨i, hi, h⟩
  exact ha ⟨i, hi, h.trans (D.B.sameFace_t0 a).symm⟩

theorem glued_t1 {j : ℕ} {a : Fin D.B.F} (ha : ¬ D.glued j a) : ¬ D.glued j (D.B.t1 a) := by
  rintro ⟨i, hi, h⟩
  exact ha ⟨i, hi, h.trans (D.B.sameFace_t1 a).symm⟩

theorem q_simple (i : Fin k) : D.B.IsSimpleFace (D.q i) := D.hfs_simple _

theorem q_ne {i i' : Fin k} (h : D.B.SameFace (D.q i) (D.q i')) : i = i' := by
  have := D.hfs_ne _ _ h
  exact Fin.ext (by have := congrArg Fin.val this; simp only at this; omega)

theorem faceLength_g (i : Fin k) : (D.P i).faceLength (D.g i) = D.B.faceLength (D.q i) := by
  have h := congrArg List.length (D.hg_labs i)
  simpa [NodeMap.faceLabs, Map.faceFlags, q] using h

/-- The skeleton lifted into the map after `j` pastes. -/
theorem not_glued_q {j : ℕ} (i : Fin k) (hij : j ≤ i.1) : ¬ D.glued j (D.q i) := by
  rintro ⟨i', hi', h⟩
  have := D.q_ne h
  subst this
  omega

theorem not_glued_self {j : ℕ} (hj : j < k) : ¬ D.glued j (D.q ⟨j, hj⟩) :=
  D.not_glued_q _ le_rfl

/-- The map after the first `j` pastes, with the lifts of the skeleton and of the pasted pieces.
`seamB` and `seamPP` say where `t2` goes across the boundary of a pasted piece. -/
structure State (j : ℕ) where
  A : NodeMap
  valid : A.IsValid
  euler : A.eulerChar = 2
  nodes : ∀ v, A.IsNode v ↔ D.B.IsNode v ∨ ∃ i : Fin k, i.1 < j ∧ (D.P i).IsNode v
  liftB : LetterLift D.B A (D.glued j)
  liftP : (i : Fin k) → i.1 < j → LetterLift (D.P i) A ((D.P i).SameFace (D.g i))
  cover : ∀ z : Fin A.F, (∃ a, ¬ D.glued j a ∧ liftB.f a = z) ∨
    ∃ (i : Fin k) (hi : i.1 < j) (b : Fin (D.P i).F),
      ¬ (D.P i).SameFace (D.g i) b ∧ (liftP i hi).f b = z
  disjBP : ∀ a (i : Fin k) (hi : i.1 < j) b, ¬ D.glued j a → ¬ (D.P i).SameFace (D.g i) b →
    liftB.f a ≠ (liftP i hi).f b
  disjPP : ∀ (i i' : Fin k) (hi : i.1 < j) (hi' : i'.1 < j) b b', i ≠ i' →
    ¬ (D.P i).SameFace (D.g i) b → ¬ (D.P i').SameFace (D.g i') b' →
    (liftP i hi).f b ≠ (liftP i' hi').f b'
  seamB : ∀ a (i : Fin k) (hi : i.1 < j), ¬ D.glued j a →
    ∀ m, m < D.B.faceLength (D.q i) → ∀ bb : Bool,
    D.B.t2 a = letterFaceFlag D.B.toMap (D.q i) m bb →
    A.t2 (liftB.f a) = (liftP i hi).f ((D.P i).t2 (letterFaceFlag (D.P i).toMap (D.g i) m bb))
  seamPP : ∀ (i i' : Fin k) (hi : i.1 < j) (hi' : i'.1 < j) m, m < D.B.faceLength (D.q i) →
    ∀ (bb : Bool) m', m' < D.B.faceLength (D.q i') → ∀ bb' : Bool,
    D.B.t2 (letterFaceFlag D.B.toMap (D.q i) m bb) = letterFaceFlag D.B.toMap (D.q i') m' bb' →
    A.t2 ((liftP i hi).f ((D.P i).t2 (letterFaceFlag (D.P i).toMap (D.g i) m bb))) =
      (liftP i' hi').f ((D.P i').t2 (letterFaceFlag (D.P i').toMap (D.g i') m' bb'))

/-- The identity lift. -/
def letterLiftId (M : NodeMap) : LetterLift M M (fun _ => False) where
  f := id
  U_t0 := fun _ h => h
  U_t1 := fun _ h => h
  inj := fun _ _ _ _ h => h
  lab := fun _ _ => rfl
  t0 := fun _ _ => rfl
  t1 := fun _ _ => rfl
  t2 := fun _ _ _ => rfl

/-- Before any paste: the skeleton itself. -/
def state0 : D.State 0 where
  A := D.B
  valid := D.hB
  euler := D.hBχ
  nodes := fun v => ⟨fun h => Or.inl h, fun h => h.elim id (fun ⟨_, hi, _⟩ => absurd hi (by omega))⟩
  liftB := (letterLiftId D.B).mono (fun _ h => h.elim) (fun _ h => D.glued_t0 h)
    (fun _ h => D.glued_t1 h)
  liftP := fun _ hi => absurd hi (by omega)
  cover := fun z => Or.inl ⟨z, fun ⟨_, hi, _⟩ => absurd hi (by omega), rfl⟩
  disjBP := fun _ _ hi => absurd hi (by omega)
  disjPP := fun _ _ hi => absurd hi (by omega)
  seamB := fun _ _ hi => absurd hi (by omega)
  seamPP := fun _ _ hi => absurd hi (by omega)

namespace State

variable {D} {j : ℕ} (S : D.State j)

/-- The quadrilateral `j`, lifted into the map after `j` pastes. -/
def x1 (hj : j < k) : Fin S.A.F := S.liftB.f (D.q ⟨j, hj⟩)

theorem x1_faceLength (hj : j < k) :
    S.A.faceLength (S.x1 hj) = (D.P ⟨j, hj⟩).faceLength (D.g ⟨j, hj⟩) :=
  (S.liftB.faceLength_eq (D.not_glued_self hj)).trans (D.faceLength_g _).symm

theorem x1_faceLabs (hj : j < k) :
    S.A.faceLabs (S.x1 hj) = (D.P ⟨j, hj⟩).faceLabs (D.g ⟨j, hj⟩) := by
  rw [x1, S.liftB.faceLabs_eq (D.not_glued_self hj), D.hg_labs]
  rfl

theorem x1_simple (hj : j < k) : S.A.IsSimpleFace (S.x1 hj) := by
  refine S.liftB.isSimpleFace D.hB S.valid (D.not_glued_self hj) (D.q_simple _)
    (fun m => D.hB_lab _) ?_
  intro b hb hU
  obtain ⟨i, hi, hqi⟩ := hU
  obtain ⟨m, hm, bb, hmb⟩ := exists_letterFaceFlag D.hB.1 hqi
  have hbg : ¬ D.glued j b := S.liftB.not_U_of_sameFace D.hB.1 (D.not_glued_self hj) hb
  rw [S.seamB b i hi hbg m hm bb hmb.symm]
  intro hsf
  obtain ⟨b', hb', hfb', _⟩ := S.liftB.face_mem S.valid.1 (D.not_glued_self hj) hsf
  exact S.disjBP b' i hi _ hb' (letterSimple_t2_faceFlag (D.hg_simple i) m bb) hfb'

/-- A flag in the face of the lifted quadrilateral `j` is a lift of a flag of the
quadrilateral. -/
theorem x1_face_mem (hj : j < k) {z : Fin S.A.F} (hz : S.A.SameFace (S.x1 hj) z) :
    ∃ b, ¬ D.glued j b ∧ S.liftB.f b = z ∧ D.B.SameFace (D.q ⟨j, hj⟩) b :=
  S.liftB.face_mem S.valid.1 (D.not_glued_self hj) hz

/-- A lifted piece flag is not in the face of the lifted quadrilateral `j`. -/
theorem liftP_not_x1 (hj : j < k) (i : Fin k) (hi : i.1 < j) {b : Fin (D.P i).F}
    (hb : ¬ (D.P i).SameFace (D.g i) b) : ¬ S.A.SameFace (S.x1 hj) ((S.liftP i hi).f b) := by
  intro h
  obtain ⟨b', hb', hfb', _⟩ := S.x1_face_mem hj h
  exact S.disjBP b' i hi b hb' hb hfb'

theorem x1_nodes (hj : j < k) (v : ℕ) (hA : S.A.IsNode v) (hP : (D.P ⟨j, hj⟩).IsNode v) :
    some v ∈ S.A.faceLabs (S.x1 hj) := by
  rw [S.x1_faceLabs hj, D.hg_labs]
  rcases (S.nodes v).mp hA with hB | ⟨i, hi, hPi⟩
  · exact D.hnodesB _ v hB hP
  · exact D.hnodesP _ i v (fun h => by rw [← h] at hi; simp at hi) hP hPi

/-- The map after pasting piece `j` into the lifted quadrilateral `j`. -/
noncomputable abbrev pasteMap (hj : j < k) : NodeMap :=
  S.A.pasteSimpleFace (D.P ⟨j, hj⟩) (S.x1 hj) (D.g ⟨j, hj⟩) S.valid.1 (D.hP _).1
    (S.x1_faceLength hj) (D.hg_simple _)

theorem pasteMap_props (hj : j < k) :
    (S.pasteMap hj).IsValid ∧
    (S.pasteMap hj).eulerChar = S.A.eulerChar + (D.P ⟨j, hj⟩).eulerChar - 2 ∧
    ∀ v, (S.pasteMap hj).IsNode v ↔ S.A.IsNode v ∨ (D.P ⟨j, hj⟩).IsNode v := by
  obtain ⟨h1, h2, -, h4, -⟩ := NodeMap.pasteSimpleFace_by_faceLabs S.valid (D.hP ⟨j, hj⟩)
    (S.x1_simple hj) (D.hg_simple _) (S.x1_faceLabs hj) (S.x1_nodes hj)
  exact ⟨h1, h2, h4⟩

theorem pasteMap_pos (hj : j < k) : 0 < (S.pasteMap hj).F := (S.pasteMap_props hj).1.1.1

/-- The lift of the map after `j` pastes into the next map. -/
noncomputable abbrev liftL (hj : j < k) :=
  letterLiftL S.valid.1 (D.hP ⟨j, hj⟩).1 (S.x1_faceLength hj) (D.hg_simple _) (S.pasteMap_pos hj)

/-- The lift of piece `j` into the next map. -/
noncomputable abbrev liftR (hj : j < k) :=
  letterLiftR S.valid.1 (D.hP ⟨j, hj⟩).1 (S.x1_faceLength hj) (D.hg_simple _) (S.pasteMap_pos hj)

theorem glued_succ_of (hj : j < k) {a : Fin D.B.F}
    (h : D.glued j a ∨ S.A.SameFace (S.x1 hj) (S.liftB.f a)) : D.glued (j + 1) a := by
  by_cases hg : D.glued j a
  · obtain ⟨i, hi, h'⟩ := hg
    exact ⟨i, by omega, h'⟩
  · have hsf := h.resolve_left hg
    exact ⟨⟨j, hj⟩, by simp,
      (S.liftB.sameFace_iff D.hB.1 S.valid.1 (D.not_glued_self hj) hg).mp hsf⟩

theorem not_x1_of_not_glued_succ (hj : j < k) {a : Fin D.B.F} (ha : ¬ D.glued (j + 1) a) :
    ¬ D.glued j a ∧ ¬ S.A.SameFace (S.x1 hj) (S.liftB.f a) := by
  constructor
  · exact fun h => ha (S.glued_succ_of hj (Or.inl h))
  · exact fun h => ha (S.glued_succ_of hj (Or.inr h))

/-- The lift of the skeleton into the next map. -/
noncomputable def newLiftB (hj : j < k) : LetterLift D.B (S.pasteMap hj) (D.glued (j + 1)) :=
  (S.liftB.comp (S.liftL hj)).mono (fun _ h => S.glued_succ_of hj h)
    (fun _ h => D.glued_t0 h) (fun _ h => D.glued_t1 h)

theorem newLiftB_f (hj : j < k) (a : Fin D.B.F) :
    (S.newLiftB hj).f a = (S.liftL hj).f (S.liftB.f a) := rfl

/-- The lift of piece `i` into the next map. -/
noncomputable def newLiftP (hj : j < k) (i : Fin k) (hi : i.1 < j + 1) :
    LetterLift (D.P i) (S.pasteMap hj) ((D.P i).SameFace (D.g i)) :=
  if h : i.1 < j then
    ((S.liftP i h).comp (S.liftL hj)).mono
      (fun b hb => by
        by_cases hb' : (D.P i).SameFace (D.g i) b
        · exact hb'
        · exact absurd (hb.resolve_left hb') (S.liftP_not_x1 hj i h hb'))
      (fun b hb h' => hb (h'.trans ((D.P i).sameFace_t0 b).symm))
      (fun b hb h' => hb (h'.trans ((D.P i).sameFace_t1 b).symm))
  else
    have h' : (⟨j, hj⟩ : Fin k) = i := Fin.ext (by simp only; omega)
    h' ▸ S.liftR hj

theorem newLiftP_old (hj : j < k) (i : Fin k) (hi : i.1 < j + 1) (h : i.1 < j)
    (b : Fin (D.P i).F) : (S.newLiftP hj i hi).f b = (S.liftL hj).f ((S.liftP i h).f b) := by
  unfold newLiftP
  rw [dite_eq_left h]
  rfl

theorem newLiftP_new (hj : j < k) (hi : j < j + 1) (b : Fin (D.P ⟨j, hj⟩).F) :
    (S.newLiftP hj ⟨j, hj⟩ hi).f b = (S.liftR hj).f b := by
  unfold newLiftP
  rw [dite_eq_right (lt_irrefl j)]

theorem faceBij_eq_of (hj : j < k) {w : Fin S.A.F} (hw : S.A.SameFace (S.x1 hj) w) {m : ℕ}
    (hm : m < D.B.faceLength (D.q ⟨j, hj⟩)) {bb : Bool}
    (hwm : w = letterFaceFlag S.A.toMap (S.x1 hj) m bb) :
    (Map.faceBij S.valid.1 (D.hP ⟨j, hj⟩).1 (S.x1 hj) (D.g ⟨j, hj⟩) (S.x1_faceLength hj)
      ⟨w, hw⟩).1 = letterFaceFlag (D.P ⟨j, hj⟩).toMap (D.g ⟨j, hj⟩) m bb := by
  subst hwm
  have hm' : m < S.A.faceLength (S.x1 hj) := by
    rw [x1, S.liftB.faceLength_eq (D.not_glued_self hj)]; exact hm
  exact faceBij_letterFaceFlag S.valid.1 (D.hP _).1 (S.x1_faceLength hj) hm' bb

/-- `t2` of an old lift of a piece flag across the boundary of its piece, when the flag of the
skeleton behind it is in the quadrilateral `j`. -/
theorem seam_old_new (hj : j < k) (i : Fin k) (h : i.1 < j) {m : ℕ}
    (hm : m < D.B.faceLength (D.q i)) (bb : Bool) {m' : ℕ}
    (hm' : m' < D.B.faceLength (D.q ⟨j, hj⟩)) (bb' : Bool)
    (hB : D.B.t2 (letterFaceFlag D.B.toMap (D.q i) m bb) =
      letterFaceFlag D.B.toMap (D.q ⟨j, hj⟩) m' bb') :
    (S.pasteMap hj).t2 ((S.liftL hj).f ((S.liftP i h).f
      ((D.P i).t2 (letterFaceFlag (D.P i).toMap (D.g i) m bb)))) =
      (S.liftR hj).f ((D.P ⟨j, hj⟩).t2 (letterFaceFlag (D.P ⟨j, hj⟩).toMap (D.g ⟨j, hj⟩) m' bb'))
    := by
  set w := letterFaceFlag D.B.toMap (D.q ⟨j, hj⟩) m' bb' with hw_def
  have hw_ng : ¬ D.glued j w := by
    rintro ⟨i', hi', hq⟩
    have hsf : D.B.SameFace (D.q i') (D.q ⟨j, hj⟩) :=
      hq.trans (letterFaceFlag_sameFace D.B.toMap (D.q ⟨j, hj⟩) m' bb').symm
    have := D.q_ne hsf
    subst this
    simp at hi'
  have ht2w : D.B.t2 w = letterFaceFlag D.B.toMap (D.q i) m bb := by
    rw [← hB, D.hB.1.t2_t2]
  have hseam := S.seamB w i h hw_ng m hm bb ht2w
  have hb_off : ¬ (D.P i).SameFace (D.g i)
      ((D.P i).t2 (letterFaceFlag (D.P i).toMap (D.g i) m bb)) :=
    letterSimple_t2_faceFlag (D.hg_simple i) m bb
  have hval : S.A.t2 ((S.liftP i h).f ((D.P i).t2 (letterFaceFlag (D.P i).toMap (D.g i) m bb))) =
      S.liftB.f w := by
    rw [← hseam, S.valid.1.t2_t2]
  have hwx : S.liftB.f w = letterFaceFlag S.A.toMap (S.x1 hj) m' bb' :=
    S.liftB.f_letterFaceFlag (D.not_glued_self hj) m' bb'
  have hin : S.A.SameFace (S.x1 hj)
      (S.A.t2 ((S.liftP i h).f ((D.P i).t2 (letterFaceFlag (D.P i).toMap (D.g i) m bb)))) := by
    rw [hval, hwx]; exact letterFaceFlag_sameFace _ _ _ _
  rw [letterLiftL_t2_in _ _ _ _ _ (S.liftP_not_x1 hj i h hb_off) hin]
  congr 2
  exact S.faceBij_eq_of hj hin hm' (hval.trans hwx)

/-- **One paste.** Paste piece `j` into the lifted quadrilateral `j`. -/
noncomputable def step (hj : j < k) : D.State (j + 1) where
  A := S.pasteMap hj
  valid := (S.pasteMap_props hj).1
  euler := by rw [(S.pasteMap_props hj).2.1, S.euler, D.hPχ]; omega
  nodes := fun v => by
    rw [(S.pasteMap_props hj).2.2, S.nodes]
    constructor
    · rintro ((h | ⟨i, hi, h⟩) | h)
      · exact Or.inl h
      · exact Or.inr ⟨i, by omega, h⟩
      · exact Or.inr ⟨⟨j, hj⟩, by simp, h⟩
    · rintro (h | ⟨i, hi, h⟩)
      · exact Or.inl (Or.inl h)
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | hi'
        · exact Or.inl (Or.inr ⟨i, hi', h⟩)
        · have : i = ⟨j, hj⟩ := Fin.ext hi'
          subst this
          exact Or.inr h
  liftB := S.newLiftB hj
  liftP := S.newLiftP hj
  cover := fun z => by
    rcases letterLift_cover _ _ _ _ (S.pasteMap_pos hj) z with ⟨w, hw, rfl⟩ | ⟨b, hb, rfl⟩
    · rcases S.cover w with ⟨a, ha, rfl⟩ | ⟨i, hi, b, hb, rfl⟩
      · refine Or.inl ⟨a, fun hg => ?_, rfl⟩
        rcases hg with ⟨i, hi, hq⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | hi'
        · exact ha ⟨i, hi', hq⟩
        · have : i = ⟨j, hj⟩ := Fin.ext hi'
          subst this
          exact hw ((S.liftB.sameFace_iff D.hB.1 S.valid.1 (D.not_glued_self hj) ha).mpr hq)
      · exact Or.inr ⟨i, by omega, b, hb, S.newLiftP_old hj i (by omega) hi b⟩
    · exact Or.inr ⟨⟨j, hj⟩, by simp, b, hb, S.newLiftP_new hj (by omega) b⟩
  disjBP := fun a i hi b ha hb => by
    obtain ⟨ha1, ha2⟩ := S.not_x1_of_not_glued_succ hj ha
    rw [S.newLiftB_f]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | hi'
    · rw [S.newLiftP_old hj i hi hi' b]
      intro heq
      exact S.disjBP a i hi' b ha1 hb
        ((S.liftL hj).inj _ _ ha2 (S.liftP_not_x1 hj i hi' hb) heq)
    · have : i = ⟨j, hj⟩ := Fin.ext hi'
      subst this
      rw [S.newLiftP_new hj hi b]
      exact letterLift_LR_ne _ _ _ _ _ ha2 hb
  disjPP := fun i i' hi hi' b b' hii hb hb' => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h1 | h1 <;>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with h2 | h2
    · rw [S.newLiftP_old hj i hi h1 b, S.newLiftP_old hj i' hi' h2 b']
      intro heq
      exact S.disjPP i i' h1 h2 b b' hii hb hb'
        ((S.liftL hj).inj _ _ (S.liftP_not_x1 hj i h1 hb) (S.liftP_not_x1 hj i' h2 hb') heq)
    · have : i' = ⟨j, hj⟩ := Fin.ext h2
      subst this
      rw [S.newLiftP_old hj i hi h1 b, S.newLiftP_new hj hi' b']
      exact letterLift_LR_ne _ _ _ _ _ (S.liftP_not_x1 hj i h1 hb) hb'
    · have : i = ⟨j, hj⟩ := Fin.ext h1
      subst this
      rw [S.newLiftP_new hj hi b, S.newLiftP_old hj i' hi' h2 b']
      exact fun h => letterLift_LR_ne _ _ _ _ _ (S.liftP_not_x1 hj i' h2 hb') hb h.symm
    · exact absurd (Fin.ext (h1.trans h2.symm)) hii
  seamB := fun a i hi ha m hm bb ht2 => by
    obtain ⟨ha1, ha2⟩ := S.not_x1_of_not_glued_succ hj ha
    rw [S.newLiftB_f]
    have hoff : ¬ (D.P i).SameFace (D.g i)
        ((D.P i).t2 (letterFaceFlag (D.P i).toMap (D.g i) m bb)) :=
      letterSimple_t2_faceFlag (D.hg_simple i) m bb
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | hi'
    · rw [S.newLiftP_old hj i hi hi', (S.liftL hj).t2 _ ha2 (by
        rw [S.seamB a i hi' ha1 m hm bb ht2]; exact S.liftP_not_x1 hj i hi' hoff),
        S.seamB a i hi' ha1 m hm bb ht2]
    · have : i = ⟨j, hj⟩ := Fin.ext hi'
      subst this
      rw [S.newLiftP_new hj hi]
      have hng : ¬ D.glued j (D.B.t2 a) := by
        rw [ht2]
        rintro ⟨i', hi'', hq⟩
        have := D.q_ne (hq.trans (letterFaceFlag_sameFace D.B.toMap _ m bb).symm)
        subst this
        simp at hi''
      have hval : S.A.t2 (S.liftB.f a) = letterFaceFlag S.A.toMap (S.x1 hj) m bb := by
        rw [S.liftB.t2 a ha1 hng, ht2]
        exact S.liftB.f_letterFaceFlag (D.not_glued_self hj) m bb
      have hin : S.A.SameFace (S.x1 hj) (S.A.t2 (S.liftB.f a)) := by
        rw [hval]; exact letterFaceFlag_sameFace _ _ _ _
      rw [letterLiftL_t2_in _ _ _ _ _ ha2 hin]
      congr 2
      exact S.faceBij_eq_of hj hin hm hval
  seamPP := fun i i' hi hi' m hm bb m' hm' bb' hB => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h1 | h1 <;>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with h2 | h2
    · rw [S.newLiftP_old hj i hi h1, S.newLiftP_old hj i' hi' h2]
      have hoff : ¬ (D.P i).SameFace (D.g i)
          ((D.P i).t2 (letterFaceFlag (D.P i).toMap (D.g i) m bb)) :=
        letterSimple_t2_faceFlag (D.hg_simple i) m bb
      have hoff' : ¬ (D.P i').SameFace (D.g i')
          ((D.P i').t2 (letterFaceFlag (D.P i').toMap (D.g i') m' bb')) :=
        letterSimple_t2_faceFlag (D.hg_simple i') m' bb'
      have hS := S.seamPP i i' h1 h2 m hm bb m' hm' bb' hB
      rw [(S.liftL hj).t2 _ (S.liftP_not_x1 hj i h1 hoff)
        (by rw [hS]; exact S.liftP_not_x1 hj i' h2 hoff'), hS]
    · have : i' = ⟨j, hj⟩ := Fin.ext h2
      subst this
      rw [S.newLiftP_old hj i hi h1, S.newLiftP_new hj hi']
      exact S.seam_old_new hj i h1 hm bb hm' bb' hB
    · have : i = ⟨j, hj⟩ := Fin.ext h1
      subst this
      rw [S.newLiftP_new hj hi, S.newLiftP_old hj i' hi' h2]
      have hB' : D.B.t2 (letterFaceFlag D.B.toMap (D.q i') m' bb') =
          letterFaceFlag D.B.toMap (D.q ⟨j, hj⟩) m bb := by
        rw [← hB, D.hB.1.t2_t2]
      have h := S.seam_old_new hj i' h2 hm' bb' hm bb hB'
      rw [← h, (S.pasteMap_props hj).1.1.t2_t2]
    · have : i = i' := Fin.ext (h1.trans h2.symm)
      subst this
      have : i = ⟨j, hj⟩ := Fin.ext h1
      subst this
      exact absurd (hB ▸ letterFaceFlag_sameFace D.B.toMap _ m' bb')
        (letterSimple_t2_faceFlag (D.q_simple _) m bb)

end State

/-- The map after the first `j` pastes, built by recursion on `j`. -/
noncomputable def build : (j : ℕ) → j ≤ k → D.State j
  | 0, _ => D.state0
  | j + 1, h => (build j (by omega)).step (by omega)

/-! ## The child sphere after all pastes -/

/-- The map after all `k` pastes. -/
noncomputable abbrev fin : D.State k := D.build k le_rfl

/-- The face of the opening in the result. -/
noncomputable abbrev fo : Fin D.fin.A.F := D.fin.liftB.f (D.fs 0)

/-- The outside face in the result. -/
noncomputable abbrev ft : Fin D.fin.A.F := D.fin.liftB.f (D.fs 1)

/-- The lift of piece `i` into the result. -/
noncomputable abbrev lp (i : Fin k) : LetterLift (D.P i) D.fin.A ((D.P i).SameFace (D.g i)) :=
  D.fin.liftP i i.2

theorem not_glued_k_iff (a : Fin D.B.F) :
    ¬ D.glued k a ↔ D.B.SameFace (D.fs 0) a ∨ D.B.SameFace (D.fs 1) a := by
  constructor
  · intro h
    obtain ⟨l, hl⟩ := D.hfs_cover a
    by_cases h0 : l.1 = 0
    · left
      have : l = 0 := Fin.ext h0
      exact this ▸ hl
    by_cases h1 : l.1 = 1
    · right
      have : l = 1 := Fin.ext (by simp [h1])
      exact this ▸ hl
    · exfalso
      refine h ⟨⟨l.1 - 2, by omega⟩, by simp; omega, ?_⟩
      have : D.q ⟨l.1 - 2, by omega⟩ = D.fs l := by
        unfold q; congr 1; exact Fin.ext (by simp; omega)
      rw [this]; exact hl
  · rintro (h | h) ⟨i, _, hq⟩
    · have := D.hfs_ne _ _ (hq.trans h.symm)
      have := congrArg Fin.val this
      simp at this
    · have := D.hfs_ne _ _ (hq.trans h.symm)
      have := congrArg Fin.val this
      simp at this

theorem not_glued_fs0 : ¬ D.glued k (D.fs 0) :=
  (D.not_glued_k_iff _).mpr (Or.inl (D.B.sameFace_refl _))

theorem not_glued_fs1 : ¬ D.glued k (D.fs 1) :=
  (D.not_glued_k_iff _).mpr (Or.inr (D.B.sameFace_refl _))

theorem fo_faceLabs : D.fin.A.faceLabs D.fo = D.B.faceLabs (D.fs 0) :=
  D.fin.liftB.faceLabs_eq D.not_glued_fs0

theorem ft_faceLabs : D.fin.A.faceLabs D.ft = D.B.faceLabs (D.fs 1) :=
  D.fin.liftB.faceLabs_eq D.not_glued_fs1

/-- A lifted piece flag is not in the face of a lifted flag of the skeleton. -/
theorem lp_not_sameFace_liftB {a : Fin D.B.F} (ha : ¬ D.glued k a) (i : Fin k)
    {b : Fin (D.P i).F} (hb : ¬ (D.P i).SameFace (D.g i) b) :
    ¬ D.fin.A.SameFace (D.fin.liftB.f a) ((D.lp i).f b) := by
  intro h
  obtain ⟨a', ha', hfa', _⟩ := D.fin.liftB.face_mem D.fin.valid.1 ha h
  exact D.fin.disjBP a' i i.2 b ha' hb hfa'

theorem liftB_simple {a : Fin D.B.F} (ha : ¬ D.glued k a) (hS : D.B.IsSimpleFace a) :
    D.fin.A.IsSimpleFace (D.fin.liftB.f a) := by
  refine D.fin.liftB.isSimpleFace D.hB D.fin.valid ha hS (fun m => D.hB_lab _) ?_
  intro b hb hU
  obtain ⟨i, _, hqi⟩ := hU
  obtain ⟨m, hm, bb, hmb⟩ := exists_letterFaceFlag D.hB.1 hqi
  have hbg : ¬ D.glued k b := D.fin.liftB.not_U_of_sameFace D.hB.1 ha hb
  rw [D.fin.seamB b i i.2 hbg m hm bb hmb.symm]
  exact D.lp_not_sameFace_liftB ha i (letterSimple_t2_faceFlag (D.hg_simple i) m bb)

theorem ft_simple : D.fin.A.IsSimpleFace D.ft := D.liftB_simple D.not_glued_fs1 (D.hfs_simple 1)

theorem fo_ne_ft : ¬ D.fin.A.SameFace D.fo D.ft := by
  intro h
  have := (D.fin.liftB.sameFace_iff D.hB.1 D.fin.valid.1 D.not_glued_fs0 D.not_glued_fs1).mp h
  have := congrArg Fin.val (D.hfs_ne _ _ this)
  simp at this

theorem lp_ne_fo (i : Fin k) {b : Fin (D.P i).F} (hb : ¬ (D.P i).SameFace (D.g i) b) :
    ¬ D.fin.A.SameFace D.fo ((D.lp i).f b) := D.lp_not_sameFace_liftB D.not_glued_fs0 i hb

theorem lp_ne_ft (i : Fin k) {b : Fin (D.P i).F} (hb : ¬ (D.P i).SameFace (D.g i) b) :
    ¬ D.fin.A.SameFace D.ft ((D.lp i).f b) := D.lp_not_sameFace_liftB D.not_glued_fs1 i hb

/-- Lifted flags of different pieces are in different faces. -/
theorem lp_ne_lp {i i' : Fin k} (hii : i ≠ i') {b : Fin (D.P i).F} {b' : Fin (D.P i').F}
    (hb : ¬ (D.P i).SameFace (D.g i) b) (hb' : ¬ (D.P i').SameFace (D.g i') b') :
    ¬ D.fin.A.SameFace ((D.lp i).f b) ((D.lp i').f b') := by
  intro h
  obtain ⟨b'', hb'', hfb'', _⟩ := (D.lp i).face_mem D.fin.valid.1 hb h
  exact D.fin.disjPP i i' i.2 i'.2 b'' b' hii hb'' hb' hfb''

/-- Every flag of the result is in the opening, in the outside, or a lifted piece flag. -/
theorem fin_cover (z : Fin D.fin.A.F) :
    D.fin.A.SameFace D.fo z ∨ D.fin.A.SameFace D.ft z ∨
      ∃ (i : Fin k) (b : Fin (D.P i).F), ¬ (D.P i).SameFace (D.g i) b ∧ (D.lp i).f b = z := by
  rcases D.fin.cover z with ⟨a, ha, rfl⟩ | ⟨i, hi, b, hb, rfl⟩
  · rcases (D.not_glued_k_iff a).mp ha with h | h
    · exact Or.inl ((D.fin.liftB.sameFace_iff D.hB.1 D.fin.valid.1 D.not_glued_fs0 ha).mpr h)
    · exact Or.inr (Or.inl
        ((D.fin.liftB.sameFace_iff D.hB.1 D.fin.valid.1 D.not_glued_fs1 ha).mpr h))
  · exact Or.inr (Or.inr ⟨i, b, hb, rfl⟩)

/-- `t2` across the boundary of piece `i`, where the skeleton behind is the opening or the
outside. -/
theorem lp_t2_seamB (i : Fin k) {m : ℕ} (hm : m < D.B.faceLength (D.q i)) (bb : Bool)
    (hng : ¬ D.glued k (D.B.t2 (letterFaceFlag D.B.toMap (D.q i) m bb))) :
    D.fin.A.t2 ((D.lp i).f ((D.P i).t2 (letterFaceFlag (D.P i).toMap (D.g i) m bb))) =
      D.fin.liftB.f (D.B.t2 (letterFaceFlag D.B.toMap (D.q i) m bb)) := by
  have h := D.fin.seamB _ i i.2 hng m hm bb (D.hB.1.t2_t2 _)
  rw [← h, D.fin.valid.1.t2_t2]

/-- `t2` across the boundary of piece `i`, where the skeleton behind is the quadrilateral of
piece `i'`. -/
theorem lp_t2_seamPP (i i' : Fin k) {m : ℕ} (hm : m < D.B.faceLength (D.q i)) (bb : Bool) {m' : ℕ}
    (hm' : m' < D.B.faceLength (D.q i')) (bb' : Bool)
    (hB : D.B.t2 (letterFaceFlag D.B.toMap (D.q i) m bb) =
      letterFaceFlag D.B.toMap (D.q i') m' bb') :
    D.fin.A.t2 ((D.lp i).f ((D.P i).t2 (letterFaceFlag (D.P i).toMap (D.g i) m bb))) =
      (D.lp i').f ((D.P i').t2 (letterFaceFlag (D.P i').toMap (D.g i') m' bb')) :=
  D.fin.seamPP i i' i.2 i'.2 m hm bb m' hm' bb' hB

end LetterRingData

end

end MinorDecomp
