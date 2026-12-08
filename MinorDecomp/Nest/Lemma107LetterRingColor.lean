module

public import MinorDecomp.Nest.Lemma107LetterRing
import MinorDecomp.Wram.FastArithHook

/-!
# Sides of a cycle in the child sphere (Lemma 10.7 for one letter)

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) traces the face cycles `D_i` in
the closed inside of `D_{3n+2}`. We build that inside as a cycle of pieces around the opening
(`Nest/Lemma107LetterRing.lean`). To tell the two sides of the trace of a cycle apart, we color the
flags: each piece gets a coloring from its own chord (`sphere_chord_coloring`), the opening gets one
color and the outside the other. This file glues these colorings into one coloring of the child
sphere (`LetterRingData.fin_color`). The glued coloring is constant on each side of the trace, so
flags of different colors are on different sides.
-/

namespace MinorDecomp

@[expose] public section

namespace LetterRingData

variable {k : ℕ} (D : LetterRingData k)

/-- Every flag of the skeleton is in the opening, in the outside, or in a quadrilateral. -/
theorem B_face_cases (w : Fin D.B.F) :
    D.B.SameFace (D.fs 0) w ∨ D.B.SameFace (D.fs 1) w ∨ ∃ i : Fin k, D.B.SameFace (D.q i) w := by
  by_cases h : D.glued k w
  · obtain ⟨i, _, hi⟩ := h
    exact Or.inr (Or.inr ⟨i, hi⟩)
  · rcases (D.not_glued_k_iff w).mp h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

/-- A piece flag whose `t2` is on the sealing face is `t2` of flag `m` of that face. -/
theorem piece_t2_seal (i : Fin k) {b : Fin (D.P i).F}
    (hb : (D.P i).SameFace (D.g i) ((D.P i).t2 b)) :
    ∃ m, m < D.B.faceLength (D.q i) ∧
      ∃ bb, b = (D.P i).t2 (letterFaceFlag (D.P i).toMap (D.g i) m bb) := by
  obtain ⟨m, hm, bb, h⟩ := exists_letterFaceFlag (D.hP i).1 hb
  refine ⟨m, by rw [← D.faceLength_g i]; exact hm, bb, ?_⟩
  rw [h, (D.hP i).1.t2_t2]

/-- **Gluing colorings.** Take a coloring of each piece, a color `colO` for the opening and a
color `colT` for the outside. Suppose each piece coloring is unchanged by `t0` and `t1`, and by
`t2` at every flag whose lift is off `Γ`. Suppose also that across each seam the colors agree:
the piece color next to the opening is `colO`, next to the outside it is `colT`, and two pieces
agree where they meet. Then the colorings glue into one coloring of the child sphere that is
constant on each side of `Γ`. -/
theorem fin_color (Γ : List (Fin D.fin.A.F)) (cols : (i : Fin k) → Fin (D.P i).F → Bool)
    (colO colT : Bool)
    (h_t0 : ∀ i b, ¬ (D.P i).SameFace (D.g i) b → cols i ((D.P i).t0 b) = cols i b)
    (h_t1 : ∀ i b, ¬ (D.P i).SameFace (D.g i) b → cols i ((D.P i).t1 b) = cols i b)
    (h_t2 : ∀ i b, ¬ (D.P i).SameFace (D.g i) b → ¬ (D.P i).SameFace (D.g i) ((D.P i).t2 b) →
      ¬ D.fin.A.OnCycle Γ ((D.lp i).f b) → cols i ((D.P i).t2 b) = cols i b)
    (h_O : ∀ i m, m < D.B.faceLength (D.q i) → ∀ bb,
      D.B.SameFace (D.fs 0) (D.B.t2 (letterFaceFlag D.B.toMap (D.q i) m bb)) →
      cols i ((D.P i).t2 (letterFaceFlag (D.P i).toMap (D.g i) m bb)) = colO)
    (h_T : ∀ i m, m < D.B.faceLength (D.q i) → ∀ bb,
      D.B.SameFace (D.fs 1) (D.B.t2 (letterFaceFlag D.B.toMap (D.q i) m bb)) →
      cols i ((D.P i).t2 (letterFaceFlag (D.P i).toMap (D.g i) m bb)) = colT)
    (h_PP : ∀ i i' m, m < D.B.faceLength (D.q i) → ∀ bb m', m' < D.B.faceLength (D.q i') →
      ∀ bb', D.B.t2 (letterFaceFlag D.B.toMap (D.q i) m bb) =
        letterFaceFlag D.B.toMap (D.q i') m' bb' →
      cols i ((D.P i).t2 (letterFaceFlag (D.P i).toMap (D.g i) m bb)) =
        cols i' ((D.P i').t2 (letterFaceFlag (D.P i').toMap (D.g i') m' bb'))) :
    ∃ col : Fin D.fin.A.F → Bool,
      (∀ i b, ¬ (D.P i).SameFace (D.g i) b → col ((D.lp i).f b) = cols i b) ∧
      (∀ z, D.fin.A.SameFace D.fo z → col z = colO) ∧
      (∀ z, D.fin.A.SameFace D.ft z → col z = colT) ∧
      (∀ a b, D.fin.A.SameFaceSide Γ a b → col a = col b) := by
  classical
  let col : Fin D.fin.A.F → Bool := fun z =>
    if h : ∃ (i : Fin k) (b : Fin (D.P i).F), ¬ (D.P i).SameFace (D.g i) b ∧ (D.lp i).f b = z
    then cols h.choose h.choose_spec.choose
    else if D.fin.A.SameFace D.fo z then colO else colT
  -- A lifted piece flag comes from one piece and one flag only.
  have huniq : ∀ (i i' : Fin k) (b : Fin (D.P i).F) (b' : Fin (D.P i').F),
      ¬ (D.P i).SameFace (D.g i) b → ¬ (D.P i').SameFace (D.g i') b' →
      (D.lp i').f b' = (D.lp i).f b → cols i' b' = cols i b := by
    intro i i' b b' hb hb' h
    by_cases hii : i' = i
    · subst hii
      rw [(D.lp i').inj b' b hb' hb h]
    · exact absurd (by rw [h]; exact D.fin.A.sameFace_refl _) (D.lp_ne_lp hii hb' hb)
  have hcol_lp : ∀ i b, ¬ (D.P i).SameFace (D.g i) b → col ((D.lp i).f b) = cols i b := by
    intro i b hb
    have h : ∃ (i' : Fin k) (b' : Fin (D.P i').F), ¬ (D.P i').SameFace (D.g i') b' ∧
        (D.lp i').f b' = (D.lp i).f b := ⟨i, b, hb, rfl⟩
    simp only [col]
    rw [dite_eq_left h]
    exact huniq i _ b _ hb h.choose_spec.choose_spec.1 h.choose_spec.choose_spec.2
  have hnot_lp : ∀ z, (D.fin.A.SameFace D.fo z ∨ D.fin.A.SameFace D.ft z) →
      ¬ ∃ (i : Fin k) (b : Fin (D.P i).F), ¬ (D.P i).SameFace (D.g i) b ∧ (D.lp i).f b = z := by
    rintro z (hz | hz) ⟨i, b, hb, rfl⟩
    · exact D.lp_ne_fo i hb hz
    · exact D.lp_ne_ft i hb hz
  have hcol_O : ∀ z, D.fin.A.SameFace D.fo z → col z = colO := by
    intro z hz
    simp only [col]
    rw [letter_dite_neg (hnot_lp z (Or.inl hz))]
    simp [hz]
  have hcol_T : ∀ z, D.fin.A.SameFace D.ft z → col z = colT := by
    intro z hz
    have hzo : ¬ D.fin.A.SameFace D.fo z := fun h => D.fo_ne_ft (h.trans hz.symm)
    simp only [col]
    rw [letter_dite_neg (hnot_lp z (Or.inr hz))]
    simp [hzo]
  -- `t2` from the opening lands on a piece next to the opening.
  have hO_t2 : ∀ x, D.fin.A.SameFace D.fo x → col (D.fin.A.t2 x) = colO := by
    intro x hx
    obtain ⟨a, ha, rfl, hfa⟩ := D.fin.liftB.face_mem D.fin.valid.1 D.not_glued_fs0 hx
    have hga : D.glued k (D.B.t2 a) := by
      by_contra hng
      rcases (D.not_glued_k_iff _).mp hng with h | h
      · exact (D.hfs_simple 0).1 a hfa h
      · exact D.hOT a hfa h
    obtain ⟨i, _, hqi⟩ := hga
    obtain ⟨m, hm, bb, hmb⟩ := exists_letterFaceFlag D.hB.1 hqi
    have hs : D.fin.A.t2 (D.fin.liftB.f a) =
        (D.lp i).f ((D.P i).t2 (letterFaceFlag (D.P i).toMap (D.g i) m bb)) :=
      D.fin.seamB a i i.2 ha m hm bb hmb.symm
    rw [hs, hcol_lp i _ (letterSimple_t2_faceFlag (D.hg_simple i) m bb)]
    exact h_O i m hm bb (by rw [hmb, D.hB.1.t2_t2]; exact hfa)
  -- `t2` from the outside lands on a piece next to the outside.
  have hT_t2 : ∀ x, D.fin.A.SameFace D.ft x → col (D.fin.A.t2 x) = colT := by
    intro x hx
    obtain ⟨a, ha, rfl, hfa⟩ := D.fin.liftB.face_mem D.fin.valid.1 D.not_glued_fs1 hx
    have hga : D.glued k (D.B.t2 a) := by
      by_contra hng
      rcases (D.not_glued_k_iff _).mp hng with h | h
      · exact D.hOT _ h (by rw [D.hB.1.t2_t2]; exact hfa)
      · exact (D.hfs_simple 1).1 a hfa h
    obtain ⟨i, _, hqi⟩ := hga
    obtain ⟨m, hm, bb, hmb⟩ := exists_letterFaceFlag D.hB.1 hqi
    have hs : D.fin.A.t2 (D.fin.liftB.f a) =
        (D.lp i).f ((D.P i).t2 (letterFaceFlag (D.P i).toMap (D.g i) m bb)) :=
      D.fin.seamB a i i.2 ha m hm bb hmb.symm
    rw [hs, hcol_lp i _ (letterSimple_t2_faceFlag (D.hg_simple i) m bb)]
    exact h_T i m hm bb (by rw [hmb, D.hB.1.t2_t2]; exact hfa)
  refine ⟨col, hcol_lp, hcol_O, hcol_T, fun a b hab => ?_⟩
  induction hab with
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  | rel x y hstep =>
    rcases D.fin_cover x with hx | hx | ⟨i, b, hb, rfl⟩
    · rw [hcol_O x hx]
      rcases hstep with (rfl | rfl) | ⟨rfl, _⟩
      · exact (hcol_O _ (hx.trans (D.fin.A.sameFace_t0 x))).symm
      · exact (hcol_O _ (hx.trans (D.fin.A.sameFace_t1 x))).symm
      · exact (hO_t2 x hx).symm
    · rw [hcol_T x hx]
      rcases hstep with (rfl | rfl) | ⟨rfl, _⟩
      · exact (hcol_T _ (hx.trans (D.fin.A.sameFace_t0 x))).symm
      · exact (hcol_T _ (hx.trans (D.fin.A.sameFace_t1 x))).symm
      · exact (hT_t2 x hx).symm
    · rcases hstep with (rfl | rfl) | ⟨rfl, hnot⟩
      · rw [(D.lp i).t0 b hb, hcol_lp i _ hb, hcol_lp i _ ((D.lp i).U_t0 b hb), h_t0 i b hb]
      · rw [(D.lp i).t1 b hb, hcol_lp i _ hb, hcol_lp i _ ((D.lp i).U_t1 b hb), h_t1 i b hb]
      · by_cases ht : (D.P i).SameFace (D.g i) ((D.P i).t2 b)
        · obtain ⟨m, hm, bb, rfl⟩ := D.piece_t2_seal i ht
          rcases D.B_face_cases (D.B.t2 (letterFaceFlag D.B.toMap (D.q i) m bb)) with
            hw | hw | ⟨i', hw⟩
          · have hng := (D.not_glued_k_iff _).mpr (Or.inl hw)
            rw [D.lp_t2_seamB i hm bb hng, hcol_lp i _ hb,
              hcol_O _ ((D.fin.liftB.sameFace_iff D.hB.1 D.fin.valid.1 D.not_glued_fs0 hng).mpr
                hw), h_O i m hm bb hw]
          · have hng := (D.not_glued_k_iff _).mpr (Or.inr hw)
            rw [D.lp_t2_seamB i hm bb hng, hcol_lp i _ hb,
              hcol_T _ ((D.fin.liftB.sameFace_iff D.hB.1 D.fin.valid.1 D.not_glued_fs1 hng).mpr
                hw), h_T i m hm bb hw]
          · obtain ⟨m', hm', bb', hmb'⟩ := exists_letterFaceFlag D.hB.1 hw
            rw [D.lp_t2_seamPP i i' hm bb hm' bb' hmb'.symm, hcol_lp i _ hb,
              hcol_lp i' _ (letterSimple_t2_faceFlag (D.hg_simple i') m' bb'),
              h_PP i i' m hm bb m' hm' bb' hmb'.symm]
        · rw [(D.lp i).t2 b hb ht, hcol_lp i _ hb, hcol_lp i _ ht, h_t2 i b hb ht hnot]

/-- **Colorings by labels.** The seam conditions of `fin_color` hold when the color of each piece
next to its sealing face depends only on the labels of the edge there, through one rule `inner`
for all pieces, and `inner` gives `colO` on the edges of the opening and `colT` on the edges of
the outside. The reason: `t2` of the skeleton keeps both ends of an edge. -/
theorem fin_color_lab (Γ : List (Fin D.fin.A.F)) (cols : (i : Fin k) → Fin (D.P i).F → Bool)
    (colO colT : Bool) (inner : Option ℕ → Option ℕ → Bool)
    (h_t0 : ∀ i b, ¬ (D.P i).SameFace (D.g i) b → cols i ((D.P i).t0 b) = cols i b)
    (h_t1 : ∀ i b, ¬ (D.P i).SameFace (D.g i) b → cols i ((D.P i).t1 b) = cols i b)
    (h_t2 : ∀ i b, ¬ (D.P i).SameFace (D.g i) b → ¬ (D.P i).SameFace (D.g i) ((D.P i).t2 b) →
      ¬ D.fin.A.OnCycle Γ ((D.lp i).f b) → cols i ((D.P i).t2 b) = cols i b)
    (h_seal : ∀ i m, m < D.B.faceLength (D.q i) → ∀ bb,
      cols i ((D.P i).t2 (letterFaceFlag (D.P i).toMap (D.g i) m bb)) =
        inner (D.B.lab (letterFaceFlag D.B.toMap (D.q i) m bb))
          (D.B.lab (D.B.t0 (letterFaceFlag D.B.toMap (D.q i) m bb))))
    (h_O : ∀ a, D.B.SameFace (D.fs 0) a → inner (D.B.lab a) (D.B.lab (D.B.t0 a)) = colO)
    (h_T : ∀ a, D.B.SameFace (D.fs 1) a → inner (D.B.lab a) (D.B.lab (D.B.t0 a)) = colT) :
    ∃ col : Fin D.fin.A.F → Bool,
      (∀ i b, ¬ (D.P i).SameFace (D.g i) b → col ((D.lp i).f b) = cols i b) ∧
      (∀ z, D.fin.A.SameFace D.fo z → col z = colO) ∧
      (∀ z, D.fin.A.SameFace D.ft z → col z = colT) ∧
      (∀ a b, D.fin.A.SameFaceSide Γ a b → col a = col b) := by
  have hlab2 : ∀ x : Fin D.B.F, D.B.lab (D.B.t2 x) = D.B.lab x := fun x =>
    (letterLab_eq_of_sameVertex D.hB (D.B.sameVertex_t2 x)).symm
  have hlab02 : ∀ x : Fin D.B.F, D.B.lab (D.B.t0 (D.B.t2 x)) = D.B.lab (D.B.t0 x) := fun x => by
    rw [D.hB.1.t0_t2, hlab2]
  refine D.fin_color Γ cols colO colT h_t0 h_t1 h_t2 ?_ ?_ ?_
  · intro i m hm bb hw
    have h := h_O _ hw
    rw [hlab2, hlab02] at h
    rw [h_seal i m hm bb]
    exact h
  · intro i m hm bb hw
    have h := h_T _ hw
    rw [hlab2, hlab02] at h
    rw [h_seal i m hm bb]
    exact h
  · intro i i' m hm bb m' hm' bb' hB
    rw [h_seal i m hm bb, h_seal i' m' hm' bb', ← hB, hlab2, hlab02]

/-- **Sides by colors.** Let `Γ` be a cycle of the child sphere and `col` a coloring that is
constant on each side of `Γ` and differs across one flag of `Γ`. Then two flags are on the same
side of `Γ` exactly when they have the same color. The reason: on a sphere, `Γ` has exactly two
sides, and each flag is on the side of that flag or across it (`Map.cycle_two_sides`). -/
theorem fin_sameFaceSide_iff {Γ : List (Fin D.fin.A.F)} (hΓ : D.fin.A.IsCycle Γ)
    {col : Fin D.fin.A.F → Bool} (hcol : ∀ a b, D.fin.A.SameFaceSide Γ a b → col a = col b)
    {c : Fin D.fin.A.F} (hc : c ∈ Γ) (hcc : col c ≠ col (D.fin.A.t2 c)) (a b : Fin D.fin.A.F) :
    D.fin.A.SameFaceSide Γ a b ↔ col a = col b := by
  refine ⟨hcol a b, fun hab => ?_⟩
  obtain ⟨_, _, hside⟩ := Map.cycle_two_sides D.fin.valid.1 D.fin.euler hΓ
  rcases hside c hc a with ha | ha <;> rcases hside c hc b with hb | hb
  · exact Relation.EqvGen.trans _ _ _ ha (Relation.EqvGen.symm _ _ hb)
  · exact (hcc (by rw [← hcol _ _ ha, ← hcol _ _ hb]; exact hab)).elim
  · exact (hcc (by rw [← hcol _ _ ha, ← hcol _ _ hb]; exact hab.symm)).elim
  · exact Relation.EqvGen.trans _ _ _ ha (Relation.EqvGen.symm _ _ hb)

end LetterRingData

end

end MinorDecomp
