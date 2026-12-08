module

public import MinorDecomp.Nest.Lemma107LetterRing
public import MinorDecomp.Nest.BandAlgoLetterHostCert
import MinorDecomp.Wram.FastArithHook

/-!
# The cycle paste of the program (Lemma 10.7 for one letter)

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026), builds the child sphere of a
letter by pasting a cycle of `k` pieces into the quadrilaterals of a prism. In Lean the proof does
this in `LetterRingData.build` (`Nest/Lemma107LetterRing.lean`), and the program does it in
`letterPasteRingDet` (`Nest/BandAlgoLetterHandleDet.lean`), with the renumbered paste
`NodeMap.pasteN` in place of `NodeMap.pasteSimpleFace`.

Here we compare the two, for any letter. The program gets the skeleton of the proof, and for each
piece a map isomorphic to the piece of the proof, with the image of its sealing face as the flag
to paste at. Then the map of the program is isomorphic to the map of the proof, and the
isomorphism sends the lifts of the proof to the flag maps that the program returns
(`LetterRingData.letterPasteRingDet_cert`).

The proof follows the pastes one at a time. At each step we use that `NodeMap.pasteSimpleFace`
respects isomorphisms of both maps (`pasteSimpleFace_iso_congr`), and that `NodeMap.pasteN` is
isomorphic to `NodeMap.pasteSimpleFace` with the flag maps of the program (`pasteN_iso`).
-/

namespace MinorDecomp

open MinorDecomp.Nest

public section

namespace LetterRingData

variable {k : ℕ} {D : LetterRingData k}

/-! ## One paste -/

section Step

variable {j : ℕ} (S : D.State j) (hj : j < k) {M : NodeMap} (e : NodeMapIso S.A M)
  {P' : NodeMap} (ψ : NodeMapIso (D.P ⟨j, hj⟩) P')

/-- The conditions of the paste of the program at step `j`: the two maps are closed, the two
faces have the same length, and the face of the piece is simple. Each one holds because it holds
for the maps of the proof, and isomorphisms keep it. -/
theorem State.detPaste_hyps :
    M.IsClosed ∧ P'.IsClosed ∧
      M.faceLength (e.e (S.x1 hj)) = P'.faceLength (ψ.e (D.g ⟨j, hj⟩)) ∧
      P'.IsSimpleFace (ψ.e (D.g ⟨j, hj⟩)) :=
  ⟨e.toMapIso.isClosed_iff.mp S.valid.1, ψ.toMapIso.isClosed_iff.mp (D.hP _).1,
    (e.faceLength_eq _).trans ((S.x1_faceLength hj).trans (ψ.faceLength_eq _).symm),
    (ψ.isSimpleFace_iff _).mpr (D.hg_simple _)⟩

/-- The paste of the program at step `j`, when the map so far is `M` and the piece is `P'`. -/
noncomputable abbrev State.detPaste : NodeMap :=
  M.pasteN P' (e.e (S.x1 hj)) (ψ.e (D.g ⟨j, hj⟩)) (S.detPaste_hyps hj e ψ).1
    (S.detPaste_hyps hj e ψ).2.1 (S.detPaste_hyps hj e ψ).2.2.1 (S.detPaste_hyps hj e ψ).2.2.2

/-- The isomorphism from the map after step `j` of the proof to the paste of the program. -/
noncomputable def State.detPasteIso : NodeMapIso (S.step hj).A (S.detPaste hj e ψ) :=
  (pasteSimpleFace_iso_congr e ψ rfl rfl S.valid.1 (D.hP _).1 (S.detPaste_hyps hj e ψ).1
    (S.detPaste_hyps hj e ψ).2.1 (S.x1_faceLength hj) (S.detPaste_hyps hj e ψ).2.2.1
    (D.hg_simple _) (S.detPaste_hyps hj e ψ).2.2.2).trans
  (pasteN_iso M P' (e.e (S.x1 hj)) (ψ.e (D.g ⟨j, hj⟩)) (S.detPaste_hyps hj e ψ).1
    (S.detPaste_hyps hj e ψ).2.1 (S.detPaste_hyps hj e ψ).2.2.1 (S.detPaste_hyps hj e ψ).2.2.2)

/-- On a flag of the old map, the isomorphism of step `j` is the left flag map of the program. -/
theorem State.detPasteIso_liftL {w : Fin S.A.F} (hw : ¬ S.A.SameFace (S.x1 hj) w) :
    ((S.detPasteIso hj e ψ).e ((S.liftL hj).f w)).1 =
      M.pasteInLN (e.e (S.x1 hj)) (e.e w).1 := by
  rw [letterLiftL_f _ _ _ _ _ hw]
  exact (congrArg (fun x => ((pasteN_iso M P' _ _ _ _ _ _).e x).1)
    (pasteSimpleFace_iso_congr_inL e ψ rfl rfl _ _ _ _ _ _ _ _ w hw)).trans
    (pasteN_iso_inL _ _ _ _ _ _ _ _ _ _)

/-- On a flag of the piece, the isomorphism of step `j` is the right flag map of the program. -/
theorem State.detPasteIso_liftR {b : Fin (D.P ⟨j, hj⟩).F}
    (hb : ¬ (D.P ⟨j, hj⟩).SameFace (D.g ⟨j, hj⟩) b) :
    ((S.detPasteIso hj e ψ).e ((S.liftR hj).f b)).1 =
      M.pasteInRN P' (e.e (S.x1 hj)) (ψ.e (D.g ⟨j, hj⟩)) (ψ.e b).1 := by
  rw [letterLiftR_f _ _ _ _ _ hb]
  exact (congrArg (fun x => ((pasteN_iso M P' _ _ _ _ _ _).e x).1)
    (pasteSimpleFace_iso_congr_inR e ψ rfl rfl _ _ _ _ _ _ _ _ b hb)).trans
    (pasteN_iso_inR _ _ _ _ _ _ _ _ _ _)

end Step

/-! ## All the pastes -/

section Ring

variable (D) (P' : Fin k → NodeMap) (ψ : (i : Fin k) → NodeMapIso (D.P i) (P' i))

/-- The pieces given to the program: piece `i` goes into the flag `D.q i` of the skeleton, and it
is the map `P' i`, pasted at the image of its sealing face. -/
noncomputable abbrev detPieces : List (ℕ × NodeMap × ℕ) :=
  List.ofFn fun i : Fin k => ((D.q i).1, P' i, ((ψ i).e (D.g i)).1)

/-- The program after its first `j` pastes. -/
private noncomputable abbrev pstAt (j : ℕ) : NodeMap × (ℕ → ℕ) × List (ℕ → ℕ) :=
  letterPasteRingDet D.B ((D.detPieces P' ψ).take j)

private theorem pstAt_succ {j : ℕ} (hj : j < k) :
    pstAt D P' ψ (j + 1) = letterPasteStepDet (pstAt D P' ψ j)
      ((D.q ⟨j, hj⟩).1, P' ⟨j, hj⟩, ((ψ ⟨j, hj⟩).e (D.g ⟨j, hj⟩)).1) := by
  unfold pstAt letterPasteRingDet
  rw [List.take_add_one, List.foldl_append, List.getElem?_ofFn]
  simp [hj]

/-- The facts that the induction carries: an isomorphism from the map of the proof to the map of
the program after `j` pastes, which sends the lift of the skeleton and the lift of each pasted
piece to the flag maps of the program. -/
private def Good (j : ℕ) (hj : j ≤ k) : Prop :=
  ∃ e : NodeMapIso (D.build j hj).A (pstAt D P' ψ j).1,
    (∀ a, ¬ D.glued j a → (e.e ((D.build j hj).liftB.f a)).1 = (pstAt D P' ψ j).2.1 a.1) ∧
    (∀ (i : Fin k) (hi : i.1 < j) (b : Fin (D.P i).F), ¬ (D.P i).SameFace (D.g i) b →
      (e.e (((D.build j hj).liftP i hi).f b)).1 =
        ((pstAt D P' ψ j).2.2.getD i.1 id) ((ψ i).e b).1) ∧
    (pstAt D P' ψ j).2.2.length = j

private theorem good_zero : Good D P' ψ 0 (Nat.zero_le k) :=
  ⟨NodeMapIso.ofEq rfl, fun _ _ => rfl, fun _ hi => absurd hi (Nat.not_lt_zero _), rfl⟩

private theorem getD_map_append {l : List (ℕ → ℕ)} {g : (ℕ → ℕ) → ℕ → ℕ} {x : ℕ → ℕ} {i : ℕ}
    (hi : i < l.length) : (l.map g ++ [x]).getD i id = g (l.getD i id) := by
  rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getD_eq_getElem _ _ hi,
    List.getElem_append_left (by simpa using hi), List.getElem_map]

private theorem getD_append_last {l : List (ℕ → ℕ)} {x : ℕ → ℕ} {i : ℕ} (hi : i = l.length) :
    (l ++ [x]).getD i id = x := by
  subst hi; simp

/-- One paste keeps the facts of `Good`. -/
private theorem step_good {j : ℕ} (hj : j < k) (S : D.State j)
    (pst : NodeMap × (ℕ → ℕ) × List (ℕ → ℕ)) (e : NodeMapIso S.A pst.1)
    (hB : ∀ a, ¬ D.glued j a → (e.e (S.liftB.f a)).1 = pst.2.1 a.1)
    (hP : ∀ (i : Fin k) (hi : i.1 < j) (b : Fin (D.P i).F), ¬ (D.P i).SameFace (D.g i) b →
      (e.e ((S.liftP i hi).f b)).1 = (pst.2.2.getD i.1 id) ((ψ i).e b).1)
    (hlen : pst.2.2.length = j) :
    let pst' := letterPasteStepDet pst
      ((D.q ⟨j, hj⟩).1, P' ⟨j, hj⟩, ((ψ ⟨j, hj⟩).e (D.g ⟨j, hj⟩)).1)
    ∃ e' : NodeMapIso (S.step hj).A pst'.1,
      (∀ a, ¬ D.glued (j + 1) a → (e'.e ((S.step hj).liftB.f a)).1 = pst'.2.1 a.1) ∧
      (∀ (i : Fin k) (hi : i.1 < j + 1) (b : Fin (D.P i).F), ¬ (D.P i).SameFace (D.g i) b →
        (e'.e (((S.step hj).liftP i hi).f b)).1 = (pst'.2.2.getD i.1 id) ((ψ i).e b).1) ∧
      pst'.2.2.length = j + 1 := by
  intro pst'
  have hc := S.detPaste_hyps hj e (ψ ⟨j, hj⟩)
  -- the flag of the program for the quadrilateral `j` is the image of the lifted quadrilateral
  have hx : pst.2.1 (D.q ⟨j, hj⟩).1 = (e.e (S.x1 hj)).1 :=
    (hB _ (D.not_glued_self hj)).symm
  have hstep : pst' =
      (S.detPaste hj e (ψ ⟨j, hj⟩), pst.1.pasteInLN (e.e (S.x1 hj)) ∘ pst.2.1,
        pst.2.2.map (fun l => pst.1.pasteInLN (e.e (S.x1 hj)) ∘ l) ++
          [pst.1.pasteInRN (P' ⟨j, hj⟩) (e.e (S.x1 hj)) ((ψ ⟨j, hj⟩).e (D.g ⟨j, hj⟩))]) := by
    simp only [pst', letterPasteStepDet]
    rw [hx, LetterHostCert.lcPasteNDet_eq _ _ hc.1 hc.2.1 hc.2.2.1 hc.2.2.2]
  rw [hstep]
  refine ⟨S.detPasteIso hj e (ψ ⟨j, hj⟩), fun a ha => ?_, fun i hi b hb => ?_, by simp [hlen]⟩
  · obtain ⟨ha1, ha2⟩ := S.not_x1_of_not_glued_succ hj ha
    change ((S.detPasteIso hj e _).e ((S.liftL hj).f (S.liftB.f a))).1 =
      pst.1.pasteInLN (e.e (S.x1 hj)) (pst.2.1 a.1)
    rw [S.detPasteIso_liftL hj e _ ha2, hB a ha1]
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | hi'
    · change ((S.detPasteIso hj e _).e ((S.newLiftP hj i hi).f b)).1 = _
      rw [S.newLiftP_old hj i hi hi' b, S.detPasteIso_liftL hj e _ (S.liftP_not_x1 hj i hi' hb),
        hP i hi' b hb, getD_map_append (hlen ▸ hi')]
      rfl
    · obtain rfl : i = ⟨j, hj⟩ := Fin.ext hi'
      change ((S.detPasteIso hj e _).e ((S.newLiftP hj ⟨j, hj⟩ hi).f b)).1 = _
      rw [S.newLiftP_new hj hi b, S.detPasteIso_liftR hj e _ hb,
        getD_append_last (by simp [hlen])]

private theorem good_succ {j : ℕ} (hj : j < k) (h : Good D P' ψ j hj.le) :
    Good D P' ψ (j + 1) hj := by
  obtain ⟨e, hB, hP, hlen⟩ := h
  rw [Good, pstAt_succ D P' ψ hj]
  exact step_good D P' ψ hj (D.build j hj.le) _ e hB hP hlen

private theorem good_all : ∀ (j : ℕ) (hj : j ≤ k), Good D P' ψ j hj
  | 0, _ => good_zero D P' ψ
  | j + 1, hj => good_succ D P' ψ hj (good_all j _)

/-- **The paste of the program is the cycle paste.** When the program gets the skeleton `D.B` and,
for each piece `i`, a map `P' i` isomorphic to the piece `D.P i` by `ψ i`, pasted at the image of
the sealing face `D.g i` into the flag `D.q i`, then there is an isomorphism `e` from the result
`D.fin.A` of the proof to the map of the program. It sends the lift of each flag of the skeleton
outside the quadrilaterals to the skeleton flag map of the program, and the lift of each flag of
piece `i` outside its sealing face to the flag map of piece `i` of the program, after `ψ i`. -/
theorem letterPasteRingDet_cert :
    ∃ e : NodeMapIso D.fin.A (letterPasteRingDet D.B (D.detPieces P' ψ)).1,
      (∀ a, ¬ D.glued k a →
        (e.e (D.fin.liftB.f a)).1 = (letterPasteRingDet D.B (D.detPieces P' ψ)).2.1 a.1) ∧
      ∀ (i : Fin k) (b : Fin (D.P i).F), ¬ (D.P i).SameFace (D.g i) b →
        (e.e ((D.lp i).f b)).1 =
          ((letterPasteRingDet D.B (D.detPieces P' ψ)).2.2.getD i.1 id) ((ψ i).e b).1 := by
  have h := good_all D P' ψ k le_rfl
  have key : pstAt D P' ψ k = letterPasteRingDet D.B (D.detPieces P' ψ) := by
    unfold pstAt; rw [List.take_of_length_le (by simp)]
  rw [Good, key] at h
  obtain ⟨e, hB, hP, -⟩ := h
  exact ⟨e, hB, fun i b hb => hP i i.2 b hb⟩

end Ring

end LetterRingData

end

end MinorDecomp
