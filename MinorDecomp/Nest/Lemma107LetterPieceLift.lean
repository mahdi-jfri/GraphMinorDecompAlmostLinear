module

public import MinorDecomp.Nest.Lemma107LetterRing
public import MinorDecomp.Nest.Lemma107LetterPiece
import MinorDecomp.Wram.FastArithHook

/-!
# The lifts of the cells of the pieces into the child sphere

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) builds the child sphere from
pieces. A cell of the child sphere is a cell of a source sphere (the refined annulus, or a refined
rectangle) on the kept side of a cut. It moves into the child sphere through two lifts: first into
its piece (`letterSplitLift`), then into the cycle paste (`LetterRingData.lp`).

To move a cell through a lift (`LetterLift.cellRef`), the far side of each chord must not be
lifted (`FarSide`). In the cycle paste this holds for every flag of a piece (`lp_farSide`): across
the sealing face, `t2` goes to the opening, the outside, or another piece. Through the first lift,
`t2` across the cut goes to the sealing face (`letterSplitLift_t2_bdry`), so the two facts combine
(`LetterLift.comp_farSide`). We also show that lifted flags of different pieces lie in different
faces, and none lies in the opening (`lpc_disjF`, `lpc_open`).
-/

namespace MinorDecomp

@[expose] public section

namespace LetterLift

variable {M A : NodeMap} {U : Fin M.F → Prop}

/-- **The far side through two lifts.** Let `e` lift `M` into `A` and `e'` lift `A` into `A'`.
Suppose the far side holds for every flag of `A` under `e'`, and `t2` across the edge of a lifted
flag of `M` lands in `U'` whenever it leaves the lifted flags. Then the far side holds for the
composite lift at every lifted flag. -/
theorem comp_farSide {A' : NodeMap} {U' : Fin A.F → Prop} (e : LetterLift M A U)
    (e' : LetterLift A A' U') (hfar' : ∀ y, e'.FarSide y)
    (hbd : ∀ x, ¬ U x → U (M.t2 x) → U' (A.t2 (e.f x))) {x : Fin M.F} (hx : ¬ U x) :
    (e.comp e').FarSide x := by
  intro hU z hz
  simp only [not_or] at hz
  -- The far side of `e.f x` is in `U'`.
  have h2 : U' (A.t2 (e.f x)) := by
    rcases hU with h | h
    · exact hbd x hx h
    · by_cases hx2 : U (M.t2 x)
      · exact hbd x hx hx2
      · rw [e.t2 x hx hx2]; exact h
  exact hfar' (e.f x) h2 (e.f z) hz.2

end LetterLift

section SplitLift

variable {M : NodeMap} (hM : M.IsValid) (hχ : M.eulerChar = 2) {C : List (Fin M.F)}
  (hC : M.IsCycle C) (side : Fin M.F)

/-- **Across the cut.** For a flag on the kept side whose `t2` is not, `t2` of its lift is on the
sealing face of the piece. This is `Map.splitSide_bdryFace_iff`, since `t2` commutes with
the map back to `M` (`Map.splitSide_t2_out`). -/
theorem letterSplitLift_t2_bdry {x : Fin M.F} (hx : onChosenSide M.toMap C side x)
    (hx2 : ¬ onChosenSide M.toMap C side (M.t2 x)) :
    (M.splitSide hM hχ C hC side).SameFace (M.toMap.splitBdryFlag hM.1 hχ C hC side)
      ((M.splitSide hM hχ C hC side).t2 ((letterSplitLift hM hχ hC side).f x)) := by
  refine (Map.splitSide_bdryFace_iff hM.1 hχ hC _).mpr ?_
  have h2 : M.toMap.splitOut hM.1 hχ C hC side
      ((M.splitSide hM hχ C hC side).t2 (letterSplitIn hM hχ hC side x)) =
      M.t2 (M.toMap.splitOut hM.1 hχ C hC side (letterSplitIn hM hχ hC side x)) :=
    Map.splitSide_t2_out hM.1 hχ hC _
  change ¬ onChosenSide M.toMap C side (M.toMap.splitOut hM.1 hχ C hC side
    ((M.splitSide hM hχ C hC side).t2 (letterSplitIn hM hχ hC side x)))
  rw [h2, letterSplitIn_out hM hχ hC side hx]
  exact hx2

end SplitLift

namespace LetterRingData

variable {k : ℕ} (D : LetterRingData k)

/-- **The far side in the cycle paste.** Every flag of a piece has the far side for its lift. If
`t2` of the flag is on the sealing face, `t2` of its lift is a lifted flag of the opening or the
outside (`lp_t2_seamB`), or of another piece (`lp_t2_seamPP`). It is not another piece flag of
the same piece, since the quadrilaterals are simple. -/
theorem lp_farSide (i : Fin k) (y : Fin (D.P i).F) : (D.lp i).FarSide y := by
  intro hy z hz
  obtain ⟨m, hm, bb, hmb⟩ := exists_letterFaceFlag (D.hP i).1 hy
  have hy' : y = (D.P i).t2 (letterFaceFlag (D.P i).toMap (D.g i) m bb) := by
    rw [hmb, (D.hP i).1.t2_t2]
  have hmB : m < D.B.faceLength (D.q i) := by rw [← D.faceLength_g]; exact hm
  rw [hy']
  by_cases hg : D.glued k (D.B.t2 (letterFaceFlag D.B.toMap (D.q i) m bb))
  · -- The skeleton behind is the quadrilateral of another piece.
    obtain ⟨i', _, hqi'⟩ := hg
    obtain ⟨m', hm', bb', hmb'⟩ := exists_letterFaceFlag D.hB.1 hqi'
    have hii : i ≠ i' := by
      rintro rfl
      exact letterSimple_t2_faceFlag (D.q_simple i) m bb hqi'
    rw [D.lp_t2_seamPP i i' hmB bb hm' bb' hmb'.symm]
    have hy2 : ¬ (D.P i').SameFace (D.g i')
        ((D.P i').t2 (letterFaceFlag (D.P i').toMap (D.g i') m' bb')) :=
      letterSimple_t2_faceFlag (D.hg_simple i') m' bb'
    rw [(D.lp i').t0 _ hy2]
    refine ⟨fun h => D.lp_ne_lp hii hz hy2 (h ▸ D.fin.A.sameFace_refl _),
      fun h => D.lp_ne_lp hii hz ((D.lp i').U_t0 _ hy2) (h ▸ D.fin.A.sameFace_refl _)⟩
  · -- The skeleton behind is the opening or the outside.
    rw [D.lp_t2_seamB i hmB bb hg, D.fin.liftB.t0 _ hg]
    refine ⟨fun h => D.lp_not_sameFace_liftB hg i hz (h ▸ D.fin.A.sameFace_refl _),
      fun h => D.lp_not_sameFace_liftB (D.fin.liftB.U_t0 _ hg) i hz
        (h ▸ D.fin.A.sameFace_refl _)⟩

/-! ## Two lifts: into a piece, then into the child sphere -/

variable {Ms : Fin k → NodeMap} {Us : (i : Fin k) → Fin (Ms i).F → Prop}
  (e : (i : Fin k) → LetterLift (Ms i) (D.P i) (Us i))

/-- The lift of a source sphere into the child sphere, through piece `i`. -/
noncomputable abbrev lpc (i : Fin k) :
    LetterLift (Ms i) D.fin.A (fun a => Us i a ∨ (D.P i).SameFace (D.g i) ((e i).f a)) :=
  (e i).comp (D.lp i)

/-- The far side holds for the lift through piece `i`, when `t2` across the cut lands on the
sealing face. -/
theorem lpc_farSide
    (hbd : ∀ i x, ¬ Us i x → Us i ((Ms i).t2 x) →
      (D.P i).SameFace (D.g i) ((D.P i).t2 ((e i).f x)))
    (i : Fin k) (x : Fin (Ms i).F)
    (hx : ¬ (Us i x ∨ (D.P i).SameFace (D.g i) ((e i).f x))) :
    (D.lpc e i).FarSide x :=
  (e i).comp_farSide (D.lp i) (D.lp_farSide i) (hbd i) (fun h => hx (Or.inl h))

/-- Lifted flags of different pieces lie in different faces. -/
theorem lpc_disjF (i i' : Fin k) (hii : i ≠ i') (x : Fin (Ms i).F) (y : Fin (Ms i').F)
    (hx : ¬ (Us i x ∨ (D.P i).SameFace (D.g i) ((e i).f x)))
    (hy : ¬ (Us i' y ∨ (D.P i').SameFace (D.g i') ((e i').f y))) :
    ¬ D.fin.A.SameFace ((D.lpc e i).f x) ((D.lpc e i').f y) :=
  D.lp_ne_lp hii (fun h => hx (Or.inr h)) (fun h => hy (Or.inr h))

/-- No lifted flag lies in the opening. -/
theorem lpc_open (i : Fin k) (x : Fin (Ms i).F)
    (hx : ¬ (Us i x ∨ (D.P i).SameFace (D.g i) ((e i).f x))) :
    ¬ D.fin.A.SameFace ((D.lpc e i).f x) D.fo :=
  fun h => D.lp_ne_fo i (fun h' => hx (Or.inr h')) (D.fin.A.sameFace_symm h)

end LetterRingData

end

end MinorDecomp
