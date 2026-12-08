module

public import MinorDecomp.Nest.Lemma107LetterRingColor
public import MinorDecomp.Nest.SplitCellRef
import all MinorDecomp.Nest.CycleSplit
import MinorDecomp.Wram.FastArithHook

/-!
# Pieces cut from a sphere (Lemma 10.7 for one letter)

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026), for a crosscap or a handle,
reads the closed inside of `D_{3n+2}` as a cycle of pieces around the opening. Each piece is one
side of a cycle in a sphere (the refined annulus, or a refined rectangle). We cut it off with
`NodeMap.splitSide`, and we follow its flags, edges and cells into the child sphere with lifts
(`LetterLift`).

* `letterSplitLift`: the flags on the kept side of a cut lift into the piece.
* `LetterLift.sameEdge_iff`: a lift keeps edges (with `LetterLift.FarSide` at a seam).
* `LetterLift.cellRef`: a lift carries the refinement of a cell.
* `letterPiece_face`: the sealing face of the piece, read from any of its corners.
-/

namespace MinorDecomp

@[expose] public section

/-- The `then` branch of a `dite` whose condition holds. -/
theorem letter_dite_pos {α : Sort*} {c : Prop} {_ : Decidable c} {t : c → α} {e : ¬ c → α}
    (h : c) : dite c t e = t h := by
  simp [h]

/-! ## The lift into a piece -/

theorem letterOnChosenSide_t0 {M : Map} {C : List (Fin M.F)} {side z : Fin M.F} :
    onChosenSide M C side (M.t0 z) ↔ onChosenSide M C side z :=
  onChosenSide_t0

theorem letterOnChosenSide_t1 {M : Map} {C : List (Fin M.F)} {side z : Fin M.F} :
    onChosenSide M C side (M.t1 z) ↔ onChosenSide M C side z :=
  onChosenSide_t1

section SplitLift

variable {M : NodeMap} (hM : M.IsValid) (hχ : M.eulerChar = 2) {C : List (Fin M.F)}
  (hC : M.IsCycle C) (side : Fin M.F)

/-- A flag on the kept side of the cut, as a flag of the piece (other flags go to the sealing
face, and do not matter). -/
noncomputable def letterSplitIn (a : Fin M.F) : Fin (M.splitSide hM hχ C hC side).F :=
  open Classical in
  if h : onChosenSide M.toMap C side a then M.toMap.splitIn hM.1 hχ C hC side a (Or.inl h)
  else M.toMap.splitBdryFlag hM.1 hχ C hC side

theorem letterSplitIn_eq {a : Fin M.F} (h : onChosenSide M.toMap C side a) :
    letterSplitIn hM hχ hC side a = M.toMap.splitIn hM.1 hχ C hC side a (Or.inl h) :=
  letter_dite_pos h

theorem letterSplitIn_out {a : Fin M.F} (h : onChosenSide M.toMap C side a) :
    M.toMap.splitOut hM.1 hχ C hC side (letterSplitIn hM hχ hC side a) = a := by
  rw [letterSplitIn_eq hM hχ hC side h, Map.splitOut_splitIn]

/-- **The lift into a piece.** The flags on the kept side of the cut lift into the piece: the
lift keeps labels and commutes with `t0`, `t1` and `t2` (`Map.splitSide_t0_out`,
`Map.splitSide_t1_inSide`, `Map.splitSide_t2_out`). -/
noncomputable def letterSplitLift :
    LetterLift M (M.splitSide hM hχ C hC side) (fun a => ¬ onChosenSide M.toMap C side a) where
  f := letterSplitIn hM hχ hC side
  U_t0 := fun _ ha h => ha (fun hs => h (letterOnChosenSide_t0.mpr hs))
  U_t1 := fun _ ha h => ha (fun hs => h (letterOnChosenSide_t1.mpr hs))
  inj := fun a b ha hb h => by
    have h' := congrArg (M.toMap.splitOut hM.1 hχ C hC side) h
    rwa [letterSplitIn_out hM hχ hC side (not_not.mp ha),
      letterSplitIn_out hM hχ hC side (not_not.mp hb)] at h'
  lab := fun a ha => by
    change M.lab (M.toMap.splitOut hM.1 hχ C hC side (letterSplitIn hM hχ hC side a)) = M.lab a
    rw [letterSplitIn_out hM hχ hC side (not_not.mp ha)]
  t0 := fun a ha => by
    have ha' := not_not.mp ha
    apply Map.splitOut_injective hM.1 hχ hC
    have h0 : M.toMap.splitOut hM.1 hχ C hC side
        ((M.splitSide hM hχ C hC side).t0 (letterSplitIn hM hχ hC side a)) =
        M.t0 (M.toMap.splitOut hM.1 hχ C hC side (letterSplitIn hM hχ hC side a)) :=
      Map.splitSide_t0_out hM.1 hχ hC _
    rw [h0, letterSplitIn_out hM hχ hC side ha',
      letterSplitIn_out hM hχ hC side (letterOnChosenSide_t0.mpr ha')]
  t1 := fun a ha => by
    have ha' := not_not.mp ha
    apply Map.splitOut_injective hM.1 hχ hC
    have h1 : M.toMap.splitOut hM.1 hχ C hC side
        ((M.splitSide hM hχ C hC side).t1 (letterSplitIn hM hχ hC side a)) =
        M.t1 (M.toMap.splitOut hM.1 hχ C hC side (letterSplitIn hM hχ hC side a)) :=
      Map.splitSide_t1_inSide hM.1 hχ hC _
        (by rw [letterSplitIn_out hM hχ hC side ha']; exact ha')
    rw [h1, letterSplitIn_out hM hχ hC side ha',
      letterSplitIn_out hM hχ hC side (letterOnChosenSide_t1.mpr ha')]
  t2 := fun a ha ha2 => by
    apply Map.splitOut_injective hM.1 hχ hC
    have h2 : M.toMap.splitOut hM.1 hχ C hC side
        ((M.splitSide hM hχ C hC side).t2 (letterSplitIn hM hχ hC side a)) =
        M.t2 (M.toMap.splitOut hM.1 hχ C hC side (letterSplitIn hM hχ hC side a)) :=
      Map.splitSide_t2_out hM.1 hχ hC _
    rw [h2, letterSplitIn_out hM hχ hC side (not_not.mp ha),
      letterSplitIn_out hM hχ hC side (not_not.mp ha2)]

theorem letterSplitLift_f {a : Fin M.F} (h : onChosenSide M.toMap C side a) :
    (letterSplitLift hM hχ hC side).f a = M.toMap.splitIn hM.1 hχ C hC side a (Or.inl h) :=
  letterSplitIn_eq hM hχ hC side h

/-- A lifted flag is not on the sealing face of the piece. -/
theorem letterSplitLift_not_bdry {a : Fin M.F} (h : onChosenSide M.toMap C side a) :
    ¬ (M.splitSide hM hχ C hC side).SameFace (M.toMap.splitBdryFlag hM.1 hχ C hC side)
      ((letterSplitLift hM hχ hC side).f a) := by
  intro hsf
  have := (Map.splitSide_bdryFace_iff hM.1 hχ hC _).mp hsf
  rw [letterSplitLift_f hM hχ hC side h, Map.splitOut_splitIn] at this
  exact this h

end SplitLift

/-! ## Edges and cells through a lift -/

namespace LetterLift

variable {M A : NodeMap} {U : Fin M.F → Prop}

/-- The far side of the edge of `x` is not lifted: `t2 x` is in `U`, and neither `t2` nor
`t0 ∘ t2` of the lift of `x` is the lift of a flag outside `U`. In a paste, this holds at the
seam, where `t2` crosses into another piece. -/
def FarSide (e : LetterLift M A U) (x : Fin M.F) : Prop :=
  U (M.t2 x) → ∀ z, ¬ U z → e.f z ≠ A.t2 (e.f x) ∧ e.f z ≠ A.t0 (A.t2 (e.f x))

theorem farSide_of_not_U (e : LetterLift M A U) {x : Fin M.F} (h : ¬ U (M.t2 x)) :
    e.FarSide x :=
  fun hU => absurd hU h

/-- A lift keeps edges: for `x` and `y` outside `U`, the lifts of `x` and `y` are on one edge
exactly when `x` and `y` are. When `t2 x` is in `U`, this needs the far side of `x`. -/
theorem sameEdge_iff (e : LetterLift M A U) (hM : M.IsClosed) (hA : A.IsClosed) {x y : Fin M.F}
    (hx : ¬ U x) (hy : ¬ U y) (hfar : e.FarSide x) :
    A.SameEdge (e.f x) (e.f y) ↔ M.SameEdge x y := by
  have hx0 : ¬ U (M.t0 x) := e.U_t0 x hx
  have h0 : A.t0 (e.f x) = e.f (M.t0 x) := e.t0 x hx
  by_cases hx2 : U (M.t2 x)
  · have hx02 : U (M.t0 (M.t2 x)) := by
      by_contra h
      have := e.U_t0 _ h
      rw [hM.t0_t0] at this
      exact this hx2
    obtain ⟨hf1, hf2⟩ := hfar hx2 y hy
    rw [A.sameEdge_iff hA, M.sameEdge_iff hM, h0]
    constructor
    · rintro (h | h | h | h)
      · exact Or.inl (e.inj _ _ hy hx h)
      · exact Or.inr (Or.inl (e.inj _ _ hy hx0 h))
      · exact absurd h hf1
      · exact absurd h hf2
    · rintro (rfl | rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact absurd hx2 hy
      · exact absurd hx02 hy
  · have hx02 : ¬ U (M.t0 (M.t2 x)) := e.U_t0 _ hx2
    have h2 : A.t2 (e.f x) = e.f (M.t2 x) := e.t2 x hx hx2
    rw [A.sameEdge_iff hA, M.sameEdge_iff hM, h0, h2, e.t0 _ hx2]
    constructor
    · rintro (h | h | h | h)
      · exact Or.inl (e.inj _ _ hy hx h)
      · exact Or.inr (Or.inl (e.inj _ _ hy hx0 h))
      · exact Or.inr (Or.inr (Or.inl (e.inj _ _ hy hx2 h)))
      · exact Or.inr (Or.inr (Or.inr (e.inj _ _ hy hx02 h)))
    · rintro (rfl | rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))

/-- **A cell through a lift.** A lift carries the refinement of a cell whose two faces are outside
`U`, when the far side of each chord is not lifted (`FarSide`). -/
noncomputable def cellRef (e : LetterLift M A U) (hM : M.IsValid) (hA : A.IsValid) {c : Cell}
    (cr : CellRefinement M c) (hfA : ¬ U cr.faceA) (hfB : ¬ U cr.faceB)
    (hch : ∀ a ∈ c.ports, ∀ b ∈ c.ports, a ≠ b → e.FarSide (cr.chord a b)) :
    CellRefinement A c := by
  have hchU : ∀ a ∈ c.ports, ∀ b ∈ c.ports, a ≠ b → ¬ U (cr.chord a b) :=
    fun a ha b hb hab => e.not_U_of_sameFace hM.1 hfA (cr.chord_sameFace_faceA a ha b hb hab).symm
  exact {
    faceA := e.f cr.faceA
    faceB := e.f cr.faceB
    chord := fun a b => e.f (cr.chord a b)
    faceB_eq_of_ne_two := fun h => by rw [cr.faceB_eq_of_ne_two h]
    faceA_ne_faceB_of_two := fun h hsf =>
      cr.faceA_ne_faceB_of_two h ((e.sameFace_iff hM.1 hA.1 hfA hfB).mp hsf)
    port_in_faceA := fun p hp => by
      obtain ⟨z, hz, hlz⟩ := cr.port_in_faceA p hp
      have hzU : ¬ U z := e.not_U_of_sameFace hM.1 hfA hz.symm
      exact ⟨e.f z, (e.sameFace_iff hM.1 hA.1 hzU hfA).mpr hz, (e.lab z hzU).trans hlz⟩
    port_in_faceB := fun p hp => by
      obtain ⟨z, hz, hlz⟩ := cr.port_in_faceB p hp
      have hzU : ¬ U z := e.not_U_of_sameFace hM.1 hfB hz.symm
      exact ⟨e.f z, (e.sameFace_iff hM.1 hA.1 hzU hfB).mpr hz, (e.lab z hzU).trans hlz⟩
    chord_lab := fun a ha b hb hab => by
      have h := cr.chord_lab a ha b hb hab
      refine ⟨(e.lab _ (hchU a ha b hb hab)).trans h.1, ?_⟩
      rw [e.t0 _ (hchU a ha b hb hab), e.lab _ (e.U_t0 _ (hchU a ha b hb hab))]
      exact h.2
    chord_t0 := fun a ha b hb hab => by
      rw [e.t0 _ (hchU a ha b hb hab), cr.chord_t0 a ha b hb hab]
    chord_sameFace_faceA := fun a ha b hb hab =>
      (e.sameFace_iff hM.1 hA.1 (hchU a ha b hb hab) hfA).mpr
        (cr.chord_sameFace_faceA a ha b hb hab)
    chord_t2_faceB_of_two := fun h2 a ha b hb hab => by
      have hsf := cr.chord_t2_faceB_of_two h2 a ha b hb hab
      have ht2 : ¬ U (M.t2 (cr.chord a b)) := e.not_U_of_sameFace hM.1 hfB hsf.symm
      rw [e.t2 _ (hchU a ha b hb hab) ht2]
      exact (e.sameFace_iff hM.1 hA.1 ht2 hfB).mpr hsf
    chord_sameEdge_iff := fun a ha b hb hab a' ha' b' hb' hab' => by
      rw [e.sameEdge_iff hM.1 hA.1 (hchU a ha b hb hab) (hchU a' ha' b' hb' hab')
        (hch a ha b hb hab)]
      exact cr.chord_sameEdge_iff a ha b hb hab a' ha' b' hb' hab'
    tri_boundary := fun h3 z hz => by
      obtain ⟨z', hz'U, rfl, hsf⟩ := e.face_mem hA.1 hfA (A.sameFace_symm hz)
      obtain ⟨a, ha, b, hb, hab, hse⟩ := cr.tri_boundary h3 z' (M.sameFace_symm hsf)
      refine ⟨a, ha, b, hb, hab, ?_⟩
      exact A.sameEdge_symm ((e.sameEdge_iff hM.1 hA.1 (hchU a ha b hb hab) hz'U
        (hch a ha b hb hab)).mpr (M.sameEdge_symm hse))
    tri_t2_ne := fun h3 a ha b hb hab hsf => by
      by_cases ht2 : U (M.t2 (cr.chord a b))
      · obtain ⟨z, hzU, hz, _⟩ := e.face_mem hA.1 hfA hsf.symm
        exact (hch a ha b hb hab ht2 z hzU).1 hz
      · rw [e.t2 _ (hchU a ha b hb hab) ht2] at hsf
        exact cr.tri_t2_ne h3 a ha b hb hab
          ((e.sameFace_iff hM.1 hA.1 ht2 hfA).mp hsf) }

end LetterLift

/-! ## The sealing face of a piece -/

/-- **The sealing face of a piece.** Cut a sphere along a cycle `C` whose flags carry the
distinct labels `ν`. The piece is a valid sphere, and its sealing face, read from corner `r`, is
simple with the labels `ν` rotated by `r`. -/
theorem letterPiece_face {M : NodeMap} (hM : M.IsValid) (hχ : M.eulerChar = 2)
    {C : List (Fin M.F)} (hC : M.IsCycle C) (side : Fin M.F) {ν : List ℕ}
    (hlen : C.length = ν.length)
    (hlab : ∀ i : Fin C.length, M.lab C[i] = some (ν[i.1]'(hlen ▸ i.2))) (r : ℕ) :
    (M.splitSide hM hχ C hC side).IsValid ∧ (M.splitSide hM hχ C hC side).eulerChar = 2 ∧
    (M.splitSide hM hχ C hC side).IsSimpleFace
      ((M.splitSide hM hχ C hC side).faceStep^[r] (M.toMap.splitBdryFlag hM.1 hχ C hC side)) ∧
    (M.splitSide hM hχ C hC side).faceLabs
      ((M.splitSide hM hχ C hC side).faceStep^[r] (M.toMap.splitBdryFlag hM.1 hχ C hC side)) =
      (ν.rotate r).map some := by
  have hV := NodeMap.splitSide_isValid (side := side) hM hχ hC
  obtain ⟨hS, hL⟩ := letterSplit_bdry_faceLabs hM hχ hC side hlen hlab
  refine ⟨hV, NodeMap.splitSide_eulerChar_eq_two hM hχ hC, isSimpleFace_rotate' hV hS r, ?_⟩
  refine (faceLabs_rotate' hV _ r).trans ?_
  rw [hL, List.map_rotate]

end

end MinorDecomp
