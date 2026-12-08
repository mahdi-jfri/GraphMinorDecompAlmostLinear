module

public import MinorDecomp.Nest.Lemma107LetterRingCells
public import MinorDecomp.Nest.Lemma107LetterLevelSep
import MinorDecomp.Wram.FastArithHook

/-!
# Sides of a trace in the child sphere, read from a source

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph
Minor Decomposition in Almost-Linear Time* (version of November 27, 2026) reads the closed inside of
a level cycle `D` from the side of its trace `Γ` that holds the opening. For a letter the child
sphere is pasted from pieces of a few source spheres, so we need a way to see that a flag of a
source lands on the outside of `Γ`.

The tool here is `letterLift_chain`. Take a source with a cycle `Γ'` and a class `O` of its flags
on one side of `Γ'`, whose labels miss `D`. A kept flag of `O` that is next to a flag of `O` that
is not kept lies on the cut. Suppose such flags land on the outside of `Γ`. If `O` holds a flag
that is not kept, then every kept flag of `O` lands on the outside of `Γ`. The reason: a walk in
`O` from a kept flag to a flag that is not kept leaves the kept flags somewhere, and up to that
point it lifts to a walk in the child sphere that does not cross `Γ`.

The flags on the cut land next to the outside face when their label is a node of the outer edge of
their piece (`LetterChordRing.cross_ft`).
-/

namespace MinorDecomp

@[expose] public section

/-- A flag whose label is off a set `D` is off every cycle whose flags have both ends labeled in
`D`. -/
theorem letter_not_onCycle {M : NodeMap} (hM : M.IsValid) {Γ : List (Fin M.F)} {D : Set ℕ}
    (hΓ : ∀ c ∈ Γ, (∃ v ∈ D, M.lab c = some v) ∧ ∃ v ∈ D, M.lab (M.t0 c) = some v)
    {y : Fin M.F} (hy : ∀ v, M.lab y = some v → v ∉ D) : ¬ M.OnCycle Γ y := by
  rintro ⟨c, hc, hse⟩
  obtain ⟨⟨v1, hv1, hl1⟩, ⟨v2, hv2, hl2⟩⟩ := hΓ c hc
  rcases (M.toMap.sameEdge_iff hM.1).mp hse with h | h | h | h
  · exact hy v1 (h ▸ hl1) hv1
  · exact hy v2 (h ▸ hl2) hv2
  · exact hy v1 (h ▸ (hM.2.1 c).2.trans hl1) hv1
  · have hl : M.lab (M.t0 (M.t2 c)) = some v2 := by rw [hM.1.t0_t2, (hM.2.1 _).2]; exact hl2
    exact hy v2 (h ▸ hl) hv2

/-- **Walking in a class of a source.** Let `e` lift the flags `K` of `M` into `A`, where `K` is
closed under `t0` and `t1`. Let `Γ` be a cycle of `A` whose flags have both ends labeled in `D`,
and `O` the class of `o` on one side of a list `Γ'` of `M`, with labels off `D`. Suppose every
flag of `K` in `O` whose `t2` is not in `K` lifts to the side of `ft`. If `O` holds a flag outside
`K`, then every flag of `K` in `O` lifts to the side of `ft`.

The proof walks in `O`. A step inside `K` lifts to a step in `A` that does not cross `Γ`, since
the labels are off `D`. A step out of `K` starts at a flag on the side of `ft`. -/
theorem letterLift_chain {M A : NodeMap} (hM : M.IsValid) (hA : A.IsValid)
    {U : Fin M.F → Prop} (e : LetterLift M A U) (K : Fin M.F → Prop) (hK : ∀ x, K x → ¬ U x)
    (hK0 : ∀ x, K (M.t0 x) ↔ K x) (hK1 : ∀ x, K (M.t1 x) ↔ K x)
    {Γ : List (Fin A.F)} {D : Set ℕ}
    (hΓ : ∀ c ∈ Γ, (∃ v ∈ D, A.lab c = some v) ∧ ∃ v ∈ D, A.lab (A.t0 c) = some v)
    (ft : Fin A.F) {Γ' : List (Fin M.F)} {o : Fin M.F}
    (hlab : ∀ z, M.SameFaceSide Γ' z o → ∀ v, M.lab z = some v → v ∉ D)
    (hcross : ∀ x, M.SameFaceSide Γ' x o → K x → ¬ K (M.t2 x) →
      A.SameFaceSide Γ (e.f x) ft)
    {z₀ : Fin M.F} (hz₀ : M.SameFaceSide Γ' z₀ o) (hz₀K : ¬ K z₀)
    {w : Fin M.F} (hw : M.SameFaceSide Γ' w o) (hwK : K w) :
    A.SameFaceSide Γ (e.f w) ft := by
  let Q : Fin M.F → Prop := fun a => K a → A.SameFaceSide Γ (e.f a) ft
  -- A lifted flag of `O` is off `Γ`.
  have hoff : ∀ x, M.SameFaceSide Γ' x o → K x → ¬ A.OnCycle Γ (e.f x) := by
    intro x hx hKx
    refine letter_not_onCycle hA hΓ fun v hv => hlab x hx v ?_
    rw [← e.lab x (hK x hKx)]
    exact hv
  have key : ∀ a b, M.SameFaceSide Γ' a b → M.SameFaceSide Γ' a o → (Q a ↔ Q b) := by
    intro a b hab
    induction hab with
    | refl => intro _; exact Iff.rfl
    | symm x y hxy ih =>
      intro hy
      exact (ih (Relation.EqvGen.trans _ _ _ hxy hy)).symm
    | trans x y z hxy _ ih1 ih2 =>
      intro hx
      exact (ih1 hx).trans (ih2 (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hxy) hx))
    | rel x y hxy =>
      intro hx
      rcases hxy with (rfl | rfl) | ⟨rfl, hxC⟩
      · -- A step by `t0` stays in `K` or out of it, and lifts to a step by `t0`.
        constructor
        · intro hQ hK0x
          have hKx := (hK0 x).mp hK0x
          rw [← e.t0 x (hK x hKx)]
          exact Relation.EqvGen.trans _ _ _
            (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl)))) (hQ hKx)
        · intro hQ hKx
          have h0 := hQ ((hK0 x).mpr hKx)
          rw [← e.t0 x (hK x hKx)] at h0
          exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))) h0
      · -- A step by `t1`, in the same way.
        constructor
        · intro hQ hK1x
          have hKx := (hK1 x).mp hK1x
          rw [← e.t1 x (hK x hKx)]
          exact Relation.EqvGen.trans _ _ _
            (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl (Or.inr rfl)))) (hQ hKx)
        · intro hQ hKx
          have h1 := hQ ((hK1 x).mpr hKx)
          rw [← e.t1 x (hK x hKx)] at h1
          exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inl (Or.inr rfl))) h1
      · -- A step by `t2` off `Γ'`.
        have hx2 : M.SameFaceSide Γ' (M.t2 x) o :=
          Relation.EqvGen.trans _ _ _
            (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hxC⟩))) hx
        by_cases hKx : K x <;> by_cases hKx2 : K (M.t2 x)
        · -- Both are in `K`: the step lifts to a step by `t2` off `Γ`.
          have hstep : A.SameFaceSide Γ (e.f x) (e.f (M.t2 x)) := by
            rw [← e.t2 x (hK x hKx) (hK _ hKx2)]
            exact Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hoff x hx hKx⟩)
          exact ⟨fun hQ h => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hstep)
            (hQ hKx), fun hQ _ => Relation.EqvGen.trans _ _ _ hstep (hQ hKx2)⟩
        · exact ⟨fun _ h => (hKx2 h).elim, fun _ _ => hcross x hx hKx hKx2⟩
        · refine ⟨fun _ _ => hcross _ hx2 hKx2 ?_, fun _ h => (hKx h).elim⟩
          rw [hM.1.t2_t2]
          exact hKx
        · exact ⟨fun _ h => (hKx2 h).elim, fun _ h => (hKx h).elim⟩
  exact (key w z₀ (Relation.EqvGen.trans _ _ _ hw (Relation.EqvGen.symm _ _ hz₀)) hw).mpr
    (fun h => (hz₀K h).elim) hwK

/-- Two faces with the same labels have the same labels at the same flags. -/
theorem letterFaceFlag_lab {M M' : NodeMap} (hM : M.IsValid) (hM' : M'.IsValid)
    {x : Fin M.F} {x' : Fin M'.F} {Ω : List ℕ} (h : M.faceLabs x = Ω.map some)
    (h' : M'.faceLabs x' = Ω.map some) (m : ℕ) (bb : Bool) :
    M.lab (letterFaceFlag M.toMap x m bb) = M'.lab (letterFaceFlag M'.toMap x' m bb) := by
  cases bb
  · exact (letterLab_faceStep hM h m).trans (letterLab_faceStep hM' h' m).symm
  · exact (letterLab_t0_faceStep hM h m).trans (letterLab_t0_faceStep hM' h' m).symm

namespace LetterChord

variable {M : NodeMap} {f : Fin M.F} {Ω : List ℕ} (ch : LetterChord M f Ω)

/-- **A flag on the cut.** A kept flag whose `t2` is not kept is on the cut. Otherwise the step
across its edge would keep the side. So its label is a label of the cut (`lab_mem`). -/
theorem lab_of_cut {x : Fin M.F} (hx : onChosenSide M.toMap ch.C ch.side x)
    (hx2 : ¬ onChosenSide M.toMap ch.C ch.side (M.t2 x)) : ∃ u ∈ ch.ν, M.lab x = some u := by
  have hon : M.OnCycle ch.C x := by
    by_contra hoff
    exact hx2 (Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hoff⟩))) hx)
  obtain ⟨c, hc, hse⟩ := hon
  obtain ⟨⟨v1, hv1, hl1⟩, ⟨v2, hv2, hl2⟩⟩ := ch.lab_mem c hc
  rcases (M.toMap.sameEdge_iff ch.hM.1).mp hse with h | h | h | h
  · exact ⟨v1, hv1, h ▸ hl1⟩
  · exact ⟨v2, hv2, h ▸ hl2⟩
  · exact ⟨v1, hv1, h ▸ (ch.hM.2.1 c).2.trans hl1⟩
  · have hl : M.lab (M.t0 (M.t2 c)) = some v2 := by rw [ch.hM.1.t0_t2, (ch.hM.2.1 _).2]; exact hl2
    exact ⟨v2, hv2, h ▸ hl⟩

/-- A flag of the piece off the sealing face is the lift of a kept flag: the flag it comes from
(`Map.splitSide_bdryFace_iff`, `Map.splitIn_splitOut`). -/
theorem lift_surj {b : Fin ch.piece.F} (hb : ¬ ch.piece.SameFace ch.bdry b) :
    ∃ w, onChosenSide M.toMap ch.C ch.side w ∧ ch.lift.f w = b := by
  have hw : onChosenSide M.toMap ch.C ch.side
      (M.toMap.splitOut ch.hM.1 ch.hχ ch.C ch.isCycle ch.side b) := by
    by_contra h
    exact hb ((Map.splitSide_bdryFace_iff ch.hM.1 ch.hχ ch.isCycle _).mpr h)
  exact ⟨_, hw, (letterSplitLift_f ch.hM ch.hχ ch.isCycle ch.side hw).trans
    (Map.splitIn_splitOut ch.hM.1 ch.hχ ch.isCycle b)⟩

end LetterChord

namespace LetterChordRing

variable {k : ℕ} (X : LetterChordRing k)

/-- **Across the cut, next to the outside.** Let the skeleton have the labels `L`, with the
opening labeled by corners `a j` and nodes of `inI j`. Take a kept flag `x` of source `i` whose
`t2` is not kept, labeled by a node of `inO i`, the outer edge of piece `i`. Then `t2` of its lift
is in the outside face.

Across the cut, `t2` of the lift is `t2` of a flag `q` of the quadrilateral of piece `i`, lifted
(`piece_t2_seal`, `lp_t2_seamB`). The flag `t2 q` has the label of `x`. It is not in the opening,
whose labels are not on the outside, and not in a quadrilateral, since the label is in `inO i`
only. So it is in the outside face. -/
theorem cross_ft (L : LetterRingLabels k) (hL : L.all.Nodup)
    (hq : ∀ i, X.B.faceLabs (X.toRing.q i) = (L.quad i).map some)
    {foL : List ℕ} (hfo : X.B.faceLabs (X.fs 0) = foL.map some)
    (hfo_mem : ∀ u ∈ foL, ∃ j, u = L.a j ∨ u ∈ L.inI j)
    (i : Fin k) {x : Fin (X.Ms i).F}
    (hx : onChosenSide (X.Ms i).toMap (X.ch i).C (X.ch i).side x)
    (hx2 : ¬ onChosenSide (X.Ms i).toMap (X.ch i).C (X.ch i).side ((X.Ms i).t2 x))
    {u : ℕ} (hu : (X.Ms i).lab x = some u) (huO : u ∈ L.inO i) :
    X.toRing.fin.A.SameFace X.toRing.ft (X.toRing.fin.A.t2 ((X.lift i).f x)) := by
  let D := X.toRing
  have hP : ∀ j, (D.P j).IsValid := D.hP
  -- `t2` of the piece flag is on the sealing face.
  have hb : (D.P i).SameFace (D.g i) ((D.P i).t2 ((X.ch i).lift.f x)) :=
    (X.hg_bdry i).trans ((X.ch i).lift_t2_bdry hx hx2)
  obtain ⟨m, hm, bb, hmb⟩ := D.piece_t2_seal i hb
  let qf := letterFaceFlag D.B.toMap (D.q i) m bb
  -- The label of the flag `qf` of the quadrilateral is `u`.
  have hlab_b : (D.P i).lab ((X.ch i).lift.f x) = some u :=
    ((X.ch i).lift.lab x (not_not.mpr hx)).trans hu
  have hg : (D.P i).faceLabs (D.g i) = (L.quad i).map some := (D.hg_labs i).trans (hq i)
  have hlab_q : D.B.lab qf = some u := by
    have h1 := letterFaceFlag_lab (hP i) D.hB hg (hq i) m bb
    rw [← h1, ← ((hP i).2.1 _).2, ← hmb]
    exact hlab_b
  have hlab_q2 : D.B.lab (D.B.t2 qf) = some u := ((D.hB.2.1 _).2).trans hlab_q
  have hIsOut : L.IsOut u := ⟨i, Or.inr huO⟩
  -- The flag `t2 qf` is in the outside face.
  have hT : D.B.SameFace (D.fs 1) (D.B.t2 qf) := by
    rcases D.B_face_cases (D.B.t2 qf) with h0 | h1 | ⟨i', hi'⟩
    · exfalso
      have hmem := letterMem_faceLabs D.hB h0 hlab_q2
      rw [show D.B.faceLabs (D.fs 0) = foL.map some from hfo] at hmem
      obtain ⟨u', hu', he⟩ := List.mem_map.mp hmem
      obtain rfl := Option.some.inj he
      obtain ⟨j, hj | hj⟩ := hfo_mem _ hu'
      · exact L.a_not_out hL j (hj ▸ hIsOut)
      · exact L.inI_not_out hL hj hIsOut
    · exact h1
    · exfalso
      have hii : i' ≠ i := by
        rintro rfl
        exact letterSimple_t2_faceFlag (D.q_simple i') m bb hi'
      have hmem : u ∈ L.quad i' := D.mem_quad_of hq (letterMem_faceLabs D.hB hi' hlab_q2)
      obtain ⟨_, _, _, _, hO, _, hIO, _, hOR, _, _⟩ := L.blocks hL
      rcases LetterRingLabels.mem_quad.mp hmem with h | h | h | h | h | h | h | h
      · exact (hO i' i u huO).1 h.symm
      · exact hIO i' i u h huO
      · exact (hO _ i u huO).1 h.symm
      · exact hOR i _ u huO h
      · exact (hO _ i u huO).2 h.symm
      · exact hii (L.inO_inj hL h huO)
      · exact (hO i' i u huO).2 h.symm
      · exact hOR i _ u huO h
  have hng : ¬ D.glued k (D.B.t2 qf) := (D.not_glued_k_iff _).mpr (Or.inr hT)
  have hseam := D.lp_t2_seamB i hm bb hng
  change D.fin.A.SameFace D.ft (D.fin.A.t2 ((D.lp i).f ((X.ch i).lift.f x)))
  rw [hmb, hseam]
  exact (D.fin.liftB.sameFace_iff D.hB.1 D.fin.valid.1 D.not_glued_fs1 hng).mpr hT

/-- **A flag on the cut next to the outside is on the side of the outside**, for a cycle `Γ` of
the child sphere whose flags have both ends labeled in `D`, when the label of the flag is off
`D` (`cross_ft`). -/
theorem cross_sfs (L : LetterRingLabels k) (hL : L.all.Nodup)
    (hq : ∀ i, X.B.faceLabs (X.toRing.q i) = (L.quad i).map some)
    {foL : List ℕ} (hfo : X.B.faceLabs (X.fs 0) = foL.map some)
    (hfo_mem : ∀ u ∈ foL, ∃ j, u = L.a j ∨ u ∈ L.inI j)
    {Γ : List (Fin X.toRing.fin.A.F)} {D : Set ℕ}
    (hΓ : ∀ c ∈ Γ, (∃ v ∈ D, X.toRing.fin.A.lab c = some v) ∧
      ∃ v ∈ D, X.toRing.fin.A.lab (X.toRing.fin.A.t0 c) = some v)
    (i : Fin k) {x : Fin (X.Ms i).F}
    (hx : onChosenSide (X.Ms i).toMap (X.ch i).C (X.ch i).side x)
    (hx2 : ¬ onChosenSide (X.Ms i).toMap (X.ch i).C (X.ch i).side ((X.Ms i).t2 x))
    {u : ℕ} (hu : (X.Ms i).lab x = some u) (huO : u ∈ L.inO i) (huD : u ∉ D) :
    X.toRing.fin.A.SameFaceSide Γ ((X.lift i).f x) X.toRing.ft := by
  have hlab : X.toRing.fin.A.lab ((X.lift i).f x) = some u :=
    ((X.lift i).lab x (X.kept_ok i hx)).trans hu
  have hoff : ¬ X.toRing.fin.A.OnCycle Γ ((X.lift i).f x) :=
    letter_not_onCycle X.toRing.fin.valid hΓ fun v hv => by
      rw [hlab] at hv
      exact Option.some.inj hv ▸ huD
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hoff⟩))
    (Relation.EqvGen.symm _ _ (LetterChord.sameFaceSide_of_sameFace
      (cross_ft X L hL hq hfo hfo_mem i hx hx2 hu huO)))

/-- **Walking in a class of a source of the child sphere** (`letterLift_chain` for the lift of
source `i`). -/
theorem chain_ft (i : Fin k) {Γ : List (Fin X.toRing.fin.A.F)} {D : Set ℕ}
    (hΓ : ∀ c ∈ Γ, (∃ v ∈ D, X.toRing.fin.A.lab c = some v) ∧
      ∃ v ∈ D, X.toRing.fin.A.lab (X.toRing.fin.A.t0 c) = some v)
    {Γ' : List (Fin (X.Ms i).F)} {o : Fin (X.Ms i).F}
    (hlab : ∀ z, (X.Ms i).SameFaceSide Γ' z o → ∀ v, (X.Ms i).lab z = some v → v ∉ D)
    (hcross : ∀ x, (X.Ms i).SameFaceSide Γ' x o →
      onChosenSide (X.Ms i).toMap (X.ch i).C (X.ch i).side x →
      ¬ onChosenSide (X.Ms i).toMap (X.ch i).C (X.ch i).side ((X.Ms i).t2 x) →
      X.toRing.fin.A.SameFaceSide Γ ((X.lift i).f x) X.toRing.ft)
    {z₀ : Fin (X.Ms i).F} (hz₀ : (X.Ms i).SameFaceSide Γ' z₀ o)
    (hz₀K : ¬ onChosenSide (X.Ms i).toMap (X.ch i).C (X.ch i).side z₀)
    {w : Fin (X.Ms i).F} (hw : (X.Ms i).SameFaceSide Γ' w o)
    (hwK : onChosenSide (X.Ms i).toMap (X.ch i).C (X.ch i).side w) :
    X.toRing.fin.A.SameFaceSide Γ ((X.lift i).f w) X.toRing.ft :=
  letterLift_chain (X.ch i).hM X.toRing.fin.valid (X.lift i)
    (fun x => onChosenSide (X.Ms i).toMap (X.ch i).C (X.ch i).side x)
    (fun _ hx => X.kept_ok i hx) (fun _ => letterOnChosenSide_t0)
    (fun _ => letterOnChosenSide_t1) hΓ X.toRing.ft hlab hcross hz₀ hz₀K hw hwK

/-- **Every flag of the child sphere** is in the opening, in the outside, or the lift of a kept
flag of a source (`fin_cover`, `LetterChord.lift_surj`). -/
theorem fin_cover' (z : Fin X.toRing.fin.A.F) :
    X.toRing.fin.A.SameFace X.toRing.fo z ∨ X.toRing.fin.A.SameFace X.toRing.ft z ∨
      ∃ i w, onChosenSide (X.Ms i).toMap (X.ch i).C (X.ch i).side w ∧ (X.lift i).f w = z := by
  rcases X.toRing.fin_cover z with h | h | ⟨i, b, hb, rfl⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · obtain ⟨w, hw, hwb⟩ := (X.ch i).lift_surj (fun h => hb ((X.hg_bdry i).trans h))
    refine Or.inr (Or.inr ⟨i, w, hw, ?_⟩)
    change (X.toRing.lp i).f ((X.ch i).lift.f w) = _
    rw [hwb]

/-- **A side of a source next to the outside.** Let `Γ` be a cycle of the child sphere whose
flags have both ends labeled in `D`. In source `i`, let the labels of the side of `o` of a list
`Γ'` be in a set `Out` that misses `D`. Suppose a label of the cut of piece `i` in `Out` is a node
of the outer edge `inO i`, and `o` is not kept. Then every kept flag on the side of `o` lifts to
the side of the outside face of `Γ`.

This is `chain_ft`. A kept flag on the side of `o` whose `t2` is not kept is on the cut
(`LetterChord.lab_of_cut`), so it lands next to the outside (`cross_sfs`). -/
theorem side_piece (L : LetterRingLabels k) (hL : L.all.Nodup)
    (hq : ∀ i, X.B.faceLabs (X.toRing.q i) = (L.quad i).map some)
    {foL : List ℕ} (hfo : X.B.faceLabs (X.fs 0) = foL.map some)
    (hfo_mem : ∀ u ∈ foL, ∃ j, u = L.a j ∨ u ∈ L.inI j)
    {Γ : List (Fin X.toRing.fin.A.F)} {D : Set ℕ}
    (hΓ : ∀ c ∈ Γ, (∃ v ∈ D, X.toRing.fin.A.lab c = some v) ∧
      ∃ v ∈ D, X.toRing.fin.A.lab (X.toRing.fin.A.t0 c) = some v)
    (i : Fin k) {Γ' : List (Fin (X.Ms i).F)} {o : Fin (X.Ms i).F} {Out : Set ℕ}
    (hO : ∀ z, (X.Ms i).SameFaceSide Γ' z o → ∀ v, (X.Ms i).lab z = some v → v ∈ Out)
    (hDO : ∀ v ∈ D, v ∉ Out) (hν : ∀ u ∈ (X.ch i).ν, u ∈ Out → u ∈ L.inO i)
    (hfar : ¬ onChosenSide (X.Ms i).toMap (X.ch i).C (X.ch i).side o)
    {w : Fin (X.Ms i).F} (hw : (X.Ms i).SameFaceSide Γ' w o)
    (hwK : onChosenSide (X.Ms i).toMap (X.ch i).C (X.ch i).side w) :
    X.toRing.fin.A.SameFaceSide Γ ((X.lift i).f w) X.toRing.ft := by
  refine X.chain_ft i hΓ (fun z hz v hv hvD => hDO v hvD (hO z hz v hv)) ?_
    (Relation.EqvGen.refl _) hfar hw hwK
  intro x hx hK hK2
  obtain ⟨u, huν, hu⟩ := (X.ch i).lab_of_cut hK hK2
  have huO := hO x hx u hu
  exact X.cross_sfs L hL hq hfo hfo_mem hΓ i hK hK2 hu (hν u huν huO)
    (fun huD => hDO u huD huO)

end LetterChordRing

end

end MinorDecomp
