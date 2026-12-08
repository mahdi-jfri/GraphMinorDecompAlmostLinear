module

public import MinorDecomp.Nest.Lemma107LetterOfChords
import all MinorDecomp.Nest.PlanarCyclesMixed
import MinorDecomp.Wram.FastArithHook

/-!
# Two chords of one face with disjoint cuts

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) cuts two pieces off one sphere:
two pieces off the refined annulus, and two off the refined rectangle. The cycle paste needs that
two such pieces share only labels of their cuts. Here we prove it for two chords `ch` and `ch'` of
one face `f` whose cuts have disjoint labels.

The face `f` is on the far side of each cut (`face_not_side`). The cut of `ch'` misses the cut of
`ch`, so it lies on one side of it: the side of `f`, since its arc runs along `f`
(`not_kept_of_other`). Then the kept side of `ch` lies on one side of the cut of `ch'`. That side
holds the first flag across the arc of `ch`, which is next to `f` and away from the cut of `ch'`.
So the two kept sides are disjoint (`kept_disj`). We use `cycle_flags_on_side_of_disj_m`
and `sameFaceSide_sub_of_cycle_on_side_m`.
-/

namespace MinorDecomp

@[expose] public section

namespace LetterChord

variable {M : NodeMap} {f : Fin M.F} {Ω : List ℕ} (ch : LetterChord M f Ω)

/-- A node of the piece is a label of the cut, or the label of a flag on the kept side. -/
theorem piece_node {v : ℕ} (h : ch.piece.IsNode v) :
    v ∈ ch.ν ∨ ∃ z, onChosenSide M.toMap ch.C ch.side z ∧ M.lab z = some v := by
  obtain ⟨z, hz, hlz⟩ := (NodeMap.splitSide_isNode_iff ch.hM ch.hχ ch.isCycle v).mp h
  rcases hz with hz | hz
  · exact Or.inr ⟨z, hz, hlz⟩
  · obtain ⟨u, hu, hlu⟩ := ch.lab_onCycle hz
    rw [hlz] at hlu
    exact Or.inl (Option.some.inj hlu ▸ hu)

/-- A node of the piece is a node of the source. -/
theorem node_of_piece {v : ℕ} (h : ch.piece.IsNode v) : M.IsNode v := by
  obtain ⟨z, -, hlz⟩ := (NodeMap.splitSide_isNode_iff ch.hM ch.hχ ch.isCycle v).mp h
  exact ⟨z, hlz⟩

/-- A label of the cut is a node of the source. -/
theorem src_node_of_ν {v : ℕ} (hv : v ∈ ch.ν) : M.IsNode v := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
  exact ⟨_, ch.lab_C ⟨i, ch.len_eq ▸ hi⟩⟩

/-- Every label of the cut labels a flag of the cut. -/
theorem flag_of_ν {v : ℕ} (hv : v ∈ ch.ν) : ∃ c ∈ ch.C, M.lab c = some v := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
  exact ⟨_, List.getElem_mem _, ch.lab_C ⟨i, ch.len_eq ▸ hi⟩⟩

/-- Two flags with the same label off the cut are on the same side. -/
theorem side_of_sameLab {v : ℕ} (hv : v ∉ ch.ν) {w z : Fin M.F} (hw : M.lab w = some v)
    (hz : M.lab z = some v) : M.SameFaceSide ch.C w z := by
  refine Map.sameFaceSide_of_sameVertex_not_on_cycle ch.hM.1 ch.isCycle (fun c hc hcw => ?_)
    (ch.hM.2.2 w z v hw hz)
  obtain ⟨⟨u, hu, hlu⟩, _⟩ := ch.lab_mem c hc
  rw [letterLab_eq_of_sameVertex ch.hM hcw, hw] at hlu
  exact hv (Option.some.inj hlu ▸ hu)

include ch in
/-- Each label of the face labels a flag of the face. -/
theorem face_flag {v : ℕ} (hv : v ∈ Ω) : ∃ z, M.SameFace f z ∧ M.lab z = some v := by
  refine ⟨M.faceStep^[Ω.idxOf v] f, M.toMap.sameFace_faceStep_iterate f _, ?_⟩
  have hlt := List.idxOf_lt_length_of_mem hv
  rw [letterLab_faceStep ch.hM ch.hΩ, Nat.mod_eq_of_lt hlt, List.getD_eq_getElem _ _ hlt,
    List.getElem_idxOf]

/-- **A label of the face off the cut is on the far side.** -/
theorem not_kept_of_Ω {v : ℕ} (hv : v ∈ Ω) (hvν : v ∉ ch.ν) {w : Fin M.F}
    (hw : M.lab w = some v) : ¬ onChosenSide M.toMap ch.C ch.side w := by
  obtain ⟨z, hz, hlz⟩ := ch.face_flag hv
  intro h
  exact ch.face_not_side hz (Relation.EqvGen.trans _ _ _ (ch.side_of_sameLab hvν hlz hw) h)

/-- A node of the piece that is a label of the face is a label of the cut. -/
theorem mem_ν_of_Ω {v : ℕ} (h : ch.piece.IsNode v) (hv : v ∈ Ω) : v ∈ ch.ν := by
  rcases ch.piece_node h with h | ⟨z, hz, hlz⟩
  · exact h
  · by_contra hν
    exact ch.not_kept_of_Ω hv hν hlz hz

/-- The flags of the cut of `ch'` lie on the side of `f` of the cut of `ch`. -/
theorem other_cut_side (ch' : LetterChord M f Ω) (hν : ∀ v ∈ ch'.ν, v ∉ ch.ν) :
    ∀ c ∈ ch'.C, M.SameFaceSide ch.C c f ∧ M.SameFaceSide ch.C (M.t2 c) f := by
  have h0 := ch'.arc_mem 0 ch'.steps_spec.1
  rw [Nat.add_zero] at h0
  refine cycle_flags_on_side_of_disj_m ch.hM ch'.isCycle (V' := {v | v ∈ ch'.ν})
    (V := {v | v ∈ ch.ν}) (fun c hc => ch'.lab_mem c hc) (fun c hc => ch.lab_mem c hc)
    (Set.disjoint_left.mpr fun v hv hv' => hν v hv hv') h0 ?_
  exact sameFaceSide_of_sameFace
    ((M.toMap.sameFace_faceStep_iterate f ch'.i₂).symm)

/-- **The cut of another chord is on the far side.** Let `ch'` be a chord of the same face whose
cut misses the cut of `ch`. A flag labelled by the cut of `ch'` is not on the kept side of
`ch`. -/
theorem not_kept_of_other (ch' : LetterChord M f Ω) (hν : ∀ v ∈ ch'.ν, v ∉ ch.ν) {v : ℕ}
    (hv : v ∈ ch'.ν) {w : Fin M.F} (hw : M.lab w = some v) :
    ¬ onChosenSide M.toMap ch.C ch.side w := by
  obtain ⟨c, hc, hlc⟩ := ch'.flag_of_ν hv
  have hcf := (ch.other_cut_side ch' hν c hc).1
  intro h
  have hf : onChosenSide M.toMap ch.C ch.side f :=
    Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hcf)
      (Relation.EqvGen.trans _ _ _ (ch.side_of_sameLab (hν v hv) hlc hw) h)
  exact ch.face_not_side (M.toMap.sameFace_refl f) hf

/-- **Two chords of one face with disjoint cuts have disjoint kept sides.** -/
theorem kept_disj (ch' : LetterChord M f Ω) (hν : ∀ v ∈ ch'.ν, v ∉ ch.ν) {z : Fin M.F}
    (hz : onChosenSide M.toMap ch.C ch.side z) : ¬ onChosenSide M.toMap ch'.C ch'.side z := by
  have hcs := ch.other_cut_side ch' hν
  have hsep : ¬ M.SameFaceSide ch.C ch.side f := fun h =>
    ch.face_not_side (M.toMap.sameFace_refl f) (Relation.EqvGen.symm _ _ h)
  have h1 : M.SameFaceSide ch'.C z ch.side :=
    sameFaceSide_sub_of_cycle_on_side_m ch.hM.1 (fun c hc => (hcs c hc).1)
      (fun c hc => (hcs c hc).2) hsep hz
  -- The first flag across the arc of `ch` is labelled by the end of `ch`, which is off the cut
  -- of `ch'`.
  have hlab : M.lab ch.side = some (Ω[ch.i₂]'ch.hi₂) := by
    rw [side, (ch.hM.2.1 _).2, letterLab_faceStep ch.hM ch.hΩ, Nat.mod_eq_of_lt ch.hi₂,
      List.getD_eq_getElem _ _ ch.hi₂]
  have hend : Ω[ch.i₂]'ch.hi₂ ∈ ch.ν := by
    refine List.mem_append_right _ ?_
    refine List.mem_map.mpr ⟨0, List.mem_range.mpr ch.steps_spec.1, ?_⟩
    rw [Nat.add_zero, Nat.mod_eq_of_lt ch.hi₂, List.getD_eq_getElem _ _ ch.hi₂]
  intro h2
  exact ch'.not_kept_of_Ω (List.getElem_mem _) (fun h => hν _ h hend) hlab
    (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h1) h2)

end LetterChord

end

end MinorDecomp
