module

public import MinorDecomp.Nest.Lemma107LetterArc
public import MinorDecomp.Nest.Lemma107LetterPiece
public import MinorDecomp.Nest.Lemma107LetterSide
public import MinorDecomp.Nest.Lemma107LetterRev
import MinorDecomp.Wram.FastArithHook

/-!
# Cutting a piece off a sphere along a chord of a face

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) takes the closed inside of the
cycle `D_{3n+3}`. We build it from pieces (`Nest/Lemma107LetterRing.lean`). Each piece is cut off a
sphere `M` (the refined annulus, or a refined rectangle with its cap) by a chord of one face `f`
(the hole, or the cap): a traced path `Φ` from one corner of `f` to another, closed up by the arc of
`f` from the end of `Φ` forward to its start (`letterChordCycle`).

A `LetterChord` bundles the data. The piece is the side of the cut away from `f`. This file proves
what the later steps use about it:

- it is a sphere, and its sealing face reads the labels of the cut from any corner, in either
  direction (`piece_face`, `piece_face_rev`);
- the face `f` is on the other side (`face_not_side`);
- a node of the piece off the cut has all its flags on the kept side (`node_off`);
- a path that leaves `f` at an inner corner of the arc, and then avoids the cut, lies on the kept
  side, so it lifts into the piece (`path_side`).
-/

namespace MinorDecomp

@[expose] public section

/-- A chord of the face `f` of a sphere `M`, whose labels `Ω` are distinct: a traced path `Φ`
with distinct nodes `nds`, from corner `i₁` of `f` to corner `i₂`, whose inner nodes are off `f`.
The cut has at least three edges. -/
structure LetterChord (M : NodeMap) (f : Fin M.F) (Ω : List ℕ) where
  hM : M.IsValid
  hχ : M.eulerChar = 2
  hΩ : M.faceLabs f = Ω.map some
  hΩnd : Ω.Nodup
  Φ : List (Fin M.F)
  nds : List ℕ
  i₁ : ℕ
  i₂ : ℕ
  hlen : nds.length = Φ.length + 1
  hΦ : 0 < Φ.length
  hnd : nds.Nodup
  hlab : ∀ k : Fin Φ.length, M.lab Φ[k] = some (nds[k.1]'(by omega)) ∧
    M.lab (M.t0 Φ[k]) = some (nds[k.1 + 1]'(by omega))
  hi₁ : i₁ < Ω.length
  hi₂ : i₂ < Ω.length
  hne : i₁ ≠ i₂
  hfirst : nds[0]'(by omega) = Ω[i₁]
  hlast : nds[Φ.length]'(by omega) = Ω[i₂]
  hinner : ∀ k (_ : 0 < k) (hk : k < Φ.length), nds[k]'(by omega) ∉ Ω
  h3 : 3 ≤ Φ.length + letterSteps Ω.length i₁ i₂

namespace LetterChord

variable {M : NodeMap} {f : Fin M.F} {Ω : List ℕ} (ch : LetterChord M f Ω)

/-- The number of corners of the arc of `f` on the cut. -/
def steps : ℕ := letterSteps Ω.length ch.i₁ ch.i₂

/-- The cut: the chord, then the arc of `f` from its end forward to its start. -/
def C : List (Fin M.F) := ch.Φ ++ letterArcFlags M.toMap f ch.i₂ ch.steps

/-- The labels of the cut. -/
def ν : List ℕ := ch.nds.take ch.Φ.length ++ letterArcLabs Ω ch.i₂ ch.steps

/-- The kept side: across the first edge of the arc, away from `f`. -/
def side : Fin M.F := M.t2 (M.faceStep^[ch.i₂] f)

theorem steps_spec : 0 < ch.steps ∧ ch.steps < Ω.length ∧
    (ch.i₂ + ch.steps) % Ω.length = ch.i₁ ∧ ∀ d < ch.steps, (ch.i₂ + d) % Ω.length ≠ ch.i₁ :=
  letterSteps_spec ch.hi₁ ch.hi₂ ch.hne

theorem cut_props : ∃ hCν : ch.C.length = ch.ν.length,
    M.IsCycle ch.C ∧ ch.ν.Nodup ∧
    ∀ i : Fin ch.C.length, M.lab ch.C[i] = some (ch.ν[i.1]'(hCν ▸ i.2)) :=
  letterChordCycle ch.hM ch.hΩ ch.hΩnd ch.hlen ch.hΦ ch.hnd ch.hlab ch.hi₁ ch.hi₂ ch.hne
    ch.hfirst ch.hlast ch.hinner ch.h3

theorem isCycle : M.IsCycle ch.C := by
  obtain ⟨_, h, _⟩ := ch.cut_props
  exact h

theorem len_eq : ch.C.length = ch.ν.length := by
  obtain ⟨h, _⟩ := ch.cut_props
  exact h

theorem ν_nodup : ch.ν.Nodup := by
  obtain ⟨_, _, h, _⟩ := ch.cut_props
  exact h

theorem lab_C (i : Fin ch.C.length) : M.lab ch.C[i] = some (ch.ν[i.1]'(ch.len_eq ▸ i.2)) := by
  obtain ⟨_, _, _, h⟩ := ch.cut_props
  exact h i

/-- Both ends of every edge of the cut are labelled by `ν`. -/
theorem lab_mem (c : Fin M.F) (hc : c ∈ ch.C) :
    (∃ v ∈ ch.ν, M.lab c = some v) ∧ ∃ v ∈ ch.ν, M.lab (M.t0 c) = some v := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
  have hpos : 0 < ch.C.length := ch.isCycle.1
  refine ⟨⟨_, List.getElem_mem _, ch.lab_C ⟨i, hi⟩⟩, ?_⟩
  have hsv := ch.isCycle.2.2.2 ⟨i, hi⟩
  simp only [Fin.getElem_fin] at hsv
  have hlt : (i + 1) % ch.C.length < ch.ν.length := ch.len_eq ▸ Nat.mod_lt _ hpos
  refine ⟨ch.ν[(i + 1) % ch.C.length]'hlt, List.getElem_mem _, ?_⟩
  rw [letterLab_eq_of_sameVertex ch.hM hsv]
  exact ch.lab_C ⟨_, Nat.mod_lt _ hpos⟩

/-- Every flag on an edge of the cut carries a label of `ν`. -/
theorem lab_onCycle {z : Fin M.F} (hz : M.OnCycle ch.C z) : ∃ v ∈ ch.ν, M.lab z = some v := by
  obtain ⟨c, hc, hse⟩ := hz
  obtain ⟨⟨v, hv, hl⟩, ⟨w, hw, hl0⟩⟩ := ch.lab_mem c hc
  rcases (Map.sameEdge_iff ch.hM.1).mp hse with rfl | rfl | rfl | rfl
  · exact ⟨v, hv, hl⟩
  · exact ⟨w, hw, hl0⟩
  · exact ⟨v, hv, ((ch.hM.2.1 _).2).trans hl⟩
  · refine ⟨w, hw, ?_⟩
    rw [ch.hM.1.t0_t2, (ch.hM.2.1 _).2]
    exact hl0

/-- The arc of the cut, flag by flag. -/
theorem C_arc (d : ℕ) (hd : d < ch.steps) :
    ch.C[ch.Φ.length + d]'(by simp [C, letterArcFlags]; omega) = M.faceStep^[ch.i₂ + d] f := by
  simp only [C]
  rw [List.getElem_append_right (by omega)]
  simp [letterArcFlags]

/-- The arc flags are flags of the cut. -/
theorem arc_mem (d : ℕ) (hd : d < ch.steps) : M.faceStep^[ch.i₂ + d] f ∈ ch.C := by
  rw [← ch.C_arc d hd]
  exact List.getElem_mem _

/-- Flags of one face are on one side of every cycle. -/
theorem sameFaceSide_of_sameFace {Γ : List (Fin M.F)} {a b : Fin M.F} (h : M.SameFace a b) :
    M.SameFaceSide Γ a b :=
  (Map.sameFace_iff_eqvGen.mp h).mono fun _ _ h => Or.inl h

/-- **The face `f` is on the other side of the cut.** -/
theorem face_not_side {z : Fin M.F} (hz : M.SameFace f z) :
    ¬ onChosenSide M.toMap ch.C ch.side z := by
  intro h
  have h0 := ch.arc_mem 0 ch.steps_spec.1
  rw [Nat.add_zero] at h0
  have hf : M.SameFaceSide ch.C (M.faceStep^[ch.i₂] f) z :=
    sameFaceSide_of_sameFace (((M.toMap.sameFace_faceStep_iterate f _).symm).trans hz)
  exact (Map.cycle_two_sides ch.hM.1 ch.hχ ch.isCycle).2.1 _ h0
    (Relation.EqvGen.trans _ _ _ hf h)

/-- **Across the arc is the kept side.** -/
theorem arc_t2_side (d : ℕ) (hd : d < ch.steps) :
    onChosenSide M.toMap ch.C ch.side (M.t2 (M.faceStep^[ch.i₂ + d] f)) := by
  have h0 := ch.arc_mem 0 ch.steps_spec.1
  rw [Nat.add_zero] at h0
  have hdm := ch.arc_mem d hd
  rcases (Map.cycle_two_sides ch.hM.1 ch.hχ ch.isCycle).2.2 _ h0
      (M.t2 (M.faceStep^[ch.i₂ + d] f)) with h | h
  · exfalso
    have hf : M.SameFaceSide ch.C (M.faceStep^[ch.i₂ + d] f) (M.faceStep^[ch.i₂] f) :=
      sameFaceSide_of_sameFace (((M.toMap.sameFace_faceStep_iterate f _).symm).trans
        (M.toMap.sameFace_faceStep_iterate f _))
    exact (Map.cycle_two_sides ch.hM.1 ch.hχ ch.isCycle).2.1 _ hdm
      (Relation.EqvGen.trans _ _ _ hf (Relation.EqvGen.symm _ _ h))
  · exact h

/-- **A node of the piece off the cut has all its flags on the kept side.** A flag at the node is
on the kept side or on the cut, and it is not on the cut, since its label is off `ν`. Flags at a
vertex off the cut are all on one side. -/
theorem node_off {v : ℕ}
    (hv : (M.splitSide ch.hM ch.hχ ch.C ch.isCycle ch.side).IsNode v) (hvν : v ∉ ch.ν)
    {w : Fin M.F} (hw : M.lab w = some v) : onChosenSide M.toMap ch.C ch.side w := by
  obtain ⟨z, hz, hlz⟩ := (NodeMap.splitSide_isNode_iff ch.hM ch.hχ ch.isCycle v).mp hv
  have hzs : onChosenSide M.toMap ch.C ch.side z := by
    rcases hz with h | h
    · exact h
    · obtain ⟨u, hu, hlu⟩ := ch.lab_onCycle h
      rw [hlz] at hlu
      exact absurd (Option.some.inj hlu ▸ hu) hvν
  have hoff : ∀ c ∈ ch.C, ¬ M.SameVertex c w := by
    intro c hc hsv
    obtain ⟨⟨u, hu, hlu⟩, _⟩ := ch.lab_mem c hc
    rw [letterLab_eq_of_sameVertex ch.hM hsv, hw] at hlu
    exact hvν (Option.some.inj hlu ▸ hu)
  exact Relation.EqvGen.trans _ _ _
    (Map.sameFaceSide_of_sameVertex_not_on_cycle ch.hM.1 ch.isCycle hoff
      (ch.hM.2.2 w z v hw hlz)) hzs

/-- A labelled flag on the kept side gives a node of the piece. -/
theorem node_of {v : ℕ} {w : Fin M.F} (hs : onChosenSide M.toMap ch.C ch.side w)
    (hw : M.lab w = some v) : (M.splitSide ch.hM ch.hχ ch.C ch.isCycle ch.side).IsNode v :=
  (NodeMap.splitSide_isNode_iff ch.hM ch.hχ ch.isCycle v).mpr ⟨w, Or.inl hs, hw⟩

/-- Every label of the cut is a node of the piece. -/
theorem node_of_ν {v : ℕ} (hv : v ∈ ch.ν) :
    (M.splitSide ch.hM ch.hχ ch.C ch.isCycle ch.side).IsNode v := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
  refine (NodeMap.splitSide_isNode_iff ch.hM ch.hχ ch.isCycle _).mpr
    ⟨ch.C[i]'(ch.len_eq ▸ hi), Or.inr ⟨_, List.getElem_mem _, M.sameEdge_refl _⟩, ?_⟩
  exact ch.lab_C ⟨i, ch.len_eq ▸ hi⟩

/-- **The piece is a sphere with its sealing face.** Read from corner `r`, the sealing face is
simple and carries the labels of the cut turned by `r`. -/
theorem piece_face (r : ℕ) :
    let P := M.splitSide ch.hM ch.hχ ch.C ch.isCycle ch.side
    let b := M.toMap.splitBdryFlag ch.hM.1 ch.hχ ch.C ch.isCycle ch.side
    P.IsValid ∧ P.eulerChar = 2 ∧ P.IsSimpleFace (P.faceStep^[r] b) ∧
      P.faceLabs (P.faceStep^[r] b) = (ch.ν.rotate r).map some :=
  letterPiece_face ch.hM ch.hχ ch.isCycle ch.side ch.len_eq ch.lab_C r

/-- **The sealing face read backwards.** Read from `τ₁` of corner `r`, the sealing face is simple
and carries the labels of the cut turned by `r`, turned by one more and reversed. -/
theorem piece_face_rev (r : ℕ) :
    let P := M.splitSide ch.hM ch.hχ ch.C ch.isCycle ch.side
    let b := M.toMap.splitBdryFlag ch.hM.1 ch.hχ ch.C ch.isCycle ch.side
    P.IsSimpleFace (P.t1 (P.faceStep^[r] b)) ∧
      P.faceLabs (P.t1 (P.faceStep^[r] b)) = (((ch.ν.rotate r).rotate 1).reverse).map some := by
  obtain ⟨hV, _, hS, hL⟩ := ch.piece_face r
  refine ⟨letterSimpleFace_t1 hV hS, ?_⟩
  rw [letterFaceLabs_t1 hV, hL, ← List.map_rotate, List.map_reverse]

/-- **A path from an inner corner of the arc lies on the kept side.** Let `Ψ` be a path of flags
that starts at corner `i₂ + d` of `f` (strictly inside the arc) with a flag off the face `f`,
whose consecutive flags meet, and whose later vertices carry labels off the cut. Then `Ψ` is on
the kept side (`letterPath_side`). -/
theorem path_side (d : ℕ) (hd0 : 0 < d) (hd : d < ch.steps) {Ψ : List (Fin M.F)}
    (hΨ : 0 < Ψ.length) (hlab0 : M.lab Ψ[0] = some (Ω.getD ((ch.i₂ + d) % Ω.length) 0))
    (hoff0 : ¬ M.SameFace f Ψ[0])
    (hlink : ∀ k (hk : k + 1 < Ψ.length), M.SameVertex (M.t0 Ψ[k]) Ψ[k + 1])
    (hinner : ∀ k (hk : k + 1 < Ψ.length), ∃ u, M.lab (M.t0 Ψ[k]) = some u ∧ u ∉ ch.ν) :
    ∀ c ∈ Ψ, onChosenSide M.toMap ch.C ch.side c := by
  have hCl : ch.C.length = ch.Φ.length + ch.steps := by simp [C, letterArcFlags]
  have hj : ch.Φ.length + d < ch.C.length := by omega
  have hj' : ch.Φ.length + (d - 1) < ch.C.length := by omega
  have hCj := ch.C_arc d hd
  have hCj' := ch.C_arc (d - 1) (by omega)
  have hprev : M.t0 ch.C[ch.Φ.length + (d - 1)] = M.t1 ch.C[ch.Φ.length + d] := by
    rw [hCj, hCj', show ch.i₂ + d = (ch.i₂ + (d - 1)) + 1 by omega,
      Function.iterate_succ_apply']
    change _ = M.t1 (M.t1 (M.t0 _))
    rw [ch.hM.1.t1_t1]
  have hfj : M.SameFace f ch.C[ch.Φ.length + d] := hCj ▸ M.toMap.sameFace_faceStep_iterate f _
  have hstart : M.SameVertex Ψ[0] ch.C[ch.Φ.length + d] := by
    refine ch.hM.2.2 _ _ _ hlab0 ?_
    rw [hCj]
    exact letterLab_faceStep ch.hM ch.hΩ _
  have hne : Ψ[0] ≠ ch.C[ch.Φ.length + d] ∧ Ψ[0] ≠ M.t1 ch.C[ch.Φ.length + d] := by
    refine ⟨fun h => hoff0 (h ▸ hfj), fun h => hoff0 ?_⟩
    rw [h]
    exact hfj.trans (M.toMap.sameFace_t1 _)
  have hinner' : ∀ k (hk : k + 1 < Ψ.length), ∀ c ∈ ch.C, ¬ M.SameVertex c (M.t0 Ψ[k]) := by
    intro k hk c hc hsv
    obtain ⟨u, hu, hnu⟩ := hinner k hk
    obtain ⟨⟨v, hv, hlv⟩, _⟩ := ch.lab_mem c hc
    rw [letterLab_eq_of_sameVertex ch.hM hsv, hu] at hlv
    exact hnu (Option.some.inj hlv ▸ hv)
  intro c hc
  have h := letterPath_side ch.hM.1 ch.hχ ch.isCycle hj hj' hprev hΨ hstart hne hlink hinner' c hc
  rw [hCj] at h
  exact Relation.EqvGen.trans _ _ _ h (ch.arc_t2_side d hd)

end LetterChord

end

end MinorDecomp
