module

public import MinorDecomp.Nest.LetterHandleHostFar
import MinorDecomp.Nest.LetterCrossHostFarMap
import MinorDecomp.Nest.LetterCrossHostNodes
import all MinorDecomp.Nest.CycleSplit
import MinorDecomp.Wram.FastArithHook

/-!
# Far-side split map, nodes, and cell classification for four chords (Lemma 10.7, handle host)

Continues `LetterHandleHostFar.lean`: characterizes `onChosenSide M.toMap F.C F.side` for a
`FourChordFar` configuration, builds the split sphere `F.farMap`, proves the node characterizations
(off `F.ν`, intersections with each `ch_i.piece`, and `node_cover`), and classifies cells of a
`LetterSource` relative to `ch1, ch2, ch3, ch4`, and `F.C`.
-/

namespace MinorDecomp.HandleHost

@[expose] public section

namespace FourChordFar

variable {M : NodeMap} {f : Fin M.F} {Ω : List ℕ}
  {ch1 ch2 ch3 ch4 : LetterChord M f Ω} (F : FourChordFar ch1 ch2 ch3 ch4)

/-! ## Exact characterization of the far side -/

/-- The complement of the far side: `f` together with the kept sides of `ch1, ch2, ch3, ch4`. -/
def InNear (_F : FourChordFar ch1 ch2 ch3 ch4) (z : Fin M.F) : Prop :=
  M.SameFace f z ∨ onChosenSide M.toMap ch1.C ch1.side z ∨ onChosenSide M.toMap ch2.C ch2.side z ∨
    onChosenSide M.toMap ch3.C ch3.side z ∨ onChosenSide M.toMap ch4.C ch4.side z

private theorem mem_C_of_arc41 {d : ℕ} (hd : d < F.s41) : M.faceStep^[ch4.i₁ + d] f ∈ F.C :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_map.mpr ⟨d, List.mem_range.mpr hd, rfl⟩))))

private theorem mem_C_of_arc12 {d : ℕ} (hd : d < F.s12) : M.faceStep^[ch1.i₁ + d] f ∈ F.C :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _
    (List.mem_map.mpr ⟨d, List.mem_range.mpr hd, rfl⟩))))

private theorem mem_C_of_arc23 {d : ℕ} (hd : d < F.s23) : M.faceStep^[ch2.i₁ + d] f ∈ F.C :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _
    (List.mem_map.mpr ⟨d, List.mem_range.mpr hd, rfl⟩)))

private theorem mem_C_of_arc34 {d : ℕ} (hd : d < F.s34) : M.faceStep^[ch3.i₁ + d] f ∈ F.C :=
  List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨d, List.mem_range.mpr hd, rfl⟩))

private theorem onCycle_C_of_ch1_Φ {z c : Fin M.F} (hc : c ∈ ch1.Φ) (hse : M.SameEdge c z) :
    M.OnCycle F.C z :=
  ⟨M.t0 c, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_map.mpr ⟨c, List.mem_reverse.mpr hc, rfl⟩)))),
    (M.sameEdge_t0 c).symm.trans hse⟩

private theorem onCycle_C_of_ch2_Φ {z c : Fin M.F} (hc : c ∈ ch2.Φ) (hse : M.SameEdge c z) :
    M.OnCycle F.C z :=
  ⟨M.t0 c, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_append_right _ (List.mem_map.mpr ⟨c, List.mem_reverse.mpr hc, rfl⟩)))),
    (M.sameEdge_t0 c).symm.trans hse⟩

private theorem onCycle_C_of_ch3_Φ {z c : Fin M.F} (hc : c ∈ ch3.Φ) (hse : M.SameEdge c z) :
    M.OnCycle F.C z :=
  ⟨M.t0 c, List.mem_append_left _ (List.mem_append_right _
    (List.mem_append_right _ (List.mem_map.mpr ⟨c, List.mem_reverse.mpr hc, rfl⟩))),
    (M.sameEdge_t0 c).symm.trans hse⟩

private theorem onCycle_C_of_ch4_Φ {z c : Fin M.F} (hc : c ∈ ch4.Φ) (hse : M.SameEdge c z) :
    M.OnCycle F.C z :=
  ⟨M.t0 c, List.mem_append_right _
    (List.mem_append_right _ (List.mem_map.mpr ⟨c, List.mem_reverse.mpr hc, rfl⟩)),
    (M.sameEdge_t0 c).symm.trans hse⟩

private theorem inNear_t2 {z : Fin M.F} (hz : F.InNear z) (hno : ¬ M.OnCycle F.C z) :
    F.InNear (M.t2 z) := by
  rcases hz with hf | h1 | h2 | h3 | h4
  · obtain ⟨m, hm, bb, rfl⟩ := exists_letterFaceFlag F.hM.1 hf
    have hL := letterFaceLength_eq F.hΩ
    have hstep_eq : ∀ k, (k % Ω.length = m) → M.faceStep^[k] f = M.faceStep^[m] f := fun k hk => by
      rw [← M.toMap.faceStep_iterate_mod_faceLength f k, hL, hk]
    have hbb_on : ∀ {a d : ℕ}, (a + d) % Ω.length = m → M.faceStep^[a + d] f ∈ F.C → False :=
      fun hdm hmem => hno ⟨_, hmem, by rw [hstep_eq _ hdm]; cases bb <;> [exact M.sameEdge_refl _; exact M.sameEdge_t0 _]⟩
    have hbb_ch : ∀ {ch : LetterChord M f Ω} {d : ℕ}, d < ch.steps → (ch.i₂ + d) % Ω.length = m →
        onChosenSide M.toMap ch.C ch.side (M.t2 (if bb then M.t0 (M.faceStep^[m] f) else M.faceStep^[m] f)) := by
      intro ch d hd hdm
      have hside := ch.arc_t2_side d hd
      rw [hstep_eq _ hdm] at hside
      cases bb
      · exact hside
      · change onChosenSide M.toMap ch.C ch.side (M.t2 (M.t0 (M.faceStep^[m] f)))
        rw [← F.hM.1.t0_t2]; exact letterOnChosenSide_t0.mpr hside
    rcases F.mod_cases m (hL ▸ hm) with ⟨d, hd, hdm⟩ | ⟨d, hd, hdm⟩ | ⟨d, hd, hdm⟩ | ⟨d, hd, hdm⟩ |
        ⟨d, hd, hdm⟩ | ⟨d, hd, hdm⟩ | ⟨d, hd, hdm⟩ | ⟨d, hd, hdm⟩
    · exact absurd (hbb_on hdm (F.mem_C_of_arc41 hd)) id
    · exact Or.inr (Or.inl (hbb_ch hd hdm))
    · exact absurd (hbb_on hdm (F.mem_C_of_arc12 hd)) id
    · exact Or.inr (Or.inr (Or.inl (hbb_ch hd hdm)))
    · exact absurd (hbb_on hdm (F.mem_C_of_arc23 hd)) id
    · exact Or.inr (Or.inr (Or.inr (Or.inl (hbb_ch hd hdm))))
    · exact absurd (hbb_on hdm (F.mem_C_of_arc34 hd)) id
    · exact Or.inr (Or.inr (Or.inr (Or.inr (hbb_ch hd hdm))))
  · rcases letterFar_inNear_t2_chord h1 hno F.onCycle_C_of_ch1_Φ with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rcases letterFar_inNear_t2_chord h2 hno F.onCycle_C_of_ch2_Φ with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
  · rcases letterFar_inNear_t2_chord h3 hno F.onCycle_C_of_ch3_Φ with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · rcases letterFar_inNear_t2_chord h4 hno F.onCycle_C_of_ch4_Φ with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

private theorem inNear_of_sameFaceSide {a b : Fin M.F} (h : M.SameFaceSide F.C a b) :
    F.InNear a ↔ F.InNear b :=
  letterFar_inNear_of_sameFaceSide F.hM
    (fun x => by
      simp only [InNear, letterOnChosenSide_t0]
      exact or_congr_left ⟨fun h => h.trans (M.sameFace_t0 _), fun h => h.trans (M.sameFace_t0 _).symm⟩)
    (fun x => by
      simp only [InNear, letterOnChosenSide_t1]
      exact or_congr_left ⟨fun h => h.trans (M.sameFace_t1 _), fun h => h.trans (M.sameFace_t1 _).symm⟩)
    (fun _ hx hno => F.inNear_t2 hx hno) h

private theorem not_inNear_side : ¬ F.InNear F.side := by
  have hsum : F.o7 + ch4.steps = Ω.length := F.hsum
  have h1s := F.s41_spec.1; have h2s := F.s12_spec.1; have h3s := F.s23_spec.1; have h4s := F.s34_spec.1
  have hc1s := ch1.steps_spec.1; have hc2s := ch2.steps_spec.1; have hc3s := ch3.steps_spec.1
  rintro (hf | h1 | h2 | h3 | h4)
  · exact F.hf_simple.1 _ (M.toMap.sameFace_faceStep_iterate f ch4.i₁) hf
  · exact letterFar_not_onChosenSide_other F.ch1_ν_disj_ch4_ν h1
  · exact letterFar_not_onChosenSide_other F.ch2_ν_disj_ch4_ν h2
  · exact letterFar_not_onChosenSide_other F.ch3_ν_disj_ch4_ν h3
  · refine letterFar_not_onChosenSide_self F.hΩnd F.hL_pos F.off
      (F.off_add_mod (by unfold o7 at hsum; wr_omega)) ?_ ?_ ?_ h4
    · rw [F.off_ch4_i1]; wr_omega
    · rw [F.off_ch4_i2]; unfold o7; wr_omega
    · intro d hd; rw [F.off_ch4 hd]; unfold o7; wr_omega

/-- **Exact characterization of the far side:** a flag lies on `onChosenSide M.toMap F.C F.side`
iff it is off `f` and off the kept sides of all four chords. -/
theorem onChosenSide_iff (z : Fin M.F) :
    onChosenSide M.toMap F.C F.side z ↔
      ¬ M.SameFace f z ∧ ¬ onChosenSide M.toMap ch1.C ch1.side z ∧
        ¬ onChosenSide M.toMap ch2.C ch2.side z ∧ ¬ onChosenSide M.toMap ch3.C ch3.side z ∧
        ¬ onChosenSide M.toMap ch4.C ch4.side z := by
  have he0_mem : M.faceStep^[ch4.i₁] f ∈ F.C := by simpa using F.mem_C_of_arc41 F.s41_spec.1
  have hcov := (Map.cycle_two_sides F.hM.1 F.hχ F.isCycle).2.2 _ he0_mem z
  constructor
  · intro hz
    have hnot : ¬ F.InNear z := fun hn => F.not_inNear_side ((F.inNear_of_sameFaceSide hz).mp hn)
    simp only [InNear, not_or] at hnot; exact hnot
  · rintro ⟨h0, h1, h2, h3, h4⟩
    rcases hcov with h | h
    · exfalso
      have hnz := (F.inNear_of_sameFaceSide h).mpr (Or.inl (M.toMap.sameFace_faceStep_iterate f _))
      rcases hnz with a | a | a | a | a <;> first | exact h0 a | exact h1 a | exact h2 a | exact h3 a | exact h4 a
    · exact h

theorem onChosenSide_of_far {z : Fin M.F} (hf : ¬ M.SameFace f z)
    (h1 : ¬ onChosenSide M.toMap ch1.C ch1.side z) (h2 : ¬ onChosenSide M.toMap ch2.C ch2.side z)
    (h3 : ¬ onChosenSide M.toMap ch3.C ch3.side z) (h4 : ¬ onChosenSide M.toMap ch4.C ch4.side z) :
    onChosenSide M.toMap F.C F.side z :=
  (F.onChosenSide_iff z).mpr ⟨hf, h1, h2, h3, h4⟩

/-! ## The far-side split sphere and its node properties -/

/-- The far-side split map. -/
noncomputable abbrev farMap : NodeMap := M.splitSide F.hM F.hχ F.C F.isCycle F.side

/-- The sealing face of the far-side split map. -/
noncomputable abbrev bdry : Fin F.farMap.F :=
  M.toMap.splitBdryFlag F.hM.1 F.hχ F.C F.isCycle F.side

theorem farMap_valid : F.farMap.IsValid :=
  NodeMap.splitSide_isValid F.hM F.hχ F.isCycle

theorem farMap_euler : F.farMap.eulerChar = 2 :=
  NodeMap.splitSide_eulerChar_eq_two F.hM F.hχ F.isCycle

theorem farMap_bdry_rotate (r : ℕ) :
    F.farMap.IsSimpleFace (F.farMap.faceStep^[r] F.bdry) ∧
    F.farMap.faceLabs (F.farMap.faceStep^[r] F.bdry) = (F.ν.rotate r).map some :=
  let ⟨_, _, hS, hL⟩ := letterPiece_face F.hM F.hχ F.isCycle F.side F.len_eq F.lab_C r
  ⟨hS, hL⟩

theorem farMap_isNode_imp {v : ℕ} (hv : F.farMap.IsNode v) : M.IsNode v := by
  obtain ⟨z, _, hz⟩ := (NodeMap.splitSide_isNode_iff F.hM F.hχ F.isCycle v).mp hv
  exact ⟨z, hz⟩

theorem farMap_node_off {v : ℕ} (hv : F.farMap.IsNode v) (hvν : v ∉ F.ν)
    {w : Fin M.F} (hw : M.lab w = some v) : onChosenSide M.toMap F.C F.side w :=
  letterFar_splitSide_node_off F.hM F.hχ F.isCycle F.lab_mem_C F.lab_onCycle hv hvν hw

theorem not_farMap_isNode_of_mem_Ω {v : ℕ} (hvΩ : v ∈ Ω) (hvν : v ∉ F.ν) :
    ¬ F.farMap.IsNode v := fun hv => by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hvΩ
  have hlab : M.lab (M.faceStep^[i] f) = some Ω[i] := by
    rw [letterLab_faceStep F.hM F.hΩ, Nat.mod_eq_of_lt hi, List.getD_eq_getElem _ _ hi]
  exact ((F.onChosenSide_iff _).mp (F.farMap_node_off hv hvν hlab)).1
    (M.toMap.sameFace_faceStep_iterate f i)

/-- A label of `f` that is a node of any chord's piece must lie in that chord's `ν`. -/
theorem mem_chord_ν_of_piece_node (ch : LetterChord M f Ω) {v : ℕ} (hvΩ : v ∈ Ω)
    (hv : ch.piece.IsNode v) : v ∈ ch.ν :=
  letterFar_mem_chord_ν_of_piece_node ch hvΩ hv

/-- A node common to `farMap` and `ch1.piece` lies on `ch1.nds`. -/
theorem mem_ch1_nds_of_far_and_piece {v : ℕ} (hfar : F.farMap.IsNode v) (hp : ch1.piece.IsNode v) :
    v ∈ ch1.nds := by
  have hv_in_ν : v ∈ F.ν := by
    by_contra hnot
    obtain ⟨w, hw⟩ := F.farMap_isNode_imp hfar
    have hsF := F.farMap_node_off hfar hnot hw
    by_cases hv1 : v ∈ ch1.ν
    · rcases List.mem_append.mp hv1 with h | h
      · obtain ⟨k, _, hkeq⟩ := List.mem_iff_getElem.mp (List.mem_of_mem_take h)
        by_cases hk0 : k = 0
        · subst hk0; rw [ch1.hfirst] at hkeq
          refine hnot (F.mem_ν_iff.mpr (Or.inr (Or.inr (Or.inl ⟨0, F.s12_spec.1, ?_⟩))))
          simpa [Nat.mod_eq_of_lt ch1.hi₁] using hkeq
        · exact hnot (F.mem_ν_iff.mpr (Or.inr (Or.inl ⟨k, by wr_omega, by have := ch1.hlen; wr_omega, hkeq⟩)))
      · obtain ⟨_, _, rfl⟩ := F.mem_arcLabs.mp h
        exact F.not_farMap_isNode_of_mem_Ω (List.getElem_mem _) hnot hfar
    · exact ((F.onChosenSide_iff w).mp hsF).2.1 (ch1.node_off hp hv1 hw)
  have hv_in_1 : v ∈ ch1.ν := by
    rcases F.mem_ν_iff.mp hv_in_ν with ⟨_, _, rfl⟩ | ⟨k, _, hkm, rfl⟩ | ⟨_, _, rfl⟩ |
        ⟨k, _, hkm, rfl⟩ | ⟨_, _, rfl⟩ | ⟨k, _, hkm, rfl⟩ | ⟨_, _, rfl⟩ | ⟨k, _, hkm, rfl⟩
    · exact letterFar_mem_chord_ν_of_piece_node ch1 (List.getElem_mem _) hp
    · exact letterFar_chord_nds_mem_ν ch1 F.hL_pos hkm
    · exact letterFar_mem_chord_ν_of_piece_node ch1 (List.getElem_mem _) hp
    · exact letterFar_other_chord_mem_ν F.hL_pos F.ch1_ν_disj_ch2_ν hkm rfl hp
    · exact letterFar_mem_chord_ν_of_piece_node ch1 (List.getElem_mem _) hp
    · exact letterFar_other_chord_mem_ν F.hL_pos F.ch1_ν_disj_ch3_ν hkm rfl hp
    · exact letterFar_mem_chord_ν_of_piece_node ch1 (List.getElem_mem _) hp
    · exact letterFar_other_chord_mem_ν F.hL_pos F.ch1_ν_disj_ch4_ν hkm rfl hp
  rcases List.mem_append.mp hv_in_1 with h | h
  · exact List.mem_of_mem_take h
  · obtain ⟨d, hd, rfl⟩ := F.mem_arcLabs.mp h
    by_cases hd0 : d = 0
    · subst hd0; simp only [Nat.add_zero, Nat.mod_eq_of_lt ch1.hi₂, ← ch1.hlast]; exact List.getElem_mem _
    · exfalso
      have ho := F.off_ch1 hd
      have hord : F.o1 < F.o2 ∧ F.o2 < F.o3 ∧ F.o3 < F.o4 ∧ F.o4 < F.o5 ∧ F.o5 < F.o6 ∧ F.o6 < F.o7 := by
        have := F.s41_spec.1; have := F.s12_spec.1; have := F.s23_spec.1; have := F.s34_spec.1
        have := ch1.steps_spec.1; have := ch2.steps_spec.1; have := ch3.steps_spec.1
        unfold o1 o2 o3 o4 o5 o6 o7; wr_omega
      have hbad_ch : ∀ {ch : LetterChord M f Ω} {k e : ℕ} (_ : 0 < k) (hkm : k ≤ ch.Φ.length),
          ch.nds[k]'(by have := ch.hlen; wr_omega) = Ω[(ch1.i₂ + d) % Ω.length]'(Nat.mod_lt _ F.hL_pos) →
          F.off ch.i₂ = e → e ≠ F.o1 + d → False := fun {ch k e} hk0 hkm heq hend hne => by
        rcases lt_or_eq_of_le hkm with hlt | rfl
        · exact ch.hinner _ hk0 hlt (heq ▸ List.getElem_mem _)
        · rw [ch.hlast] at heq
          have := congrArg F.off ((List.Nodup.getElem_inj_iff F.hΩnd).mp heq)
          rw [hend, ho] at this; exact hne this
      rcases F.mem_ν_iff.mp hv_in_ν with ⟨d', hd', heq⟩ | ⟨k, hk0, hkm, heq⟩ | ⟨d', hd', heq⟩ |
          ⟨k, hk0, hkm, heq⟩ | ⟨d', hd', heq⟩ | ⟨k, hk0, hkm, heq⟩ | ⟨d', hd', heq⟩ | ⟨k, hk0, hkm, heq⟩
      · have := congrArg F.off ((List.Nodup.getElem_inj_iff F.hΩnd).mp heq)
        rw [F.off_arc41 hd', ho] at this; unfold o1 at this; wr_omega
      · exact hbad_ch hk0 hkm heq F.off_ch1_i2 (by wr_omega)
      · have := congrArg F.off ((List.Nodup.getElem_inj_iff F.hΩnd).mp heq)
        rw [F.off_arc12 hd', ho] at this; unfold o1 o2 at this; wr_omega
      · exact hbad_ch hk0 hkm heq F.off_ch2_i2 (by unfold o1 o2 at *; wr_omega)
      · have := congrArg F.off ((List.Nodup.getElem_inj_iff F.hΩnd).mp heq)
        rw [F.off_arc23 hd', ho] at this; unfold o1 o2 at *; wr_omega
      · exact hbad_ch hk0 hkm heq F.off_ch3_i2 (by unfold o1 o2 at *; wr_omega)
      · have := congrArg F.off ((List.Nodup.getElem_inj_iff F.hΩnd).mp heq)
        rw [F.off_arc34 hd', ho] at this; unfold o1 o2 at *; wr_omega
      · exact hbad_ch hk0 hkm heq F.off_ch4_i2 (by unfold o1 o2 at *; wr_omega)

theorem farMap_isNode_rotate4 {v : ℕ} (hfar : F.farMap.IsNode v) : F.rotate4.farMap.IsNode v :=
  letterFar_splitSide_isNode_of_eq F.hM F.hχ F.isCycle F.rotate4.isCycle F.rotate4.len_eq
    F.lab_onCycle F.rotate4.lab_C
    (fun u hu => by
      rw [F.mem_ν_iff] at hu; rw [F.rotate4.mem_ν_iff]; simp only [s41, s12, s23, s34] at hu ⊢
      rcases hu with h | h | h | h | h | h | h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    (fun z hz => by rw [F.rotate4.onChosenSide_iff]; rw [F.onChosenSide_iff] at hz; tauto) hfar

theorem mem_ch2_nds_of_far_and_piece {v : ℕ} (hfar : F.farMap.IsNode v) (hp : ch2.piece.IsNode v) :
    v ∈ ch2.nds :=
  F.rotate4.mem_ch1_nds_of_far_and_piece (F.farMap_isNode_rotate4 hfar) hp

theorem mem_ch3_nds_of_far_and_piece {v : ℕ} (hfar : F.farMap.IsNode v) (hp : ch3.piece.IsNode v) :
    v ∈ ch3.nds :=
  F.rotate4.rotate4.mem_ch1_nds_of_far_and_piece
    (F.rotate4.farMap_isNode_rotate4 (F.farMap_isNode_rotate4 hfar)) hp

theorem mem_ch4_nds_of_far_and_piece {v : ℕ} (hfar : F.farMap.IsNode v) (hp : ch4.piece.IsNode v) :
    v ∈ ch4.nds :=
  F.rotate4.rotate4.rotate4.mem_ch1_nds_of_far_and_piece
    (F.rotate4.rotate4.farMap_isNode_rotate4
      (F.rotate4.farMap_isNode_rotate4 (F.farMap_isNode_rotate4 hfar))) hp

/-! ## Cell classification, `AppearsAround`, and `node_cover` -/

/-- Every cell off `f` is kept by one of `ch1, ch2, ch3, ch4`, or has at least one of its two
faces on the far side of `F.C`. -/
theorem cell_classify {c : Cell} (ref : CellRefinement M c) (hnd : c.ports.Nodup)
    (hofA : ¬ M.SameFace ref.faceA f) (hofB : ¬ M.SameFace ref.faceB f) :
    (onChosenSide M.toMap ch1.C ch1.side ref.faceA ∧ onChosenSide M.toMap ch1.C ch1.side ref.faceB) ∨
    (onChosenSide M.toMap ch2.C ch2.side ref.faceA ∧ onChosenSide M.toMap ch2.C ch2.side ref.faceB) ∨
    (onChosenSide M.toMap ch3.C ch3.side ref.faceA ∧ onChosenSide M.toMap ch3.C ch3.side ref.faceB) ∨
    (onChosenSide M.toMap ch4.C ch4.side ref.faceA ∧ onChosenSide M.toMap ch4.C ch4.side ref.faceB) ∨
    (onChosenSide M.toMap F.C F.side ref.faceA ∨ onChosenSide M.toMap F.C F.side ref.faceB) := by
  have hns := @letterFar_not_split_across_disj_chords M f Ω c ref hnd
  by_cases hA1 : onChosenSide M.toMap ch1.C ch1.side ref.faceA
  · by_cases hB1 : onChosenSide M.toMap ch1.C ch1.side ref.faceB
    · exact Or.inl ⟨hA1, hB1⟩
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((F.onChosenSide_iff _).mpr ⟨fun h => hofB h.symm, hB1,
        fun h => hns F.ch1_ν_disj_ch2_ν hA1 h, fun h => hns F.ch1_ν_disj_ch3_ν hA1 h,
        fun h => hns F.ch1_ν_disj_ch4_ν hA1 h⟩)))))
  by_cases hA2 : onChosenSide M.toMap ch2.C ch2.side ref.faceA
  · by_cases hB2 : onChosenSide M.toMap ch2.C ch2.side ref.faceB
    · exact Or.inr (Or.inl ⟨hA2, hB2⟩)
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((F.onChosenSide_iff _).mpr ⟨fun h => hofB h.symm,
        fun h => hns (fun v a b => F.ch1_ν_disj_ch2_ν v b a) hA2 h, hB2,
        fun h => hns F.ch2_ν_disj_ch3_ν hA2 h, fun h => hns F.ch2_ν_disj_ch4_ν hA2 h⟩)))))
  by_cases hA3 : onChosenSide M.toMap ch3.C ch3.side ref.faceA
  · by_cases hB3 : onChosenSide M.toMap ch3.C ch3.side ref.faceB
    · exact Or.inr (Or.inr (Or.inl ⟨hA3, hB3⟩))
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((F.onChosenSide_iff _).mpr ⟨fun h => hofB h.symm,
        fun h => hns (fun v a b => F.ch1_ν_disj_ch3_ν v b a) hA3 h,
        fun h => hns (fun v a b => F.ch2_ν_disj_ch3_ν v b a) hA3 h, hB3,
        fun h => hns F.ch3_ν_disj_ch4_ν hA3 h⟩)))))
  by_cases hA4 : onChosenSide M.toMap ch4.C ch4.side ref.faceA
  · by_cases hB4 : onChosenSide M.toMap ch4.C ch4.side ref.faceB
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hA4, hB4⟩)))
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((F.onChosenSide_iff _).mpr ⟨fun h => hofB h.symm,
        fun h => hns (fun v a b => F.ch1_ν_disj_ch4_ν v b a) hA4 h,
        fun h => hns (fun v a b => F.ch2_ν_disj_ch4_ν v b a) hA4 h,
        fun h => hns (fun v a b => F.ch3_ν_disj_ch4_ν v b a) hA4 h, hB4⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((F.onChosenSide_iff _).mpr ⟨fun h => hofA h.symm, hA1, hA2, hA3, hA4⟩)))))

/-- A `≤ 3`-terminal cell with `faceB` on the far side satisfies `AppearsAround` at `splitIn faceB`.
-/
theorem splitSide_cell_appearsAround_B {c : Cell} (ref : CellRefinement M c)
    (hle : c.ports.length ≤ 3) (hnd : c.ports.Nodup)
    (hB : onChosenSide M.toMap F.C F.side ref.faceB) :
    F.farMap.AppearsAround
      (M.toMap.splitIn F.hM.1 F.hχ F.C F.isCycle F.side ref.faceB (Or.inl hB)) c.ports :=
  letterFar_splitSide_cell_appearsAround_B F.hM F.hχ F.isCycle ref hle hnd hB

/-- Every node of `M` is a node of `farMap` or of one of the four chord pieces. -/
theorem node_cover {v : ℕ} (hv : M.IsNode v) :
    F.farMap.IsNode v ∨ ch1.piece.IsNode v ∨ ch2.piece.IsNode v ∨
      ch3.piece.IsNode v ∨ ch4.piece.IsNode v := by
  obtain ⟨z, hlz⟩ := hv
  by_cases hfar : onChosenSide M.toMap F.C F.side z
  · exact Or.inl ((NodeMap.splitSide_isNode_iff F.hM F.hχ F.isCycle v).mpr ⟨z, Or.inl hfar, hlz⟩)
  by_cases h1 : onChosenSide M.toMap ch1.C ch1.side z
  · exact Or.inr (Or.inl ((NodeMap.splitSide_isNode_iff ch1.hM ch1.hχ ch1.isCycle v).mpr ⟨z, Or.inl h1, hlz⟩))
  by_cases h2 : onChosenSide M.toMap ch2.C ch2.side z
  · exact Or.inr (Or.inr (Or.inl ((NodeMap.splitSide_isNode_iff ch2.hM ch2.hχ ch2.isCycle v).mpr ⟨z, Or.inl h2, hlz⟩)))
  by_cases h3 : onChosenSide M.toMap ch3.C ch3.side z
  · exact Or.inr (Or.inr (Or.inr (Or.inl ((NodeMap.splitSide_isNode_iff ch3.hM ch3.hχ ch3.isCycle v).mpr ⟨z, Or.inl h3, hlz⟩))))
  by_cases h4 : onChosenSide M.toMap ch4.C ch4.side z
  · exact Or.inr (Or.inr (Or.inr (Or.inr ((NodeMap.splitSide_isNode_iff ch4.hM ch4.hχ ch4.isCycle v).mpr ⟨z, Or.inl h4, hlz⟩))))
  have hfz : M.SameFace f z := by by_contra hnf; exact hfar (F.onChosenSide_of_far hnf h1 h2 h3 h4)
  have hvΩ : v ∈ Ω := by
    have hmem := mem_faceLabs_of_sameFace F.hM hfz hlz
    rw [F.hΩ] at hmem; obtain ⟨w, hw, heq⟩ := List.mem_map.mp hmem
    exact Option.some.inj heq ▸ hw
  obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hvΩ
  have hfrom_far : Ω[m]'hm ∈ F.ν → F.farMap.IsNode (Ω[m]'hm) :=
    letterFar_splitSide_isNode_of_mem_ν F.hM F.hχ F.isCycle F.len_eq F.lab_C
  have hfrom_ch : ∀ (ch : LetterChord M f Ω), (∃ d < ch.steps, (ch.i₂ + d) % Ω.length = m) →
      ch.piece.IsNode (Ω[m]'hm) := fun ch ⟨d, hd, hdm⟩ =>
    letterFar_splitSide_isNode_of_mem_ν ch.hM ch.hχ ch.isCycle ch.len_eq ch.lab_C
      (List.mem_append_right _ (F.mem_arcLabs.mpr ⟨d, hd, by congr 1⟩))
  rcases F.mod_cases m hm with ⟨d, hd, hdm⟩ | hch1 | ⟨d, hd, hdm⟩ | hch2 |
      ⟨d, hd, hdm⟩ | hch3 | ⟨d, hd, hdm⟩ | hch4
  · exact Or.inl (hfrom_far (F.mem_ν_iff.mpr (Or.inl ⟨d, hd, by congr 1⟩)))
  · exact Or.inr (Or.inl (hfrom_ch ch1 hch1))
  · exact Or.inl (hfrom_far (F.mem_ν_iff.mpr (Or.inr (Or.inr (Or.inl ⟨d, hd, by congr 1⟩)))))
  · exact Or.inr (Or.inr (Or.inl (hfrom_ch ch2 hch2)))
  · exact Or.inl (hfrom_far (F.mem_ν_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d, hd, by congr 1⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (hfrom_ch ch3 hch3))))
  · exact Or.inl (hfrom_far (F.mem_ν_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d, hd, by congr 1⟩)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (hfrom_ch ch4 hch4))))

end FourChordFar

end

end MinorDecomp.HandleHost
