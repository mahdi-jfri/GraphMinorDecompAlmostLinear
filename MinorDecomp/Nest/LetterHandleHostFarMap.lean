module

public import MinorDecomp.Nest.LetterHandleHostFar
import MinorDecomp.Nest.LetterCrossHostNodes
import all MinorDecomp.Nest.CycleSplit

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

private theorem mem_C_of_arc41 {d : ℕ} (hd : d < F.s41) : M.faceStep^[ch4.i₁ + d] f ∈ F.C := by
  unfold C arcRevFlags
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_)))
  exact List.mem_map.mpr ⟨d, List.mem_range.mpr hd, rfl⟩

private theorem mem_C_of_arc12 {d : ℕ} (hd : d < F.s12) : M.faceStep^[ch1.i₁ + d] f ∈ F.C := by
  unfold C arcRevFlags
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ ?_)))
  exact List.mem_map.mpr ⟨d, List.mem_range.mpr hd, rfl⟩

private theorem mem_C_of_arc23 {d : ℕ} (hd : d < F.s23) : M.faceStep^[ch2.i₁ + d] f ∈ F.C := by
  unfold C arcRevFlags
  refine List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ ?_))
  exact List.mem_map.mpr ⟨d, List.mem_range.mpr hd, rfl⟩

private theorem mem_C_of_arc34 {d : ℕ} (hd : d < F.s34) : M.faceStep^[ch3.i₁ + d] f ∈ F.C := by
  unfold C arcRevFlags
  refine List.mem_append_right _ (List.mem_append_left _ ?_)
  exact List.mem_map.mpr ⟨d, List.mem_range.mpr hd, rfl⟩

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

private theorem inNear_t2_chord {ch : LetterChord M f Ω} {z : Fin M.F}
    (hch : onChosenSide M.toMap ch.C ch.side z)
    (hno : ¬ M.OnCycle F.C z)
    (hΦ : ∀ {c}, c ∈ ch.Φ → M.SameEdge c z → M.OnCycle F.C z) :
    M.SameFace f (M.t2 z) ∨ onChosenSide M.toMap ch.C ch.side (M.t2 z) := by
  by_cases hon : M.OnCycle ch.C z
  · obtain ⟨c, hc, hse⟩ := hon
    rcases List.mem_append.mp hc with hcΦ | hcarc
    · exact absurd (hΦ hcΦ hse) hno
    · obtain ⟨d, _, rfl⟩ := List.mem_map.mp hcarc
      have hsf : M.SameFace f (M.faceStep^[ch.i₂ + d] f) := M.toMap.sameFace_faceStep_iterate f _
      rcases (Map.sameEdge_iff F.hM.1).mp hse with rfl | rfl | rfl | rfl
      · exact absurd hch (ch.face_not_side hsf)
      · exact absurd hch (ch.face_not_side (hsf.trans (M.sameFace_t0 _)))
      · exact Or.inl (by rw [F.hM.1.t2_t2]; exact hsf)
      · exact Or.inl (by rw [F.hM.1.t0_t2, F.hM.1.t2_t2]; exact hsf.trans (M.sameFace_t0 _))
  · exact Or.inr (Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hon⟩))) hch)

private theorem inNear_t2 {z : Fin M.F} (hz : F.InNear z) (hno : ¬ M.OnCycle F.C z) :
    F.InNear (M.t2 z) := by
  rcases hz with hf | h1 | h2 | h3 | h4
  · obtain ⟨m, hm, bb, rfl⟩ := exists_letterFaceFlag F.hM.1 hf
    have hL := letterFaceLength_eq F.hΩ
    have hm' : m < Ω.length := hL ▸ hm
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
    rcases F.mod_cases m hm' with ⟨d, hd, hdm⟩ | ⟨d, hd, hdm⟩ | ⟨d, hd, hdm⟩ | ⟨d, hd, hdm⟩ |
        ⟨d, hd, hdm⟩ | ⟨d, hd, hdm⟩ | ⟨d, hd, hdm⟩ | ⟨d, hd, hdm⟩
    · exact absurd (hbb_on hdm (F.mem_C_of_arc41 hd)) id
    · exact Or.inr (Or.inl (hbb_ch hd hdm))
    · exact absurd (hbb_on hdm (F.mem_C_of_arc12 hd)) id
    · exact Or.inr (Or.inr (Or.inl (hbb_ch hd hdm)))
    · exact absurd (hbb_on hdm (F.mem_C_of_arc23 hd)) id
    · exact Or.inr (Or.inr (Or.inr (Or.inl (hbb_ch hd hdm))))
    · exact absurd (hbb_on hdm (F.mem_C_of_arc34 hd)) id
    · exact Or.inr (Or.inr (Or.inr (Or.inr (hbb_ch hd hdm))))
  · rcases F.inNear_t2_chord h1 hno F.onCycle_C_of_ch1_Φ with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rcases F.inNear_t2_chord h2 hno F.onCycle_C_of_ch2_Φ with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
  · rcases F.inNear_t2_chord h3 hno F.onCycle_C_of_ch3_Φ with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · rcases F.inNear_t2_chord h4 hno F.onCycle_C_of_ch4_Φ with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

private theorem inNear_of_sameFaceSide {a b : Fin M.F} (h : M.SameFaceSide F.C a b) :
    F.InNear a ↔ F.InNear b := by
  induction h with
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  | rel x y hxy =>
    rcases hxy with hf | ⟨rfl, hno⟩
    · rcases hf with rfl | rfl
      · constructor <;> rintro (h | h | h | h | h)
        · exact Or.inl (h.trans (M.sameFace_t0 _))
        · exact Or.inr (Or.inl (letterOnChosenSide_t0.mpr h))
        · exact Or.inr (Or.inr (Or.inl (letterOnChosenSide_t0.mpr h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (letterOnChosenSide_t0.mpr h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (letterOnChosenSide_t0.mpr h))))
        · exact Or.inl (h.trans (M.sameFace_t0 _).symm)
        · exact Or.inr (Or.inl (letterOnChosenSide_t0.mp h))
        · exact Or.inr (Or.inr (Or.inl (letterOnChosenSide_t0.mp h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (letterOnChosenSide_t0.mp h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (letterOnChosenSide_t0.mp h))))
      · constructor <;> rintro (h | h | h | h | h)
        · exact Or.inl (h.trans (M.sameFace_t1 _))
        · exact Or.inr (Or.inl (letterOnChosenSide_t1.mpr h))
        · exact Or.inr (Or.inr (Or.inl (letterOnChosenSide_t1.mpr h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (letterOnChosenSide_t1.mpr h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (letterOnChosenSide_t1.mpr h))))
        · exact Or.inl (h.trans (M.sameFace_t1 _).symm)
        · exact Or.inr (Or.inl (letterOnChosenSide_t1.mp h))
        · exact Or.inr (Or.inr (Or.inl (letterOnChosenSide_t1.mp h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (letterOnChosenSide_t1.mp h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (letterOnChosenSide_t1.mp h))))
    · refine ⟨fun hx => F.inNear_t2 hx hno, fun hx => ?_⟩
      have hno' : ¬ M.OnCycle F.C (M.t2 x) := fun ⟨c, hc, hse⟩ =>
        hno ⟨c, hc, hse.trans (M.sameEdge_t2 x).symm⟩
      have := F.inNear_t2 hx hno'
      rwa [F.hM.1.t2_t2] at this

private theorem not_inNear_side : ¬ F.InNear F.side := by
  let e0 := M.faceStep^[ch4.i₁] f
  have he0_sf : M.SameFace f e0 := M.toMap.sameFace_faceStep_iterate f ch4.i₁
  have hl0 : M.lab e0 = some (Ω[ch4.i₁]'ch4.hi₁) := by
    rw [letterLab_faceStep F.hM F.hΩ, Nat.mod_eq_of_lt ch4.hi₁, List.getD_eq_getElem _ _ ch4.hi₁]
  have hl1 : M.lab (M.t0 e0) = some (Ω[(ch4.i₁ + 1) % Ω.length]'(Nat.mod_lt _ F.hL_pos)) := by
    rw [letterLab_t0_faceStep F.hM F.hΩ, List.getD_eq_getElem _ _ (Nat.mod_lt _ F.hL_pos)]
  have hmem4 : Ω[ch4.i₁]'ch4.hi₁ ∈ ch4.ν := by
    have h0 := ch4.lab_C ⟨0, by simp [LetterChord.C, ch4.hΦ]⟩
    rw [Fin.getElem_fin] at h0
    have hC0 : ch4.C[0]'(by simp [LetterChord.C, ch4.hΦ]) = ch4.Φ[0]'ch4.hΦ :=
      List.getElem_append_left ch4.hΦ
    have hl0' := (ch4.hlab ⟨0, ch4.hΦ⟩).1
    simp only [Fin.getElem_fin] at hl0'
    rw [hC0, hl0', ch4.hfirst] at h0
    rw [Option.some.inj h0]; exact List.getElem_mem _
  have hdisj_other : ∀ {ch : LetterChord M f Ω}, (∀ v ∈ ch.ν, v ∉ ch4.ν) →
      ¬ onChosenSide M.toMap ch.C ch.side F.side := fun {ch} hd hch => by
    have hno : ¬ M.OnCycle ch.C e0 := fun hon => by
      obtain ⟨v1, hv1, hlv⟩ := ch.lab_onCycle hon
      rw [hl0] at hlv; exact hd v1 hv1 (Option.some.inj hlv ▸ hmem4)
    exact ch.face_not_side he0_sf
      (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hno⟩)) hch)
  rintro (hf | h1 | h2 | h3 | h4)
  · exact F.hf_simple.1 e0 he0_sf hf
  · exact hdisj_other F.ch1_ν_disj_ch4_ν h1
  · exact hdisj_other F.ch2_ν_disj_ch4_ν h2
  · exact hdisj_other F.ch3_ν_disj_ch4_ν h3
  · have hno4 : ¬ M.OnCycle ch4.C e0 := fun ⟨c, hc, hse⟩ => by
      have ht0_in : M.OnCycle ch4.C (M.t0 e0) := ⟨c, hc, hse.trans (M.sameEdge_t0 e0)⟩
      obtain ⟨v, hv, hlv⟩ := ch4.lab_onCycle ht0_in
      rw [hl1] at hlv
      have hv_eq : v = Ω[(ch4.i₁ + 1) % Ω.length]'(Nat.mod_lt _ F.hL_pos) := (Option.some.inj hlv).symm
      subst hv_eq
      have hsum : F.o7 + ch4.steps = Ω.length := F.hsum
      have h1s := F.s41_spec.1; have h2s := F.s12_spec.1; have h3s := F.s23_spec.1; have h4s := F.s34_spec.1
      have hc1s := ch1.steps_spec.1; have hc2s := ch2.steps_spec.1; have hc3s := ch3.steps_spec.1
      have hoff1 : F.off ((ch4.i₁ + 1) % Ω.length) = 1 := F.off_add_mod (by unfold o7 at hsum; wr_omega)
      rcases List.mem_append.mp hv with h | h
      · obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp (List.mem_of_mem_take h)
        by_cases hk0 : k = 0
        · subst hk0; rw [ch4.hfirst] at hkeq
          have := congrArg F.off ((List.Nodup.getElem_inj_iff F.hΩnd).mp hkeq)
          rw [F.off_ch4_i1, hoff1] at this; wr_omega
        by_cases hkl : k = ch4.Φ.length
        · subst hkl; rw [ch4.hlast] at hkeq
          have := congrArg F.off ((List.Nodup.getElem_inj_iff F.hΩnd).mp hkeq)
          rw [F.off_ch4_i2, hoff1] at this; unfold o7 at this; wr_omega
        · exact ch4.hinner k (by wr_omega) (by have := ch4.hlen; wr_omega) (hkeq.symm ▸ List.getElem_mem _)
      · obtain ⟨d, hd, hdeq⟩ := F.mem_arcLabs.mp h
        have := congrArg F.off ((List.Nodup.getElem_inj_iff F.hΩnd).mp hdeq)
        rw [F.off_ch4 hd, hoff1] at this; unfold o7 at this; wr_omega
    exact ch4.face_not_side he0_sf
      (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hno4⟩)) h4)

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
    {w : Fin M.F} (hw : M.lab w = some v) : onChosenSide M.toMap F.C F.side w := by
  obtain ⟨z, hz, hlz⟩ := (NodeMap.splitSide_isNode_iff F.hM F.hχ F.isCycle v).mp hv
  have hzs : onChosenSide M.toMap F.C F.side z := by
    rcases hz with h | h
    · exact h
    · obtain ⟨u, hu, hlu⟩ := F.lab_onCycle h
      rw [hlz] at hlu; exact absurd (Option.some.inj hlu ▸ hu) hvν
  have hoff : ∀ c ∈ F.C, ¬ M.SameVertex c w := fun c hc hsv => by
    obtain ⟨⟨u, hu, hlu⟩, _⟩ := F.lab_mem_C c hc
    rw [letterLab_eq_of_sameVertex F.hM hsv, hw] at hlu
    exact hvν (Option.some.inj hlu ▸ hu)
  exact Relation.EqvGen.trans _ _ _
    (Map.sameFaceSide_of_sameVertex_not_on_cycle F.hM.1 F.isCycle hoff (F.hM.2.2 w z v hw hlz)) hzs

theorem not_farMap_isNode_of_mem_Ω {v : ℕ} (hvΩ : v ∈ Ω) (hvν : v ∉ F.ν) :
    ¬ F.farMap.IsNode v := fun hv => by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hvΩ
  have hlab : M.lab (M.faceStep^[i] f) = some Ω[i] := by
    rw [letterLab_faceStep F.hM F.hΩ, Nat.mod_eq_of_lt hi, List.getD_eq_getElem _ _ hi]
  exact ((F.onChosenSide_iff _).mp (F.farMap_node_off hv hvν hlab)).1
    (M.toMap.sameFace_faceStep_iterate f i)

/-- A label of `f` that is a node of any chord's piece must lie in that chord's `ν`. -/
theorem mem_chord_ν_of_piece_node (ch : LetterChord M f Ω) {v : ℕ} (hvΩ : v ∈ Ω)
    (hv : ch.piece.IsNode v) : v ∈ ch.ν := by
  by_contra hnot
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hvΩ
  have hlab : M.lab (M.faceStep^[i] f) = some Ω[i] := by
    rw [letterLab_faceStep ch.hM ch.hΩ, Nat.mod_eq_of_lt hi, List.getD_eq_getElem _ _ hi]
  exact ch.face_not_side (M.toMap.sameFace_faceStep_iterate f i) (ch.node_off hv hnot hlab)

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
        · refine hnot (F.mem_ν_iff.mpr (Or.inr (Or.inl ⟨k, by wr_omega, by have := ch1.hlen; wr_omega, hkeq⟩)))
      · obtain ⟨d, _, rfl⟩ := F.mem_arcLabs.mp h
        exact F.not_farMap_isNode_of_mem_Ω (List.getElem_mem _) hnot hfar
    · exact ((F.onChosenSide_iff w).mp hsF).2.1 (ch1.node_off hp hv1 hw)
  have hother_ch : ∀ {ch : LetterChord M f Ω}, (∀ u ∈ ch1.ν, u ∉ ch.ν) →
      ∀ {k : ℕ} (_ : 0 < k) (hkm : k ≤ ch.Φ.length), ch.nds[k]'(by have := ch.hlen; wr_omega) = v →
      v ∈ ch1.ν := by
    intro ch hd k hk0 hkm rfl
    by_contra hnot
    have hv_ch : ch.nds[k]'(by have := ch.hlen; wr_omega) ∈ ch.ν := by
      unfold LetterChord.ν
      rcases lt_or_eq_of_le hkm with hlt | rfl
      · exact List.mem_append_left _ (List.mem_iff_getElem.mpr ⟨k, by simp [ch.hlen]; wr_omega, by simp [List.getElem_take]⟩)
      · rw [ch.hlast]
        exact List.mem_append_right _ (F.mem_arcLabs.mpr ⟨0, ch.steps_spec.1, by simp [Nat.mod_eq_of_lt ch.hi₂]⟩)
    obtain ⟨j, hj, hjv⟩ := List.mem_iff_getElem.mp hv_ch
    have hlab := ch.lab_C ⟨j, ch.len_eq.symm ▸ hj⟩
    rw [Fin.getElem_fin, hjv] at hlab
    exact chord_onCycle_not_side hd ⟨_, List.getElem_mem _, M.sameEdge_refl _⟩ (ch1.node_off hp hnot hlab)
  have hv_in_1 : v ∈ ch1.ν := by
    rcases F.mem_ν_iff.mp hv_in_ν with ⟨_, _, rfl⟩ | ⟨k, hk0, hkm, rfl⟩ | ⟨_, _, rfl⟩ |
        ⟨k, hk0, hkm, rfl⟩ | ⟨_, _, rfl⟩ | ⟨k, hk0, hkm, rfl⟩ | ⟨_, _, rfl⟩ | ⟨k, hk0, hkm, rfl⟩
    · exact mem_chord_ν_of_piece_node ch1 (List.getElem_mem _) hp
    · rcases lt_or_eq_of_le hkm with hlt | rfl
      · exact List.mem_append_left _ (List.mem_iff_getElem.mpr ⟨k, by simp [ch1.hlen]; wr_omega, by simp [List.getElem_take]⟩)
      · rw [ch1.hlast]
        exact List.mem_append_right _ (F.mem_arcLabs.mpr ⟨0, ch1.steps_spec.1, by simp [Nat.mod_eq_of_lt ch1.hi₂]⟩)
    · exact mem_chord_ν_of_piece_node ch1 (List.getElem_mem _) hp
    · exact hother_ch F.ch1_ν_disj_ch2_ν hk0 hkm rfl
    · exact mem_chord_ν_of_piece_node ch1 (List.getElem_mem _) hp
    · exact hother_ch F.ch1_ν_disj_ch3_ν hk0 hkm rfl
    · exact mem_chord_ν_of_piece_node ch1 (List.getElem_mem _) hp
    · exact hother_ch F.ch1_ν_disj_ch4_ν hk0 hkm rfl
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
          F.off ch.i₂ = e → e ≠ F.o1 + d → False := by
        intro ch k e hk0 hkm heq hend hne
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

theorem farMap_isNode_rotate4 {v : ℕ} (hfar : F.farMap.IsNode v) : F.rotate4.farMap.IsNode v := by
  have hν_eq : ∀ u, u ∈ F.rotate4.ν ↔ u ∈ F.ν := fun u => by
    rw [F.rotate4.mem_ν_iff, F.mem_ν_iff]
    simp only [s41, s12, s23, s34]
    constructor <;> rintro (h | h | h | h | h | h | h | h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  obtain ⟨z, hz, hlz⟩ := (NodeMap.splitSide_isNode_iff F.hM F.hχ F.isCycle v).mp hfar
  rcases hz with h | h
  · have h' : onChosenSide M.toMap F.rotate4.C F.rotate4.side z := by
      rw [F.rotate4.onChosenSide_iff]; rw [F.onChosenSide_iff] at h; tauto
    exact (NodeMap.splitSide_isNode_iff F.rotate4.hM F.rotate4.hχ F.rotate4.isCycle v).mpr
      ⟨z, Or.inl h', hlz⟩
  · obtain ⟨u, hu, hlu⟩ := F.lab_onCycle h
    rw [hlz] at hlu
    have hvν' : v ∈ F.rotate4.ν := (hν_eq v).mpr (Option.some.inj hlu ▸ hu)
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hvν'
    exact (NodeMap.splitSide_isNode_iff F.rotate4.hM F.rotate4.hχ F.rotate4.isCycle _).mpr
      ⟨F.rotate4.C[j]'(F.rotate4.len_eq.symm ▸ hj), Or.inr ⟨_, List.getElem_mem _, M.sameEdge_refl _⟩,
        F.rotate4.lab_C ⟨j, F.rotate4.len_eq.symm ▸ hj⟩⟩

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

private theorem not_split_across_disj_chords {c : Cell} (ref : CellRefinement M c) (hnd : c.ports.Nodup)
    {cA cB : LetterChord M f Ω} (hd : ∀ v ∈ cA.ν, v ∉ cB.ν)
    (hA : onChosenSide M.toMap cA.C cA.side ref.faceA)
    (hB : onChosenSide M.toMap cB.C cB.side ref.faceB) : False := by
  have hBnotA : ¬ onChosenSide M.toMap cA.C cA.side ref.faceB := fun h => chord_disj_sides hd h hB
  have h2 : c.ports.length = 2 := by
    by_contra hne; rw [ref.faceB_eq_of_ne_two hne] at hBnotA; exact hBnotA hA
  rcases hp : c.ports with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try (simp [hp] at h2)
  have h2' : c.ports.length = 2 := by simp [hp]
  have hab : a ≠ b := by simpa [hp] using hnd
  have ha : a ∈ c.ports := by simp [hp]
  have hb : b ∈ c.ports := by simp [hp]
  have hchA : onChosenSide M.toMap cA.C cA.side (ref.chord a b) :=
    (Map.onChosenSide_of_sameFace (ref.chord_sameFace_faceA a ha b hb hab)).mpr hA
  have ht2B1 : ¬ onChosenSide M.toMap cA.C cA.side (M.t2 (ref.chord a b)) := fun h =>
    hBnotA ((Map.onChosenSide_of_sameFace (ref.chord_t2_faceB_of_two h2' a ha b hb hab)).mp h)
  have ht2B2 : onChosenSide M.toMap cB.C cB.side (M.t2 (ref.chord a b)) :=
    (Map.onChosenSide_of_sameFace (ref.chord_t2_faceB_of_two h2' a ha b hb hab)).mpr hB
  have hchA2 : ¬ onChosenSide M.toMap cB.C cB.side (ref.chord a b) := chord_disj_sides hd hchA
  have hon1 : M.OnCycle cA.C (ref.chord a b) := by
    by_contra hno
    exact ht2B1 (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hno⟩))) hchA)
  have hon2 : M.OnCycle cB.C (ref.chord a b) := by
    by_contra hno
    exact hchA2 (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hno⟩)) ht2B2)
  obtain ⟨v1, hv1, hl1⟩ := cA.lab_onCycle hon1
  obtain ⟨v2, hv2, hl2⟩ := cB.lab_onCycle hon2
  rw [hl1] at hl2; exact hd v1 hv1 (Option.some.inj hl2 ▸ hv2)

/-- Every cell off `f` is kept by one of `ch1, ch2, ch3, ch4`, or has at least one of its two
faces on the far side of `F.C`. -/
theorem cell_classify {c : Cell} (ref : CellRefinement M c) (hnd : c.ports.Nodup)
    (hofA : ¬ M.SameFace ref.faceA f) (hofB : ¬ M.SameFace ref.faceB f) :
    (onChosenSide M.toMap ch1.C ch1.side ref.faceA ∧ onChosenSide M.toMap ch1.C ch1.side ref.faceB) ∨
    (onChosenSide M.toMap ch2.C ch2.side ref.faceA ∧ onChosenSide M.toMap ch2.C ch2.side ref.faceB) ∨
    (onChosenSide M.toMap ch3.C ch3.side ref.faceA ∧ onChosenSide M.toMap ch3.C ch3.side ref.faceB) ∨
    (onChosenSide M.toMap ch4.C ch4.side ref.faceA ∧ onChosenSide M.toMap ch4.C ch4.side ref.faceB) ∨
    (onChosenSide M.toMap F.C F.side ref.faceA ∨ onChosenSide M.toMap F.C F.side ref.faceB) := by
  have hd21 : ∀ v ∈ ch2.ν, v ∉ ch1.ν := fun v h2 h1 => F.ch1_ν_disj_ch2_ν v h1 h2
  have hd31 : ∀ v ∈ ch3.ν, v ∉ ch1.ν := fun v h3 h1 => F.ch1_ν_disj_ch3_ν v h1 h3
  have hd41 : ∀ v ∈ ch4.ν, v ∉ ch1.ν := fun v h4 h1 => F.ch1_ν_disj_ch4_ν v h1 h4
  have hd32 : ∀ v ∈ ch3.ν, v ∉ ch2.ν := fun v h3 h2 => F.ch2_ν_disj_ch3_ν v h2 h3
  have hd42 : ∀ v ∈ ch4.ν, v ∉ ch2.ν := fun v h4 h2 => F.ch2_ν_disj_ch4_ν v h2 h4
  have hd43 : ∀ v ∈ ch4.ν, v ∉ ch3.ν := fun v h4 h3 => F.ch3_ν_disj_ch4_ν v h3 h4
  by_cases hA1 : onChosenSide M.toMap ch1.C ch1.side ref.faceA
  · by_cases hB1 : onChosenSide M.toMap ch1.C ch1.side ref.faceB
    · exact Or.inl ⟨hA1, hB1⟩
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((F.onChosenSide_iff _).mpr ⟨fun h => hofB h.symm, hB1,
        fun h => not_split_across_disj_chords ref hnd F.ch1_ν_disj_ch2_ν hA1 h,
        fun h => not_split_across_disj_chords ref hnd F.ch1_ν_disj_ch3_ν hA1 h,
        fun h => not_split_across_disj_chords ref hnd F.ch1_ν_disj_ch4_ν hA1 h⟩)))))
  by_cases hA2 : onChosenSide M.toMap ch2.C ch2.side ref.faceA
  · by_cases hB2 : onChosenSide M.toMap ch2.C ch2.side ref.faceB
    · exact Or.inr (Or.inl ⟨hA2, hB2⟩)
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((F.onChosenSide_iff _).mpr ⟨fun h => hofB h.symm,
        fun h => not_split_across_disj_chords ref hnd hd21 hA2 h, hB2,
        fun h => not_split_across_disj_chords ref hnd F.ch2_ν_disj_ch3_ν hA2 h,
        fun h => not_split_across_disj_chords ref hnd F.ch2_ν_disj_ch4_ν hA2 h⟩)))))
  by_cases hA3 : onChosenSide M.toMap ch3.C ch3.side ref.faceA
  · by_cases hB3 : onChosenSide M.toMap ch3.C ch3.side ref.faceB
    · exact Or.inr (Or.inr (Or.inl ⟨hA3, hB3⟩))
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((F.onChosenSide_iff _).mpr ⟨fun h => hofB h.symm,
        fun h => not_split_across_disj_chords ref hnd hd31 hA3 h,
        fun h => not_split_across_disj_chords ref hnd hd32 hA3 h, hB3,
        fun h => not_split_across_disj_chords ref hnd F.ch3_ν_disj_ch4_ν hA3 h⟩)))))
  by_cases hA4 : onChosenSide M.toMap ch4.C ch4.side ref.faceA
  · by_cases hB4 : onChosenSide M.toMap ch4.C ch4.side ref.faceB
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hA4, hB4⟩)))
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((F.onChosenSide_iff _).mpr ⟨fun h => hofB h.symm,
        fun h => not_split_across_disj_chords ref hnd hd41 hA4 h,
        fun h => not_split_across_disj_chords ref hnd hd42 hA4 h,
        fun h => not_split_across_disj_chords ref hnd hd43 hA4 h, hB4⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((F.onChosenSide_iff _).mpr ⟨fun h => hofA h.symm, hA1, hA2, hA3, hA4⟩)))))

/-- A `≤ 3`-terminal cell with `faceB` on the far side satisfies `AppearsAround` at `splitIn faceB`.
-/
theorem splitSide_cell_appearsAround_B {c : Cell} (ref : CellRefinement M c)
    (hle : c.ports.length ≤ 3) (hnd : c.ports.Nodup)
    (hB : onChosenSide M.toMap F.C F.side ref.faceB) :
    F.farMap.AppearsAround
      (M.toMap.splitIn F.hM.1 F.hχ F.C F.isCycle F.side ref.faceB (Or.inl hB)) c.ports := by
  refine NodeMap.appearsAround_of_ports_le_three F.farMap_valid hle hnd fun p hp => ?_
  obtain ⟨z, hfz, hlz⟩ := ref.port_in_faceB p hp
  have hz_in : onChosenSide M.toMap F.C F.side z := (Map.onChosenSide_of_sameFace hfz).mpr hB
  refine ⟨M.toMap.splitIn F.hM.1 F.hχ F.C F.isCycle F.side z (Or.inl hz_in), ?_, ?_⟩
  · exact (Map.splitSide_sameFace_inSide F.hM.1 F.hχ F.isCycle
      (by rw [Map.splitOut_splitIn]; exact hB)).mpr
      (by rw [Map.splitOut_splitIn, Map.splitOut_splitIn]; exact hfz.symm)
  · change M.lab (M.toMap.splitOut F.hM.1 F.hχ F.C F.isCycle F.side
      (M.toMap.splitIn F.hM.1 F.hχ F.C F.isCycle F.side z (Or.inl hz_in))) = some p
    rw [Map.splitOut_splitIn]; exact hlz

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
  have hfz : M.SameFace f z := by
    by_contra hnf; exact hfar (F.onChosenSide_of_far hnf h1 h2 h3 h4)
  have hvΩ : v ∈ Ω := by
    have hmem := mem_faceLabs_of_sameFace F.hM hfz hlz
    rw [F.hΩ] at hmem; obtain ⟨w, hw, heq⟩ := List.mem_map.mp hmem
    exact Option.some.inj heq ▸ hw
  obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hvΩ
  have hfrom_far : Ω[m]'hm ∈ F.ν → F.farMap.IsNode (Ω[m]'hm) := fun hν => by
    obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hν
    exact (NodeMap.splitSide_isNode_iff F.hM F.hχ F.isCycle _).mpr
      ⟨F.C[k]'(F.len_eq.symm ▸ hk), Or.inr ⟨_, List.getElem_mem _, M.sameEdge_refl _⟩,
        hkeq ▸ F.lab_C ⟨k, F.len_eq.symm ▸ hk⟩⟩
  have hfrom_ch : ∀ (ch : LetterChord M f Ω), (∃ d < ch.steps, (ch.i₂ + d) % Ω.length = m) →
      ch.piece.IsNode (Ω[m]'hm) := fun ch ⟨d, hd, hdm⟩ => by
    have hν : Ω[m]'hm ∈ ch.ν := List.mem_append_right _ (F.mem_arcLabs.mpr ⟨d, hd, by congr 1⟩)
    obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hν
    exact (NodeMap.splitSide_isNode_iff ch.hM ch.hχ ch.isCycle _).mpr
      ⟨ch.C[k]'(ch.len_eq.symm ▸ hk), Or.inr ⟨_, List.getElem_mem _, M.sameEdge_refl _⟩,
        hkeq ▸ ch.lab_C ⟨k, ch.len_eq.symm ▸ hk⟩⟩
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
