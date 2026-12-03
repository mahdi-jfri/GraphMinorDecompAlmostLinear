module

public import MinorDecomp.Nest.LetterCrossHostFar
import all MinorDecomp.Nest.CycleSplit

/-!
# Far-side split map, nodes, and cell classification (Lemma 10.7, crosscap host)

Continues `LetterCrossHostFar.lean`: characterizes `onChosenSide M.toMap F.C F.side` for a
`TwoChordFar` configuration, builds the split sphere `F.farMap`, proves the node characterizations
(off `F.ν` and intersections with `ch1.piece` / `ch2.piece`), and classifies cells of a
`LetterSource` relative to `ch1`, `ch2`, and `F.C`.
-/

namespace MinorDecomp

@[expose] public section

namespace TwoChordFar

variable {M : NodeMap} {f : Fin M.F} {Ω : List ℕ} {ch1 ch2 : LetterChord M f Ω}
  (F : TwoChordFar ch1 ch2)

/-! ## Exact characterization of the far side -/

/-- The complement of the far side: `f` together with the kept sides of `ch1` and `ch2`. -/
def InNear (_F : TwoChordFar ch1 ch2) (z : Fin M.F) : Prop :=
  M.SameFace f z ∨ onChosenSide M.toMap ch1.C ch1.side z ∨ onChosenSide M.toMap ch2.C ch2.side z

private theorem mem_C_of_arc12 {d : ℕ} (hd : d < F.s12) :
    M.faceStep^[ch2.i₁ + d] f ∈ F.C := by
  unfold C
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_))
  exact List.mem_map.mpr ⟨d, List.mem_range.mpr hd, rfl⟩

private theorem mem_C_of_arc21 {d : ℕ} (hd : d < F.s21) :
    M.faceStep^[ch1.i₁ + d] f ∈ F.C := by
  unfold C
  refine List.mem_append_left _ (List.mem_append_right _ ?_)
  exact List.mem_map.mpr ⟨d, List.mem_range.mpr hd, rfl⟩

private theorem onCycle_C_of_ch1_Φ {z : Fin M.F} {c : Fin M.F} (hc : c ∈ ch1.Φ)
    (hse : M.SameEdge c z) : M.OnCycle F.C z := by
  refine ⟨M.t0 c, ?_, (M.sameEdge_t0 c).symm.trans hse⟩
  unfold C revFlags
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.mpr ⟨c, List.mem_reverse.mpr hc, rfl⟩)))

private theorem onCycle_C_of_ch2_Φ {z : Fin M.F} {c : Fin M.F} (hc : c ∈ ch2.Φ)
    (hse : M.SameEdge c z) : M.OnCycle F.C z := by
  refine ⟨M.t0 c, ?_, (M.sameEdge_t0 c).symm.trans hse⟩
  unfold C revFlags
  exact List.mem_append_right _ (List.mem_map.mpr ⟨c, List.mem_reverse.mpr hc, rfl⟩)

private theorem inNear_t2 {z : Fin M.F} (hz : F.InNear z) (hno : ¬ M.OnCycle F.C z) :
    F.InNear (M.t2 z) := by
  rcases hz with hf | h1 | h2
  · -- `z` is in `f`: partition its corner modulo `Ω.length` into the 4 arcs.
    obtain ⟨m, hm, bb, rfl⟩ := exists_letterFaceFlag F.hM.1 hf
    have hL := letterFaceLength_eq F.hΩ
    have hm' : m < Ω.length := hL ▸ hm
    have hstep_eq : ∀ k, (k % Ω.length = m) → M.faceStep^[k] f = M.faceStep^[m] f := by
      intro k hk
      rw [← M.toMap.faceStep_iterate_mod_faceLength f k, hL, hk]
    rcases F.mod_cases m hm' with ⟨d, hd, hdm⟩ | ⟨d, hd, hdm⟩ | ⟨d, hd, hdm⟩ | ⟨d, hd, hdm⟩
    · exfalso; apply hno
      refine ⟨M.faceStep^[ch2.i₁ + d] f, F.mem_C_of_arc12 hd, ?_⟩
      rw [hstep_eq _ hdm]
      cases bb
      · exact M.sameEdge_refl _
      · exact M.sameEdge_t0 _
    · refine Or.inr (Or.inl ?_)
      have hside := ch1.arc_t2_side d hd
      rw [hstep_eq _ hdm] at hside
      cases bb
      · exact hside
      · change onChosenSide M.toMap ch1.C ch1.side (M.t2 (M.t0 (M.faceStep^[m] f)))
        rw [← F.hM.1.t0_t2]
        exact letterOnChosenSide_t0.mpr hside
    · exfalso; apply hno
      refine ⟨M.faceStep^[ch1.i₁ + d] f, F.mem_C_of_arc21 hd, ?_⟩
      rw [hstep_eq _ hdm]
      cases bb
      · exact M.sameEdge_refl _
      · exact M.sameEdge_t0 _
    · refine Or.inr (Or.inr ?_)
      have hside := ch2.arc_t2_side d hd
      rw [hstep_eq _ hdm] at hside
      cases bb
      · exact hside
      · change onChosenSide M.toMap ch2.C ch2.side (M.t2 (M.t0 (M.faceStep^[m] f)))
        rw [← F.hM.1.t0_t2]
        exact letterOnChosenSide_t0.mpr hside
  · -- `z` is on `ch1`'s kept side.
    by_cases hon : M.OnCycle ch1.C z
    · obtain ⟨c, hc, hse⟩ := hon
      rcases List.mem_append.mp hc with hcΦ | hcarc
      · exact absurd (F.onCycle_C_of_ch1_Φ hcΦ hse) hno
      · obtain ⟨d, _, rfl⟩ := List.mem_map.mp hcarc
        have hsf : M.SameFace f (M.faceStep^[ch1.i₂ + d] f) := M.toMap.sameFace_faceStep_iterate f _
        rcases (Map.sameEdge_iff F.hM.1).mp hse with rfl | rfl | rfl | rfl
        · exact absurd h1 (ch1.face_not_side hsf)
        · exact absurd h1 (ch1.face_not_side (hsf.trans (M.sameFace_t0 _)))
        · exact Or.inl (by rw [F.hM.1.t2_t2]; exact hsf)
        · exact Or.inl (by rw [F.hM.1.t0_t2, F.hM.1.t2_t2]; exact hsf.trans (M.sameFace_t0 _))
    · exact Or.inr (Or.inl (Relation.EqvGen.trans _ _ _
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hon⟩))) h1))
  · -- `z` is on `ch2`'s kept side.
    by_cases hon : M.OnCycle ch2.C z
    · obtain ⟨c, hc, hse⟩ := hon
      rcases List.mem_append.mp hc with hcΦ | hcarc
      · exact absurd (F.onCycle_C_of_ch2_Φ hcΦ hse) hno
      · obtain ⟨d, _, rfl⟩ := List.mem_map.mp hcarc
        have hsf : M.SameFace f (M.faceStep^[ch2.i₂ + d] f) := M.toMap.sameFace_faceStep_iterate f _
        rcases (Map.sameEdge_iff F.hM.1).mp hse with rfl | rfl | rfl | rfl
        · exact absurd h2 (ch2.face_not_side hsf)
        · exact absurd h2 (ch2.face_not_side (hsf.trans (M.sameFace_t0 _)))
        · exact Or.inl (by rw [F.hM.1.t2_t2]; exact hsf)
        · exact Or.inl (by rw [F.hM.1.t0_t2, F.hM.1.t2_t2]; exact hsf.trans (M.sameFace_t0 _))
    · exact Or.inr (Or.inr (Relation.EqvGen.trans _ _ _
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hon⟩))) h2))

private theorem inNear_of_sameFaceSide {a b : Fin M.F} (h : M.SameFaceSide F.C a b) :
    F.InNear a ↔ F.InNear b := by
  induction h with
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  | rel x y hxy =>
    rcases hxy with hf | ⟨rfl, hno⟩
    · rcases hf with rfl | rfl
      · constructor
        · rintro (h | h | h)
          · exact Or.inl (h.trans (M.sameFace_t0 _))
          · exact Or.inr (Or.inl (letterOnChosenSide_t0.mpr h))
          · exact Or.inr (Or.inr (letterOnChosenSide_t0.mpr h))
        · rintro (h | h | h)
          · exact Or.inl (h.trans (M.sameFace_t0 _).symm)
          · exact Or.inr (Or.inl (letterOnChosenSide_t0.mp h))
          · exact Or.inr (Or.inr (letterOnChosenSide_t0.mp h))
      · constructor
        · rintro (h | h | h)
          · exact Or.inl (h.trans (M.sameFace_t1 _))
          · exact Or.inr (Or.inl (letterOnChosenSide_t1.mpr h))
          · exact Or.inr (Or.inr (letterOnChosenSide_t1.mpr h))
        · rintro (h | h | h)
          · exact Or.inl (h.trans (M.sameFace_t1 _).symm)
          · exact Or.inr (Or.inl (letterOnChosenSide_t1.mp h))
          · exact Or.inr (Or.inr (letterOnChosenSide_t1.mp h))
    · refine ⟨fun hx => F.inNear_t2 hx hno, fun hx => ?_⟩
      have hno' : ¬ M.OnCycle F.C (M.t2 x) := fun ⟨c, hc, hse⟩ =>
        hno ⟨c, hc, hse.trans (M.sameEdge_t2 x).symm⟩
      have := F.inNear_t2 hx hno'
      rwa [F.hM.1.t2_t2] at this

private theorem not_inNear_side : ¬ F.InNear F.side := by
  let e0 := M.faceStep^[ch2.i₁] f
  have he0_sf : M.SameFace f e0 := M.toMap.sameFace_faceStep_iterate f ch2.i₁
  have hl0 : M.lab e0 = some (Ω[ch2.i₁]'ch2.hi₁) := by
    rw [letterLab_faceStep F.hM F.hΩ, Nat.mod_eq_of_lt ch2.hi₁, List.getD_eq_getElem _ _ ch2.hi₁]
  have hl1 : M.lab (M.t0 e0) = some (Ω[(ch2.i₁ + 1) % Ω.length]'(Nat.mod_lt _ F.hL_pos)) := by
    rw [letterLab_t0_faceStep F.hM F.hΩ, List.getD_eq_getElem _ _ (Nat.mod_lt _ F.hL_pos)]
  rintro (hf | h1 | h2)
  · exact F.hf_simple.1 e0 he0_sf hf
  · -- `e0` is off `ch1.C`, since `Ω[ch2.i₁] ∉ ch1.ν`.
    have hno1 : ¬ M.OnCycle ch1.C e0 := fun hon => by
      obtain ⟨v1, hv1, hlv⟩ := ch1.lab_onCycle hon
      rw [hl0] at hlv
      have hmem2 : Ω[ch2.i₁]'ch2.hi₁ ∈ ch2.ν := by
        have h0 := ch2.lab_C ⟨0, by simp [LetterChord.C, ch2.hΦ]⟩
        rw [Fin.getElem_fin] at h0
        have hC0 : ch2.C[0]'(by simp [LetterChord.C, ch2.hΦ]) = ch2.Φ[0]'ch2.hΦ :=
          List.getElem_append_left ch2.hΦ
        have hl0' := (ch2.hlab ⟨0, ch2.hΦ⟩).1
        simp only [Fin.getElem_fin] at hl0'
        rw [hC0, hl0', ch2.hfirst] at h0
        rw [Option.some.inj h0]
        exact List.getElem_mem _
      exact F.ch1_ν_disj_ch2_ν hv1 (Option.some.inj hlv ▸ hmem2)
    have hside : M.SameFaceSide ch1.C e0 ch1.side :=
      Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hno1⟩)) h1
    exact ch1.face_not_side he0_sf hside
  · -- `e0` is off `ch2.C`: its other end `Ω[(ch2.i₁ + 1) % L]` is not in `ch2.ν` unless it is `ch2.i₂` (impossible since `s12 + s1 + s21 ≥ 3`).
    have hno2 : ¬ M.OnCycle ch2.C e0 := fun ⟨c, hc, hse⟩ => by
      have ht0_in : M.OnCycle ch2.C (M.t0 e0) := ⟨c, hc, hse.trans (M.sameEdge_t0 e0)⟩
      obtain ⟨v, hv, hlv⟩ := ch2.lab_onCycle ht0_in
      rw [hl1] at hlv
      have hv_eq : v = Ω[(ch2.i₁ + 1) % Ω.length]'(Nat.mod_lt _ F.hL_pos) := (Option.some.inj hlv).symm
      subst hv_eq
      have hsum : F.s12 + ch1.steps + F.s21 + ch2.steps = Ω.length := F.hsum
      have hs12 := F.s12_spec.1; have hs1 := ch1.steps_spec.1
      have hs21 := F.s21_spec.1
      have hoff1 : F.off ((ch2.i₁ + 1) % Ω.length) = 1 := F.off_add_mod (by wr_omega)
      rcases List.mem_append.mp hv with h | h
      · obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp (List.mem_of_mem_take h)
        by_cases hk0 : k = 0
        · subst hk0; rw [ch2.hfirst] at hkeq
          have h0 : F.off ch2.i₁ = 0 := by
            have := F.off_arc12 hs12
            rwa [Nat.add_zero, Nat.mod_eq_of_lt ch2.hi₁] at this
          have hmod := (List.Nodup.getElem_inj_iff F.hΩnd).mp hkeq
          have := congrArg F.off hmod
          rw [h0, hoff1] at this; wr_omega
        by_cases hkl : k = ch2.Φ.length
        · subst hkl; rw [ch2.hlast] at hkeq
          have h0 : F.off ch2.i₂ = F.s12 + ch1.steps + F.s21 := by
            have := F.off_ch2 ch2.steps_spec.1
            rwa [Nat.add_zero, Nat.mod_eq_of_lt ch2.hi₂, Nat.add_zero] at this
          have hmod := (List.Nodup.getElem_inj_iff F.hΩnd).mp hkeq
          have := congrArg F.off hmod
          rw [h0, hoff1] at this; wr_omega
        · exact ch2.hinner k (by wr_omega) (by have := ch2.hlen; wr_omega) (hkeq.symm ▸ List.getElem_mem _)
      · obtain ⟨d, hd, hdeq⟩ := F.mem_arcLabs.mp h
        have hmod := (List.Nodup.getElem_inj_iff F.hΩnd).mp hdeq
        have := congrArg F.off hmod
        rw [F.off_ch2 hd, hoff1] at this; wr_omega
    have hside : M.SameFaceSide ch2.C e0 ch2.side :=
      Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hno2⟩)) h2
    exact ch2.face_not_side he0_sf hside

/-- **Exact characterization of the far side:** a flag lies on `onChosenSide M.toMap F.C F.side`
iff it is off `f` and off the kept sides of both chords. -/
theorem onChosenSide_iff (z : Fin M.F) :
    onChosenSide M.toMap F.C F.side z ↔
      ¬ M.SameFace f z ∧ ¬ onChosenSide M.toMap ch1.C ch1.side z ∧
        ¬ onChosenSide M.toMap ch2.C ch2.side z := by
  have he0_mem : M.faceStep^[ch2.i₁] f ∈ F.C := by
    have := F.mem_C_of_arc12 F.s12_spec.1
    simpa using this
  have hcov := (Map.cycle_two_sides F.hM.1 F.hχ F.isCycle).2.2 _ he0_mem z
  constructor
  · intro hz
    have hnot : ¬ F.InNear z := fun hn =>
      F.not_inNear_side ((F.inNear_of_sameFaceSide hz).mp hn)
    simp only [InNear, not_or] at hnot
    exact ⟨hnot.1, hnot.2.1, hnot.2.2⟩
  · rintro ⟨h1, h2, h3⟩
    rcases hcov with h | h
    · exfalso
      have hn : F.InNear (M.faceStep^[ch2.i₁] f) := Or.inl (M.toMap.sameFace_faceStep_iterate f _)
      have hnz := (F.inNear_of_sameFaceSide h).mpr hn
      rcases hnz with a | a | a
      · exact h1 a
      · exact h2 a
      · exact h3 a
    · exact h

theorem onChosenSide_of_far {z : Fin M.F} (hf : ¬ M.SameFace f z)
    (h1 : ¬ onChosenSide M.toMap ch1.C ch1.side z)
    (h2 : ¬ onChosenSide M.toMap ch2.C ch2.side z) :
    onChosenSide M.toMap F.C F.side z :=
  (F.onChosenSide_iff z).mpr ⟨hf, h1, h2⟩

/-! ## The far-side split sphere and its properties -/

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

/-- A node of `farMap` off `F.ν` has all its flags on the far side of `F.C`. -/
theorem farMap_node_off {v : ℕ} (hv : F.farMap.IsNode v) (hvν : v ∉ F.ν)
    {w : Fin M.F} (hw : M.lab w = some v) : onChosenSide M.toMap F.C F.side w := by
  obtain ⟨z, hz, hlz⟩ := (NodeMap.splitSide_isNode_iff F.hM F.hχ F.isCycle v).mp hv
  have hzs : onChosenSide M.toMap F.C F.side z := by
    rcases hz with h | h
    · exact h
    · obtain ⟨u, hu, hlu⟩ := F.lab_onCycle h
      rw [hlz] at hlu
      exact absurd (Option.some.inj hlu ▸ hu) hvν
  have hoff : ∀ c ∈ F.C, ¬ M.SameVertex c w := by
    intro c hc hsv
    obtain ⟨⟨u, hu, hlu⟩, _⟩ := F.lab_mem_C c hc
    rw [letterLab_eq_of_sameVertex F.hM hsv, hw] at hlu
    exact hvν (Option.some.inj hlu ▸ hu)
  exact Relation.EqvGen.trans _ _ _
    (Map.sameFaceSide_of_sameVertex_not_on_cycle F.hM.1 F.isCycle hoff (F.hM.2.2 w z v hw hlz)) hzs

/-- A label of `f` not in `F.ν` is not a node of `farMap`. -/
theorem not_farMap_isNode_of_mem_Ω {v : ℕ} (hvΩ : v ∈ Ω) (hvν : v ∉ F.ν) :
    ¬ F.farMap.IsNode v := by
  intro hv
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hvΩ
  have hlab : M.lab (M.faceStep^[i] f) = some Ω[i] := by
    rw [letterLab_faceStep F.hM F.hΩ, Nat.mod_eq_of_lt hi, List.getD_eq_getElem _ _ hi]
  have hside := F.farMap_node_off hv hvν hlab
  exact ((F.onChosenSide_iff _).mp hside).1 (M.toMap.sameFace_faceStep_iterate f i)

/-- A label of `f` that is a node of `ch1.piece` must lie in `ch1.ν`. -/
theorem mem_ch1_ν_of_piece_node (F : TwoChordFar ch1 ch2) {v : ℕ} (hvΩ : v ∈ Ω) (hv : ch1.piece.IsNode v) : v ∈ ch1.ν := by
  by_contra hnot
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hvΩ
  have hlab : M.lab (M.faceStep^[i] f) = some Ω[i] := by
    rw [letterLab_faceStep F.hM F.hΩ, Nat.mod_eq_of_lt hi, List.getD_eq_getElem _ _ hi]
  exact ch1.face_not_side (M.toMap.sameFace_faceStep_iterate f i) (ch1.node_off hv hnot hlab)

/-- A label of `f` that is a node of `ch2.piece` must lie in `ch2.ν`. -/
theorem mem_ch2_ν_of_piece_node (F : TwoChordFar ch1 ch2) {v : ℕ} (hvΩ : v ∈ Ω) (hv : ch2.piece.IsNode v) : v ∈ ch2.ν := by
  by_contra hnot
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hvΩ
  have hlab : M.lab (M.faceStep^[i] f) = some Ω[i] := by
    rw [letterLab_faceStep F.hM F.hΩ, Nat.mod_eq_of_lt hi, List.getD_eq_getElem _ _ hi]
  exact ch2.face_not_side (M.toMap.sameFace_faceStep_iterate f i) (ch2.node_off hv hnot hlab)

/-- A node common to `farMap` and `ch1.piece` lies on `ch1.nds`. -/
theorem mem_ch1_nds_of_far_and_piece {v : ℕ} (hfar : F.farMap.IsNode v) (hp : ch1.piece.IsNode v) :
    v ∈ ch1.nds := by
  have hv_in_ν : v ∈ F.ν := by
    by_contra hnot
    obtain ⟨w, hw⟩ := F.farMap_isNode_imp hfar
    have hsF := F.farMap_node_off hfar hnot hw
    by_cases hv1 : v ∈ ch1.ν
    · -- `v ∈ ch1.ν` and `v ∉ F.ν`, so `v` is strictly inside `ch1`'s arc (a label of `f`), impossible.
      rcases List.mem_append.mp hv1 with h | h
      · obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp (List.mem_of_mem_take h)
        by_cases hk0 : k = 0
        · subst hk0; rw [ch1.hfirst] at hkeq
          refine hnot (F.mem_ν_iff.mpr (Or.inr (Or.inr (Or.inl ⟨0, F.s21_spec.1, ?_⟩))))
          simpa [Nat.mod_eq_of_lt ch1.hi₁] using hkeq
        · refine hnot (F.mem_ν_iff.mpr (Or.inr (Or.inl ⟨k, by wr_omega, by have := ch1.hlen; wr_omega, hkeq⟩)))
      · obtain ⟨d, hd, rfl⟩ := F.mem_arcLabs.mp h
        exact F.not_farMap_isNode_of_mem_Ω (List.getElem_mem _) hnot hfar
    · exact ((F.onChosenSide_iff w).mp hsF).2.1 (ch1.node_off hp hv1 hw)
  have hv_in_1 : v ∈ ch1.ν := by
    by_contra hnot
    obtain ⟨w, hw⟩ := F.farMap_isNode_imp hfar
    have hs1 := ch1.node_off hp hnot hw
    -- `v ∈ F.ν` and `v ∉ ch1.ν`: check the 4 parts of `F.ν`.
    rcases F.mem_ν_iff.mp hv_in_ν with ⟨d, hd, rfl⟩ | ⟨k, hk0, hkm, rfl⟩ | ⟨d, hd, rfl⟩ | ⟨k, hk0, hkm, rfl⟩
    · exact F.mem_ch1_ν_of_piece_node (List.getElem_mem _) hp |> fun h => hnot h
    · rcases lt_or_eq_of_le hkm with hlt | rfl
      · exact hnot (List.mem_append_left _ (List.mem_iff_getElem.mpr ⟨k, by simp [ch1.hlen]; wr_omega,
          by simp [List.getElem_take]⟩))
      · rw [ch1.hlast] at hnot
        exact hnot (List.mem_append_right _ (F.mem_arcLabs.mpr ⟨0, ch1.steps_spec.1,
          by simp [Nat.mod_eq_of_lt ch1.hi₂]⟩))
    · exact F.mem_ch1_ν_of_piece_node (List.getElem_mem _) hp |> fun h => hnot h
    · -- `v ∈ ch2.nds`, so `v ∈ ch2.ν` (or `v = Ω[ch2.i₂]` which is in `ch2.ν`), so `v` is on `ch2.C` -> not `ch1`'s side!
      have hv2 : ch2.nds[k]'(by have := ch2.hlen; wr_omega) ∈ ch2.ν := by
        unfold LetterChord.ν
        rcases lt_or_eq_of_le hkm with hlt | rfl
        · exact List.mem_append_left _ (List.mem_iff_getElem.mpr ⟨k, by simp [ch2.hlen]; wr_omega,
            by simp [List.getElem_take]⟩)
        · rw [ch2.hlast]
          exact List.mem_append_right _ (F.mem_arcLabs.mpr ⟨0, ch2.steps_spec.1,
            by simp [Nat.mod_eq_of_lt ch2.hi₂]⟩)
      obtain ⟨j, hj, hjv⟩ := List.mem_iff_getElem.mp hv2
      have hlab := ch2.lab_C ⟨j, ch2.len_eq.symm ▸ hj⟩
      rw [Fin.getElem_fin, hjv] at hlab
      exact F.ch2_onCycle_not_ch1_side ⟨_, List.getElem_mem _, M.sameEdge_refl _⟩
        (ch1.node_off hp hnot hlab)
  -- Now `v ∈ F.ν ∩ ch1.ν`, which is `ch1.nds`.
  rcases List.mem_append.mp hv_in_1 with h | h
  · exact List.mem_of_mem_take h
  · obtain ⟨d, hd, rfl⟩ := F.mem_arcLabs.mp h
    by_cases hd0 : d = 0
    · subst hd0
      simp only [Nat.add_zero, Nat.mod_eq_of_lt ch1.hi₂, ← ch1.hlast]
      exact List.getElem_mem _
    · exfalso
      -- `0 < d < ch1.steps`, so `Ω[(ch1.i₂ + d) % L] ∉ F.ν`.
      have ho := F.off_ch1 hd
      rcases F.mem_ν_iff.mp hv_in_ν with ⟨d', hd', heq⟩ | ⟨k, hk0, hkm, heq⟩ | ⟨d', hd', heq⟩ | ⟨k, hk0, hkm, heq⟩
      · have := congrArg F.off ((List.Nodup.getElem_inj_iff F.hΩnd).mp heq)
        rw [F.off_arc12 hd', ho] at this; wr_omega
      · rcases lt_or_eq_of_le hkm with hlt | rfl
        · exact ch1.hinner k hk0 hlt (heq ▸ List.getElem_mem _)
        · rw [ch1.hlast] at heq
          have h0 : F.off ch1.i₂ = F.s12 := by
            have := F.off_ch1 ch1.steps_spec.1
            rwa [Nat.add_zero, Nat.mod_eq_of_lt ch1.hi₂, Nat.add_zero] at this
          have := congrArg F.off ((List.Nodup.getElem_inj_iff F.hΩnd).mp heq)
          rw [h0, ho] at this; wr_omega
      · have := congrArg F.off ((List.Nodup.getElem_inj_iff F.hΩnd).mp heq)
        rw [F.off_arc21 hd', ho] at this; wr_omega
      · rcases lt_or_eq_of_le hkm with hlt | rfl
        · exact ch2.hinner k hk0 hlt (heq ▸ List.getElem_mem _)
        · rw [ch2.hlast] at heq
          have h0 : F.off ch2.i₂ = F.s12 + ch1.steps + F.s21 := by
            have := F.off_ch2 ch2.steps_spec.1
            rwa [Nat.add_zero, Nat.mod_eq_of_lt ch2.hi₂, Nat.add_zero] at this
          have := congrArg F.off ((List.Nodup.getElem_inj_iff F.hΩnd).mp heq)
          rw [h0, ho] at this
          have := F.s21_spec.1; wr_omega

/-- Symmetric version: a node common to `farMap` and `ch2.piece` lies on `ch2.nds`. -/
theorem mem_ch2_nds_of_far_and_piece {v : ℕ} (hfar : F.farMap.IsNode v) (hp : ch2.piece.IsNode v) :
    v ∈ ch2.nds := by
  -- Build the swapped `TwoChordFar ch2 ch1` and transfer.
  have hF' : TwoChordFar ch2 ch1 :=
    ⟨F.hf_simple, fun w hw2 hw1 => F.hdisj w hw1 hw2, by have := F.hsum; wr_omega⟩
  -- `hF'.farMap.IsNode v` iff `F.farMap.IsNode v`: both have the exact same far side and labels.
  have hν_eq : ∀ u, u ∈ hF'.ν ↔ u ∈ F.ν := fun u => by
    rw [hF'.mem_ν_iff, F.mem_ν_iff]
    simp only [s12, s21]
    constructor <;> rintro (h | h | h | h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  have hside_eq : ∀ z, onChosenSide M.toMap hF'.C hF'.side z ↔ onChosenSide M.toMap F.C F.side z :=
    fun z => by
      rw [hF'.onChosenSide_iff, F.onChosenSide_iff]
      tauto
  have hfar' : hF'.farMap.IsNode v := by
    obtain ⟨z, hz, hlz⟩ := (NodeMap.splitSide_isNode_iff F.hM F.hχ F.isCycle v).mp hfar
    rcases hz with h | h
    · exact (NodeMap.splitSide_isNode_iff hF'.hM hF'.hχ hF'.isCycle v).mpr
        ⟨z, Or.inl ((hside_eq z).mpr h), hlz⟩
    · obtain ⟨u, hu, hlu⟩ := F.lab_onCycle h
      rw [hlz] at hlu
      have hvν' : v ∈ hF'.ν := (hν_eq v).mpr (Option.some.inj hlu ▸ hu)
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hvν'
      exact (NodeMap.splitSide_isNode_iff hF'.hM hF'.hχ hF'.isCycle _).mpr
        ⟨hF'.C[j]'(hF'.len_eq.symm ▸ hj), Or.inr ⟨_, List.getElem_mem _, M.sameEdge_refl _⟩,
          hF'.lab_C ⟨j, hF'.len_eq.symm ▸ hj⟩⟩
  exact hF'.mem_ch1_nds_of_far_and_piece hfar' hp

/-- Every cell off `f` is either kept by `ch1`, kept by `ch2`, or has at least one of its two faces
on the far side of `F.C`. -/
theorem cell_classify {c : Cell} (ref : CellRefinement M c)
    (hnd : c.ports.Nodup)
    (hofA : ¬ M.SameFace ref.faceA f) (hofB : ¬ M.SameFace ref.faceB f) :
    (onChosenSide M.toMap ch1.C ch1.side ref.faceA ∧ onChosenSide M.toMap ch1.C ch1.side ref.faceB) ∨
    (onChosenSide M.toMap ch2.C ch2.side ref.faceA ∧ onChosenSide M.toMap ch2.C ch2.side ref.faceB) ∨
    (onChosenSide M.toMap F.C F.side ref.faceA ∨ onChosenSide M.toMap F.C F.side ref.faceB) := by
  by_cases hA1 : onChosenSide M.toMap ch1.C ch1.side ref.faceA
  · by_cases hB1 : onChosenSide M.toMap ch1.C ch1.side ref.faceB
    · exact Or.inl ⟨hA1, hB1⟩
    · by_cases hB2 : onChosenSide M.toMap ch2.C ch2.side ref.faceB
      · exfalso
        -- `faceA` on `ch1`'s side and `faceB` on `ch2`'s side is impossible: their shared chord edge
        -- would lie on both `ch1.C` and `ch2.C`.
        have h2 : c.ports.length = 2 := by
          by_contra hne
          rw [ref.faceB_eq_of_ne_two hne] at hB1
          exact hB1 hA1
        rcases hp : c.ports with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try (simp [hp] at h2)
        have h2' : c.ports.length = 2 := by simp [hp]
        have hab : a ≠ b := by simpa [hp] using hnd
        have ha : a ∈ c.ports := by simp [hp]
        have hb : b ∈ c.ports := by simp [hp]
        have hchA : onChosenSide M.toMap ch1.C ch1.side (ref.chord a b) :=
          (Map.onChosenSide_of_sameFace (ref.chord_sameFace_faceA a ha b hb hab)).mpr hA1
        have ht2B1 : ¬ onChosenSide M.toMap ch1.C ch1.side (M.t2 (ref.chord a b)) := fun h =>
          hB1 ((Map.onChosenSide_of_sameFace (ref.chord_t2_faceB_of_two h2' a ha b hb hab)).mp h)
        have ht2B2 : onChosenSide M.toMap ch2.C ch2.side (M.t2 (ref.chord a b)) :=
          (Map.onChosenSide_of_sameFace (ref.chord_t2_faceB_of_two h2' a ha b hb hab)).mpr hB2
        have hchA2 : ¬ onChosenSide M.toMap ch2.C ch2.side (ref.chord a b) := F.disj_sides hchA
        have hon1 : M.OnCycle ch1.C (ref.chord a b) := by
          by_contra hno
          exact ht2B1 (Relation.EqvGen.trans _ _ _
            (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hno⟩))) hchA)
        have hon2 : M.OnCycle ch2.C (ref.chord a b) := by
          by_contra hno
          exact hchA2 (Relation.EqvGen.trans _ _ _
            (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hno⟩)) ht2B2)
        obtain ⟨v1, hv1, hl1⟩ := ch1.lab_onCycle hon1
        obtain ⟨v2, hv2, hl2⟩ := ch2.lab_onCycle hon2
        rw [hl1] at hl2
        exact F.ch1_ν_disj_ch2_ν hv1 (Option.some.inj hl2 ▸ hv2)
      · exact Or.inr (Or.inr (Or.inr ((F.onChosenSide_iff _).mpr ⟨fun h => hofB h.symm, hB1, hB2⟩)))
  · by_cases hA2 : onChosenSide M.toMap ch2.C ch2.side ref.faceA
    · by_cases hB2 : onChosenSide M.toMap ch2.C ch2.side ref.faceB
      · exact Or.inr (Or.inl ⟨hA2, hB2⟩)
      · by_cases hB1 : onChosenSide M.toMap ch1.C ch1.side ref.faceB
        · exfalso
          have h2 : c.ports.length = 2 := by
            by_contra hne
            rw [ref.faceB_eq_of_ne_two hne] at hB2
            exact hB2 hA2
          rcases hp : c.ports with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try (simp [hp] at h2)
          have h2' : c.ports.length = 2 := by simp [hp]
          have hab : a ≠ b := by simpa [hp] using hnd
          have ha : a ∈ c.ports := by simp [hp]
          have hb : b ∈ c.ports := by simp [hp]
          have hchA : onChosenSide M.toMap ch2.C ch2.side (ref.chord a b) :=
            (Map.onChosenSide_of_sameFace (ref.chord_sameFace_faceA a ha b hb hab)).mpr hA2
          have ht2B2 : ¬ onChosenSide M.toMap ch2.C ch2.side (M.t2 (ref.chord a b)) := fun h =>
            hB2 ((Map.onChosenSide_of_sameFace (ref.chord_t2_faceB_of_two h2' a ha b hb hab)).mp h)
          have ht2B1 : onChosenSide M.toMap ch1.C ch1.side (M.t2 (ref.chord a b)) :=
            (Map.onChosenSide_of_sameFace (ref.chord_t2_faceB_of_two h2' a ha b hb hab)).mpr hB1
          have hchA1 : ¬ onChosenSide M.toMap ch1.C ch1.side (ref.chord a b) := fun h =>
            F.disj_sides h hchA
          have hon2 : M.OnCycle ch2.C (ref.chord a b) := by
            by_contra hno
            exact ht2B2 (Relation.EqvGen.trans _ _ _
              (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hno⟩))) hchA)
          have hon1 : M.OnCycle ch1.C (ref.chord a b) := by
            by_contra hno
            exact hchA1 (Relation.EqvGen.trans _ _ _
              (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hno⟩)) ht2B1)
          obtain ⟨v1, hv1, hl1⟩ := ch1.lab_onCycle hon1
          obtain ⟨v2, hv2, hl2⟩ := ch2.lab_onCycle hon2
          rw [hl1] at hl2
          exact F.ch1_ν_disj_ch2_ν hv1 (Option.some.inj hl2 ▸ hv2)
        · exact Or.inr (Or.inr (Or.inr ((F.onChosenSide_iff _).mpr ⟨fun h => hofB h.symm, hB1, hB2⟩)))
    · exact Or.inr (Or.inr (Or.inl ((F.onChosenSide_iff _).mpr ⟨fun h => hofA h.symm, hA1, hA2⟩)))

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

end TwoChordFar

end

end MinorDecomp
