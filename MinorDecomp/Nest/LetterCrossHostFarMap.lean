module

public import MinorDecomp.Nest.LetterCrossHostFar
import all MinorDecomp.Nest.CycleSplit
import MinorDecomp.Wram.FastArithHook

/-!
# Far-side split map, nodes, and cell classification (Lemma 10.7, crosscap host)

Continues `LetterCrossHostFar.lean`: characterizes `onChosenSide M.toMap F.C F.side` for a
`TwoChordFar` configuration, builds the split sphere `F.farMap`, proves the node characterizations
(off `F.ν` and intersections with `ch1.piece` / `ch2.piece`), and classifies cells of a
`LetterSource` relative to `ch1`, `ch2`, and `F.C`. Also provides shared far-side helpers reused
by `LetterHandleHostFarMap`.
-/

namespace MinorDecomp

@[expose] public section

/-! ## Shared far-side helpers (crosscap & handle hosts) -/

theorem letterFar_inNear_t2_chord {M : NodeMap} {f : Fin M.F} {Ω : List ℕ}
    {C : List (Fin M.F)} {ch : LetterChord M f Ω} {z : Fin M.F}
    (hch : onChosenSide M.toMap ch.C ch.side z) (hno : ¬ M.OnCycle C z)
    (hΦ : ∀ {c}, c ∈ ch.Φ → M.SameEdge c z → M.OnCycle C z) :
    M.SameFace f (M.t2 z) ∨ onChosenSide M.toMap ch.C ch.side (M.t2 z) := by
  by_cases hon : M.OnCycle ch.C z
  · obtain ⟨c, hc, hse⟩ := hon
    rcases List.mem_append.mp hc with hcΦ | hcarc
    · exact absurd (hΦ hcΦ hse) hno
    · obtain ⟨d, _, rfl⟩ := List.mem_map.mp hcarc
      have hsf : M.SameFace f (M.faceStep^[ch.i₂ + d] f) := M.toMap.sameFace_faceStep_iterate f _
      rcases (Map.sameEdge_iff ch.hM.1).mp hse with rfl | rfl | rfl | rfl
      · exact absurd hch (ch.face_not_side hsf)
      · exact absurd hch (ch.face_not_side (hsf.trans (M.sameFace_t0 _)))
      · exact Or.inl (by rw [ch.hM.1.t2_t2]; exact hsf)
      · exact Or.inl (by rw [ch.hM.1.t0_t2, ch.hM.1.t2_t2]; exact hsf.trans (M.sameFace_t0 _))
  · exact Or.inr (Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hon⟩))) hch)

theorem letterFar_inNear_of_sameFaceSide {M : NodeMap} (hM : M.IsValid)
    {C : List (Fin M.F)} {P : Fin M.F → Prop}
    (ht0 : ∀ x, P x ↔ P (M.t0 x)) (ht1 : ∀ x, P x ↔ P (M.t1 x))
    (ht2 : ∀ x, P x → ¬ M.OnCycle C x → P (M.t2 x))
    {a b : Fin M.F} (h : M.SameFaceSide C a b) : P a ↔ P b := by
  induction h with
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  | rel x y hxy =>
    rcases hxy with (rfl | rfl) | ⟨rfl, hno⟩
    · exact ht0 x
    · exact ht1 x
    · refine ⟨fun hx => ht2 x hx hno, fun hx => ?_⟩
      have hno' : ¬ M.OnCycle C (M.t2 x) := fun ⟨c, hc, hse⟩ =>
        hno ⟨c, hc, hse.trans (M.sameEdge_t2 x).symm⟩
      have := ht2 (M.t2 x) hx hno'
      rwa [hM.1.t2_t2] at this

theorem letterFar_not_onChosenSide_other {M : NodeMap} {f : Fin M.F} {Ω : List ℕ}
    {ch0 ch : LetterChord M f Ω} (hd : ∀ v ∈ ch.ν, v ∉ ch0.ν) :
    ¬ onChosenSide M.toMap ch.C ch.side (M.t2 (M.faceStep^[ch0.i₁] f)) := fun hch => by
  let e0 := M.faceStep^[ch0.i₁] f
  have hl0 : M.lab e0 = some (Ω[ch0.i₁]'ch0.hi₁) := by
    rw [letterLab_faceStep ch0.hM ch0.hΩ, Nat.mod_eq_of_lt ch0.hi₁, List.getD_eq_getElem _ _ ch0.hi₁]
  have hmem0 : Ω[ch0.i₁]'ch0.hi₁ ∈ ch0.ν := by
    have h0 := ch0.lab_C ⟨0, by simp [LetterChord.C, ch0.hΦ]⟩
    rw [Fin.getElem_fin] at h0
    have hC0 : ch0.C[0]'(by simp [LetterChord.C, ch0.hΦ]) = ch0.Φ[0]'ch0.hΦ :=
      List.getElem_append_left ch0.hΦ
    have hl0' := (ch0.hlab ⟨0, ch0.hΦ⟩).1
    simp only [Fin.getElem_fin] at hl0'
    rw [hC0, hl0', ch0.hfirst] at h0
    rw [Option.some.inj h0]; exact List.getElem_mem _
  have hno : ¬ M.OnCycle ch.C e0 := fun hon => by
    obtain ⟨v1, hv1, hlv⟩ := ch.lab_onCycle hon
    rw [hl0] at hlv; exact hd v1 hv1 (Option.some.inj hlv ▸ hmem0)
  exact ch.face_not_side (M.toMap.sameFace_faceStep_iterate f ch0.i₁)
    (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hno⟩)) hch)

theorem letterFar_not_onChosenSide_self {M : NodeMap} {f : Fin M.F} {Ω : List ℕ}
    {ch0 : LetterChord M f Ω} (hΩnd : Ω.Nodup) (hL_pos : 0 < Ω.length)
    (off : ℕ → ℕ) (hoff1 : off ((ch0.i₁ + 1) % Ω.length) = 1)
    (hi1 : off ch0.i₁ ≠ 1) (hi2 : off ch0.i₂ ≠ 1)
    (harc : ∀ d < ch0.steps, off ((ch0.i₂ + d) % Ω.length) ≠ 1) :
    ¬ onChosenSide M.toMap ch0.C ch0.side (M.t2 (M.faceStep^[ch0.i₁] f)) := fun hch => by
  let e0 := M.faceStep^[ch0.i₁] f
  have hno : ¬ M.OnCycle ch0.C e0 := fun ⟨c, hc, hse⟩ => by
    obtain ⟨v, hv, hlv⟩ := ch0.lab_onCycle ⟨c, hc, hse.trans (M.sameEdge_t0 e0)⟩
    have hl1 : M.lab (M.t0 e0) = some (Ω[(ch0.i₁ + 1) % Ω.length]'(Nat.mod_lt _ hL_pos)) := by
      rw [letterLab_t0_faceStep ch0.hM ch0.hΩ, List.getD_eq_getElem _ _ (Nat.mod_lt _ hL_pos)]
    rw [hl1] at hlv
    have hv_eq : v = Ω[(ch0.i₁ + 1) % Ω.length]'(Nat.mod_lt _ hL_pos) := (Option.some.inj hlv).symm
    subst hv_eq
    rcases List.mem_append.mp hv with h | h
    · obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp (List.mem_of_mem_take h)
      by_cases hk0 : k = 0
      · subst hk0; rw [ch0.hfirst] at hkeq
        exact hi1 (by have := congrArg off ((List.Nodup.getElem_inj_iff hΩnd).mp hkeq); rwa [hoff1] at this)
      by_cases hkl : k = ch0.Φ.length
      · subst hkl; rw [ch0.hlast] at hkeq
        exact hi2 (by have := congrArg off ((List.Nodup.getElem_inj_iff hΩnd).mp hkeq); rwa [hoff1] at this)
      · exact ch0.hinner k (by wr_omega) (by have := ch0.hlen; wr_omega) (hkeq.symm ▸ List.getElem_mem _)
    · obtain ⟨d, hd, hdeq⟩ := (letterFar_mem_arcLabs hL_pos).mp h
      exact harc d hd (by have := congrArg off ((List.Nodup.getElem_inj_iff hΩnd).mp hdeq); rwa [hoff1] at this)
  exact ch0.face_not_side (M.toMap.sameFace_faceStep_iterate f ch0.i₁)
    (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hno⟩)) hch)

theorem letterFar_splitSide_node_off {M : NodeMap} (hM : M.IsValid) (hχ : M.eulerChar = 2)
    {C : List (Fin M.F)} (hC : M.IsCycle C) {side : Fin M.F} {ν : List ℕ}
    (hlabC : ∀ c ∈ C, (∃ v ∈ ν, M.lab c = some v) ∧ (∃ v ∈ ν, M.lab (M.t0 c) = some v))
    (hlabOn : ∀ {z}, M.OnCycle C z → ∃ v ∈ ν, M.lab z = some v)
    {v : ℕ} (hv : (M.splitSide hM hχ C hC side).IsNode v) (hvν : v ∉ ν)
    {w : Fin M.F} (hw : M.lab w = some v) : onChosenSide M.toMap C side w := by
  obtain ⟨z, hz, hlz⟩ := (NodeMap.splitSide_isNode_iff hM hχ hC v).mp hv
  have hzs : onChosenSide M.toMap C side z := by
    rcases hz with h | h
    · exact h
    · obtain ⟨u, hu, hlu⟩ := hlabOn h
      rw [hlz] at hlu; exact absurd (Option.some.inj hlu ▸ hu) hvν
  have hoff : ∀ c ∈ C, ¬ M.SameVertex c w := fun c hc hsv => by
    obtain ⟨⟨u, hu, hlu⟩, _⟩ := hlabC c hc
    rw [letterLab_eq_of_sameVertex hM hsv, hw] at hlu
    exact hvν (Option.some.inj hlu ▸ hu)
  exact Relation.EqvGen.trans _ _ _
    (Map.sameFaceSide_of_sameVertex_not_on_cycle hM.1 hC hoff (hM.2.2 w z v hw hlz)) hzs

theorem letterFar_splitSide_isNode_of_mem_ν {M : NodeMap} (hM : M.IsValid) (hχ : M.eulerChar = 2)
    {C : List (Fin M.F)} (hC : M.IsCycle C) {side : Fin M.F} {ν : List ℕ}
    (hlen : C.length = ν.length)
    (hlabC : ∀ i : Fin C.length, M.lab C[i] = some (ν[i.1]'(hlen ▸ i.2)))
    {v : ℕ} (hv : v ∈ ν) : (M.splitSide hM hχ C hC side).IsNode v := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
  exact (NodeMap.splitSide_isNode_iff hM hχ hC _).mpr
    ⟨C[j]'(hlen.symm ▸ hj), Or.inr ⟨_, List.getElem_mem _, M.sameEdge_refl _⟩,
      hlabC ⟨j, hlen.symm ▸ hj⟩⟩

theorem letterFar_splitSide_isNode_of_eq {M : NodeMap} (hM : M.IsValid) (hχ : M.eulerChar = 2)
    {C₁ C₂ : List (Fin M.F)} (hC₁ : M.IsCycle C₁) (hC₂ : M.IsCycle C₂)
    {s₁ s₂ : Fin M.F} {ν₁ ν₂ : List ℕ} (hlen₂ : C₂.length = ν₂.length)
    (hlabOn₁ : ∀ {z}, M.OnCycle C₁ z → ∃ v ∈ ν₁, M.lab z = some v)
    (hlabC₂ : ∀ i : Fin C₂.length, M.lab C₂[i] = some (ν₂[i.1]'(hlen₂ ▸ i.2)))
    (hν_sub : ∀ u, u ∈ ν₁ → u ∈ ν₂)
    (hside_sub : ∀ z, onChosenSide M.toMap C₁ s₁ z → onChosenSide M.toMap C₂ s₂ z)
    {v : ℕ} (hv : (M.splitSide hM hχ C₁ hC₁ s₁).IsNode v) :
    (M.splitSide hM hχ C₂ hC₂ s₂).IsNode v := by
  obtain ⟨z, hz, hlz⟩ := (NodeMap.splitSide_isNode_iff hM hχ hC₁ v).mp hv
  rcases hz with h | h
  · exact (NodeMap.splitSide_isNode_iff hM hχ hC₂ v).mpr ⟨z, Or.inl (hside_sub z h), hlz⟩
  · obtain ⟨u, hu, hlu⟩ := hlabOn₁ h
    rw [hlz] at hlu
    exact letterFar_splitSide_isNode_of_mem_ν hM hχ hC₂ hlen₂ hlabC₂ (hν_sub v (Option.some.inj hlu ▸ hu))

theorem letterFar_mem_chord_ν_of_piece_node {M : NodeMap} {f : Fin M.F} {Ω : List ℕ}
    (ch : LetterChord M f Ω) {v : ℕ} (hvΩ : v ∈ Ω) (hv : ch.piece.IsNode v) : v ∈ ch.ν := by
  by_contra hnot
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hvΩ
  have hlab : M.lab (M.faceStep^[i] f) = some Ω[i] := by
    rw [letterLab_faceStep ch.hM ch.hΩ, Nat.mod_eq_of_lt hi, List.getD_eq_getElem _ _ hi]
  exact ch.face_not_side (M.toMap.sameFace_faceStep_iterate f i) (ch.node_off hv hnot hlab)

theorem letterFar_chord_nds_mem_ν {M : NodeMap} {f : Fin M.F} {Ω : List ℕ}
    (ch : LetterChord M f Ω) (hL_pos : 0 < Ω.length) {k : ℕ} (hkm : k ≤ ch.Φ.length) :
    ch.nds[k]'(by have := ch.hlen; wr_omega) ∈ ch.ν := by
  unfold LetterChord.ν
  rcases lt_or_eq_of_le hkm with hlt | rfl
  · exact List.mem_append_left _ (List.mem_iff_getElem.mpr ⟨k, by simp [ch.hlen]; wr_omega,
      by simp [List.getElem_take]⟩)
  · rw [ch.hlast]
    exact List.mem_append_right _ ((letterFar_mem_arcLabs hL_pos).mpr ⟨0, ch.steps_spec.1,
      by simp [Nat.mod_eq_of_lt ch.hi₂]⟩)

theorem letterFar_other_chord_mem_ν {M : NodeMap} {f : Fin M.F} {Ω : List ℕ}
    {ch1 ch : LetterChord M f Ω} (hL_pos : 0 < Ω.length) (hd : ∀ u ∈ ch1.ν, u ∉ ch.ν)
    {k : ℕ} (hkm : k ≤ ch.Φ.length) {v : ℕ}
    (heq : ch.nds[k]'(by have := ch.hlen; wr_omega) = v) (hp : ch1.piece.IsNode v) :
    v ∈ ch1.ν := by
  subst heq; by_contra hnot
  obtain ⟨j, hj, hjv⟩ := List.mem_iff_getElem.mp (letterFar_chord_nds_mem_ν ch hL_pos hkm)
  have hlab := ch.lab_C ⟨j, ch.len_eq.symm ▸ hj⟩
  rw [Fin.getElem_fin, hjv] at hlab
  exact letterFar_chord_onCycle_not_side hd ⟨_, List.getElem_mem _, M.sameEdge_refl _⟩
    (ch1.node_off hp hnot hlab)

theorem letterFar_not_split_across_disj_chords {M : NodeMap} {f : Fin M.F} {Ω : List ℕ}
    {c : Cell} (ref : CellRefinement M c) (hnd : c.ports.Nodup)
    {cA cB : LetterChord M f Ω} (hd : ∀ v ∈ cA.ν, v ∉ cB.ν)
    (hA : onChosenSide M.toMap cA.C cA.side ref.faceA)
    (hB : onChosenSide M.toMap cB.C cB.side ref.faceB) : False := by
  have hBnotA : ¬ onChosenSide M.toMap cA.C cA.side ref.faceB := fun h =>
    letterFar_chord_disj_sides hd h hB
  have h2 : c.ports.length = 2 := by
    by_contra hne; rw [ref.faceB_eq_of_ne_two hne] at hBnotA; exact hBnotA hA
  rcases hp : c.ports with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp [hp] at h2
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
  have hchA2 : ¬ onChosenSide M.toMap cB.C cB.side (ref.chord a b) :=
    letterFar_chord_disj_sides hd hchA
  have hon1 : M.OnCycle cA.C (ref.chord a b) := by
    by_contra hno
    exact ht2B1 (Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hno⟩))) hchA)
  have hon2 : M.OnCycle cB.C (ref.chord a b) := by
    by_contra hno
    exact hchA2 (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hno⟩)) ht2B2)
  obtain ⟨v1, hv1, hl1⟩ := cA.lab_onCycle hon1
  obtain ⟨v2, hv2, hl2⟩ := cB.lab_onCycle hon2
  rw [hl1] at hl2; exact hd v1 hv1 (Option.some.inj hl2 ▸ hv2)

theorem letterFar_splitSide_cell_appearsAround_B {M : NodeMap} (hM : M.IsValid)
    (hχ : M.eulerChar = 2) {C : List (Fin M.F)} (hC : M.IsCycle C) {side : Fin M.F}
    {c : Cell} (ref : CellRefinement M c) (hle : c.ports.length ≤ 3) (hnd : c.ports.Nodup)
    (hB : onChosenSide M.toMap C side ref.faceB) :
    (M.splitSide hM hχ C hC side).AppearsAround
      (M.toMap.splitIn hM.1 hχ C hC side ref.faceB (Or.inl hB)) c.ports := by
  refine NodeMap.appearsAround_of_ports_le_three (NodeMap.splitSide_isValid hM hχ hC) hle hnd fun p hp => ?_
  obtain ⟨z, hfz, hlz⟩ := ref.port_in_faceB p hp
  have hz_in : onChosenSide M.toMap C side z := (Map.onChosenSide_of_sameFace hfz).mpr hB
  refine ⟨M.toMap.splitIn hM.1 hχ C hC side z (Or.inl hz_in), ?_, ?_⟩
  · exact (Map.splitSide_sameFace_inSide hM.1 hχ hC
      (by rw [Map.splitOut_splitIn]; exact hB)).mpr
      (by rw [Map.splitOut_splitIn, Map.splitOut_splitIn]; exact hfz.symm)
  · change M.lab (M.toMap.splitOut hM.1 hχ C hC side
      (M.toMap.splitIn hM.1 hχ C hC side z (Or.inl hz_in))) = some p
    rw [Map.splitOut_splitIn]; exact hlz

namespace TwoChordFar

variable {M : NodeMap} {f : Fin M.F} {Ω : List ℕ} {ch1 ch2 : LetterChord M f Ω}
  (F : TwoChordFar ch1 ch2)

/-! ## Exact characterization of the far side -/

/-- The complement of the far side: `f` together with the kept sides of `ch1` and `ch2`. -/
def InNear (_F : TwoChordFar ch1 ch2) (z : Fin M.F) : Prop :=
  M.SameFace f z ∨ onChosenSide M.toMap ch1.C ch1.side z ∨ onChosenSide M.toMap ch2.C ch2.side z

private theorem mem_C_of_arc12 {d : ℕ} (hd : d < F.s12) :
    M.faceStep^[ch2.i₁ + d] f ∈ F.C :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_map.mpr ⟨d, List.mem_range.mpr hd, rfl⟩)))

private theorem mem_C_of_arc21 {d : ℕ} (hd : d < F.s21) :
    M.faceStep^[ch1.i₁ + d] f ∈ F.C :=
  List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.mpr ⟨d, List.mem_range.mpr hd, rfl⟩))

private theorem onCycle_C_of_ch1_Φ {z c : Fin M.F} (hc : c ∈ ch1.Φ) (hse : M.SameEdge c z) :
    M.OnCycle F.C z :=
  ⟨M.t0 c, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.mpr ⟨c, List.mem_reverse.mpr hc, rfl⟩))), (M.sameEdge_t0 c).symm.trans hse⟩

private theorem onCycle_C_of_ch2_Φ {z c : Fin M.F} (hc : c ∈ ch2.Φ) (hse : M.SameEdge c z) :
    M.OnCycle F.C z :=
  ⟨M.t0 c, List.mem_append_right _ (List.mem_map.mpr ⟨c, List.mem_reverse.mpr hc, rfl⟩),
    (M.sameEdge_t0 c).symm.trans hse⟩

private theorem inNear_t2 {z : Fin M.F} (hz : F.InNear z) (hno : ¬ M.OnCycle F.C z) :
    F.InNear (M.t2 z) := by
  rcases hz with hf | h1 | h2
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
    rcases F.mod_cases m (hL ▸ hm) with ⟨d, hd, hdm⟩ | ⟨d, hd, hdm⟩ | ⟨d, hd, hdm⟩ | ⟨d, hd, hdm⟩
    · exact absurd (hbb_on hdm (F.mem_C_of_arc12 hd)) id
    · exact Or.inr (Or.inl (hbb_ch hd hdm))
    · exact absurd (hbb_on hdm (F.mem_C_of_arc21 hd)) id
    · exact Or.inr (Or.inr (hbb_ch hd hdm))
  · rcases letterFar_inNear_t2_chord h1 hno F.onCycle_C_of_ch1_Φ with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rcases letterFar_inNear_t2_chord h2 hno F.onCycle_C_of_ch2_Φ with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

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
  have hsum : F.s12 + ch1.steps + F.s21 + ch2.steps = Ω.length := F.hsum
  have hs12 := F.s12_spec.1; have hs1 := ch1.steps_spec.1; have hs21 := F.s21_spec.1
  rintro (hf | h1 | h2)
  · exact F.hf_simple.1 _ (M.toMap.sameFace_faceStep_iterate f ch2.i₁) hf
  · exact letterFar_not_onChosenSide_other (fun _ => F.ch1_ν_disj_ch2_ν) h1
  · refine letterFar_not_onChosenSide_self F.hΩnd F.hL_pos F.off (F.off_add_mod (by wr_omega)) ?_ ?_ ?_ h2
    · have := F.off_arc12 hs12; simp only [Nat.add_zero, Nat.mod_eq_of_lt ch2.hi₁] at this; rw [this]; wr_omega
    · have := F.off_ch2 ch2.steps_spec.1; simp only [Nat.add_zero, Nat.mod_eq_of_lt ch2.hi₂] at this; rw [this]; wr_omega
    · intro d hd; rw [F.off_ch2 hd]; wr_omega

/-- **Exact characterization of the far side:** a flag lies on `onChosenSide M.toMap F.C F.side`
iff it is off `f` and off the kept sides of both chords. -/
theorem onChosenSide_iff (z : Fin M.F) :
    onChosenSide M.toMap F.C F.side z ↔
      ¬ M.SameFace f z ∧ ¬ onChosenSide M.toMap ch1.C ch1.side z ∧
        ¬ onChosenSide M.toMap ch2.C ch2.side z := by
  have he0_mem : M.faceStep^[ch2.i₁] f ∈ F.C := by simpa using F.mem_C_of_arc12 F.s12_spec.1
  have hcov := (Map.cycle_two_sides F.hM.1 F.hχ F.isCycle).2.2 _ he0_mem z
  constructor
  · intro hz
    have hnot : ¬ F.InNear z := fun hn => F.not_inNear_side ((F.inNear_of_sameFaceSide hz).mp hn)
    simp only [InNear, not_or] at hnot; exact hnot
  · rintro ⟨h1, h2, h3⟩
    rcases hcov with h | h
    · exfalso
      have hnz := (F.inNear_of_sameFaceSide h).mpr (Or.inl (M.toMap.sameFace_faceStep_iterate f _))
      rcases hnz with a | a | a <;> first | exact h1 a | exact h2 a | exact h3 a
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
    {w : Fin M.F} (hw : M.lab w = some v) : onChosenSide M.toMap F.C F.side w :=
  letterFar_splitSide_node_off F.hM F.hχ F.isCycle F.lab_mem_C F.lab_onCycle hv hvν hw

/-- A label of `f` not in `F.ν` is not a node of `farMap`. -/
theorem not_farMap_isNode_of_mem_Ω {v : ℕ} (hvΩ : v ∈ Ω) (hvν : v ∉ F.ν) :
    ¬ F.farMap.IsNode v := fun hv => by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hvΩ
  have hlab : M.lab (M.faceStep^[i] f) = some Ω[i] := by
    rw [letterLab_faceStep F.hM F.hΩ, Nat.mod_eq_of_lt hi, List.getD_eq_getElem _ _ hi]
  exact ((F.onChosenSide_iff _).mp (F.farMap_node_off hv hvν hlab)).1
    (M.toMap.sameFace_faceStep_iterate f i)

/-- A label of `f` that is a node of `ch1.piece` must lie in `ch1.ν`. -/
theorem mem_ch1_ν_of_piece_node (_F : TwoChordFar ch1 ch2) {v : ℕ} (hvΩ : v ∈ Ω) (hv : ch1.piece.IsNode v) : v ∈ ch1.ν :=
  letterFar_mem_chord_ν_of_piece_node ch1 hvΩ hv

/-- A label of `f` that is a node of `ch2.piece` must lie in `ch2.ν`. -/
theorem mem_ch2_ν_of_piece_node (_F : TwoChordFar ch1 ch2) {v : ℕ} (hvΩ : v ∈ Ω) (hv : ch2.piece.IsNode v) : v ∈ ch2.ν :=
  letterFar_mem_chord_ν_of_piece_node ch2 hvΩ hv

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
          refine hnot (F.mem_ν_iff.mpr (Or.inr (Or.inr (Or.inl ⟨0, F.s21_spec.1, ?_⟩))))
          simpa [Nat.mod_eq_of_lt ch1.hi₁] using hkeq
        · exact hnot (F.mem_ν_iff.mpr (Or.inr (Or.inl ⟨k, by wr_omega, by have := ch1.hlen; wr_omega, hkeq⟩)))
      · obtain ⟨_, _, rfl⟩ := F.mem_arcLabs.mp h
        exact F.not_farMap_isNode_of_mem_Ω (List.getElem_mem _) hnot hfar
    · exact ((F.onChosenSide_iff w).mp hsF).2.1 (ch1.node_off hp hv1 hw)
  have hv_in_1 : v ∈ ch1.ν := by
    rcases F.mem_ν_iff.mp hv_in_ν with ⟨_, _, rfl⟩ | ⟨k, _, hkm, rfl⟩ | ⟨_, _, rfl⟩ | ⟨k, _, hkm, rfl⟩
    · exact letterFar_mem_chord_ν_of_piece_node ch1 (List.getElem_mem _) hp
    · exact letterFar_chord_nds_mem_ν ch1 F.hL_pos hkm
    · exact letterFar_mem_chord_ν_of_piece_node ch1 (List.getElem_mem _) hp
    · exact letterFar_other_chord_mem_ν F.hL_pos (fun _ => F.ch1_ν_disj_ch2_ν) hkm rfl hp
  rcases List.mem_append.mp hv_in_1 with h | h
  · exact List.mem_of_mem_take h
  · obtain ⟨d, hd, rfl⟩ := F.mem_arcLabs.mp h
    by_cases hd0 : d = 0
    · subst hd0; simp only [Nat.add_zero, Nat.mod_eq_of_lt ch1.hi₂, ← ch1.hlast]; exact List.getElem_mem _
    · exfalso
      have ho := F.off_ch1 hd
      have hbad_ch : ∀ {ch : LetterChord M f Ω} {k e : ℕ} (_ : 0 < k) (hkm : k ≤ ch.Φ.length),
          ch.nds[k]'(by have := ch.hlen; wr_omega) = Ω[(ch1.i₂ + d) % Ω.length]'(Nat.mod_lt _ F.hL_pos) →
          F.off ch.i₂ = e → e ≠ F.s12 + d → False := fun {ch k e} hk0 hkm heq hend hne => by
        rcases lt_or_eq_of_le hkm with hlt | rfl
        · exact ch.hinner _ hk0 hlt (heq ▸ List.getElem_mem _)
        · rw [ch.hlast] at heq
          have := congrArg F.off ((List.Nodup.getElem_inj_iff F.hΩnd).mp heq)
          rw [hend, ho] at this; exact hne this
      rcases F.mem_ν_iff.mp hv_in_ν with ⟨d', hd', heq⟩ | ⟨k, hk0, hkm, heq⟩ | ⟨d', hd', heq⟩ | ⟨k, hk0, hkm, heq⟩
      · have := congrArg F.off ((List.Nodup.getElem_inj_iff F.hΩnd).mp heq)
        rw [F.off_arc12 hd', ho] at this; wr_omega
      · exact hbad_ch (e := F.s12) hk0 hkm heq
          (by simpa [Nat.mod_eq_of_lt ch1.hi₂] using F.off_ch1 ch1.steps_spec.1) (by wr_omega)
      · have := congrArg F.off ((List.Nodup.getElem_inj_iff F.hΩnd).mp heq)
        rw [F.off_arc21 hd', ho] at this; wr_omega
      · exact hbad_ch (e := F.s12 + ch1.steps + F.s21) hk0 hkm heq
          (by simpa [Nat.mod_eq_of_lt ch2.hi₂] using F.off_ch2 ch2.steps_spec.1) (by have := F.s21_spec.1; wr_omega)

/-- Symmetric version: a node common to `farMap` and `ch2.piece` lies on `ch2.nds`. -/
theorem mem_ch2_nds_of_far_and_piece {v : ℕ} (hfar : F.farMap.IsNode v) (hp : ch2.piece.IsNode v) :
    v ∈ ch2.nds := by
  have hF' : TwoChordFar ch2 ch1 :=
    ⟨F.hf_simple, fun w hw2 hw1 => F.hdisj w hw1 hw2, by have := F.hsum; wr_omega⟩
  have hfar' : hF'.farMap.IsNode v :=
    letterFar_splitSide_isNode_of_eq F.hM F.hχ F.isCycle hF'.isCycle hF'.len_eq F.lab_onCycle hF'.lab_C
      (fun u hu => by
        rw [F.mem_ν_iff] at hu; rw [hF'.mem_ν_iff]; simp only [s12, s21] at hu ⊢
        rcases hu with h | h | h | h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
        · exact Or.inl h
        · exact Or.inr (Or.inl h))
      (fun z hz => by rw [hF'.onChosenSide_iff]; rw [F.onChosenSide_iff] at hz; tauto) hfar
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
    · exact Or.inr (Or.inr (Or.inr ((F.onChosenSide_iff _).mpr ⟨fun h => hofB h.symm, hB1,
        fun h => letterFar_not_split_across_disj_chords ref hnd (fun _ => F.ch1_ν_disj_ch2_ν) hA1 h⟩)))
  by_cases hA2 : onChosenSide M.toMap ch2.C ch2.side ref.faceA
  · by_cases hB2 : onChosenSide M.toMap ch2.C ch2.side ref.faceB
    · exact Or.inr (Or.inl ⟨hA2, hB2⟩)
    · exact Or.inr (Or.inr (Or.inr ((F.onChosenSide_iff _).mpr ⟨fun h => hofB h.symm,
        fun h => letterFar_not_split_across_disj_chords ref hnd (fun _ h2 h1 => F.ch1_ν_disj_ch2_ν h1 h2) hA2 h, hB2⟩)))
  · exact Or.inr (Or.inr (Or.inl ((F.onChosenSide_iff _).mpr ⟨fun h => hofA h.symm, hA1, hA2⟩)))

/-- A `≤ 3`-terminal cell with `faceB` on the far side satisfies `AppearsAround` at `splitIn faceB`.
-/
theorem splitSide_cell_appearsAround_B {c : Cell} (ref : CellRefinement M c)
    (hle : c.ports.length ≤ 3) (hnd : c.ports.Nodup)
    (hB : onChosenSide M.toMap F.C F.side ref.faceB) :
    F.farMap.AppearsAround
      (M.toMap.splitIn F.hM.1 F.hχ F.C F.isCycle F.side ref.faceB (Or.inl hB)) c.ports :=
  letterFar_splitSide_cell_appearsAround_B F.hM F.hχ F.isCycle ref hle hnd hB

end TwoChordFar

end

end MinorDecomp
