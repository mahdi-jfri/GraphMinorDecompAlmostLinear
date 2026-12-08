module

public import MinorDecomp.Nest.Lemma107LetterHost
import all MinorDecomp.Nest.CycleSplit
import MinorDecomp.Wram.FastArithHook

/-!
# Far-side split of a sphere along two disjoint chords (Lemma 10.7, crosscap host)

For the crosscap host of Lemma 10.7 (`lem:band-step`), we cut both the refined
annulus `Ma` (along `W1` and `W2`) and the refined rectangle `Mr` (along `S2` and `S1`) into their
far sides away from the hole / cap. Both cuts have the exact same combinatorial configuration: a
sphere `M` with a simple face `f` labelled `Ω` (`Ω.Nodup`), and two vertex-disjoint chords
`ch1, ch2 : LetterChord M f Ω` whose arcs on `f` are separated by two non-empty arcs of `f` so that
the four arcs partition `Ω`.

This file also provides shared arc/reversed-chord block and disjoint-chord helpers reused by
`LetterHandleHostFar.lean` for `FourChordFar`.
-/

namespace MinorDecomp

@[expose] public section

/-! ## Shared helpers for far-side chord cycles (2-chord and 4-chord) -/

/-- Reversed flags of a chord path. -/
def letterFarRevFlags {M : NodeMap} (Φ : List (Fin M.F)) : List (Fin M.F) := Φ.reverse.map M.t0

/-- A single block of a far cycle: face arc from `a` of length `s`, followed by `letterFarRevFlags ch.Φ`. -/
def letterFarArcRevFlags {M : NodeMap} {f : Fin M.F} {Ω : List ℕ} (a s : ℕ) (ch : LetterChord M f Ω) :
    List (Fin M.F) :=
  letterArcFlags M.toMap f a s ++ letterFarRevFlags ch.Φ

/-- Labels of a single arc+reversed-chord block. -/
def letterFarArcRevLabs {M : NodeMap} {f : Fin M.F} {Ω : List ℕ} (a s : ℕ) (ch : LetterChord M f Ω) :
    List ℕ :=
  letterArcLabs Ω a s ++ ch.nds.reverse.dropLast

theorem letterFar_arcRevFlags_len {M : NodeMap} {f : Fin M.F} {Ω : List ℕ} (a s : ℕ)
    (ch : LetterChord M f Ω) : (letterFarArcRevFlags a s ch).length = s + ch.Φ.length := by
  simp [letterFarArcRevFlags, letterArcFlags, letterFarRevFlags]

theorem letterFar_arcRevLabs_len {M : NodeMap} {f : Fin M.F} {Ω : List ℕ} (a s : ℕ)
    (ch : LetterChord M f Ω) : (letterFarArcRevLabs a s ch).length = s + ch.Φ.length := by
  simp [letterFarArcRevLabs, letterArcLabs, ch.hlen]

theorem letterFar_dropLast_reverse_getElem {nds : List ℕ} {m k : ℕ}
    (hlen : nds.length = m + 1) (hk : k < m) :
    nds.reverse.dropLast[k]'(by simp [hlen]; wr_omega) = nds[m - k]'(by wr_omega) := by
  rw [List.getElem_dropLast, List.getElem_reverse]; congr 1; wr_omega

theorem letterFar_mem_dropLast_reverse {nds : List ℕ} {m : ℕ} (hlen : nds.length = m + 1) {v : ℕ} :
    v ∈ nds.reverse.dropLast ↔ ∃ k, ∃ (_ : 0 < k) (_ : k ≤ m), nds[k]'(by wr_omega) = v := by
  constructor
  · intro hv
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
    have hj' : j < m := by simp [hlen] at hj; wr_omega
    rw [letterFar_dropLast_reverse_getElem hlen hj']
    exact ⟨m - j, by wr_omega, by wr_omega, rfl⟩
  · rintro ⟨k, hk0, hkm, rfl⟩
    refine List.mem_iff_getElem.mpr ⟨m - k, by simp [hlen]; wr_omega, ?_⟩
    rw [letterFar_dropLast_reverse_getElem hlen (by wr_omega)]; congr 1; wr_omega

theorem letterFar_rev_chord_lab {M : NodeMap} {f : Fin M.F} {Ω : List ℕ}
    (ch : LetterChord M f Ω) {k : ℕ} (hk : k < ch.Φ.length) :
    M.lab ((letterFarRevFlags ch.Φ)[k]'(by simp [letterFarRevFlags, hk])) =
      some (ch.nds.reverse.dropLast[k]'(by simp [ch.hlen]; wr_omega)) ∧
    M.lab (M.t0 ((letterFarRevFlags ch.Φ)[k]'(by simp [letterFarRevFlags, hk]))) =
      some (ch.nds[ch.Φ.length - 1 - k]'(by have := ch.hlen; wr_omega)) := by
  have hrf : (letterFarRevFlags ch.Φ)[k]'(by simp [letterFarRevFlags, hk]) =
      M.t0 (ch.Φ[ch.Φ.length - 1 - k]'(by wr_omega)) := by simp [letterFarRevFlags, List.getElem_reverse]
  rw [hrf, letterFar_dropLast_reverse_getElem ch.hlen hk]
  have h1 := ch.hlab ⟨ch.Φ.length - 1 - k, by wr_omega⟩
  simp only [Fin.getElem_fin] at h1
  exact ⟨by rw [h1.2]; congr 2; wr_omega, by rw [ch.hM.1.t0_t0]; exact h1.1⟩

theorem letterFar_arcRev_block_lab {M : NodeMap} {f : Fin M.F} {Ω : List ℕ}
    {a s : ℕ} (ch : LetterChord M f Ω) (hs_end : (a + s) % Ω.length = ch.i₂)
    {k : ℕ} (hk : k < s + ch.Φ.length) :
    M.lab ((letterFarArcRevFlags a s ch)[k]'(by rw [letterFar_arcRevFlags_len]; exact hk)) =
      some ((letterFarArcRevLabs a s ch)[k]'(by rw [letterFar_arcRevLabs_len]; exact hk)) ∧
    (∀ hk' : k + 1 < s + ch.Φ.length,
      M.lab (M.t0 ((letterFarArcRevFlags a s ch)[k]'(by rw [letterFar_arcRevFlags_len]; exact hk))) =
        some ((letterFarArcRevLabs a s ch)[k + 1]'(by rw [letterFar_arcRevLabs_len]; exact hk'))) ∧
    (k + 1 = s + ch.Φ.length →
      M.lab (M.t0 ((letterFarArcRevFlags a s ch)[k]'(by rw [letterFar_arcRevFlags_len]; exact hk))) =
        some (Ω[ch.i₁]'ch.hi₁)) := by
  have hlF : (letterArcFlags M.toMap f a s).length = s := by simp [letterArcFlags]
  have hlL : (letterArcLabs Ω a s).length = s := by simp [letterArcLabs]
  by_cases hks : k < s
  · have hFk : (letterFarArcRevFlags a s ch)[k]'(by rw [letterFar_arcRevFlags_len]; exact hk) =
        M.faceStep^[a + k] f := by
      unfold letterFarArcRevFlags; rw [List.getElem_append_left (by wr_omega)]; simp [letterArcFlags]
    have hLk : (letterFarArcRevLabs a s ch)[k]'(by rw [letterFar_arcRevLabs_len]; exact hk) =
        Ω.getD ((a + k) % Ω.length) 0 := by
      unfold letterFarArcRevLabs; rw [List.getElem_append_left (by wr_omega)]; simp [letterArcLabs]
    refine ⟨by rw [hFk, hLk, letterLab_faceStep ch.hM ch.hΩ], fun hk' => ?_, fun _ => by have := ch.hΦ; wr_omega⟩
    rw [hFk, letterLab_t0_faceStep ch.hM ch.hΩ]
    by_cases hk1 : k + 1 < s
    · simp only [letterFarArcRevLabs]; rw [List.getElem_append_left (by wr_omega)]; simp [letterArcLabs, Nat.add_assoc]
    · simp only [letterFarArcRevLabs]; rw [List.getElem_append_right (by wr_omega)]
      simp only [hlL, show k + 1 - s = 0 by wr_omega]
      rw [letterFar_dropLast_reverse_getElem ch.hlen ch.hΦ]
      simp only [Nat.sub_zero, ch.hlast, show a + k + 1 = a + s by wr_omega, hs_end, List.getD_eq_getElem _ _ ch.hi₂]
  · have hFk : (letterFarArcRevFlags a s ch)[k]'(by rw [letterFar_arcRevFlags_len]; exact hk) =
        (letterFarRevFlags ch.Φ)[k - s]'(by simp [letterFarRevFlags]; wr_omega) := by
      unfold letterFarArcRevFlags; rw [List.getElem_append_right (by wr_omega)]; simp [hlF]
    have hLk : (letterFarArcRevLabs a s ch)[k]'(by rw [letterFar_arcRevLabs_len]; exact hk) =
        ch.nds.reverse.dropLast[k - s]'(by simp [ch.hlen]; wr_omega) := by
      unfold letterFarArcRevLabs; rw [List.getElem_append_right (by wr_omega)]; simp [hlL]
    have hr := letterFar_rev_chord_lab ch (k := k - s) (by wr_omega)
    refine ⟨by rw [hFk, hLk]; exact hr.1, fun hk' => ?_, fun hlast => ?_⟩
    · rw [hFk, hr.2]; simp only [letterFarArcRevLabs]; rw [List.getElem_append_right (by wr_omega)]; simp only [hlL]
      rw [letterFar_dropLast_reverse_getElem ch.hlen (by wr_omega)]; congr 2; wr_omega
    · rw [hFk, hr.2]; simp only [show ch.Φ.length - 1 - (k - s) = 0 by wr_omega, ch.hfirst]

theorem letterFar_arcRev_head {M : NodeMap} {f : Fin M.F} {Ω : List ℕ}
    {a s : ℕ} (hs : 0 < s) (ha : a < Ω.length) (ch : LetterChord M f Ω) :
    (letterFarArcRevLabs a s ch)[0]'(by rw [letterFar_arcRevLabs_len]; wr_omega) = Ω[a]'ha := by
  simp only [letterFarArcRevLabs]; rw [List.getElem_append_left (by simp [letterArcLabs]; exact hs)]
  simp [letterArcLabs, Nat.mod_eq_of_lt ha, List.getElem?_eq_getElem ha]

theorem letterFar_add_off_mod {L i₀ m : ℕ} (hi₀ : i₀ < L) (hm : m < L) :
    (i₀ + (m + L - i₀) % L) % L = m := by
  by_cases h : i₀ ≤ m
  · rw [show m + L - i₀ = (m - i₀) + L by wr_omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (a := m - i₀) (by wr_omega), show i₀ + (m - i₀) = m by wr_omega, Nat.mod_eq_of_lt hm]
  · rw [Nat.mod_eq_of_lt (a := m + L - i₀) (by wr_omega), show i₀ + (m + L - i₀) = m + L by wr_omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hm]

theorem letterFar_off_add_mod {L i₀ d : ℕ} (hi₀ : i₀ < L) (hd : d < L) :
    ((i₀ + d) % L + L - i₀) % L = d := by
  rcases letter_mod_lt_two (x := i₀ + d) (L := L) (by wr_omega) with ⟨_, h⟩ | ⟨_, h⟩
  · rw [h, show i₀ + d + L - i₀ = d + L by wr_omega, Nat.add_mod_right, Nat.mod_eq_of_lt hd]
  · rw [h, show i₀ + d - L + L - i₀ = d by wr_omega, Nat.mod_eq_of_lt hd]

theorem letterFar_end_ne_start {M : NodeMap} {f : Fin M.F} {Ω : List ℕ} {cA cB : LetterChord M f Ω}
    (hd : ∀ v ∈ cA.nds, v ∉ cB.nds) : cA.i₂ ≠ cB.i₁ := fun h => by
  have h1 : Ω[cA.i₂]'cA.hi₂ ∈ cA.nds := by rw [← cA.hlast]; exact List.getElem_mem _
  have h2 : Ω[cB.i₁]'cB.hi₁ ∈ cB.nds := by rw [← cB.hfirst]; exact List.getElem_mem _
  exact hd _ h1 (by simp only [h]; exact h2)

theorem letterFar_mem_arcLabs {Ω : List ℕ} (hL : 0 < Ω.length) {i₀ steps v : ℕ} :
    v ∈ letterArcLabs Ω i₀ steps ↔
      ∃ d < steps, Ω[(i₀ + d) % Ω.length]'(Nat.mod_lt _ hL) = v := by
  simp only [letterArcLabs, List.mem_map, List.mem_range]
  exact ⟨fun ⟨d, hd, h⟩ => ⟨d, hd, (List.getD_eq_getElem Ω 0 (Nat.mod_lt _ hL)).symm.trans h⟩,
    fun ⟨d, hd, h⟩ => ⟨d, hd, (List.getD_eq_getElem Ω 0 (Nat.mod_lt _ hL)).trans h⟩⟩

theorem letterFar_arcLabs_nodup {Ω : List ℕ} (hL : 0 < Ω.length) (hnd : Ω.Nodup)
    {i₀ steps : ℕ} (hs : steps ≤ Ω.length) : (letterArcLabs Ω i₀ steps).Nodup := by
  unfold letterArcLabs
  refine List.Nodup.map_on (fun x hx y hy hxy => ?_) List.nodup_range
  have hx' := List.mem_range.mp hx; have hy' := List.mem_range.mp hy
  rw [List.getD_eq_getElem Ω 0 (Nat.mod_lt _ hL), List.getD_eq_getElem Ω 0 (Nat.mod_lt _ hL)] at hxy
  have hmod := (List.Nodup.getElem_inj_iff hnd).mp hxy
  have h1 := Nat.mod_lt i₀ hL
  have h1' : (i₀ % Ω.length + x) % Ω.length = (i₀ % Ω.length + y) % Ω.length := by
    rwa [Nat.mod_add_mod, Nat.mod_add_mod]
  rcases letter_mod_lt_two (x := i₀ % Ω.length + x) (L := Ω.length) (by wr_omega) with ⟨_, ha⟩ | ⟨_, ha⟩ <;>
  rcases letter_mod_lt_two (x := i₀ % Ω.length + y) (L := Ω.length) (by wr_omega) with ⟨_, hb⟩ | ⟨_, hb⟩ <;> wr_omega

theorem letterFar_getElem_append4 {α : Type*} (A B C D : List α) {i : ℕ}
    (hi : i < (A ++ B ++ C ++ D).length) :
    (∀ h : i < A.length, (A ++ B ++ C ++ D)[i] = A[i]'h) ∧
    (∀ (h1 : A.length ≤ i) (h2 : i < A.length + B.length),
      (A ++ B ++ C ++ D)[i] = B[i - A.length]'(by wr_omega)) ∧
    (∀ (h1 : A.length + B.length ≤ i) (h2 : i < A.length + B.length + C.length),
      (A ++ B ++ C ++ D)[i] = C[i - A.length - B.length]'(by wr_omega)) ∧
    (∀ (h1 : A.length + B.length + C.length ≤ i),
      (A ++ B ++ C ++ D)[i] = D[i - A.length - B.length - C.length]'(by
        simp only [List.length_append] at hi; wr_omega)) := by
  refine ⟨fun h => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 => ?_⟩
  · rw [List.getElem_append_left (by simp only [List.length_append]; wr_omega),
      List.getElem_append_left (by simp only [List.length_append]; wr_omega), List.getElem_append_left h]
  · rw [List.getElem_append_left (by simp only [List.length_append]; wr_omega),
      List.getElem_append_left (by simp only [List.length_append]; wr_omega), List.getElem_append_right h1]
  · rw [List.getElem_append_left (by simp only [List.length_append]; wr_omega),
      List.getElem_append_right (by simp only [List.length_append]; wr_omega)]
    congr 1; simp only [List.length_append]; wr_omega
  · rw [List.getElem_append_right (by simp only [List.length_append]; wr_omega)]
    congr 1; simp only [List.length_append]; wr_omega

theorem letterFar_lab_mem_C {M : NodeMap} (hM : M.IsValid) {C : List (Fin M.F)} {ν : List ℕ}
    (hcyc : M.IsCycle C) (hlen : C.length = ν.length)
    (hlab : ∀ i : Fin C.length, M.lab C[i] = some (ν[i.1]'(hlen ▸ i.2)))
    (c : Fin M.F) (hc : c ∈ C) :
    (∃ v ∈ ν, M.lab c = some v) ∧ ∃ v ∈ ν, M.lab (M.t0 c) = some v := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
  have hpos : 0 < C.length := hcyc.1
  have hsv := hcyc.2.2.2 ⟨i, hi⟩; simp only [Fin.getElem_fin] at hsv
  refine ⟨⟨_, List.getElem_mem _, hlab ⟨i, hi⟩⟩,
    ⟨ν[(i + 1) % C.length]'(hlen ▸ Nat.mod_lt _ hpos), List.getElem_mem _, ?_⟩⟩
  rw [letterLab_eq_of_sameVertex hM hsv]; exact hlab ⟨_, Nat.mod_lt _ hpos⟩

theorem letterFar_lab_onCycle {M : NodeMap} (hM : M.IsValid) {C : List (Fin M.F)} {ν : List ℕ}
    (hmem : ∀ c ∈ C, (∃ v ∈ ν, M.lab c = some v) ∧ ∃ v ∈ ν, M.lab (M.t0 c) = some v)
    {z : Fin M.F} (hz : M.OnCycle C z) : ∃ v ∈ ν, M.lab z = some v := by
  obtain ⟨c, hc, hse⟩ := hz
  obtain ⟨⟨v, hv, hl⟩, ⟨w, hw, hl0⟩⟩ := hmem c hc
  rcases (Map.sameEdge_iff hM.1).mp hse with rfl | rfl | rfl | rfl
  · exact ⟨v, hv, hl⟩
  · exact ⟨w, hw, hl0⟩
  · exact ⟨v, hv, ((hM.2.1 _).2).trans hl⟩
  · exact ⟨w, hw, by rw [hM.1.t0_t2, (hM.2.1 _).2]; exact hl0⟩

/-- If two chords `cA`, `cB` of a face `f` have disjoint `ν` label lists, then every flag on
`cB.C` is off the kept side of `cA`. -/
theorem letterFar_chord_onCycle_not_side {M : NodeMap} {f : Fin M.F} {Ω : List ℕ}
    {cA cB : LetterChord M f Ω} (hdisj : ∀ v ∈ cA.ν, v ∉ cB.ν)
    {z : Fin M.F} (hz : M.OnCycle cB.C z) : ¬ onChosenSide M.toMap cA.C cA.side z := by
  have hall : ∀ k (hk : k < cB.C.length), M.SameFaceSide cA.C cB.C[k] cB.C[0] := by
    intro k; induction k with
    | zero => intro _; exact Relation.EqvGen.refl _
    | succ k ih =>
      intro hk
      have hlink := cB.isCycle.2.2.2 ⟨k, by wr_omega⟩
      simp only [Fin.getElem_fin, Nat.mod_eq_of_lt hk] at hlink
      have hlab := cB.lab_C ⟨k + 1, hk⟩; simp only [Fin.getElem_fin] at hlab
      have hoff : ∀ c ∈ cA.C, ¬ M.SameVertex c cB.C[k + 1] := fun c hc hsv => by
        obtain ⟨⟨v1, hv1, hl1⟩, _⟩ := cA.lab_mem c hc
        rw [letterLab_eq_of_sameVertex cA.hM hsv, hlab] at hl1
        exact hdisj v1 hv1 (Option.some.inj hl1 ▸ List.getElem_mem _)
      exact Relation.EqvGen.trans _ _ _
        (Map.sameFaceSide_of_sameVertex_not_on_cycle cA.hM.1 cA.isCycle hoff (Map.sameVertex_symm hlink))
        (Relation.EqvGen.trans _ _ _
          (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl)))) (ih (by wr_omega)))
  have harc_idx : cB.Φ.length < cB.C.length := by simp [LetterChord.C, letterArcFlags]; exact cB.steps_spec.1
  have harc_sf : M.SameFace f cB.C[cB.Φ.length] := by
    rw [show cB.C[cB.Φ.length]'harc_idx = M.faceStep^[cB.i₂] f by simpa using cB.C_arc 0 cB.steps_spec.1]
    exact M.toMap.sameFace_faceStep_iterate f _
  have hnot_on : ∀ w, M.OnCycle cB.C w → ¬ M.OnCycle cA.C w := fun w hw h1 => by
    obtain ⟨v1, hv1, hl1⟩ := cA.lab_onCycle h1; obtain ⟨v2, hv2, hl2⟩ := cB.lab_onCycle hw
    rw [hl1] at hl2; exact hdisj v1 hv1 (Option.some.inj hl2 ▸ hv2)
  obtain ⟨c, hc, hse⟩ := hz; obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
  have hcz : M.SameFaceSide cA.C z cB.C[k] := by
    have hno := hnot_on cB.C[k] ⟨cB.C[k], List.getElem_mem hk, M.sameEdge_refl _⟩
    have hno0 := hnot_on (M.t0 cB.C[k]) ⟨cB.C[k], List.getElem_mem hk, M.sameEdge_t0 _⟩
    rcases (Map.sameEdge_iff cA.hM.1).mp hse with rfl | rfl | rfl | rfl
    · exact Relation.EqvGen.refl _
    · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl)))
    · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hno⟩))
    · rw [cA.hM.1.t0_t2]
      exact Relation.EqvGen.trans _ _ _
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hno0⟩)))
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))))
  have hzf : M.SameFaceSide cA.C z f :=
    Relation.EqvGen.trans _ _ _ hcz (Relation.EqvGen.trans _ _ _ (hall k hk)
      (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (hall cB.Φ.length harc_idx))
        (LetterChord.sameFaceSide_of_sameFace harc_sf.symm)))
  intro hside
  exact cA.face_not_side (M.sameFace_refl f) (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hzf) hside)

/-- If two chords `cA`, `cB` of a face `f` have disjoint `ν` label lists, then their kept sides
are disjoint. -/
theorem letterFar_chord_disj_sides {M : NodeMap} {f : Fin M.F} {Ω : List ℕ}
    {cA cB : LetterChord M f Ω} (hdisj : ∀ v ∈ cA.ν, v ∉ cB.ν)
    {z : Fin M.F} (h1 : onChosenSide M.toMap cA.C cA.side z) :
    ¬ onChosenSide M.toMap cB.C cB.side z := by
  have hwalk : ∀ a b, M.SameFaceSide cA.C a b →
      onChosenSide M.toMap cA.C cA.side a → M.SameFaceSide cB.C a b := by
    intro a b hab; induction hab with
    | refl _ => intro _; exact Relation.EqvGen.refl _
    | symm _ _ hxy ih => intro hy; exact Relation.EqvGen.symm _ _ (ih (Relation.EqvGen.trans _ _ _ hxy hy))
    | trans _ _ _ hxy _ ih1 ih2 =>
      intro hx; exact Relation.EqvGen.trans _ _ _ (ih1 hx)
        (ih2 (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hxy) hx))
    | rel _ _ hxy =>
      intro hx; rcases hxy with hf | ⟨rfl, _⟩
      · exact Relation.EqvGen.rel _ _ (Or.inl hf)
      · exact Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, fun hon => letterFar_chord_onCycle_not_side hdisj hon hx⟩)
  have hno2 : ¬ M.OnCycle cB.C (M.faceStep^[cA.i₂] f) := fun hon => by
    obtain ⟨v2, hv2, hl2⟩ := cB.lab_onCycle hon
    have hl1 : M.lab (M.faceStep^[cA.i₂] f) = some (Ω[cA.i₂]'cA.hi₂) := by
      rw [letterLab_faceStep cA.hM cA.hΩ, Nat.mod_eq_of_lt cA.hi₂, List.getD_eq_getElem _ _ cA.hi₂]
    rw [hl1] at hl2
    have h0 : cA.C[cA.Φ.length]'(by simp [LetterChord.C, letterArcFlags]; exact cA.steps_spec.1) =
        M.faceStep^[cA.i₂] f := by simpa using cA.C_arc 0 cA.steps_spec.1
    have hlab := cA.lab_C ⟨cA.Φ.length, by simp [LetterChord.C, letterArcFlags]; exact cA.steps_spec.1⟩
    rw [Fin.getElem_fin, h0, hl1] at hlab
    exact hdisj _ ((Option.some.inj hlab).symm ▸ List.getElem_mem (l := cA.ν) _) (Option.some.inj hl2 ▸ hv2)
  have hside_f : M.SameFaceSide cB.C cA.side f :=
    Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hno2⟩)))
      (LetterChord.sameFaceSide_of_sameFace (M.toMap.sameFace_faceStep_iterate f cA.i₂).symm)
  intro h2
  exact cB.face_not_side (M.sameFace_refl f)
    (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.trans _ _ _ (hwalk z cA.side h1 h1) hside_f)) h2)

/-- Shared helper: `cA.ν` and `cB.ν` are disjoint when their arc offsets lie in disjoint intervals. -/
theorem letterFar_ch_ν_disj_of_intervals {M : NodeMap} {f : Fin M.F} {Ω : List ℕ}
    (hL : 0 < Ω.length) (hΩnd : Ω.Nodup) (off : ℕ → ℕ)
    {cA cB : LetterChord M f Ω} {loA hiA loB hiB sA sB : ℕ}
    (hd : ∀ v ∈ cA.nds, v ∉ cB.nds)
    (hA_arc : ∀ d < cA.steps, off ((cA.i₂ + d) % Ω.length) = loA + d)
    (hB_arc : ∀ d < cB.steps, off ((cB.i₂ + d) % Ω.length) = loB + d)
    (hA_i1 : off cA.i₁ = sA) (hA_i2 : off cA.i₂ = loA)
    (hB_i1 : off cB.i₁ = sB) (hB_i2 : off cB.i₂ = loB)
    (hhiA : hiA = loA + cA.steps) (hhiB : hiB = loB + cB.steps)
    (hsep : loA < hiA ∧ hiA ≤ loB ∧ loB < hiB ∧ (sA < loB ∨ hiB ≤ sA) ∧ (sB < loA ∨ hiA ≤ sB)) :
    ∀ v ∈ cA.ν, v ∉ cB.ν := by
  intro v h1 h2
  have hmem : ∀ (ch : LetterChord M f Ω) {u : ℕ}, u ∈ ch.ν →
      u ∈ ch.nds ∨ ∃ d < ch.steps, Ω[(ch.i₂ + d) % Ω.length]'(Nat.mod_lt _ hL) = u := fun ch u hu =>
    (List.mem_append.mp hu).imp (List.mem_of_mem_take ·) (letterFar_mem_arcLabs hL).mp
  have harc_nds : ∀ {cX cY : LetterChord M f Ω},
      (∀ d < cX.steps, (cX.i₂ + d) % Ω.length ≠ cY.i₁ ∧ (cX.i₂ + d) % Ω.length ≠ cY.i₂) →
      ∀ d < cX.steps, Ω[(cX.i₂ + d) % Ω.length]'(Nat.mod_lt _ hL) ∉ cY.nds := fun {cX cY} hne d hd hmemY => by
    obtain ⟨k, _, hkeq⟩ := List.mem_iff_getElem.mp hmemY
    by_cases hk0 : k = 0
    · subst hk0; rw [cY.hfirst] at hkeq; exact (hne d hd).1 ((List.Nodup.getElem_inj_iff hΩnd).mp hkeq.symm)
    by_cases hkl : k = cY.Φ.length
    · subst hkl; rw [cY.hlast] at hkeq; exact (hne d hd).2 ((List.Nodup.getElem_inj_iff hΩnd).mp hkeq.symm)
    · exact cY.hinner k (by wr_omega) (by have := cY.hlen; wr_omega) (hkeq ▸ List.getElem_mem (Nat.mod_lt _ hL))
  rcases hmem cA h1 with h1' | ⟨d1, hd1, rfl⟩ <;> rcases hmem cB h2 with h2' | ⟨d2, hd2, heq⟩
  · exact hd v h1' h2'
  · refine harc_nds (fun d hdl => ⟨fun he => ?_, fun he => ?_⟩) d2 hd2 (heq ▸ h1')
    · have := congrArg off he; rw [hB_arc d hdl, hA_i1] at this; wr_omega
    · have := congrArg off he; rw [hB_arc d hdl, hA_i2] at this; wr_omega
  · refine harc_nds (fun d hdl => ⟨fun he => ?_, fun he => ?_⟩) d1 hd1 h2'
    · have := congrArg off he; rw [hA_arc d hdl, hB_i1] at this; wr_omega
    · have := congrArg off he; rw [hA_arc d hdl, hB_i2] at this; wr_omega
  · have := congrArg off ((List.Nodup.getElem_inj_iff hΩnd).mp heq); rw [hB_arc d2 hd2, hA_arc d1 hd1] at this; wr_omega

/-! ## `TwoChordFar` -/

/-- Two vertex-disjoint chords `ch1`, `ch2` of a simple face `f` of a sphere `M`, whose arcs on `f`
leave two non-empty arcs between them so that the four arcs partition `Ω`. -/
structure TwoChordFar {M : NodeMap} {f : Fin M.F} {Ω : List ℕ}
    (ch1 ch2 : LetterChord M f Ω) where
  hf_simple : M.IsSimpleFace f
  hdisj : ∀ v ∈ ch1.nds, v ∉ ch2.nds
  hsum : letterSteps Ω.length ch1.i₂ ch2.i₁ + ch1.steps +
    letterSteps Ω.length ch2.i₂ ch1.i₁ + ch2.steps = Ω.length

namespace TwoChordFar

variable {M : NodeMap} {f : Fin M.F} {Ω : List ℕ} {ch1 ch2 : LetterChord M f Ω}

/-- Length of the arc of `f` from `ch2.i₁` forward to `ch1.i₂`. -/
def s12 (_F : TwoChordFar ch1 ch2) : ℕ := letterSteps Ω.length ch1.i₂ ch2.i₁

/-- Length of the arc of `f` from `ch1.i₁` forward to `ch2.i₂`. -/
def s21 (_F : TwoChordFar ch1 ch2) : ℕ := letterSteps Ω.length ch2.i₂ ch1.i₁

theorem hM (_F : TwoChordFar ch1 ch2) : M.IsValid := ch1.hM
theorem hχ (_F : TwoChordFar ch1 ch2) : M.eulerChar = 2 := ch1.hχ
theorem hΩ (_F : TwoChordFar ch1 ch2) : M.faceLabs f = Ω.map some := ch1.hΩ
theorem hΩnd (_F : TwoChordFar ch1 ch2) : Ω.Nodup := ch1.hΩnd
theorem hL_pos (_F : TwoChordFar ch1 ch2) : 0 < Ω.length := by have := ch1.hi₁; wr_omega

variable (F : TwoChordFar ch1 ch2)

theorem hi12_ne (F : TwoChordFar ch1 ch2) : ch1.i₂ ≠ ch2.i₁ := letterFar_end_ne_start F.hdisj
theorem hi21_ne (F : TwoChordFar ch1 ch2) : ch2.i₂ ≠ ch1.i₁ :=
  letterFar_end_ne_start (fun v h2 h1 => F.hdisj v h1 h2)

theorem s12_spec : 0 < F.s12 ∧ F.s12 < Ω.length ∧
    (ch2.i₁ + F.s12) % Ω.length = ch1.i₂ ∧
    ∀ d < F.s12, (ch2.i₁ + d) % Ω.length ≠ ch1.i₂ :=
  letterSteps_spec ch1.hi₂ ch2.hi₁ F.hi12_ne

theorem s21_spec : 0 < F.s21 ∧ F.s21 < Ω.length ∧
    (ch1.i₁ + F.s21) % Ω.length = ch2.i₂ ∧
    ∀ d < F.s21, (ch1.i₁ + d) % Ω.length ≠ ch2.i₂ :=
  letterSteps_spec ch2.hi₂ ch1.hi₁ F.hi21_ne

/-- Offset from `ch2.i₁` modulo `Ω.length`. -/
def off (_F : TwoChordFar ch1 ch2) (m : ℕ) : ℕ := (m + Ω.length - ch2.i₁) % Ω.length

theorem off_lt (m : ℕ) : F.off m < Ω.length := Nat.mod_lt _ F.hL_pos
theorem add_off_mod {m : ℕ} (hm : m < Ω.length) : (ch2.i₁ + F.off m) % Ω.length = m :=
  letterFar_add_off_mod ch2.hi₁ hm
theorem off_add_mod {d : ℕ} (hd : d < Ω.length) : F.off ((ch2.i₁ + d) % Ω.length) = d :=
  letterFar_off_add_mod ch2.hi₁ hd

theorem add_s12_s1 : (ch2.i₁ + (F.s12 + ch1.steps)) % Ω.length = ch1.i₁ := by
  rw [← Nat.add_assoc, ← Nat.mod_add_mod, F.s12_spec.2.2.1, ch1.steps_spec.2.2.1]

theorem add_s12_s1_s21 : (ch2.i₁ + (F.s12 + ch1.steps + F.s21)) % Ω.length = ch2.i₂ := by
  rw [← Nat.add_assoc, ← Nat.mod_add_mod, F.add_s12_s1, F.s21_spec.2.2.1]

/-- Every index `m < Ω.length` lies in exactly one of the four arcs partitioning `Ω`. -/
theorem mod_cases (m : ℕ) (hm : m < Ω.length) :
    (∃ d < F.s12, (ch2.i₁ + d) % Ω.length = m) ∨
    (∃ d < ch1.steps, (ch1.i₂ + d) % Ω.length = m) ∨
    (∃ d < F.s21, (ch1.i₁ + d) % Ω.length = m) ∨
    (∃ d < ch2.steps, (ch2.i₂ + d) % Ω.length = m) := by
  have hsum : F.s12 + ch1.steps + F.s21 + ch2.steps = Ω.length := F.hsum
  let t := F.off m
  have htm : (ch2.i₁ + t) % Ω.length = m := F.add_off_mod hm
  have hshift : ∀ {base start : ℕ}, (ch2.i₁ + base) % Ω.length = start → base ≤ t →
      (start + (t - base)) % Ω.length = m := fun {base _} hbase hle => by
    rw [← hbase, Nat.mod_add_mod, show ch2.i₁ + base + (t - base) = ch2.i₁ + t by wr_omega, htm]
  by_cases h1 : t < F.s12
  · exact Or.inl ⟨t, h1, htm⟩
  by_cases h2 : t < F.s12 + ch1.steps
  · exact Or.inr (Or.inl ⟨t - F.s12, by wr_omega, hshift F.s12_spec.2.2.1 (by wr_omega)⟩)
  by_cases h3 : t < F.s12 + ch1.steps + F.s21
  · exact Or.inr (Or.inr (Or.inl ⟨t - (F.s12 + ch1.steps), by wr_omega, hshift F.add_s12_s1 (by wr_omega)⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨t - (F.s12 + ch1.steps + F.s21), by have := F.off_lt m; wr_omega,
      hshift F.add_s12_s1_s21 (by wr_omega)⟩))

/-- Offsets of the four arcs from `ch2.i₁` are pairwise disjoint intervals of `[0, Ω.length)`. -/
theorem off_arc12 {d : ℕ} (hd : d < F.s12) : F.off ((ch2.i₁ + d) % Ω.length) = d :=
  F.off_add_mod (by have := F.hsum; unfold s12 at *; wr_omega)

theorem off_ch1 {d : ℕ} (hd : d < ch1.steps) : F.off ((ch1.i₂ + d) % Ω.length) = F.s12 + d := by
  rw [show (ch1.i₂ + d) % Ω.length = (ch2.i₁ + (F.s12 + d)) % Ω.length by
    rw [← F.s12_spec.2.2.1, Nat.mod_add_mod, Nat.add_assoc]]
  exact F.off_add_mod (by have := F.hsum; unfold s12 at *; wr_omega)

theorem off_arc21 {d : ℕ} (hd : d < F.s21) : F.off ((ch1.i₁ + d) % Ω.length) = F.s12 + ch1.steps + d := by
  rw [show (ch1.i₁ + d) % Ω.length = (ch2.i₁ + (F.s12 + ch1.steps + d)) % Ω.length by
    rw [← F.add_s12_s1, Nat.mod_add_mod, Nat.add_assoc]]
  exact F.off_add_mod (by have := F.hsum; unfold s12 s21 at *; wr_omega)

theorem off_ch2 {d : ℕ} (hd : d < ch2.steps) : F.off ((ch2.i₂ + d) % Ω.length) = F.s12 + ch1.steps + F.s21 + d := by
  rw [show (ch2.i₂ + d) % Ω.length = (ch2.i₁ + (F.s12 + ch1.steps + F.s21 + d)) % Ω.length by
    rw [← F.add_s12_s1_s21, Nat.mod_add_mod, Nat.add_assoc]]
  exact F.off_add_mod (by have := F.hsum; unfold s12 s21 at *; wr_omega)

/-- The reversed flags of a chord path. -/
def revFlags (Φ : List (Fin M.F)) : List (Fin M.F) := Φ.reverse.map M.t0

/-- The far cycle: arc from `ch2.i₁` to `ch1.i₂`, reversed `ch1`, arc from `ch1.i₁` to `ch2.i₂`,
reversed `ch2`. -/
def C : List (Fin M.F) :=
  letterArcFlags M.toMap f ch2.i₁ F.s12 ++ revFlags ch1.Φ ++
    letterArcFlags M.toMap f ch1.i₁ F.s21 ++ revFlags ch2.Φ

/-- The labels of the far cycle. -/
def ν : List ℕ :=
  letterArcLabs Ω ch2.i₁ F.s12 ++ ch1.nds.reverse.dropLast ++
    letterArcLabs Ω ch1.i₁ F.s21 ++ ch2.nds.reverse.dropLast

/-- The far side of `C`: across the first edge of the first arc, away from `f`. -/
def side (_F : TwoChordFar ch1 ch2) : Fin M.F := M.t2 (M.faceStep^[ch2.i₁] f)

theorem C_length : F.C.length = F.s12 + ch1.Φ.length + F.s21 + ch2.Φ.length := by
  simp [C, letterArcFlags, revFlags]; wr_omega

theorem ν_length : F.ν.length = F.s12 + ch1.Φ.length + F.s21 + ch2.Φ.length := by
  simp only [ν, letterArcLabs, List.length_append, List.length_map, List.length_range,
    List.length_dropLast, List.length_reverse, ch1.hlen, ch2.hlen]; wr_omega

theorem len_eq : F.C.length = F.ν.length := by rw [F.C_length, F.ν_length]

theorem mem_arcLabs (F : TwoChordFar ch1 ch2) {i₀ steps v : ℕ} :
    v ∈ letterArcLabs Ω i₀ steps ↔
      ∃ d < steps, Ω[(i₀ + d) % Ω.length]'(Nat.mod_lt _ F.hL_pos) = v :=
  letterFar_mem_arcLabs F.hL_pos

theorem mem_ν_iff {v : ℕ} :
    v ∈ F.ν ↔
      (∃ d < F.s12, Ω[(ch2.i₁ + d) % Ω.length]'(Nat.mod_lt _ F.hL_pos) = v) ∨
      (∃ k, ∃ (_ : 0 < k) (_ : k ≤ ch1.Φ.length), ch1.nds[k]'(by have := ch1.hlen; wr_omega) = v) ∨
      (∃ d < F.s21, Ω[(ch1.i₁ + d) % Ω.length]'(Nat.mod_lt _ F.hL_pos) = v) ∨
      (∃ k, ∃ (_ : 0 < k) (_ : k ≤ ch2.Φ.length), ch2.nds[k]'(by have := ch2.hlen; wr_omega) = v) := by
  simp only [ν, List.mem_append, F.mem_arcLabs, letterFar_mem_dropLast_reverse ch1.hlen,
    letterFar_mem_dropLast_reverse ch2.hlen, or_assoc]

theorem ν_nodup : F.ν.Nodup := by
  have hdisj_arc_ch : ∀ {i₀ steps : ℕ} (ch : LetterChord M f Ω),
      (∀ d < steps, (i₀ + d) % Ω.length ≠ ch.i₂) →
      ∀ v ∈ letterArcLabs Ω i₀ steps, v ∉ ch.nds.reverse.dropLast := fun ch hne v hv1 hv2 => by
    obtain ⟨d, hd, rfl⟩ := F.mem_arcLabs.mp hv1
    obtain ⟨k, hk0, hkm, hkeq⟩ := (letterFar_mem_dropLast_reverse ch.hlen).mp hv2
    rcases lt_or_eq_of_le hkm with hlt | rfl
    · exact ch.hinner k hk0 hlt (hkeq ▸ List.getElem_mem _)
    · rw [ch.hlast] at hkeq; exact hne d hd ((List.Nodup.getElem_inj_iff F.hΩnd).mp hkeq.symm)
  unfold ν; rw [List.nodup_append, List.nodup_append, List.nodup_append]
  refine ⟨⟨⟨letterFar_arcLabs_nodup F.hL_pos F.hΩnd (le_of_lt F.s12_spec.2.1),
      (List.dropLast_sublist _).nodup (List.nodup_reverse.mpr ch1.hnd),
      fun a ha _ hb h => hdisj_arc_ch ch1 F.s12_spec.2.2.2 a ha (h ▸ hb)⟩,
    letterFar_arcLabs_nodup F.hL_pos F.hΩnd (le_of_lt F.s21_spec.2.1), fun a ha _ hb h => ?_⟩,
    (List.dropLast_sublist _).nodup (List.nodup_reverse.mpr ch2.hnd), fun a ha _ hb h => ?_⟩
  · subst h; rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨d1, hd1, rfl⟩ := F.mem_arcLabs.mp ha; obtain ⟨d2, hd2, heq⟩ := F.mem_arcLabs.mp hb
      have := congrArg F.off ((List.Nodup.getElem_inj_iff F.hΩnd).mp heq)
      rw [F.off_arc21 hd2, F.off_arc12 hd1] at this; have := ch1.steps_spec.1; wr_omega
    · exact hdisj_arc_ch ch1 (fun d hd heq => by
        have := congrArg F.off heq
        rw [F.off_arc21 hd, show ch1.i₂ = (ch1.i₂ + 0) % Ω.length by rw [Nat.add_zero, Nat.mod_eq_of_lt ch1.hi₂],
          F.off_ch1 ch1.steps_spec.1] at this; have := ch1.steps_spec.1; wr_omega) a hb ha
  · subst h; rcases List.mem_append.mp ha with ha | ha
    · rcases List.mem_append.mp ha with ha | ha
      · exact hdisj_arc_ch ch2 (fun d hd heq => by
          have := congrArg F.off heq
          rw [F.off_arc12 hd, show ch2.i₂ = (ch2.i₂ + 0) % Ω.length by rw [Nat.add_zero, Nat.mod_eq_of_lt ch2.hi₂],
            F.off_ch2 ch2.steps_spec.1] at this; have := ch1.steps_spec.1; have := F.s21_spec.1; wr_omega) a ha hb
      · exact F.hdisj a (List.mem_reverse.mp (List.dropLast_subset _ ha))
          (List.mem_reverse.mp (List.dropLast_subset _ hb))
    · exact hdisj_arc_ch ch2 F.s21_spec.2.2.2 a ha hb

private theorem C_eq_blocks :
    F.C = letterFarArcRevFlags ch2.i₁ F.s12 ch1 ++ letterFarArcRevFlags ch1.i₁ F.s21 ch2 := by
  simp [C, letterFarArcRevFlags, revFlags, letterFarRevFlags, List.append_assoc]

private theorem ν_eq_blocks :
    F.ν = letterFarArcRevLabs ch2.i₁ F.s12 ch1 ++ letterFarArcRevLabs ch1.i₁ F.s21 ch2 := by
  simp [ν, letterFarArcRevLabs, List.append_assoc]

theorem lab_C (i : Fin F.C.length) :
    M.lab F.C[i] = some (F.ν[i.1]'(F.len_eq ▸ i.2)) := by
  have hiC := i.2; have hiν : i.1 < F.ν.length := F.len_eq ▸ hiC
  let l1 := F.s12 + ch1.Φ.length
  have hf1 : (letterFarArcRevFlags ch2.i₁ F.s12 ch1).length = l1 := letterFar_arcRevFlags_len _ _ _
  have hn1 : (letterFarArcRevLabs ch2.i₁ F.s12 ch1).length = l1 := letterFar_arcRevLabs_len _ _ _
  rw [Fin.getElem_fin]; simp only [F.C_eq_blocks, F.ν_eq_blocks]
  by_cases ha : i.1 < l1
  · rw [List.getElem_append_left (by wr_omega), List.getElem_append_left (by wr_omega)]
    exact (letterFar_arcRev_block_lab ch1 F.s12_spec.2.2.1 ha).1
  · rw [List.getElem_append_right (by wr_omega), List.getElem_append_right (by wr_omega)]
    simp only [hf1, hn1]
    exact (letterFar_arcRev_block_lab ch2 F.s21_spec.2.2.1 (k := i.1 - l1) (by have := F.C_length; dsimp [l1]; wr_omega)).1

theorem isCycle : M.IsCycle F.C := by
  have hlen := F.len_eq; have hClen := F.C_length; have hνlen := F.ν_length
  let l1 := F.s12 + ch1.Φ.length
  have hl1p : 0 < l1 := by have := F.s12_spec.1; wr_omega
  have hl2p : 0 < F.s21 + ch2.Φ.length := by have := F.s21_spec.1; wr_omega
  have h3 : 3 ≤ F.ν.length := by have := F.s12_spec.1; have := ch1.hΦ; have := F.s21_spec.1; have := ch2.hΦ; wr_omega
  refine letterIsCycle_of_labels F.hM hlen h3 F.ν_nodup F.lab_C fun i => ?_
  have hf1 : (letterFarArcRevFlags ch2.i₁ F.s12 ch1).length = l1 := letterFar_arcRevFlags_len _ _ _
  have hn1 : (letterFarArcRevLabs ch2.i₁ F.s12 ch1).length = l1 := letterFar_arcRevLabs_len _ _ _
  rw [Fin.getElem_fin]
  by_cases ha : i.1 < l1
  · have hFget : F.C[i.1]'i.2 = (letterFarArcRevFlags ch2.i₁ F.s12 ch1)[i.1]'(by wr_omega) := by
      simp only [F.C_eq_blocks]; exact List.getElem_append_left (by wr_omega)
    have hb := letterFar_arcRev_block_lab ch1 F.s12_spec.2.2.1 ha
    rw [hFget]
    by_cases ha' : i.1 + 1 < l1
    · have hmod : (i.1 + 1) % F.ν.length = i.1 + 1 := Nat.mod_eq_of_lt (by wr_omega)
      have hNget : F.ν[(i.1 + 1) % F.ν.length]'(Nat.mod_lt _ (by wr_omega)) =
          (letterFarArcRevLabs ch2.i₁ F.s12 ch1)[i.1 + 1]'(by wr_omega) := by
        simp only [hmod]; simp only [F.ν_eq_blocks]; exact List.getElem_append_left (by wr_omega)
      rw [hNget]; exact hb.2.1 ha'
    · have hmod : (i.1 + 1) % F.ν.length = l1 := by rw [show i.1 + 1 = l1 by wr_omega, Nat.mod_eq_of_lt (by wr_omega)]
      have hNget : F.ν[(i.1 + 1) % F.ν.length]'(Nat.mod_lt _ (by wr_omega)) = Ω[ch1.i₁]'ch1.hi₁ := by
        simp only [hmod]; simp only [F.ν_eq_blocks]; rw [List.getElem_append_right (by wr_omega)]
        simp only [hn1, Nat.sub_self]; exact letterFar_arcRev_head F.s21_spec.1 ch1.hi₁ ch2
      rw [hNget]; exact hb.2.2 (by wr_omega)
  · have hFget : F.C[i.1]'i.2 = (letterFarArcRevFlags ch1.i₁ F.s21 ch2)[i.1 - l1]'(by rw [letterFar_arcRevFlags_len]; dsimp [l1]; wr_omega) := by
      simp only [F.C_eq_blocks]; rw [List.getElem_append_right (by wr_omega)]; simp only [hf1]
    have hb := letterFar_arcRev_block_lab ch2 F.s21_spec.2.2.1 (k := i.1 - l1) (by dsimp [l1]; wr_omega)
    rw [hFget]
    by_cases hb' : i.1 + 1 < F.ν.length
    · have hmod : (i.1 + 1) % F.ν.length = i.1 + 1 := Nat.mod_eq_of_lt hb'
      have hNget : F.ν[(i.1 + 1) % F.ν.length]'(Nat.mod_lt _ (by wr_omega)) =
          (letterFarArcRevLabs ch1.i₁ F.s21 ch2)[i.1 - l1 + 1]'(by rw [letterFar_arcRevLabs_len]; dsimp [l1]; wr_omega) := by
        simp only [hmod]; simp only [F.ν_eq_blocks]; rw [List.getElem_append_right (by wr_omega)]
        simp only [hn1, show i.1 + 1 - l1 = i.1 - l1 + 1 by wr_omega]
      rw [hNget]; exact hb.2.1 (by dsimp [l1]; wr_omega)
    · have hmod : (i.1 + 1) % F.ν.length = 0 := by rw [show i.1 + 1 = F.ν.length by wr_omega, Nat.mod_self]
      have hNget : F.ν[(i.1 + 1) % F.ν.length]'(Nat.mod_lt _ (by wr_omega)) = Ω[ch2.i₁]'ch2.hi₁ := by
        simp only [hmod]; simp only [F.ν_eq_blocks]; rw [List.getElem_append_left (by wr_omega)]
        exact letterFar_arcRev_head F.s12_spec.1 ch2.hi₁ ch1
      rw [hNget]; exact hb.2.2 (by dsimp [l1]; wr_omega)

/-- Both ends of every edge of `F.C` carry labels in `F.ν`. -/
theorem lab_mem_C (c : Fin M.F) (hc : c ∈ F.C) :
    (∃ v ∈ F.ν, M.lab c = some v) ∧ ∃ v ∈ F.ν, M.lab (M.t0 c) = some v :=
  letterFar_lab_mem_C F.hM F.isCycle F.len_eq F.lab_C c hc

theorem lab_onCycle {z : Fin M.F} (hz : M.OnCycle F.C z) : ∃ v ∈ F.ν, M.lab z = some v :=
  letterFar_lab_onCycle F.hM F.lab_mem_C hz

/-! ## Vertex-disjointness of `ch1.C` and `ch2.C`, and disjoint kept sides -/

theorem ch1_ν_disj_ch2_ν (F : TwoChordFar ch1 ch2) {v : ℕ} (h1 : v ∈ ch1.ν) : v ∉ ch2.ν :=
  letterFar_ch_ν_disj_of_intervals F.hL_pos F.hΩnd F.off F.hdisj
    (fun _ hd => F.off_ch1 hd) (fun _ hd => F.off_ch2 hd)
    (sA := F.s12 + ch1.steps) (sB := 0)
    (by simpa [Nat.mod_eq_of_lt ch1.hi₁] using F.off_arc21 F.s21_spec.1)
    (by simpa [Nat.mod_eq_of_lt ch1.hi₂] using F.off_ch1 ch1.steps_spec.1)
    (by simpa [Nat.mod_eq_of_lt ch2.hi₁] using F.off_arc12 F.s12_spec.1)
    (by simpa [Nat.mod_eq_of_lt ch2.hi₂] using F.off_ch2 ch2.steps_spec.1)
    rfl rfl (by have := F.s12_spec.1; have := F.s21_spec.1; have := ch1.steps_spec.1; have := ch2.steps_spec.1; wr_omega)
    v h1

/-- Every flag on `ch2.C` is off the kept side of `ch1`. -/
theorem ch2_onCycle_not_ch1_side (F : TwoChordFar ch1 ch2) {z : Fin M.F} (hz : M.OnCycle ch2.C z) :
    ¬ onChosenSide M.toMap ch1.C ch1.side z :=
  letterFar_chord_onCycle_not_side (fun _ => F.ch1_ν_disj_ch2_ν) hz

/-- The kept sides of `ch1` and `ch2` are disjoint. -/
theorem disj_sides (F : TwoChordFar ch1 ch2) {z : Fin M.F} (h1 : onChosenSide M.toMap ch1.C ch1.side z) :
    ¬ onChosenSide M.toMap ch2.C ch2.side z :=
  letterFar_chord_disj_sides (fun _ => F.ch1_ν_disj_ch2_ν) h1

end TwoChordFar

end

end MinorDecomp
