module

public import MinorDecomp.Nest.Lemma107LetterHost
import all MinorDecomp.Nest.CycleSplit

/-!
# Far-side split of a sphere along two disjoint chords (Lemma 10.7, crosscap host)

For the crosscap host of Lemma 10.7 (`lem:band-step`), we cut both the refined
annulus `Ma` (along `W1` and `W2`) and the refined rectangle `Mr` (along `S2` and `S1`) into their
far sides away from the hole / cap. Both cuts have the exact same combinatorial configuration: a
sphere `M` with a simple face `f` labelled `Ω` (`Ω.Nodup`), and two vertex-disjoint chords
`ch1, ch2 : LetterChord M f Ω` whose arcs on `f` are separated by two non-empty arcs of `f` so that
the four arcs partition `Ω`.

`TwoChordFar ch1 ch2` packages this configuration and builds:
* the far cycle `C` (`arc(ch2.i₁, s12) ++ rev(ch1.Φ) ++ arc(ch1.i₁, s21) ++ rev(ch2.Φ)`) and its
  distinct label list `ν`;
* the exact characterization `onChosenSide_iff`: a flag lies on the far side of `C` iff it is not
  in `f` and not on the kept side of either chord;
* `disj_sides`: the kept sides of `ch1` and `ch2` are disjoint;
* `farMap`: the split sphere `M.splitSide ... C ... side`, with its sealing face labels, node
  characterizations (off the arcs, and intersections with `ch1.piece` / `ch2.piece`), and cell
  classification for a `LetterSource`.
-/

namespace MinorDecomp

@[expose] public section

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

theorem hi12_ne (F : TwoChordFar ch1 ch2) : ch1.i₂ ≠ ch2.i₁ := by
  intro h
  have hmem1 : Ω[ch1.i₂]'ch1.hi₂ ∈ ch1.nds := by
    rw [← ch1.hlast]; exact List.getElem_mem _
  have hmem2 : Ω[ch2.i₁]'ch2.hi₁ ∈ ch2.nds := by
    rw [← ch2.hfirst]; exact List.getElem_mem _
  exact F.hdisj _ hmem1 (by simp only [h]; exact hmem2)

theorem hi21_ne (F : TwoChordFar ch1 ch2) : ch2.i₂ ≠ ch1.i₁ := by
  intro h
  have hmem1 : Ω[ch1.i₁]'ch1.hi₁ ∈ ch1.nds := by
    rw [← ch1.hfirst]; exact List.getElem_mem _
  have hmem2 : Ω[ch2.i₂]'ch2.hi₂ ∈ ch2.nds := by
    rw [← ch2.hlast]; exact List.getElem_mem _
  exact F.hdisj _ hmem1 (by simp only [← h]; exact hmem2)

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

theorem add_off_mod {m : ℕ} (hm : m < Ω.length) : (ch2.i₁ + F.off m) % Ω.length = m := by
  unfold off
  have h2 := ch2.hi₁
  rcases letter_mod_lt_two (x := m + Ω.length - ch2.i₁) (L := Ω.length) (by wr_omega) with
    ⟨_, h⟩ | ⟨_, h⟩
  · rw [h]
    rcases letter_mod_lt_two (x := ch2.i₁ + (m + Ω.length - ch2.i₁)) (L := Ω.length)
      (by wr_omega) with ⟨_, h'⟩ | ⟨_, h'⟩ <;> wr_omega
  · rw [h]
    rcases letter_mod_lt_two (x := ch2.i₁ + (m + Ω.length - ch2.i₁ - Ω.length)) (L := Ω.length)
      (by wr_omega) with ⟨_, h'⟩ | ⟨_, h'⟩ <;> wr_omega

theorem off_add_mod {d : ℕ} (hd : d < Ω.length) : F.off ((ch2.i₁ + d) % Ω.length) = d := by
  unfold off
  have h2 := ch2.hi₁
  rcases letter_mod_lt_two (x := ch2.i₁ + d) (L := Ω.length) (by wr_omega) with ⟨_, h⟩ | ⟨_, h⟩
  · rw [h, show ch2.i₁ + d + Ω.length - ch2.i₁ = d + Ω.length by wr_omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hd]
  · rw [h, show ch2.i₁ + d - Ω.length + Ω.length - ch2.i₁ = d by wr_omega, Nat.mod_eq_of_lt hd]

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
  have ht : t < Ω.length := F.off_lt m
  have htm : (ch2.i₁ + t) % Ω.length = m := F.add_off_mod hm
  by_cases h1 : t < F.s12
  · exact Or.inl ⟨t, h1, htm⟩
  by_cases h2 : t < F.s12 + ch1.steps
  · refine Or.inr (Or.inl ⟨t - F.s12, by wr_omega, ?_⟩)
    rw [← F.s12_spec.2.2.1, Nat.mod_add_mod, show ch2.i₁ + F.s12 + (t - F.s12) = ch2.i₁ + t by wr_omega,
      htm]
  by_cases h3 : t < F.s12 + ch1.steps + F.s21
  · refine Or.inr (Or.inr (Or.inl ⟨t - (F.s12 + ch1.steps), by wr_omega, ?_⟩))
    rw [← F.add_s12_s1, Nat.mod_add_mod,
      show ch2.i₁ + (F.s12 + ch1.steps) + (t - (F.s12 + ch1.steps)) = ch2.i₁ + t by wr_omega, htm]
  · refine Or.inr (Or.inr (Or.inr ⟨t - (F.s12 + ch1.steps + F.s21), by wr_omega, ?_⟩))
    rw [← F.add_s12_s1_s21, Nat.mod_add_mod,
      show ch2.i₁ + (F.s12 + ch1.steps + F.s21) + (t - (F.s12 + ch1.steps + F.s21)) = ch2.i₁ + t by wr_omega,
      htm]

/-- Offsets of the four arcs from `ch2.i₁` are pairwise disjoint intervals of `[0, Ω.length)`. -/
theorem off_arc12 {d : ℕ} (hd : d < F.s12) :
    F.off ((ch2.i₁ + d) % Ω.length) = d :=
  F.off_add_mod (by have := F.hsum; unfold s12 at *; wr_omega)

theorem off_ch1 {d : ℕ} (hd : d < ch1.steps) :
    F.off ((ch1.i₂ + d) % Ω.length) = F.s12 + d := by
  have h1 : (ch1.i₂ + d) % Ω.length = (ch2.i₁ + (F.s12 + d)) % Ω.length := by
    rw [← F.s12_spec.2.2.1, Nat.mod_add_mod, Nat.add_assoc]
  rw [h1]
  exact F.off_add_mod (by have := F.hsum; unfold s12 at *; wr_omega)

theorem off_arc21 {d : ℕ} (hd : d < F.s21) :
    F.off ((ch1.i₁ + d) % Ω.length) = F.s12 + ch1.steps + d := by
  have h1 : (ch1.i₁ + d) % Ω.length = (ch2.i₁ + (F.s12 + ch1.steps + d)) % Ω.length := by
    rw [← F.add_s12_s1, Nat.mod_add_mod, Nat.add_assoc]
  rw [h1]
  exact F.off_add_mod (by have := F.hsum; unfold s12 s21 at *; wr_omega)

theorem off_ch2 {d : ℕ} (hd : d < ch2.steps) :
    F.off ((ch2.i₂ + d) % Ω.length) = F.s12 + ch1.steps + F.s21 + d := by
  have h1 : (ch2.i₂ + d) % Ω.length = (ch2.i₁ + (F.s12 + ch1.steps + F.s21 + d)) % Ω.length := by
    rw [← F.add_s12_s1_s21, Nat.mod_add_mod, Nat.add_assoc]
  rw [h1]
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
    List.length_dropLast, List.length_reverse, ch1.hlen, ch2.hlen]
  wr_omega

theorem len_eq : F.C.length = F.ν.length := by rw [F.C_length, F.ν_length]

private theorem revFlags_getElem {Φ : List (Fin M.F)} {k : ℕ} (hk : k < Φ.length) :
    (revFlags Φ)[k]'(by simp [revFlags, hk]) = M.t0 (Φ[Φ.length - 1 - k]'(by wr_omega)) := by
  simp [revFlags, List.getElem_reverse]

private theorem dropLast_reverse_getElem {nds : List ℕ} {m k : ℕ}
    (hlen : nds.length = m + 1) (hk : k < m) :
    nds.reverse.dropLast[k]'(by simp [hlen]; wr_omega) = nds[m - k]'(by wr_omega) := by
  rw [List.getElem_dropLast, List.getElem_reverse]
  congr 1; wr_omega

private theorem rev_chord_lab (ch : LetterChord M f Ω) {k : ℕ} (hk : k < ch.Φ.length) :
    M.lab ((revFlags ch.Φ)[k]'(by simp [revFlags, hk])) =
      some (ch.nds.reverse.dropLast[k]'(by simp [ch.hlen]; wr_omega)) ∧
    M.lab (M.t0 ((revFlags ch.Φ)[k]'(by simp [revFlags, hk]))) =
      some (ch.nds[ch.Φ.length - 1 - k]'(by have := ch.hlen; wr_omega)) := by
  rw [revFlags_getElem hk, dropLast_reverse_getElem ch.hlen hk]
  have h1 := ch.hlab ⟨ch.Φ.length - 1 - k, by wr_omega⟩
  simp only [Fin.getElem_fin] at h1
  refine ⟨?_, ?_⟩
  · rw [h1.2]; congr 2; wr_omega
  · rw [ch.hM.1.t0_t0]
    exact h1.1

private theorem mem_dropLast_reverse {nds : List ℕ} {m : ℕ} (hlen : nds.length = m + 1) {v : ℕ} :
    v ∈ nds.reverse.dropLast ↔ ∃ k, ∃ (_ : 0 < k) (_ : k ≤ m), nds[k]'(by wr_omega) = v := by
  constructor
  · intro hv
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
    have hj' : j < m := by simp [hlen] at hj; wr_omega
    rw [dropLast_reverse_getElem hlen hj']
    exact ⟨m - j, by wr_omega, by wr_omega, rfl⟩
  · rintro ⟨k, hk0, hkm, rfl⟩
    refine List.mem_iff_getElem.mpr ⟨m - k, by simp [hlen]; wr_omega, ?_⟩
    rw [dropLast_reverse_getElem hlen (by wr_omega)]
    congr 1; wr_omega

theorem mem_arcLabs (F : TwoChordFar ch1 ch2) {i₀ steps v : ℕ} :
    v ∈ letterArcLabs Ω i₀ steps ↔
      ∃ d < steps, Ω[(i₀ + d) % Ω.length]'(Nat.mod_lt _ F.hL_pos) = v := by
  simp only [letterArcLabs, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨d, hd, rfl⟩
    exact ⟨d, hd, (List.getD_eq_getElem Ω 0 (Nat.mod_lt _ F.hL_pos)).symm⟩
  · rintro ⟨d, hd, rfl⟩
    exact ⟨d, hd, List.getD_eq_getElem Ω 0 (Nat.mod_lt _ F.hL_pos)⟩

private theorem arcLabs_nodup (F : TwoChordFar ch1 ch2) {i₀ steps : ℕ} (hs : steps ≤ Ω.length) :
    (letterArcLabs Ω i₀ steps).Nodup := by
  unfold letterArcLabs
  refine List.Nodup.map_on (fun x hx y hy hxy => ?_) List.nodup_range
  have hx' := List.mem_range.mp hx
  have hy' := List.mem_range.mp hy
  rw [List.getD_eq_getElem Ω 0 (Nat.mod_lt _ F.hL_pos),
    List.getD_eq_getElem Ω 0 (Nat.mod_lt _ F.hL_pos)] at hxy
  have hmod := (List.Nodup.getElem_inj_iff F.hΩnd).mp hxy
  have h1 := Nat.mod_lt i₀ F.hL_pos
  have h1' : (i₀ % Ω.length + x) % Ω.length = (i₀ % Ω.length + y) % Ω.length := by
    rwa [Nat.mod_add_mod, Nat.mod_add_mod]
  rcases letter_mod_lt_two (x := i₀ % Ω.length + x) (L := Ω.length) (by wr_omega) with ⟨_, ha⟩ | ⟨_, ha⟩ <;>
  rcases letter_mod_lt_two (x := i₀ % Ω.length + y) (L := Ω.length) (by wr_omega) with ⟨_, hb⟩ | ⟨_, hb⟩ <;>
  wr_omega

theorem mem_ν_iff {v : ℕ} :
    v ∈ F.ν ↔
      (∃ d < F.s12, Ω[(ch2.i₁ + d) % Ω.length]'(Nat.mod_lt _ F.hL_pos) = v) ∨
      (∃ k, ∃ (_ : 0 < k) (_ : k ≤ ch1.Φ.length), ch1.nds[k]'(by have := ch1.hlen; wr_omega) = v) ∨
      (∃ d < F.s21, Ω[(ch1.i₁ + d) % Ω.length]'(Nat.mod_lt _ F.hL_pos) = v) ∨
      (∃ k, ∃ (_ : 0 < k) (_ : k ≤ ch2.Φ.length), ch2.nds[k]'(by have := ch2.hlen; wr_omega) = v) := by
  simp only [ν, List.mem_append, F.mem_arcLabs, mem_dropLast_reverse ch1.hlen,
    mem_dropLast_reverse ch2.hlen, or_assoc]

theorem ν_nodup : F.ν.Nodup := by
  have hnd12 : (letterArcLabs Ω ch2.i₁ F.s12).Nodup := F.arcLabs_nodup (le_of_lt F.s12_spec.2.1)
  have hnd21 : (letterArcLabs Ω ch1.i₁ F.s21).Nodup := F.arcLabs_nodup (le_of_lt F.s21_spec.2.1)
  have hnd_c1 : ch1.nds.reverse.dropLast.Nodup :=
    (List.dropLast_sublist _).nodup (List.nodup_reverse.mpr ch1.hnd)
  have hnd_c2 : ch2.nds.reverse.dropLast.Nodup :=
    (List.dropLast_sublist _).nodup (List.nodup_reverse.mpr ch2.hnd)
  have hdisj_arc_ch : ∀ {i₀ steps : ℕ} (ch : LetterChord M f Ω),
      (∀ d < steps, (i₀ + d) % Ω.length ≠ ch.i₂) →
      ∀ v ∈ letterArcLabs Ω i₀ steps, v ∉ ch.nds.reverse.dropLast := by
    intro i₀ steps ch hne v hv1 hv2
    obtain ⟨d, hd, rfl⟩ := F.mem_arcLabs.mp hv1
    obtain ⟨k, hk0, hkm, hkeq⟩ := (mem_dropLast_reverse ch.hlen).mp hv2
    rcases lt_or_eq_of_le hkm with hlt | rfl
    · exact ch.hinner k hk0 hlt (hkeq ▸ List.getElem_mem _)
    · rw [ch.hlast] at hkeq
      exact hne d hd ((List.Nodup.getElem_inj_iff F.hΩnd).mp hkeq.symm)
  have h12_21 : ∀ v ∈ letterArcLabs Ω ch2.i₁ F.s12, v ∉ letterArcLabs Ω ch1.i₁ F.s21 := by
    intro v h1 h2
    obtain ⟨d1, hd1, rfl⟩ := F.mem_arcLabs.mp h1
    obtain ⟨d2, hd2, heq⟩ := F.mem_arcLabs.mp h2
    have hmod := (List.Nodup.getElem_inj_iff F.hΩnd).mp heq
    have := congrArg F.off hmod
    rw [F.off_arc21 hd2, F.off_arc12 hd1] at this
    have := ch1.steps_spec.1
    wr_omega
  have hc1_c2 : ∀ v ∈ ch1.nds.reverse.dropLast, v ∉ ch2.nds.reverse.dropLast := fun v h1 h2 =>
    F.hdisj v (List.mem_reverse.mp (List.dropLast_subset _ h1))
      (List.mem_reverse.mp (List.dropLast_subset _ h2))
  unfold ν
  rw [List.nodup_append, List.nodup_append, List.nodup_append]
  refine ⟨⟨⟨hnd12, hnd_c1, ?_⟩, hnd21, ?_⟩, hnd_c2, ?_⟩
  · intro a ha b hb hab; subst hab
    exact hdisj_arc_ch ch1 F.s12_spec.2.2.2 a ha hb
  · intro a ha b hb hab; subst hab
    rcases List.mem_append.mp ha with ha | ha
    · exact h12_21 a ha hb
    · exact hdisj_arc_ch ch1 (fun d hd heq => by
        have := congrArg F.off heq
        rw [F.off_arc21 hd, show ch1.i₂ = (ch1.i₂ + 0) % Ω.length by
          rw [Nat.add_zero, Nat.mod_eq_of_lt ch1.hi₂], F.off_ch1 ch1.steps_spec.1] at this
        have := ch1.steps_spec.1; wr_omega) a hb ha
  · intro a ha b hb hab; subst hab
    rcases List.mem_append.mp ha with ha | ha
    · rcases List.mem_append.mp ha with ha | ha
      · exact hdisj_arc_ch ch2 (fun d hd heq => by
          have := congrArg F.off heq
          rw [F.off_arc12 hd, show ch2.i₂ = (ch2.i₂ + 0) % Ω.length by
            rw [Nat.add_zero, Nat.mod_eq_of_lt ch2.hi₂], F.off_ch2 ch2.steps_spec.1] at this
          have := ch1.steps_spec.1; have := F.s21_spec.1; wr_omega) a ha hb
      · exact hc1_c2 a ha hb
    · exact hdisj_arc_ch ch2 F.s21_spec.2.2.2 a ha hb

/-- Helper for indexing into a 4-part concatenated list. -/
private theorem getElem_append4 {α : Type*} (A B C D : List α) {i : ℕ}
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
      List.getElem_append_left (by simp only [List.length_append]; wr_omega),
      List.getElem_append_left h]
  · rw [List.getElem_append_left (by simp only [List.length_append]; wr_omega),
      List.getElem_append_left (by simp only [List.length_append]; wr_omega),
      List.getElem_append_right h1]
  · rw [List.getElem_append_left (by simp only [List.length_append]; wr_omega),
      List.getElem_append_right (by simp only [List.length_append]; wr_omega)]
    congr 1; simp only [List.length_append]; wr_omega
  · rw [List.getElem_append_right (by simp only [List.length_append]; wr_omega)]
    congr 1; simp only [List.length_append]; wr_omega

theorem lab_C (i : Fin F.C.length) :
    M.lab F.C[i] = some (F.ν[i.1]'(F.len_eq ▸ i.2)) := by
  have hiC := i.2
  have hiν : i.1 < F.ν.length := F.len_eq ▸ hiC
  have h1 := getElem_append4 (letterArcFlags M.toMap f ch2.i₁ F.s12) (revFlags ch1.Φ)
    (letterArcFlags M.toMap f ch1.i₁ F.s21) (revFlags ch2.Φ) hiC
  have h2 := getElem_append4 (letterArcLabs Ω ch2.i₁ F.s12) ch1.nds.reverse.dropLast
    (letterArcLabs Ω ch1.i₁ F.s21) ch2.nds.reverse.dropLast hiν
  have hl1 : (letterArcFlags M.toMap f ch2.i₁ F.s12).length = F.s12 := by simp [letterArcFlags]
  have hl2 : (revFlags ch1.Φ).length = ch1.Φ.length := by simp [revFlags]
  have hl3 : (letterArcFlags M.toMap f ch1.i₁ F.s21).length = F.s21 := by simp [letterArcFlags]
  have hl1' : (letterArcLabs Ω ch2.i₁ F.s12).length = F.s12 := by simp [letterArcLabs]
  have hl2' : ch1.nds.reverse.dropLast.length = ch1.Φ.length := by simp [ch1.hlen]
  have hl3' : (letterArcLabs Ω ch1.i₁ F.s21).length = F.s21 := by simp [letterArcLabs]
  rw [Fin.getElem_fin]
  by_cases ha : i.1 < F.s12
  · rw [show F.C[i.1] = _ from h1.1 (by wr_omega), show F.ν[i.1] = _ from h2.1 (by wr_omega)]
    simp [letterArcFlags, letterArcLabs, letterLab_faceStep F.hM F.hΩ]
  by_cases hb : i.1 < F.s12 + ch1.Φ.length
  · rw [show F.C[i.1] = _ from h1.2.1 (by wr_omega) (by wr_omega),
      show F.ν[i.1] = _ from h2.2.1 (by wr_omega) (by wr_omega)]
    simp only [hl1, hl1']
    exact (rev_chord_lab ch1 (k := i.1 - F.s12) (by wr_omega)).1
  by_cases hc : i.1 < F.s12 + ch1.Φ.length + F.s21
  · rw [show F.C[i.1] = _ from h1.2.2.1 (by wr_omega) (by wr_omega),
      show F.ν[i.1] = _ from h2.2.2.1 (by wr_omega) (by wr_omega)]
    simp only [hl1, hl2, hl1', hl2']
    simp [letterArcFlags, letterArcLabs, letterLab_faceStep F.hM F.hΩ]
  · rw [show F.C[i.1] = _ from h1.2.2.2 (by wr_omega),
      show F.ν[i.1] = _ from h2.2.2.2 (by wr_omega)]
    simp only [hl1, hl2, hl3, hl1', hl2', hl3']
    have hlt : i.1 - F.s12 - ch1.Φ.length - F.s21 < ch2.Φ.length := by
      have := F.C_length; wr_omega
    exact (rev_chord_lab ch2 hlt).1

theorem isCycle : M.IsCycle F.C := by
  have hlen := F.len_eq
  have hClen := F.C_length
  have hνlen := F.ν_length
  have h3 : 3 ≤ F.ν.length := by
    have := F.s12_spec.1; have := ch1.hΦ; have := F.s21_spec.1; have := ch2.hΦ; wr_omega
  refine letterIsCycle_of_labels F.hM hlen h3 F.ν_nodup F.lab_C fun i => ?_
  have hiC := i.2
  have hnext_lt : (i.1 + 1) % F.ν.length < F.ν.length := Nat.mod_lt _ (by wr_omega)
  have h1 := getElem_append4 (letterArcFlags M.toMap f ch2.i₁ F.s12) (revFlags ch1.Φ)
    (letterArcFlags M.toMap f ch1.i₁ F.s21) (revFlags ch2.Φ) hiC
  have h2 := getElem_append4 (letterArcLabs Ω ch2.i₁ F.s12) ch1.nds.reverse.dropLast
    (letterArcLabs Ω ch1.i₁ F.s21) ch2.nds.reverse.dropLast hnext_lt
  have hl1 : (letterArcFlags M.toMap f ch2.i₁ F.s12).length = F.s12 := by simp [letterArcFlags]
  have hl2 : (revFlags ch1.Φ).length = ch1.Φ.length := by simp [revFlags]
  have hl3 : (letterArcFlags M.toMap f ch1.i₁ F.s21).length = F.s21 := by simp [letterArcFlags]
  have hl1' : (letterArcLabs Ω ch2.i₁ F.s12).length = F.s12 := by simp [letterArcLabs]
  have hl2' : ch1.nds.reverse.dropLast.length = ch1.Φ.length := by simp [ch1.hlen]
  have hl3' : (letterArcLabs Ω ch1.i₁ F.s21).length = F.s21 := by simp [letterArcLabs]
  rw [Fin.getElem_fin]
  by_cases ha : i.1 < F.s12
  · rw [show F.C[i.1] = _ from h1.1 (by wr_omega)]
    simp only [letterArcFlags, List.getElem_map, List.getElem_range, letterLab_t0_faceStep F.hM F.hΩ]
    by_cases ha' : i.1 + 1 < F.s12
    · have hmod : (i.1 + 1) % F.ν.length = i.1 + 1 := Nat.mod_eq_of_lt (by wr_omega)
      rw [show F.ν[(i.1 + 1) % F.ν.length] = _ from h2.1 (by wr_omega)]
      simp [letterArcLabs, hmod, Nat.add_assoc]
    · have hmod : (i.1 + 1) % F.ν.length = F.s12 := by
        rw [show i.1 + 1 = F.s12 by wr_omega, Nat.mod_eq_of_lt (by have := ch1.hΦ; wr_omega)]
      rw [show F.ν[(i.1 + 1) % F.ν.length] = _ from h2.2.1 (by wr_omega) (by have := ch1.hΦ; wr_omega)]
      simp only [hl1', hmod, Nat.sub_self]
      rw [dropLast_reverse_getElem ch1.hlen ch1.hΦ]
      simp only [Nat.sub_zero, ch1.hlast,
        show ch2.i₁ + i.1 + 1 = ch2.i₁ + F.s12 by wr_omega, F.s12_spec.2.2.1,
        List.getD_eq_getElem _ _ ch1.hi₂]
  by_cases hb : i.1 < F.s12 + ch1.Φ.length
  · rw [show F.C[i.1] = _ from h1.2.1 (by wr_omega) (by wr_omega)]
    simp only [hl1]
    rw [(rev_chord_lab ch1 (k := i.1 - F.s12) (by wr_omega)).2]
    by_cases hb' : i.1 + 1 < F.s12 + ch1.Φ.length
    · have hmod : (i.1 + 1) % F.ν.length = i.1 + 1 := Nat.mod_eq_of_lt (by wr_omega)
      rw [show F.ν[(i.1 + 1) % F.ν.length] = _ from h2.2.1 (by wr_omega) (by wr_omega)]
      simp only [hl1', hmod]
      rw [dropLast_reverse_getElem ch1.hlen (by wr_omega)]
      congr 2; wr_omega
    · have hmod : (i.1 + 1) % F.ν.length = F.s12 + ch1.Φ.length := by
        rw [show i.1 + 1 = F.s12 + ch1.Φ.length by wr_omega,
          Nat.mod_eq_of_lt (by have := F.s21_spec.1; wr_omega)]
      rw [show F.ν[(i.1 + 1) % F.ν.length] = _ from h2.2.2.1 (by wr_omega) (by have := F.s21_spec.1; wr_omega)]
      simp only [hl2', hmod, letterArcLabs, List.getElem_map, List.getElem_range, List.length_map,
        List.length_range, show F.s12 + ch1.Φ.length - F.s12 - ch1.Φ.length = 0 by wr_omega,
        Nat.add_zero, Nat.mod_eq_of_lt ch1.hi₁, List.getD_eq_getElem _ _ ch1.hi₁]
      simp only [show ch1.Φ.length - 1 - (i.1 - F.s12) = 0 by wr_omega, ch1.hfirst]
  by_cases hc : i.1 < F.s12 + ch1.Φ.length + F.s21
  · rw [show F.C[i.1] = _ from h1.2.2.1 (by wr_omega) (by wr_omega)]
    simp only [hl2, letterArcFlags, List.getElem_map, List.getElem_range,
      letterLab_t0_faceStep F.hM F.hΩ]
    by_cases hc' : i.1 + 1 < F.s12 + ch1.Φ.length + F.s21
    · have hmod : (i.1 + 1) % F.ν.length = i.1 + 1 := Nat.mod_eq_of_lt (by wr_omega)
      rw [show F.ν[(i.1 + 1) % F.ν.length] = _ from h2.2.2.1 (by wr_omega) (by wr_omega)]
      simp only [hl2', hmod, letterArcLabs, List.getElem_map, List.getElem_range]
      congr 3; simp only [List.length_map, List.length_range]; wr_omega
    · have hmod : (i.1 + 1) % F.ν.length = F.s12 + ch1.Φ.length + F.s21 := by
        rw [show i.1 + 1 = F.s12 + ch1.Φ.length + F.s21 by wr_omega,
          Nat.mod_eq_of_lt (by have := ch2.hΦ; wr_omega)]
      rw [show F.ν[(i.1 + 1) % F.ν.length] = _ from h2.2.2.2 (by wr_omega)]
      simp only [hl1', hl2', hl3', hmod,
        show F.s12 + ch1.Φ.length + F.s21 - F.s12 - ch1.Φ.length - F.s21 = 0 by wr_omega]
      rw [dropLast_reverse_getElem ch2.hlen ch2.hΦ]
      simp only [Nat.sub_zero, ch2.hlast, List.length_map, List.length_range,
        show ch1.i₁ + (i.1 - F.s12 - ch1.Φ.length) + 1 = ch1.i₁ + F.s21 by wr_omega,
        F.s21_spec.2.2.1, List.getD_eq_getElem _ _ ch2.hi₂]
  · rw [show F.C[i.1] = _ from h1.2.2.2 (by wr_omega)]
    simp only [hl1, hl2, hl3]
    have hlt : i.1 - F.s12 - ch1.Φ.length - F.s21 < ch2.Φ.length := by wr_omega
    rw [(rev_chord_lab ch2 hlt).2]
    by_cases hd' : i.1 + 1 < F.ν.length
    · have hmod : (i.1 + 1) % F.ν.length = i.1 + 1 := Nat.mod_eq_of_lt hd'
      rw [show F.ν[(i.1 + 1) % F.ν.length] = _ from h2.2.2.2 (by wr_omega)]
      simp only [hl1', hl2', hl3', hmod]
      rw [dropLast_reverse_getElem ch2.hlen (by wr_omega)]
      congr 2; wr_omega
    · have hmod : (i.1 + 1) % F.ν.length = 0 := by
        rw [show i.1 + 1 = F.ν.length by wr_omega, Nat.mod_self]
      rw [show F.ν[(i.1 + 1) % F.ν.length] = _ from h2.1 (by have := F.s12_spec.1; wr_omega)]
      simp only [hmod, letterArcLabs, List.getElem_map, List.getElem_range, Nat.add_zero,
        Nat.mod_eq_of_lt ch2.hi₁, List.getD_eq_getElem _ _ ch2.hi₁]
      simp only [show ch2.Φ.length - 1 - (i.1 - F.s12 - ch1.Φ.length - F.s21) = 0 by wr_omega,
        ch2.hfirst]

/-- Both ends of every edge of `F.C` carry labels in `F.ν`. -/
theorem lab_mem_C (c : Fin M.F) (hc : c ∈ F.C) :
    (∃ v ∈ F.ν, M.lab c = some v) ∧ ∃ v ∈ F.ν, M.lab (M.t0 c) = some v := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
  have hpos : 0 < F.C.length := F.isCycle.1
  refine ⟨⟨_, List.getElem_mem _, F.lab_C ⟨i, hi⟩⟩, ?_⟩
  have hsv := F.isCycle.2.2.2 ⟨i, hi⟩
  simp only [Fin.getElem_fin] at hsv
  have hlt : (i + 1) % F.C.length < F.ν.length := F.len_eq ▸ Nat.mod_lt _ hpos
  refine ⟨F.ν[(i + 1) % F.C.length]'hlt, List.getElem_mem _, ?_⟩
  rw [letterLab_eq_of_sameVertex F.hM hsv]
  exact F.lab_C ⟨_, Nat.mod_lt _ hpos⟩

theorem lab_onCycle {z : Fin M.F} (hz : M.OnCycle F.C z) : ∃ v ∈ F.ν, M.lab z = some v := by
  obtain ⟨c, hc, hse⟩ := hz
  obtain ⟨⟨v, hv, hl⟩, ⟨w, hw, hl0⟩⟩ := F.lab_mem_C c hc
  rcases (Map.sameEdge_iff F.hM.1).mp hse with rfl | rfl | rfl | rfl
  · exact ⟨v, hv, hl⟩
  · exact ⟨w, hw, hl0⟩
  · exact ⟨v, hv, ((F.hM.2.1 _).2).trans hl⟩
  · refine ⟨w, hw, ?_⟩
    rw [F.hM.1.t0_t2, (F.hM.2.1 _).2]; exact hl0

/-! ## Vertex-disjointness of `ch1.C` and `ch2.C`, and disjoint kept sides -/

theorem ch1_ν_disj_ch2_ν (F : TwoChordFar ch1 ch2) {v : ℕ} (h1 : v ∈ ch1.ν) : v ∉ ch2.ν := by
  intro h2
  have hmem : ∀ (ch : LetterChord M f Ω) {u : ℕ}, u ∈ ch.ν →
      u ∈ ch.nds ∨ ∃ d < ch.steps, Ω[(ch.i₂ + d) % Ω.length]'(Nat.mod_lt _ F.hL_pos) = u := by
    intro ch u hu
    rcases List.mem_append.mp hu with h | h
    · exact Or.inl (List.mem_of_mem_take h)
    · exact Or.inr (F.mem_arcLabs.mp h)
  have harc_nds : ∀ {cA cB : LetterChord M f Ω}, (∀ w ∈ cA.nds, w ∉ cB.nds) →
      (∀ d < cA.steps, (cA.i₂ + d) % Ω.length ≠ cB.i₁ ∧ (cA.i₂ + d) % Ω.length ≠ cB.i₂) →
      ∀ d < cA.steps, Ω[(cA.i₂ + d) % Ω.length]'(Nat.mod_lt _ F.hL_pos) ∉ cB.nds := by
    intro cA cB _ hne d hd hmemB
    obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hmemB
    by_cases hk0 : k = 0
    · subst hk0; rw [cB.hfirst] at hkeq
      exact (hne d hd).1 ((List.Nodup.getElem_inj_iff F.hΩnd).mp hkeq.symm)
    by_cases hkl : k = cB.Φ.length
    · subst hkl; rw [cB.hlast] at hkeq
      exact (hne d hd).2 ((List.Nodup.getElem_inj_iff F.hΩnd).mp hkeq.symm)
    · have hklt : k < cB.Φ.length := by have := cB.hlen; wr_omega
      exact cB.hinner k (by wr_omega) hklt (hkeq ▸ List.getElem_mem _)
  have h1ne2 : ∀ d < ch1.steps, (ch1.i₂ + d) % Ω.length ≠ ch2.i₁ ∧ (ch1.i₂ + d) % Ω.length ≠ ch2.i₂ := by
    intro d hd
    have ho := F.off_ch1 hd
    have hsum := F.hsum; have hs12 := F.s12_spec.1; have hs21 := F.s21_spec.1
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := congrArg F.off h; rw [ho, show ch2.i₁ = (ch2.i₁ + 0) % Ω.length by
        rw [Nat.add_zero, Nat.mod_eq_of_lt ch2.hi₁], F.off_arc12 hs12] at this; wr_omega
    · have := congrArg F.off h; rw [ho, show ch2.i₂ = (ch2.i₂ + 0) % Ω.length by
        rw [Nat.add_zero, Nat.mod_eq_of_lt ch2.hi₂], F.off_ch2 ch2.steps_spec.1] at this; wr_omega
  have h2ne1 : ∀ d < ch2.steps, (ch2.i₂ + d) % Ω.length ≠ ch1.i₁ ∧ (ch2.i₂ + d) % Ω.length ≠ ch1.i₂ := by
    intro d hd
    have ho := F.off_ch2 hd
    have hsum := F.hsum; have hs12 := F.s12_spec.1; have hs21 := F.s21_spec.1
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := congrArg F.off h; rw [ho, show ch1.i₁ = (ch1.i₁ + 0) % Ω.length by
        rw [Nat.add_zero, Nat.mod_eq_of_lt ch1.hi₁], F.off_arc21 hs21] at this; wr_omega
    · have := congrArg F.off h; rw [ho, show ch1.i₂ = (ch1.i₂ + 0) % Ω.length by
        rw [Nat.add_zero, Nat.mod_eq_of_lt ch1.hi₂], F.off_ch1 ch1.steps_spec.1] at this; wr_omega
  rcases hmem ch1 h1 with h1' | ⟨d1, hd1, rfl⟩ <;> rcases hmem ch2 h2 with h2' | ⟨d2, hd2, heq⟩
  · exact F.hdisj v h1' h2'
  · exact harc_nds (fun w hw1 hw2 => F.hdisj w hw2 hw1) h2ne1 d2 hd2 (heq ▸ h1')
  · exact harc_nds F.hdisj h1ne2 d1 hd1 h2'
  · have hmod := (List.Nodup.getElem_inj_iff F.hΩnd).mp heq
    have := congrArg F.off hmod
    rw [F.off_ch2 hd2, F.off_ch1 hd1] at this
    have := F.s21_spec.1; wr_omega

/-- Every flag on `ch2.C` is off the kept side of `ch1`. -/
theorem ch2_onCycle_not_ch1_side (F : TwoChordFar ch1 ch2) {z : Fin M.F} (hz : M.OnCycle ch2.C z) :
    ¬ onChosenSide M.toMap ch1.C ch1.side z := by
  have hall : ∀ k (hk : k < ch2.C.length),
      M.SameFaceSide ch1.C ch2.C[k] ch2.C[0] := by
    intro k
    induction k with
    | zero => intro _; exact Relation.EqvGen.refl _
    | succ k ih =>
      intro hk
      have hlink := ch2.isCycle.2.2.2 ⟨k, by wr_omega⟩
      simp only [Fin.getElem_fin, Nat.mod_eq_of_lt hk] at hlink
      have hlab := ch2.lab_C ⟨k + 1, hk⟩
      simp only [Fin.getElem_fin] at hlab
      have hoff : ∀ c ∈ ch1.C, ¬ M.SameVertex c ch2.C[k + 1] := by
        intro c hc hsv
        obtain ⟨⟨v1, hv1, hl1⟩, _⟩ := ch1.lab_mem c hc
        rw [letterLab_eq_of_sameVertex F.hM hsv, hlab] at hl1
        exact F.ch1_ν_disj_ch2_ν hv1 (Option.some.inj hl1 ▸ List.getElem_mem _)
      have hsv_side := Map.sameFaceSide_of_sameVertex_not_on_cycle F.hM.1 ch1.isCycle hoff
        (Map.sameVertex_symm hlink)
      have ht0_side : M.SameFaceSide ch1.C (M.t0 ch2.C[k]) ch2.C[k] :=
        Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl)))
      exact Relation.EqvGen.trans _ _ _ hsv_side
        (Relation.EqvGen.trans _ _ _ ht0_side (ih (by wr_omega)))
  have harc_idx : ch2.Φ.length < ch2.C.length := by
    simp [LetterChord.C, letterArcFlags]; exact ch2.steps_spec.1
  have harc_sf : M.SameFace f ch2.C[ch2.Φ.length] := by
    have h0 : ch2.C[ch2.Φ.length]'harc_idx = M.faceStep^[ch2.i₂] f := by
      have := ch2.C_arc 0 ch2.steps_spec.1
      simpa using this
    rw [h0]; exact M.toMap.sameFace_faceStep_iterate f _
  have hnot_on : ∀ w, M.OnCycle ch2.C w → ¬ M.OnCycle ch1.C w := by
    intro w hw h1
    obtain ⟨v1, hv1, hl1⟩ := ch1.lab_onCycle h1
    obtain ⟨v2, hv2, hl2⟩ := ch2.lab_onCycle hw
    rw [hl1] at hl2
    exact F.ch1_ν_disj_ch2_ν hv1 (Option.some.inj hl2 ▸ hv2)
  obtain ⟨c, hc, hse⟩ := hz
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
  have hcz : M.SameFaceSide ch1.C z ch2.C[k] := by
    have hno := hnot_on ch2.C[k] ⟨ch2.C[k], List.getElem_mem hk, M.sameEdge_refl _⟩
    have hno0 := hnot_on (M.t0 ch2.C[k]) ⟨ch2.C[k], List.getElem_mem hk, M.sameEdge_t0 _⟩
    rcases (Map.sameEdge_iff F.hM.1).mp hse with rfl | rfl | rfl | rfl
    · exact Relation.EqvGen.refl _
    · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl)))
    · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hno⟩))
    · rw [F.hM.1.t0_t2]
      exact Relation.EqvGen.trans _ _ _
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hno0⟩)))
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))))
  have hzf : M.SameFaceSide ch1.C z f :=
    Relation.EqvGen.trans _ _ _ hcz
      (Relation.EqvGen.trans _ _ _ (hall k hk)
        (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (hall ch2.Φ.length harc_idx))
          (LetterChord.sameFaceSide_of_sameFace harc_sf.symm)))
  intro hside
  exact ch1.face_not_side (M.sameFace_refl f) (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hzf) hside)

/-- The kept sides of `ch1` and `ch2` are disjoint. -/
theorem disj_sides (F : TwoChordFar ch1 ch2) {z : Fin M.F} (h1 : onChosenSide M.toMap ch1.C ch1.side z) :
    ¬ onChosenSide M.toMap ch2.C ch2.side z := by
  have hwalk : ∀ a b, M.SameFaceSide ch1.C a b →
      onChosenSide M.toMap ch1.C ch1.side a → M.SameFaceSide ch2.C a b := by
    intro a b hab
    induction hab with
    | refl _ => intro _; exact Relation.EqvGen.refl _
    | symm x y hxy ih =>
      intro hy
      exact Relation.EqvGen.symm _ _ (ih (Relation.EqvGen.trans _ _ _ hxy hy))
    | trans x y w hxy _ ih1 ih2 =>
      intro hx
      exact Relation.EqvGen.trans _ _ _ (ih1 hx)
        (ih2 (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hxy) hx))
    | rel x y hxy =>
      intro hx
      rcases hxy with hf | ⟨rfl, _⟩
      · exact Relation.EqvGen.rel _ _ (Or.inl hf)
      · refine Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, fun hon => F.ch2_onCycle_not_ch1_side hon hx⟩)
  have h12 : M.SameFaceSide ch2.C z ch1.side := hwalk z ch1.side h1 h1
  have hno2 : ¬ M.OnCycle ch2.C (M.faceStep^[ch1.i₂] f) := by
    intro hon
    obtain ⟨v2, hv2, hl2⟩ := ch2.lab_onCycle hon
    have hl1 : M.lab (M.faceStep^[ch1.i₂] f) = some (Ω[ch1.i₂]'ch1.hi₂) := by
      rw [letterLab_faceStep F.hM F.hΩ, Nat.mod_eq_of_lt ch1.hi₂, List.getD_eq_getElem _ _ ch1.hi₂]
    rw [hl1] at hl2
    have hmem1 : Ω[ch1.i₂]'ch1.hi₂ ∈ ch1.ν := by
      have h0 : ch1.C[ch1.Φ.length]'(by simp [LetterChord.C, letterArcFlags]; exact ch1.steps_spec.1) =
          M.faceStep^[ch1.i₂] f := by simpa using ch1.C_arc 0 ch1.steps_spec.1
      have hlab := ch1.lab_C ⟨ch1.Φ.length, by simp [LetterChord.C, letterArcFlags]; exact ch1.steps_spec.1⟩
      rw [Fin.getElem_fin, h0, hl1] at hlab
      rw [Option.some.inj hlab]
      exact List.getElem_mem _
    exact F.ch1_ν_disj_ch2_ν hmem1 (Option.some.inj hl2 ▸ hv2)
  have hside_f : M.SameFaceSide ch2.C ch1.side f :=
    Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hno2⟩)))
      (LetterChord.sameFaceSide_of_sameFace (M.toMap.sameFace_faceStep_iterate f ch1.i₂).symm)
  intro h2
  exact ch2.face_not_side (M.sameFace_refl f)
    (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.trans _ _ _ h12 hside_f)) h2)


end TwoChordFar

end

end MinorDecomp
