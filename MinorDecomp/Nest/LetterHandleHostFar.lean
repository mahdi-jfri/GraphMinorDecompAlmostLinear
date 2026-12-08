module

public import MinorDecomp.Nest.Lemma107LetterHandleHost
import MinorDecomp.Nest.LetterCrossHostFar
import all MinorDecomp.Nest.CycleSplit
import MinorDecomp.Wram.FastArithHook

/-!
# Far-side split of a sphere along four disjoint chords (Lemma 10.7, handle host)

For the handle host of Lemma 10.7 (`lem:band-step`), we cut the refined annulus
`Ma` along four vertex-disjoint chords `W1, W2, W3, W4` of its hole `fa` into its far side away
from `fa` (while the two refined rectangles `MA`, `MB` each use `TwoChordFar` from
`LetterCrossHostFar.lean`).

`HandleHost.FourChordFar ch1 ch2 ch3 ch4` packages four vertex-disjoint chords of a simple face
`f` labelled `Ω` (`Ω.Nodup`) whose arcs on `f` leave four non-empty arcs between them so that the
eight arcs partition `Ω`, and delegates shared block/chord helpers to `LetterCrossHostFar.lean`.
-/

namespace MinorDecomp.HandleHost

@[expose] public section

/-! ## Generic helpers for chord pairs and arc+chord blocks -/

/-- Reversed flags of a chord path. -/
def revFlags {M : NodeMap} (Φ : List (Fin M.F)) : List (Fin M.F) := Φ.reverse.map M.t0

/-- A single block of the far cycle: face arc from `a` of length `s` to `ch.i₂`, followed by
`revFlags ch.Φ`. -/
def arcRevFlags {M : NodeMap} {f : Fin M.F} {Ω : List ℕ} (a s : ℕ) (ch : LetterChord M f Ω) :
    List (Fin M.F) :=
  letterArcFlags M.toMap f a s ++ revFlags ch.Φ

/-- Labels of a single arc+reversed-chord block. -/
def arcRevLabs {M : NodeMap} {f : Fin M.F} {Ω : List ℕ} (a s : ℕ) (ch : LetterChord M f Ω) :
    List ℕ :=
  letterArcLabs Ω a s ++ ch.nds.reverse.dropLast

/-- If two chords `cA`, `cB` of a face `f` have disjoint `ν` label lists, then every flag on
`cB.C` is off the kept side of `cA`. -/
theorem chord_onCycle_not_side {M : NodeMap} {f : Fin M.F} {Ω : List ℕ}
    {cA cB : LetterChord M f Ω} (hdisj : ∀ v ∈ cA.ν, v ∉ cB.ν)
    {z : Fin M.F} (hz : M.OnCycle cB.C z) :
    ¬ onChosenSide M.toMap cA.C cA.side z :=
  letterFar_chord_onCycle_not_side hdisj hz

/-- If two chords `cA`, `cB` of a face `f` have disjoint `ν` label lists, then their kept sides
are disjoint. -/
theorem chord_disj_sides {M : NodeMap} {f : Fin M.F} {Ω : List ℕ}
    {cA cB : LetterChord M f Ω} (hdisj : ∀ v ∈ cA.ν, v ∉ cB.ν)
    {z : Fin M.F} (h1 : onChosenSide M.toMap cA.C cA.side z) :
    ¬ onChosenSide M.toMap cB.C cB.side z :=
  letterFar_chord_disj_sides hdisj h1

/-! ## `FourChordFar` -/

/-- Four pairwise vertex-disjoint chords `ch1, ch2, ch3, ch4` of a simple face `f` of a sphere `M`,
whose arcs on `f` leave four non-empty arcs between them so that the eight arcs partition `Ω`. -/
structure FourChordFar {M : NodeMap} {f : Fin M.F} {Ω : List ℕ}
    (ch1 ch2 ch3 ch4 : LetterChord M f Ω) where
  hf_simple : M.IsSimpleFace f
  hdisj12 : ∀ v ∈ ch1.nds, v ∉ ch2.nds
  hdisj13 : ∀ v ∈ ch1.nds, v ∉ ch3.nds
  hdisj14 : ∀ v ∈ ch1.nds, v ∉ ch4.nds
  hdisj23 : ∀ v ∈ ch2.nds, v ∉ ch3.nds
  hdisj24 : ∀ v ∈ ch2.nds, v ∉ ch4.nds
  hdisj34 : ∀ v ∈ ch3.nds, v ∉ ch4.nds
  hsum : letterSteps Ω.length ch1.i₂ ch4.i₁ + ch1.steps +
    letterSteps Ω.length ch2.i₂ ch1.i₁ + ch2.steps +
    letterSteps Ω.length ch3.i₂ ch2.i₁ + ch3.steps +
    letterSteps Ω.length ch4.i₂ ch3.i₁ + ch4.steps = Ω.length

namespace FourChordFar

variable {M : NodeMap} {f : Fin M.F} {Ω : List ℕ}
  {ch1 ch2 ch3 ch4 : LetterChord M f Ω}

/-- Lengths of the four far arcs along `f`. -/
def s41 (_F : FourChordFar ch1 ch2 ch3 ch4) : ℕ := letterSteps Ω.length ch1.i₂ ch4.i₁
def s12 (_F : FourChordFar ch1 ch2 ch3 ch4) : ℕ := letterSteps Ω.length ch2.i₂ ch1.i₁
def s23 (_F : FourChordFar ch1 ch2 ch3 ch4) : ℕ := letterSteps Ω.length ch3.i₂ ch2.i₁
def s34 (_F : FourChordFar ch1 ch2 ch3 ch4) : ℕ := letterSteps Ω.length ch4.i₂ ch3.i₁

theorem hM (_F : FourChordFar ch1 ch2 ch3 ch4) : M.IsValid := ch1.hM
theorem hχ (_F : FourChordFar ch1 ch2 ch3 ch4) : M.eulerChar = 2 := ch1.hχ
theorem hΩ (_F : FourChordFar ch1 ch2 ch3 ch4) : M.faceLabs f = Ω.map some := ch1.hΩ
theorem hΩnd (_F : FourChordFar ch1 ch2 ch3 ch4) : Ω.Nodup := ch1.hΩnd
theorem hL_pos (_F : FourChordFar ch1 ch2 ch3 ch4) : 0 < Ω.length := by have := ch1.hi₁; wr_omega

variable (F : FourChordFar ch1 ch2 ch3 ch4)

/-- Cyclic rotation of the four chords: `(ch1, ch2, ch3, ch4) ↦ (ch2, ch3, ch4, ch1)`. -/
theorem rotate4 (F : FourChordFar ch1 ch2 ch3 ch4) : FourChordFar ch2 ch3 ch4 ch1 where
  hf_simple := F.hf_simple
  hdisj12 := F.hdisj23
  hdisj13 := F.hdisj24
  hdisj14 := fun v h2 h1 => F.hdisj12 v h1 h2
  hdisj23 := F.hdisj34
  hdisj24 := fun v h3 h1 => F.hdisj13 v h1 h3
  hdisj34 := fun v h4 h1 => F.hdisj14 v h1 h4
  hsum := by have := F.hsum; wr_omega

theorem s41_spec : 0 < F.s41 ∧ F.s41 < Ω.length ∧
    (ch4.i₁ + F.s41) % Ω.length = ch1.i₂ ∧ ∀ d < F.s41, (ch4.i₁ + d) % Ω.length ≠ ch1.i₂ :=
  letterSteps_spec ch1.hi₂ ch4.hi₁ (letterFar_end_ne_start F.hdisj14)

theorem s12_spec : 0 < F.s12 ∧ F.s12 < Ω.length ∧
    (ch1.i₁ + F.s12) % Ω.length = ch2.i₂ ∧ ∀ d < F.s12, (ch1.i₁ + d) % Ω.length ≠ ch2.i₂ :=
  letterSteps_spec ch2.hi₂ ch1.hi₁ (letterFar_end_ne_start (fun v h2 h1 => F.hdisj12 v h1 h2))

theorem s23_spec : 0 < F.s23 ∧ F.s23 < Ω.length ∧
    (ch2.i₁ + F.s23) % Ω.length = ch3.i₂ ∧ ∀ d < F.s23, (ch2.i₁ + d) % Ω.length ≠ ch3.i₂ :=
  letterSteps_spec ch3.hi₂ ch2.hi₁ (letterFar_end_ne_start (fun v h3 h2 => F.hdisj23 v h2 h3))

theorem s34_spec : 0 < F.s34 ∧ F.s34 < Ω.length ∧
    (ch3.i₁ + F.s34) % Ω.length = ch4.i₂ ∧ ∀ d < F.s34, (ch3.i₁ + d) % Ω.length ≠ ch4.i₂ :=
  letterSteps_spec ch4.hi₂ ch3.hi₁ (letterFar_end_ne_start (fun v h4 h3 => F.hdisj34 v h3 h4))

/-- Offset from `ch4.i₁` modulo `Ω.length`. -/
def off (_F : FourChordFar ch1 ch2 ch3 ch4) (m : ℕ) : ℕ := (m + Ω.length - ch4.i₁) % Ω.length

theorem off_lt (m : ℕ) : F.off m < Ω.length := Nat.mod_lt _ F.hL_pos
theorem add_off_mod {m : ℕ} (hm : m < Ω.length) : (ch4.i₁ + F.off m) % Ω.length = m :=
  letterFar_add_off_mod ch4.hi₁ hm
theorem off_add_mod {d : ℕ} (hd : d < Ω.length) : F.off ((ch4.i₁ + d) % Ω.length) = d :=
  letterFar_off_add_mod ch4.hi₁ hd

-- Cumulative offsets of the 8 boundary points along `Ω`:
def o1 : ℕ := F.s41
def o2 : ℕ := F.s41 + ch1.steps
def o3 : ℕ := F.s41 + ch1.steps + F.s12
def o4 : ℕ := F.s41 + ch1.steps + F.s12 + ch2.steps
def o5 : ℕ := F.s41 + ch1.steps + F.s12 + ch2.steps + F.s23
def o6 : ℕ := F.s41 + ch1.steps + F.s12 + ch2.steps + F.s23 + ch3.steps
def o7 : ℕ := F.s41 + ch1.steps + F.s12 + ch2.steps + F.s23 + ch3.steps + F.s34

theorem add_o1 : (ch4.i₁ + F.o1) % Ω.length = ch1.i₂ := F.s41_spec.2.2.1
theorem add_o2 : (ch4.i₁ + F.o2) % Ω.length = ch1.i₁ := by
  unfold o2; rw [← Nat.add_assoc, ← Nat.mod_add_mod, F.s41_spec.2.2.1, ch1.steps_spec.2.2.1]
theorem add_o3 : (ch4.i₁ + F.o3) % Ω.length = ch2.i₂ := by
  unfold o3; rw [← Nat.add_assoc, ← Nat.mod_add_mod]; exact (congrArg (fun x => (x + F.s12) % Ω.length) F.add_o2).trans F.s12_spec.2.2.1
theorem add_o4 : (ch4.i₁ + F.o4) % Ω.length = ch2.i₁ := by
  unfold o4; rw [← Nat.add_assoc, ← Nat.mod_add_mod]; exact (congrArg (fun x => (x + ch2.steps) % Ω.length) F.add_o3).trans ch2.steps_spec.2.2.1
theorem add_o5 : (ch4.i₁ + F.o5) % Ω.length = ch3.i₂ := by
  unfold o5; rw [← Nat.add_assoc, ← Nat.mod_add_mod]; exact (congrArg (fun x => (x + F.s23) % Ω.length) F.add_o4).trans F.s23_spec.2.2.1
theorem add_o6 : (ch4.i₁ + F.o6) % Ω.length = ch3.i₁ := by
  unfold o6; rw [← Nat.add_assoc, ← Nat.mod_add_mod]; exact (congrArg (fun x => (x + ch3.steps) % Ω.length) F.add_o5).trans ch3.steps_spec.2.2.1
theorem add_o7 : (ch4.i₁ + F.o7) % Ω.length = ch4.i₂ := by
  unfold o7; rw [← Nat.add_assoc, ← Nat.mod_add_mod]; exact (congrArg (fun x => (x + F.s34) % Ω.length) F.add_o6).trans F.s34_spec.2.2.1

/-- Every index `m < Ω.length` lies in exactly one of the eight arcs partitioning `Ω`. -/
theorem mod_cases (m : ℕ) (hm : m < Ω.length) :
    (∃ d < F.s41, (ch4.i₁ + d) % Ω.length = m) ∨
    (∃ d < ch1.steps, (ch1.i₂ + d) % Ω.length = m) ∨
    (∃ d < F.s12, (ch1.i₁ + d) % Ω.length = m) ∨
    (∃ d < ch2.steps, (ch2.i₂ + d) % Ω.length = m) ∨
    (∃ d < F.s23, (ch2.i₁ + d) % Ω.length = m) ∨
    (∃ d < ch3.steps, (ch3.i₂ + d) % Ω.length = m) ∨
    (∃ d < F.s34, (ch3.i₁ + d) % Ω.length = m) ∨
    (∃ d < ch4.steps, (ch4.i₂ + d) % Ω.length = m) := by
  have hsum : F.o7 + ch4.steps = Ω.length := F.hsum
  let t := F.off m
  have ht : t < Ω.length := F.off_lt m
  have htm : (ch4.i₁ + t) % Ω.length = m := F.add_off_mod hm
  have hshift : ∀ {base start : ℕ}, (ch4.i₁ + base) % Ω.length = start → base ≤ t →
      (start + (t - base)) % Ω.length = m := fun {base _} hbase hle => by
    rw [← hbase, Nat.mod_add_mod, show ch4.i₁ + base + (t - base) = ch4.i₁ + t by wr_omega, htm]
  by_cases h1 : t < F.o1
  · exact Or.inl ⟨t, h1, htm⟩
  by_cases h2 : t < F.o2
  · exact Or.inr (Or.inl ⟨t - F.o1, by unfold o1 o2 at *; wr_omega, hshift F.add_o1 (by wr_omega)⟩)
  by_cases h3 : t < F.o3
  · exact Or.inr (Or.inr (Or.inl ⟨t - F.o2, by unfold o2 o3 at *; wr_omega, hshift F.add_o2 (by wr_omega)⟩))
  by_cases h4 : t < F.o4
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨t - F.o3, by unfold o3 o4 at *; wr_omega, hshift F.add_o3 (by wr_omega)⟩)))
  by_cases h5 : t < F.o5
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t - F.o4, by unfold o4 o5 at *; wr_omega, hshift F.add_o4 (by wr_omega)⟩))))
  by_cases h6 : t < F.o6
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t - F.o5, by unfold o5 o6 at *; wr_omega, hshift F.add_o5 (by wr_omega)⟩)))))
  by_cases h7 : t < F.o7
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t - F.o6, by unfold o6 o7 at *; wr_omega, hshift F.add_o6 (by wr_omega)⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨t - F.o7, by wr_omega, hshift F.add_o7 (by wr_omega)⟩))))))

private theorem off_of_base {base start d : ℕ} (hbase : (ch4.i₁ + base) % Ω.length = start)
    (hlt : base + d < Ω.length) : F.off ((start + d) % Ω.length) = base + d := by
  rw [show (start + d) % Ω.length = (ch4.i₁ + (base + d)) % Ω.length by rw [← hbase, Nat.mod_add_mod, Nat.add_assoc]]
  exact F.off_add_mod hlt

theorem off_arc41 {d : ℕ} (hd : d < F.s41) : F.off ((ch4.i₁ + d) % Ω.length) = d :=
  F.off_add_mod (by have := F.hsum; unfold s41 at *; wr_omega)
theorem off_ch1 {d : ℕ} (hd : d < ch1.steps) : F.off ((ch1.i₂ + d) % Ω.length) = F.o1 + d :=
  F.off_of_base F.add_o1 (by have := F.hsum; unfold o1 s41 at *; wr_omega)
theorem off_arc12 {d : ℕ} (hd : d < F.s12) : F.off ((ch1.i₁ + d) % Ω.length) = F.o2 + d :=
  F.off_of_base F.add_o2 (by have := F.hsum; unfold o2 s41 s12 at *; wr_omega)
theorem off_ch2 {d : ℕ} (hd : d < ch2.steps) : F.off ((ch2.i₂ + d) % Ω.length) = F.o3 + d :=
  F.off_of_base F.add_o3 (by have := F.hsum; unfold o3 s41 s12 at *; wr_omega)
theorem off_arc23 {d : ℕ} (hd : d < F.s23) : F.off ((ch2.i₁ + d) % Ω.length) = F.o4 + d :=
  F.off_of_base F.add_o4 (by have := F.hsum; unfold o4 s41 s12 s23 at *; wr_omega)
theorem off_ch3 {d : ℕ} (hd : d < ch3.steps) : F.off ((ch3.i₂ + d) % Ω.length) = F.o5 + d :=
  F.off_of_base F.add_o5 (by have := F.hsum; unfold o5 s41 s12 s23 at *; wr_omega)
theorem off_arc34 {d : ℕ} (hd : d < F.s34) : F.off ((ch3.i₁ + d) % Ω.length) = F.o6 + d :=
  F.off_of_base F.add_o6 (by have := F.hsum; unfold o6 s41 s12 s23 s34 at *; wr_omega)
theorem off_ch4 {d : ℕ} (hd : d < ch4.steps) : F.off ((ch4.i₂ + d) % Ω.length) = F.o7 + d :=
  F.off_of_base F.add_o7 (by have := F.hsum; unfold o7 s41 s12 s23 s34 at *; wr_omega)

/-- The far cycle of `FourChordFar`: four consecutive arc+reversed-chord blocks. -/
def C : List (Fin M.F) :=
  arcRevFlags ch4.i₁ F.s41 ch1 ++ arcRevFlags ch1.i₁ F.s12 ch2 ++
    arcRevFlags ch2.i₁ F.s23 ch3 ++ arcRevFlags ch3.i₁ F.s34 ch4

/-- The labels of the far cycle. -/
def ν : List ℕ :=
  arcRevLabs ch4.i₁ F.s41 ch1 ++ arcRevLabs ch1.i₁ F.s12 ch2 ++
    arcRevLabs ch2.i₁ F.s23 ch3 ++ arcRevLabs ch3.i₁ F.s34 ch4

/-- The far side of `C`: across the first edge of the first arc, away from `f`. -/
def side (_F : FourChordFar ch1 ch2 ch3 ch4) : Fin M.F := M.t2 (M.faceStep^[ch4.i₁] f)

theorem C_length : F.C.length = F.s41 + ch1.Φ.length + (F.s12 + ch2.Φ.length) +
    (F.s23 + ch3.Φ.length) + (F.s34 + ch4.Φ.length) := by
  simp only [C, arcRevFlags, revFlags, letterArcFlags, List.length_append, List.length_map,
    List.length_range, List.length_reverse]

theorem ν_length : F.ν.length = F.s41 + ch1.Φ.length + (F.s12 + ch2.Φ.length) +
    (F.s23 + ch3.Φ.length) + (F.s34 + ch4.Φ.length) := by
  simp only [ν, arcRevLabs, letterArcLabs, List.length_append, List.length_map, List.length_range,
    List.length_dropLast, List.length_reverse, ch1.hlen, ch2.hlen, ch3.hlen, ch4.hlen]; wr_omega

theorem len_eq : F.C.length = F.ν.length := by rw [F.C_length, F.ν_length]

theorem mem_arcLabs (F : FourChordFar ch1 ch2 ch3 ch4) {i₀ steps v : ℕ} :
    v ∈ letterArcLabs Ω i₀ steps ↔
      ∃ d < steps, Ω[(i₀ + d) % Ω.length]'(Nat.mod_lt _ F.hL_pos) = v :=
  letterFar_mem_arcLabs F.hL_pos

theorem mem_ν_iff {v : ℕ} :
    v ∈ F.ν ↔
      (∃ d < F.s41, Ω[(ch4.i₁ + d) % Ω.length]'(Nat.mod_lt _ F.hL_pos) = v) ∨
      (∃ k, ∃ (_ : 0 < k) (_ : k ≤ ch1.Φ.length), ch1.nds[k]'(by have := ch1.hlen; wr_omega) = v) ∨
      (∃ d < F.s12, Ω[(ch1.i₁ + d) % Ω.length]'(Nat.mod_lt _ F.hL_pos) = v) ∨
      (∃ k, ∃ (_ : 0 < k) (_ : k ≤ ch2.Φ.length), ch2.nds[k]'(by have := ch2.hlen; wr_omega) = v) ∨
      (∃ d < F.s23, Ω[(ch2.i₁ + d) % Ω.length]'(Nat.mod_lt _ F.hL_pos) = v) ∨
      (∃ k, ∃ (_ : 0 < k) (_ : k ≤ ch3.Φ.length), ch3.nds[k]'(by have := ch3.hlen; wr_omega) = v) ∨
      (∃ d < F.s34, Ω[(ch3.i₁ + d) % Ω.length]'(Nat.mod_lt _ F.hL_pos) = v) ∨
      (∃ k, ∃ (_ : 0 < k) (_ : k ≤ ch4.Φ.length), ch4.nds[k]'(by have := ch4.hlen; wr_omega) = v) := by
  simp only [ν, arcRevLabs, List.mem_append, F.mem_arcLabs, letterFar_mem_dropLast_reverse ch1.hlen,
    letterFar_mem_dropLast_reverse ch2.hlen, letterFar_mem_dropLast_reverse ch3.hlen,
    letterFar_mem_dropLast_reverse ch4.hlen, or_assoc]

theorem off_ch1_i2 : F.off ch1.i₂ = F.o1 := by
  have := F.off_ch1 ch1.steps_spec.1; rwa [Nat.add_zero, Nat.mod_eq_of_lt ch1.hi₂, Nat.add_zero] at this
theorem off_ch2_i2 : F.off ch2.i₂ = F.o3 := by
  have := F.off_ch2 ch2.steps_spec.1; rwa [Nat.add_zero, Nat.mod_eq_of_lt ch2.hi₂, Nat.add_zero] at this
theorem off_ch3_i2 : F.off ch3.i₂ = F.o5 := by
  have := F.off_ch3 ch3.steps_spec.1; rwa [Nat.add_zero, Nat.mod_eq_of_lt ch3.hi₂, Nat.add_zero] at this
theorem off_ch4_i2 : F.off ch4.i₂ = F.o7 := by
  have := F.off_ch4 ch4.steps_spec.1; rwa [Nat.add_zero, Nat.mod_eq_of_lt ch4.hi₂, Nat.add_zero] at this
theorem off_ch4_i1 : F.off ch4.i₁ = 0 := by
  have := F.off_arc41 F.s41_spec.1; rwa [Nat.add_zero, Nat.mod_eq_of_lt ch4.hi₁] at this
theorem off_ch1_i1 : F.off ch1.i₁ = F.o2 := by
  have := F.off_arc12 F.s12_spec.1; rwa [Nat.add_zero, Nat.mod_eq_of_lt ch1.hi₁, Nat.add_zero] at this
theorem off_ch2_i1 : F.off ch2.i₁ = F.o4 := by
  have := F.off_arc23 F.s23_spec.1; rwa [Nat.add_zero, Nat.mod_eq_of_lt ch2.hi₁, Nat.add_zero] at this
theorem off_ch3_i1 : F.off ch3.i₁ = F.o6 := by
  have := F.off_arc34 F.s34_spec.1; rwa [Nat.add_zero, Nat.mod_eq_of_lt ch3.hi₁, Nat.add_zero] at this

theorem ν_nodup : F.ν.Nodup := by
  have h1s := F.s41_spec.1; have h2s := F.s12_spec.1; have h3s := F.s23_spec.1; have h4s := F.s34_spec.1
  have hc1s := ch1.steps_spec.1; have hc2s := ch2.steps_spec.1; have hc3s := ch3.steps_spec.1; have hc4s := ch4.steps_spec.1
  have ha1 : ∀ d < F.s41, 0 ≤ F.off ((ch4.i₁ + d) % Ω.length) ∧ F.off ((ch4.i₁ + d) % Ω.length) < F.o1 :=
    fun d hd => by rw [F.off_arc41 hd]; unfold o1; wr_omega
  have ha2 : ∀ d < F.s12, F.o2 ≤ F.off ((ch1.i₁ + d) % Ω.length) ∧ F.off ((ch1.i₁ + d) % Ω.length) < F.o3 :=
    fun d hd => by rw [F.off_arc12 hd]; unfold o2 o3; wr_omega
  have ha3 : ∀ d < F.s23, F.o4 ≤ F.off ((ch2.i₁ + d) % Ω.length) ∧ F.off ((ch2.i₁ + d) % Ω.length) < F.o5 :=
    fun d hd => by rw [F.off_arc23 hd]; unfold o4 o5; wr_omega
  have ha4 : ∀ d < F.s34, F.o6 ≤ F.off ((ch3.i₁ + d) % Ω.length) ∧ F.off ((ch3.i₁ + d) % Ω.length) < F.o7 :=
    fun d hd => by rw [F.off_arc34 hd]; unfold o6 o7; wr_omega
  have hord : F.o1 < F.o2 ∧ F.o2 < F.o3 ∧ F.o3 < F.o4 ∧ F.o4 < F.o5 ∧ F.o5 < F.o6 ∧ F.o6 < F.o7 := by
    unfold o1 o2 o3 o4 o5 o6 o7; wr_omega
  have hdisj_arc_rev : ∀ {a s lo hi : ℕ} {ch : LetterChord M f Ω} {endOff : ℕ},
      (∀ d < s, lo ≤ F.off ((a + d) % Ω.length) ∧ F.off ((a + d) % Ω.length) < hi) →
      F.off ch.i₂ = endOff → (endOff < lo ∨ hi ≤ endOff) →
      ∀ v ∈ letterArcLabs Ω a s, v ∉ ch.nds.reverse.dropLast := fun {a s lo hi ch endOff} harch hend hsep v hv1 hv2 => by
    obtain ⟨d, hd, rfl⟩ := F.mem_arcLabs.mp hv1
    obtain ⟨k, hk0, hkm, hkeq⟩ := (letterFar_mem_dropLast_reverse ch.hlen).mp hv2
    rcases lt_or_eq_of_le hkm with hlt | rfl
    · exact ch.hinner k hk0 hlt (hkeq ▸ List.getElem_mem _)
    · rw [ch.hlast] at hkeq; have hmod := congrArg F.off ((List.Nodup.getElem_inj_iff F.hΩnd).mp hkeq.symm)
      rw [hend] at hmod; have := harch d hd; wr_omega
  have hblock_nd : ∀ {a s lo hi : ℕ} {ch : LetterChord M f Ω} {endOff : ℕ}, s ≤ Ω.length →
      (∀ d < s, lo ≤ F.off ((a + d) % Ω.length) ∧ F.off ((a + d) % Ω.length) < hi) →
      F.off ch.i₂ = endOff → (endOff < lo ∨ hi ≤ endOff) → (arcRevLabs a s ch).Nodup :=
    fun {a s lo hi ch endOff} hs harch hend hsep => List.nodup_append.mpr ⟨letterFar_arcLabs_nodup F.hL_pos F.hΩnd hs,
      (List.dropLast_sublist _).nodup (List.nodup_reverse.mpr ch.hnd),
      fun x hx y hy hxy => hdisj_arc_rev harch hend hsep x hx (hxy ▸ hy)⟩
  have hblk_disj : ∀ {a1 s1 lo1 hi1 a2 s2 lo2 hi2 e1 e2 : ℕ} {cA cB : LetterChord M f Ω},
      (∀ d < s1, lo1 ≤ F.off ((a1 + d) % Ω.length) ∧ F.off ((a1 + d) % Ω.length) < hi1) →
      (∀ d < s2, lo2 ≤ F.off ((a2 + d) % Ω.length) ∧ F.off ((a2 + d) % Ω.length) < hi2) →
      F.off cA.i₂ = e1 → F.off cB.i₂ = e2 → hi1 ≤ lo2 → (e1 < lo2 ∨ hi2 ≤ e1) → (e2 < lo1 ∨ hi1 ≤ e2) →
      (∀ v ∈ cA.nds, v ∉ cB.nds) → ∀ x ∈ arcRevLabs a1 s1 cA, ∀ y ∈ arcRevLabs a2 s2 cB, x ≠ y :=
    fun hA hB he1 he2 h12 hs1 hs2 hd x hx y hy hxy => by
      subst hxy; rcases List.mem_append.mp hx with hx | hx <;> rcases List.mem_append.mp hy with hy | hy
      · obtain ⟨d1, hd1, rfl⟩ := F.mem_arcLabs.mp hx; obtain ⟨d2, hd2, heq⟩ := F.mem_arcLabs.mp hy
        have := congrArg F.off ((List.Nodup.getElem_inj_iff F.hΩnd).mp heq); have := hA d1 hd1; have := hB d2 hd2; wr_omega
      · exact hdisj_arc_rev hA he2 hs2 x hx hy
      · exact hdisj_arc_rev hB he1 hs1 x hy hx
      · exact hd x (List.mem_reverse.mp (List.dropLast_subset _ hx)) (List.mem_reverse.mp (List.dropLast_subset _ hy))
  unfold ν; rw [List.nodup_append, List.nodup_append, List.nodup_append]
  refine ⟨⟨⟨hblock_nd (le_of_lt F.s41_spec.2.1) ha1 F.off_ch1_i2 (Or.inr le_rfl),
      hblock_nd (le_of_lt F.s12_spec.2.1) ha2 F.off_ch2_i2 (Or.inr le_rfl),
      hblk_disj ha1 ha2 F.off_ch1_i2 F.off_ch2_i2 (by wr_omega) (Or.inl (by wr_omega)) (Or.inr (by wr_omega)) F.hdisj12⟩,
    hblock_nd (le_of_lt F.s23_spec.2.1) ha3 F.off_ch3_i2 (Or.inr le_rfl), fun x hx y hy => ?_⟩,
    hblock_nd (le_of_lt F.s34_spec.2.1) ha4 F.off_ch4_i2 (Or.inr le_rfl), fun x hx y hy => ?_⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact hblk_disj ha1 ha3 F.off_ch1_i2 F.off_ch3_i2 (by wr_omega) (Or.inl (by wr_omega)) (Or.inr (by wr_omega)) F.hdisj13 x hx y hy
    · exact hblk_disj ha2 ha3 F.off_ch2_i2 F.off_ch3_i2 (by wr_omega) (Or.inl (by wr_omega)) (Or.inr (by wr_omega)) F.hdisj23 x hx y hy
  · rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact hblk_disj ha1 ha4 F.off_ch1_i2 F.off_ch4_i2 (by wr_omega) (Or.inl (by wr_omega)) (Or.inr (by wr_omega)) F.hdisj14 x hx y hy
      · exact hblk_disj ha2 ha4 F.off_ch2_i2 F.off_ch4_i2 (by wr_omega) (Or.inl (by wr_omega)) (Or.inr (by wr_omega)) F.hdisj24 x hx y hy
    · exact hblk_disj ha3 ha4 F.off_ch3_i2 F.off_ch4_i2 (by wr_omega) (Or.inl (by wr_omega)) (Or.inr (by wr_omega)) F.hdisj34 x hx y hy

theorem lab_C (i : Fin F.C.length) :
    M.lab F.C[i] = some (F.ν[i.1]'(F.len_eq ▸ i.2)) := by
  have hiC := i.2; have hiν : i.1 < F.ν.length := F.len_eq ▸ hiC
  let l1 := F.s41 + ch1.Φ.length; let l2 := F.s12 + ch2.Φ.length; let l3 := F.s23 + ch3.Φ.length
  have h1 := letterFar_getElem_append4 (letterFarArcRevFlags ch4.i₁ F.s41 ch1)
    (letterFarArcRevFlags ch1.i₁ F.s12 ch2) (letterFarArcRevFlags ch2.i₁ F.s23 ch3)
    (letterFarArcRevFlags ch3.i₁ F.s34 ch4) hiC
  have h2 := letterFar_getElem_append4 (letterFarArcRevLabs ch4.i₁ F.s41 ch1)
    (letterFarArcRevLabs ch1.i₁ F.s12 ch2) (letterFarArcRevLabs ch2.i₁ F.s23 ch3)
    (letterFarArcRevLabs ch3.i₁ F.s34 ch4) hiν
  have hf1 : (letterFarArcRevFlags ch4.i₁ F.s41 ch1).length = l1 := letterFar_arcRevFlags_len ch4.i₁ F.s41 ch1
  have hf2 : (letterFarArcRevFlags ch1.i₁ F.s12 ch2).length = l2 := letterFar_arcRevFlags_len ch1.i₁ F.s12 ch2
  have hf3 : (letterFarArcRevFlags ch2.i₁ F.s23 ch3).length = l3 := letterFar_arcRevFlags_len ch2.i₁ F.s23 ch3
  have hn1 : (letterFarArcRevLabs ch4.i₁ F.s41 ch1).length = l1 := letterFar_arcRevLabs_len ch4.i₁ F.s41 ch1
  have hn2 : (letterFarArcRevLabs ch1.i₁ F.s12 ch2).length = l2 := letterFar_arcRevLabs_len ch1.i₁ F.s12 ch2
  have hn3 : (letterFarArcRevLabs ch2.i₁ F.s23 ch3).length = l3 := letterFar_arcRevLabs_len ch2.i₁ F.s23 ch3
  rw [Fin.getElem_fin]
  by_cases ha : i.1 < l1
  · rw [show F.C[i.1] = _ from h1.1 (by wr_omega), show F.ν[i.1] = _ from h2.1 (by wr_omega)]
    exact (letterFar_arcRev_block_lab ch1 F.s41_spec.2.2.1 ha).1
  by_cases hb : i.1 < l1 + l2
  · rw [show F.C[i.1] = _ from h1.2.1 (by wr_omega) (by wr_omega),
      show F.ν[i.1] = _ from h2.2.1 (by wr_omega) (by wr_omega)]
    simp only [hf1, hn1]; exact (letterFar_arcRev_block_lab ch2 F.s12_spec.2.2.1 (k := i.1 - l1) (by wr_omega)).1
  by_cases hc : i.1 < l1 + l2 + l3
  · rw [show F.C[i.1] = _ from h1.2.2.1 (by wr_omega) (by wr_omega),
      show F.ν[i.1] = _ from h2.2.2.1 (by wr_omega) (by wr_omega)]
    simp only [hf1, hf2, hn1, hn2]; exact (letterFar_arcRev_block_lab ch3 F.s23_spec.2.2.1 (k := i.1 - l1 - l2) (by wr_omega)).1
  · rw [show F.C[i.1] = _ from h1.2.2.2 (by wr_omega), show F.ν[i.1] = _ from h2.2.2.2 (by wr_omega)]
    simp only [hf1, hf2, hf3, hn1, hn2, hn3]
    exact (letterFar_arcRev_block_lab ch4 F.s34_spec.2.2.1 (k := i.1 - l1 - l2 - l3) (by have := F.C_length; dsimp [l1, l2, l3]; wr_omega)).1

theorem isCycle : M.IsCycle F.C := by
  have hlen := F.len_eq; have hClen := F.C_length; have hνlen := F.ν_length
  let l1 := F.s41 + ch1.Φ.length; let l2 := F.s12 + ch2.Φ.length
  let l3 := F.s23 + ch3.Φ.length; let l4 := F.s34 + ch4.Φ.length
  have hl1p : 0 < l1 := by have := F.s41_spec.1; wr_omega
  have hl2p : 0 < l2 := by have := F.s12_spec.1; wr_omega
  have hl3p : 0 < l3 := by have := F.s23_spec.1; wr_omega
  have hl4p : 0 < l4 := by have := F.s34_spec.1; wr_omega
  have h3 : 3 ≤ F.ν.length := by dsimp only [l1, l2, l3, l4] at *; wr_omega
  refine letterIsCycle_of_labels F.hM hlen h3 F.ν_nodup F.lab_C fun i => ?_
  have hnext_lt : (i.1 + 1) % F.ν.length < F.ν.length := Nat.mod_lt _ (by wr_omega)
  have h1 := letterFar_getElem_append4 (letterFarArcRevFlags ch4.i₁ F.s41 ch1)
    (letterFarArcRevFlags ch1.i₁ F.s12 ch2) (letterFarArcRevFlags ch2.i₁ F.s23 ch3)
    (letterFarArcRevFlags ch3.i₁ F.s34 ch4) i.2
  have h2 := letterFar_getElem_append4 (letterFarArcRevLabs ch4.i₁ F.s41 ch1)
    (letterFarArcRevLabs ch1.i₁ F.s12 ch2) (letterFarArcRevLabs ch2.i₁ F.s23 ch3)
    (letterFarArcRevLabs ch3.i₁ F.s34 ch4) hnext_lt
  have hf1 : (letterFarArcRevFlags ch4.i₁ F.s41 ch1).length = l1 := letterFar_arcRevFlags_len ch4.i₁ F.s41 ch1
  have hf2 : (letterFarArcRevFlags ch1.i₁ F.s12 ch2).length = l2 := letterFar_arcRevFlags_len ch1.i₁ F.s12 ch2
  have hf3 : (letterFarArcRevFlags ch2.i₁ F.s23 ch3).length = l3 := letterFar_arcRevFlags_len ch2.i₁ F.s23 ch3
  have hn1 : (letterFarArcRevLabs ch4.i₁ F.s41 ch1).length = l1 := letterFar_arcRevLabs_len ch4.i₁ F.s41 ch1
  have hn2 : (letterFarArcRevLabs ch1.i₁ F.s12 ch2).length = l2 := letterFar_arcRevLabs_len ch1.i₁ F.s12 ch2
  have hn3 : (letterFarArcRevLabs ch2.i₁ F.s23 ch3).length = l3 := letterFar_arcRevLabs_len ch2.i₁ F.s23 ch3
  rw [Fin.getElem_fin]
  by_cases ha : i.1 < l1
  · rw [show F.C[i.1] = _ from h1.1 (by wr_omega)]
    have hb := letterFar_arcRev_block_lab ch1 F.s41_spec.2.2.1 ha
    by_cases ha' : i.1 + 1 < l1
    · have hmod : (i.1 + 1) % F.ν.length = i.1 + 1 := Nat.mod_eq_of_lt (by wr_omega)
      rw [show F.ν[(i.1 + 1) % F.ν.length] = _ from h2.1 (by wr_omega)]; simpa [hmod] using hb.2.1 ha'
    · have hmod : (i.1 + 1) % F.ν.length = l1 := by rw [show i.1 + 1 = l1 by wr_omega, Nat.mod_eq_of_lt (by wr_omega)]
      rw [show F.ν[(i.1 + 1) % F.ν.length] = _ from h2.2.1 (by wr_omega) (by wr_omega)]
      simp only [hn1, hmod, Nat.sub_self, letterFar_arcRev_head F.s12_spec.1 ch1.hi₁ ch2]; exact hb.2.2 (by wr_omega)
  by_cases hb : i.1 < l1 + l2
  · rw [show F.C[i.1] = _ from h1.2.1 (by wr_omega) (by wr_omega)]; simp only [hf1]
    have hbl := letterFar_arcRev_block_lab ch2 F.s12_spec.2.2.1 (k := i.1 - l1) (by wr_omega)
    by_cases hb' : i.1 + 1 < l1 + l2
    · have hmod : (i.1 + 1) % F.ν.length = i.1 + 1 := Nat.mod_eq_of_lt (by wr_omega)
      rw [show F.ν[(i.1 + 1) % F.ν.length] = _ from h2.2.1 (by wr_omega) (by wr_omega)]
      simp only [hn1, hmod, show i.1 + 1 - l1 = i.1 - l1 + 1 by wr_omega]; exact hbl.2.1 (by wr_omega)
    · have hmod : (i.1 + 1) % F.ν.length = l1 + l2 := by rw [show i.1 + 1 = l1 + l2 by wr_omega, Nat.mod_eq_of_lt (by wr_omega)]
      rw [show F.ν[(i.1 + 1) % F.ν.length] = _ from h2.2.2.1 (by wr_omega) (by wr_omega)]
      simp only [hn1, hn2, hmod, show l1 + l2 - l1 - l2 = 0 by wr_omega, letterFar_arcRev_head F.s23_spec.1 ch2.hi₁ ch3]
      exact hbl.2.2 (by wr_omega)
  by_cases hc : i.1 < l1 + l2 + l3
  · rw [show F.C[i.1] = _ from h1.2.2.1 (by wr_omega) (by wr_omega)]; simp only [hf1, hf2]
    have hbl := letterFar_arcRev_block_lab ch3 F.s23_spec.2.2.1 (k := i.1 - l1 - l2) (by wr_omega)
    by_cases hc' : i.1 + 1 < l1 + l2 + l3
    · have hmod : (i.1 + 1) % F.ν.length = i.1 + 1 := Nat.mod_eq_of_lt (by wr_omega)
      rw [show F.ν[(i.1 + 1) % F.ν.length] = _ from h2.2.2.1 (by wr_omega) (by wr_omega)]
      simp only [hn1, hn2, hmod, show i.1 + 1 - l1 - l2 = i.1 - l1 - l2 + 1 by wr_omega]; exact hbl.2.1 (by wr_omega)
    · have hmod : (i.1 + 1) % F.ν.length = l1 + l2 + l3 := by rw [show i.1 + 1 = l1 + l2 + l3 by wr_omega, Nat.mod_eq_of_lt (by wr_omega)]
      rw [show F.ν[(i.1 + 1) % F.ν.length] = _ from h2.2.2.2 (by wr_omega)]
      simp only [hn1, hn2, hn3, hmod, show l1 + l2 + l3 - l1 - l2 - l3 = 0 by wr_omega,
        letterFar_arcRev_head F.s34_spec.1 ch3.hi₁ ch4]; exact hbl.2.2 (by wr_omega)
  · rw [show F.C[i.1] = _ from h1.2.2.2 (by wr_omega)]; simp only [hf1, hf2, hf3]
    have hbl := letterFar_arcRev_block_lab ch4 F.s34_spec.2.2.1 (k := i.1 - l1 - l2 - l3) (by wr_omega)
    by_cases hd' : i.1 + 1 < F.ν.length
    · have hmod : (i.1 + 1) % F.ν.length = i.1 + 1 := Nat.mod_eq_of_lt hd'
      rw [show F.ν[(i.1 + 1) % F.ν.length] = _ from h2.2.2.2 (by wr_omega)]
      simp only [hn1, hn2, hn3, hmod, show i.1 + 1 - l1 - l2 - l3 = i.1 - l1 - l2 - l3 + 1 by wr_omega]
      exact hbl.2.1 (by wr_omega)
    · have hmod : (i.1 + 1) % F.ν.length = 0 := by rw [show i.1 + 1 = F.ν.length by wr_omega, Nat.mod_self]
      rw [show F.ν[(i.1 + 1) % F.ν.length] = _ from h2.1 (by wr_omega)]
      simp only [hmod, letterFar_arcRev_head F.s41_spec.1 ch4.hi₁ ch1]; exact hbl.2.2 (by wr_omega)

theorem lab_mem_C (c : Fin M.F) (hc : c ∈ F.C) :
    (∃ v ∈ F.ν, M.lab c = some v) ∧ ∃ v ∈ F.ν, M.lab (M.t0 c) = some v :=
  letterFar_lab_mem_C F.hM F.isCycle F.len_eq F.lab_C c hc

theorem lab_onCycle {z : Fin M.F} (hz : M.OnCycle F.C z) : ∃ v ∈ F.ν, M.lab z = some v :=
  letterFar_lab_onCycle F.hM F.lab_mem_C hz

/-! ## Pairwise `ν`-disjointness among the four chords -/

theorem ch1_ν_disj_ch2_ν (F : FourChordFar ch1 ch2 ch3 ch4) : ∀ v ∈ ch1.ν, v ∉ ch2.ν :=
  letterFar_ch_ν_disj_of_intervals F.hL_pos F.hΩnd F.off F.hdisj12
    (fun _ hd => F.off_ch1 hd) (fun _ hd => F.off_ch2 hd) F.off_ch1_i1 F.off_ch1_i2 F.off_ch2_i1 F.off_ch2_i2 rfl rfl (by
      have := F.s41_spec.1; have := F.s12_spec.1; have := F.s23_spec.1; have := F.s34_spec.1
      have := ch1.steps_spec.1; have := ch2.steps_spec.1; have := ch3.steps_spec.1; have := ch4.steps_spec.1
      simp only [o1, o2, o3, o4]; wr_omega)

theorem ch1_ν_disj_ch3_ν (F : FourChordFar ch1 ch2 ch3 ch4) : ∀ v ∈ ch1.ν, v ∉ ch3.ν :=
  letterFar_ch_ν_disj_of_intervals F.hL_pos F.hΩnd F.off F.hdisj13
    (fun _ hd => F.off_ch1 hd) (fun _ hd => F.off_ch3 hd) F.off_ch1_i1 F.off_ch1_i2 F.off_ch3_i1 F.off_ch3_i2 rfl rfl (by
      have := F.s41_spec.1; have := F.s12_spec.1; have := F.s23_spec.1; have := F.s34_spec.1
      have := ch1.steps_spec.1; have := ch2.steps_spec.1; have := ch3.steps_spec.1; have := ch4.steps_spec.1
      simp only [o1, o2, o5, o6]; wr_omega)

theorem ch1_ν_disj_ch4_ν (F : FourChordFar ch1 ch2 ch3 ch4) : ∀ v ∈ ch1.ν, v ∉ ch4.ν :=
  letterFar_ch_ν_disj_of_intervals F.hL_pos F.hΩnd F.off F.hdisj14
    (fun _ hd => F.off_ch1 hd) (fun _ hd => F.off_ch4 hd) F.off_ch1_i1 F.off_ch1_i2 F.off_ch4_i1 F.off_ch4_i2 rfl rfl (by
      have := F.s41_spec.1; have := F.s12_spec.1; have := F.s23_spec.1; have := F.s34_spec.1
      have := ch1.steps_spec.1; have := ch2.steps_spec.1; have := ch3.steps_spec.1; have := ch4.steps_spec.1
      simp only [o1, o2, o7]; wr_omega)

theorem ch2_ν_disj_ch3_ν (F : FourChordFar ch1 ch2 ch3 ch4) : ∀ v ∈ ch2.ν, v ∉ ch3.ν := F.rotate4.ch1_ν_disj_ch2_ν
theorem ch2_ν_disj_ch4_ν (F : FourChordFar ch1 ch2 ch3 ch4) : ∀ v ∈ ch2.ν, v ∉ ch4.ν := F.rotate4.ch1_ν_disj_ch3_ν
theorem ch3_ν_disj_ch4_ν (F : FourChordFar ch1 ch2 ch3 ch4) : ∀ v ∈ ch3.ν, v ∉ ch4.ν := F.rotate4.rotate4.ch1_ν_disj_ch2_ν

end FourChordFar

end

end MinorDecomp.HandleHost
