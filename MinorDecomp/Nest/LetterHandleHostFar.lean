module

public import MinorDecomp.Nest.Lemma107LetterHandleHost
import all MinorDecomp.Nest.CycleSplit

/-!
# Far-side split of a sphere along four disjoint chords (Lemma 10.7, handle host)

For the handle host of Lemma 10.7 (`lem:band-step`), we cut the refined annulus
`Ma` along four vertex-disjoint chords `W1, W2, W3, W4` of its hole `fa` into its far side away
from `fa` (while the two refined rectangles `MA`, `MB` each use `TwoChordFar` from
`LetterCrossHostFar.lean`).

`HandleHost.FourChordFar ch1 ch2 ch3 ch4` packages four vertex-disjoint chords of a simple face
`f` labelled `Ω` (`Ω.Nodup`) whose arcs on `f` leave four non-empty arcs between them so that the
eight arcs partition `Ω`, and builds:
* the far cycle `C` and its duplicate-free label list `ν`, with `isCycle`, `lab_C`, `lab_onCycle`;
* generic pairwise helpers `chord_onCycle_not_side` and `chord_disj_sides` from `ν`-disjointness;
* pairwise `ν`-disjointness and kept-side disjointness for all pairs among `ch1, ch2, ch3, ch4`.
-/

namespace MinorDecomp.HandleHost

@[expose] public section

/-! ## Generic helpers for chord pairs and arc+chord blocks -/

/-- Reversed flags of a chord path. -/
def revFlags {M : NodeMap} (Φ : List (Fin M.F)) : List (Fin M.F) :=
  Φ.reverse.map M.t0

private theorem revFlags_getElem {M : NodeMap} {Φ : List (Fin M.F)} {k : ℕ} (hk : k < Φ.length) :
    (revFlags Φ)[k]'(by simp [revFlags, hk]) = M.t0 (Φ[Φ.length - 1 - k]'(by wr_omega)) := by
  simp [revFlags, List.getElem_reverse]

private theorem dropLast_reverse_getElem {nds : List ℕ} {m k : ℕ}
    (hlen : nds.length = m + 1) (hk : k < m) :
    nds.reverse.dropLast[k]'(by simp [hlen]; wr_omega) = nds[m - k]'(by wr_omega) := by
  rw [List.getElem_dropLast, List.getElem_reverse]
  congr 1; wr_omega

private theorem rev_chord_lab {M : NodeMap} {f : Fin M.F} {Ω : List ℕ}
    (ch : LetterChord M f Ω) {k : ℕ} (hk : k < ch.Φ.length) :
    M.lab ((revFlags ch.Φ)[k]'(by simp [revFlags, hk])) =
      some (ch.nds.reverse.dropLast[k]'(by simp [ch.hlen]; wr_omega)) ∧
    M.lab (M.t0 ((revFlags ch.Φ)[k]'(by simp [revFlags, hk]))) =
      some (ch.nds[ch.Φ.length - 1 - k]'(by have := ch.hlen; wr_omega)) := by
  rw [revFlags_getElem hk, dropLast_reverse_getElem ch.hlen hk]
  have h1 := ch.hlab ⟨ch.Φ.length - 1 - k, by wr_omega⟩
  simp only [Fin.getElem_fin] at h1
  refine ⟨?_, ?_⟩
  · rw [h1.2]; congr 2; wr_omega
  · rw [ch.hM.1.t0_t0]; exact h1.1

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

/-- A single block of the far cycle: face arc from `a` of length `s` to `ch.i₂`, followed by
`revFlags ch.Φ`. -/
def arcRevFlags {M : NodeMap} {f : Fin M.F} {Ω : List ℕ} (a s : ℕ) (ch : LetterChord M f Ω) :
    List (Fin M.F) :=
  letterArcFlags M.toMap f a s ++ revFlags ch.Φ

/-- Labels of a single arc+reversed-chord block. -/
def arcRevLabs {M : NodeMap} {f : Fin M.F} {Ω : List ℕ} (a s : ℕ) (ch : LetterChord M f Ω) :
    List ℕ :=
  letterArcLabs Ω a s ++ ch.nds.reverse.dropLast

private theorem arcRevFlags_len {M : NodeMap} {f : Fin M.F} {Ω : List ℕ}
    (a s : ℕ) (ch : LetterChord M f Ω) :
    (arcRevFlags a s ch).length = s + ch.Φ.length := by
  simp [arcRevFlags, letterArcFlags, revFlags]

private theorem arcRevLabs_len {M : NodeMap} {f : Fin M.F} {Ω : List ℕ}
    (a s : ℕ) (ch : LetterChord M f Ω) :
    (arcRevLabs a s ch).length = s + ch.Φ.length := by
  simp [arcRevLabs, letterArcLabs, ch.hlen]

private theorem arcRev_block_lab {M : NodeMap} {f : Fin M.F} {Ω : List ℕ}
    {a s : ℕ} (ch : LetterChord M f Ω)
    (hs_end : (a + s) % Ω.length = ch.i₂)
    {k : ℕ} (hk : k < s + ch.Φ.length) :
    M.lab ((arcRevFlags a s ch)[k]'(by rw [arcRevFlags_len]; exact hk)) =
      some ((arcRevLabs a s ch)[k]'(by rw [arcRevLabs_len]; exact hk)) ∧
    (∀ hk' : k + 1 < s + ch.Φ.length,
      M.lab (M.t0 ((arcRevFlags a s ch)[k]'(by rw [arcRevFlags_len]; exact hk))) =
        some ((arcRevLabs a s ch)[k + 1]'(by rw [arcRevLabs_len]; exact hk'))) ∧
    (k + 1 = s + ch.Φ.length →
      M.lab (M.t0 ((arcRevFlags a s ch)[k]'(by rw [arcRevFlags_len]; exact hk))) =
        some (Ω[ch.i₁]'ch.hi₁)) := by
  have hlF : (letterArcFlags M.toMap f a s).length = s := by simp [letterArcFlags]
  have hlL : (letterArcLabs Ω a s).length = s := by simp [letterArcLabs]
  by_cases hks : k < s
  · have hFk : (arcRevFlags a s ch)[k]'(by rw [arcRevFlags_len]; exact hk) = M.faceStep^[a + k] f := by
      unfold arcRevFlags; rw [List.getElem_append_left (by wr_omega)]
      simp [letterArcFlags]
    have hLk : (arcRevLabs a s ch)[k]'(by rw [arcRevLabs_len]; exact hk) =
        Ω.getD ((a + k) % Ω.length) 0 := by
      unfold arcRevLabs; rw [List.getElem_append_left (by wr_omega)]
      simp [letterArcLabs]
    refine ⟨?_, fun hk' => ?_, fun hlast => by have := ch.hΦ; wr_omega⟩
    · rw [hFk, hLk, letterLab_faceStep ch.hM ch.hΩ]
    · rw [hFk, letterLab_t0_faceStep ch.hM ch.hΩ]
      by_cases hk1 : k + 1 < s
      · unfold arcRevLabs; rw [List.getElem_append_left (by wr_omega)]
        simp [letterArcLabs, Nat.add_assoc]
      · unfold arcRevLabs; rw [List.getElem_append_right (by wr_omega)]
        simp only [hlL, show k + 1 - s = 0 by wr_omega]
        rw [dropLast_reverse_getElem ch.hlen ch.hΦ]
        simp only [Nat.sub_zero, ch.hlast, show a + k + 1 = a + s by wr_omega, hs_end,
          List.getD_eq_getElem _ _ ch.hi₂]
  · have hFk : (arcRevFlags a s ch)[k]'(by rw [arcRevFlags_len]; exact hk) =
        (revFlags ch.Φ)[k - s]'(by simp [revFlags]; wr_omega) := by
      unfold arcRevFlags; rw [List.getElem_append_right (by wr_omega)]; simp [hlF]
    have hLk : (arcRevLabs a s ch)[k]'(by rw [arcRevLabs_len]; exact hk) =
        ch.nds.reverse.dropLast[k - s]'(by simp [ch.hlen]; wr_omega) := by
      unfold arcRevLabs; rw [List.getElem_append_right (by wr_omega)]; simp [hlL]
    have hr := rev_chord_lab ch (k := k - s) (by wr_omega)
    refine ⟨by rw [hFk, hLk]; exact hr.1, fun hk' => ?_, fun hlast => ?_⟩
    · rw [hFk, hr.2]
      unfold arcRevLabs; rw [List.getElem_append_right (by wr_omega)]
      simp only [hlL]
      rw [dropLast_reverse_getElem ch.hlen (by wr_omega)]
      congr 2; wr_omega
    · rw [hFk, hr.2]
      simp only [show ch.Φ.length - 1 - (k - s) = 0 by wr_omega, ch.hfirst]

private theorem arcRev_head {M : NodeMap} {f : Fin M.F} {Ω : List ℕ}
    {a s : ℕ} (hs : 0 < s) (ha : a < Ω.length) (ch : LetterChord M f Ω) :
    (arcRevLabs a s ch)[0]'(by rw [arcRevLabs_len]; wr_omega) = Ω[a]'ha := by
  unfold arcRevLabs; rw [List.getElem_append_left (by simp [letterArcLabs]; exact hs)]
  simp [letterArcLabs, Nat.mod_eq_of_lt ha, List.getElem?_eq_getElem ha]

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

/-- If two chords `cA`, `cB` of a face `f` have disjoint `ν` label lists, then every flag on
`cB.C` is off the kept side of `cA`. -/
theorem chord_onCycle_not_side {M : NodeMap} {f : Fin M.F} {Ω : List ℕ}
    {cA cB : LetterChord M f Ω} (hdisj : ∀ v ∈ cA.ν, v ∉ cB.ν)
    {z : Fin M.F} (hz : M.OnCycle cB.C z) :
    ¬ onChosenSide M.toMap cA.C cA.side z := by
  have hall : ∀ k (hk : k < cB.C.length), M.SameFaceSide cA.C cB.C[k] cB.C[0] := by
    intro k
    induction k with
    | zero => intro _; exact Relation.EqvGen.refl _
    | succ k ih =>
      intro hk
      have hlink := cB.isCycle.2.2.2 ⟨k, by wr_omega⟩
      simp only [Fin.getElem_fin, Nat.mod_eq_of_lt hk] at hlink
      have hlab := cB.lab_C ⟨k + 1, hk⟩
      simp only [Fin.getElem_fin] at hlab
      have hoff : ∀ c ∈ cA.C, ¬ M.SameVertex c cB.C[k + 1] := by
        intro c hc hsv
        obtain ⟨⟨v1, hv1, hl1⟩, _⟩ := cA.lab_mem c hc
        rw [letterLab_eq_of_sameVertex cA.hM hsv, hlab] at hl1
        exact hdisj v1 hv1 (Option.some.inj hl1 ▸ List.getElem_mem _)
      have hsv_side := Map.sameFaceSide_of_sameVertex_not_on_cycle cA.hM.1 cA.isCycle hoff
        (Map.sameVertex_symm hlink)
      have ht0_side : M.SameFaceSide cA.C (M.t0 cB.C[k]) cB.C[k] :=
        Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl)))
      exact Relation.EqvGen.trans _ _ _ hsv_side
        (Relation.EqvGen.trans _ _ _ ht0_side (ih (by wr_omega)))
  have harc_idx : cB.Φ.length < cB.C.length := by
    simp [LetterChord.C, letterArcFlags]; exact cB.steps_spec.1
  have harc_sf : M.SameFace f cB.C[cB.Φ.length] := by
    have h0 : cB.C[cB.Φ.length]'harc_idx = M.faceStep^[cB.i₂] f := by
      simpa using cB.C_arc 0 cB.steps_spec.1
    rw [h0]; exact M.toMap.sameFace_faceStep_iterate f _
  have hnot_on : ∀ w, M.OnCycle cB.C w → ¬ M.OnCycle cA.C w := by
    intro w hw h1
    obtain ⟨v1, hv1, hl1⟩ := cA.lab_onCycle h1
    obtain ⟨v2, hv2, hl2⟩ := cB.lab_onCycle hw
    rw [hl1] at hl2
    exact hdisj v1 hv1 (Option.some.inj hl2 ▸ hv2)
  obtain ⟨c, hc, hse⟩ := hz
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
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
    Relation.EqvGen.trans _ _ _ hcz
      (Relation.EqvGen.trans _ _ _ (hall k hk)
        (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (hall cB.Φ.length harc_idx))
          (LetterChord.sameFaceSide_of_sameFace harc_sf.symm)))
  intro hside
  exact cA.face_not_side (M.sameFace_refl f)
    (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hzf) hside)

/-- If two chords `cA`, `cB` of a face `f` have disjoint `ν` label lists, then their kept sides
are disjoint. -/
theorem chord_disj_sides {M : NodeMap} {f : Fin M.F} {Ω : List ℕ}
    {cA cB : LetterChord M f Ω} (hdisj : ∀ v ∈ cA.ν, v ∉ cB.ν)
    {z : Fin M.F} (h1 : onChosenSide M.toMap cA.C cA.side z) :
    ¬ onChosenSide M.toMap cB.C cB.side z := by
  have hwalk : ∀ a b, M.SameFaceSide cA.C a b →
      onChosenSide M.toMap cA.C cA.side a → M.SameFaceSide cB.C a b := by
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
      · exact Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, fun hon => chord_onCycle_not_side hdisj hon hx⟩)
  have h12 : M.SameFaceSide cB.C z cA.side := hwalk z cA.side h1 h1
  have hno2 : ¬ M.OnCycle cB.C (M.faceStep^[cA.i₂] f) := by
    intro hon
    obtain ⟨v2, hv2, hl2⟩ := cB.lab_onCycle hon
    have hl1 : M.lab (M.faceStep^[cA.i₂] f) = some (Ω[cA.i₂]'cA.hi₂) := by
      rw [letterLab_faceStep cA.hM cA.hΩ, Nat.mod_eq_of_lt cA.hi₂, List.getD_eq_getElem _ _ cA.hi₂]
    rw [hl1] at hl2
    have hmem1 : Ω[cA.i₂]'cA.hi₂ ∈ cA.ν := by
      have h0 : cA.C[cA.Φ.length]'(by simp [LetterChord.C, letterArcFlags]; exact cA.steps_spec.1) =
          M.faceStep^[cA.i₂] f := by simpa using cA.C_arc 0 cA.steps_spec.1
      have hlab := cA.lab_C ⟨cA.Φ.length, by simp [LetterChord.C, letterArcFlags]; exact cA.steps_spec.1⟩
      rw [Fin.getElem_fin, h0, hl1] at hlab
      rw [Option.some.inj hlab]
      exact List.getElem_mem _
    exact hdisj _ hmem1 (Option.some.inj hl2 ▸ hv2)
  have hside_f : M.SameFaceSide cB.C cA.side f :=
    Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hno2⟩)))
      (LetterChord.sameFaceSide_of_sameFace (M.toMap.sameFace_faceStep_iterate f cA.i₂).symm)
  intro h2
  exact cB.face_not_side (M.sameFace_refl f)
    (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.trans _ _ _ h12 hside_f)) h2)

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

private theorem end_ne_start {cA cB : LetterChord M f Ω}
    (hd : ∀ v ∈ cA.nds, v ∉ cB.nds) : cA.i₂ ≠ cB.i₁ := fun h => by
  have h1 : Ω[cA.i₂]'cA.hi₂ ∈ cA.nds := by rw [← cA.hlast]; exact List.getElem_mem _
  have h2 : Ω[cB.i₁]'cB.hi₁ ∈ cB.nds := by rw [← cB.hfirst]; exact List.getElem_mem _
  exact hd _ h1 (by simp only [h]; exact h2)

theorem s41_spec : 0 < F.s41 ∧ F.s41 < Ω.length ∧
    (ch4.i₁ + F.s41) % Ω.length = ch1.i₂ ∧
    ∀ d < F.s41, (ch4.i₁ + d) % Ω.length ≠ ch1.i₂ :=
  letterSteps_spec ch1.hi₂ ch4.hi₁ (end_ne_start F.hdisj14)

theorem s12_spec : 0 < F.s12 ∧ F.s12 < Ω.length ∧
    (ch1.i₁ + F.s12) % Ω.length = ch2.i₂ ∧
    ∀ d < F.s12, (ch1.i₁ + d) % Ω.length ≠ ch2.i₂ :=
  letterSteps_spec ch2.hi₂ ch1.hi₁ (end_ne_start (fun v h2 h1 => F.hdisj12 v h1 h2))

theorem s23_spec : 0 < F.s23 ∧ F.s23 < Ω.length ∧
    (ch2.i₁ + F.s23) % Ω.length = ch3.i₂ ∧
    ∀ d < F.s23, (ch2.i₁ + d) % Ω.length ≠ ch3.i₂ :=
  letterSteps_spec ch3.hi₂ ch2.hi₁ (end_ne_start (fun v h3 h2 => F.hdisj23 v h2 h3))

theorem s34_spec : 0 < F.s34 ∧ F.s34 < Ω.length ∧
    (ch3.i₁ + F.s34) % Ω.length = ch4.i₂ ∧
    ∀ d < F.s34, (ch3.i₁ + d) % Ω.length ≠ ch4.i₂ :=
  letterSteps_spec ch4.hi₂ ch3.hi₁ (end_ne_start (fun v h4 h3 => F.hdisj34 v h3 h4))

/-- Offset from `ch4.i₁` modulo `Ω.length`. -/
def off (_F : FourChordFar ch1 ch2 ch3 ch4) (m : ℕ) : ℕ := (m + Ω.length - ch4.i₁) % Ω.length

theorem off_lt (m : ℕ) : F.off m < Ω.length := Nat.mod_lt _ F.hL_pos

theorem add_off_mod {m : ℕ} (hm : m < Ω.length) : (ch4.i₁ + F.off m) % Ω.length = m := by
  unfold off
  have h4 := ch4.hi₁
  rcases letter_mod_lt_two (x := m + Ω.length - ch4.i₁) (L := Ω.length) (by wr_omega) with
    ⟨_, h⟩ | ⟨_, h⟩
  · rw [h]
    rcases letter_mod_lt_two (x := ch4.i₁ + (m + Ω.length - ch4.i₁)) (L := Ω.length)
      (by wr_omega) with ⟨_, h'⟩ | ⟨_, h'⟩ <;> wr_omega
  · rw [h]
    rcases letter_mod_lt_two (x := ch4.i₁ + (m + Ω.length - ch4.i₁ - Ω.length)) (L := Ω.length)
      (by wr_omega) with ⟨_, h'⟩ | ⟨_, h'⟩ <;> wr_omega

theorem off_add_mod {d : ℕ} (hd : d < Ω.length) : F.off ((ch4.i₁ + d) % Ω.length) = d := by
  unfold off
  have h4 := ch4.hi₁
  rcases letter_mod_lt_two (x := ch4.i₁ + d) (L := Ω.length) (by wr_omega) with ⟨_, h⟩ | ⟨_, h⟩
  · rw [h, show ch4.i₁ + d + Ω.length - ch4.i₁ = d + Ω.length by wr_omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hd]
  · rw [h, show ch4.i₁ + d - Ω.length + Ω.length - ch4.i₁ = d by wr_omega, Nat.mod_eq_of_lt hd]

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
  have h1 : (start + d) % Ω.length = (ch4.i₁ + (base + d)) % Ω.length := by
    rw [← hbase, Nat.mod_add_mod, Nat.add_assoc]
  rw [h1]; exact F.off_add_mod hlt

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
  simp only [C, List.length_append, arcRevFlags_len]

theorem ν_length : F.ν.length = F.s41 + ch1.Φ.length + (F.s12 + ch2.Φ.length) +
    (F.s23 + ch3.Φ.length) + (F.s34 + ch4.Φ.length) := by
  simp only [ν, List.length_append, arcRevLabs_len]

theorem len_eq : F.C.length = F.ν.length := by rw [F.C_length, F.ν_length]

theorem mem_arcLabs (F : FourChordFar ch1 ch2 ch3 ch4) {i₀ steps v : ℕ} :
    v ∈ letterArcLabs Ω i₀ steps ↔
      ∃ d < steps, Ω[(i₀ + d) % Ω.length]'(Nat.mod_lt _ F.hL_pos) = v := by
  simp only [letterArcLabs, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨d, hd, rfl⟩
    exact ⟨d, hd, (List.getD_eq_getElem Ω 0 (Nat.mod_lt _ F.hL_pos)).symm⟩
  · rintro ⟨d, hd, rfl⟩
    exact ⟨d, hd, List.getD_eq_getElem Ω 0 (Nat.mod_lt _ F.hL_pos)⟩

private theorem arcLabs_nodup (F : FourChordFar ch1 ch2 ch3 ch4) {i₀ steps : ℕ} (hs : steps ≤ Ω.length) :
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
      (∃ d < F.s41, Ω[(ch4.i₁ + d) % Ω.length]'(Nat.mod_lt _ F.hL_pos) = v) ∨
      (∃ k, ∃ (_ : 0 < k) (_ : k ≤ ch1.Φ.length), ch1.nds[k]'(by have := ch1.hlen; wr_omega) = v) ∨
      (∃ d < F.s12, Ω[(ch1.i₁ + d) % Ω.length]'(Nat.mod_lt _ F.hL_pos) = v) ∨
      (∃ k, ∃ (_ : 0 < k) (_ : k ≤ ch2.Φ.length), ch2.nds[k]'(by have := ch2.hlen; wr_omega) = v) ∨
      (∃ d < F.s23, Ω[(ch2.i₁ + d) % Ω.length]'(Nat.mod_lt _ F.hL_pos) = v) ∨
      (∃ k, ∃ (_ : 0 < k) (_ : k ≤ ch3.Φ.length), ch3.nds[k]'(by have := ch3.hlen; wr_omega) = v) ∨
      (∃ d < F.s34, Ω[(ch3.i₁ + d) % Ω.length]'(Nat.mod_lt _ F.hL_pos) = v) ∨
      (∃ k, ∃ (_ : 0 < k) (_ : k ≤ ch4.Φ.length), ch4.nds[k]'(by have := ch4.hlen; wr_omega) = v) := by
  simp only [ν, arcRevLabs, List.mem_append, F.mem_arcLabs, mem_dropLast_reverse ch1.hlen,
    mem_dropLast_reverse ch2.hlen, mem_dropLast_reverse ch3.hlen, mem_dropLast_reverse ch4.hlen,
    or_assoc]

/-- Disjointness between an arc `letterArcLabs Ω a s` (whose `F.off` lies in `[lo, hi)`) and
`ch.nds.reverse.dropLast` (whose only `Ω`-label is `Ω[ch.i₂]` with `F.off ch.i₂ = endOff`). -/
private theorem disj_arc_rev {a s lo hi : ℕ} {ch : LetterChord M f Ω} {endOff : ℕ}
    (hoff_arc : ∀ d < s, lo ≤ F.off ((a + d) % Ω.length) ∧ F.off ((a + d) % Ω.length) < hi)
    (hoff_end : F.off ch.i₂ = endOff) (hsep : endOff < lo ∨ hi ≤ endOff) :
    ∀ v ∈ letterArcLabs Ω a s, v ∉ ch.nds.reverse.dropLast := by
  intro v hv1 hv2
  obtain ⟨d, hd, rfl⟩ := F.mem_arcLabs.mp hv1
  obtain ⟨k, hk0, hkm, hkeq⟩ := (mem_dropLast_reverse ch.hlen).mp hv2
  rcases lt_or_eq_of_le hkm with hlt | rfl
  · exact ch.hinner k hk0 hlt (hkeq ▸ List.getElem_mem _)
  · rw [ch.hlast] at hkeq
    have hmod := congrArg F.off ((List.Nodup.getElem_inj_iff F.hΩnd).mp hkeq.symm)
    rw [hoff_end] at hmod
    have := hoff_arc d hd; wr_omega

private theorem disj_arcs {a1 s1 lo1 hi1 a2 s2 lo2 hi2 : ℕ}
    (h1 : ∀ d < s1, lo1 ≤ F.off ((a1 + d) % Ω.length) ∧ F.off ((a1 + d) % Ω.length) < hi1)
    (h2 : ∀ d < s2, lo2 ≤ F.off ((a2 + d) % Ω.length) ∧ F.off ((a2 + d) % Ω.length) < hi2)
    (hsep : hi1 ≤ lo2) :
    ∀ v ∈ letterArcLabs Ω a1 s1, v ∉ letterArcLabs Ω a2 s2 := by
  intro v hv1 hv2
  obtain ⟨d1, hd1, rfl⟩ := F.mem_arcLabs.mp hv1
  obtain ⟨d2, hd2, heq⟩ := F.mem_arcLabs.mp hv2
  have hmod := congrArg F.off ((List.Nodup.getElem_inj_iff F.hΩnd).mp heq)
  have := h1 d1 hd1; have := h2 d2 hd2; wr_omega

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
  have hc1s := ch1.steps_spec.1; have hc2s := ch2.steps_spec.1
  have hc3s := ch3.steps_spec.1; have hc4s := ch4.steps_spec.1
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
  have hdisj_rev : ∀ {cA cB : LetterChord M f Ω}, (∀ v ∈ cA.nds, v ∉ cB.nds) →
      ∀ v ∈ cA.nds.reverse.dropLast, v ∉ cB.nds.reverse.dropLast := fun hd v h1 h2 =>
    hd v (List.mem_reverse.mp (List.dropLast_subset _ h1))
      (List.mem_reverse.mp (List.dropLast_subset _ h2))
  have hblock_nd : ∀ {a s lo hi : ℕ} {ch : LetterChord M f Ω} {endOff : ℕ},
      s ≤ Ω.length →
      (∀ d < s, lo ≤ F.off ((a + d) % Ω.length) ∧ F.off ((a + d) % Ω.length) < hi) →
      F.off ch.i₂ = endOff → (endOff < lo ∨ hi ≤ endOff) →
      (arcRevLabs a s ch).Nodup := by
    intro a s lo hi ch endOff hs harch hend hsep
    unfold arcRevLabs; rw [List.nodup_append]
    exact ⟨F.arcLabs_nodup hs, (List.dropLast_sublist _).nodup (List.nodup_reverse.mpr ch.hnd),
      fun x hx y hy hxy => F.disj_arc_rev harch hend hsep x hx (hxy ▸ hy)⟩
  have hnd1 := hblock_nd (le_of_lt F.s41_spec.2.1) ha1 F.off_ch1_i2 (Or.inr le_rfl)
  have hnd2 := hblock_nd (le_of_lt F.s12_spec.2.1) ha2 F.off_ch2_i2 (Or.inr le_rfl)
  have hnd3 := hblock_nd (le_of_lt F.s23_spec.2.1) ha3 F.off_ch3_i2 (Or.inr le_rfl)
  have hnd4 := hblock_nd (le_of_lt F.s34_spec.2.1) ha4 F.off_ch4_i2 (Or.inr le_rfl)
  have hblk_disj : ∀ {a1 s1 lo1 hi1 a2 s2 lo2 hi2 e1 e2 : ℕ} {cA cB : LetterChord M f Ω},
      (∀ d < s1, lo1 ≤ F.off ((a1 + d) % Ω.length) ∧ F.off ((a1 + d) % Ω.length) < hi1) →
      (∀ d < s2, lo2 ≤ F.off ((a2 + d) % Ω.length) ∧ F.off ((a2 + d) % Ω.length) < hi2) →
      F.off cA.i₂ = e1 → F.off cB.i₂ = e2 →
      hi1 ≤ lo2 → (e1 < lo2 ∨ hi2 ≤ e1) → (e2 < lo1 ∨ hi1 ≤ e2) →
      (∀ v ∈ cA.nds, v ∉ cB.nds) →
      ∀ x ∈ arcRevLabs a1 s1 cA, ∀ y ∈ arcRevLabs a2 s2 cB, x ≠ y := by
    intro a1 s1 lo1 hi1 a2 s2 lo2 hi2 e1 e2 cA cB hA hB he1 he2 h12 hs1 hs2 hd x hx y hy hxy
    subst hxy
    rcases List.mem_append.mp hx with hx | hx <;> rcases List.mem_append.mp hy with hy | hy
    · exact F.disj_arcs hA hB h12 x hx hy
    · exact F.disj_arc_rev hA he2 hs2 x hx hy
    · exact F.disj_arc_rev hB he1 hs1 x hy hx
    · exact hdisj_rev hd x hx hy
  have hd12 := hblk_disj ha1 ha2 F.off_ch1_i2 F.off_ch2_i2 (by wr_omega) (Or.inl (by wr_omega)) (Or.inr (by wr_omega)) F.hdisj12
  have hd13 := hblk_disj ha1 ha3 F.off_ch1_i2 F.off_ch3_i2 (by wr_omega) (Or.inl (by wr_omega)) (Or.inr (by wr_omega)) F.hdisj13
  have hd14 := hblk_disj ha1 ha4 F.off_ch1_i2 F.off_ch4_i2 (by wr_omega) (Or.inl (by wr_omega)) (Or.inr (by wr_omega)) F.hdisj14
  have hd23 := hblk_disj ha2 ha3 F.off_ch2_i2 F.off_ch3_i2 (by wr_omega) (Or.inl (by wr_omega)) (Or.inr (by wr_omega)) F.hdisj23
  have hd24 := hblk_disj ha2 ha4 F.off_ch2_i2 F.off_ch4_i2 (by wr_omega) (Or.inl (by wr_omega)) (Or.inr (by wr_omega)) F.hdisj24
  have hd34 := hblk_disj ha3 ha4 F.off_ch3_i2 F.off_ch4_i2 (by wr_omega) (Or.inl (by wr_omega)) (Or.inr (by wr_omega)) F.hdisj34
  unfold ν
  rw [List.nodup_append, List.nodup_append, List.nodup_append]
  refine ⟨⟨⟨hnd1, hnd2, hd12⟩, hnd3, fun x hx y hy => ?_⟩, hnd4, fun x hx y hy => ?_⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact hd13 x hx y hy
    · exact hd23 x hx y hy
  · rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact hd14 x hx y hy
      · exact hd24 x hx y hy
    · exact hd34 x hx y hy

theorem lab_C (i : Fin F.C.length) :
    M.lab F.C[i] = some (F.ν[i.1]'(F.len_eq ▸ i.2)) := by
  have hiC := i.2
  have hiν : i.1 < F.ν.length := F.len_eq ▸ hiC
  let l1 := F.s41 + ch1.Φ.length
  let l2 := F.s12 + ch2.Φ.length
  let l3 := F.s23 + ch3.Φ.length
  let l4 := F.s34 + ch4.Φ.length
  have h1 := getElem_append4 (arcRevFlags ch4.i₁ F.s41 ch1) (arcRevFlags ch1.i₁ F.s12 ch2)
    (arcRevFlags ch2.i₁ F.s23 ch3) (arcRevFlags ch3.i₁ F.s34 ch4) hiC
  have h2 := getElem_append4 (arcRevLabs ch4.i₁ F.s41 ch1) (arcRevLabs ch1.i₁ F.s12 ch2)
    (arcRevLabs ch2.i₁ F.s23 ch3) (arcRevLabs ch3.i₁ F.s34 ch4) hiν
  have hf1 : (arcRevFlags ch4.i₁ F.s41 ch1).length = l1 := arcRevFlags_len _ _ _
  have hf2 : (arcRevFlags ch1.i₁ F.s12 ch2).length = l2 := arcRevFlags_len _ _ _
  have hf3 : (arcRevFlags ch2.i₁ F.s23 ch3).length = l3 := arcRevFlags_len _ _ _
  have hn1 : (arcRevLabs ch4.i₁ F.s41 ch1).length = l1 := arcRevLabs_len _ _ _
  have hn2 : (arcRevLabs ch1.i₁ F.s12 ch2).length = l2 := arcRevLabs_len _ _ _
  have hn3 : (arcRevLabs ch2.i₁ F.s23 ch3).length = l3 := arcRevLabs_len _ _ _
  rw [Fin.getElem_fin]
  by_cases ha : i.1 < l1
  · rw [show F.C[i.1] = _ from h1.1 (by wr_omega), show F.ν[i.1] = _ from h2.1 (by wr_omega)]
    exact (arcRev_block_lab ch1 F.s41_spec.2.2.1 ha).1
  by_cases hb : i.1 < l1 + l2
  · rw [show F.C[i.1] = _ from h1.2.1 (by wr_omega) (by wr_omega),
      show F.ν[i.1] = _ from h2.2.1 (by wr_omega) (by wr_omega)]
    simp only [hf1, hn1]
    exact (arcRev_block_lab ch2 F.s12_spec.2.2.1 (k := i.1 - l1) (by wr_omega)).1
  by_cases hc : i.1 < l1 + l2 + l3
  · rw [show F.C[i.1] = _ from h1.2.2.1 (by wr_omega) (by wr_omega),
      show F.ν[i.1] = _ from h2.2.2.1 (by wr_omega) (by wr_omega)]
    simp only [hf1, hf2, hn1, hn2]
    exact (arcRev_block_lab ch3 F.s23_spec.2.2.1 (k := i.1 - l1 - l2) (by wr_omega)).1
  · rw [show F.C[i.1] = _ from h1.2.2.2 (by wr_omega),
      show F.ν[i.1] = _ from h2.2.2.2 (by wr_omega)]
    simp only [hf1, hf2, hf3, hn1, hn2, hn3]
    have hlt : i.1 - l1 - l2 - l3 < l4 := by have := F.C_length; dsimp only [l1, l2, l3, l4]; wr_omega
    exact (arcRev_block_lab ch4 F.s34_spec.2.2.1 hlt).1

theorem isCycle : M.IsCycle F.C := by
  have hlen := F.len_eq
  have hClen := F.C_length
  have hνlen := F.ν_length
  let l1 := F.s41 + ch1.Φ.length
  let l2 := F.s12 + ch2.Φ.length
  let l3 := F.s23 + ch3.Φ.length
  let l4 := F.s34 + ch4.Φ.length
  have hl1p : 0 < l1 := by have := F.s41_spec.1; wr_omega
  have hl2p : 0 < l2 := by have := F.s12_spec.1; wr_omega
  have hl3p : 0 < l3 := by have := F.s23_spec.1; wr_omega
  have hl4p : 0 < l4 := by have := F.s34_spec.1; wr_omega
  have h3 : 3 ≤ F.ν.length := by dsimp only [l1, l2, l3, l4] at *; wr_omega
  refine letterIsCycle_of_labels F.hM hlen h3 F.ν_nodup F.lab_C fun i => ?_
  have hiC := i.2
  have hnext_lt : (i.1 + 1) % F.ν.length < F.ν.length := Nat.mod_lt _ (by wr_omega)
  have h1 := getElem_append4 (arcRevFlags ch4.i₁ F.s41 ch1) (arcRevFlags ch1.i₁ F.s12 ch2)
    (arcRevFlags ch2.i₁ F.s23 ch3) (arcRevFlags ch3.i₁ F.s34 ch4) hiC
  have h2 := getElem_append4 (arcRevLabs ch4.i₁ F.s41 ch1) (arcRevLabs ch1.i₁ F.s12 ch2)
    (arcRevLabs ch2.i₁ F.s23 ch3) (arcRevLabs ch3.i₁ F.s34 ch4) hnext_lt
  have hf1 : (arcRevFlags ch4.i₁ F.s41 ch1).length = l1 := arcRevFlags_len _ _ _
  have hf2 : (arcRevFlags ch1.i₁ F.s12 ch2).length = l2 := arcRevFlags_len _ _ _
  have hf3 : (arcRevFlags ch2.i₁ F.s23 ch3).length = l3 := arcRevFlags_len _ _ _
  have hn1 : (arcRevLabs ch4.i₁ F.s41 ch1).length = l1 := arcRevLabs_len _ _ _
  have hn2 : (arcRevLabs ch1.i₁ F.s12 ch2).length = l2 := arcRevLabs_len _ _ _
  have hn3 : (arcRevLabs ch2.i₁ F.s23 ch3).length = l3 := arcRevLabs_len _ _ _
  rw [Fin.getElem_fin]
  by_cases ha : i.1 < l1
  · rw [show F.C[i.1] = _ from h1.1 (by wr_omega)]
    have hb := arcRev_block_lab ch1 F.s41_spec.2.2.1 ha
    by_cases ha' : i.1 + 1 < l1
    · have hmod : (i.1 + 1) % F.ν.length = i.1 + 1 := Nat.mod_eq_of_lt (by wr_omega)
      rw [show F.ν[(i.1 + 1) % F.ν.length] = _ from h2.1 (by wr_omega)]
      simpa [hmod] using hb.2.1 ha'
    · have hmod : (i.1 + 1) % F.ν.length = l1 := by
        rw [show i.1 + 1 = l1 by wr_omega, Nat.mod_eq_of_lt (by wr_omega)]
      rw [show F.ν[(i.1 + 1) % F.ν.length] = _ from h2.2.1 (by wr_omega) (by wr_omega)]
      simp only [hn1, hmod, Nat.sub_self, arcRev_head F.s12_spec.1 ch1.hi₁ ch2]
      exact hb.2.2 (by wr_omega)
  by_cases hb : i.1 < l1 + l2
  · rw [show F.C[i.1] = _ from h1.2.1 (by wr_omega) (by wr_omega)]; simp only [hf1]
    have hbl := arcRev_block_lab ch2 F.s12_spec.2.2.1 (k := i.1 - l1) (by wr_omega)
    by_cases hb' : i.1 + 1 < l1 + l2
    · have hmod : (i.1 + 1) % F.ν.length = i.1 + 1 := Nat.mod_eq_of_lt (by wr_omega)
      rw [show F.ν[(i.1 + 1) % F.ν.length] = _ from h2.2.1 (by wr_omega) (by wr_omega)]
      simp only [hn1, hmod, show i.1 + 1 - l1 = i.1 - l1 + 1 by wr_omega]
      exact hbl.2.1 (by wr_omega)
    · have hmod : (i.1 + 1) % F.ν.length = l1 + l2 := by
        rw [show i.1 + 1 = l1 + l2 by wr_omega, Nat.mod_eq_of_lt (by wr_omega)]
      rw [show F.ν[(i.1 + 1) % F.ν.length] = _ from h2.2.2.1 (by wr_omega) (by wr_omega)]
      simp only [hn1, hn2, hmod, show l1 + l2 - l1 - l2 = 0 by wr_omega,
        arcRev_head F.s23_spec.1 ch2.hi₁ ch3]
      exact hbl.2.2 (by wr_omega)
  by_cases hc : i.1 < l1 + l2 + l3
  · rw [show F.C[i.1] = _ from h1.2.2.1 (by wr_omega) (by wr_omega)]; simp only [hf1, hf2]
    have hbl := arcRev_block_lab ch3 F.s23_spec.2.2.1 (k := i.1 - l1 - l2) (by wr_omega)
    by_cases hc' : i.1 + 1 < l1 + l2 + l3
    · have hmod : (i.1 + 1) % F.ν.length = i.1 + 1 := Nat.mod_eq_of_lt (by wr_omega)
      rw [show F.ν[(i.1 + 1) % F.ν.length] = _ from h2.2.2.1 (by wr_omega) (by wr_omega)]
      simp only [hn1, hn2, hmod, show i.1 + 1 - l1 - l2 = i.1 - l1 - l2 + 1 by wr_omega]
      exact hbl.2.1 (by wr_omega)
    · have hmod : (i.1 + 1) % F.ν.length = l1 + l2 + l3 := by
        rw [show i.1 + 1 = l1 + l2 + l3 by wr_omega, Nat.mod_eq_of_lt (by wr_omega)]
      rw [show F.ν[(i.1 + 1) % F.ν.length] = _ from h2.2.2.2 (by wr_omega)]
      simp only [hn1, hn2, hn3, hmod, show l1 + l2 + l3 - l1 - l2 - l3 = 0 by wr_omega,
        arcRev_head F.s34_spec.1 ch3.hi₁ ch4]
      exact hbl.2.2 (by wr_omega)
  · rw [show F.C[i.1] = _ from h1.2.2.2 (by wr_omega)]; simp only [hf1, hf2, hf3]
    have hlt : i.1 - l1 - l2 - l3 < l4 := by wr_omega
    have hbl := arcRev_block_lab ch4 F.s34_spec.2.2.1 hlt
    by_cases hd' : i.1 + 1 < F.ν.length
    · have hmod : (i.1 + 1) % F.ν.length = i.1 + 1 := Nat.mod_eq_of_lt hd'
      rw [show F.ν[(i.1 + 1) % F.ν.length] = _ from h2.2.2.2 (by wr_omega)]
      simp only [hn1, hn2, hn3, hmod, show i.1 + 1 - l1 - l2 - l3 = i.1 - l1 - l2 - l3 + 1 by wr_omega]
      exact hbl.2.1 (by wr_omega)
    · have hmod : (i.1 + 1) % F.ν.length = 0 := by
        rw [show i.1 + 1 = F.ν.length by wr_omega, Nat.mod_self]
      rw [show F.ν[(i.1 + 1) % F.ν.length] = _ from h2.1 (by wr_omega)]
      simp only [hmod, arcRev_head F.s41_spec.1 ch4.hi₁ ch1]
      exact hbl.2.2 (by wr_omega)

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
  · refine ⟨w, hw, ?_⟩; rw [F.hM.1.t0_t2, (F.hM.2.1 _).2]; exact hl0

/-! ## Pairwise `ν`-disjointness among the four chords -/

private theorem ch_ν_disj_of_intervals (F : FourChordFar ch1 ch2 ch3 ch4) {cA cB : LetterChord M f Ω}
    {loA hiA loB hiB sA sB : ℕ}
    (hd : ∀ v ∈ cA.nds, v ∉ cB.nds)
    (hA_arc : ∀ d < cA.steps, F.off ((cA.i₂ + d) % Ω.length) = loA + d)
    (hB_arc : ∀ d < cB.steps, F.off ((cB.i₂ + d) % Ω.length) = loB + d)
    (hA_i1 : F.off cA.i₁ = sA) (hA_i2 : F.off cA.i₂ = loA)
    (hB_i1 : F.off cB.i₁ = sB) (hB_i2 : F.off cB.i₂ = loB)
    (hhiA : hiA = loA + cA.steps) (hhiB : hiB = loB + cB.steps)
    (hsep : loA < hiA ∧ hiA ≤ loB ∧ loB < hiB ∧ (sA < loB ∨ hiB ≤ sA) ∧ (sB < loA ∨ hiA ≤ sB)) :
    ∀ v ∈ cA.ν, v ∉ cB.ν := by
  intro v h1 h2
  have hmem : ∀ (ch : LetterChord M f Ω) {u : ℕ}, u ∈ ch.ν →
      u ∈ ch.nds ∨ ∃ d < ch.steps, Ω[(ch.i₂ + d) % Ω.length]'(Nat.mod_lt _ F.hL_pos) = u := by
    intro ch u hu
    rcases List.mem_append.mp hu with h | h
    · exact Or.inl (List.mem_of_mem_take h)
    · exact Or.inr (F.mem_arcLabs.mp h)
  have harc_nds : ∀ {cX cY : LetterChord M f Ω},
      (∀ d < cX.steps, (cX.i₂ + d) % Ω.length ≠ cY.i₁ ∧ (cX.i₂ + d) % Ω.length ≠ cY.i₂) →
      ∀ d < cX.steps, Ω[(cX.i₂ + d) % Ω.length]'(Nat.mod_lt _ F.hL_pos) ∉ cY.nds := by
    intro cX cY hne d hd hmemY
    obtain ⟨k, _, hkeq⟩ := List.mem_iff_getElem.mp hmemY
    by_cases hk0 : k = 0
    · subst hk0; rw [cY.hfirst] at hkeq
      exact (hne d hd).1 ((List.Nodup.getElem_inj_iff F.hΩnd).mp hkeq.symm)
    by_cases hkl : k = cY.Φ.length
    · subst hkl; rw [cY.hlast] at hkeq
      exact (hne d hd).2 ((List.Nodup.getElem_inj_iff F.hΩnd).mp hkeq.symm)
    · exact cY.hinner k (by wr_omega) (by have := cY.hlen; wr_omega) (hkeq ▸ List.getElem_mem (Nat.mod_lt _ F.hL_pos))
  rcases hmem cA h1 with h1' | ⟨d1, hd1, rfl⟩ <;> rcases hmem cB h2 with h2' | ⟨d2, hd2, heq⟩
  · exact hd v h1' h2'
  · refine harc_nds (fun d hdl => ⟨fun he => ?_, fun he => ?_⟩) d2 hd2 (heq ▸ h1')
    · have := congrArg F.off he; rw [hB_arc d hdl, hA_i1] at this; wr_omega
    · have := congrArg F.off he; rw [hB_arc d hdl, hA_i2] at this; wr_omega
  · refine harc_nds (fun d hdl => ⟨fun he => ?_, fun he => ?_⟩) d1 hd1 h2'
    · have := congrArg F.off he; rw [hA_arc d hdl, hB_i1] at this; wr_omega
    · have := congrArg F.off he; rw [hA_arc d hdl, hB_i2] at this; wr_omega
  · have := congrArg F.off ((List.Nodup.getElem_inj_iff F.hΩnd).mp heq)
    rw [hB_arc d2 hd2, hA_arc d1 hd1] at this; wr_omega

theorem ch1_ν_disj_ch2_ν (F : FourChordFar ch1 ch2 ch3 ch4) : ∀ v ∈ ch1.ν, v ∉ ch2.ν :=
  F.ch_ν_disj_of_intervals F.hdisj12 (fun _ hd => F.off_ch1 hd) (fun _ hd => F.off_ch2 hd)
    F.off_ch1_i1 F.off_ch1_i2 F.off_ch2_i1 F.off_ch2_i2 rfl rfl (by
      have := F.s41_spec.1; have := F.s12_spec.1; have := F.s23_spec.1; have := F.s34_spec.1
      have := ch1.steps_spec.1; have := ch2.steps_spec.1; have := ch3.steps_spec.1; have := ch4.steps_spec.1
      simp only [o1, o2, o3, o4]; wr_omega)

theorem ch1_ν_disj_ch3_ν (F : FourChordFar ch1 ch2 ch3 ch4) : ∀ v ∈ ch1.ν, v ∉ ch3.ν :=
  F.ch_ν_disj_of_intervals F.hdisj13 (fun _ hd => F.off_ch1 hd) (fun _ hd => F.off_ch3 hd)
    F.off_ch1_i1 F.off_ch1_i2 F.off_ch3_i1 F.off_ch3_i2 rfl rfl (by
      have := F.s41_spec.1; have := F.s12_spec.1; have := F.s23_spec.1; have := F.s34_spec.1
      have := ch1.steps_spec.1; have := ch2.steps_spec.1; have := ch3.steps_spec.1; have := ch4.steps_spec.1
      simp only [o1, o2, o5, o6]; wr_omega)

theorem ch1_ν_disj_ch4_ν (F : FourChordFar ch1 ch2 ch3 ch4) : ∀ v ∈ ch1.ν, v ∉ ch4.ν :=
  F.ch_ν_disj_of_intervals F.hdisj14 (fun _ hd => F.off_ch1 hd) (fun _ hd => F.off_ch4 hd)
    F.off_ch1_i1 F.off_ch1_i2 F.off_ch4_i1 F.off_ch4_i2 rfl rfl (by
      have := F.s41_spec.1; have := F.s12_spec.1; have := F.s23_spec.1; have := F.s34_spec.1
      have := ch1.steps_spec.1; have := ch2.steps_spec.1; have := ch3.steps_spec.1; have := ch4.steps_spec.1
      simp only [o1, o2, o7]; wr_omega)

theorem ch2_ν_disj_ch3_ν (F : FourChordFar ch1 ch2 ch3 ch4) : ∀ v ∈ ch2.ν, v ∉ ch3.ν := F.rotate4.ch1_ν_disj_ch2_ν
theorem ch2_ν_disj_ch4_ν (F : FourChordFar ch1 ch2 ch3 ch4) : ∀ v ∈ ch2.ν, v ∉ ch4.ν := F.rotate4.ch1_ν_disj_ch3_ν
theorem ch3_ν_disj_ch4_ν (F : FourChordFar ch1 ch2 ch3 ch4) : ∀ v ∈ ch3.ν, v ∉ ch4.ν := F.rotate4.rotate4.ch1_ν_disj_ch2_ν

end FourChordFar

end

end MinorDecomp.HandleHost
