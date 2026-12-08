module

public import MinorDecomp.Nest.Lemma107LetterPiece
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# The cycle of a chord and a face arc (Lemma 10.7 for one letter)

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026), for a crosscap or a handle,
reads the closed inside of `D_{3n+2}` as a cycle of pieces. Each piece is cut off a sphere (the
refined annulus, or a refined rectangle) by a cycle made of two parts:

* a chord: a traced path of the graph that joins two corners of a face `f` and meets the boundary
  of `f` only at its two ends;
* the arc of `f` from the end of the chord back to its start.

This file builds that cycle (`letterChordCycle`): it is a cycle, its labels are distinct, and they
are the nodes of the chord followed by the labels of the arc.
-/

namespace MinorDecomp

@[expose] public section

/-- The number of corners of a face is the length of its labels. -/
theorem letterFaceLength_eq {M : NodeMap} {f : Fin M.F} {Ω : List ℕ}
    (hΩ : M.faceLabs f = Ω.map some) : M.faceLength f = Ω.length := by
  have h := congrArg List.length hΩ
  simpa [NodeMap.faceLabs, Map.faceFlags] using h

/-- The label at corner `j` of a face, for any `j`: the labels repeat around the face. -/
theorem letterLab_faceStep {M : NodeMap} (hM : M.IsValid) {f : Fin M.F} {Ω : List ℕ}
    (hΩ : M.faceLabs f = Ω.map some) (j : ℕ) :
    M.lab (M.faceStep^[j] f) = some (Ω.getD (j % Ω.length) 0) := by
  have hL := letterFaceLength_eq hΩ
  have hpos : 0 < Ω.length := hL ▸ hM.1.faceLength_pos f
  have hj : j % Ω.length < Ω.length := Nat.mod_lt _ hpos
  rw [← M.toMap.faceStep_iterate_mod_faceLength f j, hL]
  have hm : j % Ω.length < (M.faceLabs f).length := by rw [hΩ, List.length_map]; exact hj
  have h1 : (M.faceLabs f)[j % Ω.length]'hm = M.lab (M.faceStep^[j % Ω.length] f) := by
    simp [NodeMap.faceLabs, Map.faceFlags]
  have h2 := List.getElem_of_eq hΩ hm
  rw [List.getElem_map] at h2
  rw [List.getD_eq_getElem _ _ hj, ← h1, h2]

/-- The label at the other end of the edge at corner `j`. -/
theorem letterLab_t0_faceStep {M : NodeMap} (hM : M.IsValid) {f : Fin M.F} {Ω : List ℕ}
    (hΩ : M.faceLabs f = Ω.map some) (j : ℕ) :
    M.lab (M.t0 (M.faceStep^[j] f)) = some (Ω.getD ((j + 1) % Ω.length) 0) := by
  rw [← letterLab_faceStep hM hΩ (j + 1), Function.iterate_succ_apply']
  exact ((hM.2.1 _).1).symm

/-- A number below `2L` taken mod `L`. -/
theorem letter_mod_lt_two {x L : ℕ} (h : x < 2 * L) :
    (x < L ∧ x % L = x) ∨ (L ≤ x ∧ x % L = x - L) := by
  by_cases hx : x < L
  · exact Or.inl ⟨hx, Nat.mod_eq_of_lt hx⟩
  · refine Or.inr ⟨by omega, ?_⟩
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- The flags of the arc of `f` from corner `i₂`, `steps` corners forward. -/
def letterArcFlags (M : Map) (f : Fin M.F) (i₂ steps : ℕ) : List (Fin M.F) :=
  (List.range steps).map fun d => M.faceStep^[i₂ + d] f

/-- The labels of the arc of `f` from corner `i₂`, `steps` corners forward. -/
def letterArcLabs (Ω : List ℕ) (i₂ steps : ℕ) : List ℕ :=
  (List.range steps).map fun d => Ω.getD ((i₂ + d) % Ω.length) 0

/-- The number of corners forward from `i₂` to `i₁` around a face with `L` corners. -/
def letterSteps (L i₁ i₂ : ℕ) : ℕ := (i₁ + L - i₂) % L

theorem letterSteps_spec {L i₁ i₂ : ℕ} (h₁ : i₁ < L) (h₂ : i₂ < L) (hne : i₁ ≠ i₂) :
    0 < letterSteps L i₁ i₂ ∧ letterSteps L i₁ i₂ < L ∧
    (i₂ + letterSteps L i₁ i₂) % L = i₁ ∧
    ∀ d < letterSteps L i₁ i₂, (i₂ + d) % L ≠ i₁ := by
  unfold letterSteps
  rcases letter_mod_lt_two (x := i₁ + L - i₂) (L := L) (by omega) with ⟨hx, hs⟩ | ⟨hx, hs⟩
  · rw [hs]
    refine ⟨by omega, hx, ?_, fun d hd => ?_⟩
    · rcases letter_mod_lt_two (x := i₂ + (i₁ + L - i₂)) (L := L) (by omega) with
        ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    · rcases letter_mod_lt_two (x := i₂ + d) (L := L) (by omega) with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  · rw [hs]
    refine ⟨by omega, by omega, ?_, fun d hd => ?_⟩
    · rcases letter_mod_lt_two (x := i₂ + (i₁ + L - i₂ - L)) (L := L) (by omega) with
        ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    · rcases letter_mod_lt_two (x := i₂ + d) (L := L) (by omega) with ⟨_, h⟩ | ⟨_, h⟩ <;> omega

/-- **The cycle of a chord and a face arc.** Let `f` be a face with distinct labels `Ω`, and `Φ`
a traced path with distinct nodes `nds` from corner `i₁` of `f` to corner `i₂ ≠ i₁`, whose inner
nodes are off `f`. Then `Φ` followed by the arc of `f` from `i₂` forward to `i₁` is a cycle. Its
labels are distinct: the nodes of `Φ` without the last, then the labels of the arc. -/
theorem letterChordCycle {M : NodeMap} (hM : M.IsValid) {f : Fin M.F} {Ω : List ℕ}
    (hΩ : M.faceLabs f = Ω.map some) (hΩnd : Ω.Nodup)
    {Φ : List (Fin M.F)} {nds : List ℕ} (hlen : nds.length = Φ.length + 1)
    (hΦ : 0 < Φ.length) (hnd : nds.Nodup)
    (hlab : ∀ k : Fin Φ.length, M.lab Φ[k] = some (nds[k.1]'(by omega)) ∧
      M.lab (M.t0 Φ[k]) = some (nds[k.1 + 1]'(by omega)))
    {i₁ i₂ : ℕ} (hi₁ : i₁ < Ω.length) (hi₂ : i₂ < Ω.length) (hne : i₁ ≠ i₂)
    (hfirst : nds[0]'(by omega) = Ω[i₁]) (hlast : nds[Φ.length]'(by omega) = Ω[i₂])
    (hinner : ∀ k (_ : 0 < k) (hk : k < Φ.length), nds[k]'(by omega) ∉ Ω)
    (h3 : 3 ≤ Φ.length + letterSteps Ω.length i₁ i₂) :
    ∃ hCν : (Φ ++ letterArcFlags M.toMap f i₂ (letterSteps Ω.length i₁ i₂)).length =
        (nds.take Φ.length ++ letterArcLabs Ω i₂ (letterSteps Ω.length i₁ i₂)).length,
      M.IsCycle (Φ ++ letterArcFlags M.toMap f i₂ (letterSteps Ω.length i₁ i₂)) ∧
      (nds.take Φ.length ++ letterArcLabs Ω i₂ (letterSteps Ω.length i₁ i₂)).Nodup ∧
      ∀ i : Fin (Φ ++ letterArcFlags M.toMap f i₂ (letterSteps Ω.length i₁ i₂)).length,
        M.lab (Φ ++ letterArcFlags M.toMap f i₂ (letterSteps Ω.length i₁ i₂))[i] =
          some ((nds.take Φ.length ++ letterArcLabs Ω i₂ (letterSteps Ω.length i₁ i₂))[i.1]'
            (hCν ▸ i.2)) := by
  obtain ⟨hs0, hsL, hsend, hsne⟩ := letterSteps_spec hi₁ hi₂ hne
  set L := Ω.length with hLdef
  set steps := letterSteps L i₁ i₂ with hsteps_def
  set C := Φ ++ letterArcFlags M.toMap f i₂ steps with hC
  set ν := nds.take Φ.length ++ letterArcLabs Ω i₂ steps with hν
  have hLpos : 0 < L := by omega
  have hCl : C.length = Φ.length + steps := by
    simp [C, letterArcFlags]
  have hνl : ν.length = Φ.length + steps := by
    simp [ν, letterArcLabs]
    omega
  have hgetD : ∀ p (hp : p < L), Ω.getD p 0 = Ω[p] := fun p hp => List.getD_eq_getElem _ _ hp
  -- The labels of `ν`, piece by piece.
  have hν_lo : ∀ i (hi : i < Φ.length), ν[i]'(by omega) = nds[i]'(by omega) := by
    intro i hi
    simp only [ν]
    rw [List.getElem_append_left (by simp; omega), List.getElem_take]
  have hν_hi : ∀ i (hi : Φ.length ≤ i) (hi' : i < Φ.length + steps),
      ν[i]'(by omega) = Ω.getD ((i₂ + (i - Φ.length)) % L) 0 := by
    intro i hi hi'
    simp only [ν]
    rw [List.getElem_append_right (by simp; omega)]
    simp [letterArcLabs, hLdef]
    congr 3
    omega
  have hC_lo : ∀ i (hi : i < Φ.length), C[i]'(by omega) = Φ[i] := by
    intro i hi
    simp only [C]
    rw [List.getElem_append_left hi]
  have hC_hi : ∀ i (hi : Φ.length ≤ i) (hi' : i < Φ.length + steps),
      C[i]'(by omega) = M.faceStep^[i₂ + (i - Φ.length)] f := by
    intro i hi hi'
    simp only [C]
    rw [List.getElem_append_right hi]
    simp [letterArcFlags]
  -- The labels of `C`.
  have hlabC : ∀ i : Fin C.length, M.lab C[i] = some (ν[i.1]'(by omega)) := by
    intro i
    have hi := i.2
    by_cases h : i.1 < Φ.length
    · rw [Fin.getElem_fin, hC_lo i.1 h, hν_lo i.1 h]
      exact (hlab ⟨i.1, h⟩).1
    · rw [Fin.getElem_fin, hC_hi i.1 (by omega) (by omega), hν_hi i.1 (by omega) (by omega),
        letterLab_faceStep hM hΩ]
  -- The labels of `ν` are distinct.
  have hmemΩ : ∀ p, p < L → Ω.getD p 0 ∈ Ω := fun p hp => by
    rw [hgetD p hp]; exact List.getElem_mem _
  have hnd_arc : (letterArcLabs Ω i₂ steps).Nodup := by
    refine List.Nodup.map_on (fun x hx y hy hxy => ?_) List.nodup_range
    have hx' := List.mem_range.mp hx
    have hy' := List.mem_range.mp hy
    have hxL : (i₂ + x) % L < L := Nat.mod_lt _ hLpos
    have hyL : (i₂ + y) % L < L := Nat.mod_lt _ hLpos
    rw [hgetD _ hxL, hgetD _ hyL] at hxy
    have := (List.Nodup.getElem_inj_iff hΩnd).mp hxy
    rcases letter_mod_lt_two (x := i₂ + x) (L := L) (by omega) with ⟨_, h1⟩ | ⟨_, h1⟩ <;>
    rcases letter_mod_lt_two (x := i₂ + y) (L := L) (by omega) with ⟨_, h2⟩ | ⟨_, h2⟩ <;>
    omega
  have hνnd : ν.Nodup := by
    simp only [ν]
    rw [List.nodup_append]
    refine ⟨(List.take_sublist _ _).nodup hnd, hnd_arc, fun a ha b hb hab => ?_⟩
    subst hab
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ha
    have hk' : k < Φ.length := by simp at hk; omega
    rw [List.getElem_take] at hb
    obtain ⟨d, hd, hdeq⟩ := List.mem_map.mp hb
    have hd' := List.mem_range.mp hd
    have hdL : (i₂ + d) % L < L := Nat.mod_lt _ hLpos
    by_cases hk0 : k = 0
    · subst hk0
      rw [hfirst, hgetD _ hdL] at hdeq
      have := (List.Nodup.getElem_inj_iff hΩnd).mp hdeq
      exact hsne d hd' this
    · exact hinner k (by omega) hk' (hdeq ▸ hmemΩ _ hdL)
  -- The next label along `C`.
  have hnext : ∀ i : Fin C.length,
      M.lab (M.t0 C[i]) = some (ν[(i.1 + 1) % ν.length]'(Nat.mod_lt _ (by omega))) := by
    intro i
    have hi := i.2
    rw [Fin.getElem_fin]
    by_cases h : i.1 < Φ.length
    · have hl2 := (hlab ⟨i.1, h⟩).2
      simp only [Fin.getElem_fin] at hl2
      rw [hC_lo i.1 h, hl2]
      by_cases h' : i.1 + 1 < Φ.length
      · have hmod : (i.1 + 1) % ν.length = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [hmod]
        rw [hν_lo _ h']
      · have hi1 : i.1 + 1 = Φ.length := by omega
        have hmod : (i.1 + 1) % ν.length = Φ.length := by
          rw [hi1]; exact Nat.mod_eq_of_lt (by omega)
        simp only [hmod]
        rw [hν_hi _ le_rfl (by omega)]
        simp only [hi1, hlast, Nat.sub_self, Nat.add_zero, Nat.mod_eq_of_lt hi₂]
        rw [hgetD _ hi₂]
    · rw [hC_hi i.1 (by omega) (by omega), letterLab_t0_faceStep hM hΩ]
      by_cases h' : i.1 + 1 < Φ.length + steps
      · have hmod : (i.1 + 1) % ν.length = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [hmod]
        rw [hν_hi _ (by omega) h']
        congr 3
        omega
      · have hmod : (i.1 + 1) % ν.length = 0 := by
          rw [show i.1 + 1 = ν.length by omega, Nat.mod_self]
        simp only [hmod]
        rw [hν_lo 0 hΦ, hfirst, ← hgetD _ hi₁]
        congr 3
        rw [← hsend]
        congr 1
        omega
  have hCν : C.length = ν.length := by rw [hCl, hνl]
  have h3' : 3 ≤ ν.length := by rw [hνl]; exact h3
  exact ⟨hCν, letterIsCycle_of_labels hM hCν h3' hνnd hlabC hnext, hνnd, hlabC⟩

end

end MinorDecomp
