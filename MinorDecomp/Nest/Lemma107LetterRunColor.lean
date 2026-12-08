module

public import MinorDecomp.Nest.Lemma107LetterRingColor
public import MinorDecomp.Nest.Lemma107LetterPiece
public import MinorDecomp.Nest.BandCycleColor
import all MinorDecomp.Nest.BandCycleColor
import MinorDecomp.Wram.FastArithHook

/-!
# Colorings of the pieces for a cycle that runs through several pieces

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) reads the closed inside of each
level cycle `D_i` from its trace `Γ_i`. For a letter, the child sphere is a cycle of pieces
(`LetterRingData`), and `Γ_i` runs through every piece. Near the boundaries it may go back and forth
between two pieces many times. To tell the two sides of `Γ_i` apart, we color each piece. The part
of `Γ_i` in a piece is a set of chords of its sealing face, cut at the vertices where `Γ_i` changes
piece (the switch vertices). `singleSide_multiRun_color` colors a sphere for such chords, with known
colors next to the sealing face (`piece_color`).
-/

namespace MinorDecomp

@[expose] public section

namespace LetterRingData

variable {k : ℕ} (D : LetterRingData k)

/-- Whether a flag of the child sphere is lifted from piece `i`. -/
noncomputable def inPiece (i : Fin k) (c : Fin D.fin.A.F) : Bool :=
  open Classical in decide (∃ b, ¬ (D.P i).SameFace (D.g i) b ∧ (D.lp i).f b = c)

theorem inPiece_lp (i : Fin k) {b : Fin (D.P i).F} (hb : ¬ (D.P i).SameFace (D.g i) b) :
    D.inPiece i ((D.lp i).f b) = true := by
  simp only [inPiece, decide_eq_true_eq]
  exact ⟨b, hb, rfl⟩

theorem inPiece_lp_ne {i i' : Fin k} (hii : i ≠ i') {b : Fin (D.P i').F}
    (hb : ¬ (D.P i').SameFace (D.g i') b) : D.inPiece i ((D.lp i').f b) = false := by
  simp only [inPiece, decide_eq_false_iff_not]
  rintro ⟨b', hb', heq⟩
  exact D.lp_ne_lp hii hb' hb (heq ▸ D.fin.A.sameFace_refl _)

/-- **The coloring of one piece.** Let `Γ` be a cycle of the child sphere that has flags in piece
`i` and flags outside it, where each flag in piece `i` is lifted from a flag of the piece off its
sealing face on both sides. Let `pos v` be a corner of the sealing face labelled `v`, for each
switch vertex `v`. Then the piece has a coloring that is unchanged by `t0`, `t1`, and by `t2` away
from `Γ`. Next to corner `m` of the sealing face, its color is the parity of the switch vertices
at corners up to `m`. -/
theorem piece_color (i : Fin k) {Γ : List (Fin D.fin.A.F)} (hΓ : D.fin.A.IsCycle Γ)
    (hΓ_lab : ∀ c ∈ Γ, ∃ v, D.fin.A.lab c = some v)
    (hT : ∃ c ∈ Γ, D.inPiece i c = true) (hF : ∃ c ∈ Γ, D.inPiece i c = false)
    (hsplit : ∀ c ∈ Γ, D.inPiece i c = true → ∃ b, ¬ (D.P i).SameFace (D.g i) b ∧
      ¬ (D.P i).SameFace (D.g i) ((D.P i).t2 b) ∧ c = (D.lp i).f b)
    (pos : ℕ → Fin ((D.P i).faceLength (D.g i)))
    (hpos : ∀ v ∈ switchVerts Γ (D.inPiece i) D.fin.A.lab,
      (D.P i).lab ((D.P i).faceStep^[(pos v).1] (D.g i)) = some v) :
    ∃ col : Fin (D.P i).F → Bool,
      (∀ z, col ((D.P i).t0 z) = col z) ∧ (∀ z, col ((D.P i).t1 z) = col z) ∧
      (∀ z, ¬ (D.P i).SameFace (D.g i) z → ¬ (D.P i).SameFace (D.g i) ((D.P i).t2 z) →
        ¬ D.fin.A.OnCycle Γ ((D.lp i).f z) → col ((D.P i).t2 z) = col z) ∧
      ∀ m : Fin ((D.P i).faceLength (D.g i)),
        col ((D.P i).t2 ((D.P i).faceStep^[m.1] (D.g i))) =
          xorParity (fun v => decide ((pos v).1 ≤ m.1))
            (switchVerts Γ (D.inPiece i) D.fin.A.lab) := by
  classical
  obtain ⟨rot, hrot, pairs, _, _, _, hp_props, _, hp_mono, hSW_perm_T, _, _⟩ :=
    splitCyclicRuns_switchVerts_perm Γ (D.inPiece i) D.fin.A.lab hT hF
  let Γ' := Γ.rotate rot
  have hΓ'_len : Γ'.length = Γ.length := List.length_rotate Γ rot
  have hΓ'_mem : ∀ c ∈ Γ', c ∈ Γ := fun c hc => (List.mem_rotate (l := Γ) (n := rot)).mp hc
  have hΓ'_cyc : D.fin.A.IsCycle Γ' := isCycle_rotate hΓ hrot
  let ints : List (ℕ × ℕ) := pairs.map Prod.fst
  have hint_v : ∀ j : Fin ints.length, ints[j].1 < ints[j].2 ∧ ints[j].2 ≤ Γ'.length := fun j => by
    have hj : j.1 < pairs.length := by simpa [ints] using j.2
    have hpj := hp_props ⟨j.1, hj⟩
    simp only [Fin.getElem_fin, ints, List.getElem_map] at hpj ⊢
    omega
  have hperm : ((ints.flatMap fun p => [p.1, p.2 % Γ'.length]).map
      (fun q => if hq : q < Γ'.length then (D.fin.A.lab (Γ'[q]'hq)).getD 0 else 0)).Perm
      (switchVerts Γ (D.inPiece i) D.fin.A.lab) := by
    have h1 : (ints.flatMap fun p => [p.1, p.2 % Γ'.length]) =
        pairs.flatMap fun p => [p.1.1, p.1.2 % Γ.length] := by
      simp [ints, List.flatMap_map, hΓ'_len]
    rw [h1]
    exact hSW_perm_T
  let inF : ∀ a : Fin (D.P i).F, ¬ (D.P i).SameFace (D.g i) a → Fin D.fin.A.F :=
    fun a _ => (D.lp i).f a
  have hlab_F : ∀ (z : Fin (D.P i).F) (hz : ¬ (D.P i).SameFace (D.g i) z),
      D.fin.A.lab (inF z hz) = (D.P i).lab z := fun z hz => (D.lp i).lab z hz
  have hlab_F_t0 : ∀ (z : Fin (D.P i).F) (hz : ¬ (D.P i).SameFace (D.g i) z),
      D.fin.A.lab (D.fin.A.t0 (inF z hz)) = (D.P i).lab ((D.P i).t0 z) := fun z hz => by
    change D.fin.A.lab (D.fin.A.t0 ((D.lp i).f z)) = _
    rw [(D.lp i).t0 z hz, (D.lp i).lab _ ((D.lp i).U_t0 z hz)]
  have hse_F : ∀ (a b : Fin (D.P i).F) (ha : ¬ (D.P i).SameFace (D.g i) a)
      (_ha2 : ¬ (D.P i).SameFace (D.g i) ((D.P i).t2 a))
      (hb : ¬ (D.P i).SameFace (D.g i) b), (D.P i).SameEdge a b →
      D.fin.A.SameEdge (inF a ha) (inF b hb) := fun a b ha ha2 hb hse =>
    ((D.lp i).sameEdge_iff (D.hP i).1 D.fin.valid.1 ha hb
      ((D.lp i).farSide_of_not_U ha2)).mpr hse
  obtain ⟨Γ₁, hΓ₁_off, col, hΓ₁_in, h_t0, h_t1, h_t2, h_bdry⟩ :=
    singleSide_multiRun_color (D.hP i) D.fin.valid (D.hPχ i) (D.hg_simple i) inF hlab_F
      hlab_F_t0 hse_F hΓ'_cyc (fun c hc => hΓ_lab c (hΓ'_mem c hc)) ints hint_v
      (fun a b hab => by
        have ha : a.1 < pairs.length := by simpa [ints] using a.2
        have hb : b.1 < pairs.length := by simpa [ints] using b.2
        have hm := hp_mono ⟨a.1, ha⟩ ⟨b.1, hb⟩ hab
        have hpa := hp_props ⟨a.1, ha⟩
        simp only [Fin.getElem_fin, ints, List.getElem_map] at hm hpa ⊢
        omega)
      (fun j => Or.inl (by
        have hj : j.1 < pairs.length := by simpa [ints] using j.2
        have hpj := hp_props ⟨j.1, hj⟩
        simp only [Fin.getElem_fin, ints, List.getElem_map] at hpj ⊢
        omega))
      (fun j d hd hdl => by
        have hj : j.1 < pairs.length := by simpa [ints] using j.2
        have hpj := hp_props ⟨j.1, hj⟩
        have heq1 : ints[j].1 = pairs[j.1].1.1 := by simp [ints]
        have heq2 : ints[j].2 = pairs[j.1].1.2 := by simp [ints]
        have htr : D.inPiece i (Γ'[ints[j].1 + d]'hdl) = true := by
          simp only [Fin.getElem_fin] at hpj heq1 heq2 hd hdl ⊢
          exact hpj.2.2.2.2.1 (ints[j.1].1 + d) hdl (by omega) (by omega)
        obtain ⟨b, hb, hb2, heq⟩ := hsplit _ (hΓ'_mem _ (List.getElem_mem hdl)) htr
        exact ⟨b, hb, hb2, heq⟩)
      pos (switchVerts Γ (D.inPiece i) D.fin.A.lab) hperm hpos
  refine ⟨col, h_t0, h_t1, fun z hz hz2 hoff => h_t2 z hz hz2 ?_, h_bdry⟩
  intro c hc hse
  obtain ⟨ho, hmem⟩ := hΓ₁_in c hc
  apply hoff
  refine ⟨inF c ho, hΓ'_mem _ hmem, ?_⟩
  have hc2 : ¬ (D.P i).SameFace (D.g i) ((D.P i).t2 c) := by
    intro h
    have hz' : (D.P i).SameEdge c z := (D.P i).sameEdge_symm hse
    rcases ((D.P i).toMap.sameEdge_iff (D.hP i).1).mp hz' with h' | h' | h' | h'
    · exact hz2 (h' ▸ h)
    · rw [h', ← (D.hP i).1.t0_t2] at hz2
      exact hz2 (h.trans ((D.P i).toMap.sameFace_t0 _))
    · rw [h'] at hz
      exact hz h
    · rw [h'] at hz
      exact hz (h.trans ((D.P i).toMap.sameFace_t0 _))
  exact hse_F c z ho hc2 hz ((D.P i).sameEdge_symm hse)

end LetterRingData

end

end MinorDecomp
