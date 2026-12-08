module

public import MinorDecomp.Nest.Lemma107LetterCrossChords
import MinorDecomp.Wram.FastArithHook

/-!
# The labels of the four cuts of a crosscap band

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) cuts the closed inside of the
extra level cycle into four pieces. The sealing face of each piece carries the labels `ν` of its
cut: the nodes of the chord, then the kept arc of the hole or of the cap. Here we write these labels
through the two boundaries (`Chords.W1_ν`, ...):

- `W1`: the chord, then the `X` boundary from the end of `W1`, the first gap, and the `Y` boundary
  up to the start of `W1`;
- `W2`: the chord, then the `Y` boundary from the end of `W2`, the second gap, and the `X` boundary
  up to the start of `W2`;
- `S1`: the chord, then the `Y` boundary back down to path `1`, the left side, and the `X` boundary;
- `S2`: the chord, then the `X` boundary, the right side, and the `Y` boundary back down.

The places of the eight ends on the boundaries are `pwA`, `pwB`, `pcA`, `pcB` on the `X` boundary
and `qwA`, `qwB`, `qcA`, `qcB` on the `Y` boundary.
-/

namespace MinorDecomp

@[expose] public section

/-! ## Runs of a turned list -/

/-- A run of a turned list that does not pass the start. -/
theorem letterArc_mid {A B C D : List ℕ} {i j : ℕ} (hi : i ≤ A.length) (hj : j ≤ C.length) :
    ((A ++ B ++ C ++ D).rotate i).take (A.length + B.length + j - i) = A.drop i ++ B ++ C.take j
    := by
  have hlen : i ≤ (A ++ B ++ C ++ D).length := by simp; wr_omega
  rw [List.rotate_eq_drop_append_take hlen, List.take_append_of_le_length (by simp; wr_omega),
    List.append_assoc, List.append_assoc, List.drop_append_of_le_length hi, List.take_append,
    List.take_of_length_le (by simp; wr_omega), List.length_drop,
    show A.length + B.length + j - i - (A.length - i) = B.length + j by wr_omega, List.take_append,
    List.take_of_length_le (by wr_omega), Nat.add_sub_cancel_left, List.take_append_of_le_length hj]
  simp only [List.append_assoc]

/-- A run of a turned list that passes the start. -/
theorem letterArc_wrap {A B C D : List ℕ} {i j : ℕ} (hi : i ≤ A.length) (hj : j ≤ C.length) :
    ((A ++ B ++ C ++ D).rotate (A.length + B.length + j)).take
      (i + (A ++ B ++ C ++ D).length - (A.length + B.length + j)) = C.drop j ++ D ++ A.take i := by
  have hlen : A.length + B.length + j ≤ (A ++ B ++ C ++ D).length := by simp; wr_omega
  have hd : (A ++ B ++ C ++ D).drop (A.length + B.length + j) = C.drop j ++ D := by
    rw [List.drop_append_of_le_length (by simp; wr_omega), List.drop_append,
      List.drop_of_length_le (by simp), List.nil_append, List.length_append,
      Nat.add_sub_cancel_left]
  have ht : (A ++ B ++ C ++ D).take (A.length + B.length + j) = A ++ B ++ C.take j := by
    rw [List.take_append_of_le_length (by simp; wr_omega), List.take_append,
      List.take_of_length_le (by simp), List.length_append, Nat.add_sub_cancel_left]
  rw [List.rotate_eq_drop_append_take hlen, hd, ht, List.take_append,
    List.take_of_length_le (by simp; wr_omega)]
  have h2 : i + (A ++ B ++ C ++ D).length - (A.length + B.length + j) - (C.drop j ++ D).length
      = i := by simp; wr_omega
  rw [h2, List.append_assoc A, List.take_append_of_le_length hi]

/-! ## The inner nodes of a chord -/

namespace LetterChord

variable {M : NodeMap} {f : Fin M.F} {Ω : List ℕ} (ch : LetterChord M f Ω)

/-- The inner nodes of the chord, in order. -/
def mid : List ℕ := (ch.nds.drop 1).take (ch.Φ.length - 1)

theorem nds_take : ch.nds.take ch.Φ.length = [Ω[ch.i₁]'ch.hi₁] ++ ch.mid := by
  have h0 : 0 < ch.nds.length := by have := ch.hlen; wr_omega
  have hc : ch.nds = ch.nds[0] :: ch.nds.drop 1 := by
    rw [← List.drop_eq_getElem_cons h0, List.drop_zero]
  obtain ⟨k, hk⟩ : ∃ k, ch.Φ.length = k + 1 := ⟨ch.Φ.length - 1, by have := ch.hΦ; wr_omega⟩
  rw [← ch.hfirst, mid, hk]
  conv_lhs => rw [hc]
  rw [List.take_succ_cons]
  simp

theorem nds_eq : ch.nds = [Ω[ch.i₁]'ch.hi₁] ++ ch.mid ++ [Ω[ch.i₂]'ch.hi₂] := by
  rw [← ch.nds_take, ← ch.hlast]
  have hl : ch.Φ.length < ch.nds.length := by have := ch.hlen; wr_omega
  conv_lhs => rw [← List.take_append_drop ch.Φ.length ch.nds]
  rw [List.drop_eq_getElem_cons hl, List.drop_of_length_le (by have := ch.hlen; wr_omega)]

theorem mid_length : ch.mid.length = ch.Φ.length - 1 := by
  simp [mid]; have := ch.hlen; wr_omega

/-- **The labels of the cut**: the start, the inner nodes, and the kept arc. -/
theorem ν_eq : ch.ν = [Ω[ch.i₁]'ch.hi₁] ++ ch.mid ++ (Ω.rotate ch.i₂).take ch.steps := by
  rw [ν, ch.nds_take, letterArcLabs_eq (le_of_lt ch.steps_spec.2.1)]

/-- The inner nodes are nodes of the chord. -/
theorem mem_nds_of_mid {v : ℕ} (hv : v ∈ ch.mid) : v ∈ ch.nds := by
  rw [ch.nds_eq]; simp [hv]

/-- The inner nodes miss the face. -/
theorem mid_not_Ω {v : ℕ} (hv : v ∈ ch.mid) : v ∉ Ω := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
  have hk' : k < ch.Φ.length - 1 := by rw [← ch.mid_length]; exact hk
  have he : ch.mid[k] = ch.nds[k + 1]'(by have := ch.hlen; wr_omega) := by
    simp [mid, List.getElem_take]
  rw [he]
  exact ch.hinner (k + 1) (by wr_omega) (by wr_omega)

theorem mid_nodup : ch.mid.Nodup := by
  have h := ch.hnd
  rw [ch.nds_eq] at h
  exact (List.nodup_append.mp (List.nodup_append.mp h).1).2.1

end LetterChord

namespace LetterCrossSetup

variable {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
  {arcChoice : Fin R.cells.length → Bool} {s p n c : ℕ} {hn : 10 ≤ n} {hs : 0 < s}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {hc_room : c + wallBandStepD p * n < s}
  {mP g1 g2 : ℕ} {P_paths : Fin mP → Path} {radX₀ radY₀ : Fin mP → Path}
  {radG1 : Fin g1 → Path} {radG2 : Fin g2 → Path}
  (su : LetterCrossSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2)

/-! ## The ends on the boundaries -/

/-- The place of the first contact of `radX a*` on the `X` boundary. -/
def pwA : ℕ := su.Xb.idxOf (su.wX su.aS)

/-- The place of the first contact of `radX b*` on the `X` boundary. -/
def pwB : ℕ := su.Xb.idxOf (su.wX su.bS)

/-- The place of the restriction point of path `a*` on the `X` boundary. -/
def pcA : ℕ := su.Xb.idxOf (su.cX su.aS)

/-- The place of the restriction point of path `b*` on the `X` boundary. -/
def pcB : ℕ := su.Xb.idxOf (su.cX su.bS)

/-- The place of the first contact of `radY a*` on the `Y` boundary. -/
def qwA : ℕ := su.Yb.idxOf (su.wY su.aS)

/-- The place of the first contact of `radY b*` on the `Y` boundary. -/
def qwB : ℕ := su.Yb.idxOf (su.wY su.bS)

/-- The place of the restriction point of path `a*` on the `Y` boundary. -/
def qcA : ℕ := su.Yb.idxOf (su.cY su.aS)

/-- The place of the restriction point of path `b*` on the `Y` boundary. -/
def qcB : ℕ := su.Yb.idxOf (su.cY su.bS)

/-- **The ends sit strictly inside the boundaries.** -/
theorem ends_pos :
    (1 ≤ su.pwA ∧ su.pwA + 2 ≤ su.Xb.length) ∧ (1 ≤ su.pwB ∧ su.pwB + 2 ≤ su.Xb.length) ∧
    (1 ≤ su.pcA ∧ su.pcA + 2 ≤ su.Xb.length) ∧ (1 ≤ su.pcB ∧ su.pcB + 2 ≤ su.Xb.length) ∧
    (1 ≤ su.qwA ∧ su.qwA + 2 ≤ su.Yb.length) ∧ (1 ≤ su.qwB ∧ su.qwB + 2 ≤ su.Yb.length) ∧
    (1 ≤ su.qcA ∧ su.qcA + 2 ≤ su.Yb.length) ∧ (1 ≤ su.qcB ∧ su.qcB + 2 ≤ su.Yb.length) :=
  ⟨su.Xb_pos (su.wX_inX su.aS_inner), su.Xb_pos (su.wX_inX su.bS_inner),
    su.Xb_pos (su.cX_inX su.aS_inner), su.Xb_pos (su.cX_inX su.bS_inner),
    su.Yb_pos (su.wY_inY su.aS_inner), su.Yb_pos (su.wY_inY su.bS_inner),
    su.Yb_pos (su.cY_inY su.aS_inner), su.Yb_pos (su.cY_inY su.bS_inner)⟩

/-- **The ends of path `a*` come before those of path `b*`**, on both boundaries (`X_order`,
`Y_order`). -/
theorem ends_order :
    su.pwA < su.pwB ∧ su.pwA < su.pcB ∧ su.pcA < su.pwB ∧ su.pcA < su.pcB ∧
    su.qwA < su.qwB ∧ su.qwA < su.qcB ∧ su.qcA < su.qwB ∧ su.qcA < su.qcB := by
  have h1 := su.aS_inner.1
  have h2 := su.bS_inner.2
  have hab := su.aS_lt_bS
  exact ⟨su.X_order h1 hab h2 (su.wX_mem_pre _) (su.wX_Ω _) (su.wX_mem_pre _) (su.wX_Ω _),
    su.X_order h1 hab h2 (su.wX_mem_pre _) (su.wX_Ω _) (su.cX_mem_pre _) (su.cX_Ω _),
    su.X_order h1 hab h2 (su.cX_mem_pre _) (su.cX_Ω _) (su.wX_mem_pre _) (su.wX_Ω _),
    su.X_order h1 hab h2 (su.cX_mem_pre _) (su.cX_Ω _) (su.cX_mem_pre _) (su.cX_Ω _),
    su.Y_order h1 hab h2 (su.wY_mem_pre _) (su.wY_Ω _) (su.wY_mem_pre _) (su.wY_Ω _),
    su.Y_order h1 hab h2 (su.wY_mem_pre _) (su.wY_Ω _) (su.cY_mem_pre _) (su.cY_Ω _),
    su.Y_order h1 hab h2 (su.cY_mem_pre _) (su.cY_Ω _) (su.wY_mem_pre _) (su.wY_Ω _),
    su.Y_order h1 hab h2 (su.cY_mem_pre _) (su.cY_Ω _) (su.cY_mem_pre _) (su.cY_Ω _)⟩

theorem Xb_get_pwA : su.Xb[su.pwA]'(by have := su.ends_pos; wr_omega) = su.wX su.aS :=
  List.getElem_idxOf _
theorem Xb_get_pwB : su.Xb[su.pwB]'(by have := su.ends_pos; wr_omega) = su.wX su.bS :=
  List.getElem_idxOf _
theorem Xb_get_pcA : su.Xb[su.pcA]'(by have := su.ends_pos; wr_omega) = su.cX su.aS :=
  List.getElem_idxOf _
theorem Xb_get_pcB : su.Xb[su.pcB]'(by have := su.ends_pos; wr_omega) = su.cX su.bS :=
  List.getElem_idxOf _
theorem Yb_get_qwA : su.Yb[su.qwA]'(by have := su.ends_pos; wr_omega) = su.wY su.aS :=
  List.getElem_idxOf _
theorem Yb_get_qwB : su.Yb[su.qwB]'(by have := su.ends_pos; wr_omega) = su.wY su.bS :=
  List.getElem_idxOf _
theorem Yb_get_qcA : su.Yb[su.qcA]'(by have := su.ends_pos; wr_omega) = su.cY su.aS :=
  List.getElem_idxOf _
theorem Yb_get_qcB : su.Yb[su.qcB]'(by have := su.ends_pos; wr_omega) = su.cY su.bS :=
  List.getElem_idxOf _

/-! ## The labels of the four cuts -/

namespace Chords

variable {su} (ch : su.Chords)

/-- The labels of the cut of `W1`. -/
theorem W1_ν : ch.W1.ν = [su.wY su.aS] ++ ch.W1.mid ++
    (su.Xb.drop su.pwB ++ su.prep.inG1 ++ su.Yb.take su.qwA) := by
  have hp := su.ends_pos
  have hmY := su.mem_Yb_of_inY (su.wY_inY su.aS_inner)
  have hmX := su.mem_Xb_of_inX (su.wX_inX su.bS_inner)
  have h1 : ch.W1.i₁ = su.Xb.length + su.prep.inG1.length + su.qwA := by
    rw [ch.W1_i₁, su.Ωc_idx_Y hmY]; rfl
  have h2 : ch.W1.i₂ = su.pwB := by rw [ch.W1_i₂, su.Ωc_idx_X hmX]; rfl
  have hst : ch.W1.steps = su.Xb.length + su.prep.inG1.length + su.qwA - su.pwB := by
    rw [LetterChord.steps, h1, h2, letterSteps_of_lt (by wr_omega) (by rw [su.Ωc_length]; wr_omega)]
  rw [ch.W1.ν_eq, hst, h2]
  have hs : (su.Ωc.rotate su.pwB).take (su.Xb.length + su.prep.inG1.length + su.qwA - su.pwB) =
      su.Xb.drop su.pwB ++ su.prep.inG1 ++ su.Yb.take su.qwA := by
    rw [Ωc_eq]; exact letterArc_mid (by wr_omega) (by wr_omega)
  rw [hs]
  congr 2
  have := ch.W1.hi₁
  simp only [ch.W1_i₁, List.getElem_idxOf]

/-- The labels of the cut of `W2`. -/
theorem W2_ν : ch.W2.ν = [su.wX su.aS] ++ ch.W2.mid ++
    (su.Yb.drop su.qwB ++ su.prep.inG2 ++ su.Xb.take su.pwA) := by
  have hp := su.ends_pos
  have hmX := su.mem_Xb_of_inX (su.wX_inX su.aS_inner)
  have hmY := su.mem_Yb_of_inY (su.wY_inY su.bS_inner)
  have h1 : ch.W2.i₁ = su.pwA := by rw [ch.W2_i₁, su.Ωc_idx_X hmX]; rfl
  have h2 : ch.W2.i₂ = su.Xb.length + su.prep.inG1.length + su.qwB := by
    rw [ch.W2_i₂, su.Ωc_idx_Y hmY]; rfl
  have hst : ch.W2.steps = su.pwA + su.Ωc.length -
      (su.Xb.length + su.prep.inG1.length + su.qwB) := by
    rw [LetterChord.steps, h1, h2, letterSteps_of_gt (by wr_omega) (by rw [su.Ωc_length]; wr_omega)]
  rw [ch.W2.ν_eq, hst, h2]
  have hs : (su.Ωc.rotate (su.Xb.length + su.prep.inG1.length + su.qwB)).take
      (su.pwA + su.Ωc.length - (su.Xb.length + su.prep.inG1.length + su.qwB)) =
      su.Yb.drop su.qwB ++ su.prep.inG2 ++ su.Xb.take su.pwA := by
    rw [Ωc_eq]; exact letterArc_wrap (by wr_omega) (by wr_omega)
  rw [hs]
  congr 2
  have := ch.W2.hi₁
  simp only [ch.W2_i₁, List.getElem_idxOf]

/-- The labels of the cut of `S1`. -/
theorem S1_ν : ch.S1.ν = [su.cX su.aS] ++ ch.S1.mid ++
    ((su.Yb.take (su.qcA + 1)).reverse ++ su.Ls ++ su.Xb.take su.pcA) := by
  have hp := su.ends_pos
  have hmX := su.mem_Xb_of_inX (su.cX_inX su.aS_inner)
  have hmY := su.mem_Yb_of_inY (su.cY_inY su.aS_inner)
  have h1 : ch.S1.i₁ = su.pcA := by rw [ch.S1_i₁, su.Λ_idx_X hmX]; rfl
  have h2 : ch.S1.i₂ = su.Xb.length + su.Rs.length + (su.Yb.length - 1 - su.qcA) := by
    rw [ch.S1_i₂, su.Λ_idx_Y hmY]; rfl
  have hst : ch.S1.steps = su.pcA + su.Λ.length -
      (su.Xb.length + su.Rs.length + (su.Yb.length - 1 - su.qcA)) := by
    rw [LetterChord.steps, h1, h2, letterSteps_of_gt (by wr_omega) (by rw [su.Λ_length]; wr_omega)]
  rw [ch.S1.ν_eq, hst, h2]
  have hYr : su.Yb.reverse.length = su.Yb.length := List.length_reverse
  have hs : (su.Λ.rotate (su.Xb.length + su.Rs.length + (su.Yb.length - 1 - su.qcA))).take
      (su.pcA + su.Λ.length - (su.Xb.length + su.Rs.length + (su.Yb.length - 1 - su.qcA))) =
      su.Yb.reverse.drop (su.Yb.length - 1 - su.qcA) ++ su.Ls ++ su.Xb.take su.pcA := by
    rw [Λ]; exact letterArc_wrap (by wr_omega) (by wr_omega)
  rw [hs, List.drop_reverse, show su.Yb.length - (su.Yb.length - 1 - su.qcA) = su.qcA + 1 by
    wr_omega]
  congr 2
  have := ch.S1.hi₁
  simp only [ch.S1_i₁, List.getElem_idxOf]

/-- The labels of the cut of `S2`. -/
theorem S2_ν : ch.S2.ν = [su.cY su.bS] ++ ch.S2.mid ++
    (su.Xb.drop su.pcB ++ su.Rs ++ (su.Yb.drop (su.qcB + 1)).reverse) := by
  have hp := su.ends_pos
  have hmX := su.mem_Xb_of_inX (su.cX_inX su.bS_inner)
  have hmY := su.mem_Yb_of_inY (su.cY_inY su.bS_inner)
  have h1 : ch.S2.i₁ = su.Xb.length + su.Rs.length + (su.Yb.length - 1 - su.qcB) := by
    rw [ch.S2_i₁, su.Λ_idx_Y hmY]; rfl
  have h2 : ch.S2.i₂ = su.pcB := by rw [ch.S2_i₂, su.Λ_idx_X hmX]; rfl
  have hst : ch.S2.steps = su.Xb.length + su.Rs.length + (su.Yb.length - 1 - su.qcB) - su.pcB
      := by
    rw [LetterChord.steps, h1, h2, letterSteps_of_lt (by wr_omega) (by rw [su.Λ_length]; wr_omega)]
  rw [ch.S2.ν_eq, hst, h2]
  have hYr : su.Yb.reverse.length = su.Yb.length := List.length_reverse
  have hs : (su.Λ.rotate su.pcB).take
      (su.Xb.length + su.Rs.length + (su.Yb.length - 1 - su.qcB) - su.pcB) =
      su.Xb.drop su.pcB ++ su.Rs ++ su.Yb.reverse.take (su.Yb.length - 1 - su.qcB) := by
    rw [Λ]; exact letterArc_mid (by wr_omega) (by wr_omega)
  rw [hs, List.take_reverse, show su.Yb.length - (su.Yb.length - 1 - su.qcB) = su.qcB + 1 by
    wr_omega]
  congr 2
  have := ch.S2.hi₁
  simp only [ch.S2_i₁, List.getElem_idxOf]

end Chords

end LetterCrossSetup

end

end MinorDecomp
