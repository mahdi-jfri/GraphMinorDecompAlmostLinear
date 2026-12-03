module

public import MinorDecomp.Nest.LetterCrossHostGeom

/-!
# Skeleton face matching and label distinctness for the crosscap host (Lemma 10.7)

Continuing from `LetterCrossHostGeom`, this file proves:
* `farA_ν_rotate`: a rotation of `I.farA.ν` matches `f_outer` of `crosscapBandSkeleton_full`;
* `farR_ν_rotate`: a rotation of `I.farR.ν` matches `f_rect` of `crosscapBandSkeleton_full`;
* `open_face_eq_ft_reverse`: `f_open` of `crosscapBandSkeleton_full` is a rotation of
  `I.ft.reverse`;
* `skel_nodup`: the combined label list of `crosscapBandSkeleton_full` has no duplicates.
-/

namespace MinorDecomp

@[expose] public section

namespace LetterCrossHostInput

variable {S : Society} {n : ℕ} {Z : Finset ℕ} {Vout Eout : Set ℕ} {sph : BandSphere S.graph n}
  (I : LetterCrossHostInput S Z Vout Eout sph)

/-- Rotating `I.farA.ν` matches `f_outer` of `crosscapBandSkeleton_full`. -/
theorem farA_ν_rotate :
    I.farA.ν.rotate (letterSeg I.Xb I.W2.startLab I.c0).length =
      [I.c0] ++ I.sX ++ [I.c1] ++ I.sG1 ++ [I.c2] ++ I.sY ++ [I.c3] ++ I.sG2 := by
  have hX1 : letterSeg I.Xb I.W2.startLab I.W1.endLab =
      letterSeg I.Xb I.W2.startLab I.c0 ++ letterSeg I.Xb I.c0 I.c1 ++
        letterSeg I.Xb I.c1 I.W1.endLab := by
    rw [Xb, letterSeg_pad I.Xb_nd I.W2_ends.1 I.W1_ends.2,
      letterSeg_pad I.Xb_nd I.W2_ends.1 I.c0_mem_inX,
      letterSeg_pad I.Xb_nd I.c0_mem_inX I.c1_mem_inX,
      letterSeg_pad I.Xb_nd I.c1_mem_inX I.W1_ends.2]
    rw [letterSeg_append_le (by rw [I.idxOf_c0]; exact le_max_left _ _)
      (by rw [I.idxOf_c0, I.idxOf_c1]; exact le_of_lt I.order_X) I.c1_mem_inX,
      letterSeg_append_le (by rw [I.idxOf_c1]; have := I.order_X; unfold iX1; wr_omega)
      (by rw [I.idxOf_c1]; exact min_le_left _ _) I.W1_ends.2]
  have hY1 : letterSeg I.Yb I.W1.startLab I.W2.endLab =
      letterSeg I.Yb I.W1.startLab I.c2 ++ letterSeg I.Yb I.c2 I.c3 ++
        letterSeg I.Yb I.c3 I.W2.endLab := by
    rw [Yb, letterSeg_pad I.Yb_nd I.W1_ends.1 I.W2_ends.2,
      letterSeg_pad I.Yb_nd I.W1_ends.1 I.c2_mem_inY,
      letterSeg_pad I.Yb_nd I.c2_mem_inY I.c3_mem_inY,
      letterSeg_pad I.Yb_nd I.c3_mem_inY I.W2_ends.2]
    rw [letterSeg_append_ge (by rw [I.idxOf_c2, I.idxOf_c3]; exact le_of_lt I.order_Y)
      (by rw [I.idxOf_c2]; exact min_le_left _ _) I.W1_ends.1,
      letterSeg_append_ge (by rw [I.idxOf_c3]; exact le_max_left _ _)
      (by rw [I.idxOf_c3]; have := I.order_Y; unfold iY0; wr_omega) I.W1_ends.1]
  rw [I.farA_ν_eq, hX1, hY1]
  have hre : letterSeg I.Xb I.W2.startLab I.c0 ++ letterSeg I.Xb I.c0 I.c1 ++
        letterSeg I.Xb I.c1 I.W1.endLab ++ I.W1.nds.reverse.dropLast ++
        (letterSeg I.Yb I.W1.startLab I.c2 ++ letterSeg I.Yb I.c2 I.c3 ++
          letterSeg I.Yb I.c3 I.W2.endLab) ++ I.W2.nds.reverse.dropLast =
      letterSeg I.Xb I.W2.startLab I.c0 ++
        (letterSeg I.Xb I.c0 I.c1 ++
          (letterSeg I.Xb I.c1 I.W1.endLab ++ I.W1.nds.reverse.dropLast ++
            letterSeg I.Yb I.W1.startLab I.c2) ++
          letterSeg I.Yb I.c2 I.c3 ++
          (letterSeg I.Yb I.c3 I.W2.endLab ++ I.W2.nds.reverse.dropLast)) := by
    simp [List.append_assoc]
  rw [hre, List.rotate_append_length_eq]
  rw [← I.cons_sX, ← I.cons_sY, ← I.cons_sG1]
  have hG2 := I.cons_sG2
  have : [I.c0] ++ I.sX ++ ([I.c1] ++ I.sG1) ++ ([I.c2] ++ I.sY) ++
      (letterSeg I.Yb I.c3 I.W2.endLab ++ I.W2.nds.reverse.dropLast) ++
      letterSeg I.Xb I.W2.startLab I.c0 =
      [I.c0] ++ I.sX ++ [I.c1] ++ I.sG1 ++ [I.c2] ++ I.sY ++
        (letterSeg I.Yb I.c3 I.W2.endLab ++ I.W2.nds.reverse.dropLast ++
          letterSeg I.Xb I.W2.startLab I.c0) := by simp [List.append_assoc]
  rw [this, ← hG2]; simp [List.append_assoc]

/-- Rotating `I.farR.ν` matches `f_rect` of `crosscapBandSkeleton_full`. -/
theorem farR_ν_rotate :
    I.farR.ν.rotate (letterSeg I.Xb I.S1.startLab I.c0).length =
      [I.c0] ++ I.sX ++ [I.c1] ++ I.sR ++ [I.c3] ++ I.sY.reverse ++ [I.c2] ++ I.sL := by
  have hX1 : letterSeg I.Xb I.S1.startLab I.S2.endLab =
      letterSeg I.Xb I.S1.startLab I.c0 ++ letterSeg I.Xb I.c0 I.c1 ++
        letterSeg I.Xb I.c1 I.S2.endLab := by
    rw [Xb, letterSeg_pad I.Xb_nd I.S1_ends.1 I.S2_ends.2,
      letterSeg_pad I.Xb_nd I.S1_ends.1 I.c0_mem_inX,
      letterSeg_pad I.Xb_nd I.c0_mem_inX I.c1_mem_inX,
      letterSeg_pad I.Xb_nd I.c1_mem_inX I.S2_ends.2]
    rw [letterSeg_append_le (by rw [I.idxOf_c0]; exact le_max_right _ _)
      (by rw [I.idxOf_c0, I.idxOf_c1]; exact le_of_lt I.order_X) I.c1_mem_inX,
      letterSeg_append_le (by rw [I.idxOf_c1]; have := I.order_X; unfold iX1; wr_omega)
      (by rw [I.idxOf_c1]; exact min_le_right _ _) I.S2_ends.2]
  have hY1 : letterSeg I.Yb I.S2.startLab I.S1.endLab =
      letterSeg I.Yb I.S2.startLab I.c3 ++ letterSeg I.Yb I.c3 I.c2 ++
        letterSeg I.Yb I.c2 I.S1.endLab := by
    rw [Yb, letterSeg_pad I.Yb_nd I.S2_ends.1 I.S1_ends.2,
      letterSeg_pad I.Yb_nd I.S2_ends.1 I.c3_mem_inY,
      letterSeg_pad I.Yb_nd I.c3_mem_inY I.c2_mem_inY,
      letterSeg_pad I.Yb_nd I.c2_mem_inY I.S1_ends.2]
    rw [letterSeg_append_le (by rw [I.idxOf_c3]; exact le_max_right _ _)
      (by rw [I.idxOf_c3, I.idxOf_c2]; exact le_of_lt I.order_Y) I.c2_mem_inY,
      letterSeg_append_le (by rw [I.idxOf_c2]; have := I.order_Y; unfold iY1; wr_omega)
      (by rw [I.idxOf_c2]; exact min_le_right _ _) I.S1_ends.2]
  rw [I.farR_ν_eq, hX1, hY1]
  have hre : letterSeg I.Xb I.S1.startLab I.c0 ++ letterSeg I.Xb I.c0 I.c1 ++
        letterSeg I.Xb I.c1 I.S2.endLab ++ I.S2.nds.reverse.dropLast ++
        (letterSeg I.Yb I.S2.startLab I.c3 ++ letterSeg I.Yb I.c3 I.c2 ++
          letterSeg I.Yb I.c2 I.S1.endLab) ++ I.S1.nds.reverse.dropLast =
      letterSeg I.Xb I.S1.startLab I.c0 ++
        (letterSeg I.Xb I.c0 I.c1 ++
          (letterSeg I.Xb I.c1 I.S2.endLab ++ I.S2.nds.reverse.dropLast ++
            letterSeg I.Yb I.S2.startLab I.c3) ++
          letterSeg I.Yb I.c3 I.c2 ++
          (letterSeg I.Yb I.c2 I.S1.endLab ++ I.S1.nds.reverse.dropLast)) := by
    simp [List.append_assoc]
  rw [hre, List.rotate_append_length_eq]
  rw [← I.cons_sX, ← I.cons_sY_rev, ← I.cons_sR]
  have hL := I.cons_sL
  have : [I.c0] ++ I.sX ++ ([I.c1] ++ I.sR) ++ ([I.c3] ++ I.sY.reverse) ++
      (letterSeg I.Yb I.c2 I.S1.endLab ++ I.S1.nds.reverse.dropLast) ++
      letterSeg I.Xb I.S1.startLab I.c0 =
      [I.c0] ++ I.sX ++ [I.c1] ++ I.sR ++ [I.c3] ++ I.sY.reverse ++
        (letterSeg I.Yb I.c2 I.S1.endLab ++ I.S1.nds.reverse.dropLast ++
          letterSeg I.Xb I.S1.startLab I.c0) := by simp [List.append_assoc]
  rw [this, ← hL]; simp [List.append_assoc]

theorem c0_eq_or : I.c0 = I.W2.startLab ∨ I.c0 = I.S1.startLab := by
  unfold c0 iX0
  by_cases h : I.inX.idxOf I.W2.startLab ≤ I.inX.idxOf I.S1.startLab
  · right; simp only [max_eq_right h]; exact List.getElem_idxOf _
  · left; simp only [max_eq_left (le_of_not_ge h)]; exact List.getElem_idxOf _

theorem c1_eq_or : I.c1 = I.W1.endLab ∨ I.c1 = I.S2.endLab := by
  unfold c1 iX1
  by_cases h : I.inX.idxOf I.W1.endLab ≤ I.inX.idxOf I.S2.endLab
  · left; simp only [min_eq_left h]; exact List.getElem_idxOf _
  · right; simp only [min_eq_right (le_of_not_ge h)]; exact List.getElem_idxOf _

theorem c2_eq_or : I.c2 = I.W1.startLab ∨ I.c2 = I.S1.endLab := by
  unfold c2 iY1
  by_cases h : I.inY.idxOf I.W1.startLab ≤ I.inY.idxOf I.S1.endLab
  · left; simp only [min_eq_left h]; exact List.getElem_idxOf _
  · right; simp only [min_eq_right (le_of_not_ge h)]; exact List.getElem_idxOf _

theorem c3_eq_or : I.c3 = I.W2.endLab ∨ I.c3 = I.S2.startLab := by
  unfold c3 iY0
  by_cases h : I.inY.idxOf I.W2.endLab ≤ I.inY.idxOf I.S2.startLab
  · right; simp only [max_eq_right h]; exact List.getElem_idxOf _
  · left; simp only [max_eq_left (le_of_not_ge h)]; exact List.getElem_idxOf _

/-- The opening face of the skeleton (`f_open`) is a rotation of `I.ft.reverse`. -/
theorem open_face_eq_ft_reverse :
    ∃ r, ([I.c1] ++ I.sR ++ [I.c3] ++ I.sG2 ++ [I.c0] ++ I.sL.reverse ++ [I.c2] ++ I.sG1.reverse) =
      I.ft.reverse.rotate r := by
  have hc0 : I.c0 ∈ I.Xb := by simp [Xb, I.c0_mem_inX]
  have hc1 : I.c1 ∈ I.Xb := by simp [Xb, I.c1_mem_inX]
  have hc2 : I.c2 ∈ I.Yb := by simp [Yb, I.c2_mem_inY]
  have hc3 : I.c3 ∈ I.Yb := by simp [Yb, I.c3_mem_inY]
  have hW1e : I.W1.endLab ∈ I.Xb := by simp [Xb, I.W1_ends.2]
  have hW1s : I.W1.startLab ∈ I.Yb := by simp [Yb, I.W1_ends.1]
  have hS1s : I.S1.startLab ∈ I.Xb := by simp [Xb, I.S1_ends.1]
  have hS1e : I.S1.endLab ∈ I.Yb := by simp [Yb, I.S1_ends.2]
  have hW2s : I.W2.startLab ∈ I.Xb := by simp [Xb, I.W2_ends.1]
  have hW2e : I.W2.endLab ∈ I.Yb := by simp [Yb, I.W2_ends.2]
  have hS2s : I.S2.startLab ∈ I.Yb := by simp [Yb, I.S2_ends.1]
  have hS2e : I.S2.endLab ∈ I.Xb := by simp [Xb, I.S2_ends.2]
  have hL_rev : [I.c0] ++ I.sL.reverse =
      letterSeg I.Xb I.c0 I.S1.startLab ++ I.S1.nds.dropLast ++
        letterSeg I.Yb I.S1.endLab I.c2 := by
    have h := chord_seg_reverse I.S1 I.Yb_nd I.Xb_nd hc2 hc0 hS1e hS1s
    rw [← I.cons_sL] at h
    have h1 : ([I.c2] ++ I.sL ++ [I.c0]).reverse = [I.c0] ++ I.sL.reverse ++ [I.c2] := by simp
    rw [h1] at h
    exact List.append_cancel_right h
  have hG1_rev : [I.c2] ++ I.sG1.reverse =
      letterSeg I.Yb I.c2 I.W1.startLab ++ I.W1.nds.dropLast ++
        letterSeg I.Xb I.W1.endLab I.c1 := by
    have h := chord_seg_reverse I.W1 I.Xb_nd I.Yb_nd hc1 hc2 hW1e hW1s
    rw [← I.cons_sG1] at h
    have h1 : ([I.c1] ++ I.sG1 ++ [I.c2]).reverse = [I.c2] ++ I.sG1.reverse ++ [I.c1] := by simp
    rw [h1] at h
    exact List.append_cancel_right h
  let fop := [I.c1] ++ I.sR ++ [I.c3] ++ I.sG2 ++ [I.c0] ++ I.sL.reverse ++ [I.c2] ++ I.sG1.reverse
  let target := I.S2.nds.reverse.dropLast ++ letterSeg I.Yb I.S2.startLab I.W2.endLab ++
    I.W2.nds.reverse.dropLast ++ letterSeg I.Xb I.W2.startLab I.S1.startLab ++
    I.S1.nds.dropLast ++ letterSeg I.Yb I.S1.endLab I.W1.startLab ++
    I.W1.nds.dropLast ++ letterSeg I.Xb I.W1.endLab I.S2.endLab
  have hfop_rot : fop.rotate (letterSeg I.Xb I.c1 I.S2.endLab).length = target := by
    have hfop_eq : fop =
        ([I.c1] ++ I.sR) ++ ([I.c3] ++ I.sG2) ++ ([I.c0] ++ I.sL.reverse) ++ ([I.c2] ++ I.sG1.reverse) := by
      simp [fop, List.append_assoc]
    rw [hfop_eq, I.cons_sR, I.cons_sG2, hL_rev, hG1_rev]
    have hre : (letterSeg I.Xb I.c1 I.S2.endLab ++ I.S2.nds.reverse.dropLast ++
          letterSeg I.Yb I.S2.startLab I.c3) ++
        (letterSeg I.Yb I.c3 I.W2.endLab ++ I.W2.nds.reverse.dropLast ++
          letterSeg I.Xb I.W2.startLab I.c0) ++
        (letterSeg I.Xb I.c0 I.S1.startLab ++ I.S1.nds.dropLast ++
          letterSeg I.Yb I.S1.endLab I.c2) ++
        (letterSeg I.Yb I.c2 I.W1.startLab ++ I.W1.nds.dropLast ++
          letterSeg I.Xb I.W1.endLab I.c1) =
        letterSeg I.Xb I.c1 I.S2.endLab ++
          (I.S2.nds.reverse.dropLast ++
            (letterSeg I.Yb I.S2.startLab I.c3 ++ letterSeg I.Yb I.c3 I.W2.endLab) ++
            I.W2.nds.reverse.dropLast ++
            (letterSeg I.Xb I.W2.startLab I.c0 ++ letterSeg I.Xb I.c0 I.S1.startLab) ++
            I.S1.nds.dropLast ++
            (letterSeg I.Yb I.S1.endLab I.c2 ++ letterSeg I.Yb I.c2 I.W1.startLab) ++
            I.W1.nds.dropLast ++
            letterSeg I.Xb I.W1.endLab I.c1) := by
      simp [List.append_assoc]
    rw [hre, List.rotate_append_length_eq,
      letterSeg_via_endpoint I.c3_eq_or.symm, letterSeg_via_endpoint I.c0_eq_or,
      letterSeg_via_endpoint I.c2_eq_or.symm]
    have hre2 : I.S2.nds.reverse.dropLast ++ letterSeg I.Yb I.S2.startLab I.W2.endLab ++
        I.W2.nds.reverse.dropLast ++ letterSeg I.Xb I.W2.startLab I.S1.startLab ++
        I.S1.nds.dropLast ++ letterSeg I.Yb I.S1.endLab I.W1.startLab ++
        I.W1.nds.dropLast ++ letterSeg I.Xb I.W1.endLab I.c1 ++
        letterSeg I.Xb I.c1 I.S2.endLab =
        I.S2.nds.reverse.dropLast ++ letterSeg I.Yb I.S2.startLab I.W2.endLab ++
        I.W2.nds.reverse.dropLast ++ letterSeg I.Xb I.W2.startLab I.S1.startLab ++
        I.S1.nds.dropLast ++ letterSeg I.Yb I.S1.endLab I.W1.startLab ++
        I.W1.nds.dropLast ++ (letterSeg I.Xb I.W1.endLab I.c1 ++ letterSeg I.Xb I.c1 I.S2.endLab) := by
      simp [List.append_assoc]
    rw [hre2, letterSeg_via_endpoint I.c1_eq_or]
  have hft_rev : (I.ft.rotate 1).reverse =
      letterSeg I.Xb I.W1.endLab I.S2.endLab ++ I.S2.nds.reverse.dropLast ++
        letterSeg I.Yb I.S2.startLab I.W2.endLab ++ I.W2.nds.reverse.dropLast ++
        letterSeg I.Xb I.W2.startLab I.S1.startLab ++ I.S1.nds.dropLast ++
        letterSeg I.Yb I.S1.endLab I.W1.startLab ++ I.W1.nds.dropLast := by
    have h1 := chord_seg_reverse I.W1 I.Xb_nd I.Yb_nd hW1e hS1e hW1e hW1s
    have h2 := chord_seg_reverse I.S1 I.Yb_nd I.Xb_nd hS1e hW2s hS1e hS1s
    have h3 := chord_fwd_seg_reverse I.W2 I.Xb_nd I.Yb_nd hW2s hS2s hW2s hW2e
    have h4 := chord_fwd_seg_reverse I.S2 I.Yb_nd I.Xb_nd hS2s hW1e hS2s hS2e
    simp only [letterSeg_self, List.nil_append, List.append_nil] at h1 h2 h3 h4
    have hc_head : ∀ {M : NodeMap} {f : Fin M.F} {Ω : List ℕ} (ch : LetterChord M f Ω),
        [ch.endLab] ++ ch.nds.reverse.dropLast.tail = ch.nds.reverse.dropLast ∧
        [ch.startLab] ++ ch.nds.dropLast.tail = ch.nds.dropLast := fun ch => by
      constructor
      · have hpos : 0 < ch.nds.reverse.dropLast.length := by simp [ch.hlen]; exact ch.hΦ
        rcases List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hpos) with ⟨hd, tl, hhd⟩
        have h0 : ch.nds.reverse.dropLast[0]'hpos = ch.endLab := by
          rw [List.getElem_dropLast, List.getElem_reverse]
          refine (?_ : _ = ch.nds[ch.Φ.length]'(by have := ch.hlen; wr_omega)).trans ch.hlast
          congr 1; have := ch.hlen; wr_omega
        simp only [hhd, List.getElem_cons_zero] at h0; subst h0; rw [hhd]; simp
      · have hpos : 0 < ch.nds.dropLast.length := by simp [ch.hlen]; exact ch.hΦ
        rcases List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hpos) with ⟨hd, tl, hhd⟩
        have h0 : ch.nds.dropLast[0]'hpos = ch.startLab := by
          rw [List.getElem_dropLast]; exact ch.hfirst
        simp only [hhd, List.getElem_cons_zero] at h0; subst h0; rw [hhd]; simp
    have hW1h : [I.W1.endLab] ++ I.W1.nds.reverse.dropLast.tail = I.W1.nds.reverse.dropLast :=
      (hc_head I.W1).1
    have hS1h : [I.S1.endLab] ++ I.S1.nds.reverse.dropLast.tail = I.S1.nds.reverse.dropLast :=
      (hc_head I.S1).1
    have hW2h : [I.W2.startLab] ++ I.W2.nds.dropLast.tail = I.W2.nds.dropLast :=
      (hc_head I.W2).2
    have hS2h : [I.S2.startLab] ++ I.S2.nds.dropLast.tail = I.S2.nds.dropLast :=
      (hc_head I.S2).2
    have hft_hd : [I.W1.endLab] ++ I.ft.tail = I.ft := by
      unfold ft letterCrossFt
      rw [← hW1h]
      simp [List.append_assoc]
    have hft_rot1 : I.ft.rotate 1 = I.ft.tail ++ [I.W1.endLab] := by
      conv_lhs => rw [← hft_hd]
      exact List.rotate_append_length_eq [I.W1.endLab] I.ft.tail
    have hcat : ∀ {P1 P2 Q1 Q2 : List ℕ} {x y : ℕ},
        (P1 ++ [x]).reverse = Q1 ++ [y] →
        ([x] ++ P2).reverse = Q2 ++ [x] →
        (P1 ++ [x] ++ P2).reverse = Q2 ++ Q1 ++ [y] := by
      intro P1 P2 Q1 Q2 x y hA hB
      have hB' : [x] ++ P1.reverse = Q1 ++ [y] := by
        rw [List.reverse_append, List.reverse_singleton] at hA; exact hA
      rw [List.append_assoc P1 [x] P2, List.reverse_append, hB, List.append_assoc Q2 [x] P1.reverse,
        hB', ← List.append_assoc]
    have h34 : (([I.W2.startLab] ++ I.W2.nds.dropLast.tail ++ letterSeg I.Yb I.W2.endLab I.S2.startLab) ++
        ([I.S2.startLab] ++ I.S2.nds.dropLast.tail ++ letterSeg I.Xb I.S2.endLab I.W1.endLab ++ [I.W1.endLab])).reverse =
        (letterSeg I.Xb I.W1.endLab I.S2.endLab ++ I.S2.nds.reverse.dropLast ++
          letterSeg I.Yb I.S2.startLab I.W2.endLab ++ I.W2.nds.reverse.dropLast) ++ [I.W2.startLab] := by
      have h4' : ([I.S2.startLab] ++ (I.S2.nds.dropLast.tail ++ letterSeg I.Xb I.S2.endLab I.W1.endLab ++
          [I.W1.endLab])).reverse =
          (letterSeg I.Xb I.W1.endLab I.S2.endLab ++ I.S2.nds.reverse.dropLast) ++ [I.S2.startLab] := by
        have hre : [I.S2.startLab] ++ (I.S2.nds.dropLast.tail ++ letterSeg I.Xb I.S2.endLab I.W1.endLab ++
            [I.W1.endLab]) = I.S2.nds.dropLast ++ letterSeg I.Xb I.S2.endLab I.W1.endLab ++ [I.W1.endLab] := by
          rw [← hS2h]; simp [List.append_assoc]
        rw [hre]; exact h4
      have := hcat (P1 := [I.W2.startLab] ++ I.W2.nds.dropLast.tail ++ letterSeg I.Yb I.W2.endLab I.S2.startLab)
        (P2 := I.S2.nds.dropLast.tail ++ letterSeg I.Xb I.S2.endLab I.W1.endLab ++ [I.W1.endLab])
        (x := I.S2.startLab) (y := I.W2.startLab)
        (by rw [hW2h]; exact h3) h4'
      simpa [List.append_assoc] using this
    have h234 : (([I.S1.endLab] ++ I.S1.nds.reverse.dropLast.tail ++ letterSeg I.Xb I.S1.startLab I.W2.startLab) ++
        ([I.W2.startLab] ++ I.W2.nds.dropLast.tail ++ letterSeg I.Yb I.W2.endLab I.S2.startLab ++
          ([I.S2.startLab] ++ I.S2.nds.dropLast.tail ++ letterSeg I.Xb I.S2.endLab I.W1.endLab ++ [I.W1.endLab]))).reverse =
        (letterSeg I.Xb I.W1.endLab I.S2.endLab ++ I.S2.nds.reverse.dropLast ++
          letterSeg I.Yb I.S2.startLab I.W2.endLab ++ I.W2.nds.reverse.dropLast ++
          letterSeg I.Xb I.W2.startLab I.S1.startLab ++ I.S1.nds.dropLast) ++ [I.S1.endLab] := by
      have h34' : ([I.W2.startLab] ++ (I.W2.nds.dropLast.tail ++ letterSeg I.Yb I.W2.endLab I.S2.startLab ++
          ([I.S2.startLab] ++ I.S2.nds.dropLast.tail ++ letterSeg I.Xb I.S2.endLab I.W1.endLab ++ [I.W1.endLab]))).reverse =
          (letterSeg I.Xb I.W1.endLab I.S2.endLab ++ I.S2.nds.reverse.dropLast ++
            letterSeg I.Yb I.S2.startLab I.W2.endLab ++ I.W2.nds.reverse.dropLast) ++ [I.W2.startLab] := by
        simpa [List.append_assoc] using h34
      have := hcat (P1 := [I.S1.endLab] ++ I.S1.nds.reverse.dropLast.tail ++ letterSeg I.Xb I.S1.startLab I.W2.startLab)
        (P2 := I.W2.nds.dropLast.tail ++ letterSeg I.Yb I.W2.endLab I.S2.startLab ++
          ([I.S2.startLab] ++ I.S2.nds.dropLast.tail ++ letterSeg I.Xb I.S2.endLab I.W1.endLab ++ [I.W1.endLab]))
        (x := I.W2.startLab) (y := I.S1.endLab)
        (by rw [hS1h]; exact h2) h34'
      simpa [List.append_assoc] using this
    have h234' : ([I.S1.endLab] ++ (I.S1.nds.reverse.dropLast.tail ++ letterSeg I.Xb I.S1.startLab I.W2.startLab ++
        ([I.W2.startLab] ++ I.W2.nds.dropLast.tail ++ letterSeg I.Yb I.W2.endLab I.S2.startLab ++
          ([I.S2.startLab] ++ I.S2.nds.dropLast.tail ++ letterSeg I.Xb I.S2.endLab I.W1.endLab ++ [I.W1.endLab])))).reverse =
        (letterSeg I.Xb I.W1.endLab I.S2.endLab ++ I.S2.nds.reverse.dropLast ++
          letterSeg I.Yb I.S2.startLab I.W2.endLab ++ I.W2.nds.reverse.dropLast ++
          letterSeg I.Xb I.W2.startLab I.S1.startLab ++ I.S1.nds.dropLast) ++ [I.S1.endLab] := by
      simpa [List.append_assoc] using h234
    have h1234 := hcat (P1 := I.W1.nds.reverse.dropLast ++ letterSeg I.Yb I.W1.startLab I.S1.endLab)
      (P2 := I.S1.nds.reverse.dropLast.tail ++ letterSeg I.Xb I.S1.startLab I.W2.startLab ++
        ([I.W2.startLab] ++ I.W2.nds.dropLast.tail ++ letterSeg I.Yb I.W2.endLab I.S2.startLab ++
          ([I.S2.startLab] ++ I.S2.nds.dropLast.tail ++ letterSeg I.Xb I.S2.endLab I.W1.endLab ++ [I.W1.endLab])))
      (x := I.S1.endLab) (y := I.W1.endLab)
      h1 h234'
    have hbig : ([I.W1.endLab] ++ I.ft.rotate 1).reverse =
        (letterSeg I.Xb I.W1.endLab I.S2.endLab ++ I.S2.nds.reverse.dropLast ++
          letterSeg I.Yb I.S2.startLab I.W2.endLab ++ I.W2.nds.reverse.dropLast ++
          letterSeg I.Xb I.W2.startLab I.S1.startLab ++ I.S1.nds.dropLast ++
          letterSeg I.Yb I.S1.endLab I.W1.startLab ++ I.W1.nds.dropLast) ++ [I.W1.endLab] := by
      rw [hft_rot1, ← List.append_assoc, hft_hd]
      have hre : I.ft ++ [I.W1.endLab] =
          (I.W1.nds.reverse.dropLast ++ letterSeg I.Yb I.W1.startLab I.S1.endLab) ++
          [I.S1.endLab] ++
          (I.S1.nds.reverse.dropLast.tail ++ letterSeg I.Xb I.S1.startLab I.W2.startLab ++
            ([I.W2.startLab] ++ I.W2.nds.dropLast.tail ++ letterSeg I.Yb I.W2.endLab I.S2.startLab ++
              ([I.S2.startLab] ++ I.S2.nds.dropLast.tail ++ letterSeg I.Xb I.S2.endLab I.W1.endLab ++ [I.W1.endLab]))) := by
        unfold ft letterCrossFt
        rw [← hS1h, ← hW2h, ← hS2h]
        simp [List.append_assoc]
      rw [hre]
      simpa [List.append_assoc] using h1234
    rw [List.reverse_append, List.reverse_singleton] at hbig
    exact List.append_cancel_right hbig
  have hrev_rot : (I.ft.rotate 1).reverse = I.ft.reverse.rotate (I.ft.length - 1) := by
    have hpos : 0 < I.ft.length := by
      unfold ft letterCrossFt
      simp only [List.length_append, List.length_dropLast, List.length_reverse, I.W1.hlen]
      have := I.W1.hΦ; wr_omega
    rcases List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hpos) with ⟨hd, tl, heq⟩
    rw [heq]; simp only [List.length_cons, Nat.add_sub_cancel]
    rw [show (hd :: tl).rotate 1 = tl ++ [hd] from List.rotate_append_length_eq [hd] tl,
      List.reverse_append, List.reverse_singleton, List.reverse_cons]
    have hlen_tl : tl.reverse.length = tl.length := List.length_reverse
    rw [← hlen_tl, List.rotate_append_length_eq]
  have htarget_eq : (I.ft.rotate 1).reverse.rotate (letterSeg I.Xb I.W1.endLab I.S2.endLab).length =
      target := by
    rw [hft_rev]
    have hre : letterSeg I.Xb I.W1.endLab I.S2.endLab ++ I.S2.nds.reverse.dropLast ++
          letterSeg I.Yb I.S2.startLab I.W2.endLab ++ I.W2.nds.reverse.dropLast ++
          letterSeg I.Xb I.W2.startLab I.S1.startLab ++ I.S1.nds.dropLast ++
          letterSeg I.Yb I.S1.endLab I.W1.startLab ++ I.W1.nds.dropLast =
        letterSeg I.Xb I.W1.endLab I.S2.endLab ++
          (I.S2.nds.reverse.dropLast ++ letterSeg I.Yb I.S2.startLab I.W2.endLab ++
            I.W2.nds.reverse.dropLast ++ letterSeg I.Xb I.W2.startLab I.S1.startLab ++
            I.S1.nds.dropLast ++ letterSeg I.Yb I.S1.endLab I.W1.startLab ++
            I.W1.nds.dropLast) := by
      simp [List.append_assoc]
    rw [hre, List.rotate_append_length_eq]
  let k1 := (letterSeg I.Xb I.c1 I.S2.endLab).length
  let k2 := (I.ft.length - 1) + (letterSeg I.Xb I.W1.endLab I.S2.endLab).length
  have hk1_le : k1 ≤ fop.length := by
    have h1 := congrArg List.length I.cons_sR
    simp only [List.length_append, List.length_singleton] at h1
    simp only [k1, fop, List.length_append, List.length_singleton]; wr_omega
  refine ⟨k2 + (fop.length - k1), ?_⟩
  rw [← List.rotate_rotate]
  have h2 : I.ft.reverse.rotate k2 = target := by
    dsimp only [k2]
    rw [← List.rotate_rotate, ← hrev_rot, htarget_eq]
  rw [h2, ← hfop_rot, List.rotate_rotate]
  rw [show k1 + (fop.length - k1) = fop.length by wr_omega, List.rotate_length]

/-! ## Distinctness of the skeleton labels (`skel_nodup`) -/

/-- Every element of `I.farA.ν` is a node of `I.Ma.M`. -/
theorem mem_farA_ν_isNode {v : ℕ} (hv : v ∈ I.farA.ν) : I.Ma.M.IsNode v := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
  exact ⟨I.farA.C[k]'(I.farA.len_eq.symm ▸ hk), I.farA.lab_C ⟨k, I.farA.len_eq.symm ▸ hk⟩⟩

/-- Every element of `I.farR.ν` is a node of `I.Mr.M`. -/
theorem mem_farR_ν_isNode {v : ℕ} (hv : v ∈ I.farR.ν) : I.Mr.M.IsNode v := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
  exact ⟨I.farR.C[k]'(I.farR.len_eq.symm ▸ hk), I.farR.lab_C ⟨k, I.farR.len_eq.symm ▸ hk⟩⟩

/-- If `v ∈ I.farA.ν` lies in `Xb ++ Yb`, then it lies on `[W2.startLab .. W1.endLab]` in `inX`
or on `[W2.endLab .. W1.startLab]` in `inY`. -/
theorem mem_farA_ν_banks {v : ℕ} (hv : v ∈ I.farA.ν) (hb : v ∈ I.Xb ++ I.Yb) :
    (v ∈ I.inX ∧ I.inX.idxOf I.W2.startLab ≤ I.inX.idxOf v ∧
      I.inX.idxOf v ≤ I.inX.idxOf I.W1.endLab) ∨
    (v ∈ I.inY ∧ I.inY.idxOf I.W2.endLab ≤ I.inY.idxOf v ∧
      I.inY.idxOf v ≤ I.inY.idxOf I.W1.startLab) := by
  have hb_Ωa : v ∈ I.Ωa := by
    rw [← List.mem_rotate (n := I.shift), I.Ωa_eq]
    simp only [Xb, Yb, List.mem_append, List.mem_singleton, List.mem_reverse] at hb ⊢
    tauto
  rw [I.farA_ν_eq] at hv
  simp only [List.mem_append] at hv
  rcases hv with ((h | h) | h) | h
  · rw [Xb, letterSeg_pad I.Xb_nd I.W2_ends.1 I.W1_ends.2,
      mem_letterSeg_iff I.Ωr_sub_inX_nd I.W2_ends.1 I.W1_ends.2] at h
    rcases h.2 with ⟨_, h1, h2⟩ | ⟨hgt, _⟩
    · exact Or.inl ⟨h.1, h1, le_of_lt h2⟩
    · have := I.order_X; wr_omega
  · obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mp (List.dropLast_subset _ h))
    by_cases hk0 : k = 0
    · subst hk0; rw [I.W1.hfirst] at hkeq; change I.W1.startLab = v at hkeq; subst hkeq
      exact Or.inr ⟨I.W1_ends.1, by have := I.order_Y; wr_omega, le_rfl⟩
    by_cases hkl : k = I.W1.Φ.length
    · subst hkl; rw [I.W1.hlast] at hkeq; change I.W1.endLab = v at hkeq; subst hkeq
      exact Or.inl ⟨I.W1_ends.2, by have := I.order_X; wr_omega, le_rfl⟩
    · exact absurd (hkeq.symm ▸ hb_Ωa) (I.W1.hinner k (by wr_omega) (by have := I.W1.hlen; wr_omega))
  · rw [Yb, letterSeg_pad I.Yb_nd I.W1_ends.1 I.W2_ends.2,
      mem_letterSeg_iff I.Ωr_sub_inY_nd I.W1_ends.1 I.W2_ends.2] at h
    rcases h.2 with ⟨hle, _⟩ | ⟨_, h1, h2⟩
    · have := I.order_Y; wr_omega
    · exact Or.inr ⟨h.1, le_of_lt h1, h2⟩
  · obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mp (List.dropLast_subset _ h))
    by_cases hk0 : k = 0
    · subst hk0; rw [I.W2.hfirst] at hkeq; change I.W2.startLab = v at hkeq; subst hkeq
      exact Or.inl ⟨I.W2_ends.1, le_rfl, by have := I.order_X; wr_omega⟩
    by_cases hkl : k = I.W2.Φ.length
    · subst hkl; rw [I.W2.hlast] at hkeq; change I.W2.endLab = v at hkeq; subst hkeq
      exact Or.inr ⟨I.W2_ends.2, le_rfl, by have := I.order_Y; wr_omega⟩
    · exact absurd (hkeq.symm ▸ hb_Ωa) (I.W2.hinner k (by wr_omega) (by have := I.W2.hlen; wr_omega))

/-- Symmetric boundary range for `I.farR.ν`. -/
theorem mem_farR_ν_banks {v : ℕ} (hv : v ∈ I.farR.ν) (hb : v ∈ I.Xb ++ I.Yb) :
    (v ∈ I.inX ∧ I.inX.idxOf I.S1.startLab ≤ I.inX.idxOf v ∧
      I.inX.idxOf v ≤ I.inX.idxOf I.S2.endLab) ∨
    (v ∈ I.inY ∧ I.inY.idxOf I.S2.startLab ≤ I.inY.idxOf v ∧
      I.inY.idxOf v ≤ I.inY.idxOf I.S1.endLab) := by
  have hb_Ωr : v ∈ I.Ωr := by
    rw [I.Ωr_eq]
    simp only [Xb, Yb, List.mem_append, List.mem_singleton] at hb ⊢
    tauto
  rw [I.farR_ν_eq] at hv
  simp only [List.mem_append] at hv
  rcases hv with ((h | h) | h) | h
  · rw [Xb, letterSeg_pad I.Xb_nd I.S1_ends.1 I.S2_ends.2,
      mem_letterSeg_iff I.Ωr_sub_inX_nd I.S1_ends.1 I.S2_ends.2] at h
    rcases h.2 with ⟨_, h1, h2⟩ | ⟨hgt, _⟩
    · exact Or.inl ⟨h.1, h1, le_of_lt h2⟩
    · have := I.order_X; wr_omega
  · obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mp (List.dropLast_subset _ h))
    by_cases hk0 : k = 0
    · subst hk0; rw [I.S2.hfirst] at hkeq; change I.S2.startLab = v at hkeq; subst hkeq
      exact Or.inr ⟨I.S2_ends.1, le_rfl, by have := I.order_Y; wr_omega⟩
    by_cases hkl : k = I.S2.Φ.length
    · subst hkl; rw [I.S2.hlast] at hkeq; change I.S2.endLab = v at hkeq; subst hkeq
      exact Or.inl ⟨I.S2_ends.2, by have := I.order_X; wr_omega, le_rfl⟩
    · exact absurd (hkeq.symm ▸ hb_Ωr) (I.S2.hinner k (by wr_omega) (by have := I.S2.hlen; wr_omega))
  · rw [Yb, letterSeg_pad I.Yb_nd I.S2_ends.1 I.S1_ends.2,
      mem_letterSeg_iff I.Ωr_sub_inY_nd I.S2_ends.1 I.S1_ends.2] at h
    rcases h.2 with ⟨_, h1, h2⟩ | ⟨hgt, _⟩
    · exact Or.inr ⟨h.1, h1, le_of_lt h2⟩
    · have := I.order_Y; wr_omega
  · obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mp (List.dropLast_subset _ h))
    by_cases hk0 : k = 0
    · subst hk0; rw [I.S1.hfirst] at hkeq; change I.S1.startLab = v at hkeq; subst hkeq
      exact Or.inl ⟨I.S1_ends.1, le_rfl, by have := I.order_X; wr_omega⟩
    by_cases hkl : k = I.S1.Φ.length
    · subst hkl; rw [I.S1.hlast] at hkeq; change I.S1.endLab = v at hkeq; subst hkeq
      exact Or.inr ⟨I.S1_ends.2, by have := I.order_Y; wr_omega, le_rfl⟩
    · exact absurd (hkeq.symm ▸ hb_Ωr) (I.S1.hinner k (by wr_omega) (by have := I.S1.hlen; wr_omega))

/-- The combined label list of `crosscapBandSkeleton_full` has no duplicates. -/
theorem skel_nodup :
    ([I.c0, I.c1, I.c2, I.c3] ++ I.sX ++ I.sG1 ++ I.sY ++ I.sG2 ++ I.sR ++ I.sL).Nodup := by
  have houter_nd : ([I.c0] ++ I.sX ++ [I.c1] ++ I.sG1 ++ [I.c2] ++ I.sY ++ [I.c3] ++ I.sG2).Nodup := by
    rw [← I.farA_ν_rotate]; exact List.nodup_rotate.mpr I.farA.ν_nodup
  have hrect_nd : ([I.c0] ++ I.sX ++ [I.c1] ++ I.sR ++ [I.c3] ++ I.sY.reverse ++ [I.c2] ++ I.sL).Nodup := by
    rw [← I.farR_ν_rotate]; exact List.nodup_rotate.mpr I.farR.ν_nodup
  have hperm : ([I.c0, I.c1, I.c2, I.c3] ++ I.sX ++ I.sG1 ++ I.sY ++ I.sG2).Perm
      ([I.c0] ++ I.sX ++ [I.c1] ++ I.sG1 ++ [I.c2] ++ I.sY ++ [I.c3] ++ I.sG2) := by
    simp only [List.cons_append, List.nil_append, List.append_assoc]
    refine List.Perm.cons I.c0 ?_
    have h1 : (I.c1 :: I.c2 :: I.c3 :: (I.sX ++ (I.sG1 ++ (I.sY ++ I.sG2)))).Perm
        (I.sX ++ (I.c1 :: I.c2 :: I.c3 :: (I.sG1 ++ (I.sY ++ I.sG2)))) := by
      simpa [List.append_assoc] using
        (List.perm_append_comm (l₁ := [I.c1, I.c2, I.c3]) (l₂ := I.sX)).append_right
          (I.sG1 ++ (I.sY ++ I.sG2))
    refine h1.trans (List.Perm.append_left I.sX (List.Perm.cons I.c1 ?_))
    have h2 : (I.c2 :: I.c3 :: (I.sG1 ++ (I.sY ++ I.sG2))).Perm
        (I.sG1 ++ (I.c2 :: I.c3 :: (I.sY ++ I.sG2))) := by
      simpa [List.append_assoc] using
        (List.perm_append_comm (l₁ := [I.c2, I.c3]) (l₂ := I.sG1)).append_right (I.sY ++ I.sG2)
    refine h2.trans (List.Perm.append_left I.sG1 (List.Perm.cons I.c2 ?_))
    simpa [List.append_assoc] using (List.perm_append_comm (l₁ := [I.c3]) (l₂ := I.sY)).append_right I.sG2
  have hleft_nd : ([I.c0, I.c1, I.c2, I.c3] ++ I.sX ++ I.sG1 ++ I.sY ++ I.sG2).Nodup :=
    hperm.nodup_iff.mpr houter_nd
  have hRL_nd : (I.sR ++ I.sL).Nodup := by
    have hsub1 : I.sR.Sublist ([I.c0] ++ I.sX ++ [I.c1] ++ I.sR) := List.sublist_append_right _ _
    have hsub2 : I.sL.Sublist ([I.c3] ++ I.sY.reverse ++ [I.c2] ++ I.sL) := List.sublist_append_right _ _
    exact (hsub1.append hsub2).nodup (by simpa [List.append_assoc] using hrect_nd)
  rw [show [I.c0, I.c1, I.c2, I.c3] ++ I.sX ++ I.sG1 ++ I.sY ++ I.sG2 ++ I.sR ++ I.sL =
      ([I.c0, I.c1, I.c2, I.c3] ++ I.sX ++ I.sG1 ++ I.sY ++ I.sG2) ++ (I.sR ++ I.sL) by
        simp [List.append_assoc], List.nodup_append]
  refine ⟨hleft_nd, hRL_nd, fun v hvL w hvR hvw => ?_⟩
  subst hvw
  have hvA : v ∈ I.farA.ν := by
    rw [← List.mem_rotate (n := (letterSeg I.Xb I.W2.startLab I.c0).length), I.farA_ν_rotate]
    exact hperm.subset hvL
  have hvR' : v ∈ I.farR.ν := by
    rw [← List.mem_rotate (n := (letterSeg I.Xb I.S1.startLab I.c0).length), I.farR_ν_rotate]
    rcases List.mem_append.mp hvR with h | h <;> simp [h]
  have hvb : v ∈ I.Xb ++ I.Yb := by
    have hsh := I.shared v (Or.inl (I.mem_farA_ν_isNode hvA)) (Or.inl (I.mem_farR_ν_isNode hvR'))
    simpa [Xb, Yb, List.append_assoc] using hsh
  have hA := I.mem_farA_ν_banks hvA hvb
  have hR := I.mem_farR_ν_banks hvR' hvb
  have hv_in_common : v ∈ ([I.c0] ++ I.sX ++ [I.c1]) ∨ v ∈ ([I.c3] ++ I.sY.reverse ++ [I.c2]) := by
    rcases hA with ⟨hx, hx1, hx2⟩ | ⟨hy, hy1, hy2⟩ <;> rcases hR with ⟨hx', hx1', hx2'⟩ | ⟨hy', hy1', hy2'⟩
    · left
      have hlo : I.iX0 ≤ I.inX.idxOf v := by unfold iX0; wr_omega
      have hhi : I.inX.idxOf v ≤ I.iX1 := by unfold iX1; wr_omega
      rcases eq_or_lt_of_le hhi with heq | hlt
      · have hvc1 : v = I.c1 := by
          unfold c1
          exact (List.getElem_idxOf (List.idxOf_lt_length_of_mem hx)).symm.trans (by congr 1)
        simp [hvc1]
      · refine List.mem_append_left _ ?_
        rw [I.cons_sX, Xb, letterSeg_pad I.Xb_nd I.c0_mem_inX I.c1_mem_inX,
          mem_letterSeg_iff I.Ωr_sub_inX_nd I.c0_mem_inX I.c1_mem_inX]
        exact ⟨hx, Or.inl ⟨by rw [I.idxOf_c0, I.idxOf_c1]; exact le_of_lt I.order_X,
          by rw [I.idxOf_c0]; exact hlo, by rw [I.idxOf_c1]; exact hlt⟩⟩
    · exact absurd hy' (I.inX_disj_inY hx)
    · exact absurd hy (I.inX_disj_inY hx')
    · right
      have hlo : I.iY0 ≤ I.inY.idxOf v := by unfold iY0; wr_omega
      have hhi : I.inY.idxOf v ≤ I.iY1 := by unfold iY1; wr_omega
      rcases eq_or_lt_of_le hhi with heq | hlt
      · have hvc2 : v = I.c2 := by
          unfold c2
          exact (List.getElem_idxOf (List.idxOf_lt_length_of_mem hy)).symm.trans (by congr 1)
        simp [hvc2]
      · refine List.mem_append_left _ ?_
        rw [I.cons_sY_rev, Yb, letterSeg_pad I.Yb_nd I.c3_mem_inY I.c2_mem_inY,
          mem_letterSeg_iff I.Ωr_sub_inY_nd I.c3_mem_inY I.c2_mem_inY]
        exact ⟨hy, Or.inl ⟨by rw [I.idxOf_c3, I.idxOf_c2]; exact le_of_lt I.order_Y,
          by rw [I.idxOf_c3]; exact hlo, by rw [I.idxOf_c2]; exact hlt⟩⟩
  have hrect_perm : (([I.c0] ++ I.sX ++ [I.c1]) ++ ([I.c3] ++ I.sY.reverse ++ [I.c2]) ++ (I.sR ++ I.sL)).Perm
      ([I.c0] ++ I.sX ++ [I.c1] ++ I.sR ++ [I.c3] ++ I.sY.reverse ++ [I.c2] ++ I.sL) := by
    have h1 := List.perm_append_comm (l₁ := [I.c3] ++ I.sY.reverse ++ [I.c2]) (l₂ := I.sR)
    have h2 := (h1.append_left ([I.c0] ++ I.sX ++ [I.c1])).append_right I.sL
    simpa [List.append_assoc] using h2
  have hnd_split := hrect_perm.nodup_iff.mpr hrect_nd
  exact (List.nodup_append.mp hnd_split).2.2 v
    (List.mem_append.mpr hv_in_common) v hvR rfl

end LetterCrossHostInput

end

end MinorDecomp
