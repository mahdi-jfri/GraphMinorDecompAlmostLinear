module

public import MinorDecomp.Nest.LetterHandleHostGeom
import MinorDecomp.Nest.LetterCrossHostSkel
import MinorDecomp.Wram.FastArithHook

/-!
# Skeleton face matching and label distinctness for the handle host (Lemma 10.7)

Continuing from `LetterHandleHostGeom`, this file proves:
* `farA_ν_rotate`, `farRA_ν_rotate`, `farRB_ν_rotate`: rotations of the three far-cycle label
  lists match `f_outer`, `f_rect₁`, and `f_rect₂` of `handleBandSkeleton_full`;
* `open_face_eq_ft_reverse`: `f_open` of `handleBandSkeleton_full` is a rotation of `ft.reverse`;
* `mem_farA_ν_in_Ωa`, `mem_farRA_ν_in_ΩA`, `mem_farRB_ν_in_ΩB`: boundary-interval bounds;
* `skel_nodup`: the combined 20-part label list of `handleBandSkeleton_full` has no duplicates.
-/

namespace MinorDecomp.HandleHost

@[expose] public section

variable {S : Society} {n : ℕ} {Z : Finset ℕ} {Vout Eout : Set ℕ} {sph : BandSphere S.graph n}
  (I : LetterHandleHostInput S Z Vout Eout sph)

theorem c0_eq_or : c0 I = I.W4.startLab ∨ c0 I = I.SA1.startLab :=
  letterSkel_getElem_max_eq_or I.W4_ends.1 I.SA1_ends.1 (iXA0_lt I)
theorem c1_eq_or : c1 I = I.W1.endLab ∨ c1 I = I.SA2.endLab :=
  letterSkel_getElem_min_eq_or I.W1_ends.2 I.SA2_ends.2 (iXA1_lt I)
theorem c2_eq_or : c2 I = I.W1.startLab ∨ c2 I = I.SB1.startLab :=
  letterSkel_getElem_max_eq_or I.W1_ends.1 I.SB1_ends.1 (iXB0_lt I)
theorem c3_eq_or : c3 I = I.W2.endLab ∨ c3 I = I.SB2.endLab :=
  letterSkel_getElem_min_eq_or I.W2_ends.2 I.SB2_ends.2 (iXB1_lt I)
theorem c4_eq_or : c4 I = I.W2.startLab ∨ c4 I = I.SA2.startLab :=
  letterSkel_getElem_max_eq_or I.W2_ends.1 I.SA2_ends.1 (iYA0_lt I)
theorem c5_eq_or : c5 I = I.W3.endLab ∨ c5 I = I.SA1.endLab :=
  letterSkel_getElem_min_eq_or I.W3_ends.2 I.SA1_ends.2 (iYA1_lt I)
theorem c6_eq_or : c6 I = I.W3.startLab ∨ c6 I = I.SB2.startLab :=
  letterSkel_getElem_max_eq_or I.W3_ends.1 I.SB2_ends.1 (iYB0_lt I)
theorem c7_eq_or : c7 I = I.W4.endLab ∨ c7 I = I.SB1.endLab :=
  letterSkel_getElem_min_eq_or I.W4_ends.2 I.SB1_ends.2 (iYB1_lt I)

/-! ## Matching `f_outer`, `f_rect₁`, and `f_rect₂` -/

theorem farA_ν_rotate :
    (farA I).ν.rotate (letterSeg (XbA I) I.W4.startLab (c0 I)).length =
      [c0 I] ++ sX1 I ++ [c1 I] ++ sG1 I ++ [c2 I] ++ sX2 I ++ [c3 I] ++ sG2 I ++
      [c4 I] ++ sY1 I ++ [c5 I] ++ sG3 I ++ [c6 I] ++ sY2 I ++ [c7 I] ++ sG4 I := by
  have hXA : letterSeg (XbA I) I.W4.startLab I.W1.endLab =
      letterSeg (XbA I) I.W4.startLab (c0 I) ++ letterSeg (XbA I) (c0 I) (c1 I) ++ letterSeg (XbA I) (c1 I) I.W1.endLab :=
    letterSkel_bank_seg_split3 (XbA_nd I) I.W4_ends.1 (c0_mem I) (c1_mem I) I.W1_ends.2
      (by rw [idxOf_c0]; exact le_max_left _ _) (by rw [idxOf_c0, idxOf_c1]; exact le_of_lt I.order_XA)
      (by rw [idxOf_c1]; exact min_le_left _ _)
  have hXB : letterSeg (XbB I) I.W1.startLab I.W2.endLab =
      letterSeg (XbB I) I.W1.startLab (c2 I) ++ letterSeg (XbB I) (c2 I) (c3 I) ++ letterSeg (XbB I) (c3 I) I.W2.endLab :=
    letterSkel_bank_seg_split3 (XbB_nd I) I.W1_ends.1 (c2_mem I) (c3_mem I) I.W2_ends.2
      (by rw [idxOf_c2]; exact le_max_left _ _) (by rw [idxOf_c2, idxOf_c3]; exact le_of_lt I.order_XB)
      (by rw [idxOf_c3]; exact min_le_left _ _)
  have hYA : letterSeg (YbA I) I.W2.startLab I.W3.endLab =
      letterSeg (YbA I) I.W2.startLab (c4 I) ++ letterSeg (YbA I) (c4 I) (c5 I) ++ letterSeg (YbA I) (c5 I) I.W3.endLab :=
    letterSkel_bank_seg_split3 (YbA_nd I) I.W2_ends.1 (c4_mem I) (c5_mem I) I.W3_ends.2
      (by rw [idxOf_c4]; exact le_max_left _ _) (by rw [idxOf_c4, idxOf_c5]; exact le_of_lt I.order_YA)
      (by rw [idxOf_c5]; exact min_le_left _ _)
  have hYB : letterSeg (YbB I) I.W3.startLab I.W4.endLab =
      letterSeg (YbB I) I.W3.startLab (c6 I) ++ letterSeg (YbB I) (c6 I) (c7 I) ++ letterSeg (YbB I) (c7 I) I.W4.endLab :=
    letterSkel_bank_seg_split3 (YbB_nd I) I.W3_ends.1 (c6_mem I) (c7_mem I) I.W4_ends.2
      (by rw [idxOf_c6]; exact le_max_left _ _) (by rw [idxOf_c6, idxOf_c7]; exact le_of_lt I.order_YB)
      (by rw [idxOf_c7]; exact min_le_left _ _)
  rw [farA_ν_eq I, hXA, hXB, hYA, hYB]
  have hre : letterSeg (XbA I) I.W4.startLab (c0 I) ++ letterSeg (XbA I) (c0 I) (c1 I) ++
      letterSeg (XbA I) (c1 I) I.W1.endLab ++ I.W1.nds.reverse.dropLast ++
      (letterSeg (XbB I) I.W1.startLab (c2 I) ++ letterSeg (XbB I) (c2 I) (c3 I) ++
        letterSeg (XbB I) (c3 I) I.W2.endLab) ++ I.W2.nds.reverse.dropLast ++
      (letterSeg (YbA I) I.W2.startLab (c4 I) ++ letterSeg (YbA I) (c4 I) (c5 I) ++
        letterSeg (YbA I) (c5 I) I.W3.endLab) ++ I.W3.nds.reverse.dropLast ++
      (letterSeg (YbB I) I.W3.startLab (c6 I) ++ letterSeg (YbB I) (c6 I) (c7 I) ++
        letterSeg (YbB I) (c7 I) I.W4.endLab) ++ I.W4.nds.reverse.dropLast =
    letterSeg (XbA I) I.W4.startLab (c0 I) ++
      (letterSeg (XbA I) (c0 I) (c1 I) ++
       (letterSeg (XbA I) (c1 I) I.W1.endLab ++ I.W1.nds.reverse.dropLast ++ letterSeg (XbB I) I.W1.startLab (c2 I)) ++
       letterSeg (XbB I) (c2 I) (c3 I) ++
       (letterSeg (XbB I) (c3 I) I.W2.endLab ++ I.W2.nds.reverse.dropLast ++ letterSeg (YbA I) I.W2.startLab (c4 I)) ++
       letterSeg (YbA I) (c4 I) (c5 I) ++
       (letterSeg (YbA I) (c5 I) I.W3.endLab ++ I.W3.nds.reverse.dropLast ++ letterSeg (YbB I) I.W3.startLab (c6 I)) ++
       letterSeg (YbB I) (c6 I) (c7 I) ++
       (letterSeg (YbB I) (c7 I) I.W4.endLab ++ I.W4.nds.reverse.dropLast)) := by simp [List.append_assoc]
  rw [hre, List.rotate_append_length_eq, ← cons_sX1, ← cons_sX2, ← cons_sY1, ← cons_sY2,
    ← cons_sG1, ← cons_sG2, ← cons_sG3]
  have hG4 := cons_sG4 I
  have htail : [c0 I] ++ sX1 I ++ ([c1 I] ++ sG1 I) ++ ([c2 I] ++ sX2 I) ++ ([c3 I] ++ sG2 I) ++
      ([c4 I] ++ sY1 I) ++ ([c5 I] ++ sG3 I) ++ ([c6 I] ++ sY2 I) ++
      (letterSeg (YbB I) (c7 I) I.W4.endLab ++ I.W4.nds.reverse.dropLast) ++
      letterSeg (XbA I) I.W4.startLab (c0 I) =
      [c0 I] ++ sX1 I ++ [c1 I] ++ sG1 I ++ [c2 I] ++ sX2 I ++ [c3 I] ++ sG2 I ++
      [c4 I] ++ sY1 I ++ [c5 I] ++ sG3 I ++ [c6 I] ++ sY2 I ++
      (letterSeg (YbB I) (c7 I) I.W4.endLab ++ I.W4.nds.reverse.dropLast ++
        letterSeg (XbA I) I.W4.startLab (c0 I)) := by simp [List.append_assoc]
  rw [htail, ← hG4]; simp [List.append_assoc]

theorem farRA_ν_rotate :
    (farRA I).ν.rotate (letterSeg (XbA I) I.SA1.startLab (c0 I)).length =
      [c0 I] ++ sX1 I ++ [c1 I] ++ sR1 I ++ [c4 I] ++ sY1 I ++ [c5 I] ++ sL1 I := by
  have hX : letterSeg (XbA I) I.SA1.startLab I.SA2.endLab =
      letterSeg (XbA I) I.SA1.startLab (c0 I) ++ letterSeg (XbA I) (c0 I) (c1 I) ++ letterSeg (XbA I) (c1 I) I.SA2.endLab :=
    letterSkel_bank_seg_split3 (XbA_nd I) I.SA1_ends.1 (c0_mem I) (c1_mem I) I.SA2_ends.2
      (by rw [idxOf_c0]; exact le_max_right _ _) (by rw [idxOf_c0, idxOf_c1]; exact le_of_lt I.order_XA)
      (by rw [idxOf_c1]; exact min_le_right _ _)
  have hY : letterSeg (YbA I) I.SA2.startLab I.SA1.endLab =
      letterSeg (YbA I) I.SA2.startLab (c4 I) ++ letterSeg (YbA I) (c4 I) (c5 I) ++ letterSeg (YbA I) (c5 I) I.SA1.endLab :=
    letterSkel_bank_seg_split3 (YbA_nd I) I.SA2_ends.1 (c4_mem I) (c5_mem I) I.SA1_ends.2
      (by rw [idxOf_c4]; exact le_max_right _ _) (by rw [idxOf_c4, idxOf_c5]; exact le_of_lt I.order_YA)
      (by rw [idxOf_c5]; exact min_le_right _ _)
  rw [farRA_ν_eq I, hX, hY, letterSkel_rotate_two, ← cons_sX1, ← cons_sY1, ← cons_sR1, ← cons_sL1]
  simp [List.append_assoc]

theorem farRB_ν_rotate :
    (farRB I).ν.rotate (letterSeg (XbB I) I.SB1.startLab (c2 I)).length =
      [c2 I] ++ sX2 I ++ [c3 I] ++ sR2 I ++ [c6 I] ++ sY2 I ++ [c7 I] ++ sL2 I := by
  have hX : letterSeg (XbB I) I.SB1.startLab I.SB2.endLab =
      letterSeg (XbB I) I.SB1.startLab (c2 I) ++ letterSeg (XbB I) (c2 I) (c3 I) ++ letterSeg (XbB I) (c3 I) I.SB2.endLab :=
    letterSkel_bank_seg_split3 (XbB_nd I) I.SB1_ends.1 (c2_mem I) (c3_mem I) I.SB2_ends.2
      (by rw [idxOf_c2]; exact le_max_right _ _) (by rw [idxOf_c2, idxOf_c3]; exact le_of_lt I.order_XB)
      (by rw [idxOf_c3]; exact min_le_right _ _)
  have hY : letterSeg (YbB I) I.SB2.startLab I.SB1.endLab =
      letterSeg (YbB I) I.SB2.startLab (c6 I) ++ letterSeg (YbB I) (c6 I) (c7 I) ++ letterSeg (YbB I) (c7 I) I.SB1.endLab :=
    letterSkel_bank_seg_split3 (YbB_nd I) I.SB2_ends.1 (c6_mem I) (c7_mem I) I.SB1_ends.2
      (by rw [idxOf_c6]; exact le_max_right _ _) (by rw [idxOf_c6, idxOf_c7]; exact le_of_lt I.order_YB)
      (by rw [idxOf_c7]; exact min_le_right _ _)
  rw [farRB_ν_eq I, hX, hY, letterSkel_rotate_two, ← cons_sX2, ← cons_sY2, ← cons_sR2, ← cons_sL2]
  simp [List.append_assoc]

/-! ## Matching `f_open` with `(ft I).reverse` -/

theorem open_face_eq_ft_reverse :
    ∃ r, ([c1 I] ++ sR1 I ++ [c4 I] ++ (sG2 I).reverse ++ [c3 I] ++ sR2 I ++ [c6 I] ++ (sG3 I).reverse ++
        [c5 I] ++ sL1 I ++ [c0 I] ++ (sG4 I).reverse ++ [c7 I] ++ sL2 I ++ [c2 I] ++ (sG1 I).reverse) =
      (ft I).reverse.rotate r := by
  have hc0 : c0 I ∈ XbA I := by simp [XbA, c0_mem]
  have hc1 : c1 I ∈ XbA I := by simp [XbA, c1_mem]
  have hc2 : c2 I ∈ XbB I := by simp [XbB, c2_mem]
  have hc3 : c3 I ∈ XbB I := by simp [XbB, c3_mem]
  have hc4 : c4 I ∈ YbA I := by simp [YbA, c4_mem]
  have hc5 : c5 I ∈ YbA I := by simp [YbA, c5_mem]
  have hc6 : c6 I ∈ YbB I := by simp [YbB, c6_mem]
  have hc7 : c7 I ∈ YbB I := by simp [YbB, c7_mem]
  have hW1s : I.W1.startLab ∈ XbB I := by simp [XbB, I.W1_ends.1]
  have hW1e : I.W1.endLab ∈ XbA I := by simp [XbA, I.W1_ends.2]
  have hW2s : I.W2.startLab ∈ YbA I := by simp [YbA, I.W2_ends.1]
  have hW2e : I.W2.endLab ∈ XbB I := by simp [XbB, I.W2_ends.2]
  have hW3s : I.W3.startLab ∈ YbB I := by simp [YbB, I.W3_ends.1]
  have hW3e : I.W3.endLab ∈ YbA I := by simp [YbA, I.W3_ends.2]
  have hW4s : I.W4.startLab ∈ XbA I := by simp [XbA, I.W4_ends.1]
  have hW4e : I.W4.endLab ∈ YbB I := by simp [YbB, I.W4_ends.2]
  have hSA1s : I.SA1.startLab ∈ XbA I := by simp [XbA, I.SA1_ends.1]
  have hSA1e : I.SA1.endLab ∈ YbA I := by simp [YbA, I.SA1_ends.2]
  have hSA2s : I.SA2.startLab ∈ YbA I := by simp [YbA, I.SA2_ends.1]
  have hSA2e : I.SA2.endLab ∈ XbA I := by simp [XbA, I.SA2_ends.2]
  have hSB1s : I.SB1.startLab ∈ XbB I := by simp [XbB, I.SB1_ends.1]
  have hSB1e : I.SB1.endLab ∈ YbB I := by simp [YbB, I.SB1_ends.2]
  have hSB2s : I.SB2.startLab ∈ YbB I := by simp [YbB, I.SB2_ends.1]
  have hSB2e : I.SB2.endLab ∈ XbB I := by simp [XbB, I.SB2_ends.2]
  have hG1_rev := letterSkel_sG_rev I.W1 (XbA_nd I) (XbB_nd I) hc1 hc2 hW1e hW1s (cons_sG1 I)
  have hG2_rev := letterSkel_sG_rev I.W2 (XbB_nd I) (YbA_nd I) hc3 hc4 hW2e hW2s (cons_sG2 I)
  have hG3_rev := letterSkel_sG_rev I.W3 (YbA_nd I) (YbB_nd I) hc5 hc6 hW3e hW3s (cons_sG3 I)
  have hG4_rev := letterSkel_sG_rev I.W4 (YbB_nd I) (XbA_nd I) hc7 hc0 hW4e hW4s (cons_sG4 I)
  let fop := [c1 I] ++ sR1 I ++ [c4 I] ++ (sG2 I).reverse ++ [c3 I] ++ sR2 I ++ [c6 I] ++ (sG3 I).reverse ++
      [c5 I] ++ sL1 I ++ [c0 I] ++ (sG4 I).reverse ++ [c7 I] ++ sL2 I ++ [c2 I] ++ (sG1 I).reverse
  let body :=
    I.SA2.nds.reverse.dropLast ++ letterSeg (YbA I) I.SA2.startLab I.W2.startLab ++
    I.W2.nds.dropLast ++ letterSeg (XbB I) I.W2.endLab I.SB2.endLab ++
    I.SB2.nds.reverse.dropLast ++ letterSeg (YbB I) I.SB2.startLab I.W3.startLab ++
    I.W3.nds.dropLast ++ letterSeg (YbA I) I.W3.endLab I.SA1.endLab ++
    I.SA1.nds.reverse.dropLast ++ letterSeg (XbA I) I.SA1.startLab I.W4.startLab ++
    I.W4.nds.dropLast ++ letterSeg (YbB I) I.W4.endLab I.SB1.endLab ++
    I.SB1.nds.reverse.dropLast ++ letterSeg (XbB I) I.SB1.startLab I.W1.startLab ++
    I.W1.nds.dropLast
  let tailSeg := letterSeg (XbA I) I.W1.endLab I.SA2.endLab
  let target := body ++ tailSeg
  have hfop_rot : fop.rotate (letterSeg (XbA I) (c1 I) I.SA2.endLab).length = target := by
    have hfop_eq : fop =
        ([c1 I] ++ sR1 I) ++ ([c4 I] ++ (sG2 I).reverse) ++ ([c3 I] ++ sR2 I) ++ ([c6 I] ++ (sG3 I).reverse) ++
        ([c5 I] ++ sL1 I) ++ ([c0 I] ++ (sG4 I).reverse) ++ ([c7 I] ++ sL2 I) ++ ([c2 I] ++ (sG1 I).reverse) := by
      simp [fop, List.append_assoc]
    rw [hfop_eq, cons_sR1, hG2_rev, cons_sR2, hG3_rev, cons_sL1, hG4_rev, cons_sL2, hG1_rev]
    have hre : (letterSeg (XbA I) (c1 I) I.SA2.endLab ++ I.SA2.nds.reverse.dropLast ++ letterSeg (YbA I) I.SA2.startLab (c4 I)) ++
        (letterSeg (YbA I) (c4 I) I.W2.startLab ++ I.W2.nds.dropLast ++ letterSeg (XbB I) I.W2.endLab (c3 I)) ++
        (letterSeg (XbB I) (c3 I) I.SB2.endLab ++ I.SB2.nds.reverse.dropLast ++ letterSeg (YbB I) I.SB2.startLab (c6 I)) ++
        (letterSeg (YbB I) (c6 I) I.W3.startLab ++ I.W3.nds.dropLast ++ letterSeg (YbA I) I.W3.endLab (c5 I)) ++
        (letterSeg (YbA I) (c5 I) I.SA1.endLab ++ I.SA1.nds.reverse.dropLast ++ letterSeg (XbA I) I.SA1.startLab (c0 I)) ++
        (letterSeg (XbA I) (c0 I) I.W4.startLab ++ I.W4.nds.dropLast ++ letterSeg (YbB I) I.W4.endLab (c7 I)) ++
        (letterSeg (YbB I) (c7 I) I.SB1.endLab ++ I.SB1.nds.reverse.dropLast ++ letterSeg (XbB I) I.SB1.startLab (c2 I)) ++
        (letterSeg (XbB I) (c2 I) I.W1.startLab ++ I.W1.nds.dropLast ++ letterSeg (XbA I) I.W1.endLab (c1 I)) =
      letterSeg (XbA I) (c1 I) I.SA2.endLab ++
        (I.SA2.nds.reverse.dropLast ++ (letterSeg (YbA I) I.SA2.startLab (c4 I) ++ letterSeg (YbA I) (c4 I) I.W2.startLab) ++
         I.W2.nds.dropLast ++ (letterSeg (XbB I) I.W2.endLab (c3 I) ++ letterSeg (XbB I) (c3 I) I.SB2.endLab) ++
         I.SB2.nds.reverse.dropLast ++ (letterSeg (YbB I) I.SB2.startLab (c6 I) ++ letterSeg (YbB I) (c6 I) I.W3.startLab) ++
         I.W3.nds.dropLast ++ (letterSeg (YbA I) I.W3.endLab (c5 I) ++ letterSeg (YbA I) (c5 I) I.SA1.endLab) ++
         I.SA1.nds.reverse.dropLast ++ (letterSeg (XbA I) I.SA1.startLab (c0 I) ++ letterSeg (XbA I) (c0 I) I.W4.startLab) ++
         I.W4.nds.dropLast ++ (letterSeg (YbB I) I.W4.endLab (c7 I) ++ letterSeg (YbB I) (c7 I) I.SB1.endLab) ++
         I.SB1.nds.reverse.dropLast ++ (letterSeg (XbB I) I.SB1.startLab (c2 I) ++ letterSeg (XbB I) (c2 I) I.W1.startLab) ++
         I.W1.nds.dropLast ++ letterSeg (XbA I) I.W1.endLab (c1 I)) := by simp [List.append_assoc]
    rw [hre, List.rotate_append_length_eq,
      letterSeg_via_endpoint (c4_eq_or I).symm, letterSeg_via_endpoint (c3_eq_or I),
      letterSeg_via_endpoint (c6_eq_or I).symm, letterSeg_via_endpoint (c5_eq_or I),
      letterSeg_via_endpoint (c0_eq_or I).symm, letterSeg_via_endpoint (c7_eq_or I),
      letterSeg_via_endpoint (c2_eq_or I).symm]
    simp only [List.append_assoc]
    rw [letterSeg_via_endpoint (c1_eq_or I)]
    simp [target, body, tailSeg, List.append_assoc]
  have h1 := chord_seg_reverse I.W1 (XbA_nd I) (XbB_nd I) hW1e hSB1s hW1e hW1s
  have h2 := chord_fwd_seg_reverse I.SB1 (XbB_nd I) (YbB_nd I) hSB1s hW4e hSB1s hSB1e
  have h3 := chord_seg_reverse I.W4 (YbB_nd I) (XbA_nd I) hW4e hSA1s hW4e hW4s
  have h4 := chord_fwd_seg_reverse I.SA1 (XbA_nd I) (YbA_nd I) hSA1s hW3e hSA1s hSA1e
  have h5 := chord_seg_reverse I.W3 (YbA_nd I) (YbB_nd I) hW3e hSB2s hW3e hW3s
  have h6 := chord_fwd_seg_reverse I.SB2 (YbB_nd I) (XbB_nd I) hSB2s hW2e hSB2s hSB2e
  have h7 := chord_seg_reverse I.W2 (XbB_nd I) (YbA_nd I) hW2e hSA2s hW2e hW2s
  have h8 := chord_fwd_seg_reverse I.SA2 (YbA_nd I) (XbA_nd I) hSA2s hW1e hSA2s hSA2e
  simp only [letterSeg_self, List.nil_append, List.append_nil] at h1 h2 h3 h4 h5 h6 h7 h8
  have h12345678 := letterSkel_rev_chain_step (letterSkel_rev_chain_step (letterSkel_rev_chain_step
    (letterSkel_rev_chain_step (letterSkel_rev_chain_step (letterSkel_rev_chain_step
      (letterSkel_rev_chain_step h1 h2) h3) h4) h5) h6) h7) h8
  have hft_hd : [I.W1.endLab] ++ (ft I).tail = ft I := by
    unfold ft letterHandleFt; rw [← (letterSkel_chord_head_eq I.W1).1]; simp [List.append_assoc]
  have hft_rot1 : (ft I).rotate 1 = (ft I).tail ++ [I.W1.endLab] := by
    conv_lhs => rw [← hft_hd]; exact List.rotate_append_length_eq [I.W1.endLab] (ft I).tail
  have hft_rev : ((ft I).rotate 1).reverse = tailSeg ++ body := by
    have hbig : ([I.W1.endLab] ++ (ft I).rotate 1).reverse = (tailSeg ++ body) ++ [I.W1.endLab] := by
      rw [hft_rot1, ← List.append_assoc, hft_hd]
      simpa [ft, letterHandleFt, tailSeg, body, List.append_assoc] using h12345678
    rw [List.reverse_append, List.reverse_singleton] at hbig
    exact List.append_cancel_right hbig
  have htarget_eq : ((ft I).rotate 1).reverse.rotate tailSeg.length = target := by
    rw [hft_rev]; exact List.rotate_append_length_eq tailSeg body
  refine letterSkel_open_rotate_finish ?_ ?_ hfop_rot htarget_eq
  · unfold ft letterHandleFt; simp only [List.length_append, List.length_dropLast, List.length_reverse, I.W1.hlen]
    have := I.W1.hΦ; wr_omega
  · have h1' := congrArg List.length (cons_sR1 I); simp only [List.length_append, List.length_singleton] at h1'
    simp only [List.length_append, List.length_singleton]; wr_omega

/-! ## Boundary-interval bounds and `skel_nodup` -/

theorem mem_farA_ν_isNode {v : ℕ} (hv : v ∈ (farA I).ν) : I.Ma.M.IsNode v := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
  exact ⟨(farA I).C[k]'((farA I).len_eq.symm ▸ hk), (farA I).lab_C ⟨k, (farA I).len_eq.symm ▸ hk⟩⟩

theorem mem_farRA_ν_isNode {v : ℕ} (hv : v ∈ (farRA I).ν) : I.MA.M.IsNode v := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
  exact ⟨(farRA I).C[k]'((farRA I).len_eq.symm ▸ hk), (farRA I).lab_C ⟨k, (farRA I).len_eq.symm ▸ hk⟩⟩

theorem mem_farRB_ν_isNode {v : ℕ} (hv : v ∈ (farRB I).ν) : I.MB.M.IsNode v := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
  exact ⟨(farRB I).C[k]'((farRB I).len_eq.symm ▸ hk), (farRB I).lab_C ⟨k, (farRB I).len_eq.symm ▸ hk⟩⟩

theorem mem_farA_ν_in_Ωa {v : ℕ} (hv : v ∈ (farA I).ν) (hΩ : v ∈ I.Ωa) :
    (v ∈ I.inXA ∧ I.inXA.idxOf I.W4.startLab ≤ I.inXA.idxOf v ∧ I.inXA.idxOf v ≤ I.inXA.idxOf I.W1.endLab) ∨
    (v ∈ I.inXB ∧ I.inXB.idxOf I.W1.startLab ≤ I.inXB.idxOf v ∧ I.inXB.idxOf v ≤ I.inXB.idxOf I.W2.endLab) ∨
    (v ∈ I.inYA ∧ I.inYA.idxOf I.W2.startLab ≤ I.inYA.idxOf v ∧ I.inYA.idxOf v ≤ I.inYA.idxOf I.W3.endLab) ∨
    (v ∈ I.inYB ∧ I.inYB.idxOf I.W3.startLab ≤ I.inYB.idxOf v ∧ I.inYB.idxOf v ≤ I.inYB.idxOf I.W4.endLab) := by
  rw [farA_ν_eq I] at hv; simp only [List.mem_append] at hv
  have hXA : I.inXA.idxOf I.W4.startLab < I.inXA.idxOf I.W1.endLab := by have := I.order_XA; wr_omega
  have hXB : I.inXB.idxOf I.W1.startLab < I.inXB.idxOf I.W2.endLab := by have := I.order_XB; wr_omega
  have hYA : I.inYA.idxOf I.W2.startLab < I.inYA.idxOf I.W3.endLab := by have := I.order_YA; wr_omega
  have hYB : I.inYB.idxOf I.W3.startLab < I.inYB.idxOf I.W4.endLab := by have := I.order_YB; wr_omega
  rcases hv with ((((((h | h) | h) | h) | h) | h) | h) | h
  · exact Or.inl (letterSkel_mem_seg_le (XbA_nd I) (inXA_nd I) I.W4_ends.1 I.W1_ends.2 hXA h)
  · rcases letterSkel_mem_chord_dl_ends I.W1 h hΩ with rfl | rfl
    · exact Or.inr (Or.inl ⟨I.W1_ends.1, le_rfl, le_of_lt hXB⟩)
    · exact Or.inl ⟨I.W1_ends.2, le_of_lt hXA, le_rfl⟩
  · exact Or.inr (Or.inl (letterSkel_mem_seg_le (XbB_nd I) (inXB_nd I) I.W1_ends.1 I.W2_ends.2 hXB h))
  · rcases letterSkel_mem_chord_dl_ends I.W2 h hΩ with rfl | rfl
    · exact Or.inr (Or.inr (Or.inl ⟨I.W2_ends.1, le_rfl, le_of_lt hYA⟩))
    · exact Or.inr (Or.inl ⟨I.W2_ends.2, le_of_lt hXB, le_rfl⟩)
  · exact Or.inr (Or.inr (Or.inl (letterSkel_mem_seg_le (YbA_nd I) (inYA_nd I) I.W2_ends.1 I.W3_ends.2 hYA h)))
  · rcases letterSkel_mem_chord_dl_ends I.W3 h hΩ with rfl | rfl
    · exact Or.inr (Or.inr (Or.inr ⟨I.W3_ends.1, le_rfl, le_of_lt hYB⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨I.W3_ends.2, le_of_lt hYA, le_rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (letterSkel_mem_seg_le (YbB_nd I) (inYB_nd I) I.W3_ends.1 I.W4_ends.2 hYB h)))
  · rcases letterSkel_mem_chord_dl_ends I.W4 h hΩ with rfl | rfl
    · exact Or.inl ⟨I.W4_ends.1, le_rfl, le_of_lt hXA⟩
    · exact Or.inr (Or.inr (Or.inr ⟨I.W4_ends.2, le_of_lt hYB, le_rfl⟩))

theorem mem_farRA_ν_in_ΩA {v : ℕ} (hv : v ∈ (farRA I).ν) (hΩ : v ∈ I.ΩA) :
    (v ∈ I.inXA ∧ I.inXA.idxOf I.SA1.startLab ≤ I.inXA.idxOf v ∧ I.inXA.idxOf v ≤ I.inXA.idxOf I.SA2.endLab) ∨
    (v ∈ I.inYA ∧ I.inYA.idxOf I.SA2.startLab ≤ I.inYA.idxOf v ∧ I.inYA.idxOf v ≤ I.inYA.idxOf I.SA1.endLab) :=
  letterSkel_mem_rect_far_ν_in_Ω (farRA_ν_eq I) (XbA_nd I) (YbA_nd I) (inXA_nd I) (inYA_nd I)
    I.SA1_ends I.SA2_ends (by have := I.order_XA; wr_omega) (by have := I.order_YA; wr_omega) hv hΩ

theorem mem_farRB_ν_in_ΩB {v : ℕ} (hv : v ∈ (farRB I).ν) (hΩ : v ∈ I.ΩB) :
    (v ∈ I.inXB ∧ I.inXB.idxOf I.SB1.startLab ≤ I.inXB.idxOf v ∧ I.inXB.idxOf v ≤ I.inXB.idxOf I.SB2.endLab) ∨
    (v ∈ I.inYB ∧ I.inYB.idxOf I.SB2.startLab ≤ I.inYB.idxOf v ∧ I.inYB.idxOf v ≤ I.inYB.idxOf I.SB1.endLab) :=
  letterSkel_mem_rect_far_ν_in_Ω (farRB_ν_eq I) (XbB_nd I) (YbB_nd I) (inXB_nd I) (inYB_nd I)
    I.SB1_ends I.SB2_ends (by have := I.order_XB; wr_omega) (by have := I.order_YB; wr_omega) hv hΩ

/-- The combined 20-part label list of `handleBandSkeleton_full` has no duplicates. -/
theorem skel_nodup :
    ([c0 I, c1 I, c2 I, c3 I, c4 I, c5 I, c6 I, c7 I] ++
      sX1 I ++ sG1 I ++ sX2 I ++ sG2 I ++ sY1 I ++ sG3 I ++ sY2 I ++ sG4 I ++
      sR1 I ++ sL1 I ++ sR2 I ++ sL2 I).Nodup := by
  have houter_nd : ([c0 I] ++ sX1 I ++ [c1 I] ++ sG1 I ++ [c2 I] ++ sX2 I ++ [c3 I] ++ sG2 I ++
      [c4 I] ++ sY1 I ++ [c5 I] ++ sG3 I ++ [c6 I] ++ sY2 I ++ [c7 I] ++ sG4 I).Nodup := by
    rw [← farA_ν_rotate I]; exact List.nodup_rotate.mpr (farA I).ν_nodup
  have hrect1_nd : ([c0 I] ++ sX1 I ++ [c1 I] ++ sR1 I ++ [c4 I] ++ sY1 I ++ [c5 I] ++ sL1 I).Nodup := by
    rw [← farRA_ν_rotate I]; exact List.nodup_rotate.mpr (farRA I).ν_nodup
  have hrect2_nd : ([c2 I] ++ sX2 I ++ [c3 I] ++ sR2 I ++ [c6 I] ++ sY2 I ++ [c7 I] ++ sL2 I).Nodup := by
    rw [← farRB_ν_rotate I]; exact List.nodup_rotate.mpr (farRB I).ν_nodup
  let outerFlat := [c0 I, c1 I, c2 I, c3 I, c4 I, c5 I, c6 I, c7 I] ++
      sX1 I ++ sG1 I ++ sX2 I ++ sG2 I ++ sY1 I ++ sG3 I ++ sY2 I ++ sG4 I
  have hperm : outerFlat.Perm
      ([c0 I] ++ sX1 I ++ [c1 I] ++ sG1 I ++ [c2 I] ++ sX2 I ++ [c3 I] ++ sG2 I ++
       [c4 I] ++ sY1 I ++ [c5 I] ++ sG3 I ++ [c6 I] ++ sY2 I ++ [c7 I] ++ sG4 I) := by
    simpa [outerFlat, List.append_assoc] using
      letterSkel_perm_interleave [c0 I, c1 I, c2 I, c3 I, c4 I, c5 I, c6 I, c7 I]
        [sX1 I, sG1 I, sX2 I, sG2 I, sY1 I, sG3 I, sY2 I, sG4 I] rfl
  have hRL1_nd : (sR1 I ++ sL1 I).Nodup :=
    ((List.sublist_append_right ([c0 I] ++ sX1 I ++ [c1 I]) (sR1 I)).append
      (List.sublist_append_right ([c4 I] ++ sY1 I ++ [c5 I]) (sL1 I))).nodup
      (by simpa [List.append_assoc] using hrect1_nd)
  have hRL2_nd : (sR2 I ++ sL2 I).Nodup :=
    ((List.sublist_append_right ([c2 I] ++ sX2 I ++ [c3 I]) (sR2 I)).append
      (List.sublist_append_right ([c6 I] ++ sY2 I ++ [c7 I]) (sL2 I))).nodup
      (by simpa [List.append_assoc] using hrect2_nd)
  have hdisj_outer_RL1 : ∀ v ∈ outerFlat, v ∉ sR1 I ++ sL1 I := fun v hvL hvR => by
    have hvA : v ∈ (farA I).ν := by
      rw [← List.mem_rotate (n := (letterSeg (XbA I) I.W4.startLab (c0 I)).length), farA_ν_rotate I]
      exact hperm.subset hvL
    have hvRA : v ∈ (farRA I).ν := by
      rw [← List.mem_rotate (n := (letterSeg (XbA I) I.SA1.startLab (c0 I)).length), farRA_ν_rotate I]
      rcases List.mem_append.mp hvR with h | h <;> simp [h]
    have hsh := I.shared_A v (Or.inl (mem_farA_ν_isNode I hvA)) (Or.inl (mem_farRA_ν_isNode I hvRA))
    have hΩa : v ∈ I.Ωa := by
      rw [← List.mem_rotate (n := I.shift), I.Ωa_eq]
      simp only [List.mem_append, List.mem_singleton] at hsh; rcases hsh with ((((rfl | h) | rfl) | rfl) | h) | rfl <;> simp [*]
    have hΩA : v ∈ I.ΩA := by
      rw [I.ΩA_eq]; simp only [List.mem_append, List.mem_singleton] at hsh
      rcases hsh with ((((rfl | h) | rfl) | rfl) | h) | rfl <;> simp [*]
    have hv_common : v ∈ ([c0 I] ++ sX1 I ++ [c1 I]) ++ ([c4 I] ++ sY1 I ++ [c5 I]) := by
      rcases mem_farRA_ν_in_ΩA I hvRA hΩA with ⟨hx, hx1, hx2⟩ | ⟨hy, hy1, hy2⟩ <;>
        rcases mem_farA_ν_in_Ωa I hvA hΩa with ⟨hb, ha1, ha2⟩ | ⟨hb, _, _⟩ | ⟨hb, ha1, ha2⟩ | ⟨hb, _, _⟩
      · exact List.mem_append_left _ (letterSkel_mem_seg_closed I.order_XA (iXA1_lt I) hx (by wr_omega) (by wr_omega))
      · exact absurd hb (inXA_disj_inXB I hx)
      · exact absurd hb (inXA_disj_inYA I hx)
      · exact absurd hb (inXA_disj_inYB I hx)
      · exact absurd hy (inXA_disj_inYA I hb)
      · exact absurd hy (inXB_disj_inYA I hb)
      · exact List.mem_append_right _ (letterSkel_mem_seg_closed I.order_YA (iYA1_lt I) hy (by wr_omega) (by wr_omega))
      · exact absurd hb (inYA_disj_inYB I hy)
    have hrp : (([c0 I] ++ sX1 I ++ [c1 I]) ++ ([c4 I] ++ sY1 I ++ [c5 I]) ++ (sR1 I ++ sL1 I)).Perm
        ([c0 I] ++ sX1 I ++ [c1 I] ++ sR1 I ++ [c4 I] ++ sY1 I ++ [c5 I] ++ sL1 I) := by
      simpa [List.append_assoc] using ((List.perm_append_comm (l₁ := [c4 I] ++ sY1 I ++ [c5 I])
        (l₂ := sR1 I)).append_left ([c0 I] ++ sX1 I ++ [c1 I])).append_right (sL1 I)
    exact (List.nodup_append.mp (hrp.nodup_iff.mpr hrect1_nd)).2.2 v hv_common v hvR rfl
  have hdisj_outer_RL2 : ∀ v ∈ outerFlat, v ∉ sR2 I ++ sL2 I := fun v hvL hvR => by
    have hvA : v ∈ (farA I).ν := by
      rw [← List.mem_rotate (n := (letterSeg (XbA I) I.W4.startLab (c0 I)).length), farA_ν_rotate I]
      exact hperm.subset hvL
    have hvRB : v ∈ (farRB I).ν := by
      rw [← List.mem_rotate (n := (letterSeg (XbB I) I.SB1.startLab (c2 I)).length), farRB_ν_rotate I]
      rcases List.mem_append.mp hvR with h | h <;> simp [h]
    have hsh := I.shared_B v (Or.inl (mem_farA_ν_isNode I hvA)) (Or.inl (mem_farRB_ν_isNode I hvRB))
    have hΩa : v ∈ I.Ωa := by
      rw [← List.mem_rotate (n := I.shift), I.Ωa_eq]
      simp only [List.mem_append, List.mem_singleton] at hsh; rcases hsh with ((((rfl | h) | rfl) | rfl) | h) | rfl <;> simp [*]
    have hΩB : v ∈ I.ΩB := by
      rw [I.ΩB_eq]; simp only [List.mem_append, List.mem_singleton] at hsh
      rcases hsh with ((((rfl | h) | rfl) | rfl) | h) | rfl <;> simp [*]
    have hv_common : v ∈ ([c2 I] ++ sX2 I ++ [c3 I]) ++ ([c6 I] ++ sY2 I ++ [c7 I]) := by
      rcases mem_farRB_ν_in_ΩB I hvRB hΩB with ⟨hx, hx1, hx2⟩ | ⟨hy, hy1, hy2⟩ <;>
        rcases mem_farA_ν_in_Ωa I hvA hΩa with ⟨hb, _, _⟩ | ⟨hb, ha1, ha2⟩ | ⟨hb, _, _⟩ | ⟨hb, ha1, ha2⟩
      · exact absurd hx (inXA_disj_inXB I hb)
      · exact List.mem_append_left _ (letterSkel_mem_seg_closed I.order_XB (iXB1_lt I) hx (by wr_omega) (by wr_omega))
      · exact absurd hb (inXB_disj_inYA I hx)
      · exact absurd hb (inXB_disj_inYB I hx)
      · exact absurd hy (inXA_disj_inYB I hb)
      · exact absurd hy (inXB_disj_inYB I hb)
      · exact absurd hy (inYA_disj_inYB I hb)
      · exact List.mem_append_right _ (letterSkel_mem_seg_closed I.order_YB (iYB1_lt I) hy (by wr_omega) (by wr_omega))
    have hrp : (([c2 I] ++ sX2 I ++ [c3 I]) ++ ([c6 I] ++ sY2 I ++ [c7 I]) ++ (sR2 I ++ sL2 I)).Perm
        ([c2 I] ++ sX2 I ++ [c3 I] ++ sR2 I ++ [c6 I] ++ sY2 I ++ [c7 I] ++ sL2 I) := by
      simpa [List.append_assoc] using ((List.perm_append_comm (l₁ := [c6 I] ++ sY2 I ++ [c7 I])
        (l₂ := sR2 I)).append_left ([c2 I] ++ sX2 I ++ [c3 I])).append_right (sL2 I)
    exact (List.nodup_append.mp (hrp.nodup_iff.mpr hrect2_nd)).2.2 v hv_common v hvR rfl
  have hdisj_RL1_RL2 : ∀ v ∈ sR1 I ++ sL1 I, v ∉ sR2 I ++ sL2 I := fun v hv1 hv2 => by
    have hvRA : v ∈ (farRA I).ν := by
      rw [← List.mem_rotate (n := (letterSeg (XbA I) I.SA1.startLab (c0 I)).length), farRA_ν_rotate I]
      rcases List.mem_append.mp hv1 with h | h <;> simp [h]
    have hvRB : v ∈ (farRB I).ν := by
      rw [← List.mem_rotate (n := (letterSeg (XbB I) I.SB1.startLab (c2 I)).length), farRB_ν_rotate I]
      rcases List.mem_append.mp hv2 with h | h <;> simp [h]
    exact I.shared_AB v (Or.inl (mem_farRA_ν_isNode I hvRA)) (Or.inl (mem_farRB_ν_isNode I hvRB))
  rw [show ([c0 I, c1 I, c2 I, c3 I, c4 I, c5 I, c6 I, c7 I] ++
      sX1 I ++ sG1 I ++ sX2 I ++ sG2 I ++ sY1 I ++ sG3 I ++ sY2 I ++ sG4 I ++
      sR1 I ++ sL1 I ++ sR2 I ++ sL2 I) = outerFlat ++ (sR1 I ++ sL1 I) ++ (sR2 I ++ sL2 I) by
      simp [outerFlat, List.append_assoc], List.nodup_append, List.nodup_append]
  refine ⟨⟨hperm.nodup_iff.mpr houter_nd, hRL1_nd, fun a ha b hb h => by subst h; exact hdisj_outer_RL1 a ha hb⟩,
    hRL2_nd, fun a ha b hb h => ?_⟩
  subst h; rcases List.mem_append.mp ha with ha | ha
  · exact hdisj_outer_RL2 a ha hb
  · exact hdisj_RL1_RL2 a ha hb

end

end MinorDecomp.HandleHost
