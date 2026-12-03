module

public import MinorDecomp.Nest.LetterHandleHostGeom

/-!
# Skeleton face matching and label distinctness for the handle host (Lemma 10.7)

Continuing from `LetterHandleHostGeom`, this file proves:
* `farA_ν_rotate`, `farRA_ν_rotate`, `farRB_ν_rotate`: rotations of the three far-cycle label
  lists match `f_outer`, `f_rect₁`, and `f_rect₂` of `handleBandSkeleton_full`;
* `open_face_eq_ft_reverse`: `f_open` of `handleBandSkeleton_full` is a rotation of `ft.reverse`;
* `mem_farA_ν_banks`, `mem_farRA_ν_banks`, `mem_farRB_ν_banks`: boundary-interval bounds;
* `skel_nodup`: the combined 20-part label list of `handleBandSkeleton_full` has no duplicates.
-/

namespace MinorDecomp.HandleHost

@[expose] public section

variable {S : Society} {n : ℕ} {Z : Finset ℕ} {Vout Eout : Set ℕ} {sph : BandSphere S.graph n}
  (I : LetterHandleHostInput S Z Vout Eout sph)

private theorem bank_seg_split3 {a b : ℕ} {mid : List ℕ} (hnd : ([a] ++ mid ++ [b]).Nodup)
    {p cLo cHi q : ℕ} (hp : p ∈ mid) (hcLo : cLo ∈ mid) (hcHi : cHi ∈ mid) (hq : q ∈ mid)
    (h1 : mid.idxOf p ≤ mid.idxOf cLo) (h2 : mid.idxOf cLo ≤ mid.idxOf cHi)
    (h3 : mid.idxOf cHi ≤ mid.idxOf q) :
    letterSeg ([a] ++ mid ++ [b]) p q =
      letterSeg ([a] ++ mid ++ [b]) p cLo ++ letterSeg ([a] ++ mid ++ [b]) cLo cHi ++
        letterSeg ([a] ++ mid ++ [b]) cHi q := by
  rw [letterSeg_pad hnd hp hq, letterSeg_pad hnd hp hcLo, letterSeg_pad hnd hcLo hcHi,
    letterSeg_pad hnd hcHi hq,
    letterSeg_append_le h1 h2 hcHi, letterSeg_append_le (le_trans h1 h2) h3 hq]

private theorem getElem_max_eq_or {L : List ℕ} {a b : ℕ} (ha : a ∈ L) (hb : b ∈ L)
    (hlt : max (L.idxOf a) (L.idxOf b) < L.length) :
    L[max (L.idxOf a) (L.idxOf b)]'hlt = a ∨ L[max (L.idxOf a) (L.idxOf b)]'hlt = b := by
  by_cases h : L.idxOf a ≤ L.idxOf b
  · right; simp only [max_eq_right h]; exact List.getElem_idxOf (List.idxOf_lt_length_of_mem hb)
  · left; simp only [max_eq_left (le_of_not_ge h)]; exact List.getElem_idxOf (List.idxOf_lt_length_of_mem ha)

private theorem getElem_min_eq_or {L : List ℕ} {a b : ℕ} (ha : a ∈ L) (hb : b ∈ L)
    (hlt : min (L.idxOf a) (L.idxOf b) < L.length) :
    L[min (L.idxOf a) (L.idxOf b)]'hlt = a ∨ L[min (L.idxOf a) (L.idxOf b)]'hlt = b := by
  by_cases h : L.idxOf a ≤ L.idxOf b
  · left; simp only [min_eq_left h]; exact List.getElem_idxOf (List.idxOf_lt_length_of_mem ha)
  · right; simp only [min_eq_right (le_of_not_ge h)]; exact List.getElem_idxOf (List.idxOf_lt_length_of_mem hb)

theorem c0_eq_or : c0 I = I.W4.startLab ∨ c0 I = I.SA1.startLab :=
  getElem_max_eq_or I.W4_ends.1 I.SA1_ends.1 (iXA0_lt I)
theorem c1_eq_or : c1 I = I.W1.endLab ∨ c1 I = I.SA2.endLab :=
  getElem_min_eq_or I.W1_ends.2 I.SA2_ends.2 (iXA1_lt I)
theorem c2_eq_or : c2 I = I.W1.startLab ∨ c2 I = I.SB1.startLab :=
  getElem_max_eq_or I.W1_ends.1 I.SB1_ends.1 (iXB0_lt I)
theorem c3_eq_or : c3 I = I.W2.endLab ∨ c3 I = I.SB2.endLab :=
  getElem_min_eq_or I.W2_ends.2 I.SB2_ends.2 (iXB1_lt I)
theorem c4_eq_or : c4 I = I.W2.startLab ∨ c4 I = I.SA2.startLab :=
  getElem_max_eq_or I.W2_ends.1 I.SA2_ends.1 (iYA0_lt I)
theorem c5_eq_or : c5 I = I.W3.endLab ∨ c5 I = I.SA1.endLab :=
  getElem_min_eq_or I.W3_ends.2 I.SA1_ends.2 (iYA1_lt I)
theorem c6_eq_or : c6 I = I.W3.startLab ∨ c6 I = I.SB2.startLab :=
  getElem_max_eq_or I.W3_ends.1 I.SB2_ends.1 (iYB0_lt I)
theorem c7_eq_or : c7 I = I.W4.endLab ∨ c7 I = I.SB1.endLab :=
  getElem_min_eq_or I.W4_ends.2 I.SB1_ends.2 (iYB1_lt I)

/-! ## Matching `f_outer`, `f_rect₁`, and `f_rect₂` -/

theorem farA_ν_rotate :
    (farA I).ν.rotate (letterSeg (XbA I) I.W4.startLab (c0 I)).length =
      [c0 I] ++ sX1 I ++ [c1 I] ++ sG1 I ++ [c2 I] ++ sX2 I ++ [c3 I] ++ sG2 I ++
      [c4 I] ++ sY1 I ++ [c5 I] ++ sG3 I ++ [c6 I] ++ sY2 I ++ [c7 I] ++ sG4 I := by
  have hXA : letterSeg (XbA I) I.W4.startLab I.W1.endLab =
      letterSeg (XbA I) I.W4.startLab (c0 I) ++ letterSeg (XbA I) (c0 I) (c1 I) ++
      letterSeg (XbA I) (c1 I) I.W1.endLab :=
    bank_seg_split3 (XbA_nd I) I.W4_ends.1 (c0_mem I) (c1_mem I) I.W1_ends.2
      (by rw [idxOf_c0]; exact le_max_left _ _) (by rw [idxOf_c0, idxOf_c1]; exact le_of_lt I.order_XA)
      (by rw [idxOf_c1]; exact min_le_left _ _)
  have hXB : letterSeg (XbB I) I.W1.startLab I.W2.endLab =
      letterSeg (XbB I) I.W1.startLab (c2 I) ++ letterSeg (XbB I) (c2 I) (c3 I) ++
      letterSeg (XbB I) (c3 I) I.W2.endLab :=
    bank_seg_split3 (XbB_nd I) I.W1_ends.1 (c2_mem I) (c3_mem I) I.W2_ends.2
      (by rw [idxOf_c2]; exact le_max_left _ _) (by rw [idxOf_c2, idxOf_c3]; exact le_of_lt I.order_XB)
      (by rw [idxOf_c3]; exact min_le_left _ _)
  have hYA : letterSeg (YbA I) I.W2.startLab I.W3.endLab =
      letterSeg (YbA I) I.W2.startLab (c4 I) ++ letterSeg (YbA I) (c4 I) (c5 I) ++
      letterSeg (YbA I) (c5 I) I.W3.endLab :=
    bank_seg_split3 (YbA_nd I) I.W2_ends.1 (c4_mem I) (c5_mem I) I.W3_ends.2
      (by rw [idxOf_c4]; exact le_max_left _ _) (by rw [idxOf_c4, idxOf_c5]; exact le_of_lt I.order_YA)
      (by rw [idxOf_c5]; exact min_le_left _ _)
  have hYB : letterSeg (YbB I) I.W3.startLab I.W4.endLab =
      letterSeg (YbB I) I.W3.startLab (c6 I) ++ letterSeg (YbB I) (c6 I) (c7 I) ++
      letterSeg (YbB I) (c7 I) I.W4.endLab :=
    bank_seg_split3 (YbB_nd I) I.W3_ends.1 (c6_mem I) (c7_mem I) I.W4_ends.2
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
       (letterSeg (YbB I) (c7 I) I.W4.endLab ++ I.W4.nds.reverse.dropLast)) := by
    simp [List.append_assoc]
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
      letterSeg (XbA I) I.SA1.startLab (c0 I) ++ letterSeg (XbA I) (c0 I) (c1 I) ++
      letterSeg (XbA I) (c1 I) I.SA2.endLab :=
    bank_seg_split3 (XbA_nd I) I.SA1_ends.1 (c0_mem I) (c1_mem I) I.SA2_ends.2
      (by rw [idxOf_c0]; exact le_max_right _ _) (by rw [idxOf_c0, idxOf_c1]; exact le_of_lt I.order_XA)
      (by rw [idxOf_c1]; exact min_le_right _ _)
  have hY : letterSeg (YbA I) I.SA2.startLab I.SA1.endLab =
      letterSeg (YbA I) I.SA2.startLab (c4 I) ++ letterSeg (YbA I) (c4 I) (c5 I) ++
      letterSeg (YbA I) (c5 I) I.SA1.endLab :=
    bank_seg_split3 (YbA_nd I) I.SA2_ends.1 (c4_mem I) (c5_mem I) I.SA1_ends.2
      (by rw [idxOf_c4]; exact le_max_right _ _) (by rw [idxOf_c4, idxOf_c5]; exact le_of_lt I.order_YA)
      (by rw [idxOf_c5]; exact min_le_right _ _)
  rw [farRA_ν_eq I, hX, hY]
  have hre : letterSeg (XbA I) I.SA1.startLab (c0 I) ++ letterSeg (XbA I) (c0 I) (c1 I) ++
      letterSeg (XbA I) (c1 I) I.SA2.endLab ++ I.SA2.nds.reverse.dropLast ++
      (letterSeg (YbA I) I.SA2.startLab (c4 I) ++ letterSeg (YbA I) (c4 I) (c5 I) ++
        letterSeg (YbA I) (c5 I) I.SA1.endLab) ++ I.SA1.nds.reverse.dropLast =
      letterSeg (XbA I) I.SA1.startLab (c0 I) ++
        (letterSeg (XbA I) (c0 I) (c1 I) ++
         (letterSeg (XbA I) (c1 I) I.SA2.endLab ++ I.SA2.nds.reverse.dropLast ++ letterSeg (YbA I) I.SA2.startLab (c4 I)) ++
         letterSeg (YbA I) (c4 I) (c5 I) ++
         (letterSeg (YbA I) (c5 I) I.SA1.endLab ++ I.SA1.nds.reverse.dropLast)) := by simp [List.append_assoc]
  rw [hre, List.rotate_append_length_eq, ← cons_sX1, ← cons_sY1, ← cons_sR1]
  have hL1 := cons_sL1 I
  have htail : [c0 I] ++ sX1 I ++ ([c1 I] ++ sR1 I) ++ ([c4 I] ++ sY1 I) ++
      (letterSeg (YbA I) (c5 I) I.SA1.endLab ++ I.SA1.nds.reverse.dropLast) ++
      letterSeg (XbA I) I.SA1.startLab (c0 I) =
      [c0 I] ++ sX1 I ++ [c1 I] ++ sR1 I ++ [c4 I] ++ sY1 I ++
      (letterSeg (YbA I) (c5 I) I.SA1.endLab ++ I.SA1.nds.reverse.dropLast ++
        letterSeg (XbA I) I.SA1.startLab (c0 I)) := by simp [List.append_assoc]
  rw [htail, ← hL1]; simp [List.append_assoc]

theorem farRB_ν_rotate :
    (farRB I).ν.rotate (letterSeg (XbB I) I.SB1.startLab (c2 I)).length =
      [c2 I] ++ sX2 I ++ [c3 I] ++ sR2 I ++ [c6 I] ++ sY2 I ++ [c7 I] ++ sL2 I := by
  have hX : letterSeg (XbB I) I.SB1.startLab I.SB2.endLab =
      letterSeg (XbB I) I.SB1.startLab (c2 I) ++ letterSeg (XbB I) (c2 I) (c3 I) ++
      letterSeg (XbB I) (c3 I) I.SB2.endLab :=
    bank_seg_split3 (XbB_nd I) I.SB1_ends.1 (c2_mem I) (c3_mem I) I.SB2_ends.2
      (by rw [idxOf_c2]; exact le_max_right _ _) (by rw [idxOf_c2, idxOf_c3]; exact le_of_lt I.order_XB)
      (by rw [idxOf_c3]; exact min_le_right _ _)
  have hY : letterSeg (YbB I) I.SB2.startLab I.SB1.endLab =
      letterSeg (YbB I) I.SB2.startLab (c6 I) ++ letterSeg (YbB I) (c6 I) (c7 I) ++
      letterSeg (YbB I) (c7 I) I.SB1.endLab :=
    bank_seg_split3 (YbB_nd I) I.SB2_ends.1 (c6_mem I) (c7_mem I) I.SB1_ends.2
      (by rw [idxOf_c6]; exact le_max_right _ _) (by rw [idxOf_c6, idxOf_c7]; exact le_of_lt I.order_YB)
      (by rw [idxOf_c7]; exact min_le_right _ _)
  rw [farRB_ν_eq I, hX, hY]
  have hre : letterSeg (XbB I) I.SB1.startLab (c2 I) ++ letterSeg (XbB I) (c2 I) (c3 I) ++
      letterSeg (XbB I) (c3 I) I.SB2.endLab ++ I.SB2.nds.reverse.dropLast ++
      (letterSeg (YbB I) I.SB2.startLab (c6 I) ++ letterSeg (YbB I) (c6 I) (c7 I) ++
        letterSeg (YbB I) (c7 I) I.SB1.endLab) ++ I.SB1.nds.reverse.dropLast =
      letterSeg (XbB I) I.SB1.startLab (c2 I) ++
        (letterSeg (XbB I) (c2 I) (c3 I) ++
         (letterSeg (XbB I) (c3 I) I.SB2.endLab ++ I.SB2.nds.reverse.dropLast ++ letterSeg (YbB I) I.SB2.startLab (c6 I)) ++
         letterSeg (YbB I) (c6 I) (c7 I) ++
         (letterSeg (YbB I) (c7 I) I.SB1.endLab ++ I.SB1.nds.reverse.dropLast)) := by simp [List.append_assoc]
  rw [hre, List.rotate_append_length_eq, ← cons_sX2, ← cons_sY2, ← cons_sR2]
  have hL2 := cons_sL2 I
  have htail : [c2 I] ++ sX2 I ++ ([c3 I] ++ sR2 I) ++ ([c6 I] ++ sY2 I) ++
      (letterSeg (YbB I) (c7 I) I.SB1.endLab ++ I.SB1.nds.reverse.dropLast) ++
      letterSeg (XbB I) I.SB1.startLab (c2 I) =
      [c2 I] ++ sX2 I ++ [c3 I] ++ sR2 I ++ [c6 I] ++ sY2 I ++
      (letterSeg (YbB I) (c7 I) I.SB1.endLab ++ I.SB1.nds.reverse.dropLast ++
        letterSeg (XbB I) I.SB1.startLab (c2 I)) := by simp [List.append_assoc]
  rw [htail, ← hL2]; simp [List.append_assoc]

/-! ## Matching `f_open` with `(ft I).reverse` -/

private theorem chord_head_eq {M : NodeMap} {f : Fin M.F} {Ω : List ℕ} (ch : LetterChord M f Ω) :
    [ch.endLab] ++ ch.nds.reverse.dropLast.tail = ch.nds.reverse.dropLast ∧
    [ch.startLab] ++ ch.nds.dropLast.tail = ch.nds.dropLast := by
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
    have h0 : ch.nds.dropLast[0]'hpos = ch.startLab := by rw [List.getElem_dropLast]; exact ch.hfirst
    simp only [hhd, List.getElem_cons_zero] at h0; subst h0; rw [hhd]; simp

private theorem rev_chain_step {A B Q1 Q2 : List ℕ} {x y z : ℕ}
    (h1 : (A ++ [y]).reverse = Q1 ++ [x]) (h2 : (B ++ [z]).reverse = Q2 ++ [y]) :
    ((A ++ B) ++ [z]).reverse = Q2 ++ Q1 ++ [x] := by
  have h1' : [y] ++ A.reverse = Q1 ++ [x] := by simpa using h1
  rw [List.append_assoc, List.reverse_append, List.reverse_append,
    show B.reverse = B.reverse from rfl]
  have h2' : [z] ++ B.reverse = Q2 ++ [y] := by simpa using h2
  have : [z] ++ B.reverse ++ A.reverse = Q2 ++ Q1 ++ [x] := by
    rw [h2', List.append_assoc, h1', ← List.append_assoc]
  simpa [List.append_assoc] using this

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
  have hG1_rev : [c2 I] ++ (sG1 I).reverse =
      letterSeg (XbB I) (c2 I) I.W1.startLab ++ I.W1.nds.dropLast ++ letterSeg (XbA I) I.W1.endLab (c1 I) := by
    have h := chord_seg_reverse I.W1 (XbA_nd I) (XbB_nd I) hc1 hc2 hW1e hW1s
    rw [← cons_sG1] at h; rw [show ([c1 I] ++ sG1 I ++ [c2 I]).reverse = [c2 I] ++ (sG1 I).reverse ++ [c1 I] by simp] at h
    exact List.append_cancel_right h
  have hG2_rev : [c4 I] ++ (sG2 I).reverse =
      letterSeg (YbA I) (c4 I) I.W2.startLab ++ I.W2.nds.dropLast ++ letterSeg (XbB I) I.W2.endLab (c3 I) := by
    have h := chord_seg_reverse I.W2 (XbB_nd I) (YbA_nd I) hc3 hc4 hW2e hW2s
    rw [← cons_sG2] at h; rw [show ([c3 I] ++ sG2 I ++ [c4 I]).reverse = [c4 I] ++ (sG2 I).reverse ++ [c3 I] by simp] at h
    exact List.append_cancel_right h
  have hG3_rev : [c6 I] ++ (sG3 I).reverse =
      letterSeg (YbB I) (c6 I) I.W3.startLab ++ I.W3.nds.dropLast ++ letterSeg (YbA I) I.W3.endLab (c5 I) := by
    have h := chord_seg_reverse I.W3 (YbA_nd I) (YbB_nd I) hc5 hc6 hW3e hW3s
    rw [← cons_sG3] at h; rw [show ([c5 I] ++ sG3 I ++ [c6 I]).reverse = [c6 I] ++ (sG3 I).reverse ++ [c5 I] by simp] at h
    exact List.append_cancel_right h
  have hG4_rev : [c0 I] ++ (sG4 I).reverse =
      letterSeg (XbA I) (c0 I) I.W4.startLab ++ I.W4.nds.dropLast ++ letterSeg (YbB I) I.W4.endLab (c7 I) := by
    have h := chord_seg_reverse I.W4 (YbB_nd I) (XbA_nd I) hc7 hc0 hW4e hW4s
    rw [← cons_sG4] at h; rw [show ([c7 I] ++ sG4 I ++ [c0 I]).reverse = [c0 I] ++ (sG4 I).reverse ++ [c7 I] by simp] at h
    exact List.append_cancel_right h
  let fop := [c1 I] ++ sR1 I ++ [c4 I] ++ (sG2 I).reverse ++ [c3 I] ++ sR2 I ++ [c6 I] ++ (sG3 I).reverse ++
      [c5 I] ++ sL1 I ++ [c0 I] ++ (sG4 I).reverse ++ [c7 I] ++ sL2 I ++ [c2 I] ++ (sG1 I).reverse
  let target :=
    I.SA2.nds.reverse.dropLast ++ letterSeg (YbA I) I.SA2.startLab I.W2.startLab ++
    I.W2.nds.dropLast ++ letterSeg (XbB I) I.W2.endLab I.SB2.endLab ++
    I.SB2.nds.reverse.dropLast ++ letterSeg (YbB I) I.SB2.startLab I.W3.startLab ++
    I.W3.nds.dropLast ++ letterSeg (YbA I) I.W3.endLab I.SA1.endLab ++
    I.SA1.nds.reverse.dropLast ++ letterSeg (XbA I) I.SA1.startLab I.W4.startLab ++
    I.W4.nds.dropLast ++ letterSeg (YbB I) I.W4.endLab I.SB1.endLab ++
    I.SB1.nds.reverse.dropLast ++ letterSeg (XbB I) I.SB1.startLab I.W1.startLab ++
    I.W1.nds.dropLast ++ letterSeg (XbA I) I.W1.endLab I.SA2.endLab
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
    have hre2 : I.SA2.nds.reverse.dropLast ++ letterSeg (YbA I) I.SA2.startLab I.W2.startLab ++
        I.W2.nds.dropLast ++ letterSeg (XbB I) I.W2.endLab I.SB2.endLab ++
        I.SB2.nds.reverse.dropLast ++ letterSeg (YbB I) I.SB2.startLab I.W3.startLab ++
        I.W3.nds.dropLast ++ letterSeg (YbA I) I.W3.endLab I.SA1.endLab ++
        I.SA1.nds.reverse.dropLast ++ letterSeg (XbA I) I.SA1.startLab I.W4.startLab ++
        I.W4.nds.dropLast ++ letterSeg (YbB I) I.W4.endLab I.SB1.endLab ++
        I.SB1.nds.reverse.dropLast ++ letterSeg (XbB I) I.SB1.startLab I.W1.startLab ++
        I.W1.nds.dropLast ++ letterSeg (XbA I) I.W1.endLab (c1 I) ++
        letterSeg (XbA I) (c1 I) I.SA2.endLab =
      I.SA2.nds.reverse.dropLast ++ letterSeg (YbA I) I.SA2.startLab I.W2.startLab ++
        I.W2.nds.dropLast ++ letterSeg (XbB I) I.W2.endLab I.SB2.endLab ++
        I.SB2.nds.reverse.dropLast ++ letterSeg (YbB I) I.SB2.startLab I.W3.startLab ++
        I.W3.nds.dropLast ++ letterSeg (YbA I) I.W3.endLab I.SA1.endLab ++
        I.SA1.nds.reverse.dropLast ++ letterSeg (XbA I) I.SA1.startLab I.W4.startLab ++
        I.W4.nds.dropLast ++ letterSeg (YbB I) I.W4.endLab I.SB1.endLab ++
        I.SB1.nds.reverse.dropLast ++ letterSeg (XbB I) I.SB1.startLab I.W1.startLab ++
        I.W1.nds.dropLast ++ (letterSeg (XbA I) I.W1.endLab (c1 I) ++ letterSeg (XbA I) (c1 I) I.SA2.endLab) := by
      simp [List.append_assoc]
    rw [hre2, letterSeg_via_endpoint (c1_eq_or I)]
  -- Reverse `ft` via 7 `rev_chain_step` calls on the 8 chord+seg blocks:
  have h1 := chord_seg_reverse I.W1 (XbA_nd I) (XbB_nd I) hW1e hSB1s hW1e hW1s
  have h2 := chord_fwd_seg_reverse I.SB1 (XbB_nd I) (YbB_nd I) hSB1s hW4e hSB1s hSB1e
  have h3 := chord_seg_reverse I.W4 (YbB_nd I) (XbA_nd I) hW4e hSA1s hW4e hW4s
  have h4 := chord_fwd_seg_reverse I.SA1 (XbA_nd I) (YbA_nd I) hSA1s hW3e hSA1s hSA1e
  have h5 := chord_seg_reverse I.W3 (YbA_nd I) (YbB_nd I) hW3e hSB2s hW3e hW3s
  have h6 := chord_fwd_seg_reverse I.SB2 (YbB_nd I) (XbB_nd I) hSB2s hW2e hSB2s hSB2e
  have h7 := chord_seg_reverse I.W2 (XbB_nd I) (YbA_nd I) hW2e hSA2s hW2e hW2s
  have h8 := chord_fwd_seg_reverse I.SA2 (YbA_nd I) (XbA_nd I) hSA2s hW1e hSA2s hSA2e
  simp only [letterSeg_self, List.nil_append, List.append_nil] at h1 h2 h3 h4 h5 h6 h7 h8
  have h12 := rev_chain_step h1 h2
  have h123 := rev_chain_step h12 h3
  have h1234 := rev_chain_step h123 h4
  have h12345 := rev_chain_step h1234 h5
  have h123456 := rev_chain_step h12345 h6
  have h1234567 := rev_chain_step h123456 h7
  have h12345678 := rev_chain_step h1234567 h8
  have hft_hd : [I.W1.endLab] ++ (ft I).tail = ft I := by
    unfold ft letterHandleFt; rw [← (chord_head_eq I.W1).1]; simp [List.append_assoc]
  have hft_rot1 : (ft I).rotate 1 = (ft I).tail ++ [I.W1.endLab] := by
    conv_lhs => rw [← hft_hd]; exact List.rotate_append_length_eq [I.W1.endLab] (ft I).tail
  have hft_rev : ((ft I).rotate 1).reverse = letterSeg (XbA I) I.W1.endLab I.SA2.endLab ++
      I.SA2.nds.reverse.dropLast ++ letterSeg (YbA I) I.SA2.startLab I.W2.startLab ++
      I.W2.nds.dropLast ++ letterSeg (XbB I) I.W2.endLab I.SB2.endLab ++
      I.SB2.nds.reverse.dropLast ++ letterSeg (YbB I) I.SB2.startLab I.W3.startLab ++
      I.W3.nds.dropLast ++ letterSeg (YbA I) I.W3.endLab I.SA1.endLab ++
      I.SA1.nds.reverse.dropLast ++ letterSeg (XbA I) I.SA1.startLab I.W4.startLab ++
      I.W4.nds.dropLast ++ letterSeg (YbB I) I.W4.endLab I.SB1.endLab ++
      I.SB1.nds.reverse.dropLast ++ letterSeg (XbB I) I.SB1.startLab I.W1.startLab ++
      I.W1.nds.dropLast := by
    have hbig : ([I.W1.endLab] ++ (ft I).rotate 1).reverse =
        (letterSeg (XbA I) I.W1.endLab I.SA2.endLab ++
          I.SA2.nds.reverse.dropLast ++ letterSeg (YbA I) I.SA2.startLab I.W2.startLab ++
          I.W2.nds.dropLast ++ letterSeg (XbB I) I.W2.endLab I.SB2.endLab ++
          I.SB2.nds.reverse.dropLast ++ letterSeg (YbB I) I.SB2.startLab I.W3.startLab ++
          I.W3.nds.dropLast ++ letterSeg (YbA I) I.W3.endLab I.SA1.endLab ++
          I.SA1.nds.reverse.dropLast ++ letterSeg (XbA I) I.SA1.startLab I.W4.startLab ++
          I.W4.nds.dropLast ++ letterSeg (YbB I) I.W4.endLab I.SB1.endLab ++
          I.SB1.nds.reverse.dropLast ++ letterSeg (XbB I) I.SB1.startLab I.W1.startLab ++
          I.W1.nds.dropLast) ++ [I.W1.endLab] := by
      rw [hft_rot1, ← List.append_assoc, hft_hd]
      simpa [ft, letterHandleFt, List.append_assoc] using h12345678
    rw [List.reverse_append, List.reverse_singleton] at hbig
    exact List.append_cancel_right hbig
  have hpos : 0 < (ft I).length := by
    unfold ft letterHandleFt; simp only [List.length_append, List.length_dropLast, List.length_reverse, I.W1.hlen]
    have := I.W1.hΦ; wr_omega
  have hrev_rot : ((ft I).rotate 1).reverse = (ft I).reverse.rotate ((ft I).length - 1) := by
    rcases List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hpos) with ⟨hd, tl, heq⟩
    rw [heq]; simp only [List.length_cons, Nat.add_sub_cancel]
    rw [show (hd :: tl).rotate 1 = tl ++ [hd] from List.rotate_append_length_eq [hd] tl,
      List.reverse_append, List.reverse_singleton, List.reverse_cons]
    have hlen_tl : tl.reverse.length = tl.length := List.length_reverse
    rw [← hlen_tl, List.rotate_append_length_eq]
  have htarget_eq : ((ft I).rotate 1).reverse.rotate (letterSeg (XbA I) I.W1.endLab I.SA2.endLab).length = target := by
    rw [hft_rev]
    have hre : letterSeg (XbA I) I.W1.endLab I.SA2.endLab ++
          I.SA2.nds.reverse.dropLast ++ letterSeg (YbA I) I.SA2.startLab I.W2.startLab ++
          I.W2.nds.dropLast ++ letterSeg (XbB I) I.W2.endLab I.SB2.endLab ++
          I.SB2.nds.reverse.dropLast ++ letterSeg (YbB I) I.SB2.startLab I.W3.startLab ++
          I.W3.nds.dropLast ++ letterSeg (YbA I) I.W3.endLab I.SA1.endLab ++
          I.SA1.nds.reverse.dropLast ++ letterSeg (XbA I) I.SA1.startLab I.W4.startLab ++
          I.W4.nds.dropLast ++ letterSeg (YbB I) I.W4.endLab I.SB1.endLab ++
          I.SB1.nds.reverse.dropLast ++ letterSeg (XbB I) I.SB1.startLab I.W1.startLab ++
          I.W1.nds.dropLast =
        letterSeg (XbA I) I.W1.endLab I.SA2.endLab ++
          (I.SA2.nds.reverse.dropLast ++ letterSeg (YbA I) I.SA2.startLab I.W2.startLab ++
          I.W2.nds.dropLast ++ letterSeg (XbB I) I.W2.endLab I.SB2.endLab ++
          I.SB2.nds.reverse.dropLast ++ letterSeg (YbB I) I.SB2.startLab I.W3.startLab ++
          I.W3.nds.dropLast ++ letterSeg (YbA I) I.W3.endLab I.SA1.endLab ++
          I.SA1.nds.reverse.dropLast ++ letterSeg (XbA I) I.SA1.startLab I.W4.startLab ++
          I.W4.nds.dropLast ++ letterSeg (YbB I) I.W4.endLab I.SB1.endLab ++
          I.SB1.nds.reverse.dropLast ++ letterSeg (XbB I) I.SB1.startLab I.W1.startLab ++
          I.W1.nds.dropLast) := by simp [List.append_assoc]
    rw [hre, List.rotate_append_length_eq]
  let k1 := (letterSeg (XbA I) (c1 I) I.SA2.endLab).length
  let k2 := ((ft I).length - 1) + (letterSeg (XbA I) I.W1.endLab I.SA2.endLab).length
  have hk1_le : k1 ≤ fop.length := by
    have h1' := congrArg List.length (cons_sR1 I)
    simp only [List.length_append, List.length_singleton] at h1'
    simp only [k1, fop, List.length_append, List.length_singleton]; wr_omega
  refine ⟨k2 + (fop.length - k1), ?_⟩
  rw [← List.rotate_rotate]
  have h2' : (ft I).reverse.rotate k2 = target := by
    dsimp only [k2]; rw [← List.rotate_rotate, ← hrev_rot, htarget_eq]
  rw [h2', ← hfop_rot, List.rotate_rotate, show k1 + (fop.length - k1) = fop.length by wr_omega,
    List.rotate_length]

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
  have hseg : ∀ {a b : ℕ} {mid : List ℕ} (hndB : ([a] ++ mid ++ [b]).Nodup) (hndM : mid.Nodup)
      {p q : ℕ} (hp : p ∈ mid) (hq : q ∈ mid) (hlt : mid.idxOf p < mid.idxOf q),
      v ∈ letterSeg ([a] ++ mid ++ [b]) p q → v ∈ mid ∧ mid.idxOf p ≤ mid.idxOf v ∧ mid.idxOf v ≤ mid.idxOf q := by
    intro a b mid hndB hndM p q hp hq hlt hvseg
    rw [letterSeg_pad hndB hp hq, mem_letterSeg_iff hndM hp hq] at hvseg
    rcases hvseg.2 with ⟨_, h1, h2⟩ | ⟨hgt, _⟩
    · exact ⟨hvseg.1, h1, le_of_lt h2⟩
    · wr_omega
  have hch : ∀ {ch : LetterChord I.Ma.M I.fa I.Ωa}, v ∈ ch.nds.reverse.dropLast →
      v = ch.startLab ∨ v = ch.endLab := fun {ch} hvc => by
    obtain ⟨k, _, hkeq⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mp (List.dropLast_subset _ hvc))
    by_cases hk0 : k = 0
    · subst hk0; rw [ch.hfirst] at hkeq; exact Or.inl hkeq.symm
    by_cases hkl : k = ch.Φ.length
    · subst hkl; rw [ch.hlast] at hkeq; exact Or.inr hkeq.symm
    · exact absurd (hkeq.symm ▸ hΩ) (ch.hinner k (by wr_omega) (by have := ch.hlen; wr_omega))
  rw [farA_ν_eq I] at hv
  simp only [List.mem_append] at hv
  have hXA : I.inXA.idxOf I.W4.startLab < I.inXA.idxOf I.W1.endLab := by have := I.order_XA; wr_omega
  have hXB : I.inXB.idxOf I.W1.startLab < I.inXB.idxOf I.W2.endLab := by have := I.order_XB; wr_omega
  have hYA : I.inYA.idxOf I.W2.startLab < I.inYA.idxOf I.W3.endLab := by have := I.order_YA; wr_omega
  have hYB : I.inYB.idxOf I.W3.startLab < I.inYB.idxOf I.W4.endLab := by have := I.order_YB; wr_omega
  rcases hv with ((((((h | h) | h) | h) | h) | h) | h) | h
  · exact Or.inl (hseg (XbA_nd I) (inXA_nd I) I.W4_ends.1 I.W1_ends.2 hXA h)
  · rcases hch h with rfl | rfl
    · exact Or.inr (Or.inl ⟨I.W1_ends.1, le_rfl, le_of_lt hXB⟩)
    · exact Or.inl ⟨I.W1_ends.2, le_of_lt hXA, le_rfl⟩
  · exact Or.inr (Or.inl (hseg (XbB_nd I) (inXB_nd I) I.W1_ends.1 I.W2_ends.2 hXB h))
  · rcases hch h with rfl | rfl
    · exact Or.inr (Or.inr (Or.inl ⟨I.W2_ends.1, le_rfl, le_of_lt hYA⟩))
    · exact Or.inr (Or.inl ⟨I.W2_ends.2, le_of_lt hXB, le_rfl⟩)
  · exact Or.inr (Or.inr (Or.inl (hseg (YbA_nd I) (inYA_nd I) I.W2_ends.1 I.W3_ends.2 hYA h)))
  · rcases hch h with rfl | rfl
    · exact Or.inr (Or.inr (Or.inr ⟨I.W3_ends.1, le_rfl, le_of_lt hYB⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨I.W3_ends.2, le_of_lt hYA, le_rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (hseg (YbB_nd I) (inYB_nd I) I.W3_ends.1 I.W4_ends.2 hYB h)))
  · rcases hch h with rfl | rfl
    · exact Or.inl ⟨I.W4_ends.1, le_rfl, le_of_lt hXA⟩
    · exact Or.inr (Or.inr (Or.inr ⟨I.W4_ends.2, le_of_lt hYB, le_rfl⟩))

private theorem mem_rect_far_ν_in_Ω {M : NodeMap} {f : Fin M.F} {Ω inX inY : List ℕ}
    {x1 xR yR y1 : ℕ} {S1 S2 : LetterChord M f Ω} {F : TwoChordFar S2 S1}
    (hν : F.ν = letterSeg ([x1] ++ inX ++ [xR]) S1.startLab S2.endLab ++ S2.nds.reverse.dropLast ++
      letterSeg ([yR] ++ inY ++ [y1]) S2.startLab S1.endLab ++ S1.nds.reverse.dropLast)
    (hXb_nd : ([x1] ++ inX ++ [xR]).Nodup) (hYb_nd : ([yR] ++ inY ++ [y1]).Nodup)
    (hinX_nd : inX.Nodup) (hinY_nd : inY.Nodup)
    (hS1 : S1.startLab ∈ inX ∧ S1.endLab ∈ inY) (hS2 : S2.startLab ∈ inY ∧ S2.endLab ∈ inX)
    (hX : inX.idxOf S1.startLab < inX.idxOf S2.endLab)
    (hY : inY.idxOf S2.startLab < inY.idxOf S1.endLab)
    {v : ℕ} (hv : v ∈ F.ν) (hΩ : v ∈ Ω) :
    (v ∈ inX ∧ inX.idxOf S1.startLab ≤ inX.idxOf v ∧ inX.idxOf v ≤ inX.idxOf S2.endLab) ∨
    (v ∈ inY ∧ inY.idxOf S2.startLab ≤ inY.idxOf v ∧ inY.idxOf v ≤ inY.idxOf S1.endLab) := by
  rw [hν] at hv; simp only [List.mem_append] at hv
  rcases hv with ((h | h) | h) | h
  · rw [letterSeg_pad hXb_nd hS1.1 hS2.2, mem_letterSeg_iff hinX_nd hS1.1 hS2.2] at h
    rcases h.2 with ⟨_, h1, h2⟩ | ⟨hgt, _⟩
    · exact Or.inl ⟨h.1, h1, le_of_lt h2⟩
    · wr_omega
  · obtain ⟨k, _, hkeq⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mp (List.dropLast_subset _ h))
    by_cases hk0 : k = 0
    · subst hk0; rw [S2.hfirst] at hkeq; change S2.startLab = v at hkeq; subst hkeq
      exact Or.inr ⟨hS2.1, le_rfl, le_of_lt hY⟩
    by_cases hkl : k = S2.Φ.length
    · subst hkl; rw [S2.hlast] at hkeq; change S2.endLab = v at hkeq; subst hkeq
      exact Or.inl ⟨hS2.2, le_of_lt hX, le_rfl⟩
    · exact absurd (hkeq.symm ▸ hΩ) (S2.hinner k (by wr_omega) (by have := S2.hlen; wr_omega))
  · rw [letterSeg_pad hYb_nd hS2.1 hS1.2, mem_letterSeg_iff hinY_nd hS2.1 hS1.2] at h
    rcases h.2 with ⟨_, h1, h2⟩ | ⟨hgt, _⟩
    · exact Or.inr ⟨h.1, h1, le_of_lt h2⟩
    · wr_omega
  · obtain ⟨k, _, hkeq⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mp (List.dropLast_subset _ h))
    by_cases hk0 : k = 0
    · subst hk0; rw [S1.hfirst] at hkeq; change S1.startLab = v at hkeq; subst hkeq
      exact Or.inl ⟨hS1.1, le_rfl, le_of_lt hX⟩
    by_cases hkl : k = S1.Φ.length
    · subst hkl; rw [S1.hlast] at hkeq; change S1.endLab = v at hkeq; subst hkeq
      exact Or.inr ⟨hS1.2, le_of_lt hY, le_rfl⟩
    · exact absurd (hkeq.symm ▸ hΩ) (S1.hinner k (by wr_omega) (by have := S1.hlen; wr_omega))

theorem mem_farRA_ν_in_ΩA {v : ℕ} (hv : v ∈ (farRA I).ν) (hΩ : v ∈ I.ΩA) :
    (v ∈ I.inXA ∧ I.inXA.idxOf I.SA1.startLab ≤ I.inXA.idxOf v ∧ I.inXA.idxOf v ≤ I.inXA.idxOf I.SA2.endLab) ∨
    (v ∈ I.inYA ∧ I.inYA.idxOf I.SA2.startLab ≤ I.inYA.idxOf v ∧ I.inYA.idxOf v ≤ I.inYA.idxOf I.SA1.endLab) :=
  mem_rect_far_ν_in_Ω (farRA_ν_eq I) (XbA_nd I) (YbA_nd I) (inXA_nd I) (inYA_nd I)
    I.SA1_ends I.SA2_ends (by have := I.order_XA; wr_omega) (by have := I.order_YA; wr_omega) hv hΩ

theorem mem_farRB_ν_in_ΩB {v : ℕ} (hv : v ∈ (farRB I).ν) (hΩ : v ∈ I.ΩB) :
    (v ∈ I.inXB ∧ I.inXB.idxOf I.SB1.startLab ≤ I.inXB.idxOf v ∧ I.inXB.idxOf v ≤ I.inXB.idxOf I.SB2.endLab) ∨
    (v ∈ I.inYB ∧ I.inYB.idxOf I.SB2.startLab ≤ I.inYB.idxOf v ∧ I.inYB.idxOf v ≤ I.inYB.idxOf I.SB1.endLab) :=
  mem_rect_far_ν_in_Ω (farRB_ν_eq I) (XbB_nd I) (YbB_nd I) (inXB_nd I) (inYB_nd I)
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
    have hmove : ∀ (A B C : List ℕ), (A ++ B ++ C).Perm (B ++ A ++ C) := fun A B C =>
      (List.perm_append_comm (l₁ := A) (l₂ := B)).append_right C
    have p1 : outerFlat.Perm ([c0 I] ++ sX1 I ++ [c1 I, c2 I, c3 I, c4 I, c5 I, c6 I, c7 I] ++
        sG1 I ++ sX2 I ++ sG2 I ++ sY1 I ++ sG3 I ++ sY2 I ++ sG4 I) := by
      simpa [outerFlat, List.append_assoc] using (hmove [c1 I, c2 I, c3 I, c4 I, c5 I, c6 I, c7 I] (sX1 I)
        (sG1 I ++ sX2 I ++ sG2 I ++ sY1 I ++ sG3 I ++ sY2 I ++ sG4 I)).append_left [c0 I]
    have p2 : ([c0 I] ++ sX1 I ++ [c1 I, c2 I, c3 I, c4 I, c5 I, c6 I, c7 I] ++
        sG1 I ++ sX2 I ++ sG2 I ++ sY1 I ++ sG3 I ++ sY2 I ++ sG4 I).Perm
        ([c0 I] ++ sX1 I ++ [c1 I] ++ sG1 I ++ [c2 I, c3 I, c4 I, c5 I, c6 I, c7 I] ++
        sX2 I ++ sG2 I ++ sY1 I ++ sG3 I ++ sY2 I ++ sG4 I) := by
      simpa [List.append_assoc] using (hmove [c2 I, c3 I, c4 I, c5 I, c6 I, c7 I] (sG1 I)
        (sX2 I ++ sG2 I ++ sY1 I ++ sG3 I ++ sY2 I ++ sG4 I)).append_left ([c0 I] ++ sX1 I ++ [c1 I])
    have p3 : ([c0 I] ++ sX1 I ++ [c1 I] ++ sG1 I ++ [c2 I, c3 I, c4 I, c5 I, c6 I, c7 I] ++
        sX2 I ++ sG2 I ++ sY1 I ++ sG3 I ++ sY2 I ++ sG4 I).Perm
        ([c0 I] ++ sX1 I ++ [c1 I] ++ sG1 I ++ [c2 I] ++ sX2 I ++ [c3 I, c4 I, c5 I, c6 I, c7 I] ++
        sG2 I ++ sY1 I ++ sG3 I ++ sY2 I ++ sG4 I) := by
      simpa [List.append_assoc] using (hmove [c3 I, c4 I, c5 I, c6 I, c7 I] (sX2 I)
        (sG2 I ++ sY1 I ++ sG3 I ++ sY2 I ++ sG4 I)).append_left ([c0 I] ++ sX1 I ++ [c1 I] ++ sG1 I ++ [c2 I])
    have p4 : ([c0 I] ++ sX1 I ++ [c1 I] ++ sG1 I ++ [c2 I] ++ sX2 I ++ [c3 I, c4 I, c5 I, c6 I, c7 I] ++
        sG2 I ++ sY1 I ++ sG3 I ++ sY2 I ++ sG4 I).Perm
        ([c0 I] ++ sX1 I ++ [c1 I] ++ sG1 I ++ [c2 I] ++ sX2 I ++ [c3 I] ++ sG2 I ++ [c4 I, c5 I, c6 I, c7 I] ++
        sY1 I ++ sG3 I ++ sY2 I ++ sG4 I) := by
      simpa [List.append_assoc] using (hmove [c4 I, c5 I, c6 I, c7 I] (sG2 I)
        (sY1 I ++ sG3 I ++ sY2 I ++ sG4 I)).append_left ([c0 I] ++ sX1 I ++ [c1 I] ++ sG1 I ++ [c2 I] ++ sX2 I ++ [c3 I])
    have p5 : ([c0 I] ++ sX1 I ++ [c1 I] ++ sG1 I ++ [c2 I] ++ sX2 I ++ [c3 I] ++ sG2 I ++ [c4 I, c5 I, c6 I, c7 I] ++
        sY1 I ++ sG3 I ++ sY2 I ++ sG4 I).Perm
        ([c0 I] ++ sX1 I ++ [c1 I] ++ sG1 I ++ [c2 I] ++ sX2 I ++ [c3 I] ++ sG2 I ++ [c4 I] ++ sY1 I ++ [c5 I, c6 I, c7 I] ++
        sG3 I ++ sY2 I ++ sG4 I) := by
      simpa [List.append_assoc] using (hmove [c5 I, c6 I, c7 I] (sY1 I)
        (sG3 I ++ sY2 I ++ sG4 I)).append_left ([c0 I] ++ sX1 I ++ [c1 I] ++ sG1 I ++ [c2 I] ++ sX2 I ++ [c3 I] ++ sG2 I ++ [c4 I])
    have p6 : ([c0 I] ++ sX1 I ++ [c1 I] ++ sG1 I ++ [c2 I] ++ sX2 I ++ [c3 I] ++ sG2 I ++ [c4 I] ++ sY1 I ++ [c5 I, c6 I, c7 I] ++
        sG3 I ++ sY2 I ++ sG4 I).Perm
        ([c0 I] ++ sX1 I ++ [c1 I] ++ sG1 I ++ [c2 I] ++ sX2 I ++ [c3 I] ++ sG2 I ++ [c4 I] ++ sY1 I ++ [c5 I] ++ sG3 I ++ [c6 I, c7 I] ++
        sY2 I ++ sG4 I) := by
      simpa [List.append_assoc] using (hmove [c6 I, c7 I] (sG3 I)
        (sY2 I ++ sG4 I)).append_left ([c0 I] ++ sX1 I ++ [c1 I] ++ sG1 I ++ [c2 I] ++ sX2 I ++ [c3 I] ++ sG2 I ++ [c4 I] ++ sY1 I ++ [c5 I])
    have p7 : ([c0 I] ++ sX1 I ++ [c1 I] ++ sG1 I ++ [c2 I] ++ sX2 I ++ [c3 I] ++ sG2 I ++ [c4 I] ++ sY1 I ++ [c5 I] ++ sG3 I ++ [c6 I, c7 I] ++
        sY2 I ++ sG4 I).Perm
        ([c0 I] ++ sX1 I ++ [c1 I] ++ sG1 I ++ [c2 I] ++ sX2 I ++ [c3 I] ++ sG2 I ++ [c4 I] ++ sY1 I ++ [c5 I] ++ sG3 I ++ [c6 I] ++ sY2 I ++ [c7 I] ++ sG4 I) := by
      simpa [List.append_assoc] using (hmove [c7 I] (sY2 I) (sG4 I)).append_left
        ([c0 I] ++ sX1 I ++ [c1 I] ++ sG1 I ++ [c2 I] ++ sX2 I ++ [c3 I] ++ sG2 I ++ [c4 I] ++ sY1 I ++ [c5 I] ++ sG3 I ++ [c6 I])
    exact p1.trans (p2.trans (p3.trans (p4.trans (p5.trans (p6.trans p7)))))
  have hleft_nd : outerFlat.Nodup := hperm.nodup_iff.mpr houter_nd
  have hRL1_nd : (sR1 I ++ sL1 I).Nodup :=
    ((List.sublist_append_right ([c0 I] ++ sX1 I ++ [c1 I]) (sR1 I)).append
      (List.sublist_append_right ([c4 I] ++ sY1 I ++ [c5 I]) (sL1 I))).nodup
      (by simpa [List.append_assoc] using hrect1_nd)
  have hRL2_nd : (sR2 I ++ sL2 I).Nodup :=
    ((List.sublist_append_right ([c2 I] ++ sX2 I ++ [c3 I]) (sR2 I)).append
      (List.sublist_append_right ([c6 I] ++ sY2 I ++ [c7 I]) (sL2 I))).nodup
      (by simpa [List.append_assoc] using hrect2_nd)
  have hmem_seg_closed : ∀ {mid : List ℕ} {i0 i1 : ℕ}
      (h01 : i0 < i1) (h1lt : i1 < mid.length)
      {v : ℕ} (hv : v ∈ mid) (hlo : i0 ≤ mid.idxOf v) (hhi : mid.idxOf v ≤ i1),
      v ∈ [mid[i0]'(Nat.lt_trans h01 h1lt)] ++ (mid.drop (i0 + 1)).take (i1 - i0 - 1) ++ [mid[i1]'h1lt] := by
    intro mid i0 i1 h01 h1lt v hv hlo hhi
    have hvlt := List.idxOf_lt_length_of_mem hv
    rcases eq_or_lt_of_le hlo with heq0 | hlt0
    · have : v = mid[i0]'(Nat.lt_trans h01 h1lt) :=
        (List.getElem_idxOf hvlt).symm.trans (by congr 1; exact heq0.symm)
      simp [this]
    · rcases eq_or_lt_of_le hhi with heq1 | hlt1
      · have : v = mid[i1]'h1lt :=
          (List.getElem_idxOf hvlt).symm.trans (by congr 1)
        simp [this]
      · refine List.mem_append_left _ (List.mem_append_right _ ?_)
        rw [List.mem_iff_getElem]
        refine ⟨mid.idxOf v - (i0 + 1), by simp; wr_omega, ?_⟩
        rw [List.getElem_take, List.getElem_drop]
        exact (show mid[i0 + 1 + (mid.idxOf v - (i0 + 1))]'_ = mid[mid.idxOf v]'hvlt by
          congr 1; wr_omega).trans (List.getElem_idxOf hvlt)
  have hdisj_outer_RL1 : ∀ v ∈ outerFlat, v ∉ sR1 I ++ sL1 I := by
    intro v hvL hvR
    have hvA : v ∈ (farA I).ν := by
      rw [← List.mem_rotate (n := (letterSeg (XbA I) I.W4.startLab (c0 I)).length), farA_ν_rotate I]
      exact hperm.subset hvL
    have hvRA : v ∈ (farRA I).ν := by
      rw [← List.mem_rotate (n := (letterSeg (XbA I) I.SA1.startLab (c0 I)).length), farRA_ν_rotate I]
      rcases List.mem_append.mp hvR with h | h <;> simp [h]
    have hsh := I.shared_A v (Or.inl (mem_farA_ν_isNode I hvA)) (Or.inl (mem_farRA_ν_isNode I hvRA))
    have hΩa : v ∈ I.Ωa := by
      rw [← List.mem_rotate (n := I.shift), I.Ωa_eq]
      simp only [List.mem_append, List.mem_singleton] at hsh
      rcases hsh with ((((rfl | h) | rfl) | rfl) | h) | rfl <;> simp [*]
    have hΩA : v ∈ I.ΩA := by
      rw [I.ΩA_eq]
      simp only [List.mem_append, List.mem_singleton] at hsh
      rcases hsh with ((((rfl | h) | rfl) | rfl) | h) | rfl <;> simp [*]
    have hA := mem_farA_ν_in_Ωa I hvA hΩa
    have hR := mem_farRA_ν_in_ΩA I hvRA hΩA
    have hv_common : v ∈ ([c0 I] ++ sX1 I ++ [c1 I]) ++ ([c4 I] ++ sY1 I ++ [c5 I]) := by
      rcases hR with ⟨hx, hx1, hx2⟩ | ⟨hy, hy1, hy2⟩
      · rcases hA with ⟨_, ha1, ha2⟩ | ⟨hb, _, _⟩ | ⟨hb, _, _⟩ | ⟨hb, _, _⟩
        · exact List.mem_append_left _ (hmem_seg_closed I.order_XA (iXA1_lt I)
            hx (by wr_omega) (by wr_omega))
        · exact absurd hb (inXA_disj_inXB I hx)
        · exact absurd hb (inXA_disj_inYA I hx)
        · exact absurd hb (inXA_disj_inYB I hx)
      · rcases hA with ⟨hb, _, _⟩ | ⟨hb, _, _⟩ | ⟨_, ha1, ha2⟩ | ⟨hb, _, _⟩
        · exact absurd hy (inXA_disj_inYA I hb)
        · exact absurd hy (inXB_disj_inYA I hb)
        · exact List.mem_append_right _ (hmem_seg_closed I.order_YA (iYA1_lt I)
            hy (by wr_omega) (by wr_omega))
        · exact absurd hb (inYA_disj_inYB I hy)
    have hrp : (([c0 I] ++ sX1 I ++ [c1 I]) ++ ([c4 I] ++ sY1 I ++ [c5 I]) ++ (sR1 I ++ sL1 I)).Perm
        ([c0 I] ++ sX1 I ++ [c1 I] ++ sR1 I ++ [c4 I] ++ sY1 I ++ [c5 I] ++ sL1 I) := by
      have h1 := (List.perm_append_comm (l₁ := [c4 I] ++ sY1 I ++ [c5 I]) (l₂ := sR1 I)).append_left ([c0 I] ++ sX1 I ++ [c1 I])
      simpa [List.append_assoc] using h1.append_right (sL1 I)
    exact (List.nodup_append.mp (hrp.nodup_iff.mpr hrect1_nd)).2.2 v hv_common v hvR rfl
  have hdisj_outer_RL2 : ∀ v ∈ outerFlat, v ∉ sR2 I ++ sL2 I := by
    intro v hvL hvR
    have hvA : v ∈ (farA I).ν := by
      rw [← List.mem_rotate (n := (letterSeg (XbA I) I.W4.startLab (c0 I)).length), farA_ν_rotate I]
      exact hperm.subset hvL
    have hvRB : v ∈ (farRB I).ν := by
      rw [← List.mem_rotate (n := (letterSeg (XbB I) I.SB1.startLab (c2 I)).length), farRB_ν_rotate I]
      rcases List.mem_append.mp hvR with h | h <;> simp [h]
    have hsh := I.shared_B v (Or.inl (mem_farA_ν_isNode I hvA)) (Or.inl (mem_farRB_ν_isNode I hvRB))
    have hΩa : v ∈ I.Ωa := by
      rw [← List.mem_rotate (n := I.shift), I.Ωa_eq]
      simp only [List.mem_append, List.mem_singleton] at hsh
      rcases hsh with ((((rfl | h) | rfl) | rfl) | h) | rfl <;> simp [*]
    have hΩB : v ∈ I.ΩB := by
      rw [I.ΩB_eq]
      simp only [List.mem_append, List.mem_singleton] at hsh
      rcases hsh with ((((rfl | h) | rfl) | rfl) | h) | rfl <;> simp [*]
    have hA := mem_farA_ν_in_Ωa I hvA hΩa
    have hR := mem_farRB_ν_in_ΩB I hvRB hΩB
    have hv_common : v ∈ ([c2 I] ++ sX2 I ++ [c3 I]) ++ ([c6 I] ++ sY2 I ++ [c7 I]) := by
      rcases hR with ⟨hx, hx1, hx2⟩ | ⟨hy, hy1, hy2⟩
      · rcases hA with ⟨hb, _, _⟩ | ⟨_, ha1, ha2⟩ | ⟨hb, _, _⟩ | ⟨hb, _, _⟩
        · exact absurd hx (inXA_disj_inXB I hb)
        · exact List.mem_append_left _ (hmem_seg_closed I.order_XB (iXB1_lt I)
            hx (by wr_omega) (by wr_omega))
        · exact absurd hb (inXB_disj_inYA I hx)
        · exact absurd hb (inXB_disj_inYB I hx)
      · rcases hA with ⟨hb, _, _⟩ | ⟨hb, _, _⟩ | ⟨hb, _, _⟩ | ⟨_, ha1, ha2⟩
        · exact absurd hy (inXA_disj_inYB I hb)
        · exact absurd hy (inXB_disj_inYB I hb)
        · exact absurd hy (inYA_disj_inYB I hb)
        · exact List.mem_append_right _ (hmem_seg_closed I.order_YB (iYB1_lt I)
            hy (by wr_omega) (by wr_omega))
    have hrp : (([c2 I] ++ sX2 I ++ [c3 I]) ++ ([c6 I] ++ sY2 I ++ [c7 I]) ++ (sR2 I ++ sL2 I)).Perm
        ([c2 I] ++ sX2 I ++ [c3 I] ++ sR2 I ++ [c6 I] ++ sY2 I ++ [c7 I] ++ sL2 I) := by
      have h1 := (List.perm_append_comm (l₁ := [c6 I] ++ sY2 I ++ [c7 I]) (l₂ := sR2 I)).append_left ([c2 I] ++ sX2 I ++ [c3 I])
      simpa [List.append_assoc] using h1.append_right (sL2 I)
    exact (List.nodup_append.mp (hrp.nodup_iff.mpr hrect2_nd)).2.2 v hv_common v hvR rfl
  have hdisj_RL1_RL2 : ∀ v ∈ sR1 I ++ sL1 I, v ∉ sR2 I ++ sL2 I := by
    intro v hv1 hv2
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
  refine ⟨⟨hleft_nd, hRL1_nd, fun a ha b hb h => by subst h; exact hdisj_outer_RL1 a ha hb⟩,
    hRL2_nd, fun a ha b hb h => ?_⟩
  subst h
  rcases List.mem_append.mp ha with ha | ha
  · exact hdisj_outer_RL2 a ha hb
  · exact hdisj_RL1_RL2 a ha hb

end

end MinorDecomp.HandleHost
