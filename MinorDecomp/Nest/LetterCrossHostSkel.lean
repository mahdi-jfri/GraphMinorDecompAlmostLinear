module

public import MinorDecomp.Nest.LetterCrossHostGeom
import MinorDecomp.Wram.FastArithHook

/-!
# Skeleton face matching and label distinctness for the crosscap host (Lemma 10.7)

Continuing from `LetterCrossHostGeom`, this file proves:
* `farA_ν_rotate`: a rotation of `I.farA.ν` matches `f_outer` of `crosscapBandSkeleton_full`;
* `farR_ν_rotate`: a rotation of `I.farR.ν` matches `f_rect` of `crosscapBandSkeleton_full`;
* `open_face_eq_ft_reverse`: `f_open` of `crosscapBandSkeleton_full` is a rotation of
  `I.ft.reverse`;
* `skel_nodup`: the combined label list of `crosscapBandSkeleton_full` has no duplicates.
Also provides shared skeleton-matching helpers reused by `LetterHandleHostSkel`.
-/

namespace MinorDecomp

@[expose] public section

/-! ## Shared skeleton-matching helpers (crosscap & handle hosts) -/

theorem letterSkel_bank_seg_split3 {a b : ℕ} {mid : List ℕ} (hnd : ([a] ++ mid ++ [b]).Nodup)
    {p cLo cHi q : ℕ} (hp : p ∈ mid) (hcLo : cLo ∈ mid) (hcHi : cHi ∈ mid) (hq : q ∈ mid)
    (h1 : mid.idxOf p ≤ mid.idxOf cLo) (h2 : mid.idxOf cLo ≤ mid.idxOf cHi)
    (h3 : mid.idxOf cHi ≤ mid.idxOf q) :
    letterSeg ([a] ++ mid ++ [b]) p q =
      letterSeg ([a] ++ mid ++ [b]) p cLo ++ letterSeg ([a] ++ mid ++ [b]) cLo cHi ++
        letterSeg ([a] ++ mid ++ [b]) cHi q := by
  rw [letterSeg_pad hnd hp hq, letterSeg_pad hnd hp hcLo, letterSeg_pad hnd hcLo hcHi,
    letterSeg_pad hnd hcHi hq,
    letterSeg_append_le h1 h2 hcHi, letterSeg_append_le (le_trans h1 h2) h3 hq]

theorem letterSkel_getElem_max_eq_or {L : List ℕ} {a b : ℕ} (ha : a ∈ L) (hb : b ∈ L)
    (hlt : max (L.idxOf a) (L.idxOf b) < L.length) :
    L[max (L.idxOf a) (L.idxOf b)]'hlt = a ∨ L[max (L.idxOf a) (L.idxOf b)]'hlt = b := by
  by_cases h : L.idxOf a ≤ L.idxOf b
  · right; simp only [max_eq_right h]; exact List.getElem_idxOf (List.idxOf_lt_length_of_mem hb)
  · left; simp only [max_eq_left (le_of_not_ge h)]; exact List.getElem_idxOf (List.idxOf_lt_length_of_mem ha)

theorem letterSkel_getElem_min_eq_or {L : List ℕ} {a b : ℕ} (ha : a ∈ L) (hb : b ∈ L)
    (hlt : min (L.idxOf a) (L.idxOf b) < L.length) :
    L[min (L.idxOf a) (L.idxOf b)]'hlt = a ∨ L[min (L.idxOf a) (L.idxOf b)]'hlt = b := by
  by_cases h : L.idxOf a ≤ L.idxOf b
  · left; simp only [min_eq_left h]; exact List.getElem_idxOf (List.idxOf_lt_length_of_mem ha)
  · right; simp only [min_eq_right (le_of_not_ge h)]; exact List.getElem_idxOf (List.idxOf_lt_length_of_mem hb)

theorem letterSkel_rotate_two {p1 m1 q1 c1 p2 m2 q2 c2 : List ℕ} :
    ((p1 ++ m1 ++ q1) ++ c1 ++ (p2 ++ m2 ++ q2) ++ c2).rotate p1.length =
      m1 ++ (q1 ++ c1 ++ p2) ++ m2 ++ (q2 ++ c2 ++ p1) := by
  have h1 : (p1 ++ m1 ++ q1) ++ c1 ++ (p2 ++ m2 ++ q2) ++ c2 =
      p1 ++ (m1 ++ (q1 ++ c1 ++ p2) ++ m2 ++ (q2 ++ c2)) := by simp [List.append_assoc]
  rw [h1, List.rotate_append_length_eq]; simp [List.append_assoc]

theorem letterSkel_sG_rev {M : NodeMap} {f : Fin M.F} {Ω bank1 bank2 sG : List ℕ}
    (ch : LetterChord M f Ω) (h1 : bank1.Nodup) (h2 : bank2.Nodup)
    {cA cB : ℕ} (hcA : cA ∈ bank1) (hcB : cB ∈ bank2)
    (he : ch.endLab ∈ bank1) (hs : ch.startLab ∈ bank2)
    (hcons : [cA] ++ sG = letterSeg bank1 cA ch.endLab ++ ch.nds.reverse.dropLast ++ letterSeg bank2 ch.startLab cB) :
    [cB] ++ sG.reverse = letterSeg bank2 cB ch.startLab ++ ch.nds.dropLast ++ letterSeg bank1 ch.endLab cA := by
  have h := chord_seg_reverse ch h1 h2 hcA hcB he hs
  rw [← hcons, show ([cA] ++ sG ++ [cB]).reverse = [cB] ++ sG.reverse ++ [cA] by simp] at h
  exact List.append_cancel_right h

theorem letterSkel_chord_head_eq {M : NodeMap} {f : Fin M.F} {Ω : List ℕ} (ch : LetterChord M f Ω) :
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

theorem letterSkel_rev_chain_step {A B Q1 Q2 : List ℕ} {x y z : ℕ}
    (h1 : (A ++ [y]).reverse = Q1 ++ [x]) (h2 : (B ++ [z]).reverse = Q2 ++ [y]) :
    ((A ++ B) ++ [z]).reverse = Q2 ++ Q1 ++ [x] := by
  have h1' : [y] ++ A.reverse = Q1 ++ [x] := by simpa using h1
  have h2' : [z] ++ B.reverse = Q2 ++ [y] := by simpa using h2
  have : [z] ++ B.reverse ++ A.reverse = Q2 ++ Q1 ++ [x] := by
    rw [h2', List.append_assoc, h1', ← List.append_assoc]
  simpa [List.append_assoc] using this

theorem letterSkel_open_rotate_finish {fop ft target : List ℕ} {k1 k2 : ℕ}
    (hpos : 0 < ft.length) (hk1 : k1 ≤ fop.length)
    (hfop : fop.rotate k1 = target)
    (htarg : (ft.rotate 1).reverse.rotate k2 = target) :
    ∃ r, fop = ft.reverse.rotate r := by
  have hrev_rot : (ft.rotate 1).reverse = ft.reverse.rotate (ft.length - 1) := by
    rcases List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hpos) with ⟨hd, tl, heq⟩
    rw [heq]; simp only [List.length_cons, Nat.add_sub_cancel]
    rw [show (hd :: tl).rotate 1 = tl ++ [hd] from List.rotate_append_length_eq [hd] tl,
      List.reverse_append, List.reverse_singleton, List.reverse_cons]
    have hlen_tl : tl.reverse.length = tl.length := List.length_reverse
    rw [← hlen_tl, List.rotate_append_length_eq]
  refine ⟨((ft.length - 1) + k2) + (fop.length - k1), ?_⟩
  rw [← List.rotate_rotate, ← List.rotate_rotate, ← hrev_rot, htarg, ← hfop, List.rotate_rotate,
    show k1 + (fop.length - k1) = fop.length by wr_omega, List.rotate_length]

theorem letterSkel_mem_chord_dl_ends {M : NodeMap} {f : Fin M.F} {Ω : List ℕ}
    (ch : LetterChord M f Ω) {v : ℕ} (hvc : v ∈ ch.nds.reverse.dropLast) (hΩ : v ∈ Ω) :
    v = ch.startLab ∨ v = ch.endLab := by
  obtain ⟨k, _, hkeq⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mp (List.dropLast_subset _ hvc))
  by_cases hk0 : k = 0
  · subst hk0; rw [ch.hfirst] at hkeq; exact Or.inl hkeq.symm
  by_cases hkl : k = ch.Φ.length
  · subst hkl; rw [ch.hlast] at hkeq; exact Or.inr hkeq.symm
  · exact absurd (hkeq.symm ▸ hΩ) (ch.hinner k (by wr_omega) (by have := ch.hlen; wr_omega))

theorem letterSkel_mem_seg_le {a b : ℕ} {mid : List ℕ} (hndB : ([a] ++ mid ++ [b]).Nodup)
    (hndM : mid.Nodup) {p q v : ℕ} (hp : p ∈ mid) (hq : q ∈ mid) (hlt : mid.idxOf p < mid.idxOf q)
    (hv : v ∈ letterSeg ([a] ++ mid ++ [b]) p q) :
    v ∈ mid ∧ mid.idxOf p ≤ mid.idxOf v ∧ mid.idxOf v ≤ mid.idxOf q := by
  rw [letterSeg_pad hndB hp hq, mem_letterSeg_iff hndM hp hq] at hv
  rcases hv.2 with ⟨_, h1, h2⟩ | ⟨hgt, _⟩
  · exact ⟨hv.1, h1, le_of_lt h2⟩
  · wr_omega

theorem letterSkel_mem_rect_far_ν_in_Ω {M : NodeMap} {f : Fin M.F} {Ω inX inY : List ℕ}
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
  · exact Or.inl (letterSkel_mem_seg_le hXb_nd hinX_nd hS1.1 hS2.2 hX h)
  · rcases letterSkel_mem_chord_dl_ends S2 h hΩ with rfl | rfl
    · exact Or.inr ⟨hS2.1, le_rfl, le_of_lt hY⟩
    · exact Or.inl ⟨hS2.2, le_of_lt hX, le_rfl⟩
  · exact Or.inr (letterSkel_mem_seg_le hYb_nd hinY_nd hS2.1 hS1.2 hY h)
  · rcases letterSkel_mem_chord_dl_ends S1 h hΩ with rfl | rfl
    · exact Or.inl ⟨hS1.1, le_rfl, le_of_lt hX⟩
    · exact Or.inr ⟨hS1.2, le_of_lt hY, le_rfl⟩

theorem letterSkel_mem_seg_closed {mid : List ℕ} {i0 i1 : ℕ}
    (h01 : i0 < i1) (h1lt : i1 < mid.length)
    {v : ℕ} (hv : v ∈ mid) (hlo : i0 ≤ mid.idxOf v) (hhi : mid.idxOf v ≤ i1) :
    v ∈ [mid[i0]'(Nat.lt_trans h01 h1lt)] ++ (mid.drop (i0 + 1)).take (i1 - i0 - 1) ++ [mid[i1]'h1lt] := by
  have hvlt := List.idxOf_lt_length_of_mem hv
  rcases eq_or_lt_of_le hlo with heq0 | hlt0
  · have : v = mid[i0]'(Nat.lt_trans h01 h1lt) :=
      (List.getElem_idxOf hvlt).symm.trans (by congr 1; exact heq0.symm)
    simp [this]
  · rcases eq_or_lt_of_le hhi with heq1 | hlt1
    · have : v = mid[i1]'h1lt := (List.getElem_idxOf hvlt).symm.trans (by congr 1)
      simp [this]
    · refine List.mem_append_left _ (List.mem_append_right _ ?_)
      rw [List.mem_iff_getElem]
      refine ⟨mid.idxOf v - (i0 + 1), by simp; wr_omega, ?_⟩
      rw [List.getElem_take, List.getElem_drop]
      exact (show mid[i0 + 1 + (mid.idxOf v - (i0 + 1))]'_ = mid[mid.idxOf v]'hvlt by
        congr 1; wr_omega).trans (List.getElem_idxOf hvlt)

theorem letterSkel_perm_interleave :
    ∀ (cs : List ℕ) (ss : List (List ℕ)), cs.length = ss.length →
      (cs ++ ss.flatten).Perm ((cs.zipWith (fun c s => c :: s) ss).flatten)
  | [], [], _ => List.Perm.refl _
  | c :: cs, s :: ss, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [List.cons_append, List.flatten_cons, List.zipWith_cons_cons]
    refine List.Perm.cons c ?_
    have h1 : (cs ++ (s ++ ss.flatten)).Perm (s ++ (cs ++ ss.flatten)) := by
      simpa [List.append_assoc] using (List.perm_append_comm (l₁ := cs) (l₂ := s)).append_right ss.flatten
    exact h1.trans ((letterSkel_perm_interleave cs ss h).append_left s)

namespace LetterCrossHostInput

variable {S : Society} {n : ℕ} {Z : Finset ℕ} {Vout Eout : Set ℕ} {sph : BandSphere S.graph n}
  (I : LetterCrossHostInput S Z Vout Eout sph)

/-- Rotating `I.farA.ν` matches `f_outer` of `crosscapBandSkeleton_full`. -/
theorem farA_ν_rotate :
    I.farA.ν.rotate (letterSeg I.Xb I.W2.startLab I.c0).length =
      [I.c0] ++ I.sX ++ [I.c1] ++ I.sG1 ++ [I.c2] ++ I.sY ++ [I.c3] ++ I.sG2 := by
  have hX1 : letterSeg I.Xb I.W2.startLab I.W1.endLab =
      letterSeg I.Xb I.W2.startLab I.c0 ++ letterSeg I.Xb I.c0 I.c1 ++ letterSeg I.Xb I.c1 I.W1.endLab :=
    letterSkel_bank_seg_split3 I.Xb_nd I.W2_ends.1 I.c0_mem_inX I.c1_mem_inX I.W1_ends.2
      (by rw [I.idxOf_c0]; exact le_max_left _ _) (by rw [I.idxOf_c0, I.idxOf_c1]; exact le_of_lt I.order_X)
      (by rw [I.idxOf_c1]; exact min_le_left _ _)
  have hY1 : letterSeg I.Yb I.W1.startLab I.W2.endLab =
      letterSeg I.Yb I.W1.startLab I.c2 ++ letterSeg I.Yb I.c2 I.c3 ++ letterSeg I.Yb I.c3 I.W2.endLab := by
    rw [Yb, letterSeg_pad I.Yb_nd I.W1_ends.1 I.W2_ends.2, letterSeg_pad I.Yb_nd I.W1_ends.1 I.c2_mem_inY,
      letterSeg_pad I.Yb_nd I.c2_mem_inY I.c3_mem_inY, letterSeg_pad I.Yb_nd I.c3_mem_inY I.W2_ends.2,
      letterSeg_append_ge (by rw [I.idxOf_c2, I.idxOf_c3]; exact le_of_lt I.order_Y)
        (by rw [I.idxOf_c2]; exact min_le_left _ _) I.W1_ends.1,
      letterSeg_append_ge (by rw [I.idxOf_c3]; exact le_max_left _ _)
        (by rw [I.idxOf_c3]; have := I.order_Y; unfold iY0; wr_omega) I.W1_ends.1]
  rw [I.farA_ν_eq, hX1, hY1, letterSkel_rotate_two, ← I.cons_sX, ← I.cons_sY, ← I.cons_sG1, ← I.cons_sG2]
  simp [List.append_assoc]

/-- Rotating `I.farR.ν` matches `f_rect` of `crosscapBandSkeleton_full`. -/
theorem farR_ν_rotate :
    I.farR.ν.rotate (letterSeg I.Xb I.S1.startLab I.c0).length =
      [I.c0] ++ I.sX ++ [I.c1] ++ I.sR ++ [I.c3] ++ I.sY.reverse ++ [I.c2] ++ I.sL := by
  have hX1 : letterSeg I.Xb I.S1.startLab I.S2.endLab =
      letterSeg I.Xb I.S1.startLab I.c0 ++ letterSeg I.Xb I.c0 I.c1 ++ letterSeg I.Xb I.c1 I.S2.endLab :=
    letterSkel_bank_seg_split3 I.Xb_nd I.S1_ends.1 I.c0_mem_inX I.c1_mem_inX I.S2_ends.2
      (by rw [I.idxOf_c0]; exact le_max_right _ _) (by rw [I.idxOf_c0, I.idxOf_c1]; exact le_of_lt I.order_X)
      (by rw [I.idxOf_c1]; exact min_le_right _ _)
  have hY1 : letterSeg I.Yb I.S2.startLab I.S1.endLab =
      letterSeg I.Yb I.S2.startLab I.c3 ++ letterSeg I.Yb I.c3 I.c2 ++ letterSeg I.Yb I.c2 I.S1.endLab :=
    letterSkel_bank_seg_split3 I.Yb_nd I.S2_ends.1 I.c3_mem_inY I.c2_mem_inY I.S1_ends.2
      (by rw [I.idxOf_c3]; exact le_max_right _ _) (by rw [I.idxOf_c3, I.idxOf_c2]; exact le_of_lt I.order_Y)
      (by rw [I.idxOf_c2]; exact min_le_right _ _)
  rw [I.farR_ν_eq, hX1, hY1, letterSkel_rotate_two, ← I.cons_sX, ← I.cons_sY_rev, ← I.cons_sR, ← I.cons_sL]
  simp [List.append_assoc]

theorem c0_eq_or : I.c0 = I.W2.startLab ∨ I.c0 = I.S1.startLab :=
  letterSkel_getElem_max_eq_or I.W2_ends.1 I.S1_ends.1 I.iX0_lt
theorem c1_eq_or : I.c1 = I.W1.endLab ∨ I.c1 = I.S2.endLab :=
  letterSkel_getElem_min_eq_or I.W1_ends.2 I.S2_ends.2 I.iX1_lt
theorem c2_eq_or : I.c2 = I.W1.startLab ∨ I.c2 = I.S1.endLab :=
  letterSkel_getElem_min_eq_or I.W1_ends.1 I.S1_ends.2 I.iY1_lt
theorem c3_eq_or : I.c3 = I.W2.endLab ∨ I.c3 = I.S2.startLab :=
  letterSkel_getElem_max_eq_or I.W2_ends.2 I.S2_ends.1 I.iY0_lt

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
  have hL_rev := letterSkel_sG_rev I.S1 I.Yb_nd I.Xb_nd hc2 hc0 hS1e hS1s I.cons_sL
  have hG1_rev := letterSkel_sG_rev I.W1 I.Xb_nd I.Yb_nd hc1 hc2 hW1e hW1s I.cons_sG1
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
    have hre : (letterSeg I.Xb I.c1 I.S2.endLab ++ I.S2.nds.reverse.dropLast ++ letterSeg I.Yb I.S2.startLab I.c3) ++
        (letterSeg I.Yb I.c3 I.W2.endLab ++ I.W2.nds.reverse.dropLast ++ letterSeg I.Xb I.W2.startLab I.c0) ++
        (letterSeg I.Xb I.c0 I.S1.startLab ++ I.S1.nds.dropLast ++ letterSeg I.Yb I.S1.endLab I.c2) ++
        (letterSeg I.Yb I.c2 I.W1.startLab ++ I.W1.nds.dropLast ++ letterSeg I.Xb I.W1.endLab I.c1) =
        letterSeg I.Xb I.c1 I.S2.endLab ++
          (I.S2.nds.reverse.dropLast ++ (letterSeg I.Yb I.S2.startLab I.c3 ++ letterSeg I.Yb I.c3 I.W2.endLab) ++
            I.W2.nds.reverse.dropLast ++ (letterSeg I.Xb I.W2.startLab I.c0 ++ letterSeg I.Xb I.c0 I.S1.startLab) ++
            I.S1.nds.dropLast ++ (letterSeg I.Yb I.S1.endLab I.c2 ++ letterSeg I.Yb I.c2 I.W1.startLab) ++
            I.W1.nds.dropLast ++ letterSeg I.Xb I.W1.endLab I.c1) := by simp [List.append_assoc]
    rw [hre, List.rotate_append_length_eq, letterSeg_via_endpoint I.c3_eq_or.symm,
      letterSeg_via_endpoint I.c0_eq_or, letterSeg_via_endpoint I.c2_eq_or.symm]
    simp only [List.append_assoc]; rw [letterSeg_via_endpoint I.c1_eq_or]; simp [target, List.append_assoc]
  have h1 := chord_seg_reverse I.W1 I.Xb_nd I.Yb_nd hW1e hS1e hW1e hW1s
  have h2 := chord_seg_reverse I.S1 I.Yb_nd I.Xb_nd hS1e hW2s hS1e hS1s
  have h3 := chord_fwd_seg_reverse I.W2 I.Xb_nd I.Yb_nd hW2s hS2s hW2s hW2e
  have h4 := chord_fwd_seg_reverse I.S2 I.Yb_nd I.Xb_nd hS2s hW1e hS2s hS2e
  simp only [letterSeg_self, List.nil_append, List.append_nil] at h1 h2 h3 h4
  have h1234 := letterSkel_rev_chain_step (letterSkel_rev_chain_step (letterSkel_rev_chain_step h1 h2) h3) h4
  have hft_hd : [I.W1.endLab] ++ I.ft.tail = I.ft := by
    unfold ft letterCrossFt; rw [← (letterSkel_chord_head_eq I.W1).1]; simp [List.append_assoc]
  have hft_rot1 : I.ft.rotate 1 = I.ft.tail ++ [I.W1.endLab] := by
    conv_lhs => rw [← hft_hd]; exact List.rotate_append_length_eq [I.W1.endLab] I.ft.tail
  have hft_rev : (I.ft.rotate 1).reverse =
      letterSeg I.Xb I.W1.endLab I.S2.endLab ++ target.take (target.length - (letterSeg I.Xb I.W1.endLab I.S2.endLab).length) := by
    have hbig : ([I.W1.endLab] ++ I.ft.rotate 1).reverse =
        (letterSeg I.Xb I.W1.endLab I.S2.endLab ++
          (I.S2.nds.reverse.dropLast ++ letterSeg I.Yb I.S2.startLab I.W2.endLab ++
           I.W2.nds.reverse.dropLast ++ letterSeg I.Xb I.W2.startLab I.S1.startLab ++
           I.S1.nds.dropLast ++ letterSeg I.Yb I.S1.endLab I.W1.startLab ++ I.W1.nds.dropLast)) ++ [I.W1.endLab] := by
      rw [hft_rot1, ← List.append_assoc, hft_hd]; simpa [ft, letterCrossFt, List.append_assoc] using h1234
    rw [List.reverse_append, List.reverse_singleton] at hbig
    have hEq := List.append_cancel_right hbig
    have htake : target.take (target.length - (letterSeg I.Xb I.W1.endLab I.S2.endLab).length) =
        I.S2.nds.reverse.dropLast ++ letterSeg I.Yb I.S2.startLab I.W2.endLab ++
        I.W2.nds.reverse.dropLast ++ letterSeg I.Xb I.W2.startLab I.S1.startLab ++
        I.S1.nds.dropLast ++ letterSeg I.Yb I.S1.endLab I.W1.startLab ++ I.W1.nds.dropLast := by
      dsimp only [target]; rw [List.length_append, Nat.add_sub_cancel]; exact List.take_left
    rwa [htake]
  have htarget_eq : (I.ft.rotate 1).reverse.rotate (letterSeg I.Xb I.W1.endLab I.S2.endLab).length = target := by
    rw [hft_rev, List.rotate_append_length_eq]
    dsimp only [target]; rw [List.length_append, Nat.add_sub_cancel, List.take_left]
  refine letterSkel_open_rotate_finish ?_ ?_ hfop_rot htarget_eq
  · unfold ft letterCrossFt; simp only [List.length_append, List.length_dropLast, List.length_reverse, I.W1.hlen]
    have := I.W1.hΦ; wr_omega
  · have h1' := congrArg List.length I.cons_sR; simp only [List.length_append, List.length_singleton] at h1'
    simp only [List.length_append, List.length_singleton]; wr_omega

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
    simp only [Xb, Yb, List.mem_append, List.mem_singleton, List.mem_reverse] at hb ⊢; tauto
  have hX : I.inX.idxOf I.W2.startLab < I.inX.idxOf I.W1.endLab := by have := I.order_X; wr_omega
  have hY : I.inY.idxOf I.W2.endLab < I.inY.idxOf I.W1.startLab := by have := I.order_Y; wr_omega
  rw [I.farA_ν_eq] at hv; simp only [List.mem_append] at hv
  rcases hv with ((h | h) | h) | h
  · exact Or.inl (letterSkel_mem_seg_le I.Xb_nd I.Ωr_sub_inX_nd I.W2_ends.1 I.W1_ends.2 hX h)
  · rcases letterSkel_mem_chord_dl_ends I.W1 h hb_Ωa with rfl | rfl
    · exact Or.inr ⟨I.W1_ends.1, le_of_lt hY, le_rfl⟩
    · exact Or.inl ⟨I.W1_ends.2, le_of_lt hX, le_rfl⟩
  · rw [Yb, letterSeg_pad I.Yb_nd I.W1_ends.1 I.W2_ends.2,
      mem_letterSeg_iff I.Ωr_sub_inY_nd I.W1_ends.1 I.W2_ends.2] at h
    rcases h.2 with ⟨hle, _⟩ | ⟨_, h1, h2⟩
    · wr_omega
    · exact Or.inr ⟨h.1, le_of_lt h1, h2⟩
  · rcases letterSkel_mem_chord_dl_ends I.W2 h hb_Ωa with rfl | rfl
    · exact Or.inl ⟨I.W2_ends.1, le_rfl, le_of_lt hX⟩
    · exact Or.inr ⟨I.W2_ends.2, le_rfl, le_of_lt hY⟩

/-- Symmetric boundary range for `I.farR.ν`. -/
theorem mem_farR_ν_banks {v : ℕ} (hv : v ∈ I.farR.ν) (hb : v ∈ I.Xb ++ I.Yb) :
    (v ∈ I.inX ∧ I.inX.idxOf I.S1.startLab ≤ I.inX.idxOf v ∧
      I.inX.idxOf v ≤ I.inX.idxOf I.S2.endLab) ∨
    (v ∈ I.inY ∧ I.inY.idxOf I.S2.startLab ≤ I.inY.idxOf v ∧
      I.inY.idxOf v ≤ I.inY.idxOf I.S1.endLab) :=
  letterSkel_mem_rect_far_ν_in_Ω I.farR_ν_eq I.Xb_nd I.Yb_nd I.Ωr_sub_inX_nd I.Ωr_sub_inY_nd
    I.S1_ends I.S2_ends (by have := I.order_X; wr_omega) (by have := I.order_Y; wr_omega) hv
    (by rw [I.Ωr_eq]; simp only [Xb, Yb, List.mem_append, List.mem_singleton] at hb ⊢; tauto)

/-- The combined label list of `crosscapBandSkeleton_full` has no duplicates. -/
theorem skel_nodup :
    ([I.c0, I.c1, I.c2, I.c3] ++ I.sX ++ I.sG1 ++ I.sY ++ I.sG2 ++ I.sR ++ I.sL).Nodup := by
  have houter_nd : ([I.c0] ++ I.sX ++ [I.c1] ++ I.sG1 ++ [I.c2] ++ I.sY ++ [I.c3] ++ I.sG2).Nodup := by
    rw [← I.farA_ν_rotate]; exact List.nodup_rotate.mpr I.farA.ν_nodup
  have hrect_nd : ([I.c0] ++ I.sX ++ [I.c1] ++ I.sR ++ [I.c3] ++ I.sY.reverse ++ [I.c2] ++ I.sL).Nodup := by
    rw [← I.farR_ν_rotate]; exact List.nodup_rotate.mpr I.farR.ν_nodup
  have hperm : ([I.c0, I.c1, I.c2, I.c3] ++ I.sX ++ I.sG1 ++ I.sY ++ I.sG2).Perm
      ([I.c0] ++ I.sX ++ [I.c1] ++ I.sG1 ++ [I.c2] ++ I.sY ++ [I.c3] ++ I.sG2) := by
    simpa [List.append_assoc] using
      letterSkel_perm_interleave [I.c0, I.c1, I.c2, I.c3] [I.sX, I.sG1, I.sY, I.sG2] rfl
  have hRL_nd : (I.sR ++ I.sL).Nodup :=
    ((List.sublist_append_right ([I.c0] ++ I.sX ++ [I.c1]) I.sR).append
      (List.sublist_append_right ([I.c3] ++ I.sY.reverse ++ [I.c2]) I.sL)).nodup
      (by simpa [List.append_assoc] using hrect_nd)
  rw [show [I.c0, I.c1, I.c2, I.c3] ++ I.sX ++ I.sG1 ++ I.sY ++ I.sG2 ++ I.sR ++ I.sL =
      ([I.c0, I.c1, I.c2, I.c3] ++ I.sX ++ I.sG1 ++ I.sY ++ I.sG2) ++ (I.sR ++ I.sL) by
        simp [List.append_assoc], List.nodup_append]
  refine ⟨hperm.nodup_iff.mpr houter_nd, hRL_nd, fun v hvL w hvR hvw => ?_⟩
  subst hvw
  have hvA : v ∈ I.farA.ν := by
    rw [← List.mem_rotate (n := (letterSeg I.Xb I.W2.startLab I.c0).length), I.farA_ν_rotate]
    exact hperm.subset hvL
  have hvR' : v ∈ I.farR.ν := by
    rw [← List.mem_rotate (n := (letterSeg I.Xb I.S1.startLab I.c0).length), I.farR_ν_rotate]
    rcases List.mem_append.mp hvR with h | h <;> simp [h]
  have hvb : v ∈ I.Xb ++ I.Yb := by
    simpa [Xb, Yb, List.append_assoc] using I.shared v (Or.inl (I.mem_farA_ν_isNode hvA)) (Or.inl (I.mem_farR_ν_isNode hvR'))
  have hv_in_common : v ∈ ([I.c0] ++ I.sX ++ [I.c1]) ∨ v ∈ ([I.c3] ++ I.sY.reverse ++ [I.c2]) := by
    rcases I.mem_farA_ν_banks hvA hvb with ⟨hx, hx1, hx2⟩ | ⟨hy, hy1, hy2⟩ <;>
      rcases I.mem_farR_ν_banks hvR' hvb with ⟨hx', hx1', hx2'⟩ | ⟨hy', hy1', hy2'⟩
    · exact Or.inl (letterSkel_mem_seg_closed I.order_X I.iX1_lt hx (by wr_omega) (by wr_omega))
    · exact absurd hy' (I.inX_disj_inY hx)
    · exact absurd hy (I.inX_disj_inY hx')
    · exact Or.inr (by rw [sY, List.reverse_reverse]; exact letterSkel_mem_seg_closed I.order_Y I.iY1_lt hy (by wr_omega) (by wr_omega))
  have hrect_perm : (([I.c0] ++ I.sX ++ [I.c1]) ++ ([I.c3] ++ I.sY.reverse ++ [I.c2]) ++ (I.sR ++ I.sL)).Perm
      ([I.c0] ++ I.sX ++ [I.c1] ++ I.sR ++ [I.c3] ++ I.sY.reverse ++ [I.c2] ++ I.sL) := by
    simpa [List.append_assoc] using
      ((List.perm_append_comm (l₁ := [I.c3] ++ I.sY.reverse ++ [I.c2]) (l₂ := I.sR)).append_left
        ([I.c0] ++ I.sX ++ [I.c1])).append_right I.sL
  exact (List.nodup_append.mp (hrect_perm.nodup_iff.mpr hrect_nd)).2.2 v (List.mem_append.mpr hv_in_common) v hvR rfl

end LetterCrossHostInput

end

end MinorDecomp
