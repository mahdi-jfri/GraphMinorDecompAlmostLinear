module

public import MinorDecomp.Nest.LetterHandleHostFarMap
public import MinorDecomp.Nest.LetterCrossHostSeg

/-!
# Boundary combinatorics and far-split constructions for the handle host (Lemma 10.7)

Given `I : LetterHandleHostInput S Z Vout Eout sph`, this file builds:
* `farA : FourChordFar I.W1 I.W2 I.W3 I.W4` (far side of the refined annulus `Ma`);
* `farRA : TwoChordFar I.SA2 I.SA1` (middle of rectangle `MA`) and
  `farRB : TwoChordFar I.SB2 I.SB1` (middle of rectangle `MB`);
* the eight corners `c0, …, c7` and twelve inner lists `sX1, sX2, sY1, sY2, sG1, …, sG4, sR1, sL1,
  sR2, sL2` for `handleBandSkeleton_full`;
* exact expressions `farA_ν_eq`, `farRA_ν_eq`, `farRB_ν_eq` writing each far-cycle label list via
  `letterSeg`.
-/

namespace MinorDecomp.HandleHost

@[expose] public section

/-! ## Generic sub-block indexing and arc-segment helpers -/

/-- If `L = pre ++ mid ++ post` is duplicate-free, then any `u ∈ mid` sits at index
`pre.length + mid.idxOf u` in `L`. -/
theorem idxOf_sub_block {L pre mid post : List ℕ} (hnd : L.Nodup)
    (heq : L = pre ++ mid ++ post) {u : ℕ} (hu : u ∈ mid) :
    L.idxOf u = pre.length + mid.idxOf u := by
  have hlt := List.idxOf_lt_length_of_mem hu
  have hlen : pre.length + mid.idxOf u < L.length := by rw [heq]; simp; wr_omega
  have hget : L[pre.length + mid.idxOf u]'hlen = u := by
    rw [List.getElem_of_eq heq hlen, List.getElem_append_left (by simp; wr_omega),
      List.getElem_append_right (by wr_omega)]
    exact (show mid[pre.length + mid.idxOf u - pre.length]'_ = mid[mid.idxOf u]'hlt by
      congr 1; wr_omega).trans (List.getElem_idxOf hlt)
  have hi := hnd.idxOf_getElem (pre.length + mid.idxOf u) hlen
  rwa [hget] at hi

/-- A forward slice of `letterArcLabs` staying inside a sub-block `mid` of `L = pre ++ mid ++ post`
equals `letterSeg mid p q`. -/
theorem arcLabs_of_sub_block {L pre mid post : List ℕ}
    (heq : L = pre ++ mid ++ post) {p q : ℕ}
    (hq : q ∈ mid) (hlt : mid.idxOf p < mid.idxOf q) :
    letterArcLabs L (pre.length + mid.idxOf p) (mid.idxOf q - mid.idxOf p) =
      letterSeg mid p q := by
  have hqlt := List.idxOf_lt_length_of_mem hq
  have hLlen : L.length = pre.length + mid.length + post.length := by rw [heq]; simp; wr_omega
  rw [letterSeg_of_le (le_of_lt hlt)]
  apply List.ext_getElem
  · simp [letterArcLabs]; wr_omega
  · intro d hd1 _
    have hd : d < mid.idxOf q - mid.idxOf p := by simpa [letterArcLabs] using hd1
    simp only [letterArcLabs, List.getElem_map, List.getElem_range, List.getElem_take,
      List.getElem_drop]
    rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ (by wr_omega))]
    have hidx : (pre.length + mid.idxOf p + d) % L.length = pre.length + mid.idxOf p + d :=
      Nat.mod_eq_of_lt (by wr_omega)
    simp only [hidx]
    rw [List.getElem_of_eq heq (by wr_omega), List.getElem_append_left (by simp; wr_omega),
      List.getElem_append_right (by wr_omega)]
    congr 1; wr_omega

/-- Helper for `[c_lo] ++ innerSeg = letterSeg bank c_lo c_hi` on a forward boundary
`[a] ++ mid ++ [b]`. -/
private theorem cons_forward_bank_seg {a b : ℕ} {mid : List ℕ}
    (hnd_bank : ([a] ++ mid ++ [b]).Nodup) (hnd_mid : mid.Nodup)
    {i0 i1 : ℕ} (h01 : i0 < i1) (h1lt : i1 < mid.length) :
    [mid[i0]'(Nat.lt_trans h01 h1lt)] ++ (mid.drop (i0 + 1)).take (i1 - i0 - 1) =
      letterSeg ([a] ++ mid ++ [b]) (mid[i0]'(Nat.lt_trans h01 h1lt)) (mid[i1]'h1lt) := by
  have hm0 : mid[i0]'(Nat.lt_trans h01 h1lt) ∈ mid := List.getElem_mem _
  have hm1 : mid[i1]'h1lt ∈ mid := List.getElem_mem _
  rw [letterSeg_pad hnd_bank hm0 hm1,
    letterSeg_of_le (by rw [hnd_mid.idxOf_getElem, hnd_mid.idxOf_getElem]; exact le_of_lt h01),
    hnd_mid.idxOf_getElem, hnd_mid.idxOf_getElem]
  apply List.ext_getElem
  · simp; wr_omega
  · intro k hk1 _
    cases k with
    | zero => simp
    | succ k =>
      simp only [List.singleton_append, List.getElem_cons_succ, List.getElem_take, List.getElem_drop]
      congr 1; wr_omega

private theorem cons_tail_of_chord {M : NodeMap} {f : Fin M.F} {Ω : List ℕ}
    (ch : LetterChord M f Ω) {bank1 : List ℕ} {a : ℕ}
    (ha : a ∈ bank1) (he : ch.endLab ∈ bank1) (rest : List ℕ) :
    [a] ++ (letterSeg bank1 a ch.endLab ++ ch.nds.reverse.dropLast ++ rest).tail =
      letterSeg bank1 a ch.endLab ++ ch.nds.reverse.dropLast ++ rest := by
  by_cases h : bank1.idxOf a = bank1.idxOf ch.endLab
  · have hae : a = ch.endLab := by
      rw [← List.getElem_idxOf (List.idxOf_lt_length_of_mem ha),
        ← List.getElem_idxOf (List.idxOf_lt_length_of_mem he)]; congr 1
    subst hae
    rw [letterSeg_self, List.nil_append]
    have hpos : 0 < ch.nds.reverse.dropLast.length := by simp [ch.hlen]; exact ch.hΦ
    rcases List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hpos) with ⟨hd, tl, hhd⟩
    have h0 : ch.nds.reverse.dropLast[0]'hpos = ch.endLab := by
      rw [List.getElem_dropLast, List.getElem_reverse]
      refine (?_ : _ = ch.nds[ch.Φ.length]'(by have := ch.hlen; wr_omega)).trans ch.hlast
      congr 1; have := ch.hlen; wr_omega
    simp only [hhd, List.getElem_cons_zero] at h0
    subst h0; rw [hhd]; simp
  · obtain ⟨tl, htl⟩ := letterSeg_cons ha he h
    rw [htl]; simp

/-! ## Boundaries, corners, and skeleton inner lists for `LetterHandleHostInput` -/

variable {S : Society} {n : ℕ} {Z : Finset ℕ} {Vout Eout : Set ℕ} {sph : BandSphere S.graph n}
  (I : LetterHandleHostInput S Z Vout Eout sph)

def XbA : List ℕ := [I.x1A] ++ I.inXA ++ [I.xRA]
def XbB : List ℕ := [I.x1B] ++ I.inXB ++ [I.xRB]
def YbA : List ℕ := [I.yRA] ++ I.inYA ++ [I.y1A]
def YbB : List ℕ := [I.yRB] ++ I.inYB ++ [I.y1B]

def ft : List ℕ :=
  letterHandleFt I.W1 I.SB1 I.W4 I.SA1 I.W3 I.SB2 I.W2 I.SA2 (XbA I) (YbA I) (XbB I) (YbB I)

private theorem nodup_of_sub_block {L pre mid post : List ℕ} (hnd : L.Nodup)
    (heq : L = pre ++ mid ++ post) : mid.Nodup := by
  have hsub : mid.Sublist L := by
    rw [heq]; exact (List.sublist_append_right pre mid).trans (List.sublist_append_left _ _)
  exact hsub.nodup hnd

private theorem disj_of_two_blocks {L p1 b1 p2 b2 p3 : List ℕ} (hnd : L.Nodup)
    (heq : L = p1 ++ b1 ++ p2 ++ b2 ++ p3) {v : ℕ} (h1 : v ∈ b1) : v ∉ b2 := by
  intro h2
  have hsplit : L = (p1 ++ b1 ++ p2) ++ (b2 ++ p3) := by rw [heq]; simp [List.append_assoc]
  rw [hsplit] at hnd
  exact (List.nodup_append.mp hnd).2.2 v (by simp [h1]) v (by simp [h2]) rfl

theorem inXA_nd : I.inXA.Nodup :=
  nodup_of_sub_block I.ΩA_nd (pre := [I.x1A])
    (post := [I.xRA] ++ I.inRA ++ [I.yRA] ++ I.inYA ++ [I.y1A] ++ I.inLA)
    (by rw [I.ΩA_eq]; simp [List.append_assoc])
theorem inYA_nd : I.inYA.Nodup :=
  nodup_of_sub_block I.ΩA_nd (pre := [I.x1A] ++ I.inXA ++ [I.xRA] ++ I.inRA ++ [I.yRA])
    (post := [I.y1A] ++ I.inLA) (by rw [I.ΩA_eq]; simp [List.append_assoc])
theorem inXB_nd : I.inXB.Nodup :=
  nodup_of_sub_block I.ΩB_nd (pre := [I.x1B])
    (post := [I.xRB] ++ I.inRB ++ [I.yRB] ++ I.inYB ++ [I.y1B] ++ I.inLB)
    (by rw [I.ΩB_eq]; simp [List.append_assoc])
theorem inYB_nd : I.inYB.Nodup :=
  nodup_of_sub_block I.ΩB_nd (pre := [I.x1B] ++ I.inXB ++ [I.xRB] ++ I.inRB ++ [I.yRB])
    (post := [I.y1B] ++ I.inLB) (by rw [I.ΩB_eq]; simp [List.append_assoc])

theorem XbA_nd : (XbA I).Nodup :=
  nodup_of_sub_block I.ΩA_nd (pre := []) (post := I.inRA ++ [I.yRA] ++ I.inYA ++ [I.y1A] ++ I.inLA)
    (by rw [I.ΩA_eq]; unfold XbA; simp [List.append_assoc])
theorem YbA_nd : (YbA I).Nodup :=
  nodup_of_sub_block I.ΩA_nd (pre := [I.x1A] ++ I.inXA ++ [I.xRA] ++ I.inRA) (post := I.inLA)
    (by rw [I.ΩA_eq]; unfold YbA; simp [List.append_assoc])
theorem XbB_nd : (XbB I).Nodup :=
  nodup_of_sub_block I.ΩB_nd (pre := []) (post := I.inRB ++ [I.yRB] ++ I.inYB ++ [I.y1B] ++ I.inLB)
    (by rw [I.ΩB_eq]; unfold XbB; simp [List.append_assoc])
theorem YbB_nd : (YbB I).Nodup :=
  nodup_of_sub_block I.ΩB_nd (pre := [I.x1B] ++ I.inXB ++ [I.xRB] ++ I.inRB) (post := I.inLB)
    (by rw [I.ΩB_eq]; unfold YbB; simp [List.append_assoc])

theorem inXA_disj_inXB {v : ℕ} (h1 : v ∈ I.inXA) : v ∉ I.inXB :=
  disj_of_two_blocks (List.nodup_rotate.mpr I.Ωa_nd) (p1 := [I.x1A])
    (p2 := [I.xRA] ++ I.G1 ++ [I.x1B])
    (p3 := [I.xRB] ++ I.G2 ++ [I.yRA] ++ I.inYA ++ [I.y1A] ++ I.G3 ++ [I.yRB] ++ I.inYB ++ [I.y1B] ++ I.G4)
    (by rw [I.Ωa_eq]; simp [List.append_assoc]) h1

theorem inXA_disj_inYA {v : ℕ} (h1 : v ∈ I.inXA) : v ∉ I.inYA :=
  disj_of_two_blocks I.ΩA_nd (p1 := [I.x1A]) (p2 := [I.xRA] ++ I.inRA ++ [I.yRA])
    (p3 := [I.y1A] ++ I.inLA) (by rw [I.ΩA_eq]; simp [List.append_assoc]) h1

theorem inXA_disj_inYB {v : ℕ} (h1 : v ∈ I.inXA) : v ∉ I.inYB :=
  disj_of_two_blocks (List.nodup_rotate.mpr I.Ωa_nd) (p1 := [I.x1A])
    (p2 := [I.xRA] ++ I.G1 ++ [I.x1B] ++ I.inXB ++ [I.xRB] ++ I.G2 ++ [I.yRA] ++ I.inYA ++ [I.y1A] ++ I.G3 ++ [I.yRB])
    (p3 := [I.y1B] ++ I.G4) (by rw [I.Ωa_eq]; simp [List.append_assoc]) h1

theorem inXB_disj_inYA {v : ℕ} (h1 : v ∈ I.inXB) : v ∉ I.inYA :=
  disj_of_two_blocks (List.nodup_rotate.mpr I.Ωa_nd)
    (p1 := [I.x1A] ++ I.inXA ++ [I.xRA] ++ I.G1 ++ [I.x1B])
    (p2 := [I.xRB] ++ I.G2 ++ [I.yRA])
    (p3 := [I.y1A] ++ I.G3 ++ [I.yRB] ++ I.inYB ++ [I.y1B] ++ I.G4)
    (by rw [I.Ωa_eq]; simp [List.append_assoc]) h1

theorem inXB_disj_inYB {v : ℕ} (h1 : v ∈ I.inXB) : v ∉ I.inYB :=
  disj_of_two_blocks I.ΩB_nd (p1 := [I.x1B]) (p2 := [I.xRB] ++ I.inRB ++ [I.yRB])
    (p3 := [I.y1B] ++ I.inLB) (by rw [I.ΩB_eq]; simp [List.append_assoc]) h1

theorem inYA_disj_inYB {v : ℕ} (h1 : v ∈ I.inYA) : v ∉ I.inYB :=
  disj_of_two_blocks (List.nodup_rotate.mpr I.Ωa_nd)
    (p1 := [I.x1A] ++ I.inXA ++ [I.xRA] ++ I.G1 ++ [I.x1B] ++ I.inXB ++ [I.xRB] ++ I.G2 ++ [I.yRA])
    (p2 := [I.y1A] ++ I.G3 ++ [I.yRB]) (p3 := [I.y1B] ++ I.G4)
    (by rw [I.Ωa_eq]; simp [List.append_assoc]) h1

/-! ## The eight corners and twelve inner lists of `handleBandSkeleton_full` -/

def iXA0 : ℕ := max (I.inXA.idxOf I.W4.startLab) (I.inXA.idxOf I.SA1.startLab)
def iXA1 : ℕ := min (I.inXA.idxOf I.W1.endLab) (I.inXA.idxOf I.SA2.endLab)
def iXB0 : ℕ := max (I.inXB.idxOf I.W1.startLab) (I.inXB.idxOf I.SB1.startLab)
def iXB1 : ℕ := min (I.inXB.idxOf I.W2.endLab) (I.inXB.idxOf I.SB2.endLab)
def iYA0 : ℕ := max (I.inYA.idxOf I.W2.startLab) (I.inYA.idxOf I.SA2.startLab)
def iYA1 : ℕ := min (I.inYA.idxOf I.W3.endLab) (I.inYA.idxOf I.SA1.endLab)
def iYB0 : ℕ := max (I.inYB.idxOf I.W3.startLab) (I.inYB.idxOf I.SB2.startLab)
def iYB1 : ℕ := min (I.inYB.idxOf I.W4.endLab) (I.inYB.idxOf I.SB1.endLab)

theorem iXA1_lt : iXA1 I < I.inXA.length := by
  have := List.idxOf_lt_length_of_mem I.W1_ends.2; unfold iXA1; wr_omega
theorem iXA0_lt : iXA0 I < I.inXA.length := lt_trans I.order_XA (iXA1_lt I)
theorem iXB1_lt : iXB1 I < I.inXB.length := by
  have := List.idxOf_lt_length_of_mem I.W2_ends.2; unfold iXB1; wr_omega
theorem iXB0_lt : iXB0 I < I.inXB.length := lt_trans I.order_XB (iXB1_lt I)
theorem iYA1_lt : iYA1 I < I.inYA.length := by
  have := List.idxOf_lt_length_of_mem I.W3_ends.2; unfold iYA1; wr_omega
theorem iYA0_lt : iYA0 I < I.inYA.length := lt_trans I.order_YA (iYA1_lt I)
theorem iYB1_lt : iYB1 I < I.inYB.length := by
  have := List.idxOf_lt_length_of_mem I.W4_ends.2; unfold iYB1; wr_omega
theorem iYB0_lt : iYB0 I < I.inYB.length := lt_trans I.order_YB (iYB1_lt I)

def c0 : ℕ := I.inXA[iXA0 I]'(iXA0_lt I)
def c1 : ℕ := I.inXA[iXA1 I]'(iXA1_lt I)
def c2 : ℕ := I.inXB[iXB0 I]'(iXB0_lt I)
def c3 : ℕ := I.inXB[iXB1 I]'(iXB1_lt I)
def c4 : ℕ := I.inYA[iYA0 I]'(iYA0_lt I)
def c5 : ℕ := I.inYA[iYA1 I]'(iYA1_lt I)
def c6 : ℕ := I.inYB[iYB0 I]'(iYB0_lt I)
def c7 : ℕ := I.inYB[iYB1 I]'(iYB1_lt I)

theorem c0_mem : c0 I ∈ I.inXA := List.getElem_mem _
theorem c1_mem : c1 I ∈ I.inXA := List.getElem_mem _
theorem c2_mem : c2 I ∈ I.inXB := List.getElem_mem _
theorem c3_mem : c3 I ∈ I.inXB := List.getElem_mem _
theorem c4_mem : c4 I ∈ I.inYA := List.getElem_mem _
theorem c5_mem : c5 I ∈ I.inYA := List.getElem_mem _
theorem c6_mem : c6 I ∈ I.inYB := List.getElem_mem _
theorem c7_mem : c7 I ∈ I.inYB := List.getElem_mem _

theorem idxOf_c0 : I.inXA.idxOf (c0 I) = iXA0 I := (inXA_nd I).idxOf_getElem _ _
theorem idxOf_c1 : I.inXA.idxOf (c1 I) = iXA1 I := (inXA_nd I).idxOf_getElem _ _
theorem idxOf_c2 : I.inXB.idxOf (c2 I) = iXB0 I := (inXB_nd I).idxOf_getElem _ _
theorem idxOf_c3 : I.inXB.idxOf (c3 I) = iXB1 I := (inXB_nd I).idxOf_getElem _ _
theorem idxOf_c4 : I.inYA.idxOf (c4 I) = iYA0 I := (inYA_nd I).idxOf_getElem _ _
theorem idxOf_c5 : I.inYA.idxOf (c5 I) = iYA1 I := (inYA_nd I).idxOf_getElem _ _
theorem idxOf_c6 : I.inYB.idxOf (c6 I) = iYB0 I := (inYB_nd I).idxOf_getElem _ _
theorem idxOf_c7 : I.inYB.idxOf (c7 I) = iYB1 I := (inYB_nd I).idxOf_getElem _ _

def sX1 : List ℕ := (I.inXA.drop (iXA0 I + 1)).take (iXA1 I - iXA0 I - 1)
def sX2 : List ℕ := (I.inXB.drop (iXB0 I + 1)).take (iXB1 I - iXB0 I - 1)
def sY1 : List ℕ := (I.inYA.drop (iYA0 I + 1)).take (iYA1 I - iYA0 I - 1)
def sY2 : List ℕ := (I.inYB.drop (iYB0 I + 1)).take (iYB1 I - iYB0 I - 1)

def sG1 : List ℕ :=
  (letterSeg (XbA I) (c1 I) I.W1.endLab ++ I.W1.nds.reverse.dropLast ++
    letterSeg (XbB I) I.W1.startLab (c2 I)).tail
def sG2 : List ℕ :=
  (letterSeg (XbB I) (c3 I) I.W2.endLab ++ I.W2.nds.reverse.dropLast ++
    letterSeg (YbA I) I.W2.startLab (c4 I)).tail
def sG3 : List ℕ :=
  (letterSeg (YbA I) (c5 I) I.W3.endLab ++ I.W3.nds.reverse.dropLast ++
    letterSeg (YbB I) I.W3.startLab (c6 I)).tail
def sG4 : List ℕ :=
  (letterSeg (YbB I) (c7 I) I.W4.endLab ++ I.W4.nds.reverse.dropLast ++
    letterSeg (XbA I) I.W4.startLab (c0 I)).tail
def sR1 : List ℕ :=
  (letterSeg (XbA I) (c1 I) I.SA2.endLab ++ I.SA2.nds.reverse.dropLast ++
    letterSeg (YbA I) I.SA2.startLab (c4 I)).tail
def sL1 : List ℕ :=
  (letterSeg (YbA I) (c5 I) I.SA1.endLab ++ I.SA1.nds.reverse.dropLast ++
    letterSeg (XbA I) I.SA1.startLab (c0 I)).tail
def sR2 : List ℕ :=
  (letterSeg (XbB I) (c3 I) I.SB2.endLab ++ I.SB2.nds.reverse.dropLast ++
    letterSeg (YbB I) I.SB2.startLab (c6 I)).tail
def sL2 : List ℕ :=
  (letterSeg (YbB I) (c7 I) I.SB1.endLab ++ I.SB1.nds.reverse.dropLast ++
    letterSeg (XbB I) I.SB1.startLab (c2 I)).tail

theorem cons_sX1 : [c0 I] ++ sX1 I = letterSeg (XbA I) (c0 I) (c1 I) :=
  cons_forward_bank_seg (XbA_nd I) (inXA_nd I) I.order_XA (iXA1_lt I)
theorem cons_sX2 : [c2 I] ++ sX2 I = letterSeg (XbB I) (c2 I) (c3 I) :=
  cons_forward_bank_seg (XbB_nd I) (inXB_nd I) I.order_XB (iXB1_lt I)
theorem cons_sY1 : [c4 I] ++ sY1 I = letterSeg (YbA I) (c4 I) (c5 I) :=
  cons_forward_bank_seg (YbA_nd I) (inYA_nd I) I.order_YA (iYA1_lt I)
theorem cons_sY2 : [c6 I] ++ sY2 I = letterSeg (YbB I) (c6 I) (c7 I) :=
  cons_forward_bank_seg (YbB_nd I) (inYB_nd I) I.order_YB (iYB1_lt I)

theorem cons_sG1 : [c1 I] ++ sG1 I =
    letterSeg (XbA I) (c1 I) I.W1.endLab ++ I.W1.nds.reverse.dropLast ++
      letterSeg (XbB I) I.W1.startLab (c2 I) :=
  cons_tail_of_chord I.W1 (by simp [XbA, c1_mem]) (by simp [XbA, I.W1_ends.2]) _
theorem cons_sG2 : [c3 I] ++ sG2 I =
    letterSeg (XbB I) (c3 I) I.W2.endLab ++ I.W2.nds.reverse.dropLast ++
      letterSeg (YbA I) I.W2.startLab (c4 I) :=
  cons_tail_of_chord I.W2 (by simp [XbB, c3_mem]) (by simp [XbB, I.W2_ends.2]) _
theorem cons_sG3 : [c5 I] ++ sG3 I =
    letterSeg (YbA I) (c5 I) I.W3.endLab ++ I.W3.nds.reverse.dropLast ++
      letterSeg (YbB I) I.W3.startLab (c6 I) :=
  cons_tail_of_chord I.W3 (by simp [YbA, c5_mem]) (by simp [YbA, I.W3_ends.2]) _
theorem cons_sG4 : [c7 I] ++ sG4 I =
    letterSeg (YbB I) (c7 I) I.W4.endLab ++ I.W4.nds.reverse.dropLast ++
      letterSeg (XbA I) I.W4.startLab (c0 I) :=
  cons_tail_of_chord I.W4 (by simp [YbB, c7_mem]) (by simp [YbB, I.W4_ends.2]) _
theorem cons_sR1 : [c1 I] ++ sR1 I =
    letterSeg (XbA I) (c1 I) I.SA2.endLab ++ I.SA2.nds.reverse.dropLast ++
      letterSeg (YbA I) I.SA2.startLab (c4 I) :=
  cons_tail_of_chord I.SA2 (by simp [XbA, c1_mem]) (by simp [XbA, I.SA2_ends.2]) _
theorem cons_sL1 : [c5 I] ++ sL1 I =
    letterSeg (YbA I) (c5 I) I.SA1.endLab ++ I.SA1.nds.reverse.dropLast ++
      letterSeg (XbA I) I.SA1.startLab (c0 I) :=
  cons_tail_of_chord I.SA1 (by simp [YbA, c5_mem]) (by simp [YbA, I.SA1_ends.2]) _
theorem cons_sR2 : [c3 I] ++ sR2 I =
    letterSeg (XbB I) (c3 I) I.SB2.endLab ++ I.SB2.nds.reverse.dropLast ++
      letterSeg (YbB I) I.SB2.startLab (c6 I) :=
  cons_tail_of_chord I.SB2 (by simp [XbB, c3_mem]) (by simp [XbB, I.SB2_ends.2]) _
theorem cons_sL2 : [c7 I] ++ sL2 I =
    letterSeg (YbB I) (c7 I) I.SB1.endLab ++ I.SB1.nds.reverse.dropLast ++
      letterSeg (XbB I) I.SB1.startLab (c2 I) :=
  cons_tail_of_chord I.SB1 (by simp [YbB, c7_mem]) (by simp [YbB, I.SB1_ends.2]) _

/-! ## Positions in `Ωa.rotate shift`, `ΩA`, and `ΩB` -/

theorem idxOf_Ωa_rot_inXA {u : ℕ} (hu : u ∈ I.inXA) :
    (I.Ωa.rotate I.shift).idxOf u = 1 + I.inXA.idxOf u := by
  simpa using idxOf_sub_block (List.nodup_rotate.mpr I.Ωa_nd) (pre := [I.x1A])
    (post := [I.xRA] ++ I.G1 ++ [I.x1B] ++ I.inXB ++ [I.xRB] ++ I.G2 ++ [I.yRA] ++ I.inYA ++
      [I.y1A] ++ I.G3 ++ [I.yRB] ++ I.inYB ++ [I.y1B] ++ I.G4)
    (by rw [I.Ωa_eq]; simp [List.append_assoc]) hu

theorem idxOf_Ωa_rot_inXB {u : ℕ} (hu : u ∈ I.inXB) :
    (I.Ωa.rotate I.shift).idxOf u = 3 + I.inXA.length + I.G1.length + I.inXB.idxOf u := by
  have h := idxOf_sub_block (List.nodup_rotate.mpr I.Ωa_nd)
    (pre := [I.x1A] ++ I.inXA ++ [I.xRA] ++ I.G1 ++ [I.x1B])
    (post := [I.xRB] ++ I.G2 ++ [I.yRA] ++ I.inYA ++ [I.y1A] ++ I.G3 ++ [I.yRB] ++ I.inYB ++ [I.y1B] ++ I.G4)
    (by rw [I.Ωa_eq]; simp [List.append_assoc]) hu
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

theorem idxOf_Ωa_rot_inYA {u : ℕ} (hu : u ∈ I.inYA) :
    (I.Ωa.rotate I.shift).idxOf u =
      5 + I.inXA.length + I.G1.length + I.inXB.length + I.G2.length + I.inYA.idxOf u := by
  have h := idxOf_sub_block (List.nodup_rotate.mpr I.Ωa_nd)
    (pre := [I.x1A] ++ I.inXA ++ [I.xRA] ++ I.G1 ++ [I.x1B] ++ I.inXB ++ [I.xRB] ++ I.G2 ++ [I.yRA])
    (post := [I.y1A] ++ I.G3 ++ [I.yRB] ++ I.inYB ++ [I.y1B] ++ I.G4)
    (by rw [I.Ωa_eq]; simp [List.append_assoc]) hu
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

theorem idxOf_Ωa_rot_inYB {u : ℕ} (hu : u ∈ I.inYB) :
    (I.Ωa.rotate I.shift).idxOf u =
      7 + I.inXA.length + I.G1.length + I.inXB.length + I.G2.length +
        I.inYA.length + I.G3.length + I.inYB.idxOf u := by
  have h := idxOf_sub_block (List.nodup_rotate.mpr I.Ωa_nd)
    (pre := [I.x1A] ++ I.inXA ++ [I.xRA] ++ I.G1 ++ [I.x1B] ++ I.inXB ++ [I.xRB] ++ I.G2 ++
      [I.yRA] ++ I.inYA ++ [I.y1A] ++ I.G3 ++ [I.yRB])
    (post := [I.y1B] ++ I.G4)
    (by rw [I.Ωa_eq]; simp [List.append_assoc]) hu
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

theorem idxOf_ΩA_inXA {u : ℕ} (hu : u ∈ I.inXA) : I.ΩA.idxOf u = 1 + I.inXA.idxOf u := by
  simpa using idxOf_sub_block I.ΩA_nd (pre := [I.x1A])
    (post := [I.xRA] ++ I.inRA ++ [I.yRA] ++ I.inYA ++ [I.y1A] ++ I.inLA)
    (by rw [I.ΩA_eq]; simp [List.append_assoc]) hu

theorem idxOf_ΩA_inYA {u : ℕ} (hu : u ∈ I.inYA) :
    I.ΩA.idxOf u = 3 + I.inXA.length + I.inRA.length + I.inYA.idxOf u := by
  have h := idxOf_sub_block I.ΩA_nd (pre := [I.x1A] ++ I.inXA ++ [I.xRA] ++ I.inRA ++ [I.yRA])
    (post := [I.y1A] ++ I.inLA) (by rw [I.ΩA_eq]; simp [List.append_assoc]) hu
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

theorem idxOf_ΩB_inXB {u : ℕ} (hu : u ∈ I.inXB) : I.ΩB.idxOf u = 1 + I.inXB.idxOf u := by
  simpa using idxOf_sub_block I.ΩB_nd (pre := [I.x1B])
    (post := [I.xRB] ++ I.inRB ++ [I.yRB] ++ I.inYB ++ [I.y1B] ++ I.inLB)
    (by rw [I.ΩB_eq]; simp [List.append_assoc]) hu

theorem idxOf_ΩB_inYB {u : ℕ} (hu : u ∈ I.inYB) :
    I.ΩB.idxOf u = 3 + I.inXB.length + I.inRB.length + I.inYB.idxOf u := by
  have h := idxOf_sub_block I.ΩB_nd (pre := [I.x1B] ++ I.inXB ++ [I.xRB] ++ I.inRB ++ [I.yRB])
    (post := [I.y1B] ++ I.inLB) (by rw [I.ΩB_eq]; simp [List.append_assoc]) hu
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

/-! ## Building `farA`, `farRA`, and `farRB` -/

theorem farA : FourChordFar I.W1 I.W2 I.W3 I.W4 where
  hf_simple := I.fa_simple
  hdisj12 := (List.pairwise_cons.mp I.W_disj).1 _ (by simp)
  hdisj13 := (List.pairwise_cons.mp I.W_disj).1 _ (by simp)
  hdisj14 := (List.pairwise_cons.mp I.W_disj).1 _ (by simp)
  hdisj23 := (List.pairwise_cons.mp (List.pairwise_cons.mp I.W_disj).2).1 _ (by simp)
  hdisj24 := (List.pairwise_cons.mp (List.pairwise_cons.mp I.W_disj).2).1 _ (by simp)
  hdisj34 := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp I.W_disj).2).2).1 _ (by simp)
  hsum := by
    have hrot_len : (I.Ωa.rotate I.shift).length = I.Ωa.length := by simp
    have hlen : I.Ωa.length = 8 + I.inXA.length + I.G1.length + I.inXB.length + I.G2.length +
        I.inYA.length + I.G3.length + I.inYB.length + I.G4.length := by
      rw [← hrot_len, I.Ωa_eq]; simp; wr_omega
    have hXA : I.inXA.idxOf I.W4.startLab < I.inXA.idxOf I.W1.endLab := by have := I.order_XA; wr_omega
    have hXB : I.inXB.idxOf I.W1.startLab < I.inXB.idxOf I.W2.endLab := by have := I.order_XB; wr_omega
    have hYA : I.inYA.idxOf I.W2.startLab < I.inYA.idxOf I.W3.endLab := by have := I.order_YA; wr_omega
    have hYB : I.inYB.idxOf I.W3.startLab < I.inYB.idxOf I.W4.endLab := by have := I.order_YB; wr_omega
    have hl1 := List.idxOf_lt_length_of_mem I.W1_ends.2
    have hl2 := List.idxOf_lt_length_of_mem I.W2_ends.2
    have hl3 := List.idxOf_lt_length_of_mem I.W3_ends.2
    have hl4 := List.idxOf_lt_length_of_mem I.W4_ends.2
    rw [letterSteps_of_rotate I.Ωa_nd I.shift I.W1.hi₂ I.W4.hi₁,
      show I.W1.steps = letterSteps I.Ωa.length I.W1.i₁ I.W1.i₂ from rfl,
      letterSteps_of_rotate I.Ωa_nd I.shift I.W1.hi₁ I.W1.hi₂,
      letterSteps_of_rotate I.Ωa_nd I.shift I.W2.hi₂ I.W1.hi₁,
      show I.W2.steps = letterSteps I.Ωa.length I.W2.i₁ I.W2.i₂ from rfl,
      letterSteps_of_rotate I.Ωa_nd I.shift I.W2.hi₁ I.W2.hi₂,
      letterSteps_of_rotate I.Ωa_nd I.shift I.W3.hi₂ I.W2.hi₁,
      show I.W3.steps = letterSteps I.Ωa.length I.W3.i₁ I.W3.i₂ from rfl,
      letterSteps_of_rotate I.Ωa_nd I.shift I.W3.hi₁ I.W3.hi₂,
      letterSteps_of_rotate I.Ωa_nd I.shift I.W4.hi₂ I.W3.hi₁,
      show I.W4.steps = letterSteps I.Ωa.length I.W4.i₁ I.W4.i₂ from rfl,
      letterSteps_of_rotate I.Ωa_nd I.shift I.W4.hi₁ I.W4.hi₂]
    change letterSteps _ ((I.Ωa.rotate I.shift).idxOf I.W1.endLab) ((I.Ωa.rotate I.shift).idxOf I.W4.startLab) +
      letterSteps _ ((I.Ωa.rotate I.shift).idxOf I.W1.startLab) ((I.Ωa.rotate I.shift).idxOf I.W1.endLab) +
      letterSteps _ ((I.Ωa.rotate I.shift).idxOf I.W2.endLab) ((I.Ωa.rotate I.shift).idxOf I.W1.startLab) +
      letterSteps _ ((I.Ωa.rotate I.shift).idxOf I.W2.startLab) ((I.Ωa.rotate I.shift).idxOf I.W2.endLab) +
      letterSteps _ ((I.Ωa.rotate I.shift).idxOf I.W3.endLab) ((I.Ωa.rotate I.shift).idxOf I.W2.startLab) +
      letterSteps _ ((I.Ωa.rotate I.shift).idxOf I.W3.startLab) ((I.Ωa.rotate I.shift).idxOf I.W3.endLab) +
      letterSteps _ ((I.Ωa.rotate I.shift).idxOf I.W4.endLab) ((I.Ωa.rotate I.shift).idxOf I.W3.startLab) +
      letterSteps _ ((I.Ωa.rotate I.shift).idxOf I.W4.startLab) ((I.Ωa.rotate I.shift).idxOf I.W4.endLab) = _
    rw [idxOf_Ωa_rot_inXA I I.W4_ends.1, idxOf_Ωa_rot_inXA I I.W1_ends.2,
      idxOf_Ωa_rot_inXB I I.W1_ends.1, idxOf_Ωa_rot_inXB I I.W2_ends.2,
      idxOf_Ωa_rot_inYA I I.W2_ends.1, idxOf_Ωa_rot_inYA I I.W3_ends.2,
      idxOf_Ωa_rot_inYB I I.W3_ends.1, idxOf_Ωa_rot_inYB I I.W4_ends.2, hrot_len,
      crossHostSteps_of_lt (by wr_omega) (by wr_omega),
      crossHostSteps_of_lt (by wr_omega) (by wr_omega),
      crossHostSteps_of_lt (by wr_omega) (by wr_omega),
      crossHostSteps_of_lt (by wr_omega) (by wr_omega),
      crossHostSteps_of_lt (by wr_omega) (by wr_omega),
      crossHostSteps_of_lt (by wr_omega) (by wr_omega),
      crossHostSteps_of_lt (by wr_omega) (by wr_omega),
      crossHostSteps_of_gt (by wr_omega) (by wr_omega)]
    wr_omega

private theorem rect_twoChordFar {M : NodeMap} {f : Fin M.F} {Ω inX inY inR inL : List ℕ}
    {x1 xR yR y1 : ℕ} {S1 S2 : LetterChord M f Ω}
    (hf : M.IsSimpleFace f) (hΩ_eq : Ω = [x1] ++ inX ++ [xR] ++ inR ++ [yR] ++ inY ++ [y1] ++ inL)
    (hΩ_nd : Ω.Nodup) (hdisj : ∀ v ∈ S1.nds, v ∉ S2.nds)
    (hS1 : S1.startLab ∈ inX ∧ S1.endLab ∈ inY) (hS2 : S2.startLab ∈ inY ∧ S2.endLab ∈ inX)
    (hX : inX.idxOf S1.startLab < inX.idxOf S2.endLab)
    (hY : inY.idxOf S2.startLab < inY.idxOf S1.endLab) :
    TwoChordFar S2 S1 where
  hf_simple := hf
  hdisj := fun v h2 h1 => hdisj v h1 h2
  hsum := by
    have hlen : Ω.length = 4 + inX.length + inR.length + inY.length + inL.length := by rw [hΩ_eq]; simp; wr_omega
    have hS1s : Ω.idxOf S1.startLab = 1 + inX.idxOf S1.startLab := by
      simpa using idxOf_sub_block hΩ_nd (pre := [x1])
        (post := [xR] ++ inR ++ [yR] ++ inY ++ [y1] ++ inL) (by rw [hΩ_eq]; simp [List.append_assoc]) hS1.1
    have hS2e : Ω.idxOf S2.endLab = 1 + inX.idxOf S2.endLab := by
      simpa using idxOf_sub_block hΩ_nd (pre := [x1])
        (post := [xR] ++ inR ++ [yR] ++ inY ++ [y1] ++ inL) (by rw [hΩ_eq]; simp [List.append_assoc]) hS2.2
    have hS2s : Ω.idxOf S2.startLab = 3 + inX.length + inR.length + inY.idxOf S2.startLab := by
      have h := idxOf_sub_block hΩ_nd (pre := [x1] ++ inX ++ [xR] ++ inR ++ [yR])
        (post := [y1] ++ inL) (by rw [hΩ_eq]; simp [List.append_assoc]) hS2.1
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
    have hS1e : Ω.idxOf S1.endLab = 3 + inX.length + inR.length + inY.idxOf S1.endLab := by
      have h := idxOf_sub_block hΩ_nd (pre := [x1] ++ inX ++ [xR] ++ inR ++ [yR])
        (post := [y1] ++ inL) (by rw [hΩ_eq]; simp [List.append_assoc]) hS1.2
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
    have hlt1 := List.idxOf_lt_length_of_mem hS2.2
    have hlt2 := List.idxOf_lt_length_of_mem hS1.2
    have hS1i1 : S1.i₁ = Ω.idxOf S1.startLab := (hΩ_nd.idxOf_getElem _ S1.hi₁).symm
    have hS1i2 : S1.i₂ = Ω.idxOf S1.endLab := (hΩ_nd.idxOf_getElem _ S1.hi₂).symm
    have hS2i1 : S2.i₁ = Ω.idxOf S2.startLab := (hΩ_nd.idxOf_getElem _ S2.hi₁).symm
    have hS2i2 : S2.i₂ = Ω.idxOf S2.endLab := (hΩ_nd.idxOf_getElem _ S2.hi₂).symm
    change letterSteps Ω.length S2.i₂ S1.i₁ + letterSteps Ω.length S2.i₁ S2.i₂ +
      letterSteps Ω.length S1.i₂ S2.i₁ + letterSteps Ω.length S1.i₁ S1.i₂ = Ω.length
    rw [hS1i1, hS1i2, hS2i1, hS2i2, hS1s, hS2e, hS2s, hS1e,
      crossHostSteps_of_lt (by wr_omega) (by wr_omega),
      crossHostSteps_of_lt (by wr_omega) (by wr_omega),
      crossHostSteps_of_lt (by wr_omega) (by wr_omega),
      crossHostSteps_of_gt (by wr_omega) (by wr_omega)]
    wr_omega

theorem farRA : TwoChordFar I.SA2 I.SA1 :=
  rect_twoChordFar I.fA_simple I.ΩA_eq I.ΩA_nd I.SA_disj I.SA1_ends I.SA2_ends
    (by have := I.order_XA; wr_omega) (by have := I.order_YA; wr_omega)

theorem farRB : TwoChordFar I.SB2 I.SB1 :=
  rect_twoChordFar I.fB_simple I.ΩB_eq I.ΩB_nd I.SB_disj I.SB1_ends I.SB2_ends
    (by have := I.order_XB; wr_omega) (by have := I.order_YB; wr_omega)

/-! ## Writing `farA.ν`, `farRA.ν`, `farRB.ν` via `letterSeg` -/

theorem farA_ν_eq :
    (farA I).ν =
      letterSeg (XbA I) I.W4.startLab I.W1.endLab ++ I.W1.nds.reverse.dropLast ++
        letterSeg (XbB I) I.W1.startLab I.W2.endLab ++ I.W2.nds.reverse.dropLast ++
        letterSeg (YbA I) I.W2.startLab I.W3.endLab ++ I.W3.nds.reverse.dropLast ++
        letterSeg (YbB I) I.W3.startLab I.W4.endLab ++ I.W4.nds.reverse.dropLast := by
  have hrot_len : (I.Ωa.rotate I.shift).length = I.Ωa.length := by simp
  have hlen : I.Ωa.length = 8 + I.inXA.length + I.G1.length + I.inXB.length + I.G2.length +
      I.inYA.length + I.G3.length + I.inYB.length + I.G4.length := by
    rw [← hrot_len, I.Ωa_eq]; simp; wr_omega
  have hXA : I.inXA.idxOf I.W4.startLab < I.inXA.idxOf I.W1.endLab := by have := I.order_XA; wr_omega
  have hXB : I.inXB.idxOf I.W1.startLab < I.inXB.idxOf I.W2.endLab := by have := I.order_XB; wr_omega
  have hYA : I.inYA.idxOf I.W2.startLab < I.inYA.idxOf I.W3.endLab := by have := I.order_YA; wr_omega
  have hYB : I.inYB.idxOf I.W3.startLab < I.inYB.idxOf I.W4.endLab := by have := I.order_YB; wr_omega
  have hl1 := List.idxOf_lt_length_of_mem I.W1_ends.2
  have hl2 := List.idxOf_lt_length_of_mem I.W2_ends.2
  have hl3 := List.idxOf_lt_length_of_mem I.W3_ends.2
  have hl4 := List.idxOf_lt_length_of_mem I.W4_ends.2
  have hs41 : (farA I).s41 = I.inXA.idxOf I.W1.endLab - I.inXA.idxOf I.W4.startLab := by
    unfold FourChordFar.s41; rw [letterSteps_of_rotate I.Ωa_nd I.shift I.W1.hi₂ I.W4.hi₁]
    change letterSteps _ ((I.Ωa.rotate I.shift).idxOf I.W1.endLab) ((I.Ωa.rotate I.shift).idxOf I.W4.startLab) = _
    rw [idxOf_Ωa_rot_inXA I I.W1_ends.2, idxOf_Ωa_rot_inXA I I.W4_ends.1, hrot_len,
      crossHostSteps_of_lt (by wr_omega) (by wr_omega)]; wr_omega
  have hs12 : (farA I).s12 = I.inXB.idxOf I.W2.endLab - I.inXB.idxOf I.W1.startLab := by
    unfold FourChordFar.s12; rw [letterSteps_of_rotate I.Ωa_nd I.shift I.W2.hi₂ I.W1.hi₁]
    change letterSteps _ ((I.Ωa.rotate I.shift).idxOf I.W2.endLab) ((I.Ωa.rotate I.shift).idxOf I.W1.startLab) = _
    rw [idxOf_Ωa_rot_inXB I I.W2_ends.2, idxOf_Ωa_rot_inXB I I.W1_ends.1, hrot_len,
      crossHostSteps_of_lt (by wr_omega) (by wr_omega)]; wr_omega
  have hs23 : (farA I).s23 = I.inYA.idxOf I.W3.endLab - I.inYA.idxOf I.W2.startLab := by
    unfold FourChordFar.s23; rw [letterSteps_of_rotate I.Ωa_nd I.shift I.W3.hi₂ I.W2.hi₁]
    change letterSteps _ ((I.Ωa.rotate I.shift).idxOf I.W3.endLab) ((I.Ωa.rotate I.shift).idxOf I.W2.startLab) = _
    rw [idxOf_Ωa_rot_inYA I I.W3_ends.2, idxOf_Ωa_rot_inYA I I.W2_ends.1, hrot_len,
      crossHostSteps_of_lt (by wr_omega) (by wr_omega)]; wr_omega
  have hs34 : (farA I).s34 = I.inYB.idxOf I.W4.endLab - I.inYB.idxOf I.W3.startLab := by
    unfold FourChordFar.s34; rw [letterSteps_of_rotate I.Ωa_nd I.shift I.W4.hi₂ I.W3.hi₁]
    change letterSteps _ ((I.Ωa.rotate I.shift).idxOf I.W4.endLab) ((I.Ωa.rotate I.shift).idxOf I.W3.startLab) = _
    rw [idxOf_Ωa_rot_inYB I I.W4_ends.2, idxOf_Ωa_rot_inYB I I.W3_ends.1, hrot_len,
      crossHostSteps_of_lt (by wr_omega) (by wr_omega)]; wr_omega
  have ha1 : letterArcLabs I.Ωa I.W4.i₁ (farA I).s41 = letterSeg (XbA I) I.W4.startLab I.W1.endLab := by
    rw [arcLabs_rotate I.Ωa_nd I.shift I.W4.i₁ (farA I).s41 I.W4.hi₁]
    change letterArcLabs (I.Ωa.rotate I.shift) ((I.Ωa.rotate I.shift).idxOf I.W4.startLab) (farA I).s41 = _
    rw [idxOf_Ωa_rot_inXA I I.W4_ends.1, hs41, XbA, letterSeg_pad (XbA_nd I) I.W4_ends.1 I.W1_ends.2]
    exact arcLabs_of_sub_block (pre := [I.x1A])
      (post := [I.xRA] ++ I.G1 ++ [I.x1B] ++ I.inXB ++ [I.xRB] ++ I.G2 ++ [I.yRA] ++ I.inYA ++
        [I.y1A] ++ I.G3 ++ [I.yRB] ++ I.inYB ++ [I.y1B] ++ I.G4)
      (by rw [I.Ωa_eq]; simp [List.append_assoc]) I.W1_ends.2 hXA
  have ha2 : letterArcLabs I.Ωa I.W1.i₁ (farA I).s12 = letterSeg (XbB I) I.W1.startLab I.W2.endLab := by
    rw [arcLabs_rotate I.Ωa_nd I.shift I.W1.i₁ (farA I).s12 I.W1.hi₁]
    change letterArcLabs (I.Ωa.rotate I.shift) ((I.Ωa.rotate I.shift).idxOf I.W1.startLab) (farA I).s12 = _
    rw [idxOf_Ωa_rot_inXB I I.W1_ends.1, hs12, XbB, letterSeg_pad (XbB_nd I) I.W1_ends.1 I.W2_ends.2]
    have hpre : ([I.x1A] ++ I.inXA ++ [I.xRA] ++ I.G1 ++ [I.x1B]).length = 3 + I.inXA.length + I.G1.length := by simp; wr_omega
    rw [← hpre]
    exact arcLabs_of_sub_block (pre := [I.x1A] ++ I.inXA ++ [I.xRA] ++ I.G1 ++ [I.x1B])
      (post := [I.xRB] ++ I.G2 ++ [I.yRA] ++ I.inYA ++ [I.y1A] ++ I.G3 ++ [I.yRB] ++ I.inYB ++ [I.y1B] ++ I.G4)
      (by rw [I.Ωa_eq]; simp [List.append_assoc]) I.W2_ends.2 hXB
  have ha3 : letterArcLabs I.Ωa I.W2.i₁ (farA I).s23 = letterSeg (YbA I) I.W2.startLab I.W3.endLab := by
    rw [arcLabs_rotate I.Ωa_nd I.shift I.W2.i₁ (farA I).s23 I.W2.hi₁]
    change letterArcLabs (I.Ωa.rotate I.shift) ((I.Ωa.rotate I.shift).idxOf I.W2.startLab) (farA I).s23 = _
    rw [idxOf_Ωa_rot_inYA I I.W2_ends.1, hs23, YbA, letterSeg_pad (YbA_nd I) I.W2_ends.1 I.W3_ends.2]
    have hpre : ([I.x1A] ++ I.inXA ++ [I.xRA] ++ I.G1 ++ [I.x1B] ++ I.inXB ++ [I.xRB] ++ I.G2 ++ [I.yRA]).length =
        5 + I.inXA.length + I.G1.length + I.inXB.length + I.G2.length := by simp; wr_omega
    rw [← hpre]
    exact arcLabs_of_sub_block (pre := [I.x1A] ++ I.inXA ++ [I.xRA] ++ I.G1 ++ [I.x1B] ++ I.inXB ++ [I.xRB] ++ I.G2 ++ [I.yRA])
      (post := [I.y1A] ++ I.G3 ++ [I.yRB] ++ I.inYB ++ [I.y1B] ++ I.G4)
      (by rw [I.Ωa_eq]; simp [List.append_assoc]) I.W3_ends.2 hYA
  have ha4 : letterArcLabs I.Ωa I.W3.i₁ (farA I).s34 = letterSeg (YbB I) I.W3.startLab I.W4.endLab := by
    rw [arcLabs_rotate I.Ωa_nd I.shift I.W3.i₁ (farA I).s34 I.W3.hi₁]
    change letterArcLabs (I.Ωa.rotate I.shift) ((I.Ωa.rotate I.shift).idxOf I.W3.startLab) (farA I).s34 = _
    rw [idxOf_Ωa_rot_inYB I I.W3_ends.1, hs34, YbB, letterSeg_pad (YbB_nd I) I.W3_ends.1 I.W4_ends.2]
    have hpre : ([I.x1A] ++ I.inXA ++ [I.xRA] ++ I.G1 ++ [I.x1B] ++ I.inXB ++ [I.xRB] ++ I.G2 ++
        [I.yRA] ++ I.inYA ++ [I.y1A] ++ I.G3 ++ [I.yRB]).length =
        7 + I.inXA.length + I.G1.length + I.inXB.length + I.G2.length + I.inYA.length + I.G3.length := by simp; wr_omega
    rw [← hpre]
    exact arcLabs_of_sub_block
      (pre := [I.x1A] ++ I.inXA ++ [I.xRA] ++ I.G1 ++ [I.x1B] ++ I.inXB ++ [I.xRB] ++ I.G2 ++
        [I.yRA] ++ I.inYA ++ [I.y1A] ++ I.G3 ++ [I.yRB])
      (post := [I.y1B] ++ I.G4)
      (by rw [I.Ωa_eq]; simp [List.append_assoc]) I.W4_ends.2 hYB
  unfold FourChordFar.ν arcRevLabs
  rw [ha1, ha2, ha3, ha4]; simp [List.append_assoc]

private theorem rect_far_ν_eq {M : NodeMap} {f : Fin M.F} {Ω inX inY inR inL : List ℕ}
    {x1 xR yR y1 : ℕ} {S1 S2 : LetterChord M f Ω}
    (F : TwoChordFar S2 S1) (hΩ_eq : Ω = [x1] ++ inX ++ [xR] ++ inR ++ [yR] ++ inY ++ [y1] ++ inL)
    (hΩ_nd : Ω.Nodup) (hXb_nd : ([x1] ++ inX ++ [xR]).Nodup) (hYb_nd : ([yR] ++ inY ++ [y1]).Nodup)
    (hS1 : S1.startLab ∈ inX ∧ S1.endLab ∈ inY) (hS2 : S2.startLab ∈ inY ∧ S2.endLab ∈ inX)
    (hX : inX.idxOf S1.startLab < inX.idxOf S2.endLab)
    (hY : inY.idxOf S2.startLab < inY.idxOf S1.endLab) :
    F.ν = letterSeg ([x1] ++ inX ++ [xR]) S1.startLab S2.endLab ++ S2.nds.reverse.dropLast ++
      letterSeg ([yR] ++ inY ++ [y1]) S2.startLab S1.endLab ++ S1.nds.reverse.dropLast := by
  have hlen : Ω.length = 4 + inX.length + inR.length + inY.length + inL.length := by rw [hΩ_eq]; simp; wr_omega
  have hS1i1 : S1.i₁ = 1 + inX.idxOf S1.startLab :=
    (show S1.i₁ = Ω.idxOf S1.startLab from (hΩ_nd.idxOf_getElem _ S1.hi₁).symm).trans (by
      simpa using idxOf_sub_block hΩ_nd (pre := [x1])
        (post := [xR] ++ inR ++ [yR] ++ inY ++ [y1] ++ inL) (by rw [hΩ_eq]; simp [List.append_assoc]) hS1.1)
  have hS2i2 : S2.i₂ = 1 + inX.idxOf S2.endLab :=
    (show S2.i₂ = Ω.idxOf S2.endLab from (hΩ_nd.idxOf_getElem _ S2.hi₂).symm).trans (by
      simpa using idxOf_sub_block hΩ_nd (pre := [x1])
        (post := [xR] ++ inR ++ [yR] ++ inY ++ [y1] ++ inL) (by rw [hΩ_eq]; simp [List.append_assoc]) hS2.2)
  have hS2i1 : S2.i₁ = 3 + inX.length + inR.length + inY.idxOf S2.startLab :=
    (show S2.i₁ = Ω.idxOf S2.startLab from (hΩ_nd.idxOf_getElem _ S2.hi₁).symm).trans (by
      have h := idxOf_sub_block hΩ_nd (pre := [x1] ++ inX ++ [xR] ++ inR ++ [yR])
        (post := [y1] ++ inL) (by rw [hΩ_eq]; simp [List.append_assoc]) hS2.1
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h)
  have hS1i2 : S1.i₂ = 3 + inX.length + inR.length + inY.idxOf S1.endLab :=
    (show S1.i₂ = Ω.idxOf S1.endLab from (hΩ_nd.idxOf_getElem _ S1.hi₂).symm).trans (by
      have h := idxOf_sub_block hΩ_nd (pre := [x1] ++ inX ++ [xR] ++ inR ++ [yR])
        (post := [y1] ++ inL) (by rw [hΩ_eq]; simp [List.append_assoc]) hS1.2
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h)
  have hlt1 := List.idxOf_lt_length_of_mem hS2.2
  have hlt2 := List.idxOf_lt_length_of_mem hS1.2
  have hs12 : F.s12 = inX.idxOf S2.endLab - inX.idxOf S1.startLab := by
    unfold TwoChordFar.s12; rw [hS2i2, hS1i1, crossHostSteps_of_lt (by wr_omega) (by wr_omega)]; wr_omega
  have hs21 : F.s21 = inY.idxOf S1.endLab - inY.idxOf S2.startLab := by
    unfold TwoChordFar.s21; rw [hS1i2, hS2i1, crossHostSteps_of_lt (by wr_omega) (by wr_omega)]; wr_omega
  have ha1 : letterArcLabs Ω S1.i₁ F.s12 = letterSeg ([x1] ++ inX ++ [xR]) S1.startLab S2.endLab := by
    rw [hS1i1, hs12, letterSeg_pad hXb_nd hS1.1 hS2.2]
    exact arcLabs_of_sub_block (pre := [x1])
      (post := [xR] ++ inR ++ [yR] ++ inY ++ [y1] ++ inL) (by rw [hΩ_eq]; simp [List.append_assoc]) hS2.2 hX
  have ha2 : letterArcLabs Ω S2.i₁ F.s21 = letterSeg ([yR] ++ inY ++ [y1]) S2.startLab S1.endLab := by
    rw [hS2i1, hs21, letterSeg_pad hYb_nd hS2.1 hS1.2]
    have hpre : ([x1] ++ inX ++ [xR] ++ inR ++ [yR]).length = 3 + inX.length + inR.length := by simp; wr_omega
    rw [← hpre]
    exact arcLabs_of_sub_block (pre := [x1] ++ inX ++ [xR] ++ inR ++ [yR])
      (post := [y1] ++ inL) (by rw [hΩ_eq]; simp [List.append_assoc]) hS1.2 hY
  unfold TwoChordFar.ν; rw [ha1, ha2]

theorem farRA_ν_eq :
    (farRA I).ν = letterSeg (XbA I) I.SA1.startLab I.SA2.endLab ++ I.SA2.nds.reverse.dropLast ++
      letterSeg (YbA I) I.SA2.startLab I.SA1.endLab ++ I.SA1.nds.reverse.dropLast :=
  rect_far_ν_eq (farRA I) I.ΩA_eq I.ΩA_nd (XbA_nd I) (YbA_nd I) I.SA1_ends I.SA2_ends
    (by have := I.order_XA; wr_omega) (by have := I.order_YA; wr_omega)

theorem farRB_ν_eq :
    (farRB I).ν = letterSeg (XbB I) I.SB1.startLab I.SB2.endLab ++ I.SB2.nds.reverse.dropLast ++
      letterSeg (YbB I) I.SB2.startLab I.SB1.endLab ++ I.SB1.nds.reverse.dropLast :=
  rect_far_ν_eq (farRB I) I.ΩB_eq I.ΩB_nd (XbB_nd I) (YbB_nd I) I.SB1_ends I.SB2_ends
    (by have := I.order_XB; wr_omega) (by have := I.order_YB; wr_omega)

end

end MinorDecomp.HandleHost
