module

public import MinorDecomp.Nest.LetterHandleHostFarMap
public import MinorDecomp.Nest.LetterCrossHostSeg
import MinorDecomp.Nest.LetterCrossHostGeom
import MinorDecomp.Wram.FastArithHook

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
    L.idxOf u = pre.length + mid.idxOf u :=
  letterHost_idxOf_sub_block hnd heq hu

/-- A forward slice of `letterArcLabs` staying inside a sub-block `mid` of `L = pre ++ mid ++ post`
equals `letterSeg mid p q`. -/
theorem arcLabs_of_sub_block {L pre mid post : List ℕ}
    (heq : L = pre ++ mid ++ post) {p q : ℕ}
    (hq : q ∈ mid) (hlt : mid.idxOf p < mid.idxOf q) :
    letterArcLabs L (pre.length + mid.idxOf p) (mid.idxOf q - mid.idxOf p) =
      letterSeg mid p q :=
  letterHost_arcLabs_of_sub_block heq hq hlt

/-! ## Boundaries, corners, and skeleton inner lists for `LetterHandleHostInput` -/

variable {S : Society} {n : ℕ} {Z : Finset ℕ} {Vout Eout : Set ℕ} {sph : BandSphere S.graph n}
  (I : LetterHandleHostInput S Z Vout Eout sph)

def XbA : List ℕ := [I.x1A] ++ I.inXA ++ [I.xRA]
def XbB : List ℕ := [I.x1B] ++ I.inXB ++ [I.xRB]
def YbA : List ℕ := [I.yRA] ++ I.inYA ++ [I.y1A]
def YbB : List ℕ := [I.yRB] ++ I.inYB ++ [I.y1B]

def ft : List ℕ :=
  letterHandleFt I.W1 I.SB1 I.W4 I.SA1 I.W3 I.SB2 I.W2 I.SA2 (XbA I) (YbA I) (XbB I) (YbB I)

theorem inXA_nd : I.inXA.Nodup :=
  letterHost_nodup_of_sub_block I.ΩA_nd (pre := [I.x1A])
    (post := [I.xRA] ++ I.inRA ++ [I.yRA] ++ I.inYA ++ [I.y1A] ++ I.inLA)
    (by rw [I.ΩA_eq]; simp [List.append_assoc])
theorem inYA_nd : I.inYA.Nodup :=
  letterHost_nodup_of_sub_block I.ΩA_nd (pre := [I.x1A] ++ I.inXA ++ [I.xRA] ++ I.inRA ++ [I.yRA])
    (post := [I.y1A] ++ I.inLA) (by rw [I.ΩA_eq]; simp [List.append_assoc])
theorem inXB_nd : I.inXB.Nodup :=
  letterHost_nodup_of_sub_block I.ΩB_nd (pre := [I.x1B])
    (post := [I.xRB] ++ I.inRB ++ [I.yRB] ++ I.inYB ++ [I.y1B] ++ I.inLB)
    (by rw [I.ΩB_eq]; simp [List.append_assoc])
theorem inYB_nd : I.inYB.Nodup :=
  letterHost_nodup_of_sub_block I.ΩB_nd (pre := [I.x1B] ++ I.inXB ++ [I.xRB] ++ I.inRB ++ [I.yRB])
    (post := [I.y1B] ++ I.inLB) (by rw [I.ΩB_eq]; simp [List.append_assoc])

theorem XbA_nd : (XbA I).Nodup :=
  letterHost_nodup_of_sub_block I.ΩA_nd (pre := []) (post := I.inRA ++ [I.yRA] ++ I.inYA ++ [I.y1A] ++ I.inLA)
    (by rw [I.ΩA_eq]; unfold XbA; simp [List.append_assoc])
theorem YbA_nd : (YbA I).Nodup :=
  letterHost_nodup_of_sub_block I.ΩA_nd (pre := [I.x1A] ++ I.inXA ++ [I.xRA] ++ I.inRA) (post := I.inLA)
    (by rw [I.ΩA_eq]; unfold YbA; simp [List.append_assoc])
theorem XbB_nd : (XbB I).Nodup :=
  letterHost_nodup_of_sub_block I.ΩB_nd (pre := []) (post := I.inRB ++ [I.yRB] ++ I.inYB ++ [I.y1B] ++ I.inLB)
    (by rw [I.ΩB_eq]; unfold XbB; simp [List.append_assoc])
theorem YbB_nd : (YbB I).Nodup :=
  letterHost_nodup_of_sub_block I.ΩB_nd (pre := [I.x1B] ++ I.inXB ++ [I.xRB] ++ I.inRB) (post := I.inLB)
    (by rw [I.ΩB_eq]; unfold YbB; simp [List.append_assoc])

theorem inXA_disj_inXB {v : ℕ} (h1 : v ∈ I.inXA) : v ∉ I.inXB :=
  letterHost_disj_of_two_blocks (List.nodup_rotate.mpr I.Ωa_nd) (p1 := [I.x1A])
    (p2 := [I.xRA] ++ I.G1 ++ [I.x1B])
    (p3 := [I.xRB] ++ I.G2 ++ [I.yRA] ++ I.inYA ++ [I.y1A] ++ I.G3 ++ [I.yRB] ++ I.inYB ++ [I.y1B] ++ I.G4)
    (by rw [I.Ωa_eq]; simp [List.append_assoc]) h1

theorem inXA_disj_inYA {v : ℕ} (h1 : v ∈ I.inXA) : v ∉ I.inYA :=
  letterHost_disj_of_two_blocks I.ΩA_nd (p1 := [I.x1A]) (p2 := [I.xRA] ++ I.inRA ++ [I.yRA])
    (p3 := [I.y1A] ++ I.inLA) (by rw [I.ΩA_eq]; simp [List.append_assoc]) h1

theorem inXA_disj_inYB {v : ℕ} (h1 : v ∈ I.inXA) : v ∉ I.inYB :=
  letterHost_disj_of_two_blocks (List.nodup_rotate.mpr I.Ωa_nd) (p1 := [I.x1A])
    (p2 := [I.xRA] ++ I.G1 ++ [I.x1B] ++ I.inXB ++ [I.xRB] ++ I.G2 ++ [I.yRA] ++ I.inYA ++ [I.y1A] ++ I.G3 ++ [I.yRB])
    (p3 := [I.y1B] ++ I.G4) (by rw [I.Ωa_eq]; simp [List.append_assoc]) h1

theorem inXB_disj_inYA {v : ℕ} (h1 : v ∈ I.inXB) : v ∉ I.inYA :=
  letterHost_disj_of_two_blocks (List.nodup_rotate.mpr I.Ωa_nd)
    (p1 := [I.x1A] ++ I.inXA ++ [I.xRA] ++ I.G1 ++ [I.x1B])
    (p2 := [I.xRB] ++ I.G2 ++ [I.yRA])
    (p3 := [I.y1A] ++ I.G3 ++ [I.yRB] ++ I.inYB ++ [I.y1B] ++ I.G4)
    (by rw [I.Ωa_eq]; simp [List.append_assoc]) h1

theorem inXB_disj_inYB {v : ℕ} (h1 : v ∈ I.inXB) : v ∉ I.inYB :=
  letterHost_disj_of_two_blocks I.ΩB_nd (p1 := [I.x1B]) (p2 := [I.xRB] ++ I.inRB ++ [I.yRB])
    (p3 := [I.y1B] ++ I.inLB) (by rw [I.ΩB_eq]; simp [List.append_assoc]) h1

theorem inYA_disj_inYB {v : ℕ} (h1 : v ∈ I.inYA) : v ∉ I.inYB :=
  letterHost_disj_of_two_blocks (List.nodup_rotate.mpr I.Ωa_nd)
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

theorem iXA1_lt : iXA1 I < I.inXA.length := by have := List.idxOf_lt_length_of_mem I.W1_ends.2; unfold iXA1; wr_omega
theorem iXA0_lt : iXA0 I < I.inXA.length := lt_trans I.order_XA (iXA1_lt I)
theorem iXB1_lt : iXB1 I < I.inXB.length := by have := List.idxOf_lt_length_of_mem I.W2_ends.2; unfold iXB1; wr_omega
theorem iXB0_lt : iXB0 I < I.inXB.length := lt_trans I.order_XB (iXB1_lt I)
theorem iYA1_lt : iYA1 I < I.inYA.length := by have := List.idxOf_lt_length_of_mem I.W3_ends.2; unfold iYA1; wr_omega
theorem iYA0_lt : iYA0 I < I.inYA.length := lt_trans I.order_YA (iYA1_lt I)
theorem iYB1_lt : iYB1 I < I.inYB.length := by have := List.idxOf_lt_length_of_mem I.W4_ends.2; unfold iYB1; wr_omega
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
  letterHost_cons_forward_bank_seg (XbA_nd I) (inXA_nd I) I.order_XA (iXA1_lt I)
theorem cons_sX2 : [c2 I] ++ sX2 I = letterSeg (XbB I) (c2 I) (c3 I) :=
  letterHost_cons_forward_bank_seg (XbB_nd I) (inXB_nd I) I.order_XB (iXB1_lt I)
theorem cons_sY1 : [c4 I] ++ sY1 I = letterSeg (YbA I) (c4 I) (c5 I) :=
  letterHost_cons_forward_bank_seg (YbA_nd I) (inYA_nd I) I.order_YA (iYA1_lt I)
theorem cons_sY2 : [c6 I] ++ sY2 I = letterSeg (YbB I) (c6 I) (c7 I) :=
  letterHost_cons_forward_bank_seg (YbB_nd I) (inYB_nd I) I.order_YB (iYB1_lt I)

theorem cons_sG1 : [c1 I] ++ sG1 I =
    letterSeg (XbA I) (c1 I) I.W1.endLab ++ I.W1.nds.reverse.dropLast ++
      letterSeg (XbB I) I.W1.startLab (c2 I) :=
  letterHost_cons_tail_of_chord I.W1 (by simp [XbA, c1_mem]) (by simp [XbA, I.W1_ends.2]) _
theorem cons_sG2 : [c3 I] ++ sG2 I =
    letterSeg (XbB I) (c3 I) I.W2.endLab ++ I.W2.nds.reverse.dropLast ++
      letterSeg (YbA I) I.W2.startLab (c4 I) :=
  letterHost_cons_tail_of_chord I.W2 (by simp [XbB, c3_mem]) (by simp [XbB, I.W2_ends.2]) _
theorem cons_sG3 : [c5 I] ++ sG3 I =
    letterSeg (YbA I) (c5 I) I.W3.endLab ++ I.W3.nds.reverse.dropLast ++
      letterSeg (YbB I) I.W3.startLab (c6 I) :=
  letterHost_cons_tail_of_chord I.W3 (by simp [YbA, c5_mem]) (by simp [YbA, I.W3_ends.2]) _
theorem cons_sG4 : [c7 I] ++ sG4 I =
    letterSeg (YbB I) (c7 I) I.W4.endLab ++ I.W4.nds.reverse.dropLast ++
      letterSeg (XbA I) I.W4.startLab (c0 I) :=
  letterHost_cons_tail_of_chord I.W4 (by simp [YbB, c7_mem]) (by simp [YbB, I.W4_ends.2]) _
theorem cons_sR1 : [c1 I] ++ sR1 I =
    letterSeg (XbA I) (c1 I) I.SA2.endLab ++ I.SA2.nds.reverse.dropLast ++
      letterSeg (YbA I) I.SA2.startLab (c4 I) :=
  letterHost_cons_tail_of_chord I.SA2 (by simp [XbA, c1_mem]) (by simp [XbA, I.SA2_ends.2]) _
theorem cons_sL1 : [c5 I] ++ sL1 I =
    letterSeg (YbA I) (c5 I) I.SA1.endLab ++ I.SA1.nds.reverse.dropLast ++
      letterSeg (XbA I) I.SA1.startLab (c0 I) :=
  letterHost_cons_tail_of_chord I.SA1 (by simp [YbA, c5_mem]) (by simp [YbA, I.SA1_ends.2]) _
theorem cons_sR2 : [c3 I] ++ sR2 I =
    letterSeg (XbB I) (c3 I) I.SB2.endLab ++ I.SB2.nds.reverse.dropLast ++
      letterSeg (YbB I) I.SB2.startLab (c6 I) :=
  letterHost_cons_tail_of_chord I.SB2 (by simp [XbB, c3_mem]) (by simp [XbB, I.SB2_ends.2]) _
theorem cons_sL2 : [c7 I] ++ sL2 I =
    letterSeg (YbB I) (c7 I) I.SB1.endLab ++ I.SB1.nds.reverse.dropLast ++
      letterSeg (XbB I) I.SB1.startLab (c2 I) :=
  letterHost_cons_tail_of_chord I.SB1 (by simp [YbB, c7_mem]) (by simp [YbB, I.SB1_ends.2]) _

/-! ## Positions in `Ωa.rotate shift`, `ΩA`, and `ΩB` -/

theorem idxOf_Ωa_rot_inXA {u : ℕ} (hu : u ∈ I.inXA) :
    (I.Ωa.rotate I.shift).idxOf u = 1 + I.inXA.idxOf u := by
  simpa using letterHost_idxOf_sub_block (List.nodup_rotate.mpr I.Ωa_nd) (pre := [I.x1A])
    (post := [I.xRA] ++ I.G1 ++ [I.x1B] ++ I.inXB ++ [I.xRB] ++ I.G2 ++ [I.yRA] ++ I.inYA ++
      [I.y1A] ++ I.G3 ++ [I.yRB] ++ I.inYB ++ [I.y1B] ++ I.G4)
    (by rw [I.Ωa_eq]; simp [List.append_assoc]) hu

theorem idxOf_Ωa_rot_inXB {u : ℕ} (hu : u ∈ I.inXB) :
    (I.Ωa.rotate I.shift).idxOf u = 3 + I.inXA.length + I.G1.length + I.inXB.idxOf u := by
  have h := letterHost_idxOf_sub_block (List.nodup_rotate.mpr I.Ωa_nd)
    (pre := [I.x1A] ++ I.inXA ++ [I.xRA] ++ I.G1 ++ [I.x1B])
    (post := [I.xRB] ++ I.G2 ++ [I.yRA] ++ I.inYA ++ [I.y1A] ++ I.G3 ++ [I.yRB] ++ I.inYB ++ [I.y1B] ++ I.G4)
    (by rw [I.Ωa_eq]; simp [List.append_assoc]) hu
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

theorem idxOf_Ωa_rot_inYA {u : ℕ} (hu : u ∈ I.inYA) :
    (I.Ωa.rotate I.shift).idxOf u =
      5 + I.inXA.length + I.G1.length + I.inXB.length + I.G2.length + I.inYA.idxOf u := by
  have h := letterHost_idxOf_sub_block (List.nodup_rotate.mpr I.Ωa_nd)
    (pre := [I.x1A] ++ I.inXA ++ [I.xRA] ++ I.G1 ++ [I.x1B] ++ I.inXB ++ [I.xRB] ++ I.G2 ++ [I.yRA])
    (post := [I.y1A] ++ I.G3 ++ [I.yRB] ++ I.inYB ++ [I.y1B] ++ I.G4)
    (by rw [I.Ωa_eq]; simp [List.append_assoc]) hu
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

theorem idxOf_Ωa_rot_inYB {u : ℕ} (hu : u ∈ I.inYB) :
    (I.Ωa.rotate I.shift).idxOf u =
      7 + I.inXA.length + I.G1.length + I.inXB.length + I.G2.length +
        I.inYA.length + I.G3.length + I.inYB.idxOf u := by
  have h := letterHost_idxOf_sub_block (List.nodup_rotate.mpr I.Ωa_nd)
    (pre := [I.x1A] ++ I.inXA ++ [I.xRA] ++ I.G1 ++ [I.x1B] ++ I.inXB ++ [I.xRB] ++ I.G2 ++
      [I.yRA] ++ I.inYA ++ [I.y1A] ++ I.G3 ++ [I.yRB])
    (post := [I.y1B] ++ I.G4) (by rw [I.Ωa_eq]; simp [List.append_assoc]) hu
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

theorem idxOf_ΩA_inXA {u : ℕ} (hu : u ∈ I.inXA) : I.ΩA.idxOf u = 1 + I.inXA.idxOf u :=
  (letterHost_rect_idxOf I.ΩA_eq I.ΩA_nd).1 _ hu

theorem idxOf_ΩA_inYA {u : ℕ} (hu : u ∈ I.inYA) :
    I.ΩA.idxOf u = 3 + I.inXA.length + I.inRA.length + I.inYA.idxOf u :=
  (letterHost_rect_idxOf I.ΩA_eq I.ΩA_nd).2 _ hu

theorem idxOf_ΩB_inXB {u : ℕ} (hu : u ∈ I.inXB) : I.ΩB.idxOf u = 1 + I.inXB.idxOf u :=
  (letterHost_rect_idxOf I.ΩB_eq I.ΩB_nd).1 _ hu

theorem idxOf_ΩB_inYB {u : ℕ} (hu : u ∈ I.inYB) :
    I.ΩB.idxOf u = 3 + I.inXB.length + I.inRB.length + I.inYB.idxOf u :=
  (letterHost_rect_idxOf I.ΩB_eq I.ΩB_nd).2 _ hu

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

theorem farRA : TwoChordFar I.SA2 I.SA1 :=
  letterHost_rect_twoChordFar I.fA_simple I.ΩA_eq I.ΩA_nd I.SA_disj I.SA1_ends I.SA2_ends
    (by have := I.order_XA; wr_omega) (by have := I.order_YA; wr_omega)

theorem farRB : TwoChordFar I.SB2 I.SB1 :=
  letterHost_rect_twoChordFar I.fB_simple I.ΩB_eq I.ΩB_nd I.SB_disj I.SB1_ends I.SB2_ends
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
  have hseg : ∀ {pre mid post : List ℕ} {a b : ℕ} {cA cB : LetterChord I.Ma.M I.fa I.Ωa},
      I.Ωa.rotate I.shift = pre ++ mid ++ post → ([a] ++ mid ++ [b]).Nodup →
      cA.startLab ∈ mid → cB.endLab ∈ mid → mid.idxOf cA.startLab < mid.idxOf cB.endLab →
      letterArcLabs I.Ωa cA.i₁ (letterSteps I.Ωa.length cB.i₂ cA.i₁) =
        letterSeg ([a] ++ mid ++ [b]) cA.startLab cB.endLab :=
    fun {pre mid post a b cA cB} heq hndB hA hB hlt => by
      have hidxA := letterHost_idxOf_sub_block (List.nodup_rotate.mpr I.Ωa_nd) heq hA
      have hidxB := letterHost_idxOf_sub_block (List.nodup_rotate.mpr I.Ωa_nd) heq hB
      have hBlt := List.idxOf_lt_length_of_mem hB
      have hL : I.Ωa.length = pre.length + mid.length + post.length := by
        rw [← hrot_len, heq]; simp; wr_omega
      have hst : letterSteps I.Ωa.length cB.i₂ cA.i₁ = mid.idxOf cB.endLab - mid.idxOf cA.startLab := by
        rw [letterSteps_of_rotate I.Ωa_nd I.shift cB.hi₂ cA.hi₁]
        change letterSteps _ ((I.Ωa.rotate I.shift).idxOf cB.endLab) ((I.Ωa.rotate I.shift).idxOf cA.startLab) = _
        rw [hidxA, hidxB, hrot_len, crossHostSteps_of_lt (by wr_omega) (by wr_omega)]; wr_omega
      rw [arcLabs_rotate I.Ωa_nd I.shift cA.i₁ _ cA.hi₁]
      change letterArcLabs (I.Ωa.rotate I.shift) ((I.Ωa.rotate I.shift).idxOf cA.startLab) _ = _
      rw [hidxA, hst, letterSeg_pad hndB hA hB]
      exact letterHost_arcLabs_of_sub_block heq hB hlt
  have ha1 := hseg (pre := [I.x1A])
    (post := [I.xRA] ++ I.G1 ++ [I.x1B] ++ I.inXB ++ [I.xRB] ++ I.G2 ++ [I.yRA] ++ I.inYA ++
      [I.y1A] ++ I.G3 ++ [I.yRB] ++ I.inYB ++ [I.y1B] ++ I.G4)
    (by rw [I.Ωa_eq]; simp [List.append_assoc]) (XbA_nd I) I.W4_ends.1 I.W1_ends.2 (by have := I.order_XA; wr_omega)
  have ha2 := hseg (pre := [I.x1A] ++ I.inXA ++ [I.xRA] ++ I.G1 ++ [I.x1B])
    (post := [I.xRB] ++ I.G2 ++ [I.yRA] ++ I.inYA ++ [I.y1A] ++ I.G3 ++ [I.yRB] ++ I.inYB ++ [I.y1B] ++ I.G4)
    (by rw [I.Ωa_eq]; simp [List.append_assoc]) (XbB_nd I) I.W1_ends.1 I.W2_ends.2 (by have := I.order_XB; wr_omega)
  have ha3 := hseg (pre := [I.x1A] ++ I.inXA ++ [I.xRA] ++ I.G1 ++ [I.x1B] ++ I.inXB ++ [I.xRB] ++ I.G2 ++ [I.yRA])
    (post := [I.y1A] ++ I.G3 ++ [I.yRB] ++ I.inYB ++ [I.y1B] ++ I.G4)
    (by rw [I.Ωa_eq]; simp [List.append_assoc]) (YbA_nd I) I.W2_ends.1 I.W3_ends.2 (by have := I.order_YA; wr_omega)
  have ha4 := hseg (pre := [I.x1A] ++ I.inXA ++ [I.xRA] ++ I.G1 ++ [I.x1B] ++ I.inXB ++ [I.xRB] ++ I.G2 ++
      [I.yRA] ++ I.inYA ++ [I.y1A] ++ I.G3 ++ [I.yRB])
    (post := [I.y1B] ++ I.G4)
    (by rw [I.Ωa_eq]; simp [List.append_assoc]) (YbB_nd I) I.W3_ends.1 I.W4_ends.2 (by have := I.order_YB; wr_omega)
  unfold FourChordFar.ν arcRevLabs FourChordFar.s41 FourChordFar.s12 FourChordFar.s23 FourChordFar.s34
  rw [ha1, ha2, ha3, ha4]; simp [XbA, XbB, YbA, YbB, List.append_assoc]

theorem farRA_ν_eq :
    (farRA I).ν = letterSeg (XbA I) I.SA1.startLab I.SA2.endLab ++ I.SA2.nds.reverse.dropLast ++
      letterSeg (YbA I) I.SA2.startLab I.SA1.endLab ++ I.SA1.nds.reverse.dropLast :=
  letterHost_rect_far_ν_eq (farRA I) I.ΩA_eq I.ΩA_nd (XbA_nd I) (YbA_nd I) I.SA1_ends I.SA2_ends
    (by have := I.order_XA; wr_omega) (by have := I.order_YA; wr_omega)

theorem farRB_ν_eq :
    (farRB I).ν = letterSeg (XbB I) I.SB1.startLab I.SB2.endLab ++ I.SB2.nds.reverse.dropLast ++
      letterSeg (YbB I) I.SB2.startLab I.SB1.endLab ++ I.SB1.nds.reverse.dropLast :=
  letterHost_rect_far_ν_eq (farRB I) I.ΩB_eq I.ΩB_nd (XbB_nd I) (YbB_nd I) I.SB1_ends I.SB2_ends
    (by have := I.order_XB; wr_omega) (by have := I.order_YB; wr_omega)

end

end MinorDecomp.HandleHost
