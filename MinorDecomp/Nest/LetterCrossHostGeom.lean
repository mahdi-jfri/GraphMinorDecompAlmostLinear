module

public import MinorDecomp.Nest.LetterCrossHostSeg

/-!
# Boundary combinatorics and face matching for the crosscap host (Lemma 10.7)

Given `I : LetterCrossHostInput S Z Vout Eout sph`, this file builds:
* `I.farA : TwoChordFar I.W1 I.W2` (far side of the refined annulus `Ma`) and
  `I.farR : TwoChordFar I.S2 I.S1` (middle of the refined rectangle `Mr`);
* the four corners `c0, c1, c2, c3` and six inner lists `sX, sG1, sY, sG2, sR, sL` for
  `crosscapBandSkeleton_full`, with `skel_nodup`;
* exact face-label equalities matching `I.farA.ν` (rotated) to `f_outer`, `I.farR.ν` (rotated) to
  `f_rect`, and `letterCrossFt` (reversed and rotated) to `f_open`.
-/

namespace MinorDecomp

@[expose] public section

namespace LetterCrossHostInput

variable {S : Society} {n : ℕ} {Z : Finset ℕ} {Vout Eout : Set ℕ} {sph : BandSphere S.graph n}
  (I : LetterCrossHostInput S Z Vout Eout sph)

/-- The `X` boundary, `[x1] ++ inX ++ [xR]`. -/
def Xb : List ℕ := [I.x1] ++ I.inX ++ [I.xR]

/-- The `Y` boundary, `[yR] ++ inY ++ [y1]`. -/
def Yb : List ℕ := [I.yR] ++ I.inY ++ [I.y1]

/-- The outside face label list `letterCrossFt`. -/
def ft : List ℕ := letterCrossFt I.W1 I.S1 I.W2 I.S2 I.Xb I.Yb

theorem Ωr_sub_inX_nd : I.inX.Nodup := by
  have hsub : I.inX.Sublist I.Ωr := by
    rw [I.Ωr_eq]
    have : I.inX.Sublist ([I.x1] ++ I.inX) := List.sublist_append_right _ _
    exact this.trans (by simp [List.append_assoc])
  exact hsub.nodup I.Ωr_nd

theorem Ωr_sub_inY_nd : I.inY.Nodup := by
  have hsub : I.inY.Sublist I.Ωr := by
    rw [I.Ωr_eq]
    have : I.inY.Sublist ([I.x1] ++ I.inX ++ [I.xR] ++ I.inR ++ [I.yR] ++ I.inY) :=
      List.sublist_append_right _ _
    exact this.trans (by simp [List.append_assoc])
  exact hsub.nodup I.Ωr_nd

theorem Xb_nd : I.Xb.Nodup := by
  have hsub : I.Xb.Sublist I.Ωr := by
    rw [I.Ωr_eq]; unfold Xb; simp [List.append_assoc]
  exact hsub.nodup I.Ωr_nd

theorem Yb_nd : I.Yb.Nodup := by
  have hsub : I.Yb.Sublist I.Ωr := by
    rw [I.Ωr_eq]; unfold Yb
    have h1 : ([I.yR] ++ I.inY ++ [I.y1]).Sublist
        ([I.x1] ++ I.inX ++ [I.xR] ++ I.inR ++ ([I.yR] ++ I.inY ++ [I.y1])) :=
      List.sublist_append_right _ _
    exact h1.trans (by simp [List.append_assoc])
  exact hsub.nodup I.Ωr_nd

theorem inX_disj_inY {v : ℕ} (hx : v ∈ I.inX) : v ∉ I.inY := by
  intro hy
  have hnd := I.Ωr_nd
  rw [I.Ωr_eq, show [I.x1] ++ I.inX ++ [I.xR] ++ I.inR ++ [I.yR] ++ I.inY ++ [I.y1] ++ I.inL =
    ([I.x1] ++ I.inX ++ [I.xR] ++ I.inR ++ [I.yR]) ++ (I.inY ++ [I.y1] ++ I.inL) by
      simp [List.append_assoc]] at hnd
  exact (List.nodup_append.mp hnd).2.2 v (by simp [hx]) v (by simp [hy]) rfl

theorem iX0_lt : max (I.inX.idxOf I.W2.startLab) (I.inX.idxOf I.S1.startLab) < I.inX.length := by
  have h1 := List.idxOf_lt_length_of_mem I.W1_ends.2
  have h2 := I.order_X; wr_omega

theorem iX1_lt : min (I.inX.idxOf I.W1.endLab) (I.inX.idxOf I.S2.endLab) < I.inX.length := by
  have h1 := List.idxOf_lt_length_of_mem I.W1_ends.2; wr_omega

theorem iY0_lt : max (I.inY.idxOf I.W2.endLab) (I.inY.idxOf I.S2.startLab) < I.inY.length := by
  have h1 := List.idxOf_lt_length_of_mem I.W1_ends.1
  have h2 := I.order_Y; wr_omega

theorem iY1_lt : min (I.inY.idxOf I.W1.startLab) (I.inY.idxOf I.S1.endLab) < I.inY.length := by
  have h1 := List.idxOf_lt_length_of_mem I.W1_ends.1; wr_omega

def iX0 : ℕ := max (I.inX.idxOf I.W2.startLab) (I.inX.idxOf I.S1.startLab)
def iX1 : ℕ := min (I.inX.idxOf I.W1.endLab) (I.inX.idxOf I.S2.endLab)
def iY0 : ℕ := max (I.inY.idxOf I.W2.endLab) (I.inY.idxOf I.S2.startLab)
def iY1 : ℕ := min (I.inY.idxOf I.W1.startLab) (I.inY.idxOf I.S1.endLab)

/-- The four corners of the crosscap skeleton. -/
def c0 : ℕ := I.inX[I.iX0]'I.iX0_lt
def c1 : ℕ := I.inX[I.iX1]'I.iX1_lt
def c2 : ℕ := I.inY[I.iY1]'I.iY1_lt
def c3 : ℕ := I.inY[I.iY0]'I.iY0_lt

theorem c0_mem_inX : I.c0 ∈ I.inX := List.getElem_mem _
theorem c1_mem_inX : I.c1 ∈ I.inX := List.getElem_mem _
theorem c2_mem_inY : I.c2 ∈ I.inY := List.getElem_mem _
theorem c3_mem_inY : I.c3 ∈ I.inY := List.getElem_mem _

theorem idxOf_c0 : I.inX.idxOf I.c0 = I.iX0 := I.Ωr_sub_inX_nd.idxOf_getElem _ _
theorem idxOf_c1 : I.inX.idxOf I.c1 = I.iX1 := I.Ωr_sub_inX_nd.idxOf_getElem _ _
theorem idxOf_c2 : I.inY.idxOf I.c2 = I.iY1 := I.Ωr_sub_inY_nd.idxOf_getElem _ _
theorem idxOf_c3 : I.inY.idxOf I.c3 = I.iY0 := I.Ωr_sub_inY_nd.idxOf_getElem _ _

/-- The six inner edge lists of the crosscap skeleton. -/
def sX : List ℕ := (I.inX.drop (I.iX0 + 1)).take (I.iX1 - I.iX0 - 1)
def sY : List ℕ := ((I.inY.drop (I.iY0 + 1)).take (I.iY1 - I.iY0 - 1)).reverse
def sG1 : List ℕ :=
  (letterSeg I.Xb I.c1 I.W1.endLab ++ I.W1.nds.reverse.dropLast ++
    letterSeg I.Yb I.W1.startLab I.c2).tail
def sG2 : List ℕ :=
  (letterSeg I.Yb I.c3 I.W2.endLab ++ I.W2.nds.reverse.dropLast ++
    letterSeg I.Xb I.W2.startLab I.c0).tail
def sR : List ℕ :=
  (letterSeg I.Xb I.c1 I.S2.endLab ++ I.S2.nds.reverse.dropLast ++
    letterSeg I.Yb I.S2.startLab I.c3).tail
def sL : List ℕ :=
  (letterSeg I.Yb I.c2 I.S1.endLab ++ I.S1.nds.reverse.dropLast ++
    letterSeg I.Xb I.S1.startLab I.c0).tail

theorem cons_sX : [I.c0] ++ I.sX = letterSeg I.Xb I.c0 I.c1 := by
  rw [Xb, letterSeg_pad I.Xb_nd I.c0_mem_inX I.c1_mem_inX,
    letterSeg_of_le (by rw [I.idxOf_c0, I.idxOf_c1]; exact le_of_lt I.order_X)]
  rw [I.idxOf_c0, I.idxOf_c1]
  have h1 : I.iX0 < I.iX1 := I.order_X
  have h2 : I.iX1 < I.inX.length := I.iX1_lt
  apply List.ext_getElem
  · simp [sX]; wr_omega
  · intro k hk1 hk2
    cases k with
    | zero => simp [c0]; congr 1
    | succ k =>
      simp only [List.singleton_append, List.getElem_cons_succ, sX, List.getElem_take,
        List.getElem_drop]
      congr 1; wr_omega

theorem cons_sY : [I.c2] ++ I.sY = letterSeg I.Yb I.c2 I.c3 := by
  rw [Yb, letterSeg_pad I.Yb_nd I.c2_mem_inY I.c3_mem_inY,
    letterSeg_of_gt (by rw [I.idxOf_c2, I.idxOf_c3]; exact I.order_Y)]
  rw [I.idxOf_c2, I.idxOf_c3]
  have h1 : I.iY0 < I.iY1 := I.order_Y
  have h2 : I.iY1 < I.inY.length := I.iY1_lt
  apply List.ext_getElem
  · simp [sY]; wr_omega
  · intro k hk1 hk2
    cases k with
    | zero =>
      simp only [List.singleton_append, List.getElem_cons_zero, List.getElem_reverse,
        List.length_take, List.length_drop, List.getElem_take, List.getElem_drop, c2]
      congr 1; wr_omega
    | succ k =>
      simp only [List.singleton_append, List.getElem_cons_succ, sY, List.getElem_reverse,
        List.length_take, List.length_drop, List.getElem_take, List.getElem_drop]
      congr 1; wr_omega

theorem cons_sY_rev : [I.c3] ++ I.sY.reverse = letterSeg I.Yb I.c3 I.c2 := by
  rw [Yb, letterSeg_pad I.Yb_nd I.c3_mem_inY I.c2_mem_inY,
    letterSeg_of_le (by rw [I.idxOf_c3, I.idxOf_c2]; exact le_of_lt I.order_Y)]
  rw [I.idxOf_c3, I.idxOf_c2]
  have h1 : I.iY0 < I.iY1 := I.order_Y
  have h2 : I.iY1 < I.inY.length := I.iY1_lt
  apply List.ext_getElem
  · simp [sY]; wr_omega
  · intro k hk1 hk2
    cases k with
    | zero => simp [c3]; congr 1
    | succ k =>
      simp only [List.singleton_append, List.getElem_cons_succ, sY, List.reverse_reverse,
        List.getElem_take, List.getElem_drop]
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

theorem cons_sG1 :
    [I.c1] ++ I.sG1 =
      letterSeg I.Xb I.c1 I.W1.endLab ++ I.W1.nds.reverse.dropLast ++
        letterSeg I.Yb I.W1.startLab I.c2 :=
  cons_tail_of_chord I.W1 (by simp [Xb, I.c1_mem_inX]) (by simp [Xb, I.W1_ends.2]) _

theorem cons_sG2 :
    [I.c3] ++ I.sG2 =
      letterSeg I.Yb I.c3 I.W2.endLab ++ I.W2.nds.reverse.dropLast ++
        letterSeg I.Xb I.W2.startLab I.c0 :=
  cons_tail_of_chord I.W2 (by simp [Yb, I.c3_mem_inY]) (by simp [Yb, I.W2_ends.2]) _

theorem cons_sR :
    [I.c1] ++ I.sR =
      letterSeg I.Xb I.c1 I.S2.endLab ++ I.S2.nds.reverse.dropLast ++
        letterSeg I.Yb I.S2.startLab I.c3 :=
  cons_tail_of_chord I.S2 (by simp [Xb, I.c1_mem_inX]) (by simp [Xb, I.S2_ends.2]) _

theorem cons_sL :
    [I.c2] ++ I.sL =
      letterSeg I.Yb I.c2 I.S1.endLab ++ I.S1.nds.reverse.dropLast ++
        letterSeg I.Xb I.S1.startLab I.c0 :=
  cons_tail_of_chord I.S1 (by simp [Yb, I.c2_mem_inY]) (by simp [Yb, I.S1_ends.2]) _

/-! ## Building `TwoChordFar` for `Ma` and `Mr` -/

/-- Positions of the four annulus chord endpoints in `I.Ωa.rotate I.shift`. -/
theorem Ωa_rot_positions :
    let Ωa' := I.Ωa.rotate I.shift
    Ωa'.idxOf I.W2.startLab = 1 + I.inX.idxOf I.W2.startLab ∧
    Ωa'.idxOf I.W1.endLab = 1 + I.inX.idxOf I.W1.endLab ∧
    Ωa'.idxOf I.W1.startLab = 3 + I.inX.length + I.G1.length +
      (I.inY.length - 1 - I.inY.idxOf I.W1.startLab) ∧
    Ωa'.idxOf I.W2.endLab = 3 + I.inX.length + I.G1.length +
      (I.inY.length - 1 - I.inY.idxOf I.W2.endLab) := by
  intro Ωa'
  have hnd' : Ωa'.Nodup := List.nodup_rotate.mpr I.Ωa_nd
  have heq : Ωa' = [I.x1] ++ I.inX ++ [I.xR] ++ I.G1 ++ [I.y1] ++ I.inY.reverse ++ [I.yR] ++ I.G2 :=
    I.Ωa_eq
  have hidx_inX : ∀ u ∈ I.inX, Ωa'.idxOf u = 1 + I.inX.idxOf u := fun u hu => by
    have hlt := List.idxOf_lt_length_of_mem hu
    have hlen : 1 + I.inX.idxOf u < Ωa'.length := by rw [heq]; simp; wr_omega
    have hget : Ωa'[1 + I.inX.idxOf u]'hlen = u := by
      have h1 : Ωa' = ([I.x1] ++ I.inX) ++ ([I.xR] ++ I.G1 ++ [I.y1] ++ I.inY.reverse ++ [I.yR] ++ I.G2) := by
        rw [heq]; simp [List.append_assoc]
      rw [List.getElem_of_eq h1 hlen, List.getElem_append_left (by simp; wr_omega),
        List.getElem_append_right (by simp)]
      simp only [List.length_singleton, Nat.add_sub_cancel_left]
      exact List.getElem_idxOf hlt
    have hi := hnd'.idxOf_getElem (1 + I.inX.idxOf u) hlen
    rw [hget] at hi; exact hi
  have hidx_inY : ∀ u ∈ I.inY,
      Ωa'.idxOf u = 3 + I.inX.length + I.G1.length + (I.inY.length - 1 - I.inY.idxOf u) := fun u hu => by
    have hlt := List.idxOf_lt_length_of_mem hu
    have hlen : 3 + I.inX.length + I.G1.length + (I.inY.length - 1 - I.inY.idxOf u) < Ωa'.length := by
      rw [heq]; simp; wr_omega
    have hget : Ωa'[3 + I.inX.length + I.G1.length + (I.inY.length - 1 - I.inY.idxOf u)]'hlen = u := by
      have h1 : Ωa' = (([I.x1] ++ I.inX ++ [I.xR] ++ I.G1 ++ [I.y1]) ++ I.inY.reverse) ++ ([I.yR] ++ I.G2) := by
        rw [heq]; simp [List.append_assoc]
      rw [List.getElem_of_eq h1 hlen, List.getElem_append_left (by simp; wr_omega),
        List.getElem_append_right (by simp; wr_omega), List.getElem_reverse]
      refine (?_ : I.inY[_] = I.inY[I.inY.idxOf u]'hlt).trans (List.getElem_idxOf hlt)
      congr 1; simp; wr_omega
    have hi := hnd'.idxOf_getElem (3 + I.inX.length + I.G1.length + (I.inY.length - 1 - I.inY.idxOf u)) hlen
    rw [hget] at hi; exact hi
  exact ⟨hidx_inX _ I.W2_ends.1, hidx_inX _ I.W1_ends.2, hidx_inY _ I.W1_ends.1,
    hidx_inY _ I.W2_ends.2⟩

/-- `TwoChordFar` for the refined annulus `Ma` with chords `W1, W2`. -/
theorem farA : TwoChordFar I.W1 I.W2 where
  hf_simple := I.fa_simple
  hdisj := I.W_disj
  hsum := by
    obtain ⟨hW2s, hW1e, hW1s, hW2e⟩ := I.Ωa_rot_positions
    have hrot_len : (I.Ωa.rotate I.shift).length = I.Ωa.length := by simp
    have hlen : I.Ωa.length = 4 + I.inX.length + I.G1.length + I.inY.length + I.G2.length := by
      rw [← hrot_len, I.Ωa_eq]; simp; wr_omega
    have hX : I.inX.idxOf I.W2.startLab < I.inX.idxOf I.W1.endLab := by
      have := I.order_X; wr_omega
    have hY : I.inY.idxOf I.W2.endLab < I.inY.idxOf I.W1.startLab := by
      have := I.order_Y; wr_omega
    have hlt1 : I.inX.idxOf I.W1.endLab < I.inX.length := List.idxOf_lt_length_of_mem I.W1_ends.2
    have hlt2 : I.inY.idxOf I.W1.startLab < I.inY.length := List.idxOf_lt_length_of_mem I.W1_ends.1
    rw [letterSteps_of_rotate I.Ωa_nd I.shift I.W1.hi₂ I.W2.hi₁,
      show I.W1.steps = letterSteps I.Ωa.length I.W1.i₁ I.W1.i₂ from rfl,
      letterSteps_of_rotate I.Ωa_nd I.shift I.W1.hi₁ I.W1.hi₂,
      letterSteps_of_rotate I.Ωa_nd I.shift I.W2.hi₂ I.W1.hi₁,
      show I.W2.steps = letterSteps I.Ωa.length I.W2.i₁ I.W2.i₂ from rfl,
      letterSteps_of_rotate I.Ωa_nd I.shift I.W2.hi₁ I.W2.hi₂]
    change letterSteps _ ((I.Ωa.rotate I.shift).idxOf I.W1.endLab) ((I.Ωa.rotate I.shift).idxOf I.W2.startLab) +
      letterSteps _ ((I.Ωa.rotate I.shift).idxOf I.W1.startLab) ((I.Ωa.rotate I.shift).idxOf I.W1.endLab) +
      letterSteps _ ((I.Ωa.rotate I.shift).idxOf I.W2.endLab) ((I.Ωa.rotate I.shift).idxOf I.W1.startLab) +
      letterSteps _ ((I.Ωa.rotate I.shift).idxOf I.W2.startLab) ((I.Ωa.rotate I.shift).idxOf I.W2.endLab) = _
    rw [hW2s, hW1e, hW1s, hW2e, hrot_len,
      crossHostSteps_of_lt (by wr_omega) (by wr_omega),
      crossHostSteps_of_lt (by wr_omega) (by wr_omega),
      crossHostSteps_of_lt (by wr_omega) (by wr_omega),
      crossHostSteps_of_gt (by wr_omega) (by wr_omega)]
    wr_omega

/-- Positions of the four rectangle chord endpoints in `I.Ωr`. -/
theorem Ωr_positions :
    I.Ωr.idxOf I.S1.startLab = 1 + I.inX.idxOf I.S1.startLab ∧
    I.Ωr.idxOf I.S2.endLab = 1 + I.inX.idxOf I.S2.endLab ∧
    I.Ωr.idxOf I.S2.startLab = 3 + I.inX.length + I.inR.length + I.inY.idxOf I.S2.startLab ∧
    I.Ωr.idxOf I.S1.endLab = 3 + I.inX.length + I.inR.length + I.inY.idxOf I.S1.endLab := by
  have heq := I.Ωr_eq
  have hidx_inX : ∀ u ∈ I.inX, I.Ωr.idxOf u = 1 + I.inX.idxOf u := fun u hu => by
    have hlt := List.idxOf_lt_length_of_mem hu
    have hlen : 1 + I.inX.idxOf u < I.Ωr.length := by rw [heq]; simp; wr_omega
    have hget : I.Ωr[1 + I.inX.idxOf u]'hlen = u := by
      have h1 : I.Ωr = ([I.x1] ++ I.inX) ++ ([I.xR] ++ I.inR ++ [I.yR] ++ I.inY ++ [I.y1] ++ I.inL) := by
        rw [heq]; simp [List.append_assoc]
      rw [List.getElem_of_eq h1 hlen, List.getElem_append_left (by simp; wr_omega),
        List.getElem_append_right (by simp)]
      simp only [List.length_singleton, Nat.add_sub_cancel_left]
      exact List.getElem_idxOf hlt
    have hi := I.Ωr_nd.idxOf_getElem (1 + I.inX.idxOf u) hlen
    rw [hget] at hi; exact hi
  have hidx_inY : ∀ u ∈ I.inY,
      I.Ωr.idxOf u = 3 + I.inX.length + I.inR.length + I.inY.idxOf u := fun u hu => by
    have hlt := List.idxOf_lt_length_of_mem hu
    have hlen : 3 + I.inX.length + I.inR.length + I.inY.idxOf u < I.Ωr.length := by
      rw [heq]; simp; wr_omega
    have hget : I.Ωr[3 + I.inX.length + I.inR.length + I.inY.idxOf u]'hlen = u := by
      have h1 : I.Ωr = (([I.x1] ++ I.inX ++ [I.xR] ++ I.inR ++ [I.yR]) ++ I.inY) ++ ([I.y1] ++ I.inL) := by
        rw [heq]; simp [List.append_assoc]
      rw [List.getElem_of_eq h1 hlen, List.getElem_append_left (by simp; wr_omega),
        List.getElem_append_right (by simp; wr_omega)]
      refine (?_ : _ = I.inY[I.inY.idxOf u]'hlt).trans (List.getElem_idxOf hlt)
      congr 1; simp; wr_omega
    have hi := I.Ωr_nd.idxOf_getElem (3 + I.inX.length + I.inR.length + I.inY.idxOf u) hlen
    rw [hget] at hi; exact hi
  exact ⟨hidx_inX _ I.S1_ends.1, hidx_inX _ I.S2_ends.2, hidx_inY _ I.S2_ends.1,
    hidx_inY _ I.S1_ends.2⟩

/-- `TwoChordFar` for the refined rectangle `Mr` with chords `S2, S1`. -/
theorem farR : TwoChordFar I.S2 I.S1 where
  hf_simple := I.fr_simple
  hdisj := fun v hv2 hv1 => I.S_disj v hv1 hv2
  hsum := by
    obtain ⟨hS1s, hS2e, hS2s, hS1e⟩ := I.Ωr_positions
    have hlen : I.Ωr.length = 4 + I.inX.length + I.inR.length + I.inY.length + I.inL.length := by
      rw [I.Ωr_eq]; simp; wr_omega
    have hX : I.inX.idxOf I.S1.startLab < I.inX.idxOf I.S2.endLab := by have := I.order_X; wr_omega
    have hY : I.inY.idxOf I.S2.startLab < I.inY.idxOf I.S1.endLab := by have := I.order_Y; wr_omega
    have hlt1 : I.inX.idxOf I.S2.endLab < I.inX.length := List.idxOf_lt_length_of_mem I.S2_ends.2
    have hlt2 : I.inY.idxOf I.S1.endLab < I.inY.length := List.idxOf_lt_length_of_mem I.S1_ends.2
    have hS1i1 : I.S1.i₁ = I.Ωr.idxOf I.S1.startLab := (I.Ωr_nd.idxOf_getElem _ I.S1.hi₁).symm
    have hS1i2 : I.S1.i₂ = I.Ωr.idxOf I.S1.endLab := (I.Ωr_nd.idxOf_getElem _ I.S1.hi₂).symm
    have hS2i1 : I.S2.i₁ = I.Ωr.idxOf I.S2.startLab := (I.Ωr_nd.idxOf_getElem _ I.S2.hi₁).symm
    have hS2i2 : I.S2.i₂ = I.Ωr.idxOf I.S2.endLab := (I.Ωr_nd.idxOf_getElem _ I.S2.hi₂).symm
    change letterSteps I.Ωr.length I.S2.i₂ I.S1.i₁ + letterSteps I.Ωr.length I.S2.i₁ I.S2.i₂ +
      letterSteps I.Ωr.length I.S1.i₂ I.S2.i₁ + letterSteps I.Ωr.length I.S1.i₁ I.S1.i₂ = I.Ωr.length
    rw [hS1i1, hS1i2, hS2i1, hS2i2, hS1s, hS2e, hS2s, hS1e,
      crossHostSteps_of_lt (by wr_omega) (by wr_omega),
      crossHostSteps_of_lt (by wr_omega) (by wr_omega),
      crossHostSteps_of_lt (by wr_omega) (by wr_omega),
      crossHostSteps_of_gt (by wr_omega) (by wr_omega)]
    wr_omega

/-! ## Matching the three skeleton faces -/

theorem farA_ν_eq :
    I.farA.ν =
      letterSeg I.Xb I.W2.startLab I.W1.endLab ++ I.W1.nds.reverse.dropLast ++
        letterSeg I.Yb I.W1.startLab I.W2.endLab ++ I.W2.nds.reverse.dropLast := by
  obtain ⟨hW2s, hW1e, hW1s, hW2e⟩ := I.Ωa_rot_positions
  have hrot_len : (I.Ωa.rotate I.shift).length = I.Ωa.length := by simp
  have hlen : I.Ωa.length = 4 + I.inX.length + I.G1.length + I.inY.length + I.G2.length := by
    rw [← hrot_len, I.Ωa_eq]; simp; wr_omega
  have hX : I.inX.idxOf I.W2.startLab < I.inX.idxOf I.W1.endLab := by have := I.order_X; wr_omega
  have hY : I.inY.idxOf I.W2.endLab < I.inY.idxOf I.W1.startLab := by have := I.order_Y; wr_omega
  have hlt1 : I.inX.idxOf I.W1.endLab < I.inX.length := List.idxOf_lt_length_of_mem I.W1_ends.2
  have hlt2 : I.inY.idxOf I.W1.startLab < I.inY.length := List.idxOf_lt_length_of_mem I.W1_ends.1
  have hs12 : I.farA.s12 = I.inX.idxOf I.W1.endLab - I.inX.idxOf I.W2.startLab := by
    unfold TwoChordFar.s12
    rw [letterSteps_of_rotate I.Ωa_nd I.shift I.W1.hi₂ I.W2.hi₁]
    change letterSteps _ ((I.Ωa.rotate I.shift).idxOf I.W1.endLab)
      ((I.Ωa.rotate I.shift).idxOf I.W2.startLab) = _
    rw [hW1e, hW2s, hrot_len, crossHostSteps_of_lt (by wr_omega) (by wr_omega)]; wr_omega
  have hs21 : I.farA.s21 = I.inY.idxOf I.W1.startLab - I.inY.idxOf I.W2.endLab := by
    unfold TwoChordFar.s21
    rw [letterSteps_of_rotate I.Ωa_nd I.shift I.W2.hi₂ I.W1.hi₁]
    change letterSteps _ ((I.Ωa.rotate I.shift).idxOf I.W2.endLab)
      ((I.Ωa.rotate I.shift).idxOf I.W1.startLab) = _
    rw [hW2e, hW1s, hrot_len, crossHostSteps_of_lt (by wr_omega) (by wr_omega)]; wr_omega
  have harc1 : letterArcLabs I.Ωa I.W2.i₁ I.farA.s12 = letterSeg I.Xb I.W2.startLab I.W1.endLab := by
    rw [arcLabs_rotate I.Ωa_nd I.shift I.W2.i₁ I.farA.s12 I.W2.hi₁]
    change letterArcLabs (I.Ωa.rotate I.shift) ((I.Ωa.rotate I.shift).idxOf I.W2.startLab) I.farA.s12 = _
    rw [hW2s, hs12, Xb, letterSeg_pad I.Xb_nd I.W2_ends.1 I.W1_ends.2, letterSeg_of_le (le_of_lt hX)]
    apply List.ext_getElem
    · simp [letterArcLabs]; wr_omega
    · intro d hd1 hd2
      have hd : d < I.inX.idxOf I.W1.endLab - I.inX.idxOf I.W2.startLab := by
        simpa [letterArcLabs] using hd1
      simp only [letterArcLabs, List.getElem_map, List.getElem_range, List.getElem_take,
        List.getElem_drop]
      rw [List.getD_eq_getElem _ _ (by rw [hrot_len]; exact Nat.mod_lt _ (by wr_omega))]
      have hidx : (1 + I.inX.idxOf I.W2.startLab + d) % (I.Ωa.rotate I.shift).length =
          1 + I.inX.idxOf I.W2.startLab + d := by rw [hrot_len]; exact Nat.mod_eq_of_lt (by wr_omega)
      have h1 : I.Ωa.rotate I.shift =
          ([I.x1] ++ I.inX) ++ ([I.xR] ++ I.G1 ++ [I.y1] ++ I.inY.reverse ++ [I.yR] ++ I.G2) := by
        rw [I.Ωa_eq]; simp [List.append_assoc]
      simp only [hidx]
      rw [List.getElem_of_eq h1 (by rw [hrot_len]; wr_omega),
        List.getElem_append_left (by simp; wr_omega), List.getElem_append_right (by simp; wr_omega)]
      congr 1; simp; wr_omega
  have harc2 : letterArcLabs I.Ωa I.W1.i₁ I.farA.s21 = letterSeg I.Yb I.W1.startLab I.W2.endLab := by
    rw [arcLabs_rotate I.Ωa_nd I.shift I.W1.i₁ I.farA.s21 I.W1.hi₁]
    change letterArcLabs (I.Ωa.rotate I.shift) ((I.Ωa.rotate I.shift).idxOf I.W1.startLab) I.farA.s21 = _
    rw [hW1s, hs21, Yb, letterSeg_pad I.Yb_nd I.W1_ends.1 I.W2_ends.2, letterSeg_of_gt hY]
    apply List.ext_getElem
    · simp [letterArcLabs]; wr_omega
    · intro d hd1 hd2
      have hd : d < I.inY.idxOf I.W1.startLab - I.inY.idxOf I.W2.endLab := by
        simpa [letterArcLabs] using hd1
      simp only [letterArcLabs, List.getElem_map, List.getElem_range, List.getElem_reverse,
        List.length_take, List.length_drop, List.getElem_take, List.getElem_drop]
      rw [List.getD_eq_getElem _ _ (by rw [hrot_len]; exact Nat.mod_lt _ (by wr_omega))]
      have hidx : (3 + I.inX.length + I.G1.length + (I.inY.length - 1 - I.inY.idxOf I.W1.startLab) + d) %
          (I.Ωa.rotate I.shift).length =
          3 + I.inX.length + I.G1.length + (I.inY.length - 1 - I.inY.idxOf I.W1.startLab) + d := by
        rw [hrot_len]; exact Nat.mod_eq_of_lt (by wr_omega)
      have h1 : I.Ωa.rotate I.shift =
          (([I.x1] ++ I.inX ++ [I.xR] ++ I.G1 ++ [I.y1]) ++ I.inY.reverse) ++ ([I.yR] ++ I.G2) := by
        rw [I.Ωa_eq]; simp [List.append_assoc]
      simp only [hidx]
      rw [List.getElem_of_eq h1 (by rw [hrot_len]; wr_omega),
        List.getElem_append_left (by simp; wr_omega), List.getElem_append_right (by simp; wr_omega),
        List.getElem_reverse]
      congr 1; simp; wr_omega
  unfold TwoChordFar.ν
  rw [harc1, harc2]

theorem farR_ν_eq :
    I.farR.ν =
      letterSeg I.Xb I.S1.startLab I.S2.endLab ++ I.S2.nds.reverse.dropLast ++
        letterSeg I.Yb I.S2.startLab I.S1.endLab ++ I.S1.nds.reverse.dropLast := by
  obtain ⟨hS1s, hS2e, hS2s, hS1e⟩ := I.Ωr_positions
  have hlen : I.Ωr.length = 4 + I.inX.length + I.inR.length + I.inY.length + I.inL.length := by
    rw [I.Ωr_eq]; simp; wr_omega
  have hX : I.inX.idxOf I.S1.startLab < I.inX.idxOf I.S2.endLab := by have := I.order_X; wr_omega
  have hY : I.inY.idxOf I.S2.startLab < I.inY.idxOf I.S1.endLab := by have := I.order_Y; wr_omega
  have hlt1 : I.inX.idxOf I.S2.endLab < I.inX.length := List.idxOf_lt_length_of_mem I.S2_ends.2
  have hlt2 : I.inY.idxOf I.S1.endLab < I.inY.length := List.idxOf_lt_length_of_mem I.S1_ends.2
  have hS1i1 : I.S1.i₁ = 1 + I.inX.idxOf I.S1.startLab := by
    rw [← hS1s]; exact (I.Ωr_nd.idxOf_getElem _ I.S1.hi₁).symm
  have hS1i2 : I.S1.i₂ = 3 + I.inX.length + I.inR.length + I.inY.idxOf I.S1.endLab := by
    rw [← hS1e]; exact (I.Ωr_nd.idxOf_getElem _ I.S1.hi₂).symm
  have hS2i1 : I.S2.i₁ = 3 + I.inX.length + I.inR.length + I.inY.idxOf I.S2.startLab := by
    rw [← hS2s]; exact (I.Ωr_nd.idxOf_getElem _ I.S2.hi₁).symm
  have hS2i2 : I.S2.i₂ = 1 + I.inX.idxOf I.S2.endLab := by
    rw [← hS2e]; exact (I.Ωr_nd.idxOf_getElem _ I.S2.hi₂).symm
  have hs12 : I.farR.s12 = I.inX.idxOf I.S2.endLab - I.inX.idxOf I.S1.startLab := by
    unfold TwoChordFar.s12
    rw [hS2i2, hS1i1, crossHostSteps_of_lt (by wr_omega) (by wr_omega)]; wr_omega
  have hs21 : I.farR.s21 = I.inY.idxOf I.S1.endLab - I.inY.idxOf I.S2.startLab := by
    unfold TwoChordFar.s21
    rw [hS1i2, hS2i1, crossHostSteps_of_lt (by wr_omega) (by wr_omega)]; wr_omega
  have harc1 : letterArcLabs I.Ωr I.S1.i₁ I.farR.s12 = letterSeg I.Xb I.S1.startLab I.S2.endLab := by
    rw [hS1i1, hs12, Xb, letterSeg_pad I.Xb_nd I.S1_ends.1 I.S2_ends.2, letterSeg_of_le (le_of_lt hX)]
    apply List.ext_getElem
    · simp [letterArcLabs]; wr_omega
    · intro d hd1 hd2
      have hd : d < I.inX.idxOf I.S2.endLab - I.inX.idxOf I.S1.startLab := by
        simpa [letterArcLabs] using hd1
      simp only [letterArcLabs, List.getElem_map, List.getElem_range, List.getElem_take,
        List.getElem_drop]
      rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ (by wr_omega))]
      have hidx : (1 + I.inX.idxOf I.S1.startLab + d) % I.Ωr.length =
          1 + I.inX.idxOf I.S1.startLab + d := Nat.mod_eq_of_lt (by wr_omega)
      have h1 : I.Ωr = ([I.x1] ++ I.inX) ++ ([I.xR] ++ I.inR ++ [I.yR] ++ I.inY ++ [I.y1] ++ I.inL) := by
        rw [I.Ωr_eq]; simp [List.append_assoc]
      simp only [hidx]
      rw [List.getElem_of_eq h1 (by wr_omega), List.getElem_append_left (by simp; wr_omega),
        List.getElem_append_right (by simp; wr_omega)]
      congr 1; simp; wr_omega
  have harc2 : letterArcLabs I.Ωr I.S2.i₁ I.farR.s21 = letterSeg I.Yb I.S2.startLab I.S1.endLab := by
    rw [hS2i1, hs21, Yb, letterSeg_pad I.Yb_nd I.S2_ends.1 I.S1_ends.2, letterSeg_of_le (le_of_lt hY)]
    apply List.ext_getElem
    · simp [letterArcLabs]; wr_omega
    · intro d hd1 hd2
      have hd : d < I.inY.idxOf I.S1.endLab - I.inY.idxOf I.S2.startLab := by
        simpa [letterArcLabs] using hd1
      simp only [letterArcLabs, List.getElem_map, List.getElem_range, List.getElem_take,
        List.getElem_drop]
      rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ (by wr_omega))]
      have hidx : (3 + I.inX.length + I.inR.length + I.inY.idxOf I.S2.startLab + d) % I.Ωr.length =
          3 + I.inX.length + I.inR.length + I.inY.idxOf I.S2.startLab + d := Nat.mod_eq_of_lt (by wr_omega)
      have h1 : I.Ωr = (([I.x1] ++ I.inX ++ [I.xR] ++ I.inR ++ [I.yR]) ++ I.inY) ++ ([I.y1] ++ I.inL) := by
        rw [I.Ωr_eq]; simp [List.append_assoc]
      simp only [hidx]
      rw [List.getElem_of_eq h1 (by wr_omega), List.getElem_append_left (by simp; wr_omega),
        List.getElem_append_right (by simp; wr_omega)]
      congr 1; simp; wr_omega
  unfold TwoChordFar.ν
  rw [harc1, harc2]


end LetterCrossHostInput

end

end MinorDecomp
