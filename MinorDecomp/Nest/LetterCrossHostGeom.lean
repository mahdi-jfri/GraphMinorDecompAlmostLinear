module

public import MinorDecomp.Nest.LetterCrossHostSeg
import MinorDecomp.Wram.FastArithHook

/-!
# Boundary combinatorics and face matching for the crosscap host (Lemma 10.7)

Given `I : LetterCrossHostInput S Z Vout Eout sph`, this file builds:
* `I.farA : TwoChordFar I.W1 I.W2` (far side of the refined annulus `Ma`) and
  `I.farR : TwoChordFar I.S2 I.S1` (middle of the refined rectangle `Mr`);
* the four corners `c0, c1, c2, c3` and six inner lists `sX, sG1, sY, sG2, sR, sL` for
  `crosscapBandSkeleton_full`;
* exact expressions `farA_ν_eq`, `farR_ν_eq` writing each far-cycle label list via `letterSeg`.
Also provides shared sub-block and rectangle far-split helpers reused by `LetterHandleHostGeom`.
-/

namespace MinorDecomp

@[expose] public section

/-! ## Shared sub-block, boundary-segment, and rectangle far-split helpers -/

theorem letterHost_nodup_of_sub_block {L pre mid post : List ℕ} (hnd : L.Nodup)
    (heq : L = pre ++ mid ++ post) : mid.Nodup :=
  (heq ▸ (List.sublist_append_right pre mid).trans (List.sublist_append_left _ _)).nodup hnd

theorem letterHost_disj_of_two_blocks {L p1 b1 p2 b2 p3 : List ℕ} (hnd : L.Nodup)
    (heq : L = p1 ++ b1 ++ p2 ++ b2 ++ p3) {v : ℕ} (h1 : v ∈ b1) : v ∉ b2 := fun h2 => by
  have hsplit : L = (p1 ++ b1 ++ p2) ++ (b2 ++ p3) := by rw [heq]; simp [List.append_assoc]
  rw [hsplit] at hnd
  exact (List.nodup_append.mp hnd).2.2 v (by simp [h1]) v (by simp [h2]) rfl

theorem letterHost_idxOf_sub_block {L pre mid post : List ℕ} (hnd : L.Nodup)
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

theorem letterHost_arcLabs_of_sub_block {L pre mid post : List ℕ}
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

theorem letterHost_cons_forward_bank_seg {a b : ℕ} {mid : List ℕ}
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

theorem letterHost_cons_tail_of_chord {M : NodeMap} {f : Fin M.F} {Ω : List ℕ}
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

theorem letterHost_rect_idxOf {Ω inX inY inR inL : List ℕ} {x1 xR yR y1 : ℕ}
    (hΩ_eq : Ω = [x1] ++ inX ++ [xR] ++ inR ++ [yR] ++ inY ++ [y1] ++ inL) (hΩ_nd : Ω.Nodup) :
    (∀ u ∈ inX, Ω.idxOf u = 1 + inX.idxOf u) ∧
    (∀ u ∈ inY, Ω.idxOf u = 3 + inX.length + inR.length + inY.idxOf u) :=
  ⟨fun _ hu => by
      simpa using letterHost_idxOf_sub_block hΩ_nd (pre := [x1])
        (post := [xR] ++ inR ++ [yR] ++ inY ++ [y1] ++ inL)
        (by rw [hΩ_eq]; simp [List.append_assoc]) hu,
    fun _ hu => by
      have h := letterHost_idxOf_sub_block hΩ_nd (pre := [x1] ++ inX ++ [xR] ++ inR ++ [yR])
        (post := [y1] ++ inL) (by rw [hΩ_eq]; simp [List.append_assoc]) hu
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h⟩

theorem letterHost_rect_twoChordFar {M : NodeMap} {f : Fin M.F} {Ω inX inY inR inL : List ℕ}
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
    have ⟨hXidx, hYidx⟩ := letterHost_rect_idxOf hΩ_eq hΩ_nd
    have hlt1 := List.idxOf_lt_length_of_mem hS2.2
    have hlt2 := List.idxOf_lt_length_of_mem hS1.2
    have hS1i1 : S1.i₁ = Ω.idxOf S1.startLab := (hΩ_nd.idxOf_getElem _ S1.hi₁).symm
    have hS1i2 : S1.i₂ = Ω.idxOf S1.endLab := (hΩ_nd.idxOf_getElem _ S1.hi₂).symm
    have hS2i1 : S2.i₁ = Ω.idxOf S2.startLab := (hΩ_nd.idxOf_getElem _ S2.hi₁).symm
    have hS2i2 : S2.i₂ = Ω.idxOf S2.endLab := (hΩ_nd.idxOf_getElem _ S2.hi₂).symm
    change letterSteps Ω.length S2.i₂ S1.i₁ + letterSteps Ω.length S2.i₁ S2.i₂ +
      letterSteps Ω.length S1.i₂ S2.i₁ + letterSteps Ω.length S1.i₁ S1.i₂ = Ω.length
    rw [hS1i1, hS1i2, hS2i1, hS2i2, hXidx _ hS1.1, hXidx _ hS2.2, hYidx _ hS2.1, hYidx _ hS1.2,
      crossHostSteps_of_lt (by wr_omega) (by wr_omega),
      crossHostSteps_of_lt (by wr_omega) (by wr_omega),
      crossHostSteps_of_lt (by wr_omega) (by wr_omega),
      crossHostSteps_of_gt (by wr_omega) (by wr_omega)]
    wr_omega

theorem letterHost_rect_far_ν_eq {M : NodeMap} {f : Fin M.F} {Ω inX inY inR inL : List ℕ}
    {x1 xR yR y1 : ℕ} {S1 S2 : LetterChord M f Ω}
    (F : TwoChordFar S2 S1) (hΩ_eq : Ω = [x1] ++ inX ++ [xR] ++ inR ++ [yR] ++ inY ++ [y1] ++ inL)
    (hΩ_nd : Ω.Nodup) (hXb_nd : ([x1] ++ inX ++ [xR]).Nodup) (hYb_nd : ([yR] ++ inY ++ [y1]).Nodup)
    (hS1 : S1.startLab ∈ inX ∧ S1.endLab ∈ inY) (hS2 : S2.startLab ∈ inY ∧ S2.endLab ∈ inX)
    (hX : inX.idxOf S1.startLab < inX.idxOf S2.endLab)
    (hY : inY.idxOf S2.startLab < inY.idxOf S1.endLab) :
    F.ν = letterSeg ([x1] ++ inX ++ [xR]) S1.startLab S2.endLab ++ S2.nds.reverse.dropLast ++
      letterSeg ([yR] ++ inY ++ [y1]) S2.startLab S1.endLab ++ S1.nds.reverse.dropLast := by
  have hlen : Ω.length = 4 + inX.length + inR.length + inY.length + inL.length := by rw [hΩ_eq]; simp; wr_omega
  have ⟨hXidx, hYidx⟩ := letterHost_rect_idxOf hΩ_eq hΩ_nd
  have hS1i1 : S1.i₁ = 1 + inX.idxOf S1.startLab := (hΩ_nd.idxOf_getElem _ S1.hi₁).symm.trans (hXidx _ hS1.1)
  have hS2i2 : S2.i₂ = 1 + inX.idxOf S2.endLab := (hΩ_nd.idxOf_getElem _ S2.hi₂).symm.trans (hXidx _ hS2.2)
  have hS2i1 : S2.i₁ = 3 + inX.length + inR.length + inY.idxOf S2.startLab :=
    (hΩ_nd.idxOf_getElem _ S2.hi₁).symm.trans (hYidx _ hS2.1)
  have hS1i2 : S1.i₂ = 3 + inX.length + inR.length + inY.idxOf S1.endLab :=
    (hΩ_nd.idxOf_getElem _ S1.hi₂).symm.trans (hYidx _ hS1.2)
  have hlt1 := List.idxOf_lt_length_of_mem hS2.2
  have hlt2 := List.idxOf_lt_length_of_mem hS1.2
  have hs12 : F.s12 = inX.idxOf S2.endLab - inX.idxOf S1.startLab := by
    unfold TwoChordFar.s12; rw [hS2i2, hS1i1, crossHostSteps_of_lt (by wr_omega) (by wr_omega)]; wr_omega
  have hs21 : F.s21 = inY.idxOf S1.endLab - inY.idxOf S2.startLab := by
    unfold TwoChordFar.s21; rw [hS1i2, hS2i1, crossHostSteps_of_lt (by wr_omega) (by wr_omega)]; wr_omega
  have ha1 : letterArcLabs Ω S1.i₁ F.s12 = letterSeg ([x1] ++ inX ++ [xR]) S1.startLab S2.endLab := by
    rw [hS1i1, hs12, letterSeg_pad hXb_nd hS1.1 hS2.2]
    exact letterHost_arcLabs_of_sub_block (pre := [x1])
      (post := [xR] ++ inR ++ [yR] ++ inY ++ [y1] ++ inL) (by rw [hΩ_eq]; simp [List.append_assoc]) hS2.2 hX
  have ha2 : letterArcLabs Ω S2.i₁ F.s21 = letterSeg ([yR] ++ inY ++ [y1]) S2.startLab S1.endLab := by
    rw [hS2i1, hs21, letterSeg_pad hYb_nd hS2.1 hS1.2]
    have hpre : ([x1] ++ inX ++ [xR] ++ inR ++ [yR]).length = 3 + inX.length + inR.length := by simp; wr_omega
    rw [← hpre]
    exact letterHost_arcLabs_of_sub_block (pre := [x1] ++ inX ++ [xR] ++ inR ++ [yR])
      (post := [y1] ++ inL) (by rw [hΩ_eq]; simp [List.append_assoc]) hS1.2 hY
  unfold TwoChordFar.ν; rw [ha1, ha2]

namespace LetterCrossHostInput

variable {S : Society} {n : ℕ} {Z : Finset ℕ} {Vout Eout : Set ℕ} {sph : BandSphere S.graph n}
  (I : LetterCrossHostInput S Z Vout Eout sph)

/-- The `X` boundary, `[x1] ++ inX ++ [xR]`. -/
def Xb : List ℕ := [I.x1] ++ I.inX ++ [I.xR]

/-- The `Y` boundary, `[yR] ++ inY ++ [y1]`. -/
def Yb : List ℕ := [I.yR] ++ I.inY ++ [I.y1]

/-- The outside face label list `letterCrossFt`. -/
def ft : List ℕ := letterCrossFt I.W1 I.S1 I.W2 I.S2 I.Xb I.Yb

theorem Ωr_sub_inX_nd : I.inX.Nodup :=
  letterHost_nodup_of_sub_block I.Ωr_nd (pre := [I.x1])
    (post := [I.xR] ++ I.inR ++ [I.yR] ++ I.inY ++ [I.y1] ++ I.inL)
    (by rw [I.Ωr_eq]; simp [List.append_assoc])

theorem Ωr_sub_inY_nd : I.inY.Nodup :=
  letterHost_nodup_of_sub_block I.Ωr_nd (pre := [I.x1] ++ I.inX ++ [I.xR] ++ I.inR ++ [I.yR])
    (post := [I.y1] ++ I.inL) (by rw [I.Ωr_eq]; simp [List.append_assoc])

theorem Xb_nd : I.Xb.Nodup :=
  letterHost_nodup_of_sub_block I.Ωr_nd (pre := [])
    (post := I.inR ++ [I.yR] ++ I.inY ++ [I.y1] ++ I.inL)
    (by rw [I.Ωr_eq]; unfold Xb; simp [List.append_assoc])

theorem Yb_nd : I.Yb.Nodup :=
  letterHost_nodup_of_sub_block I.Ωr_nd (pre := [I.x1] ++ I.inX ++ [I.xR] ++ I.inR)
    (post := I.inL) (by rw [I.Ωr_eq]; unfold Yb; simp [List.append_assoc])

theorem inX_disj_inY {v : ℕ} (hx : v ∈ I.inX) : v ∉ I.inY :=
  letterHost_disj_of_two_blocks I.Ωr_nd (p1 := [I.x1]) (p2 := [I.xR] ++ I.inR ++ [I.yR])
    (p3 := [I.y1] ++ I.inL) (by rw [I.Ωr_eq]; simp [List.append_assoc]) hx

theorem iX0_lt : max (I.inX.idxOf I.W2.startLab) (I.inX.idxOf I.S1.startLab) < I.inX.length := by
  have h1 := List.idxOf_lt_length_of_mem I.W1_ends.2; have h2 := I.order_X; wr_omega

theorem iX1_lt : min (I.inX.idxOf I.W1.endLab) (I.inX.idxOf I.S2.endLab) < I.inX.length := by
  have h1 := List.idxOf_lt_length_of_mem I.W1_ends.2; wr_omega

theorem iY0_lt : max (I.inY.idxOf I.W2.endLab) (I.inY.idxOf I.S2.startLab) < I.inY.length := by
  have h1 := List.idxOf_lt_length_of_mem I.W1_ends.1; have h2 := I.order_Y; wr_omega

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

theorem cons_sX : [I.c0] ++ I.sX = letterSeg I.Xb I.c0 I.c1 :=
  letterHost_cons_forward_bank_seg I.Xb_nd I.Ωr_sub_inX_nd I.order_X I.iX1_lt

theorem cons_sY : [I.c2] ++ I.sY = letterSeg I.Yb I.c2 I.c3 := by
  rw [Yb, letterSeg_pad I.Yb_nd I.c2_mem_inY I.c3_mem_inY,
    letterSeg_of_gt (by rw [I.idxOf_c2, I.idxOf_c3]; exact I.order_Y), I.idxOf_c2, I.idxOf_c3]
  have h1 : I.iY0 < I.iY1 := I.order_Y; have h2 : I.iY1 < I.inY.length := I.iY1_lt
  apply List.ext_getElem
  · simp [sY]; wr_omega
  · intro k hk1 _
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
  rw [sY, List.reverse_reverse]
  exact letterHost_cons_forward_bank_seg I.Yb_nd I.Ωr_sub_inY_nd I.order_Y I.iY1_lt

theorem cons_sG1 :
    [I.c1] ++ I.sG1 =
      letterSeg I.Xb I.c1 I.W1.endLab ++ I.W1.nds.reverse.dropLast ++
        letterSeg I.Yb I.W1.startLab I.c2 :=
  letterHost_cons_tail_of_chord I.W1 (by simp [Xb, I.c1_mem_inX]) (by simp [Xb, I.W1_ends.2]) _

theorem cons_sG2 :
    [I.c3] ++ I.sG2 =
      letterSeg I.Yb I.c3 I.W2.endLab ++ I.W2.nds.reverse.dropLast ++
        letterSeg I.Xb I.W2.startLab I.c0 :=
  letterHost_cons_tail_of_chord I.W2 (by simp [Yb, I.c3_mem_inY]) (by simp [Yb, I.W2_ends.2]) _

theorem cons_sR :
    [I.c1] ++ I.sR =
      letterSeg I.Xb I.c1 I.S2.endLab ++ I.S2.nds.reverse.dropLast ++
        letterSeg I.Yb I.S2.startLab I.c3 :=
  letterHost_cons_tail_of_chord I.S2 (by simp [Xb, I.c1_mem_inX]) (by simp [Xb, I.S2_ends.2]) _

theorem cons_sL :
    [I.c2] ++ I.sL =
      letterSeg I.Yb I.c2 I.S1.endLab ++ I.S1.nds.reverse.dropLast ++
        letterSeg I.Xb I.S1.startLab I.c0 :=
  letterHost_cons_tail_of_chord I.S1 (by simp [Yb, I.c2_mem_inY]) (by simp [Yb, I.S1_ends.2]) _

/-! ## Building `TwoChordFar` for `Ma` and `Mr` -/

theorem idxOf_Ωa_rot_inX_pub {u : ℕ} (hu : u ∈ I.inX) :
    (I.Ωa.rotate I.shift).idxOf u = 1 + I.inX.idxOf u := by
  simpa using letterHost_idxOf_sub_block (List.nodup_rotate.mpr I.Ωa_nd) (pre := [I.x1])
    (post := [I.xR] ++ I.G1 ++ [I.y1] ++ I.inY.reverse ++ [I.yR] ++ I.G2)
    (by rw [I.Ωa_eq]; simp [List.append_assoc]) hu

theorem idxOf_Ωa_rot_inY_pub {u : ℕ} (hu : u ∈ I.inY) :
    (I.Ωa.rotate I.shift).idxOf u =
      3 + I.inX.length + I.G1.length + (I.inY.length - 1 - I.inY.idxOf u) := by
  have h := letterHost_idxOf_sub_block (List.nodup_rotate.mpr I.Ωa_nd)
    (pre := [I.x1] ++ I.inX ++ [I.xR] ++ I.G1 ++ [I.y1])
    (post := [I.yR] ++ I.G2) (by rw [I.Ωa_eq]; simp [List.append_assoc]) (List.mem_reverse.mpr hu)
  have hrev : I.inY.reverse.idxOf u = I.inY.length - 1 - I.inY.idxOf u := by
    have hlt := List.idxOf_lt_length_of_mem hu
    have hget : I.inY.reverse[I.inY.length - 1 - I.inY.idxOf u]'(by simp; wr_omega) = u := by
      rw [List.getElem_reverse]
      exact (show I.inY[_] = I.inY[I.inY.idxOf u]'hlt by congr 1; wr_omega).trans (List.getElem_idxOf hlt)
    have h1 := (List.nodup_reverse.mpr I.Ωr_sub_inY_nd).idxOf_getElem (I.inY.length - 1 - I.inY.idxOf u) (by simp; wr_omega)
    rwa [hget] at h1
  rw [hrev] at h; simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

/-- Positions of the four annulus chord endpoints in `I.Ωa.rotate I.shift`. -/
theorem Ωa_rot_positions :
    let Ωa' := I.Ωa.rotate I.shift
    Ωa'.idxOf I.W2.startLab = 1 + I.inX.idxOf I.W2.startLab ∧
    Ωa'.idxOf I.W1.endLab = 1 + I.inX.idxOf I.W1.endLab ∧
    Ωa'.idxOf I.W1.startLab = 3 + I.inX.length + I.G1.length +
      (I.inY.length - 1 - I.inY.idxOf I.W1.startLab) ∧
    Ωa'.idxOf I.W2.endLab = 3 + I.inX.length + I.G1.length +
      (I.inY.length - 1 - I.inY.idxOf I.W2.endLab) :=
  ⟨I.idxOf_Ωa_rot_inX_pub I.W2_ends.1, I.idxOf_Ωa_rot_inX_pub I.W1_ends.2,
    I.idxOf_Ωa_rot_inY_pub I.W1_ends.1, I.idxOf_Ωa_rot_inY_pub I.W2_ends.2⟩

/-- `TwoChordFar` for the refined annulus `Ma` with chords `W1, W2`. -/
theorem farA : TwoChordFar I.W1 I.W2 where
  hf_simple := I.fa_simple
  hdisj := I.W_disj
  hsum := by
    obtain ⟨hW2s, hW1e, hW1s, hW2e⟩ := I.Ωa_rot_positions
    have hrot_len : (I.Ωa.rotate I.shift).length = I.Ωa.length := by simp
    have hlen : I.Ωa.length = 4 + I.inX.length + I.G1.length + I.inY.length + I.G2.length := by
      rw [← hrot_len, I.Ωa_eq]; simp; wr_omega
    have hX : I.inX.idxOf I.W2.startLab < I.inX.idxOf I.W1.endLab := by have := I.order_X; wr_omega
    have hY : I.inY.idxOf I.W2.endLab < I.inY.idxOf I.W1.startLab := by have := I.order_Y; wr_omega
    have hlt1 := List.idxOf_lt_length_of_mem I.W1_ends.2
    have hlt2 := List.idxOf_lt_length_of_mem I.W1_ends.1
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
    I.Ωr.idxOf I.S1.endLab = 3 + I.inX.length + I.inR.length + I.inY.idxOf I.S1.endLab :=
  let ⟨hX, hY⟩ := letterHost_rect_idxOf I.Ωr_eq I.Ωr_nd
  ⟨hX _ I.S1_ends.1, hX _ I.S2_ends.2, hY _ I.S2_ends.1, hY _ I.S1_ends.2⟩

/-- `TwoChordFar` for the refined rectangle `Mr` with chords `S2, S1`. -/
theorem farR : TwoChordFar I.S2 I.S1 :=
  letterHost_rect_twoChordFar I.fr_simple I.Ωr_eq I.Ωr_nd I.S_disj I.S1_ends I.S2_ends
    (by have := I.order_X; wr_omega) (by have := I.order_Y; wr_omega)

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
  have hlt1 := List.idxOf_lt_length_of_mem I.W1_ends.2
  have hlt2 := List.idxOf_lt_length_of_mem I.W1_ends.1
  have hs12 : I.farA.s12 = I.inX.idxOf I.W1.endLab - I.inX.idxOf I.W2.startLab := by
    unfold TwoChordFar.s12; rw [letterSteps_of_rotate I.Ωa_nd I.shift I.W1.hi₂ I.W2.hi₁]
    change letterSteps _ ((I.Ωa.rotate I.shift).idxOf I.W1.endLab) ((I.Ωa.rotate I.shift).idxOf I.W2.startLab) = _
    rw [hW1e, hW2s, hrot_len, crossHostSteps_of_lt (by wr_omega) (by wr_omega)]; wr_omega
  have hs21 : I.farA.s21 = I.inY.idxOf I.W1.startLab - I.inY.idxOf I.W2.endLab := by
    unfold TwoChordFar.s21; rw [letterSteps_of_rotate I.Ωa_nd I.shift I.W2.hi₂ I.W1.hi₁]
    change letterSteps _ ((I.Ωa.rotate I.shift).idxOf I.W2.endLab) ((I.Ωa.rotate I.shift).idxOf I.W1.startLab) = _
    rw [hW2e, hW1s, hrot_len, crossHostSteps_of_lt (by wr_omega) (by wr_omega)]; wr_omega
  have harc1 : letterArcLabs I.Ωa I.W2.i₁ I.farA.s12 = letterSeg I.Xb I.W2.startLab I.W1.endLab := by
    rw [arcLabs_rotate I.Ωa_nd I.shift I.W2.i₁ I.farA.s12 I.W2.hi₁]
    change letterArcLabs (I.Ωa.rotate I.shift) ((I.Ωa.rotate I.shift).idxOf I.W2.startLab) I.farA.s12 = _
    rw [hW2s, hs12, Xb, letterSeg_pad I.Xb_nd I.W2_ends.1 I.W1_ends.2]
    exact letterHost_arcLabs_of_sub_block (pre := [I.x1])
      (post := [I.xR] ++ I.G1 ++ [I.y1] ++ I.inY.reverse ++ [I.yR] ++ I.G2)
      (by rw [I.Ωa_eq]; simp [List.append_assoc]) I.W1_ends.2 hX
  have harc2 : letterArcLabs I.Ωa I.W1.i₁ I.farA.s21 = letterSeg I.Yb I.W1.startLab I.W2.endLab := by
    rw [arcLabs_rotate I.Ωa_nd I.shift I.W1.i₁ I.farA.s21 I.W1.hi₁]
    change letterArcLabs (I.Ωa.rotate I.shift) ((I.Ωa.rotate I.shift).idxOf I.W1.startLab) I.farA.s21 = _
    rw [hW1s, hs21, Yb, letterSeg_pad I.Yb_nd I.W1_ends.1 I.W2_ends.2, letterSeg_of_gt hY]
    apply List.ext_getElem
    · simp [letterArcLabs]; wr_omega
    · intro d hd1 _
      have hd : d < I.inY.idxOf I.W1.startLab - I.inY.idxOf I.W2.endLab := by simpa [letterArcLabs] using hd1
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
  unfold TwoChordFar.ν; rw [harc1, harc2]

theorem farR_ν_eq :
    I.farR.ν =
      letterSeg I.Xb I.S1.startLab I.S2.endLab ++ I.S2.nds.reverse.dropLast ++
        letterSeg I.Yb I.S2.startLab I.S1.endLab ++ I.S1.nds.reverse.dropLast :=
  letterHost_rect_far_ν_eq I.farR I.Ωr_eq I.Ωr_nd I.Xb_nd I.Yb_nd I.S1_ends I.S2_ends
    (by have := I.order_X; wr_omega) (by have := I.order_Y; wr_omega)

end LetterCrossHostInput

end

end MinorDecomp
