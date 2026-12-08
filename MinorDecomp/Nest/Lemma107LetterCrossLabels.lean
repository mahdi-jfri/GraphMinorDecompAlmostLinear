module

public import MinorDecomp.Nest.Lemma107LetterCrossCuts
public import MinorDecomp.Nest.Lemma107LetterRingSep
import MinorDecomp.Wram.FastArithHook

/-!
# The labels of the cycle skeleton of a crosscap band

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) cuts the closed inside of the
extra level cycle into four pieces `W1, S1, W2, S2` around the opening. We paste them into the prism
over a square (`letterRing4Skeleton`). Here we choose its labels (`Chords.labels`) and check that
the quadrilateral of each piece reads the cut of its chord (`Chords.quad0_eq`, ...).

* The corners on the opening are the four corners of the rectangle: `xR, y1, x1, yR`. The edges of
  the opening carry the first gap, the left side, the second gap and the right side.
* Two neighboring pieces share a stretch of a boundary: from the corner of the rectangle up to the
  nearer of their two ends. This stretch is the seam between them, and its far end is the outer
  corner (`b0p`, ...). The rest of each boundary stretch, and the inner nodes of the chord, form the
  outer side of the piece.

We cut the boundaries into runs with `letterSlice`.
-/

namespace MinorDecomp

@[expose] public section

/-! ## Runs of a list -/

/-- The run of `l` from place `a` up to place `b`, `b` left out. -/
def letterSlice (l : List ℕ) (a b : ℕ) : List ℕ := (l.drop a).take (b - a)

theorem letterSlice_append {l : List ℕ} {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    letterSlice l a b ++ letterSlice l b c = letterSlice l a c := by
  unfold letterSlice
  rw [show c - a = (b - a) + (c - b) by wr_omega, List.take_add, List.drop_drop,
    show a + (b - a) = b by wr_omega]

theorem letterSlice_single {l : List ℕ} {a : ℕ} (h : a < l.length) :
    letterSlice l a (a + 1) = [l.getD a 0] := by
  unfold letterSlice
  rw [List.drop_eq_getElem_cons h, Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ h,
    List.take_succ_cons, List.take_zero]

theorem letterSlice_zero (l : List ℕ) (b : ℕ) : letterSlice l 0 b = l.take b := by
  simp [letterSlice]

theorem letterSlice_end {l : List ℕ} {a b : ℕ} (h : l.length ≤ b) :
    letterSlice l a b = l.drop a := by
  unfold letterSlice
  rw [List.take_of_length_le (by simp; wr_omega)]

theorem letterSlice_empty {l : List ℕ} {a b : ℕ} (h : b ≤ a) : letterSlice l a b = [] := by
  simp [letterSlice, Nat.sub_eq_zero_of_le h]

theorem letterSlice_sublist (l : List ℕ) (a b : ℕ) : (letterSlice l a b).Sublist l :=
  (List.take_sublist _ _).trans (List.drop_sublist _ _)

theorem letterSlice_count_add {l : List ℕ} {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (x : ℕ) :
    (letterSlice l a b).count x + (letterSlice l b c).count x = (letterSlice l a c).count x := by
  rw [← letterSlice_append hab hbc, List.count_append]

theorem letterSlice_count_le (l : List ℕ) (a b x : ℕ) : (letterSlice l a b).count x ≤ l.count x :=
  (letterSlice_sublist l a b).count_le x

/-- Two runs that start after the smaller of two places count as one run. -/
theorem letterSlice_count_min (l : List ℕ) (p q x : ℕ) :
    (letterSlice l (min p q + 1) (p + 1)).count x + (letterSlice l (min p q + 1) (q + 1)).count x
      = (letterSlice l (min p q + 1) (max p q + 1)).count x := by
  rcases le_total p q with h | h
  · rw [min_eq_left h, max_eq_right h, letterSlice_empty (le_refl _)]; simp
  · rw [min_eq_right h, max_eq_left h, letterSlice_empty (le_refl _)]; simp

/-- Two runs that end at the larger of two places count as one run. -/
theorem letterSlice_count_max (l : List ℕ) (p q x : ℕ) :
    (letterSlice l p (max p q)).count x + (letterSlice l q (max p q)).count x
      = (letterSlice l (min p q) (max p q)).count x := by
  rcases le_total p q with h | h
  · rw [min_eq_left h, max_eq_right h, letterSlice_empty (le_refl q)]; simp
  · rw [min_eq_right h, max_eq_left h, letterSlice_empty (le_refl p)]; simp

/-- **Counting the runs of a boundary.** Cut a list of length `L` at the places
`0 < 1 ≤ e₁ < e₁ + 1 ≤ m₁ + 1 ≤ m₂ ≤ e₂ < e₂ + 1 ≤ L - 1 < L`. The runs, without the run from
`m₁ + 1` to `m₂`, hold each element at most as often as the list. -/
theorem letterBank_count {l : List ℕ} {e₁ m₁ m₂ e₂ : ℕ} (h1 : 1 ≤ e₁) (h2 : e₁ ≤ m₁)
    (h3 : m₁ < m₂) (h4 : m₂ ≤ e₂) (h5 : e₂ + 2 ≤ l.length) (x : ℕ) :
    (letterSlice l 0 1).count x + (letterSlice l 1 e₁).count x +
      (letterSlice l e₁ (e₁ + 1)).count x + (letterSlice l (e₁ + 1) (m₁ + 1)).count x +
      (letterSlice l m₂ e₂).count x + (letterSlice l e₂ (e₂ + 1)).count x +
      (letterSlice l (e₂ + 1) (l.length - 1)).count x +
      (letterSlice l (l.length - 1) l.length).count x ≤ l.count x := by
  have a1 := letterSlice_count_add (l := l) (show 0 ≤ 1 by wr_omega) h1 x
  have a2 := letterSlice_count_add (l := l) (show 0 ≤ e₁ by wr_omega) (show e₁ ≤ e₁ + 1 by wr_omega) x
  have a3 := letterSlice_count_add (l := l) (show 0 ≤ e₁ + 1 by wr_omega)
    (show e₁ + 1 ≤ m₁ + 1 by wr_omega) x
  have a4 := letterSlice_count_add (l := l) (show 0 ≤ m₁ + 1 by wr_omega)
    (show m₁ + 1 ≤ m₂ by wr_omega) x
  have b1 := letterSlice_count_add (l := l) h4 (show e₂ ≤ e₂ + 1 by wr_omega) x
  have b2 := letterSlice_count_add (l := l) (show m₂ ≤ e₂ + 1 by wr_omega)
    (show e₂ + 1 ≤ l.length - 1 by wr_omega) x
  have b3 := letterSlice_count_add (l := l) (show m₂ ≤ l.length - 1 by wr_omega)
    (show l.length - 1 ≤ l.length by wr_omega) x
  have c1 := letterSlice_count_add (l := l) (show 0 ≤ m₂ by wr_omega)
    (show m₂ ≤ l.length by wr_omega) x
  have c2 := letterSlice_count_le l 0 l.length x
  wr_omega

/-- A function on `Fin 4` from its four values. -/
def letterFin4 {α : Type*} (a b c d : α) : Fin 4 → α
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c
  | ⟨3, _⟩ => d

/-- The next place around a square. -/
def letterNext4 (i : Fin 4) : Fin 4 := ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by norm_num)⟩

namespace LetterCrossSetup

variable {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
  {arcChoice : Fin R.cells.length → Bool} {s p n c : ℕ} {hn : 10 ≤ n} {hs : 0 < s}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {hc_room : c + wallBandStepD p * n < s}
  {mP g1 g2 : ℕ} {P_paths : Fin mP → Path} {radX₀ radY₀ : Fin mP → Path}
  {radG1 : Fin g1 → Path} {radG2 : Fin g2 → Path}
  {su : LetterCrossSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2}

/-! ## The corners of the rectangle on the boundaries -/

/-- The corner `x1` of the rectangle, in `G`. -/
abbrev x1' (su : LetterCrossSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2) :
    ℕ := su.ext.rc.emb.vEmb su.prep.rect.x1

/-- The corner `xR` of the rectangle, in `G`. -/
abbrev xR' (su : LetterCrossSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2) :
    ℕ := su.ext.rc.emb.vEmb su.prep.rect.xR

/-- The corner `y1` of the rectangle, in `G`. -/
abbrev y1' (su : LetterCrossSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2) :
    ℕ := su.ext.rc.emb.vEmb su.prep.rect.y1

/-- The corner `yR` of the rectangle, in `G`. -/
abbrev yR' (su : LetterCrossSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2) :
    ℕ := su.ext.rc.emb.vEmb su.prep.rect.yR

theorem Xb_first : letterSlice su.Xb 0 1 = [su.x1'] := by simp [letterSlice, Xb]

theorem Yb_first : letterSlice su.Yb 0 1 = [su.y1'] := by simp [letterSlice, Yb]

theorem Xb_last : letterSlice su.Xb (su.Xb.length - 1) su.Xb.length = [su.xR'] := by
  rw [letterSlice_end (le_refl _)]
  simp [Xb]

theorem Yb_last : letterSlice su.Yb (su.Yb.length - 1) su.Yb.length = [su.yR'] := by
  rw [letterSlice_end (le_refl _)]
  simp [Yb]

/-! ## The labels -/

namespace Chords

variable (ch : su.Chords)

/-- The place of the outer corner `b0` on the `X` boundary: the later end of path `b*`. -/
def b0p (_ : su.Chords) : ℕ := max su.pwB su.pcB

/-- The place of the outer corner `b1` on the `Y` boundary: the earlier end of path `a*`. -/
def b1p (_ : su.Chords) : ℕ := min su.qwA su.qcA

/-- The place of the outer corner `b2` on the `X` boundary: the earlier end of path `a*`. -/
def b2p (_ : su.Chords) : ℕ := min su.pwA su.pcA

/-- The place of the outer corner `b3` on the `Y` boundary: the later end of path `b*`. -/
def b3p (_ : su.Chords) : ℕ := max su.qwB su.qcB

/-- The outer side of piece `W1`, from `b0` to `b1`. -/
def inO0 : List ℕ :=
  (letterSlice su.Yb (ch.b1p + 1) (su.qwA + 1) ++ ch.W1.mid ++ letterSlice su.Xb su.pwB ch.b0p).reverse

/-- The outer side of piece `S1`, from `b1` to `b2`. -/
def inO1 : List ℕ :=
  (letterSlice su.Xb (ch.b2p + 1) (su.pcA + 1) ++ ch.S1.mid ++
    (letterSlice su.Yb (ch.b1p + 1) (su.qcA + 1)).reverse).reverse

/-- The outer side of piece `W2`, from `b2` to `b3`. -/
def inO2 : List ℕ :=
  letterSlice su.Xb (ch.b2p + 1) (su.pwA + 1) ++ ch.W2.mid ++ letterSlice su.Yb su.qwB ch.b3p

/-- The outer side of piece `S2`, from `b3` to `b0`. -/
def inO3 : List ℕ :=
  ((letterSlice su.Xb su.pcB ch.b0p).reverse ++ ch.S2.mid.reverse ++
    letterSlice su.Yb su.qcB ch.b3p).reverse

/-- **The labels of the cycle skeleton of a crosscap.** Piece `0` is `W1`, piece `1` is `S1`,
piece `2` is `W2`, piece `3` is `S2`. -/
def labels : LetterRingLabels 4 where
  sc := letterNext4
  a := letterFin4 su.xR' su.y1' su.x1' su.yR'
  b := letterFin4 (su.Xb.getD ch.b0p 0) (su.Yb.getD ch.b1p 0) (su.Xb.getD ch.b2p 0)
    (su.Yb.getD ch.b3p 0)
  inI := letterFin4 su.prep.inG1 su.Ls su.prep.inG2.reverse su.Rs.reverse
  inO := letterFin4 ch.inO0 ch.inO1 ch.inO2 ch.inO3
  inR := letterFin4 (letterSlice su.Xb (ch.b0p + 1) (su.Xb.length - 1)).reverse
    (letterSlice su.Yb 1 ch.b1p) (letterSlice su.Xb 1 ch.b2p)
    (letterSlice su.Yb (ch.b3p + 1) (su.Yb.length - 1)).reverse

/-! ## Each quadrilateral reads the cut of its chord -/

/-- **Piece `W1`.** -/
theorem quad0_eq : ∃ r, ch.labels.quad 0 = ch.W1.ν.rotate r := by
  have hp := su.ends_pos
  have ho := su.ends_order
  have hb0 : ch.b0p = max su.pwB su.pcB := rfl
  have hb1 : ch.b1p = min su.qwA su.qcA := rfl
  wr_set LX := su.Xb.length
  wr_set LY := su.Yb.length
  refine ⟨([su.wY su.aS] ++ ch.W1.mid ++ letterSlice su.Xb su.pwB (LX - 1)).length, ?_⟩
  have hXd : su.Xb.drop su.pwB = letterSlice su.Xb su.pwB (LX - 1) ++ [su.xR'] := by
    rw [← Xb_last, letterSlice_append (by wr_omega) (by wr_omega), letterSlice_end (le_refl _)]
  rw [ch.W1_ν, hXd, show [su.wY su.aS] ++ ch.W1.mid ++
      (letterSlice su.Xb su.pwB (LX - 1) ++ [su.xR'] ++ su.prep.inG1 ++ su.Yb.take su.qwA) =
      ([su.wY su.aS] ++ ch.W1.mid ++ letterSlice su.Xb su.pwB (LX - 1)) ++
      ([su.xR'] ++ su.prep.inG1 ++ su.Yb.take su.qwA) by simp only [List.append_assoc],
    List.rotate_append_length_eq]
  -- The `Y` run and the `X` run, cut at the outer corners.
  have hY : su.Yb.take su.qwA ++ [su.wY su.aS] = [su.y1'] ++ letterSlice su.Yb 1 ch.b1p ++
      [su.Yb.getD ch.b1p 0] ++ letterSlice su.Yb (ch.b1p + 1) (su.qwA + 1) := by
    rw [← Yb_first, ← letterSlice_single (show ch.b1p < LY by wr_omega),
      ← su.Yb_get_qwA, ← List.getD_eq_getElem _ 0, ← letterSlice_single (show su.qwA < LY by wr_omega),
      ← letterSlice_zero, letterSlice_append (by wr_omega) (by wr_omega),
      letterSlice_append (by wr_omega) (by wr_omega), letterSlice_append (by wr_omega) (by wr_omega),
      letterSlice_append (by wr_omega) (by wr_omega)]
  have hX : letterSlice su.Xb su.pwB (LX - 1) = letterSlice su.Xb su.pwB ch.b0p ++
      [su.Xb.getD ch.b0p 0] ++ letterSlice su.Xb (ch.b0p + 1) (LX - 1) := by
    rw [← letterSlice_single (show ch.b0p < LX by wr_omega), letterSlice_append (by wr_omega) (by wr_omega),
      letterSlice_append (by wr_omega) (by wr_omega)]
  simp only [LetterRingLabels.quad, labels, letterNext4, letterFin4, inO0, List.reverse_reverse]
  rw [hX]
  have hY' := congrArg (· ++ (ch.W1.mid ++ (letterSlice su.Xb su.pwB ch.b0p ++
    ([su.Xb.getD ch.b0p 0] ++ letterSlice su.Xb (ch.b0p + 1) (LX - 1))))) hY
  simp only [List.append_assoc] at hY' ⊢
  rw [hY']

/-- **Piece `S1`.** -/
theorem quad1_eq : ∃ r, ch.labels.quad 1 = ch.S1.ν.rotate r := by
  have hp := su.ends_pos
  have ho := su.ends_order
  have hb1 : ch.b1p = min su.qwA su.qcA := rfl
  have hb2 : ch.b2p = min su.pwA su.pcA := rfl
  wr_set LX := su.Xb.length
  wr_set LY := su.Yb.length
  refine ⟨([su.cX su.aS] ++ ch.S1.mid ++ (letterSlice su.Yb 1 (su.qcA + 1)).reverse).length, ?_⟩
  have hYt : (su.Yb.take (su.qcA + 1)).reverse =
      (letterSlice su.Yb 1 (su.qcA + 1)).reverse ++ [su.y1'] := by
    rw [show ([su.y1'] : List ℕ) = [su.y1'].reverse from rfl, ← Yb_first, ← List.reverse_append,
      letterSlice_append (by wr_omega) (by wr_omega), letterSlice_zero]
  rw [ch.S1_ν, hYt, show [su.cX su.aS] ++ ch.S1.mid ++
      ((letterSlice su.Yb 1 (su.qcA + 1)).reverse ++ [su.y1'] ++ su.Ls ++ su.Xb.take su.pcA) =
      ([su.cX su.aS] ++ ch.S1.mid ++ (letterSlice su.Yb 1 (su.qcA + 1)).reverse) ++
      ([su.y1'] ++ su.Ls ++ su.Xb.take su.pcA) by simp only [List.append_assoc],
    List.rotate_append_length_eq]
  have hX : su.Xb.take su.pcA ++ [su.cX su.aS] = [su.x1'] ++ letterSlice su.Xb 1 ch.b2p ++
      [su.Xb.getD ch.b2p 0] ++ letterSlice su.Xb (ch.b2p + 1) (su.pcA + 1) := by
    rw [← Xb_first, ← letterSlice_single (show ch.b2p < LX by wr_omega),
      ← su.Xb_get_pcA, ← List.getD_eq_getElem _ 0, ← letterSlice_single (show su.pcA < LX by wr_omega),
      ← letterSlice_zero, letterSlice_append (by wr_omega) (by wr_omega),
      letterSlice_append (by wr_omega) (by wr_omega), letterSlice_append (by wr_omega) (by wr_omega),
      letterSlice_append (by wr_omega) (by wr_omega)]
  have hY : (letterSlice su.Yb 1 (su.qcA + 1)).reverse =
      (letterSlice su.Yb (ch.b1p + 1) (su.qcA + 1)).reverse ++ [su.Yb.getD ch.b1p 0] ++
        (letterSlice su.Yb 1 ch.b1p).reverse := by
    rw [show ([su.Yb.getD ch.b1p 0] : List ℕ) = [su.Yb.getD ch.b1p 0].reverse from rfl,
      ← List.reverse_append,
      ← List.reverse_append, ← letterSlice_single (show ch.b1p < LY by wr_omega),
      letterSlice_append (by wr_omega) (by wr_omega), letterSlice_append (by wr_omega) (by wr_omega)]
  simp only [LetterRingLabels.quad, labels, letterNext4, letterFin4, inO1, List.reverse_reverse]
  rw [hY]
  have hX' := congrArg (· ++ (ch.S1.mid ++ ((letterSlice su.Yb (ch.b1p + 1) (su.qcA + 1)).reverse
    ++ ([su.Yb.getD ch.b1p 0] ++ (letterSlice su.Yb 1 ch.b1p).reverse)))) hX
  simp only [List.append_assoc] at hX' ⊢
  rw [hX']

/-- The sealing face read backwards: if the reversed labels are a turn of `ν` by a positive
amount, the labels are the reading of `piece_face_rev`. -/
theorem letter_rev_of_rotate {ν q : List ℕ} {r : ℕ} (hr : 1 ≤ r) (h : q.reverse = ν.rotate r) :
    q = ((ν.rotate (r - 1)).rotate 1).reverse := by
  rw [List.rotate_rotate, Nat.sub_add_cancel hr, ← h, List.reverse_reverse]

/-- **Piece `W2`**, read backwards. -/
theorem quad2_eq : ∃ r, ch.labels.quad 2 = ((ch.W2.ν.rotate r).rotate 1).reverse := by
  have hp := su.ends_pos
  have ho := su.ends_order
  have hb2 : ch.b2p = min su.pwA su.pcA := rfl
  have hb3 : ch.b3p = max su.qwB su.qcB := rfl
  wr_set LX := su.Xb.length
  wr_set LY := su.Yb.length
  refine ⟨_, letter_rev_of_rotate (r := ([su.wX su.aS] ++ ch.W2.mid ++ su.Yb.drop su.qwB ++
    su.prep.inG2 ++ [su.x1']).length) (by simp) ?_⟩
  have hXt : su.Xb.take su.pwA = [su.x1'] ++ letterSlice su.Xb 1 su.pwA := by
    rw [← Xb_first, letterSlice_append (by wr_omega) (by wr_omega), letterSlice_zero]
  rw [ch.W2_ν, hXt, show [su.wX su.aS] ++ ch.W2.mid ++
      (su.Yb.drop su.qwB ++ su.prep.inG2 ++ ([su.x1'] ++ letterSlice su.Xb 1 su.pwA)) =
      ([su.wX su.aS] ++ ch.W2.mid ++ su.Yb.drop su.qwB ++ su.prep.inG2 ++ [su.x1']) ++
      letterSlice su.Xb 1 su.pwA by simp only [List.append_assoc],
    List.rotate_append_length_eq]
  have hX : letterSlice su.Xb 1 su.pwA ++ [su.wX su.aS] = letterSlice su.Xb 1 ch.b2p ++
      [su.Xb.getD ch.b2p 0] ++ letterSlice su.Xb (ch.b2p + 1) (su.pwA + 1) := by
    rw [← letterSlice_single (show ch.b2p < LX by wr_omega),
      ← su.Xb_get_pwA, ← List.getD_eq_getElem _ 0, ← letterSlice_single (show su.pwA < LX by wr_omega),
      letterSlice_append (by wr_omega) (by wr_omega), letterSlice_append (by wr_omega) (by wr_omega),
      letterSlice_append (by wr_omega) (by wr_omega)]
  have hY : su.Yb.drop su.qwB = letterSlice su.Yb su.qwB ch.b3p ++ [su.Yb.getD ch.b3p 0] ++
      letterSlice su.Yb (ch.b3p + 1) (LY - 1) ++ [su.yR'] := by
    rw [← Yb_last, ← letterSlice_single (show ch.b3p < LY by wr_omega),
      letterSlice_append (by wr_omega) (by wr_omega), letterSlice_append (by wr_omega) (by wr_omega),
      letterSlice_append (by wr_omega) (by wr_omega), letterSlice_end (le_refl _)]
  simp only [LetterRingLabels.quad, labels, letterNext4, letterFin4, inO2, List.reverse_append,
    List.reverse_reverse, List.reverse_singleton]
  rw [hY]
  have hX' := congrArg (· ++ (ch.W2.mid ++ (letterSlice su.Yb su.qwB ch.b3p ++
    ([su.Yb.getD ch.b3p 0] ++ (letterSlice su.Yb (ch.b3p + 1) (LY - 1) ++ ([su.yR'] ++
      (su.prep.inG2 ++ [su.x1']))))))) hX
  simp only [List.append_assoc] at hX' ⊢
  rw [← hX']

/-- **Piece `S2`**, read backwards. -/
theorem quad3_eq : ∃ r, ch.labels.quad 3 = ((ch.S2.ν.rotate r).rotate 1).reverse := by
  have hp := su.ends_pos
  have ho := su.ends_order
  have hb0 : ch.b0p = max su.pwB su.pcB := rfl
  have hb3 : ch.b3p = max su.qwB su.qcB := rfl
  wr_set LX := su.Xb.length
  wr_set LY := su.Yb.length
  refine ⟨_, letter_rev_of_rotate (r := ([su.cY su.bS] ++ ch.S2.mid ++ su.Xb.drop su.pcB ++
    su.Rs ++ [su.yR']).length) (by simp) ?_⟩
  have hYd : (su.Yb.drop (su.qcB + 1)).reverse =
      [su.yR'] ++ (letterSlice su.Yb (su.qcB + 1) (LY - 1)).reverse := by
    rw [show ([su.yR'] : List ℕ) = [su.yR'].reverse from rfl, ← Yb_last, ← List.reverse_append,
      letterSlice_append (by wr_omega) (by wr_omega), letterSlice_end (le_refl _)]
  rw [ch.S2_ν, hYd, show [su.cY su.bS] ++ ch.S2.mid ++
      (su.Xb.drop su.pcB ++ su.Rs ++ ([su.yR'] ++ (letterSlice su.Yb (su.qcB + 1) (LY - 1)).reverse))
      = ([su.cY su.bS] ++ ch.S2.mid ++ su.Xb.drop su.pcB ++ su.Rs ++ [su.yR']) ++
      (letterSlice su.Yb (su.qcB + 1) (LY - 1)).reverse by simp only [List.append_assoc],
    List.rotate_append_length_eq]
  have hY : (letterSlice su.Yb (su.qcB + 1) (LY - 1)).reverse ++ [su.cY su.bS] =
      (letterSlice su.Yb (ch.b3p + 1) (LY - 1)).reverse ++ [su.Yb.getD ch.b3p 0] ++
        (letterSlice su.Yb su.qcB ch.b3p).reverse := by
    rw [show ([su.cY su.bS] : List ℕ) = [su.cY su.bS].reverse from rfl, ← List.reverse_append,
      show ([su.Yb.getD ch.b3p 0] : List ℕ) = [su.Yb.getD ch.b3p 0].reverse from rfl,
      ← List.reverse_append, ← List.reverse_append,
      ← letterSlice_single (show ch.b3p < LY by wr_omega), ← su.Yb_get_qcB, ← List.getD_eq_getElem _ 0,
      ← letterSlice_single (show su.qcB < LY by wr_omega), letterSlice_append (by wr_omega) (by wr_omega),
      letterSlice_append (by wr_omega) (by wr_omega), letterSlice_append (by wr_omega) (by wr_omega)]
  have hX : su.Xb.drop su.pcB = letterSlice su.Xb su.pcB ch.b0p ++ [su.Xb.getD ch.b0p 0] ++
      letterSlice su.Xb (ch.b0p + 1) (LX - 1) ++ [su.xR'] := by
    rw [← Xb_last, ← letterSlice_single (show ch.b0p < LX by wr_omega),
      letterSlice_append (by wr_omega) (by wr_omega), letterSlice_append (by wr_omega) (by wr_omega),
      letterSlice_append (by wr_omega) (by wr_omega), letterSlice_end (le_refl _)]
  simp only [LetterRingLabels.quad, labels, letterNext4, letterFin4, inO3, List.reverse_append,
    List.reverse_reverse, List.reverse_singleton]
  rw [hX]
  have hY' := congrArg (· ++ (ch.S2.mid ++ (letterSlice su.Xb su.pcB ch.b0p ++
    ([su.Xb.getD ch.b0p 0] ++ (letterSlice su.Xb (ch.b0p + 1) (LX - 1) ++ ([su.xR'] ++
      (su.Rs ++ [su.yR']))))))) hY
  simp only [List.append_assoc] at hY' ⊢
  rw [← hY']

end Chords

end LetterCrossSetup

end

end MinorDecomp
