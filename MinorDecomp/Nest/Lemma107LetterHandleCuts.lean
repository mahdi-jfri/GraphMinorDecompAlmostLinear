module

public import MinorDecomp.Nest.Lemma107LetterHandleChords
public import MinorDecomp.Nest.Lemma107LetterCrossLabels
import MinorDecomp.Wram.FastArithHook

/-!
# The labels of the eight cuts of a handle band

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) cuts the closed inside of the
extra level cycle into pieces. The sealing face of each piece carries the labels `ν` of its cut: the
nodes of the chord, then the kept arc of the hole or of the cap.

Every cut of a handle has the same shape. Its chord starts on a boundary `P` and ends on a boundary
`Q`, and its kept arc runs from the end along `Q` to the last corner of `Q`, then through a gap or a
side `G`, then along `P` from its first corner up to the start:
`ν = [start] ++ mid ++ (Q.drop e ++ G ++ P.take t)`. We show this once for an arc that does not pass
the start of the labels (`LetterChord.ν_mid`) and once for an arc that does (`LetterChord.ν_wrap`).
We then cut the two boundaries at an outer corner each and read the cut as a quadrilateral, forwards
(`letterCut_fwd`) or backwards (`letterCut_rev`). The eight cuts are read in
`Nest/Lemma107LetterHandleLabels.lean`.
-/

namespace MinorDecomp

@[expose] public section

/-! ## Runs of a turned list -/

/-- A run of a turned list that does not pass the start, after a prefix. -/
theorem letterArc_mid' {Pre A B C D : List ℕ} {i j : ℕ} (hi : i ≤ A.length) (hj : j ≤ C.length) :
    ((Pre ++ A ++ B ++ C ++ D).rotate (Pre.length + i)).take (A.length + B.length + j - i) =
      A.drop i ++ B ++ C.take j := by
  rw [← List.rotate_rotate, show Pre ++ A ++ B ++ C ++ D = Pre ++ (A ++ B ++ C ++ D) by
    simp only [List.append_assoc], List.rotate_append_length_eq,
    show A ++ B ++ C ++ D ++ Pre = A ++ B ++ C ++ (D ++ Pre) by simp only [List.append_assoc]]
  exact letterArc_mid hi hj

namespace LetterChord

variable {M : NodeMap} {f : Fin M.F} {Ω : List ℕ} (ch : LetterChord M f Ω)

/-- **The labels of a cut whose arc does not pass the start.** The labels are
`Pre ++ Q ++ G ++ P ++ Post`, the chord ends at place `e` of `Q` and starts at place `t` of `P`.
The kept arc runs from the end to the start: the rest of `Q`, `G`, and `P` up to the start. -/
theorem ν_mid {Pre Q G P Post : List ℕ} (hΩ : Ω = Pre ++ Q ++ G ++ P ++ Post) {e t s : ℕ}
    (he : e < Q.length) (ht : t < P.length)
    (h₁ : ch.i₁ = Pre.length + Q.length + G.length + t) (h₂ : ch.i₂ = Pre.length + e)
    (hs : Ω[ch.i₁]'ch.hi₁ = s) :
    ch.ν = [s] ++ ch.mid ++ (Q.drop e ++ G ++ P.take t) := by
  have hL : Ω.length = Pre.length + Q.length + G.length + P.length + Post.length := by
    rw [hΩ]; simp only [List.length_append]
  have hst : ch.steps = Q.length + G.length + t - e := by
    rw [steps, h₁, h₂, letterSteps_of_lt (by wr_omega) (by wr_omega)]
    wr_omega
  rw [ch.ν_eq, hst, hs, h₂]
  congr 1
  have h := letterArc_mid' (Pre := Pre) (A := Q) (B := G) (C := P) (D := Post) (le_of_lt he)
    (le_of_lt ht)
  rw [← hΩ] at h
  exact h

/-- **The labels of a cut whose arc passes the start.** The labels are `P ++ Mid ++ Q ++ G`, the
chord starts at place `t` of `P` and ends at place `e` of `Q`. The kept arc runs from the end to
the start: the rest of `Q`, `G`, and `P` up to the start. -/
theorem ν_wrap {P Mid Q G : List ℕ} (hΩ : Ω = P ++ Mid ++ Q ++ G) {e t s : ℕ}
    (he : e < Q.length) (ht : t < P.length)
    (h₁ : ch.i₁ = t) (h₂ : ch.i₂ = P.length + Mid.length + e)
    (hs : Ω[ch.i₁]'ch.hi₁ = s) :
    ch.ν = [s] ++ ch.mid ++ (Q.drop e ++ G ++ P.take t) := by
  have hL : Ω.length = P.length + Mid.length + Q.length + G.length := by
    rw [hΩ]; simp only [List.length_append]
  have hst : ch.steps = t + Ω.length - (P.length + Mid.length + e) := by
    rw [steps, h₁, h₂, letterSteps_of_gt (by wr_omega) (by wr_omega)]
  rw [ch.ν_eq, hst, hs, h₂]
  congr 1
  have h := letterArc_wrap (A := P) (B := Mid) (C := Q) (D := G) (le_of_lt ht) (le_of_lt he)
  rw [← hΩ] at h
  exact h

end LetterChord

/-! ## A cut read as a quadrilateral -/

/-- The run of `Q` after the outer corner, and the run of `P` before it, with the corners. These
are the facts that `letterCut_fwd` and `letterCut_rev` use. -/
structure LetterCutData (P Q : List ℕ) (t bp e bq p0 qL : ℕ) : Prop where
  hbp1 : 1 ≤ bp
  hbpt : bp ≤ t
  ht : t + 2 ≤ P.length
  hebq : e ≤ bq
  hbq : bq + 2 ≤ Q.length
  hp0 : letterSlice P 0 1 = [p0]
  hqL : letterSlice Q (Q.length - 1) Q.length = [qL]

namespace LetterCutData

variable {P Q : List ℕ} {t bp e bq p0 qL : ℕ} (D : LetterCutData P Q t bp e bq p0 qL)

include D in
/-- `P` up to the start, with the start, cut at the outer corner `P[bp]`. -/
theorem P_split :
    P.take t ++ [P.getD t 0] = [p0] ++ letterSlice P 1 bp ++ [P.getD bp 0] ++
      letterSlice P (bp + 1) (t + 1) := by
  have := D.hbp1
  have := D.hbpt
  have := D.ht
  rw [← D.hp0, ← letterSlice_single (show bp < P.length by wr_omega),
    ← letterSlice_single (show t < P.length by wr_omega), ← letterSlice_zero,
    letterSlice_append (by wr_omega) (by wr_omega), letterSlice_append (by wr_omega) (by wr_omega),
    letterSlice_append (by wr_omega) (by wr_omega), letterSlice_append (by wr_omega) (by wr_omega)]

include D in
/-- `Q` from the end, cut at the outer corner `Q[bq]`, without its last corner. -/
theorem Q_split :
    Q.drop e = letterSlice Q e bq ++ [Q.getD bq 0] ++ letterSlice Q (bq + 1) (Q.length - 1) ++
      [qL] := by
  have := D.hebq
  have := D.hbq
  rw [← D.hqL, ← letterSlice_single (show bq < Q.length by wr_omega),
    letterSlice_append (by wr_omega) (by wr_omega), letterSlice_append (by wr_omega) (by wr_omega),
    letterSlice_append (by wr_omega) (by wr_omega), letterSlice_end (le_refl _)]

include D in
/-- **A cut read forwards.** The quadrilateral reads the last corner of `Q`, the gap `G`, the
first corner of `P`, the run of `P` to the outer corner `P[bp]`, the outer side, the outer corner
`Q[bq]`, and the run of `Q` back to its last corner. It is a turn of the labels of the cut. -/
theorem letterCut_fwd (mid G : List ℕ) :
    ∃ r, [qL] ++ G ++ [p0] ++ letterSlice P 1 bp ++ [P.getD bp 0] ++
        (letterSlice P (bp + 1) (t + 1) ++ mid ++ letterSlice Q e bq) ++ [Q.getD bq 0] ++
        letterSlice Q (bq + 1) (Q.length - 1) =
      ([P.getD t 0] ++ mid ++ (Q.drop e ++ G ++ P.take t)).rotate r := by
  refine ⟨([P.getD t 0] ++ mid ++ (letterSlice Q e bq ++ [Q.getD bq 0] ++
    letterSlice Q (bq + 1) (Q.length - 1))).length, ?_⟩
  rw [D.Q_split, show [P.getD t 0] ++ mid ++ (letterSlice Q e bq ++ [Q.getD bq 0] ++
      letterSlice Q (bq + 1) (Q.length - 1) ++ [qL] ++ G ++ P.take t) =
      ([P.getD t 0] ++ mid ++ (letterSlice Q e bq ++ [Q.getD bq 0] ++
        letterSlice Q (bq + 1) (Q.length - 1))) ++ ([qL] ++ G ++ P.take t) by
      simp only [List.append_assoc],
    List.rotate_append_length_eq]
  have h := congrArg (· ++ (mid ++ (letterSlice Q e bq ++ ([Q.getD bq 0] ++
    letterSlice Q (bq + 1) (Q.length - 1))))) D.P_split
  simp only [List.append_assoc] at h ⊢
  rw [← h]

include D in
/-- **A cut read backwards.** The quadrilateral reads the first corner of `P`, the gap `G`
backwards, the last corner of `Q`, the run of `Q` back to the outer corner `Q[bq]`, the outer
side backwards, the outer corner `P[bp]`, and the run of `P` back to its first corner. It is the
reading of `LetterChord.piece_face_rev`. -/
theorem letterCut_rev (mid G : List ℕ) :
    ∃ r, [p0] ++ G.reverse ++ [qL] ++ (letterSlice Q (bq + 1) (Q.length - 1)).reverse ++
        [Q.getD bq 0] ++ (letterSlice P (bp + 1) (t + 1) ++ mid ++ letterSlice Q e bq).reverse ++
        [P.getD bp 0] ++ (letterSlice P 1 bp).reverse =
      ((([P.getD t 0] ++ mid ++ (Q.drop e ++ G ++ P.take t)).rotate r).rotate 1).reverse := by
  have := D.hbp1
  have := D.hbpt
  have := D.ht
  have hPt : P.take t = [p0] ++ letterSlice P 1 t := by
    rw [← D.hp0, letterSlice_append (by wr_omega) (by wr_omega), letterSlice_zero]
  refine ⟨_, LetterCrossSetup.Chords.letter_rev_of_rotate (r := ([P.getD t 0] ++ mid ++
    Q.drop e ++ G ++ [p0]).length) (by simp) ?_⟩
  rw [hPt, show [P.getD t 0] ++ mid ++ (Q.drop e ++ G ++ ([p0] ++ letterSlice P 1 t)) =
      ([P.getD t 0] ++ mid ++ Q.drop e ++ G ++ [p0]) ++ letterSlice P 1 t by
      simp only [List.append_assoc],
    List.rotate_append_length_eq, D.Q_split]
  have hP : letterSlice P 1 t ++ [P.getD t 0] = letterSlice P 1 bp ++ [P.getD bp 0] ++
      letterSlice P (bp + 1) (t + 1) := by
    rw [← letterSlice_single (show bp < P.length by wr_omega),
      ← letterSlice_single (show t < P.length by wr_omega),
      letterSlice_append (by wr_omega) (by wr_omega), letterSlice_append (by wr_omega) (by wr_omega),
      letterSlice_append (by wr_omega) (by wr_omega)]
  simp only [List.reverse_append, List.reverse_reverse, List.reverse_singleton]
  have h := congrArg (· ++ (mid ++ (letterSlice Q e bq ++ ([Q.getD bq 0] ++
    (letterSlice Q (bq + 1) (Q.length - 1) ++ ([qL] ++ (G ++ [p0]))))))) hP
  simp only [List.append_assoc] at h ⊢
  rw [← h]

end LetterCutData

end

end MinorDecomp
