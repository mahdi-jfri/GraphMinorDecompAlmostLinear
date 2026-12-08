module

public import MinorDecomp.Lean.UpWLMain
import MinorDecomp.Wram.FastArithHook

/-!
# The time of Main Lemma 4.4 in closed form

The cost of `upMain` is `upMainConst k wd · (|E(G)| + 1)` (`upMainCost_le`). Here we bound
`upMainConst` by a power of `x = s' + 2`, where `s' = upBound s k` is the bound on the torsos of
`P`: `upMainConst k wd ≤ x^{5k+32}` (`upMainConst_le`). Every part of the cost is a product of
factors such as `3^{2k}`, `(s' + 2)^{3k+3}` and `s'^{2k}`, and each factor is at most a power of
`x`, since `x ≥ 2^{2k}`, `x ≥ 2k + 2` and `x ≥ 8`. A constant `c` is at most `x^m` once
`c ≤ 8^m`.

When `s + 2 ≤ 2^{c(k+1)}` with `c ≥ 1`, as for the output of Main Lemma 4.3, we get
`x ≤ 2^{(c+3)(k+1)}`, and the time of Main Lemma 4.4 is at most
`2^{32(c+3)(k+1)^2} (|E(G)| + 1)` (`upMainCost_le_exp`). This is the bound `2^{O(k²)} ‖G‖` of
the paper.
-/

public section

namespace MinorDecomp

open SBDState DownWL HGraph

/-! ## Powers of `x` -/

section Pow

variable {x : ℕ}

lemma xp_const (hx : 8 ≤ x) {c m : ℕ} (hc : c ≤ 8 ^ m) : c ≤ x ^ m :=
  hc.trans (Nat.pow_le_pow_left hx m)

lemma xp_mono (hx : 8 ≤ x) {a b : ℕ} (h : a ≤ b) : x ^ a ≤ x ^ b :=
  Nat.pow_le_pow_right (by wr_omega) h

/-- Two terms, each at most a power `x^a` and `x^b` with `a, b ≤ c`, add up to at most
`x^{c+1}`, since `2 ≤ x`. -/
lemma xp_add (hx : 8 ≤ x) {A B a b c : ℕ} (hA : A ≤ x ^ a) (hB : B ≤ x ^ b) (ha : a ≤ c)
    (hb : b ≤ c) : A + B ≤ x ^ (c + 1) := by
  have h1 := hA.trans (xp_mono hx ha)
  have h2 := hB.trans (xp_mono hx hb)
  calc A + B ≤ 2 * x ^ c := by wr_omega
    _ ≤ x * x ^ c := Nat.mul_le_mul_right _ (by wr_omega)
    _ = x ^ (c + 1) := by ring

lemma xp_mul {A B a b : ℕ} (hA : A ≤ x ^ a) (hB : B ≤ x ^ b) : A * B ≤ x ^ (a + b) :=
  (Nat.mul_le_mul hA hB).trans_eq (pow_add x a b).symm

end Pow

/-! ## The parts of the cost -/

section Parts

variable {k s1 : ℕ}

/-- The facts on `x = s' + 2` that the bounds use. -/
structure XFacts (k s1 : ℕ) : Prop where
  k1 : 1 ≤ k
  x8 : 8 ≤ s1 + 2
  two : 2 ^ (2 * k) ≤ s1 + 2
  kk : 2 * k + 2 ≤ s1 + 2

variable (h : XFacts k s1)
include h

lemma XFacts.three : 3 ^ (2 * k) ≤ (s1 + 2) ^ 2 := by
  have e : (4 : ℕ) ^ (2 * k) = (2 ^ (2 * k)) ^ 2 := by
    rw [← pow_mul, show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul]; ring_nf
  calc 3 ^ (2 * k) ≤ 4 ^ (2 * k) := Nat.pow_le_pow_left (by norm_num) _
    _ = (2 ^ (2 * k)) ^ 2 := e
    _ ≤ (s1 + 2) ^ 2 := Nat.pow_le_pow_left h.two 2

lemma XFacts.six : 6 ^ (2 * k) ≤ (s1 + 2) ^ 3 := by
  have e : (8 : ℕ) ^ (2 * k) = (2 ^ (2 * k)) ^ 3 := by
    rw [← pow_mul, show (8 : ℕ) = 2 ^ 3 from rfl, ← pow_mul]; ring_nf
  calc 6 ^ (2 * k) ≤ 8 ^ (2 * k) := Nat.pow_le_pow_left (by norm_num) _
    _ = (2 ^ (2 * k)) ^ 3 := e
    _ ≤ (s1 + 2) ^ 3 := Nat.pow_le_pow_left h.two 3

lemma XFacts.s_pos : 1 ≤ s1 := by have := h.k1; have := h.kk; wr_omega

/-- `T = 3 s'^{2k}` and `T + 1` are at most `x^{2k+1}`. -/
lemma XFacts.T1 : 3 * s1 ^ (2 * k) + 1 ≤ (s1 + 2) ^ (2 * k + 1) := by
  have h1 : 1 ≤ s1 ^ (2 * k) := Nat.one_le_pow _ _ h.s_pos
  have h2 : s1 ^ (2 * k) ≤ (s1 + 2) ^ (2 * k) := Nat.pow_le_pow_left (by wr_omega) _
  have h8 := h.x8
  calc 3 * s1 ^ (2 * k) + 1 ≤ (s1 + 2) * s1 ^ (2 * k) := by wr_nlinarith
    _ ≤ (s1 + 2) * (s1 + 2) ^ (2 * k) := Nat.mul_le_mul_left _ h2
    _ = (s1 + 2) ^ (2 * k + 1) := by ring

/-- The number `a + 1` of Lemma 7.4 in the loop of Lemma 10.1, with `a = 1 + 2^{2k} T`. -/
lemma XFacts.AM : 1 + 2 ^ (2 * k) * (3 * s1 ^ (2 * k)) + 1 ≤ (s1 + 2) ^ (2 * k + 2) := by
  have h1 : 1 ≤ 2 ^ (2 * k) * s1 ^ (2 * k) :=
    Nat.mul_le_mul (Nat.one_le_two_pow) (Nat.one_le_pow _ _ h.s_pos)
  have h2 : 2 ^ (2 * k) * s1 ^ (2 * k) ≤ (s1 + 2) * (s1 + 2) ^ (2 * k) :=
    Nat.mul_le_mul h.two (Nat.pow_le_pow_left (by wr_omega) _)
  have h8 := h.x8
  calc 1 + 2 ^ (2 * k) * (3 * s1 ^ (2 * k)) + 1 = 3 * (2 ^ (2 * k) * s1 ^ (2 * k)) + 2 := by ring
    _ ≤ (s1 + 2) * (2 ^ (2 * k) * s1 ^ (2 * k)) := by wr_nlinarith
    _ ≤ (s1 + 2) * ((s1 + 2) * (s1 + 2) ^ (2 * k)) := Nat.mul_le_mul_left _ h2
    _ = (s1 + 2) ^ (2 * k + 2) := by ring

/-- Lemma 7.4 inside the loop of Lemma 10.1. -/
lemma XFacts.kw :
    kwMainBound (1 + 2 ^ (2 * k) * (3 * s1 ^ (2 * k))) (2 * k) s1 k (2 * k) 3 ≤
      (s1 + 2) ^ (5 * k + 12) := by
  have hb : 2 * k + 1 ≤ s1 + 2 := by have := h.kk; wr_omega
  have hk : k + 1 ≤ s1 + 2 := by have := h.kk; wr_omega
  have h4 : 3 + 1 ≤ s1 + 2 := by have := h.x8; wr_omega
  unfold kwMainBound
  calc _ ≤ (s1 + 2) ^ 2 * ((s1 + 2) * (s1 + 2) ^ (2 * k + 2) * (s1 + 2) *
        (s1 + 2) ^ (k + 2 * k + 3) * (s1 + 2) ^ 2 * (s1 + 2)) :=
        Nat.mul_le_mul h.three (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.mul_le_mul hb h.AM) h4) le_rfl) (Nat.pow_le_pow_left hb 2)) hk)
    _ = (s1 + 2) ^ (5 * k + 12) := by ring

/-- The violator search of Lemma 10.1. -/
lemma XFacts.viol :
    lcViolBound (3 * s1 ^ (2 * k)) (s1 - 1) (2 * k) 3 ≤ (s1 + 2) ^ (2 * k + 9) := by
  have hT := h.T1
  have h8 := h.x8
  have hkk := h.kk
  wr_set Y := (s1 + 2) ^ (2 * k + 1) with hY
  wr_set x := s1 + 2 with hx
  have hY1 : 1 ≤ Y := Nat.one_le_pow _ _ (by wr_omega)
  have hmono : lcViolBound (3 * s1 ^ (2 * k)) (s1 - 1) (2 * k) 3 ≤ lcViolBound Y x x 3 := by
    unfold lcViolBound
    have h1 : 3 * s1 ^ (2 * k) ≤ Y := by wr_omega
    have h2 : s1 - 1 ≤ x := by wr_omega
    have h3 : 2 * k ≤ x := by wr_omega
    gcongr
  have e : x ^ (2 * k + 9) = x ^ 6 * (Y * x ^ 2) := by rw [hY]; ring
  rw [e]
  refine hmono.trans ?_
  have hx6 : 4096 ≤ x ^ 6 := xp_const h8 (by norm_num)
  have hZ : 1 ≤ Y * x ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hZ1 : Y * x ≤ Y * x ^ 2 := Nat.mul_le_mul_left _ (by wr_nlinarith)
  have hZ2 : Y ≤ Y * x ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
  have hZ3 : x ^ 2 ≤ Y * x ^ 2 := Nat.le_mul_of_pos_left _ hY1
  have hZ4 : x ≤ x ^ 2 := by wr_nlinarith
  have hZ5 : 4096 * (Y * x ^ 2) ≤ x ^ 6 * (Y * x ^ 2) := Nat.mul_le_mul_right _ hx6
  unfold lcViolBound
  wr_linarith

/-- One turn of the loop of Lemma 10.1. -/
lemma XFacts.iter :
    kpIterCost (1 + 2 ^ (2 * k) * (3 * s1 ^ (2 * k))) (2 * k) s1 k (2 * k) 3 (3 * s1 ^ (2 * k)) ≤
      (s1 + 2) ^ (5 * k + 22) := by
  have h8 := h.x8
  unfold kpIterCost
  have a1 : 300000 * kwMainBound (1 + 2 ^ (2 * k) * (3 * s1 ^ (2 * k))) (2 * k) s1 k (2 * k) 3 ≤
      (s1 + 2) ^ (7 + (5 * k + 12)) := xp_mul (xp_const h8 (by norm_num)) h.kw
  have a2 : 50 * (3 * s1 ^ (2 * k)) ≤ (s1 + 2) ^ (2 + (2 * k + 1)) :=
    xp_mul (xp_const h8 (by norm_num)) (by have := h.T1; wr_omega)
  have a3 : (300 : ℕ) ≤ (s1 + 2) ^ 3 := xp_const h8 (by norm_num)
  have b1 := xp_add h8 a1 a2 (le_refl (7 + (5 * k + 12))) (by wr_omega)
  have b2 := xp_add h8 b1 h.viol (le_refl _) (by wr_omega)
  have b3 := xp_add h8 b2 a3 (le_refl _) (by wr_omega)
  exact b3.trans (xp_mono h8 (by wr_omega))

/-- The loop of Lemma 10.1: at most `2^{2k}` turns. -/
lemma XFacts.loop :
    kpLoopCost 1 (2 * k) s1 k (2 * k) 3 (3 * s1 ^ (2 * k)) ≤ (s1 + 2) ^ (5 * k + 24) := by
  have h8 := h.x8
  unfold kpLoopCost
  have a1 := xp_mul (show 2 ^ (2 * k) ≤ (s1 + 2) ^ 1 by rw [pow_one]; exact h.two) h.iter
  have a2 : (50 : ℕ) ≤ (s1 + 2) ^ 2 := xp_const h8 (by norm_num)
  have b := xp_add h8 a1 a2 (le_refl _) (by wr_omega)
  exact b.trans (xp_mono h8 (by wr_omega))

/-- The refinement of Lemma 10.1: Lemma 9.6 on each part. -/
lemma XFacts.refine :
    kpRefineCost (2 ^ (2 * k)) (2 * k) (2 * k) (3 * s1 ^ (2 * k)) ≤ (s1 + 2) ^ (2 * k + 25) := by
  have h8 := h.x8
  have hT := h.T1
  have hb : 2 * k + 1 ≤ s1 + 2 := by have := h.kk; wr_omega
  have hbb : (2 * k + 1) * (2 * k + 1) ≤ (s1 + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul hb hb
  have hwl : pwWlBound (2 * k) (2 * k) (3 * s1 ^ (2 * k)) ≤ (s1 + 2) ^ (2 * k + 13) := by
    unfold pwWlBound
    calc _ ≤ (s1 + 2) ^ 5 * (s1 + 2) ^ 2 * (s1 + 2) ^ 3 *
          ((s1 + 2) ^ 2 * (s1 + 2) ^ (2 * k + 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (xp_const h8 (by norm_num)) hbb) h.six)
            (Nat.mul_le_mul hbb hT)
      _ = (s1 + 2) ^ (2 * k + 13) := by ring
  have hM : 100 * (3 * s1 ^ (2 * k)) ≤ (s1 + 2) ^ (3 + (2 * k + 1)) :=
    xp_mul (xp_const h8 (by norm_num)) (by wr_omega)
  have hTest : pwTestCost (2 * k) (2 * k) (3 * s1 ^ (2 * k)) ≤ (s1 + 2) ^ (2 * k + 15) := by
    unfold pwTestCost
    have b1 := xp_add h8 hwl hM (le_refl _) (by wr_omega)
    have b2 := xp_add h8 b1 (xp_const (m := 3) h8 (by norm_num) : (300 : ℕ) ≤ _) (le_refl _)
      (by wr_omega)
    exact b2.trans (xp_mono h8 (by wr_omega))
  have hPart : pwPartCost (2 * k) (2 * k) (3 * s1 ^ (2 * k)) ≤ (s1 + 2) ^ (2 * k + 19) := by
    unfold pwPartCost
    have c1 : pwTestCost (2 * k) (2 * k) (3 * s1 ^ (2 * k)) + 30 ≤ (s1 + 2) ^ (2 * k + 16) :=
      xp_add h8 hTest (xp_const (m := 2) h8 (by norm_num) : (30 : ℕ) ≤ _) (le_refl _) (by wr_omega)
    have c2 : 2 * 2 ^ (2 * k) ≤ (s1 + 2) ^ (1 + 1) :=
      xp_mul (xp_const h8 (by norm_num)) (by rw [pow_one]; exact h.two)
    have c3 := xp_mul c2 c1
    have c4 := xp_add h8 c3 (xp_const (m := 2) h8 (by norm_num) : (60 : ℕ) ≤ _) (le_refl _)
      (by wr_omega)
    exact c4.trans (xp_mono h8 (by wr_omega))
  have hOne : kpRefOneCost (2 * k) (2 * k) (3 * s1 ^ (2 * k)) ≤ (s1 + 2) ^ (2 * k + 21) := by
    unfold kpRefOneCost
    have hM2 : 30 * (3 * s1 ^ (2 * k)) ≤ (s1 + 2) ^ (2 + (2 * k + 1)) :=
      xp_mul (xp_const h8 (by norm_num)) (by wr_omega)
    have b1 := xp_add h8 hPart hM2 (le_refl _) (by wr_omega)
    have b2 := xp_add h8 b1 (xp_const (m := 2) h8 (by norm_num) : (60 : ℕ) ≤ _) (le_refl _)
      (by wr_omega)
    exact b2.trans (xp_mono h8 (by wr_omega))
  have hTurn : kpRefTurn (2 * k) (2 * k) (3 * s1 ^ (2 * k)) + 10 ≤ (s1 + 2) ^ (2 * k + 23) := by
    unfold kpRefTurn
    have b1 := xp_add h8 hOne (xp_const (m := 2) h8 (by norm_num) : (60 : ℕ) ≤ _) (le_refl _)
      (by wr_omega)
    have b2 := xp_add h8 b1 (xp_const (m := 2) h8 (by norm_num) : (10 : ℕ) ≤ _) (le_refl _)
      (by wr_omega)
    exact b2.trans (xp_mono h8 (by wr_omega))
  unfold kpRefineCost
  have c1 := xp_mul (show 2 ^ (2 * k) ≤ (s1 + 2) ^ 1 by rw [pow_one]; exact h.two) hTurn
  have c2 := xp_add h8 c1 (xp_const (m := 2) h8 (by norm_num) : (30 : ℕ) ≤ _) (le_refl _)
    (by wr_omega)
  exact c2.trans (xp_mono h8 (by wr_omega))

/-- **Lemma 10.1** with `|A| = 1`, `λ(A) ≤ 2k`, `r = 2k` and `p = 3`. -/
lemma XFacts.kp :
    kpLemma101Cost 1 (2 * k) s1 k (2 * k) 3 (3 * s1 ^ (2 * k)) ≤ (s1 + 2) ^ (5 * k + 26) := by
  have h8 := h.x8
  have hk1 := h.k1
  unfold kpLemma101Cost
  have b1 := xp_add h8 h.loop h.refine (le_refl _) (by wr_omega)
  have b2 := xp_add h8 b1 (xp_const (m := 3) h8 (by norm_num) : (100 : ℕ) ≤ _) (le_refl _)
    (by wr_omega)
  exact b2.trans (xp_mono h8 (by wr_omega))

/-- The end of Case 2: the splits. -/
lemma XFacts.fin :
    3400 * ((1 + 2 ^ (2 * k) * (3 * s1 ^ (2 * k))) * (2 * k + 1) + 1) + 4000 * 2 ^ (2 * k) +
      1700 * (2 * (2 * k + 1) + 1) + 8000 ≤ (s1 + 2) ^ (2 * k + 12) := by
  have h8 := h.x8
  have hb : 2 * k + 1 ≤ s1 + 2 := by have := h.kk; wr_omega
  have hA : 1 + 2 ^ (2 * k) * (3 * s1 ^ (2 * k)) ≤ (s1 + 2) ^ (2 * k + 2) := by
    have := h.AM; wr_omega
  have a1 : (1 + 2 ^ (2 * k) * (3 * s1 ^ (2 * k))) * (2 * k + 1) ≤ (s1 + 2) ^ (2 * k + 2 + 1) :=
    xp_mul hA (by rw [pow_one]; exact hb)
  have a2 := xp_add h8 a1 (xp_const (m := 0) h8 (by norm_num) : (1 : ℕ) ≤ _) (le_refl _)
    (by wr_omega)
  have a3 := xp_mul (xp_const (m := 4) h8 (by norm_num) : (3400 : ℕ) ≤ _) a2
  have a4 := xp_mul (xp_const (m := 4) h8 (by norm_num) : (4000 : ℕ) ≤ (s1 + 2) ^ 4)
    (show 2 ^ (2 * k) ≤ (s1 + 2) ^ 1 by rw [pow_one]; exact h.two)
  have a5 : 2 * (2 * k + 1) + 1 ≤ (s1 + 2) ^ 2 := by rw [sq]; wr_nlinarith
  have a6 := xp_mul (xp_const (m := 4) h8 (by norm_num) : (1700 : ℕ) ≤ _) a5
  have b1 := xp_add h8 a3 a4 (le_refl _) (by wr_omega)
  have b2 := xp_add h8 b1 a6 (le_refl _) (by wr_omega)
  have b3 := xp_add h8 b2 (xp_const (m := 5) h8 (by norm_num) : (8000 : ℕ) ≤ _) (le_refl _)
    (by wr_omega)
  exact b3.trans (xp_mono h8 (by wr_omega))

end Parts

/-! ## The cost of Main Lemma 4.4 -/

lemma UpWd.Ok.xfacts {wd : UpWd} {w k s wdP E : ℕ} (h : wd.Ok w k s wdP E) (hk : 1 ≤ k) :
    XFacts k wd.s1 := by
  have e := h.s1_eq
  unfold upBound at e
  have h1 : 2 ^ (2 * k) ≤ 2 * k * (2 ^ (2 * k) + 1) :=
    calc 2 ^ (2 * k) ≤ 1 * (2 ^ (2 * k) + 1) := by wr_omega
      _ ≤ 2 * k * (2 ^ (2 * k) + 1) := Nat.mul_le_mul_right _ (by wr_omega)
  have h4 : 4 ≤ 2 ^ (2 * k) :=
    calc (4 : ℕ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by norm_num) (by wr_omega)
  have h2 : 2 * k * 5 ≤ 2 * k * (2 ^ (2 * k) + 1) := Nat.mul_le_mul_left _ (by wr_omega)
  refine ⟨hk, by wr_omega, by wr_omega, by wr_omega⟩

/-- **The time of Main Lemma 4.4** per hyperedge: at most `(s' + 2)^{5k+32}`. -/
theorem upMainConst_le {wd : UpWd} {w k s wdP E : ℕ} (h : wd.Ok w k s wdP E) (hk : 1 ≤ k) :
    upMainConst k wd ≤ (wd.s1 + 2) ^ (5 * k + 32) := by
  have hX := h.xfacts hk
  have h8 := hX.x8
  have hkp := hX.kp
  have hfin := hX.fin
  have hT : wd.T = 3 * wd.s1 ^ (2 * k) := by rw [h.T_eq, h.r_eq]
  have hup : upCK wd ≤ (wd.s1 + 2) ^ (5 * k + 28) := by
    unfold upCK upC2Cost upFinCost
    rw [h.k_eq, h.r_eq, hT]
    unfold UpWd.AM UpWd.L
    rw [h.k_eq, hT]
    have b1 := xp_add h8 hkp hfin (le_refl _) (by wr_omega)
    have b2 := xp_add h8 b1 (xp_const (m := 4) h8 (by norm_num) : (1800 : ℕ) ≤ _) (le_refl _)
      (by wr_omega)
    have b3 := b2.trans (xp_mono h8 (show 5 * k + 26 + 1 + 1 ≤ 5 * k + 28 by wr_omega))
    wr_omega
  unfold upMainConst
  have hb : 2 * k + 1 ≤ wd.s1 + 2 := by have := hX.kk; wr_omega
  have a1 := xp_add h8 hup (xp_const (m := 3) h8 (by norm_num) : (100 : ℕ) ≤ _) (le_refl _)
    (by wr_omega)
  have a2 := xp_mul (xp_const (m := 1) h8 (by norm_num) : (4 : ℕ) ≤ _) a1
  have a3 := xp_mul (xp_const (m := 4) h8 (by norm_num) : (2100 : ℕ) ≤ (wd.s1 + 2) ^ 4)
    (show 2 * k + 1 ≤ (wd.s1 + 2) ^ 1 by rw [pow_one]; exact hb)
  have b1 := xp_add h8 a2 a3 (le_refl _) (by wr_omega)
  have b2 := xp_add h8 b1 (xp_const (m := 4) h8 (by norm_num) : (1200 : ℕ) ≤ _) (le_refl _)
    (by wr_omega)
  exact b2.trans (xp_mono h8 (by wr_omega))

/-- `s' + 2 ≤ 2^{(c+3)(k+1)}` when `s + 2 ≤ 2^{c(k+1)}`. -/
lemma upBound_add_two_le {s k c : ℕ} (hc : 1 ≤ c) (hs : s + 2 ≤ 2 ^ (c * (k + 1))) :
    upBound s k + 2 ≤ 2 ^ ((c + 3) * (k + 1)) := by
  unfold upBound
  have hk : 2 * k < 2 ^ (k + 1) := by
    have := Nat.lt_two_pow_self (n := k)
    rw [pow_succ]; wr_omega
  have h1 : 2 * k * (2 ^ (2 * k) + 1) ≤ 2 ^ (k + 1) * 2 ^ (2 * k + 1) := by
    apply Nat.mul_le_mul (by wr_omega)
    rw [pow_succ]; have := Nat.one_le_two_pow (n := 2 * k); wr_omega
  have e1 : 2 ^ (k + 1) * 2 ^ (2 * k + 1) = 2 ^ (3 * k + 2) := by rw [← pow_add]; ring_nf
  have m : max (c * (k + 1)) (3 * k + 2) + 1 ≤ (c + 3) * (k + 1) := by
    rcases le_total (c * (k + 1)) (3 * k + 2) with hm | hm
    · rw [max_eq_right hm]; wr_nlinarith
    · rw [max_eq_left hm]; wr_nlinarith
  have p1 : 2 ^ (c * (k + 1)) ≤ 2 ^ max (c * (k + 1)) (3 * k + 2) :=
    Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
  have p2 : 2 ^ (3 * k + 2) ≤ 2 ^ max (c * (k + 1)) (3 * k + 2) :=
    Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
  have p3 : 2 ^ (max (c * (k + 1)) (3 * k + 2) + 1) ≤ 2 ^ ((c + 3) * (k + 1)) :=
    Nat.pow_le_pow_right (by norm_num) m
  rw [pow_succ] at p3
  wr_omega

/-- The base `s' + 2` of the bounds, raised to `5k + 32`, is at most `2^{32(c+3)(k+1)^2}` when
`s + 2 ≤ 2^{c(k+1)}` with `c ≥ 1`. -/
lemma UpWd.Ok.pow_le_exp {wd : UpWd} {w k s wdP E c : ℕ} (h : wd.Ok w k s wdP E) (hc : 1 ≤ c)
    (hs : s + 2 ≤ 2 ^ (c * (k + 1))) :
    (wd.s1 + 2) ^ (5 * k + 32) ≤ 2 ^ (32 * (c + 3) * (k + 1) ^ 2) := by
  have hx : wd.s1 + 2 ≤ 2 ^ ((c + 3) * (k + 1)) := by
    rw [h.s1_eq]; exact upBound_add_two_le hc hs
  calc (wd.s1 + 2) ^ (5 * k + 32) ≤ (2 ^ ((c + 3) * (k + 1))) ^ (5 * k + 32) :=
        Nat.pow_le_pow_left hx _
    _ = 2 ^ ((c + 3) * (k + 1) * (5 * k + 32)) := by rw [← pow_mul]
    _ ≤ 2 ^ (32 * (c + 3) * (k + 1) ^ 2) := by
        apply Nat.pow_le_pow_right (by norm_num)
        have : 5 * k + 32 ≤ 32 * (k + 1) := by wr_omega
        calc (c + 3) * (k + 1) * (5 * k + 32) ≤ (c + 3) * (k + 1) * (32 * (k + 1)) :=
              Nat.mul_le_mul_left _ this
          _ = 32 * (c + 3) * (k + 1) ^ 2 := by ring

/-- **The time of Main Lemma 4.4 is `2^{O(k²)} (|E(G)| + 1)`**: when `s + 2 ≤ 2^{c(k+1)}` with
`c ≥ 1`, the cost of `upMain` is at most `2^{32(c+3)(k+1)^2} (|E(G)| + 1)`. -/
theorem upMainCost_le_exp {wd : UpWd} {w k s wdP E c : ℕ} (G : HGraph ℕ ℕ)
    (h : wd.Ok w k s wdP E) (hk : 1 ≤ k) (hc : 1 ≤ c) (hs : s + 2 ≤ 2 ^ (c * (k + 1))) :
    upMainCost k G wd ≤ 2 ^ (32 * (c + 3) * (k + 1) ^ 2) * (G.edges.card + 1) :=
  (upMainCost_le k G wd).trans
    (Nat.mul_le_mul_right _ ((upMainConst_le h hk).trans (h.pow_le_exp hc hs)))

/-- The room of one step is at most its time. -/
lemma upRoom2_le_upCK (wd : UpWd) : upRoom2 wd ≤ upCK wd := by
  unfold upRoom2 upCK upC2Cost upFinCost
  have e : wd.AM * (wd.r + 1) = wd.AM * wd.r + wd.AM := by ring
  rw [e]
  wr_omega

/-- The room that Main Lemma 4.4 uses in the store is at most `C (|E(G)| + 1)`, with the
number `C = upMainConst` of the time. -/
lemma upRoomAll_le (k : ℕ) (G : HGraph ℕ ℕ) (wd : UpWd) :
    upRoomAll k G wd ≤ upMainConst k wd * (G.edges.card + 1) := by
  have h := upRoom2_le_upCK wd
  have h2 : (upRoom2 wd + 1) * (4 * G.edges.card) ≤ (upCK wd + 100) * (4 * G.edges.card) :=
    Nat.mul_le_mul_right _ (by wr_omega)
  unfold upRoomAll upMainConst saBound
  wr_nlinarith [Nat.zero_le (upCK wd), Nat.zero_le k, Nat.zero_le G.edges.card]

/-- **The room of Main Lemma 4.4 is `2^{O(k²)} (|E(G)| + 1)`**, under the hypotheses of
`upMainCost_le_exp`. -/
theorem upRoomAll_le_exp {wd : UpWd} {w k s wdP E c : ℕ} (G : HGraph ℕ ℕ)
    (h : wd.Ok w k s wdP E) (hk : 1 ≤ k) (hc : 1 ≤ c) (hs : s + 2 ≤ 2 ^ (c * (k + 1))) :
    upRoomAll k G wd ≤ 2 ^ (32 * (c + 3) * (k + 1) ^ 2) * (G.edges.card + 1) :=
  (upRoomAll_le k G wd).trans
    (Nat.mul_le_mul_right _ ((upMainConst_le h hk).trans (h.pow_le_exp hc hs)))

/-- The tank of one step: `tk = 2^{2k} · 2 · 2^{2k} · pwBlk(sI, sQ) ≤ (s' + 2)^{2k+9}`. -/
lemma UpWd.Ok.tk_le {wd : UpWd} {w k s wdP E : ℕ} (h : wd.Ok w k s wdP E) (hk : 1 ≤ k) :
    wd.tk ≤ (wd.s1 + 2) ^ (2 * k + 9) := by
  have hX := h.xfacts hk
  have h8 := hX.x8
  have hT : wd.T ≤ (wd.s1 + 2) ^ (2 * k + 1) := by
    rw [h.T_eq, h.r_eq]; have := hX.T1; wr_omega
  have hr : 2 * k ≤ (wd.s1 + 2) ^ 1 := by rw [pow_one]; have := hX.kk; wr_omega
  have hsI : wd.sI ≤ (wd.s1 + 2) ^ (1 + (2 * k + 1)) := by
    rw [h.sI_eq, h.r_eq]; exact xp_mul hr hT
  have hsQ : wd.sQ ≤ (wd.s1 + 2) ^ (1 + (1 + (2 * k + 1))) := by
    rw [h.sQ_eq, h.r_eq, Nat.mul_assoc]; exact xp_mul hr (xp_mul hr hT)
  have hB : pwBlk wd.sI wd.sQ ≤ (wd.s1 + 2) ^ (2 * k + 6) := by
    unfold pwBlk
    have a1 := xp_mul (xp_const (m := 2) h8 (by norm_num) : (23 : ℕ) ≤ _) hsI
    have a2 := xp_mul (xp_const (m := 1) h8 (by norm_num) : (6 : ℕ) ≤ _) hsQ
    have b1 := xp_add h8 a1 a2 (le_refl _) (by wr_omega)
    have b2 := xp_add h8 b1 (xp_const (m := 2) h8 (by norm_num) : (10 : ℕ) ≤ _) (le_refl _)
      (by wr_omega)
    exact b2.trans (xp_mono h8 (by wr_omega))
  have h2 : 2 ^ (2 * k) ≤ (wd.s1 + 2) ^ 1 := by rw [pow_one]; exact hX.two
  rw [h.tk_eq, h.bsz_eq]
  have c1 := xp_mul h2
    (xp_mul (xp_mul (xp_const (m := 1) h8 (by norm_num) : (2 : ℕ) ≤ _) h2) hB)
  exact c1.trans (xp_mono h8 (by wr_omega))

/-- **The tank of Main Lemma 4.4 is `2^{O(k²)} (|E(G)| + 1)`**: the tank `tk (4|E(G)| + 1)`
of `upMainSpec` is at most `2^{32(c+3)(k+1)^2} (|E(G)| + 1)`, under the hypotheses of
`upMainCost_le_exp`. -/
theorem upTank_le_exp {wd : UpWd} {w k s wdP E c : ℕ} (G : HGraph ℕ ℕ)
    (h : wd.Ok w k s wdP E) (hk : 1 ≤ k) (hc : 1 ≤ c) (hs : s + 2 ≤ 2 ^ (c * (k + 1))) :
    wd.tk * (4 * G.edges.card + 1) ≤ 2 ^ (32 * (c + 3) * (k + 1) ^ 2) * (G.edges.card + 1) := by
  have h8 := (h.xfacts hk).x8
  have a1 : 4 * wd.tk ≤ (wd.s1 + 2) ^ (5 * k + 32) :=
    (xp_mul (xp_const (m := 1) h8 (by norm_num) : (4 : ℕ) ≤ _) (h.tk_le hk)).trans
      (xp_mono h8 (by wr_omega))
  calc wd.tk * (4 * G.edges.card + 1) ≤ wd.tk * (4 * (G.edges.card + 1)) :=
        Nat.mul_le_mul_left _ (by wr_omega)
    _ = 4 * wd.tk * (G.edges.card + 1) := by ring
    _ ≤ 2 ^ (32 * (c + 3) * (k + 1) ^ 2) * (G.edges.card + 1) :=
        Nat.mul_le_mul_right _ (a1.trans (h.pow_le_exp hc hs))

end MinorDecomp
