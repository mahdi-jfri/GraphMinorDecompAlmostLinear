module

public import MinorDecomp.Lean.Thm12Par
import MinorDecomp.Wram.FastArithHook

/-!
# Theorem 1.2: the sizes are linear in the input

Every size that `thPar` computes is at most a number that depends only on `k` and on the
constants `c44`, `c45`, `c47`, `c48`, times `NK = n + m + K + 1`. This is what makes the time and
the work area of the step `𝒜` at most `RT(k) (‖G‖ + ‖T‖)`. The numbers `uSR`, `uroom`, `uC`,
`uTT`, `uR48` and `uRst` are these rates. They read only `k` and the constants.
-/

@[expose] public section

open MinorDecomp.SBDState

namespace MinorDecomp

/-- **The time of Lemma 9.4** is at most `thMr k` per hyperedge. -/
lemma muTotal_le_thMr (k : ℕ) (G : HGraph ℕ ℕ) :
    muTotal k (4 * k) G ≤ thMr k * G.edges.card := by
  unfold muTotal
  apply Nat.mul_le_mul_right
  obtain ⟨P, hP⟩ : ∃ P, P = 2 ^ (k + 1) := ⟨_, rfl⟩
  have hk : 2 * k + 1 ≤ P := by
    have := Nat.lt_two_pow_self (n := k)
    rw [hP, pow_succ]; wr_omega
  have hP16 : thMr k = 2000000 * P ^ 16 := by rw [thMr, hP, ← pow_mul]; ring_nf
  rw [hP16]
  have h1 : 1 ≤ P := by wr_omega
  have b2 : P ^ 2 ≤ P ^ 16 := Nat.pow_le_pow_right h1 (by wr_omega)
  have b1 : P ≤ P ^ 2 := by wr_nlinarith
  have a3 : 1700 * (4 * k) + 7800 + (2 * k + 1) * 780 ≤ 12000 * P := by wr_omega
  have a4 : 3 * (2 * k + 1) * (1700 * (4 * k) + 7800 + (2 * k + 1) * 780) ≤ 36000 * P ^ 2 :=
    calc _ ≤ 3 * P * (12000 * P) := Nat.mul_le_mul (Nat.mul_le_mul_left 3 hk) a3
      _ = 36000 * P ^ 2 := by ring
  have a5 : 2 * ((2 * k + 1) * 740 + 120) ≤ 2000 * P := by wr_omega
  wr_linarith

namespace ThPar

variable (x : ThPar)

/-- The number `n + m + K + 1`. -/
def NK : ℕ := x.n + x.m + x.K + 1

/-- The rate of `SR`. -/
def uSR : ℕ := 4 * thMr x.k + 3 * x.eS

/-- The rate of `room`. -/
def uroom : ℕ := 2 * x.k + 4

/-- The rate of `C`. -/
def uC : ℕ := 8 * x.uroom + x.uSR + 4

/-- The rate of `TT`. -/
def uTT : ℕ := x.tX * 3 * x.uC

/-- The rate of `R48`. -/
def uR48 : ℕ := (3 * (x.k + 3) + x.uTT + 6 * x.uC + 1) * (x.c48 + 1)

/-- The rate of `Rst`. -/
def uRst : ℕ := 3 * x.eS + (x.c44 + x.c45 + x.c47) * (6 * x.uC + 1)

/-- The rate of `top`. -/
def uTop : ℕ :=
  thMr x.k + x.uSR + x.uroom + x.uC + x.Q + x.uTT + x.uR48 + x.uRst + x.nb + x.dwB + x.s45 +
    x.s47 + (x.uR48 + 7)

lemma one_le_NK : 1 ≤ x.NK := by unfold NK; wr_omega

lemma N_le_NK : x.N ≤ x.NK := by unfold N NK; wr_omega

lemma M_le : x.M ≤ thMr x.k * x.NK := Nat.mul_le_mul_left _ x.N_le_NK

lemma N3_le_NK : x.N3 ≤ 3 * x.NK := by unfold N3; have := x.N_le_NK; wr_omega

lemma eSN3_le : x.eS * x.N3 ≤ 3 * x.eS * x.NK := by
  calc x.eS * x.N3 ≤ x.eS * (3 * x.NK) := Nat.mul_le_mul_left _ x.N3_le_NK
    _ = 3 * x.eS * x.NK := by ring

lemma SR_le : x.SR ≤ x.uSR * x.NK := by
  have h1 := x.M_le
  have h2 := x.eSN3_le
  have e : x.uSR * x.NK = 4 * (thMr x.k * x.NK) + 3 * x.eS * x.NK := by unfold uSR; ring
  unfold SR; rw [e]; wr_omega

lemma room_le : x.room ≤ x.uroom * x.NK := by
  have h1 : x.K * (x.k + x.k + 1) ≤ x.NK * (x.k + x.k + 1) :=
    Nat.mul_le_mul_right _ (by unfold NK; wr_omega)
  have h2 := x.N3_le_NK
  have e : x.uroom * x.NK = x.NK * (x.k + x.k + 1) + 3 * x.NK := by unfold uroom; ring
  unfold room; rw [e]; wr_omega

lemma C_le : x.C ≤ x.uC * x.NK := by
  have h1 := x.room_le
  have h2 := x.SR_le
  have h3 := x.one_le_NK
  have e : x.uC * x.NK = 8 * (x.uroom * x.NK) + x.uSR * x.NK + 4 * x.NK := by unfold uC; ring
  unfold C; rw [e]; wr_omega

lemma TT_le : x.TT ≤ x.uTT * x.NK := by
  have h := Nat.mul_le_mul_left x.tX (Nat.mul_le_mul_right 3 x.C_le)
  calc x.TT = x.tX * (x.C * 3) := rfl
    _ ≤ x.tX * (x.uC * x.NK * 3) := h
    _ = x.uTT * x.NK := by unfold uTT; ring

lemma R48_le : x.R48 ≤ x.uR48 * x.NK := by
  have h1 : (x.k + 3) * x.N3 ≤ (x.k + 3) * (3 * x.NK) := Nat.mul_le_mul_left _ x.N3_le_NK
  have h2 := x.TT_le
  have h3 := x.C_le
  have h4 := x.one_le_NK
  have hin : (x.k + 3) * x.N3 + x.TT + x.C * 6 + 1 ≤
      (3 * (x.k + 3) + x.uTT + 6 * x.uC + 1) * x.NK := by
    have e : (3 * (x.k + 3) + x.uTT + 6 * x.uC + 1) * x.NK =
        (x.k + 3) * (3 * x.NK) + x.uTT * x.NK + 6 * (x.uC * x.NK) + x.NK := by ring
    rw [e]; wr_omega
  calc x.R48 = ((x.k + 3) * x.N3 + x.TT + x.C * 6 + 1) * (x.c48 + 1) := rfl
    _ ≤ (3 * (x.k + 3) + x.uTT + 6 * x.uC + 1) * x.NK * (x.c48 + 1) :=
        Nat.mul_le_mul_right _ hin
    _ = x.uR48 * x.NK := by unfold uR48; ring

lemma Rst_le : x.Rst ≤ x.uRst * x.NK := by
  have h1 := x.eSN3_le
  have hC : x.C * 6 + 1 ≤ (6 * x.uC + 1) * x.NK := by
    have := x.C_le
    have := x.one_le_NK
    have e : (6 * x.uC + 1) * x.NK = 6 * (x.uC * x.NK) + x.NK := by ring
    rw [e]; wr_omega
  have h2 : (x.c44 + x.c45 + x.c47) * (x.C * 6 + 1) ≤
      (x.c44 + x.c45 + x.c47) * ((6 * x.uC + 1) * x.NK) := Nat.mul_le_mul_left _ hC
  have e : x.uRst * x.NK =
      3 * x.eS * x.NK + (x.c44 + x.c45 + x.c47) * ((6 * x.uC + 1) * x.NK) := by
    unfold uRst; ring
  unfold Rst; rw [e]; wr_omega

lemma Lout_le : x.Lout ≤ (x.uR48 + 7) * x.NK := by
  have h1 := x.R48_le
  have h2 := x.one_le_NK
  have h3 : x.n ≤ x.NK := by unfold NK; wr_omega
  have e : (x.uR48 + 7) * x.NK = x.uR48 * x.NK + 7 * x.NK := by ring
  unfold Lout; rw [e]; wr_omega

/-- A number that does not depend on `n`, `m`, `K` is at most itself times `NK`. -/
lemma le_mul_NK (a : ℕ) : a ≤ a * x.NK := Nat.le_mul_of_pos_right _ x.one_le_NK

lemma top_le : x.top ≤ x.uTop * x.NK := by
  have h1 := x.M_le
  have h2 := x.SR_le
  have h3 := x.room_le
  have h4 := x.C_le
  have h5 := x.le_mul_NK x.Q
  have h6 := x.TT_le
  have h7 := x.R48_le
  have h8 := x.Rst_le
  have h9 := x.le_mul_NK x.nb
  have h10 := x.le_mul_NK x.dwB
  have h11 := x.le_mul_NK x.s45
  have h12 := x.le_mul_NK x.s47
  have h13 := x.Lout_le
  have e : x.uTop * x.NK = thMr x.k * x.NK + x.uSR * x.NK + x.uroom * x.NK + x.uC * x.NK +
      x.Q * x.NK + x.uTT * x.NK + x.uR48 * x.NK + x.uRst * x.NK + x.nb * x.NK + x.dwB * x.NK +
      x.s45 * x.NK + x.s47 * x.NK + (x.uR48 + 7) * x.NK := by unfold uTop; ring
  rw [top_eq, e]; wr_omega

end ThPar

end MinorDecomp
