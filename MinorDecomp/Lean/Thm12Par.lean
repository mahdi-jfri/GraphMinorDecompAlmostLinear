module

public import MinorDecomp.Lean.Thm12PipeMath
public import MinorDecomp.Lean.Thm12Rate
import MinorDecomp.Wram.FastArithHook

/-!
# Theorem 1.2: the sizes of the work areas

The program `𝒜` of Theorem 1.2 cuts all its work areas from one zero area. Their sizes depend on
`k`, on the sizes `n`, `m` of `G`, on the number `K` of nodes of `T`, and on the constants `c44`,
`c45`, `c47`, `c48` of Main Lemmas 4.4, 4.5, 4.7 and 4.8. `thPar` computes them and writes them
in a row of `13` words:

* `M`, the room of Main Lemmas 4.3 and 4.6 (`thMr k` per hyperedge, by `thMc_le`);
* `SR`, a bound on the room `thStRoom` that Main Lemmas 4.3 to 4.7 use in the store;
* `room`, the room of Main Lemma 4.2, and `C`, the capacity of every array of the store;
* `Q`, the area rate of Main Lemma 4.9 for `s = ml47S c47 k`, and `TT`, a bound on the area of
  the loop over the torsos;
* `R48` and `Rst`, the scratch sizes of Main Lemma 4.8 and of Main Lemmas 4.4, 4.5 and 4.7;
* `nb`, `dwB`, `s45`, `s47`, the numbers that `thStages` and `thTorsos` take;
* `Lout`, the size of the output area.

We write `N = n + m + 1`, one more than the number of hyperedges of `H(G)`, so that every size
is positive.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

open MinorDecomp.SBDState

namespace MinorDecomp

/-- The numbers that the sizes depend on. -/
structure ThPar where
  c44 : ℕ
  c45 : ℕ
  c47 : ℕ
  c48 : ℕ
  k : ℕ
  n : ℕ
  m : ℕ
  K : ℕ

namespace ThPar

variable (x : ThPar)

def N : ℕ := x.n + x.m + 1
def M : ℕ := thMr x.k * x.N
def e44 : ℕ := 1 * 2 ^ (x.c44 * (x.k + 1) * (x.k + 1))
def s45 : ℕ := 1 * 2 ^ ((x.c44 + 1) * (x.k + 1))
def e45 : ℕ := 1 * (x.s45 + 1) ^ (x.c45 * (x.k + 1))
def s47 : ℕ := 1 * (x.k + 1) ^ (x.c47 * (x.k + 1))
def e47 : ℕ := 1 * (x.k + 1) ^ (x.c47 * (x.k + 1) * (x.k + 1))
def eS : ℕ := x.e44 + x.e45 + x.e47
def N3 : ℕ := x.N * 3
def SR : ℕ := x.M * 4 + x.eS * x.N3
def room : ℕ := x.K * (x.k + x.k + 1) + x.N3
def C : ℕ := x.room * 8 + x.SR + 4
def Q : ℕ := ml49Qa (x.s47 + x.k) x.k
def tX : ℕ := (x.k + 1) * (x.k + 1) * 22 * (x.Q + 1)
def TT : ℕ := x.tX * (x.C * 3)
def R48 : ℕ := ((x.k + 3) * x.N3 + x.TT + x.C * 6 + 1) * (x.c48 + 1)
def Rst : ℕ := x.eS * x.N3 + (x.c44 + x.c45 + x.c47) * (x.C * 6 + 1)
def Lout : ℕ := x.n * 4 + x.R48 + 3
def nb : ℕ := 1 * 4 ^ x.k * 2
def dwB : ℕ := (x.k + x.k) * (1 * 4 ^ x.k + 1) * 3 * (1 * 8 ^ x.k)

/-- The row that `thPar` writes. -/
def list : List ℕ :=
  [x.s45, x.s47, x.M, x.SR, x.room, x.C, x.Q, x.TT, x.R48, x.Rst, x.Lout, x.nb, x.dwB]

/-- The sum of the row: every number that `thPar` computes is at most this. -/
def top : ℕ :=
  x.M + x.SR + x.room + x.C + x.Q + x.TT + x.R48 + x.Rst + x.nb + x.dwB + x.s45 + x.s47 + x.Lout

lemma nb_eq : x.nb = 2 * 2 ^ (2 * x.k) := by
  unfold nb; rw [pow_mul]; norm_num; ring

lemma dwB_eq : x.dwB = dwBound x.k := by
  unfold dwB dwBound
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul, ← pow_mul]
  ring

lemma s45_eq : x.s45 = th45S x.c44 x.k := by
  unfold s45 th45S ml44S; ring

lemma s47_eq : x.s47 = ml47S x.c47 x.k := by
  unfold s47 ml47S; ring

lemma e44_eq : x.e44 = 2 ^ (x.c44 * (x.k + 1) ^ 2) := by
  unfold e44; ring

lemma e45_eq : x.e45 = (th45S x.c44 x.k + 1) ^ (x.c45 * (x.k + 1)) := by
  unfold e45; rw [s45_eq]; ring

lemma e47_eq : x.e47 = (x.k + 1) ^ (x.c47 * (x.k + 1) ^ 2) := by
  unfold e47; ring

/-- The number `thTorsoX k Q 1` of words per half-edge is at most `tX`. -/
lemma thTorsoX_one_le : thTorsoX x.k x.Q 1 ≤ x.tX := by
  unfold thTorsoX tX
  ring_nf
  wr_omega

lemma one_le_e44 : 1 ≤ x.e44 := by unfold e44; rw [one_mul]; exact Nat.one_le_two_pow

lemma one_le_N : 1 ≤ x.N := by unfold N; wr_omega

lemma N_le_M : x.N ≤ x.M := by
  unfold M thMr
  have := Nat.one_le_two_pow (n := 16 * (x.k + 1))
  exact Nat.le_mul_of_pos_left _ (by wr_omega)

lemma thMr_le_M : thMr x.k ≤ x.M := Nat.le_mul_of_pos_right _ (x.one_le_N)

lemma eS_le : x.eS ≤ x.eS * x.N3 := Nat.le_mul_of_pos_right _ (by unfold N3; have := x.one_le_N; wr_omega)

lemma N3_le : x.N3 ≤ x.eS * x.N3 :=
  Nat.le_mul_of_pos_left _ (by unfold eS; have := x.one_le_e44; wr_omega)

lemma kk_le (hK : 1 ≤ x.K) : x.k + x.k + 1 ≤ x.K * (x.k + x.k + 1) := Nat.le_mul_of_pos_left _ hK

lemma s47_le_Q : x.s47 + x.k ≤ x.Q := by
  unfold Q
  have h1 : 1 ≤ ml49X (x.s47 + x.k) x.k := by unfold ml49X; wr_omega
  have h8 : ml49X (x.s47 + x.k) x.k ≤ ml49X (x.s47 + x.k) x.k ^ 8 := by
    calc ml49X (x.s47 + x.k) x.k = ml49X (x.s47 + x.k) x.k ^ 1 := (pow_one _).symm
      _ ≤ ml49X (x.s47 + x.k) x.k ^ 8 := Nat.pow_le_pow_right h1 (by norm_num)
  unfold ml49Qa; unfold ml49X at h8 ⊢; wr_omega

lemma tX_le1 : (x.k + 1) * (x.k + 1) * 22 ≤ x.tX := Nat.le_mul_of_pos_right _ (by wr_omega)

lemma tX_le2 : x.Q + 1 ≤ x.tX := Nat.le_mul_of_pos_left _ (by positivity)

lemma TT_le1 : x.C * 3 ≤ x.TT := Nat.le_mul_of_pos_left _ (by
  have := x.tX_le1
  have : 0 < (x.k + 1) * (x.k + 1) := Nat.mul_pos (by wr_omega) (by wr_omega)
  wr_omega)

lemma TT_le2 : x.tX ≤ x.TT := Nat.le_mul_of_pos_right _ (by unfold C; wr_omega)

lemma R48_le1 : (x.k + 3) * x.N3 + x.TT + x.C * 6 + 1 ≤ x.R48 := Nat.le_mul_of_pos_right _ (by wr_omega)

lemma R48_le2 : x.c48 + 1 ≤ x.R48 := Nat.le_mul_of_pos_left _ (by wr_omega)

lemma k3_le : x.k + 3 ≤ (x.k + 3) * x.N3 :=
  Nat.le_mul_of_pos_right _ (by unfold N3; have := x.one_le_N; wr_omega)

lemma c_le : x.c44 + x.c45 + x.c47 ≤ (x.c44 + x.c45 + x.c47) * (x.C * 6 + 1) :=
  Nat.le_mul_of_pos_right _ (by wr_omega)

lemma N3_le' : x.N3 ≤ (x.k + 3) * x.N3 := Nat.le_mul_of_pos_left _ (by wr_omega)

lemma top_eq : x.top = x.M + x.SR + x.room + x.C + x.Q + x.TT + x.R48 + x.Rst + x.nb + x.dwB +
    x.s45 + x.s47 + x.Lout := rfl

/-- The numbers of the first part of `thPar` fit in a word. -/
lemma a_lt {w : ℕ} (h : x.top < 2 ^ w) : x.eS + x.s45 + x.s47 < 2 ^ w := by
  have h1 := x.eS_le
  rw [top_eq] at h
  unfold SR at h
  wr_omega

/-- The numbers of the second part of `thPar` fit in a word. -/
lemma b_lt {w : ℕ} (h : x.top < 2 ^ w) : x.C < 2 ^ w := by
  rw [top_eq] at h
  wr_omega

/-- The numbers of the third part of `thPar` fit in a word. -/
lemma c_lt {w : ℕ} (h : x.top < 2 ^ w) : x.Q + x.TT + x.R48 + x.Rst + x.Lout < 2 ^ w := by
  rw [top_eq] at h
  wr_omega

/-- The numbers of the last part of `thPar` fit in a word. -/
lemma d_lt {w : ℕ} (h : x.top < 2 ^ w) : x.nb + x.dwB < 2 ^ w := by
  rw [top_eq] at h
  wr_omega

/-- `k + 1` fits in a word. -/
lemma k_lt {w : ℕ} (h : x.top < 2 ^ w) : x.k + 1 < 2 ^ w := by
  have h1 := x.s47_le_Q
  have h2 := x.tX_le2
  have h3 := x.TT_le2
  rw [top_eq] at h
  wr_omega

end ThPar

private lemma le_two_pow (a : ℕ) : a ≤ 2 ^ a := (Nat.lt_two_pow_self).le

private lemma le_pow_of_two_le {b : ℕ} (hb : 2 ≤ b) (a : ℕ) : a ≤ b ^ a :=
  (Nat.lt_pow_self hb).le

private lemma le_mul_of_one_le {a b : ℕ} (hb : 1 ≤ b) : a ≤ a * b := Nat.le_mul_of_pos_right _ hb

private lemma le_mul_of_one_le' {a b : ℕ} (ha : 1 ≤ a) : b ≤ a * b := Nat.le_mul_of_pos_left _ ha


/-! ## The program

`thPar` runs four parts, each of which writes a piece of the row: `thPa` writes `s45, s47` and
returns `e44 + e45 + e47`; `thPb` writes `M, SR, room, C` and returns `C`; `thPc` writes
`Q, TT, R48, Rst, Lout`; `thPd` writes `nb, dwB`. -/

/-- The numbers `s45`, `s47`, and the sum of the three time rates. -/
wram_def thPa (powP : ℕ) (c44 c45 c47 : ℕ) (k, o) {
  k1 := k + 1
  e := c44 * k1
  e := e * k1
  a := powP(1, 2, e)
  e := c44 + 1
  e := e * k1
  s := powP(1, 2, e)
  mem[o] := s
  e := c45 * k1
  b := powP(1, s + 1, e)
  e := c47 * k1
  t := powP(1, k1, e)
  mem[o + 1] := t
  e := e * k1
  c := powP(1, k1, e)
  return a + b + c
}

/-- The spec of `thPa`. -/
def thPaSpec (w c44 c45 c47 : ℕ) : Spec ThPar where
  pre := fun x args => ⨆ (o : ℕ),
    ⌜args = [x.k, o] ∧ x.c44 = c44 ∧ x.c45 = c45 ∧ x.c47 = c47 ∧ 1 ≤ x.k ∧ x.top < 2 ^ w ∧
      o + 2 < 2 ^ w⌝ * Assn.list o (List.replicate 2 0)
  post := fun x args r => ⨆ (o : ℕ),
    ⌜args = [x.k, o] ∧ r = x.eS⌝ * Assn.list o [x.s45, x.s47]

/-- The cost of `thPa`. -/
def thPaCost (x : ThPar) : ℕ :=
  20 * (x.c44 * (x.k + 1) * (x.k + 1) + (x.c44 + 1) * (x.k + 1) + x.c45 * (x.k + 1) +
    x.c47 * (x.k + 1) + x.c47 * (x.k + 1) * (x.k + 1)) + 400

set_option maxHeartbeats 2000000 in
theorem thPa_meets {w c44 c45 c47 : ℕ} {p : Program} {f powP : ℕ}
    (hp : p.procs[f]? = some (thPa powP c44 c45 c47))
    (hpow : Meets w p powP ((thPowSpec w).withCost fun x _ => 20 * x.2.2 + 20)) :
    Meets w p f ((thPaSpec w c44 c45 c47).withCost fun x _ => thPaCost x) := by
  sep_enter x with h44 h45 h47 hk htop ho
  subst c44 c45 c47
  have hA := x.a_lt htop
  have hk' := x.k_lt htop
  clear htop
  simp only [ThPar.eS, ThPar.e44, ThPar.e45, ThPar.e47, ThPar.s45, ThPar.s47] at hA ⊢
  simp only [thPaCost]
  have hk1 : 2 ≤ x.k + 1 := by wr_omega
  have q1 : x.c44 * (x.k + 1) ≤ x.c44 * (x.k + 1) * (x.k + 1) := le_mul_of_one_le (by wr_omega)
  have q2 : x.c44 * (x.k + 1) * (x.k + 1) ≤ 1 * 2 ^ (x.c44 * (x.k + 1) * (x.k + 1)) := by
    rw [one_mul]; exact le_two_pow _
  have q3 : x.c44 + 1 ≤ (x.c44 + 1) * (x.k + 1) := le_mul_of_one_le (by wr_omega)
  have q4 : (x.c44 + 1) * (x.k + 1) ≤ 1 * 2 ^ ((x.c44 + 1) * (x.k + 1)) := by
    rw [one_mul]; exact le_two_pow _
  have q5 : x.c45 * (x.k + 1) ≤
      1 * (1 * 2 ^ ((x.c44 + 1) * (x.k + 1)) + 1) ^ (x.c45 * (x.k + 1)) := by
    rw [one_mul]
    exact le_pow_of_two_le
      (by have := Nat.one_le_two_pow (n := (x.c44 + 1) * (x.k + 1)); wr_omega) _
  have q6 : x.c47 * (x.k + 1) ≤ 1 * (x.k + 1) ^ (x.c47 * (x.k + 1)) := by
    rw [one_mul]; exact le_pow_of_two_le hk1 _
  have q7 : x.c47 * (x.k + 1) ≤ x.c47 * (x.k + 1) * (x.k + 1) := le_mul_of_one_le (by wr_omega)
  have q8 : x.c47 * (x.k + 1) * (x.k + 1) ≤ 1 * (x.k + 1) ^ (x.c47 * (x.k + 1) * (x.k + 1)) := by
    rw [one_mul]; exact le_pow_of_two_le hk1 _
  have r1 : x.c44 ≤ x.c44 * (x.k + 1) := le_mul_of_one_le (by wr_omega)
  have r2 : x.c45 ≤ x.c45 * (x.k + 1) := le_mul_of_one_le (by wr_omega)
  have r3 : x.c47 ≤ x.c47 * (x.k + 1) := le_mul_of_one_le (by wr_omega)
  have r4 : x.c44 < 2 ^ w := by wr_omega
  have r5 : x.c45 < 2 ^ w := by wr_omega
  have r6 : x.c47 < 2 ^ w := by wr_omega
  sep_step
  try subst_vars
  sep_step
  try subst_vars
  sep_step
  try subst_vars
  sep_step from ((1, 2, x.c44 * (x.k + 1) * (x.k + 1)) : ℕ × ℕ × ℕ)
  try subst_vars
  sep_step
  try subst_vars
  sep_step
  try subst_vars
  sep_step from ((1, 2, (x.c44 + 1) * (x.k + 1)) : ℕ × ℕ × ℕ)
  try subst_vars
  sep_step
  try subst_vars
  sep_step
  try subst_vars
  sep_step from ((1, 1 * 2 ^ ((x.c44 + 1) * (x.k + 1)) + 1, x.c45 * (x.k + 1)) : ℕ × ℕ × ℕ)
  try subst_vars
  sep_step
  try subst_vars
  sep_step from ((1, x.k + 1, x.c47 * (x.k + 1)) : ℕ × ℕ × ℕ)
  try subst_vars
  sep_step
  try subst_vars
  sep_step
  try subst_vars
  sep_step from ((1, x.k + 1, x.c47 * (x.k + 1) * (x.k + 1)) : ℕ × ℕ × ℕ)
  try subst_vars
  sep_run

/-- The numbers `M`, `SR`, `room` and `C`. The argument `eS` is `e44 + e45 + e47`. -/
wram_def thPb (powP : ℕ) (k, n, m, K, eS, o) {
  N := n + m + 1
  e := 16 * (k + 1)
  r := powP(2000000, 2, e)
  M := r * N
  mem[o] := M
  N3 := N * 3
  y := eS * N3
  SR := M * 4 + y
  mem[o + 1] := SR
  room := k + k + 1
  room := K * room
  room := room + N3
  mem[o + 2] := room
  C := room * 8 + SR + 4
  mem[o + 3] := C
  return C
}

/-- The spec of `thPb`. -/
def thPbSpec (w : ℕ) : Spec ThPar where
  pre := fun x args => ⨆ (o : ℕ),
    ⌜args = [x.k, x.n, x.m, x.K, x.eS, o] ∧ 1 ≤ x.k ∧ 1 ≤ x.K ∧ x.top < 2 ^ w ∧
      o + 4 < 2 ^ w⌝ * Assn.list o (List.replicate 4 0)
  post := fun x args r => ⨆ (o : ℕ),
    ⌜args = [x.k, x.n, x.m, x.K, x.eS, o] ∧ r = x.C⌝ * Assn.list o [x.M, x.SR, x.room, x.C]

/-- The cost of `thPb`. -/
def thPbCost (x : ThPar) : ℕ := 320 * (x.k + 1) + 400

set_option maxHeartbeats 2000000 in
theorem thPb_meets {w : ℕ} {p : Program} {f powP : ℕ}
    (hp : p.procs[f]? = some (thPb powP))
    (hpow : Meets w p powP ((thPowSpec w).withCost fun x _ => 20 * x.2.2 + 20)) :
    Meets w p f ((thPbSpec w).withCost fun x _ => thPbCost x) := by
  sep_enter x with hk hK htop ho
  have hC := x.b_lt htop
  clear htop
  have p16 : 16 * (x.k + 1) ≤ 2 ^ (16 * (x.k + 1)) := le_two_pow _
  have u1 := x.N_le_M
  have u2 := x.thMr_le_M
  have u3 := x.N3_le
  have u4 := x.kk_le hK
  simp only [ThPar.M, ThPar.N, ThPar.SR, ThPar.room, ThPar.C, ThPar.N3, thMr] at hC u1 u2 u3 u4 ⊢
  simp only [thPbCost]
  sep_step
  try subst_vars
  sep_step
  try subst_vars
  sep_step from ((2000000, 2, 16 * (x.k + 1)) : ℕ × ℕ × ℕ)
  try subst_vars
  sep_step
  try subst_vars
  sep_step
  try subst_vars
  sep_step
  try subst_vars
  sep_step
  try subst_vars
  sep_step
  try subst_vars
  sep_step
  try subst_vars
  sep_step
  try subst_vars
  sep_step
  try subst_vars
  sep_step
  try subst_vars
  sep_step
  try subst_vars
  sep_step
  try subst_vars
  sep_run

/-- The numbers `Q`, `TT`, `R48`, `Rst` and `Lout`. -/
wram_def thPc (rateP : ℕ) (c44 c45 c47 c48 : ℕ) (k, n, m, s47, C, eS, o) {
  Q := rateP(s47 + k, k)
  mem[o] := Q
  tX := (k + 1) * (k + 1)
  tX := tX * 22
  tX := tX * (Q + 1)
  TT := C * 3
  TT := tX * TT
  mem[o + 1] := TT
  N3 := (n + m + 1) * 3
  R := (k + 3) * N3
  R := R + TT + C * 6 + 1
  R := R * (c48 + 1)
  mem[o + 2] := R
  y := c44 + c45 + c47
  y := y * (C * 6 + 1)
  y := eS * N3 + y
  mem[o + 3] := y
  L := n * 4 + R + 3
  mem[o + 4] := L
  return 0
}

/-- The spec of `thPc`. -/
def thPcSpec (w c44 c45 c47 c48 : ℕ) : Spec ThPar where
  pre := fun x args => ⨆ (o : ℕ),
    ⌜args = [x.k, x.n, x.m, x.s47, x.C, x.eS, o] ∧ x.c44 = c44 ∧ x.c45 = c45 ∧ x.c47 = c47 ∧
      x.c48 = c48 ∧ 1 ≤ x.k ∧ x.top < 2 ^ w ∧ o + 5 < 2 ^ w⌝ *
    Assn.list o (List.replicate 5 0)
  post := fun x args r => ⨆ (o : ℕ),
    ⌜args = [x.k, x.n, x.m, x.s47, x.C, x.eS, o] ∧ r = 0⌝ *
    Assn.list o [x.Q, x.TT, x.R48, x.Rst, x.Lout]

/-- The cost of `thPc`. -/
def thPcCost (x : ThPar) : ℕ := 120 * x.k + 800

set_option maxHeartbeats 2000000 in
theorem thPc_meets {w c44 c45 c47 c48 : ℕ} {p : Program} {f rateP : ℕ}
    (hp : p.procs[f]? = some (thPc rateP c44 c45 c47 c48))
    (hrate : Meets w p rateP ((thRateSpec w).withCost fun x _ => 120 * x.2 + 400)) :
    Meets w p f ((thPcSpec w c44 c45 c47 c48).withCost fun x _ => thPcCost x) := by
  sep_enter x with h44 h45 h47 h48 hk htop ho
  subst c44 c45 c47 c48
  have hc := x.c_lt htop
  clear htop
  have u6 := x.s47_le_Q
  have u7 := x.tX_le1
  have u8 := x.tX_le2
  have u9 := x.TT_le1
  have u10 := x.TT_le2
  have u11 := x.R48_le1
  have u12 := x.R48_le2
  have u13 := x.k3_le
  have u14 := x.c_le
  have u15 := x.N3_le'
  simp only [ThPar.Q, ThPar.tX, ThPar.TT, ThPar.R48, ThPar.Rst, ThPar.Lout, ThPar.N3,
    ThPar.N] at hc u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 ⊢
  simp only [thPcCost]
  have h1 : 1 ≤ (x.k + 1) * (x.k + 1) := Nat.mul_pos (by wr_omega) (by wr_omega)
  have h22 : 22 < 2 ^ w := by wr_omega
  have r1 : x.c48 < 2 ^ w := by wr_omega
  have r2 : x.c44 + x.c45 + x.c47 < 2 ^ w := by wr_omega
  sep_step from ((x.s47 + x.k, x.k) : ℕ × ℕ)
  try subst_vars
  sep_step
  try subst_vars
  sep_step
  try subst_vars
  sep_step
  try subst_vars
  sep_step
  try subst_vars
  sep_step
  try subst_vars
  sep_step
  try subst_vars
  sep_step
  try subst_vars
  sep_step
  try subst_vars
  sep_step
  try subst_vars
  sep_step
  try subst_vars
  sep_step
  try subst_vars
  sep_step
  try subst_vars
  sep_step
  try subst_vars
  sep_step
  try subst_vars
  sep_step
  try subst_vars
  sep_step
  try subst_vars
  sep_step
  try subst_vars
  sep_run

/-- The numbers `nb = 2 · 4^k` and `dwB = dwBound k`. -/
wram_def thPd (powP : ℕ) (k, o) {
  f := powP(1, 4, k)
  g := f * 2
  mem[o] := g
  g := powP(1, 8, k)
  d := k + k
  d := d * (f + 1)
  d := d * 3
  d := d * g
  mem[o + 1] := d
  return 0
}

/-- The spec of `thPd`. -/
def thPdSpec (w : ℕ) : Spec ThPar where
  pre := fun x args => ⨆ (o : ℕ),
    ⌜args = [x.k, o] ∧ 1 ≤ x.k ∧ x.top < 2 ^ w ∧ o + 2 < 2 ^ w⌝ *
    Assn.list o (List.replicate 2 0)
  post := fun x args r => ⨆ (o : ℕ),
    ⌜args = [x.k, o] ∧ r = 0⌝ * Assn.list o [x.nb, x.dwB]

/-- The cost of `thPd`. -/
def thPdCost (x : ThPar) : ℕ := 40 * x.k + 300

set_option maxHeartbeats 2000000 in
theorem thPd_meets {w : ℕ} {p : Program} {f powP : ℕ}
    (hp : p.procs[f]? = some (thPd powP))
    (hpow : Meets w p powP ((thPowSpec w).withCost fun x _ => 20 * x.2.2 + 20)) :
    Meets w p f ((thPdSpec w).withCost fun x _ => thPdCost x) := by
  sep_enter x with hk htop ho
  have hd := x.d_lt htop
  clear htop
  simp only [ThPar.nb, ThPar.dwB] at hd ⊢
  simp only [thPdCost]
  have t2 : 1 ≤ 1 * 8 ^ x.k := by rw [one_mul]; exact Nat.one_le_pow _ _ (by norm_num)
  have t3 : 1 * 4 ^ x.k + 1 ≤ (x.k + x.k) * (1 * 4 ^ x.k + 1) := le_mul_of_one_le' (by wr_omega)
  have t4 : x.k + x.k ≤ (x.k + x.k) * (1 * 4 ^ x.k + 1) := le_mul_of_one_le (by wr_omega)
  have t5 : (x.k + x.k) * (1 * 4 ^ x.k + 1) * 3 ≤
      (x.k + x.k) * (1 * 4 ^ x.k + 1) * 3 * (1 * 8 ^ x.k) := le_mul_of_one_le t2
  have t6 : 1 * 8 ^ x.k ≤ (x.k + x.k) * (1 * 4 ^ x.k + 1) * 3 * (1 * 8 ^ x.k) :=
    le_mul_of_one_le' (by wr_omega)
  have t7 : 4 ≤ 1 * 4 ^ x.k := by
    rw [one_mul]; exact le_self_pow₀ (by norm_num) (by wr_omega)
  have t8 : 8 ≤ 1 * 8 ^ x.k := by
    rw [one_mul]; exact le_self_pow₀ (by norm_num) (by wr_omega)
  have h4 : 4 < 2 ^ w := by wr_omega
  have h8 : 8 < 2 ^ w := by wr_omega
  sep_step from ((1, 4, x.k) : ℕ × ℕ × ℕ)
  try subst_vars
  sep_step
  try subst_vars
  sep_step
  try subst_vars
  sep_step from ((1, 8, x.k) : ℕ × ℕ × ℕ)
  try subst_vars
  sep_step
  try subst_vars
  sep_step
  try subst_vars
  sep_step
  try subst_vars
  sep_step
  try subst_vars
  sep_run

/-- **The sizes.** -/
wram_def thPar (paP pbP pcP pdP : ℕ) (k, n, m, K, out) {
  e := paP(k, out)
  C := pbP(k, n, m, K, e, out + 2)
  t := mem[out + 1]
  z := pcP(k, n, m, t, C, e, out + 6)
  z := pdP(k, out + 11)
  return 0
}

/-- The spec of `thPar`. -/
def thParSpec (w c44 c45 c47 c48 : ℕ) : Spec ThPar where
  pre := fun x args => ⨆ (out : ℕ),
    ⌜args = [x.k, x.n, x.m, x.K, out] ∧ x.c44 = c44 ∧ x.c45 = c45 ∧ x.c47 = c47 ∧
      x.c48 = c48 ∧ 1 ≤ x.k ∧ 1 ≤ x.K ∧ x.top < 2 ^ w ∧ out + 13 < 2 ^ w⌝ *
    Assn.list out (List.replicate 13 0)
  post := fun x args r => ⨆ (out : ℕ),
    ⌜args = [x.k, x.n, x.m, x.K, out] ∧ r = 0⌝ * Assn.list out x.list

/-- The cost of `thPar`. -/
def thParCost (x : ThPar) : ℕ := thPaCost x + thPbCost x + thPcCost x + thPdCost x + 200

private lemma par_split (out : ℕ) :
    Assn.list out (List.replicate 13 0) =
      Assn.list out (List.replicate 2 0) * Assn.list (out + 2) (List.replicate 4 0) *
      Assn.list (out + 6) (List.replicate 5 0) * Assn.list (out + 11) (List.replicate 2 0) := by
  rw [show 13 = 2 + 4 + 5 + 2 from rfl, List.replicate_add, List.replicate_add,
    List.replicate_add, Assn.list_append, Assn.list_append, Assn.list_append]
  simp only [List.length_append, List.length_replicate]

private lemma par_join (out : ℕ) (x : ThPar) :
    Assn.list out [x.s45, x.s47] * Assn.list (out + 2) [x.M, x.SR, x.room, x.C] *
      Assn.list (out + 6) [x.Q, x.TT, x.R48, x.Rst, x.Lout] *
      Assn.list (out + 11) [x.nb, x.dwB] = Assn.list out x.list := by
  rw [show x.list = [x.s45, x.s47] ++ [x.M, x.SR, x.room, x.C] ++
      [x.Q, x.TT, x.R48, x.Rst, x.Lout] ++ [x.nb, x.dwB] from rfl,
    Assn.list_append, Assn.list_append, Assn.list_append]
  simp only [List.length_append, List.length_cons, List.length_nil]

set_option maxHeartbeats 2000000 in
theorem thPar_meets {w c44 c45 c47 c48 : ℕ} {p : Program} {f paP pbP pcP pdP : ℕ}
    (hp : p.procs[f]? = some (thPar paP pbP pcP pdP))
    (hpa : Meets w p paP ((thPaSpec w c44 c45 c47).withCost fun x _ => thPaCost x))
    (hpb : Meets w p pbP ((thPbSpec w).withCost fun x _ => thPbCost x))
    (hpc : Meets w p pcP ((thPcSpec w c44 c45 c47 c48).withCost fun x _ => thPcCost x))
    (hpd : Meets w p pdP ((thPdSpec w).withCost fun x _ => thPdCost x)) :
    Meets w p f ((thParSpec w c44 c45 c47 c48).withCost fun x _ => thParCost x) := by
  sep_enter x with h44 h45 h47 h48 hk hK htop hout
  simp only [thParCost]
  sep_apply par_split out
  sep_step from x
  sep_step from x
  sep_step
  sep_step from x
  sep_step from x
  sep_apply par_join out x
  sep_run

end MinorDecomp
