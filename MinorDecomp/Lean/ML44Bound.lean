module

public import MinorDecomp.Lean.ML44Lay
import MinorDecomp.Wram.FastArithHook

/-!
# The sizes of Main Lemma 4.4 in closed form

The program of the stage of Main Lemma 4.4 lays out the work areas of `upMain` in its scratch
area, and runs `upMain` with a tank and a scratch list. Here we bound all these sizes by
`2^{288(k+1)^2}`, times `|E(G)| + 1` for the parts that grow with `G`, when the input is the
output of Main Lemma 4.3, whose torsos are `(dwBound k, k)`-unbreakable. The stage gets
`2^{300(k+1)^2} (‖G‖ + 1)` words, which is more than all of them together.

The plan is the one of `UpWLBound.lean`. Every size of the work areas is a product of factors
such as `2^{2k}`, `2k` and `T = 3 s'^{2k}`, each at most a power of `x = s' + 2`, where
`s' = upBound s k`. So every size is at most `x^{4k+11}` (`ml44_sizes`). Since
`dwBound k + 2 ≤ 2^{6(k+1)}` (`dwBound_add_two_le`), we get `x ≤ 2^{9(k+1)}`, and
`x^{4k+11} ≤ 2^{288(k+1)^2}` (`ml44_pow_le`).
-/

@[expose] public section

namespace MinorDecomp

open SBDState DownWL HGraph

/-- The bound `dwBound k = 2k (2^{2k} + 1) · 3 · 2^{3k}` of Main Lemma 4.3 is below
`2^{6(k+1)} - 2`: the four factors are at most `2^{k+1}`, `2^{2k+1}`, `2^2` and `2^{3k}`. -/
lemma dwBound_add_two_le (k : ℕ) : dwBound k + 2 ≤ 2 ^ (6 * (k + 1)) := by
  unfold dwBound
  have hk : 2 * k ≤ 2 ^ (k + 1) := by
    have := Nat.lt_two_pow_self (n := k)
    rw [pow_succ]; wr_omega
  have h2 : 2 ^ (2 * k) + 1 ≤ 2 ^ (2 * k + 1) := by
    rw [pow_succ]; have := Nat.one_le_two_pow (n := 2 * k); wr_omega
  have h3 : 2 * k * (2 ^ (2 * k) + 1) * 3 * 2 ^ (3 * k) ≤
      2 ^ (k + 1) * 2 ^ (2 * k + 1) * 4 * 2 ^ (3 * k) := by
    gcongr; norm_num
  have e1 : 2 ^ (k + 1) * 2 ^ (2 * k + 1) * 4 * 2 ^ (3 * k) = 2 ^ (6 * k + 4) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, ← pow_add, ← pow_add]
    congr 1; ring
  have e2 : 2 ^ (6 * (k + 1)) = 2 ^ (6 * k + 4) * 4 := by
    rw [show 6 * (k + 1) = (6 * k + 4) + 2 by ring, pow_add]; norm_num
  have := Nat.one_le_two_pow (n := 6 * k + 4)
  wr_omega

/-- The facts on `x = s' + 2` of `UpWLBound.lean` hold for `s' = upBound s k` once `k ≥ 1`. -/
lemma ml44_xfacts {k : ℕ} (hk : 1 ≤ k) (s : ℕ) : XFacts k (upBound s k) := by
  have h1 : 2 ^ (2 * k) ≤ 2 * k * (2 ^ (2 * k) + 1) :=
    calc 2 ^ (2 * k) ≤ 1 * (2 ^ (2 * k) + 1) := by wr_omega
      _ ≤ 2 * k * (2 ^ (2 * k) + 1) := Nat.mul_le_mul_right _ (by wr_omega)
  have h4 : 4 ≤ 2 ^ (2 * k) :=
    calc (4 : ℕ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by norm_num) (by wr_omega)
  have h2 : 2 * k * 5 ≤ 2 * k * (2 ^ (2 * k) + 1) := Nat.mul_le_mul_left _ (by wr_omega)
  have e : upBound s k = s + 2 * k * (2 ^ (2 * k) + 1) := rfl
  refine ⟨hk, ?_, ?_, ?_⟩ <;> rw [e] <;> wr_omega

/-- **The sizes of the work areas** are at most a power of `x = s' + 2`: the numbers that
`ml44Fits` checks, the words `ml44AS` of the work areas beyond the two arrays of `E` words, the
time of the layout, and the factor `3 (2k + 1)` of `saBound`. -/
lemma ml44_sizes {k : ℕ} (hk : 1 ≤ k) (s E : ℕ) :
    2 * ml44Big k s + 30 ≤ (upBound s k + 2) ^ (4 * k + 12) ∧
      ml44tk k s ≤ (upBound s k + 2) ^ (4 * k + 12) ∧
      (upBound s k + k + 1 + 1) * Nat.choose (upBound s k + k + 1) (k + 1) ≤
        (upBound s k + 2) ^ (4 * k + 12) ∧
      ml44AS k s E ≤ (upBound s k + 2) ^ (4 * k + 12) + 2 * E ∧
      100 * k + 800 ≤ (upBound s k + 2) ^ (4 * k + 12) ∧
      3 * (2 * k + 1) ≤ (upBound s k + 2) ^ (4 * k + 12) := by
  have hX := ml44_xfacts hk s
  have h8 := hX.x8
  wr_set x := upBound s k + 2 with hx
  have hL : ml44L k ≤ x ^ 1 := by rw [pow_one]; exact hX.two
  have hk1 : 2 * k ≤ x ^ 1 := by rw [pow_one]; have := hX.kk; wr_omega
  have hkx : k ≤ x ^ 1 := by wr_omega
  have hkk : 2 * k + 2 ≤ x := hX.kk
  have hT1 : ml44T k s + 1 ≤ x ^ (2 * k + 1) := hX.T1
  have hT : ml44T k s ≤ x ^ (2 * k + 1) := by wr_omega
  have hAM1 : ml44AM k s + 1 ≤ x ^ (2 * k + 2) := hX.AM
  have hAM : ml44AM k s ≤ x ^ (2 * k + 2) := by wr_omega
  have hLT : ml44LT k s ≤ ml44AM k s := by unfold ml44AM; wr_omega
  have h2 : 2 ≤ x ^ 1 := by rw [pow_one]; wr_omega
  have hnrS : ml44nrS k s ≤ x ^ (2 * k + 4) :=
    (xp_add h8 (xp_mul hk1 hAM) hkx (le_refl _) (by wr_omega)).trans (xp_mono h8 (by wr_omega))
  have hniS : ml44niS k s ≤ x ^ (2 * k + 3) := by
    have a : 2 * ml44T k s + 1 ≤ x ^ (1 + (2 * k + 1)) :=
      (show 2 * ml44T k s + 1 ≤ 2 * (ml44T k s + 1) by wr_omega).trans (xp_mul h2 hT1)
    exact (xp_add h8 hAM a (by wr_omega) (le_refl _)).trans (xp_mono h8 (by wr_omega))
  have hnvS : ml44nvS k s ≤ x ^ (2 * k + 4) :=
    (xp_mul hk1 hniS).trans (xp_mono h8 (by wr_omega))
  have hsI : ml44sI k s ≤ x ^ (1 + (2 * k + 1)) := xp_mul hk1 hT
  have hsQ : ml44sQ k s ≤ x ^ (1 + (1 + (2 * k + 1))) := xp_mul hk1 hsI
  have hs1 : upBound s k ≤ x ^ 1 := by rw [pow_one]; wr_omega
  have hn2 : upBound s k + k + 1 + 1 ≤ x ^ 2 := by
    have : 2 * x ≤ x * x := Nat.mul_le_mul_right _ (by wr_omega)
    rw [pow_two]; wr_omega
  have hch : Nat.choose (upBound s k + k + 1) (k + 1) ≤ x ^ (2 * (k + 1)) :=
    (Nat.choose_le_pow _ _).trans
      ((Nat.pow_le_pow_left (show upBound s k + k + 1 ≤ x ^ 2 by wr_omega) _).trans_eq
        (pow_mul x 2 (k + 1)).symm)
  have hch2 : 2 * Nat.choose (upBound s k + k + 1) (k + 1) ≤ x ^ (1 + 2 * (k + 1)) :=
    xp_mul h2 hch
  have hnoS : ml44noS k s ≤ x ^ (4 * k + 4) := by
    have a : ml44noS k s ≤ 2 * Nat.choose (upBound s k + k + 1) (k + 1) * (ml44T k s + 1) :=
      Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    exact a.trans ((xp_mul hch2 hT1).trans (xp_mono h8 (by wr_omega)))
  have htk : ml44tk k s ≤ x ^ (2 * k + 9) := by
    have a1 : 23 * ml44sI k s ≤ x ^ (2 + (1 + (2 * k + 1))) :=
      xp_mul (xp_const (m := 2) h8 (by norm_num)) hsI
    have a2 : 6 * ml44sQ k s ≤ x ^ (1 + (1 + (1 + (2 * k + 1)))) :=
      xp_mul (xp_const (m := 1) h8 (by norm_num)) hsQ
    have b1 := xp_add h8 a1 a2 (le_refl _) (by wr_omega)
    have b2 := xp_add h8 b1 (xp_const (m := 2) h8 (by norm_num) : (10 : ℕ) ≤ _) (le_refl _)
      (by wr_omega)
    have c1 : ml44bsz k s ≤ x ^ (1 + 1 + (2 + (1 + (2 * k + 1)) + 1 + 1)) :=
      xp_mul (xp_mul h2 hL) b2
    exact (xp_mul hL c1).trans (xp_mono h8 (by wr_omega))
  have hchT : (upBound s k + k + 1 + 1) * Nat.choose (upBound s k + k + 1) (k + 1) ≤
      x ^ (2 + 2 * (k + 1)) := xp_mul hn2 hch
  have hc900 : 900 ≤ x ^ 4 := xp_const (m := 4) h8 (by norm_num)
  have hlay : 100 * k + 800 ≤ x ^ (4 + 1) := by
    have : 900 * x ≤ x ^ 4 * x := Nat.mul_le_mul_right _ hc900
    rw [pow_succ]; wr_omega
  have hsa : 3 * (2 * k + 1) ≤ x ^ (1 + 1) := by
    have : 3 * x ≤ x * x := Nat.mul_le_mul_right _ (by wr_omega)
    rw [pow_succ, pow_one]; wr_omega
  -- every term is at most `Z = x^{4k+9}`, and `64 Z ≤ x^{4k+12}`
  have hZ64 : 64 * x ^ (4 * k + 9) ≤ x ^ (4 * k + 12) := by
    have : 64 ≤ x ^ 3 := xp_const (m := 3) h8 (by norm_num)
    calc 64 * x ^ (4 * k + 9) ≤ x ^ 3 * x ^ (4 * k + 9) := Nat.mul_le_mul_right _ this
      _ = x ^ (4 * k + 12) := by rw [← pow_add]; congr 1; wr_omega
  have up : ∀ a, a ≤ 4 * k + 9 → x ^ a ≤ x ^ (4 * k + 9) := fun a ha => xp_mono h8 ha
  have zL := hL.trans (up _ (by wr_omega))
  have zk := hkx.trans (up _ (by wr_omega))
  have zT := hT.trans (up _ (by wr_omega))
  have zAM := hAM.trans (up _ (by wr_omega))
  have znrS := hnrS.trans (up _ (by wr_omega))
  have zniS := hniS.trans (up _ (by wr_omega))
  have znvS := hnvS.trans (up _ (by wr_omega))
  have zsI := hsI.trans (up _ (by wr_omega))
  have zsQ := hsQ.trans (up _ (by wr_omega))
  have zs1 := hs1.trans (up _ (by wr_omega))
  have znoS := hnoS.trans (up _ (by wr_omega))
  have ztk := htk.trans (up _ (by wr_omega))
  have zch := hchT.trans (up _ (by wr_omega))
  have zlay := hlay.trans (up _ (by wr_omega))
  have zsa := hsa.trans (up _ (by wr_omega))
  have z1 : 1 ≤ x ^ (4 * k + 9) := Nat.one_le_pow _ _ (by wr_omega)
  have hmono : x ^ (4 * k + 9) ≤ x ^ (4 * k + 12) := xp_mono h8 (by wr_omega)
  have dBig : ml44Big k s = ml44AM k s + ml44T k s + ml44nrS k s + ml44niS k s +
      2 * ml44nvS k s + ml44noS k s + ml44sI k s + ml44sQ k s + upBound s k + ml44L k + k +
      2 * k := rfl
  have dAS : ml44AS k s E = (1 + ml44LT k s + ml44T k s) + 4 * ml44nrS k s + 2 * E +
      ml44niS k s + 5 * ml44nvS k s + 24 + 6 * ml44T k s + upBound s k + ml44noS k s +
      2 * ml44L k + ml44LT k s + 2 * ml44AM k s := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wr_omega

/-- The power `x^{4k+12}` of `ml44_sizes` is at most `2^{288(k+1)^2}` when the torsos of the
input are `(dwBound k, k)`-unbreakable, since then `x ≤ 2^{9(k+1)}`. -/
lemma ml44_pow_le (k : ℕ) :
    (upBound (dwBound k) k + 2) ^ (4 * k + 12) ≤ 2 ^ (288 * (k + 1) ^ 2) := by
  have hx : upBound (dwBound k) k + 2 ≤ 2 ^ ((6 + 3) * (k + 1)) :=
    upBound_add_two_le (by norm_num) (dwBound_add_two_le k)
  calc (upBound (dwBound k) k + 2) ^ (4 * k + 12) ≤ (2 ^ ((6 + 3) * (k + 1))) ^ (4 * k + 12) :=
        Nat.pow_le_pow_left hx _
    _ = 2 ^ ((6 + 3) * (k + 1) * (4 * k + 12)) := by rw [← pow_mul]
    _ ≤ 2 ^ (288 * (k + 1) ^ 2) := by
        apply Nat.pow_le_pow_right (by norm_num)
        have : 4 * k + 12 ≤ 32 * (k + 1) := by wr_omega
        calc (6 + 3) * (k + 1) * (4 * k + 12) ≤ (6 + 3) * (k + 1) * (32 * (k + 1)) :=
              Nat.mul_le_mul_left _ this
          _ = 288 * (k + 1) ^ 2 := by ring

/-- The bound of the stage is `2^{12(k+1)^2} ≥ 4096` times the bound `2^{288(k+1)^2}`. -/
lemma ml44_exp_split (k : ℕ) :
    4096 * 2 ^ (288 * (k + 1) ^ 2) ≤ 2 ^ (300 * (k + 1) ^ 2) := by
  have h1 : 12 ≤ 12 * (k + 1) ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
  calc 4096 * 2 ^ (288 * (k + 1) ^ 2) = 2 ^ 12 * 2 ^ (288 * (k + 1) ^ 2) := by norm_num
    _ ≤ 2 ^ (12 * (k + 1) ^ 2) * 2 ^ (288 * (k + 1) ^ 2) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) h1)
    _ = 2 ^ (300 * (k + 1) ^ 2) := by
        rw [← pow_add, show 12 * (k + 1) ^ 2 + 288 * (k + 1) ^ 2 = 300 * (k + 1) ^ 2 by ring]

end MinorDecomp
