module

public import MinorDecomp.Lean.Thm12Torso
import MinorDecomp.Wram.FastArithHook

/-!
# The rates of Main Lemma 4.9 for Theorem 1.2

`thTorso` sizes the work areas of Main Lemma 4.9 by a rate `Q`, and its cost uses a second rate
`Qc` (`Ml49Rate`). Here we give both, for all `s ≥ 1` and `k`:

* `ml49Qa s k = 1000 X⁸`, with `X = 2 · 4^{4k} · (2s)^{k+2} + s + k + 2`, bounds the rooms and the
  work area of `ml49`. In the big case (`(2s)^{k+2} ≤ n`) the areas are linear in `n` and `m` with
  coefficients polynomial in `s` and `P = mlPb s k ≤ X`; in the small case `n < (2s)^{k+2} ≤ X`,
  so `n`, `m ≤ n²` and `P = mlPs n k` are all at most `X` or `X²`. `thRate` computes `ml49Qa` in
  `O(k)` steps.
* `ml49Qc s k` bounds the cost. In the big case the cost is linear in `n + m` (`ml49Qb`); in the
  small case `n < (2s)^{k+2}`, so the cost is at most its largest value over these finitely many
  `n` and `m ≤ n²` (`ml49Qs`). This bound is only used in proofs, so it needs no closed form.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

namespace MinorDecomp

/-- The base `X = 2 · 4^{4k} · (2s)^{k+2} + s + k + 2` of the area rate. -/
def ml49X (s k : ℕ) : ℕ := 2 * 4 ^ (4 * k) * (s + s) ^ (k + 2) + s + k + 2

/-- **The area rate of Main Lemma 4.9:** `1000 X⁸`. -/
def ml49Qa (s k : ℕ) : ℕ := 1000 * ml49X s k ^ 8

/-- The cost rate of Main Lemma 4.9 in the big case. -/
def ml49Qb (s k : ℕ) : ℕ :=
  lpW s + lpIterCost s k * (s + 1) + mlLeafRunCost s k (mlPb s k) + 300 * k + 1500

/-- The largest cost of Main Lemma 4.9 in the small case: over `n < (2s)^{k+2}` and `m ≤ n²`. -/
def ml49Qs (s k : ℕ) : ℕ :=
  (Finset.range ((2 * s) ^ (k + 2))).sup fun n =>
    (Finset.range (n * n + 1)).sup fun m => ml49Cost n m s k

/-- **The cost rate of Main Lemma 4.9.** -/
def ml49Qc (s k : ℕ) : ℕ := ml49Qb s k + ml49Qs s k

section Bounds

variable {s k : ℕ}

private lemma x_ge (hs : 1 ≤ s) :
    1 ≤ ml49X s k ∧ s ≤ ml49X s k ∧ k ≤ ml49X s k ∧ (2 * s) ^ (k + 2) ≤ ml49X s k ∧
      mlPb s k ≤ ml49X s k ∧ 2 * 4 ^ (4 * k) * (2 * s) ^ (k + 2) + 1 ≤ ml49X s k := by
  have e2 : ml49X s k = 2 * 4 ^ (4 * k) * (2 * s) ^ (k + 2) + s + k + 2 := by
    unfold ml49X; rw [← two_mul]
  rw [e2]
  have hF : 1 ≤ 4 ^ (4 * k) := Nat.one_le_pow _ _ (by norm_num)
  have hB : 2 * s ≤ (2 * s) ^ (k + 2) := by
    calc 2 * s = (2 * s) ^ 1 := (pow_one _).symm
      _ ≤ (2 * s) ^ (k + 2) := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
  have hFB : (2 * s) ^ (k + 2) ≤ 2 * 4 ^ (4 * k) * (2 * s) ^ (k + 2) :=
    Nat.le_mul_of_pos_left _ (by positivity)
  have hP : 2 * 4 ^ (4 * k) * (s + 1) ≤ 2 * 4 ^ (4 * k) * (2 * s) ^ (k + 2) :=
    Nat.mul_le_mul_left _ (by wr_omega)
  unfold mlPb
  refine ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩

/-- In the small case `mlPs n k ≤ X`. -/
private lemma ps_le {n : ℕ} (hn : n < (2 * s) ^ (k + 2)) : mlPs n k ≤ ml49X s k := by
  have e2 : ml49X s k = 2 * 4 ^ (4 * k) * (2 * s) ^ (k + 2) + s + k + 2 := by
    unfold ml49X; rw [← two_mul]
  unfold mlPs; rw [e2]
  have : 2 * 4 ^ (4 * k) * (n + 1) ≤ 2 * 4 ^ (4 * k) * (2 * s) ^ (k + 2) :=
    Nat.mul_le_mul_left _ (by wr_omega)
  wr_omega

private lemma pow_le8 {X : ℕ} (h : 1 ≤ X) {j : ℕ} (hj : j ≤ 8) : X ^ j ≤ X ^ 8 :=
  Nat.pow_le_pow_right h hj

/-- `slMinSpace` at sizes at most `X`, `X²` and `X`. -/
private lemma slMin_le {X n m P : ℕ} (h1 : 1 ≤ X) (hn : n ≤ X) (hm : m ≤ X * X) (hP : P ≤ X) :
    slMinSpace n m P ≤ 200 * X ^ 8 := by
  have h0 : slMinSpace n m P ≤ slMinSpace X (X * X) X := by
    unfold slMinSpace slCutN; gcongr
  refine h0.trans ?_
  unfold slMinSpace slCutN
  have e1 := pow_le8 h1 (j := 1) (by norm_num)
  have e3 := pow_le8 h1 (j := 3) (by norm_num)
  have e4 := pow_le8 h1 (j := 4) (by norm_num)
  have e5 := pow_le8 h1 (j := 5) (by norm_num)
  have e6 := pow_le8 h1 (j := 6) (by norm_num)
  have e7 := pow_le8 h1 (j := 7) (by norm_num)
  have e2 := pow_le8 h1 (j := 2) (by norm_num)
  have e0 : 1 ≤ X ^ 8 := Nat.one_le_pow _ _ h1
  ring_nf
  ring_nf at e1
  wr_omega

/-- `mlZ` at sizes at most `X`, `X²`, `X`, `X` and `X`. -/
private lemma mlZ_le {X n m P s' k' : ℕ} (h1 : 1 ≤ X) (hn : n ≤ X) (hm : m ≤ X * X)
    (hP : P ≤ X) (hs : s' ≤ X) (hk : k' ≤ X) :
    mlZ n m P s' k' ≤ 300 * X ^ 8 := by
  have hsm := slMin_le h1 hn hm hP
  have hPn : P * n ≤ X ^ 2 := by rw [sq]; exact Nat.mul_le_mul hP hn
  have hPP : P * P ≤ X ^ 2 := by rw [sq]; exact Nat.mul_le_mul hP hP
  have hm2 : m ≤ X ^ 2 := by rw [sq]; exact hm
  have e2 := pow_le8 h1 (j := 2) (by norm_num)
  have e1 := pow_le8 h1 (j := 1) (by norm_num)
  rw [pow_one] at e1
  have hz := mlZ_eq n m P s' k'
  unfold mlI at hz
  clear * - hn hm2 hPn hPP hP hs hk hsm e2 e1 hz h1
  wr_omega

/-- The arithmetic of `coreZ_le`. -/
private lemma core_arith {s n Y Yn L Z : ℕ} (hz : Z ≤ 300 * Y) (hs : s ≤ Y) (hss : s * s ≤ Y)
    (hsn : s * n ≤ Yn) (hnl : n * L ≤ 56 * Yn) (hn8 : n ≤ Yn) (hY : 1 ≤ Y) :
    n + (n + (n + (s + (s + (2 * s + (s + ((s * n + s) + ((n + 1) +
      (n + ((n + s * n) + (s + (s + ((2 * (s * s) + 2) + (4 + (n * L +
      Z))))))))))))))) ≤ 400 * Yn + 400 * Y := by
  wr_omega

/-- The big-case work area of `mlBigCore`, linear in `n`. -/
private lemma coreZ_le {X n P : ℕ} (h1 : 1 ≤ X) (hs : s ≤ X) (hk : k ≤ X) (hP : P ≤ X) :
    mlCoreZ n s k P ≤ 400 * (X ^ 8 * n) + 400 * X ^ 8 := by
  have hz := mlZ_le (n := s) (m := s * s) (s' := s) (k' := k) h1 hs (Nat.mul_le_mul hs hs) hP hs hk
  have e2 := pow_le8 h1 (j := 2) (by norm_num)
  have e1 := pow_le8 h1 (j := 1) (by norm_num)
  rw [pow_one] at e1
  have hY : 1 ≤ X ^ 8 := Nat.one_le_pow _ _ h1
  have hss : s * s ≤ X ^ 8 := by
    have : s * s ≤ X ^ 2 := by rw [sq]; exact Nat.mul_le_mul hs hs
    wr_omega
  have hl : lpW s ≤ 56 * X ^ 8 := by
    have e : lpW s = 6 * (s * (s + s)) + 18 * (s + s) + 8 := rfl
    have : s * (s + s) = 2 * (s * s) := by ring
    clear * - e this hss hs e1 hY
    wr_omega
  have hsn : s * n ≤ X ^ 8 * n := Nat.mul_le_mul_right _ (hs.trans e1)
  have hnl : n * lpW s ≤ 56 * (X ^ 8 * n) := by
    calc n * lpW s ≤ n * (56 * X ^ 8) := Nat.mul_le_mul_left _ hl
      _ = 56 * (X ^ 8 * n) := by ring
  have hn8 : n ≤ X ^ 8 * n := Nat.le_mul_of_pos_left _ hY
  have hc : mlCoreZ n s k P = n + (n + (n + (s + (s + (2 * s + (s + ((s * n + s) + ((n + 1) +
      (n + ((n + s * n) + (s + (s + ((2 * (s * s) + 2) + (4 + (n * lpW s +
      mlZ s (s * s) P s k))))))))))))))) := rfl
  rw [hc]
  exact core_arith hz (hs.trans e1) hss hsn hnl hn8 hY

/-- **The areas of Main Lemma 4.9 are at most `ml49Qa s k (n + 1)` or `ml49Qa s k (n + m + 1)`.** -/
lemma ml49_areas_le (hs : 1 ≤ s) {n m : ℕ} (hm : m ≤ n * n) :
    ml49Lb n s k ≤ ml49Qa s k * (n + 1) ∧ ml49Le n s k ≤ ml49Qa s k * (n + 1) ∧
      ml49Z n m s k ≤ ml49Qa s k * (n + m + 1) := by
  obtain ⟨h1, hsX, hkX, hBX, hPX, -⟩ := x_ge (k := k) hs
  wr_set X := ml49X s k with hXd
  have e2 := pow_le8 h1 (j := 2) (by norm_num)
  have e1 := pow_le8 h1 (j := 1) (by norm_num)
  rw [pow_one] at e1
  have hQ : ml49Qa s k = 1000 * X ^ 8 := rfl
  have hXX : X * X = X ^ 2 := by ring
  have ex1 : ml49Qa s k * (n + 1) = 1000 * (X ^ 8 * n) + 1000 * X ^ 8 := by rw [hQ]; ring
  have ex2 : ml49Qa s k * (n + m + 1) = 1000 * (X ^ 8 * n) + 1000 * (X ^ 8 * m) + 1000 * X ^ 8 := by
    rw [hQ]; ring
  rw [ex1, ex2]
  have hn8 : n ≤ X ^ 8 * n := Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ h1)
  have hm8 : m ≤ X ^ 8 * m := Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ h1)
  have hY : 1 ≤ X ^ 8 := Nat.one_le_pow _ _ h1
  by_cases hbig : (2 * s) ^ (k + 2) ≤ n
  · unfold ml49Lb ml49Le ml49Z
    rw [ite_eq_left hbig, ite_eq_left hbig, ite_eq_left hbig]
    have hPs : mlPb s k * s ≤ X ^ 2 := by rw [← hXX]; exact Nat.mul_le_mul hPX hsX
    have hPP : mlPb s k * mlPb s k ≤ X ^ 2 := by rw [← hXX]; exact Nat.mul_le_mul hPX hPX
    have hn1 : n * (mlPb s k * s) ≤ X ^ 8 * n := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (hPs.trans e2)
    have hn2 : n * (2 * (mlPb s k * mlPb s k) + 2) ≤ 4 * (X ^ 8 * n) := by
      calc n * (2 * (mlPb s k * mlPb s k) + 2) ≤ n * (4 * X ^ 8) :=
            Nat.mul_le_mul_left _ (by wr_omega)
        _ = 4 * (X ^ 8 * n) := by ring
    have hc := coreZ_le (n := n) h1 hsX hkX hPX
    unfold mlI
    clear * - hn1 hn2 hc hn8 hm8 hY
    refine ⟨by wr_omega, by wr_omega, by wr_omega⟩
  · unfold ml49Lb ml49Le ml49Z
    rw [ite_eq_right hbig, ite_eq_right hbig, ite_eq_right hbig]
    have hn : n < (2 * s) ^ (k + 2) := by wr_omega
    have hPs := ps_le hn
    have hnX : n ≤ X := by wr_omega
    have hmX : m ≤ X * X := hm.trans (Nat.mul_le_mul hnX hnX)
    have hz := mlZ_le h1 hnX hmX hPs hsX hkX
    have h3 : mlPs n k * (n + 1) ≤ X ^ 2 + X := by
      have : mlPs n k * (n + 1) ≤ X * (X + 1) := Nat.mul_le_mul hPs (by wr_omega)
      have : X * (X + 1) = X ^ 2 + X := by ring
      wr_omega
    have h4 : mlPs n k * mlPs n k ≤ X ^ 2 := by rw [← hXX]; exact Nat.mul_le_mul hPs hPs
    unfold mlSmallZ
    have hY8 : X ^ 2 + X ≤ 2 * X ^ 8 := by wr_omega
    clear * - h3 h4 hz hn8 hm8 hY hY8 e2 hnX e1
    refine ⟨by wr_omega, by wr_omega, by wr_omega⟩

/-- **The word facts of Main Lemma 4.9** hold when `ml49Qa s k (n + m + 1)` fits in a word. -/
lemma ml49_words (hs : 1 ≤ s) {w n m : ℕ} (hw : ml49Qa s k * (n + m + 1) < 2 ^ w) :
    Ml49Words w n s k := by
  obtain ⟨h1, hsX, hkX, hBX, hPX, -⟩ := x_ge (k := k) hs
  wr_set X := ml49X s k with hXd
  have e2 := pow_le8 h1 (j := 2) (by norm_num)
  have e1 := pow_le8 h1 (j := 1) (by norm_num)
  rw [pow_one] at e1
  have hQ : ml49Qa s k = 1000 * X ^ 8 := rfl
  have hXX : X * X = X ^ 2 := by ring
  have ex2 : ml49Qa s k * (n + m + 1) = 1000 * (X ^ 8 * n) + 1000 * (X ^ 8 * m) + 1000 * X ^ 8 := by
    rw [hQ]; ring
  rw [ex2] at hw
  have hn8 : n ≤ X ^ 8 * n := Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ h1)
  have hY : 1 ≤ X ^ 8 := Nat.one_le_pow _ _ h1
  have hns : (n + 1) * (s + s) ≤ 2 * (X ^ 8 * n) + 2 * X ^ 8 := by
    calc (n + 1) * (s + s) ≤ (n + 1) * (2 * X ^ 8) := Nat.mul_le_mul_left _ (by wr_omega)
      _ = 2 * (X ^ 8 * n) + 2 * X ^ 8 := by ring
  refine ⟨by wr_omega, ?_⟩
  split_ifs with hbig
  · have hPP : mlPb s k * (s + mlPb s k + 2) ≤ 4 * X ^ 8 := by
      have : mlPb s k * (s + mlPb s k + 2) ≤ X * (4 * X) := Nat.mul_le_mul hPX (by wr_omega)
      have : X * (4 * X) = 4 * X ^ 2 := by ring
      wr_omega
    have hnP : n * mlPb s k ≤ X ^ 8 * n := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (hPX.trans e1)
    exact ⟨⟨by unfold SlFits; wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩, by wr_omega⟩
  · have hn : n < (2 * s) ^ (k + 2) := by wr_omega
    have hPs := ps_le hn
    have hnX : n ≤ X := by wr_omega
    have hPP : mlPs n k * (n + mlPs n k + 2) ≤ 4 * X ^ 8 := by
      have : mlPs n k * (n + mlPs n k + 2) ≤ X * (4 * X) := Nat.mul_le_mul hPs (by wr_omega)
      have : X * (4 * X) = 4 * X ^ 2 := by ring
      wr_omega
    exact ⟨by unfold SlFits; wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩

/-- **The cost of Main Lemma 4.9 is at most `ml49Qc s k (n + m + 1)`.** -/
lemma ml49_cost_le {n m : ℕ} (hm : m ≤ n * n) : ml49Cost n m s k ≤ ml49Qc s k * (n + m + 1) := by
  by_cases hbig : (2 * s) ^ (k + 2) ≤ n
  · have hb : ml49Cost n m s k ≤ ml49Qb s k * (n + m + 1) := by
      unfold ml49Cost mlBigCost mlBigCoreCost incBuildCost mlI
      rw [ite_eq_left hbig]
      unfold ml49Qb
      wr_set a := lpW s
      wr_set b := lpIterCost s k
      wr_set c := mlLeafRunCost s k (mlPb s k)
      have ex : (a + b * (s + 1) + c + 300 * k + 1500) * (n + m + 1) =
          a * (n + m + 1) + b * ((s + 1) * (n + m + 1)) + c * (n + m + 1) +
            (300 * (k * n) + 300 * (k * m) + 300 * k + 1500 * n + 1500 * m + 1500) := by ring
      have r1 : n * a ≤ a * (n + m + 1) := by
        rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by wr_omega)
      have r2 : b * (n + s * n) ≤ b * ((s + 1) * (n + m + 1)) := by
        apply Nat.mul_le_mul_left
        calc n + s * n = (s + 1) * n := by ring
          _ ≤ (s + 1) * (n + m + 1) := Nat.mul_le_mul_left _ (by wr_omega)
      have r3 : n * (c + 80) = n * c + 80 * n := by ring
      have r4 : n * c ≤ c * (n + m + 1) := by
        rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by wr_omega)
      rw [ex, r3]
      wr_omega
    exact hb.trans (Nat.mul_le_mul_right _ (by unfold ml49Qc; wr_omega))
  · have hn : n ∈ Finset.range ((2 * s) ^ (k + 2)) := Finset.mem_range.mpr (by wr_omega)
    have hm' : m ∈ Finset.range (n * n + 1) := Finset.mem_range.mpr (by wr_omega)
    have h1 : ml49Cost n m s k ≤ ml49Qs s k :=
      le_trans (Finset.le_sup (f := fun m => ml49Cost n m s k) hm')
        (Finset.le_sup (f := fun n => (Finset.range (n * n + 1)).sup fun m => ml49Cost n m s k) hn)
    calc ml49Cost n m s k ≤ ml49Qc s k := h1.trans (by unfold ml49Qc; wr_omega)
      _ ≤ ml49Qc s k * (n + m + 1) := Nat.le_mul_of_pos_right _ (by wr_omega)

/-- **The rates `ml49Qa` and `ml49Qc` meet `Ml49Rate`.** -/
theorem ml49Rate_of (w : ℕ) (hs : 1 ≤ s) : Ml49Rate w s k (ml49Qa s k) (ml49Qc s k) :=
  fun _ _ hm => ⟨(ml49_areas_le hs hm).1, (ml49_areas_le hs hm).2.1, (ml49_areas_le hs hm).2.2,
    ml49_cost_le hm, ml49_words hs⟩

end Bounds

/-! ## Computing the area rate -/

/-- `thPow` computes `a b^e`. -/
wram_def thPow (a, b, e) {
  t := a
  for i in 0 .. e {
    t := t * b
  }
  return t
}

/-- The spec of `thPow`. -/
def thPowSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ) where
  pre := fun (a, b, e) args => ⌜args = [a, b, e] ∧ 1 ≤ b ∧ a * b ^ e < 2 ^ w⌝
  post := fun (a, b, e) args t => ⌜args = [a, b, e] ∧ t = a * b ^ e⌝

theorem thPow_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some thPow) :
    Meets w p f ((thPowSpec w).withCost fun x _ => 20 * x.2.2 + 20) := by
  sep_enter ⟨a, b, e⟩ with hb hw
  sep_step
  sep_for (fun i (t : ℕ) => ⟨[a, b, e, t, i], i ≤ e ∧ t = a * b ^ i, (e - i) * 10 + 5, []⟩)
    with t
  · have hle : a * b ^ (i + 1) ≤ a * b ^ e :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb (by wr_omega))
    have hts : t * b = a * b ^ (i + 1) := by rw [hinv_1, pow_succ, Nat.mul_assoc]
    sep_step
  · sep_run

/-- `thRate` computes `ml49Qa s k`. -/
wram_def thRate (powP : ℕ) (s, k) {
  f := powP(2, 4, 4 * k)
  b := powP(f, s + s, k + 2)
  x := b + s + k + 2
  q := powP(1000, x, 8)
  return q
}

/-- The spec of `thRate`. -/
def thRateSpec (w : ℕ) : Spec (ℕ × ℕ) where
  pre := fun (s, k) args => ⌜args = [s, k] ∧ 1 ≤ s ∧ ml49Qa s k < 2 ^ w⌝
  post := fun (s, k) args r => ⌜args = [s, k] ∧ r = ml49Qa s k⌝

theorem thRate_meets {w : ℕ} {p : Program} {f powP : ℕ} (hp : p.procs[f]? = some (thRate powP))
    (hpow : Meets w p powP ((thPowSpec w).withCost fun x _ => 20 * x.2.2 + 20)) :
    Meets w p f ((thRateSpec w).withCost fun x _ => 120 * x.2 + 400) := by
  sep_enter ⟨s, k⟩ with hs hw
  have hx : 2 * 4 ^ (4 * k) * (s + s) ^ (k + 2) + s + k + 2 = ml49X s k := rfl
  have h1 : 1 ≤ ml49X s k := by unfold ml49X; wr_omega
  have hX8 : ml49X s k ≤ ml49Qa s k := by
    unfold ml49Qa
    have := pow_le8 h1 (j := 1) (by norm_num); rw [pow_one] at this; wr_omega
  have h1000 : 1000 ≤ ml49Qa s k := by
    unfold ml49Qa; have : 1 ≤ ml49X s k ^ 8 := Nat.one_le_pow _ _ h1
    wr_omega
  have hF : 2 * 4 ^ (4 * k) ≤ 2 * 4 ^ (4 * k) * (s + s) ^ (k + 2) :=
    Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by wr_omega))
  have hk4 : 4 * k < 4 ^ (4 * k) := Nat.lt_pow_self (by norm_num)
  have hss : s + s ≤ (s + s) ^ (k + 2) := by
    calc s + s = (s + s) ^ 1 := (pow_one _).symm
      _ ≤ (s + s) ^ (k + 2) := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
  have hss2 : (s + s) ^ (k + 2) ≤ 2 * 4 ^ (4 * k) * (s + s) ^ (k + 2) :=
    Nat.le_mul_of_pos_left _ (by positivity)
  have hr : 1000 * (2 * 4 ^ (4 * k) * (s + s) ^ (k + 2) + s + k + 2) ^ 8 = ml49Qa s k := rfl
  rw [← hx] at hX8
  sep_step from ((2, 4, 4 * k) : ℕ × ℕ × ℕ)
  sep_step from ((2 * 4 ^ (4 * k), s + s, k + 2) : ℕ × ℕ × ℕ)
  sep_step
  sep_step from ((1000, 2 * 4 ^ (4 * k) * (s + s) ^ (k + 2) + s + k + 2, 8) : ℕ × ℕ × ℕ)
  sep_run

end MinorDecomp
