module

public import MinorDecomp.Mso.Fits
public import MinorDecomp.Mso.RpnCompile
public import MinorDecomp.Mso.DtaCompile
public import MinorDecomp.Mso.ProgramAuto
import MinorDecomp.Wram.FastArithHook

/-!
# Tower arithmetic and memory-layout bounds for runtime `BagQuery`

This file proves the elementary-tower inequalities showing that for every width bound `k`, MSO₂
query `φ : Formula lv le 0 0 nV nE`, valid labelled graph `L`, and width-`k` tree decomposition `D`,
all scratch space and running time of the runtime compiler (`formulaToRpn` + `evalRpnWram`) and
tree-automaton evaluator (`buildTree` + `bagQueryExecAuto`) fit strictly inside
`bagQueryTheta (k, φ.encode) * bagQueryInputSize L D`, together with the contiguous separation-logic
split and merge lemmas used by `MinorDecomp/Mso/Runtime.lean`.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace MinorDecomp.Mso

/-! ## 1. Runtime layout parameters for the compile stage -/

/-- Work-stack capacity passed to `formulaToRpn` for query parameters `(nV, nE, bodyLen)`. -/
def runtimeRpnCap (nV nE bodyLen : ℕ) : ℕ :=
  nV + nE + 4 * bodyLen + 8

/-- Word capacity of the RPN buffer passed to `formulaToRpn`. -/
def runtimeMaxRpn (k nV nE bodyLen : ℕ) : ℕ :=
  4 * (2 * (nV + nE) + (240 * (k + 1) + 10) * bodyLen + 6)

/-- DTA evaluation stack capacity passed to `evalRpnWram`. -/
def runtimeMaxDepth (k nV nE bodyLen : ℕ) : ℕ :=
  nV + nE + k + 2 * bodyLen + 25

/-- Number of scratch words between `hp + 1` and `resAddr` during the DTA compilation stage. -/
def runtimeCompileHdr (k lv le nV nE bodyLen : ℕ) : ℕ :=
  5 * runtimeRpnCap nV nE bodyLen + 8 +
  runtimeMaxRpn k nV nE bodyLen +
  5 * runtimeMaxDepth k nV nE bodyLen +
  treeAlphabetSize k lv le + 2

/-- Tower height `h` used by `rpnOfQuery_wellTyped` for `φ`. -/
def runtimeQueryH {lv le nV nE : ℕ} (φ : Formula lv le 0 0 nV nE) : ℕ :=
  8 * φ.encodeBody.length + 3

/-- Maximum intermediate DTA state count `maxQ` from `rpnOfQuery_wellTyped`. -/
def runtimeMaxQ {lv le nV nE : ℕ} (k : ℕ) (φ : Formula lv le 0 0 nV nE) : ℕ :=
  tower2 (runtimeQueryH φ) (bagQueryBase k φ.encode)

/-- Maximum intermediate set-variable count `maxNv` from `rpnOfQuery_wellTyped`. -/
def runtimeMaxNv {lv le nV nE : ℕ} (φ : Formula lv le 0 0 nV nE) : ℕ :=
  nV + nE + φ.encodeBody.length + 6

/-- Arena capacity needed by `evalRpnWram` on `rpnOfQuery k φ`. -/
def runtimeArenaCap {lv le nV nE : ℕ} (k : ℕ) (φ : Formula lv le 0 0 nV nE) : ℕ :=
  (rpnOfQuery k φ).length *
    dtaMaxCell (treeAlphabetSize k lv le) (runtimeMaxQ k φ) (runtimeMaxNv φ)

/-- Total scratch words reserved for the DTA compilation stage (`[hp + 1, hp + 1 + runtimeCompileMem k φ)`). -/
def runtimeCompileMem {lv le nV nE : ℕ} (k : ℕ) (φ : Formula lv le 0 0 nV nE) : ℕ :=
  runtimeCompileHdr k lv le nV nE φ.encodeBody.length + 6 + runtimeArenaCap k φ

/-- Total Word-RAM step bound for `bagQueryCompileDta`. -/
def runtimeCompileCost {lv le nV nE : ℕ} (k : ℕ) (φ : Formula lv le 0 0 nV nE) : ℕ :=
  (40 * (k + 1) + 40) +
  formulaToRpnCost k φ +
  evalRpnCost (treeAlphabetSize k lv le) (runtimeMaxQ k φ) (runtimeMaxNv φ) (rpnOfQuery k φ).length +
  300

/-! ## 2. Elementary tower inequalities -/

theorem bagQueryBase_formula {lv le nV nE : ℕ} (k : ℕ) (φ : Formula lv le 0 0 nV nE) :
    bagQueryBase k φ.encode = 16 + k + (6 + φ.encodeBody.length) + lv + le + nV + nE := by
  simp only [bagQueryBase, Formula.encode, List.length_append, List.length_cons, List.length_nil]
  have hg0 : ([lv, le, 0, 0, nV, nE] ++ φ.encodeBody).getD 0 0 = lv := rfl
  have hg1 : ([lv, le, 0, 0, nV, nE] ++ φ.encodeBody).getD 1 0 = le := rfl
  have hg4 : ([lv, le, 0, 0, nV, nE] ++ φ.encodeBody).getD 4 0 = nV := rfl
  have hg5 : ([lv, le, 0, 0, nV, nE] ++ φ.encodeBody).getD 5 0 = nE := rfl
  rw [hg0, hg1, hg4, hg5]

theorem bagQueryBase_ge_22 {lv le nV nE : ℕ} (k : ℕ) (φ : Formula lv le 0 0 nV nE) :
    22 ≤ bagQueryBase k φ.encode := by
  rw [bagQueryBase_formula]; wr_omega

theorem runtimeQueryH_add_le_bagQueryHeight {lv le nV nE : ℕ} (φ : Formula lv le 0 0 nV nE) :
    runtimeQueryH φ + 10 ≤ bagQueryHeight φ.encode.length := by
  have hlen : φ.encode.length = 6 + φ.encodeBody.length := by simp [Formula.encode]; wr_omega
  unfold runtimeQueryH bagQueryHeight; wr_omega

theorem one_million_le_tower2_one {b : ℕ} (hb : 22 ≤ b) : 1000000 ≤ tower2 1 b := by
  calc (1000000 : ℕ) ≤ 2 ^ 22 := by decide
    _ ≤ 2 ^ b := Nat.pow_le_pow_right (by wr_omega) hb

theorem tower2_two_mul_le_succ {h b : ℕ} (hb : 2 ≤ b) :
    2 * tower2 h b ≤ tower2 (h + 1) b :=
  two_mul_le_two_pow (le_trans hb (le_tower2 h b))

theorem tower2_sq_le_succ {h b : ℕ} (hb : 4 ≤ b) :
    tower2 h b * tower2 h b ≤ tower2 (h + 1) b :=
  sq_le_two_pow (le_trans hb (le_tower2 h b))

theorem tower2_pow4_le_succ {h b : ℕ} (hb : 16 ≤ b) :
    (tower2 h b) ^ 4 ≤ tower2 (h + 1) b :=
  pow_four_le_two_pow (le_trans hb (le_tower2 h b))

theorem treeAlphabetSize_le_tower2_3 {lv le nV nE : ℕ} (k : ℕ) (φ : Formula lv le 0 0 nV nE) :
    treeAlphabetSize k lv le ≤ tower2 3 (bagQueryBase k φ.encode) := by
  wr_set b := bagQueryBase k φ.encode
  have hb_eq := bagQueryBase_formula k φ
  have hb22 : 22 ≤ b := bagQueryBase_ge_22 k φ
  have h3 : 3 ^ (k + 1) ≤ tower2 2 b :=
    le_trans (Nat.pow_le_pow_right (by wr_omega) (show k + 1 ≤ b by wr_omega))
      (three_pow_le_tower2_two (by wr_omega))
  have hb4 : b ^ 4 ≤ tower2 1 b := pow_four_le_two_pow (by wr_omega)
  have ht12 : tower2 1 b ≤ tower2 2 b := tower2_le_succ 1 b
  have hklv : (k + 1) * lv ≤ b ^ 4 := by
    calc (k + 1) * lv ≤ b * b := Nat.mul_le_mul (by wr_omega) (by wr_omega)
      _ ≤ b * b * (b * b) := Nat.le_mul_of_pos_right _ (by positivity)
      _ = b ^ 4 := by ring
  have hk2le : (k + 1) * (k + 1) * le ≤ b ^ 4 := by
    calc (k + 1) * (k + 1) * le ≤ b * b * b :=
          Nat.mul_le_mul (Nat.mul_le_mul (by wr_omega) (by wr_omega)) (by wr_omega)
      _ ≤ b * b * b * b := Nat.le_mul_of_pos_right _ (by wr_omega)
      _ = b ^ 4 := by ring
  have h1t : 1 ≤ tower2 2 b := le_trans (by wr_omega) (le_tower2 2 b)
  have hsig : treeAlphabetSize k lv le ≤ 4 * tower2 2 b := by
    unfold treeAlphabetSize; wr_omega
  have h4le : 4 * tower2 2 b ≤ (tower2 2 b) ^ 4 := by
    have hT : 22 ≤ tower2 2 b := le_trans hb22 (le_tower2 2 b)
    calc 4 * tower2 2 b ≤ tower2 2 b * tower2 2 b := Nat.mul_le_mul_right _ (by wr_omega)
      _ ≤ (tower2 2 b * tower2 2 b) * (tower2 2 b * tower2 2 b) :=
          Nat.le_mul_of_pos_right _ (by positivity)
      _ = (tower2 2 b) ^ 4 := by ring
  exact le_trans hsig (le_trans h4le (tower2_pow4_le_succ (by wr_omega)))

theorem treeAlphabetSize_le_maxQ {lv le nV nE : ℕ} (k : ℕ) (φ : Formula lv le 0 0 nV nE) :
    treeAlphabetSize k lv le ≤ runtimeMaxQ k φ :=
  le_trans (treeAlphabetSize_le_tower2_3 k φ)
    (tower2_mono_left (by unfold runtimeQueryH; wr_omega))

theorem two_pow_maxNv_le_maxQ {lv le nV nE : ℕ} (k : ℕ) (φ : Formula lv le 0 0 nV nE) :
    2 ^ runtimeMaxNv φ ≤ runtimeMaxQ k φ := by
  have hb_eq := bagQueryBase_formula k φ
  have h1 : 2 ^ runtimeMaxNv φ ≤ tower2 1 (bagQueryBase k φ.encode) := by
    change 2 ^ runtimeMaxNv φ ≤ 2 ^ bagQueryBase k φ.encode
    exact Nat.pow_le_pow_right (by wr_omega) (by unfold runtimeMaxNv; wr_omega)
  exact le_trans h1 (tower2_mono_left (by unfold runtimeQueryH; wr_omega))

theorem runtimeMaxRpn_le_tower2_2 {lv le nV nE : ℕ} (k : ℕ) (φ : Formula lv le 0 0 nV nE) :
    runtimeMaxRpn k nV nE φ.encodeBody.length ≤ tower2 2 (bagQueryBase k φ.encode) := by
  wr_set b := bagQueryBase k φ.encode
  have hb_eq := bagQueryBase_formula k φ
  have hb22 : 22 ≤ b := bagQueryBase_ge_22 k φ
  have h1 : runtimeMaxRpn k nV nE φ.encodeBody.length ≤ 1100 * (b * b) := by
    unfold runtimeMaxRpn
    have hm1 : (240 * (k + 1) + 10) * φ.encodeBody.length ≤ (250 * b) * b :=
      Nat.mul_le_mul (by wr_omega) (by wr_omega)
    have hbb : b ≤ b * b := Nat.le_mul_self b
    wr_nlinarith
  have h2 : 1100 ≤ tower2 1 b := le_trans (by wr_omega) (one_million_le_tower2_one hb22)
  have h3 : b * b ≤ tower2 1 b := sq_le_two_pow (by wr_omega)
  calc runtimeMaxRpn k nV nE φ.encodeBody.length ≤ 1100 * (b * b) := h1
    _ ≤ tower2 1 b * tower2 1 b := Nat.mul_le_mul h2 h3
    _ ≤ tower2 2 b := tower2_sq_le_succ (by wr_omega)

theorem rpnOfQuery_len_le_maxQ {lv le nV nE : ℕ} (k : ℕ) (φ : Formula lv le 0 0 nV nE) :
    (rpnOfQuery k φ).length ≤ runtimeMaxQ k φ := by
  have h1 : 4 * (rpnOfQuery k φ).length ≤ runtimeMaxRpn k nV nE φ.encodeBody.length := by
    have := length_rpnOfQuery_le k φ; unfold runtimeMaxRpn; wr_omega
  have h2 := runtimeMaxRpn_le_tower2_2 k φ
  have h3 : tower2 2 (bagQueryBase k φ.encode) ≤ runtimeMaxQ k φ :=
    tower2_mono_left (by unfold runtimeQueryH; wr_omega)
  wr_omega

theorem dtaMaxCell_le_tower2_h2 {lv le nV nE : ℕ} (k : ℕ) (φ : Formula lv le 0 0 nV nE) :
    dtaMaxCell (treeAlphabetSize k lv le) (runtimeMaxQ k φ) (runtimeMaxNv φ) ≤
      tower2 (runtimeQueryH φ + 2) (bagQueryBase k φ.encode) := by
  wr_set b := bagQueryBase k φ.encode
  wr_set h := runtimeQueryH φ
  wr_set M := runtimeMaxQ k φ
  have hb22 : 22 ≤ b := bagQueryBase_ge_22 k φ
  have hsig : treeAlphabetSize k lv le ≤ M := treeAlphabetSize_le_maxQ k φ
  have h2nv : 2 ^ runtimeMaxNv φ ≤ M := two_pow_maxNv_le_maxQ k φ
  have hprod : treeAlphabetSize k lv le * (2 ^ runtimeMaxNv φ * M * M) ≤ M ^ 4 := by
    calc treeAlphabetSize k lv le * (2 ^ runtimeMaxNv φ * M * M)
        ≤ M * (M * M * M) := Nat.mul_le_mul hsig (Nat.mul_le_mul_right M (Nat.mul_le_mul_right M h2nv))
      _ = M ^ 4 := by ring
  have hM4 : M ^ 4 ≤ tower2 (h + 1) b := tower2_pow4_le_succ (by wr_omega)
  have hM1 : M ≤ tower2 (h + 1) b := tower2_le_succ h b
  have hsum : dtaMaxCell (treeAlphabetSize k lv le) M (runtimeMaxNv φ) ≤ 2 * tower2 (h + 1) b := by
    unfold dtaMaxCell; wr_omega
  exact le_trans hsum (tower2_two_mul_le_succ (by wr_omega))

theorem runtimeArenaCap_le_tower2_h3 {lv le nV nE : ℕ} (k : ℕ) (φ : Formula lv le 0 0 nV nE) :
    runtimeArenaCap k φ ≤ tower2 (runtimeQueryH φ + 3) (bagQueryBase k φ.encode) := by
  wr_set b := bagQueryBase k φ.encode
  wr_set h := runtimeQueryH φ
  have hb22 : 22 ≤ b := bagQueryBase_ge_22 k φ
  have hlen : (rpnOfQuery k φ).length ≤ tower2 (h + 2) b :=
    le_trans (rpnOfQuery_len_le_maxQ k φ) (tower2_mono_left (by wr_omega))
  have hcell := dtaMaxCell_le_tower2_h2 k φ
  exact le_trans (Nat.mul_le_mul hlen hcell) (tower2_sq_le_succ (by wr_omega))

theorem runtimeCompileMem_le_tower2_h4 {lv le nV nE : ℕ} (k : ℕ) (φ : Formula lv le 0 0 nV nE) :
    runtimeCompileMem k φ ≤ tower2 (runtimeQueryH φ + 4) (bagQueryBase k φ.encode) := by
  wr_set b := bagQueryBase k φ.encode
  wr_set h := runtimeQueryH φ
  have hb_eq := bagQueryBase_formula k φ
  have hb22 : 22 ≤ b := bagQueryBase_ge_22 k φ
  have hcap : 5 * runtimeRpnCap nV nE φ.encodeBody.length ≤ 30 * b := by
    unfold runtimeRpnCap; wr_omega
  have hdep : 5 * runtimeMaxDepth k nV nE φ.encodeBody.length ≤ 30 * b := by
    unfold runtimeMaxDepth; wr_omega
  have hrpn : runtimeMaxRpn k nV nE φ.encodeBody.length ≤ tower2 2 b :=
    runtimeMaxRpn_le_tower2_2 k φ
  have hsig : treeAlphabetSize k lv le ≤ tower2 3 b :=
    treeAlphabetSize_le_tower2_3 k φ
  have ht23 : tower2 2 b ≤ tower2 3 b := tower2_le_succ 2 b
  have hb_t3 : b ≤ tower2 3 b := le_tower2 3 b
  have h1m : 1000000 ≤ tower2 3 b :=
    le_trans (one_million_le_tower2_one hb22) (tower2_mono_left (by wr_omega))
  have hhdr : runtimeCompileHdr k lv le nV nE φ.encodeBody.length + 6 ≤ tower2 (h + 3) b := by
    have h30b : 30 * b ≤ 30 * tower2 3 b := Nat.mul_le_mul_left 30 hb_t3
    have h1 : runtimeCompileHdr k lv le nV nE φ.encodeBody.length + 6 ≤ 70 * tower2 3 b := by
      unfold runtimeCompileHdr; wr_omega
    have h2 : 70 * tower2 3 b ≤ tower2 3 b * tower2 3 b := Nat.mul_le_mul_right _ (by wr_omega)
    have h3 : tower2 3 b * tower2 3 b ≤ tower2 4 b := tower2_sq_le_succ (by wr_omega)
    exact le_trans h1 (le_trans h2 (le_trans h3 (tower2_mono_left (by dsimp only [h]; unfold runtimeQueryH; wr_omega))))
  have harena : runtimeArenaCap k φ ≤ tower2 (h + 3) b := runtimeArenaCap_le_tower2_h3 k φ
  have hsum : runtimeCompileMem k φ ≤ 2 * tower2 (h + 3) b := by
    unfold runtimeCompileMem; wr_omega
  exact le_trans hsum (tower2_two_mul_le_succ (by wr_omega))

theorem formulaToRpnCost_le_tower2_2 {lv le nV nE : ℕ} (k : ℕ) (φ : Formula lv le 0 0 nV nE) :
    formulaToRpnCost k φ ≤ tower2 2 (bagQueryBase k φ.encode) := by
  wr_set b := bagQueryBase k φ.encode
  have hb_eq := bagQueryBase_formula k φ
  have hb22 : 22 ≤ b := bagQueryBase_ge_22 k φ
  have h1 : formulaToRpnCost k φ ≤ 25000 * (b * b) := by
    unfold formulaToRpnCost bodyStepCost
    have hm : (10000 * (k + 1) + 500) * φ.encodeBody.length ≤ (11000 * b) * b :=
      Nat.mul_le_mul (by wr_omega) (by wr_omega)
    have hbb : b ≤ b * b := Nat.le_mul_self b
    wr_nlinarith
  have h2 : 25000 ≤ tower2 1 b := le_trans (by wr_omega) (one_million_le_tower2_one hb22)
  have h3 : b * b ≤ tower2 1 b := sq_le_two_pow (by wr_omega)
  exact le_trans h1 (le_trans (Nat.mul_le_mul h2 h3) (tower2_sq_le_succ (by wr_omega)))

theorem evalStepCost_le_tower2_h3 {lv le nV nE : ℕ} (k : ℕ) (φ : Formula lv le 0 0 nV nE) :
    evalStepCost (treeAlphabetSize k lv le) (runtimeMaxQ k φ) (runtimeMaxNv φ) ≤
      tower2 (runtimeQueryH φ + 3) (bagQueryBase k φ.encode) := by
  wr_set b := bagQueryBase k φ.encode
  wr_set h := runtimeQueryH φ
  wr_set M := runtimeMaxQ k φ
  have hb_eq := bagQueryBase_formula k φ
  have hb22 : 22 ≤ b := bagQueryBase_ge_22 k φ
  have h1m : 1000000 ≤ M :=
    le_trans (one_million_le_tower2_one hb22) (tower2_mono_left (by unfold runtimeQueryH; wr_omega))
  have hsig : treeAlphabetSize k lv le ≤ M := treeAlphabetSize_le_maxQ k φ
  have h2nv : 2 ^ runtimeMaxNv φ ≤ M := two_pow_maxNv_le_maxQ k φ
  have hnv : runtimeMaxNv φ ≤ M := le_trans (by unfold runtimeMaxNv; wr_omega) (le_tower2 h b)
  have hM4 : M ^ 4 ≤ tower2 (h + 1) b := tower2_pow4_le_succ (by wr_omega)
  have hc1 : 150 * (M * M) + 320 ≤ M ^ 4 := by
    have : 150 * (M * M) + 320 ≤ M * (M * M) + M * (M * M) := by wr_nlinarith
    have : M * (M * M) + M * (M * M) ≤ M ^ 4 := by wr_nlinarith
    wr_omega
  have hc2 : treeAlphabetSize k lv le * (2 ^ runtimeMaxNv φ * M * M) ≤ M ^ 4 := by
    calc treeAlphabetSize k lv le * (2 ^ runtimeMaxNv φ * M * M)
        ≤ M * (M * M * M) := Nat.mul_le_mul hsig (Nat.mul_le_mul_right M (Nat.mul_le_mul_right M h2nv))
      _ = M ^ 4 := by ring
  have hterm1 : (150 * (M * M) + 320) * (treeAlphabetSize k lv le * (2 ^ runtimeMaxNv φ * M * M)) ≤
      tower2 (h + 2) b :=
    le_trans (Nat.mul_le_mul (le_trans hc1 hM4) (le_trans hc2 hM4)) (tower2_sq_le_succ (by wr_omega))
  have hterm2 : (70 * M + 200) * M + 260 * treeAlphabetSize k lv le + 60 * runtimeMaxNv φ + 800 ≤
      tower2 (h + 2) b := by
    have : (70 * M + 200) * M + 260 * treeAlphabetSize k lv le + 60 * runtimeMaxNv φ + 800 ≤ M ^ 4 := by
      have : M * M * M * M = M ^ 4 := by ring
      wr_nlinarith
    exact le_trans this (le_trans hM4 (tower2_le_succ (h + 1) b))
  have hsum : evalStepCost (treeAlphabetSize k lv le) M (runtimeMaxNv φ) ≤ 2 * tower2 (h + 2) b := by
    unfold evalStepCost; wr_omega
  exact le_trans hsum (tower2_two_mul_le_succ (by wr_omega))

theorem runtimeCompileCost_le_tower2_h6 {lv le nV nE : ℕ} (k : ℕ) (φ : Formula lv le 0 0 nV nE) :
    runtimeCompileCost k φ ≤ tower2 (runtimeQueryH φ + 6) (bagQueryBase k φ.encode) := by
  wr_set b := bagQueryBase k φ.encode
  wr_set h := runtimeQueryH φ
  have hb_eq := bagQueryBase_formula k φ
  have hb22 : 22 ≤ b := bagQueryBase_ge_22 k φ
  have hstep : evalStepCost (treeAlphabetSize k lv le) (runtimeMaxQ k φ) (runtimeMaxNv φ) ≤
      tower2 (h + 3) b := evalStepCost_le_tower2_h3 k φ
  have h1m3 : 1000000 ≤ tower2 (h + 3) b :=
    le_trans (one_million_le_tower2_one hb22) (tower2_mono_left (by wr_omega))
  have hlen : (rpnOfQuery k φ).length ≤ tower2 (h + 4) b :=
    le_trans (rpnOfQuery_len_le_maxQ k φ) (tower2_mono_left (by wr_omega))
  have hstep1 : evalStepCost (treeAlphabetSize k lv le) (runtimeMaxQ k φ) (runtimeMaxNv φ) + 150 ≤
      tower2 (h + 4) b :=
    le_trans (by wr_omega : _ ≤ 2 * tower2 (h + 3) b) (tower2_two_mul_le_succ (by wr_omega))
  have heval : evalRpnCost (treeAlphabetSize k lv le) (runtimeMaxQ k φ) (runtimeMaxNv φ) (rpnOfQuery k φ).length ≤
      tower2 (h + 5) b + 250 := by
    unfold evalRpnCost
    have hmul : (evalStepCost (treeAlphabetSize k lv le) (runtimeMaxQ k φ) (runtimeMaxNv φ) + 150) *
        (rpnOfQuery k φ).length ≤ tower2 (h + 5) b :=
      le_trans (Nat.mul_le_mul hstep1 hlen) (tower2_sq_le_succ (by wr_omega))
    wr_omega
  have hrpn : formulaToRpnCost k φ ≤ tower2 (h + 5) b :=
    le_trans (formulaToRpnCost_le_tower2_2 k φ) (tower2_mono_left (by dsimp only [h]; unfold runtimeQueryH; wr_omega))
  have hk40 : 40 * (k + 1) + 40 ≤ tower2 (h + 5) b := by
    have : 40 * (k + 1) + 40 ≤ 40 * b + 40 := by wr_omega
    have h2 : 40 * b + 40 ≤ 2 * tower2 (h + 4) b := by
      have h1m4 : 1000000 ≤ tower2 (h + 4) b :=
        le_trans (one_million_le_tower2_one hb22) (tower2_mono_left (by wr_omega))
      have h40b : 40 * b ≤ tower2 (h + 3) b * tower2 (h + 3) b :=
        Nat.mul_le_mul (by wr_omega) (le_tower2 (h + 3) b)
      have h40_t4 : 40 * b ≤ tower2 (h + 4) b := le_trans h40b (tower2_sq_le_succ (by wr_omega))
      wr_omega
    exact le_trans this (le_trans h2 (tower2_two_mul_le_succ (by wr_omega)))
  have hsum : runtimeCompileCost k φ ≤ 4 * tower2 (h + 5) b := by
    unfold runtimeCompileCost
    have h1m5 : 1000000 ≤ tower2 (h + 5) b :=
      le_trans (one_million_le_tower2_one hb22) (tower2_mono_left (by wr_omega))
    wr_omega
  have h4le : 4 * tower2 (h + 5) b ≤ tower2 (h + 5) b * tower2 (h + 5) b := by
    have : 4 ≤ tower2 (h + 5) b := le_trans (by wr_omega) (le_tower2 (h + 5) b)
    exact Nat.mul_le_mul_right _ this
  exact le_trans hsum (le_trans h4le (tower2_sq_le_succ (by wr_omega)))

/-! ## 3. Full budget bounds for `bagQueryRuntime` -/

theorem queryDTA_numStates_le_runtimeMaxQ {lv le nV nE : ℕ} (k : ℕ) (φ : Formula lv le 0 0 nV nE) :
    (queryDTA k φ).numStates ≤ runtimeMaxQ k φ :=
  (rpnOfQuery_wellTyped k φ).numStates_le

theorem runtime_space_fit {lv le nV nE : ℕ} (k : ℕ) (φ : Formula lv le 0 0 nV nE)
    (L : LabelledGraph) (D : TreeDecomp) {nT : ℕ}
    (hnT : nT < 2 * D.k + L.graph.n + L.graph.m) :
    runtimeCompileMem k φ +
      buildTreeMem k L.graph.n L.graph.m D.k +
      (nT + 1) * (queryDTA k φ).numStates + nT + nT +
      (nV + nE + 10) * bagQueryInputSize L D ≤
      bagQueryTheta (k, φ.encode) * bagQueryInputSize L D := by
  wr_set b := bagQueryBase k φ.encode
  wr_set h := runtimeQueryH φ
  wr_set S := bagQueryInputSize L D
  wr_set Q := (queryDTA k φ).numStates
  have hb_eq := bagQueryBase_formula k φ
  have hb22 : 22 ≤ b := bagQueryBase_ge_22 k φ
  have hS : 1 ≤ S := bagQueryInputSize_pos L D
  have hQ_le : Q ≤ tower2 h b := queryDTA_numStates_le_runtimeMaxQ k φ
  have hcm := runtimeCompileMem_le_tower2_h4 k φ
  have hcmS : runtimeCompileMem k φ ≤ tower2 (h + 4) b * S :=
    le_trans hcm (Nat.le_mul_of_pos_right _ hS)
  have hbt : buildTreeMem k L.graph.n L.graph.m D.k ≤ (45 + 2 * k) * S :=
    buildTreeMem_le_space φ k L D
  have hnT_le : nT + 1 ≤ 2 * S := by unfold S bagQueryInputSize decompSize; wr_omega
  have hdp : (nT + 1) * Q + nT + nT ≤ (2 * Q + 4) * S := by
    have h1 : (nT + 1) * Q ≤ (2 * S) * Q := Nat.mul_le_mul_right Q hnT_le
    have h2 : (2 * S) * Q = 2 * Q * S := by ring
    have h3 : (2 * Q + 4) * S = 2 * Q * S + 4 * S := by ring
    wr_omega
  have hcoeff : tower2 (h + 4) b + (45 + 2 * k) + (2 * Q + 4) + (nV + nE + 10) ≤
      bagQueryTheta (k, φ.encode) := by
    have h1m : 1000000 ≤ tower2 (h + 4) b :=
      le_trans (one_million_le_tower2_one hb22) (tower2_mono_left (by wr_omega))
    have hb4 : b ≤ tower2 (h + 4) b := le_tower2 (h + 4) b
    have hQ4 : Q ≤ tower2 (h + 4) b := le_trans hQ_le (tower2_mono_left (by wr_omega))
    have hsum : tower2 (h + 4) b + (45 + 2 * k) + (2 * Q + 4) + (nV + nE + 10) ≤
        6 * tower2 (h + 4) b := by wr_omega
    have h6 : 6 * tower2 (h + 4) b ≤ tower2 (h + 4) b * tower2 (h + 4) b :=
      Nat.mul_le_mul_right _ (by wr_omega)
    have h5 : tower2 (h + 4) b * tower2 (h + 4) b ≤ tower2 (h + 5) b :=
      tower2_sq_le_succ (by wr_omega)
    have hth : tower2 (h + 5) b ≤ bagQueryTheta (k, φ.encode) := by
      unfold bagQueryTheta
      dsimp only
      exact tower2_mono_left (by have := runtimeQueryH_add_le_bagQueryHeight φ; wr_omega)
    exact le_trans hsum (le_trans h6 (le_trans h5 hth))
  have hmul : (tower2 (h + 4) b + (45 + 2 * k) + (2 * Q + 4) + (nV + nE + 10)) * S ≤
      bagQueryTheta (k, φ.encode) * S := Nat.mul_le_mul_right S hcoeff
  have hexp : (tower2 (h + 4) b + (45 + 2 * k) + (2 * Q + 4) + (nV + nE + 10)) * S =
      tower2 (h + 4) b * S + (45 + 2 * k) * S + (2 * Q + 4) * S + (nV + nE + 10) * S := by ring
  wr_omega

theorem runtime_time_fit {lv le nV nE : ℕ} (k : ℕ) (φ : Formula lv le 0 0 nV nE)
    (L : LabelledGraph) (D : TreeDecomp) {nT : ℕ}
    (hnT : nT < 2 * D.k + L.graph.n + L.graph.m) :
    runtimeCompileCost k φ +
      (40 * (k + 1) + 40) +
      buildTreeCost k L D +
      bagQueryExecAutoCost φ k nT L.graph.n L.graph.m +
      500 ≤
      bagQueryTheta (k, φ.encode) * bagQueryInputSize L D := by
  wr_set b := bagQueryBase k φ.encode
  wr_set h := runtimeQueryH φ
  wr_set S := bagQueryInputSize L D
  wr_set Q := (queryDTA k φ).numStates
  wr_set total := 2 ^ (nV + nE) * Q * Q
  have hb_eq := bagQueryBase_formula k φ
  have hb22 : 22 ≤ b := bagQueryBase_ge_22 k φ
  have hS : 1 ≤ S := bagQueryInputSize_pos L D
  have hQ_le : Q ≤ tower2 h b := queryDTA_numStates_le_runtimeMaxQ k φ
  have h2nv_le : 2 ^ (nV + nE) ≤ tower2 h b :=
    le_trans (Nat.pow_le_pow_right (by wr_omega) (by unfold runtimeMaxNv; wr_omega))
      (two_pow_maxNv_le_maxQ k φ)
  have htot_le : total ≤ tower2 (h + 1) b := by
    have h1 : total ≤ (tower2 h b) ^ 4 := by
      calc total = 2 ^ (nV + nE) * Q * Q := rfl
        _ ≤ tower2 h b * tower2 h b * tower2 h b :=
            Nat.mul_le_mul (Nat.mul_le_mul h2nv_le hQ_le) hQ_le
        _ ≤ tower2 h b * tower2 h b * tower2 h b * tower2 h b :=
            Nat.le_mul_of_pos_right _ (tower2_pos h (by wr_omega))
        _ = (tower2 h b) ^ 4 := by ring
    exact le_trans h1 (tower2_pow4_le_succ (by wr_omega))
  have hcomp := runtimeCompileCost_le_tower2_h6 k φ
  have hcompS : runtimeCompileCost k φ ≤ tower2 (h + 6) b * S :=
    le_trans hcomp (Nat.le_mul_of_pos_right _ hS)
  have hrun_le : buildTreeCost k L D + bagQueryExecAutoCost φ k nT L.graph.n L.graph.m ≤
      bagQueryConst φ k * S := by
    have h1 := bagQuery_cost_le φ k L D hnT
    dsimp only at h1
    rw [← queryDTA_numStates k φ] at h1
    dsimp only [S, bagQueryExecAutoCost]
    wr_omega
  have hconst_le : bagQueryConst φ k ≤ tower2 (h + 6) b := by
    unfold bagQueryConst
    rw [← queryDTA_numStates k φ]
    have hsig : treeAlphabetSize k lv le ≤ tower2 (h + 1) b :=
      le_trans (treeAlphabetSize_le_maxQ k φ) (tower2_le_succ h b)
    have hst : treeAlphabetSize k lv le * total ≤ tower2 (h + 2) b :=
      le_trans (Nat.mul_le_mul hsig htot_le) (tower2_sq_le_succ (by wr_omega))
    have h1m : 1000000 ≤ tower2 (h + 2) b :=
      le_trans (one_million_le_tower2_one hb22) (tower2_mono_left (by wr_omega))
    have hb2 : b ≤ tower2 (h + 2) b := le_tower2 (h + 2) b
    have hQ2 : Q ≤ tower2 (h + 2) b := le_trans hQ_le (tower2_mono_left (by wr_omega))
    have htot2 : total ≤ tower2 (h + 2) b := le_trans htot_le (tower2_le_succ (h + 1) b)
    have hsum : (400 * k + 5000) + 10 * (treeAlphabetSize k lv le * total + Q) +
        500 * total + 70 * Q + 110 * (nV + nE) + 2000 ≤ 1200 * tower2 (h + 2) b := by wr_omega
    have h1200 : 1200 * tower2 (h + 2) b ≤ tower2 (h + 2) b * tower2 (h + 2) b :=
      Nat.mul_le_mul_right _ (by wr_omega)
    exact le_trans hsum (le_trans h1200 (le_trans (tower2_sq_le_succ (by wr_omega))
      (tower2_mono_left (by wr_omega))))
  have hpow3 : 40 * (k + 1) + 40 + 500 ≤ tower2 (h + 6) b * S := by
    have h1m : 1000000 ≤ tower2 (h + 5) b :=
      le_trans (one_million_le_tower2_one hb22) (tower2_mono_left (by wr_omega))
    have hb5 : b ≤ tower2 (h + 5) b := le_tower2 (h + 5) b
    have h1 : 40 * (k + 1) + 40 + 500 ≤ 45 * b + 600 := by wr_omega
    have h2 : 45 * b + 600 ≤ tower2 (h + 5) b * tower2 (h + 5) b := by
      have : 45 * b + 600 ≤ 1000 * tower2 (h + 5) b := by wr_omega
      exact le_trans this (Nat.mul_le_mul_right _ (by wr_omega))
    exact le_trans h1 (le_trans h2 (le_trans (tower2_sq_le_succ (by wr_omega))
      (Nat.le_mul_of_pos_right _ hS)))
  have hth : 3 * tower2 (h + 6) b ≤ bagQueryTheta (k, φ.encode) := by
    have h3 : 3 * tower2 (h + 6) b ≤ tower2 (h + 6) b * tower2 (h + 6) b :=
      Nat.mul_le_mul_right _ (le_trans (by wr_omega) (le_tower2 (h + 6) b))
    have h7 : tower2 (h + 7) b ≤ bagQueryTheta (k, φ.encode) := by
      unfold bagQueryTheta
      dsimp only
      exact tower2_mono_left (by have := runtimeQueryH_add_le_bagQueryHeight φ; wr_omega)
    exact le_trans h3 (le_trans (tower2_sq_le_succ (by wr_omega)) h7)
  have hrunS : bagQueryConst φ k * S ≤ tower2 (h + 6) b * S := Nat.mul_le_mul_right S hconst_le
  have h3S : 3 * tower2 (h + 6) b * S ≤ bagQueryTheta (k, φ.encode) * S :=
    Nat.mul_le_mul_right S hth
  have h3eq : 3 * tower2 (h + 6) b * S = tower2 (h + 6) b * S + tower2 (h + 6) b * S + tower2 (h + 6) b * S := by ring
  wr_omega

theorem bagQueryTheta_ge_million {lv le nV nE : ℕ} (k : ℕ) (φ : Formula lv le 0 0 nV nE) :
    1000000 ≤ bagQueryTheta (k, φ.encode) := by
  unfold bagQueryTheta
  exact le_trans (one_million_le_tower2_one (bagQueryBase_ge_22 k φ))
    (tower2_mono_left (by unfold bagQueryHeight; wr_omega))

/-! ## 4. Separation-logic split and merge helpers -/

theorem split_compile_free (base cap maxRpn maxDepth σ arenaCap : ℕ) :
    Assn.free base (5 * cap + 8 + maxRpn + 5 * maxDepth + σ + 2 + 6 + arenaCap) ≤
      Assn.free base (5 * cap) *
      Assn.free (base + 5 * cap) 8 *
      Assn.free (base + 5 * cap + 8) maxRpn *
      Assn.free (base + 5 * cap + 8 + maxRpn) (5 * maxDepth) *
      Assn.free (base + 5 * cap + 8 + maxRpn + 5 * maxDepth) σ *
      Assn.free (base + 5 * cap + 8 + maxRpn + 5 * maxDepth + σ) 2 *
      Assn.free (base + 5 * cap + 8 + maxRpn + 5 * maxDepth + σ + 2) 6 *
      Assn.free (base + 5 * cap + 8 + maxRpn + 5 * maxDepth + σ + 2 + 6) arenaCap *
      Assn.gc := by
  rw [Assn.free_add', Assn.free_add', Assn.free_add', Assn.free_add',
      Assn.free_add', Assn.free_add', Assn.free_add']
  simp only [Nat.add_assoc]
  exact Assn.le_mul_gc _

theorem merge_compile_hdr_blocks (base cap maxRpn maxDepth σ : ℕ)
    {rpnW : List ℕ} (hrpn : rpnW.length ≤ maxRpn) :
    Assn.block base (5 * cap) *
    Assn.block (base + 5 * cap) 8 *
    Assn.list (base + 5 * cap + 8) rpnW *
    Assn.free (base + 5 * cap + 8 + rpnW.length) (maxRpn - rpnW.length) *
    Assn.block (base + 5 * cap + 8 + maxRpn) (5 * maxDepth) *
    Assn.block (base + 5 * cap + 8 + maxRpn + 5 * maxDepth) σ *
    Assn.block (base + 5 * cap + 8 + maxRpn + 5 * maxDepth + σ) 2 ≤
      Assn.block base (5 * cap + 8 + maxRpn + 5 * maxDepth + σ + 2) * Assn.gc := by
  have hrpn_blk : Assn.list (base + 5 * cap + 8) rpnW *
      Assn.free (base + 5 * cap + 8 + rpnW.length) (maxRpn - rpnW.length) ≤
      Assn.block (base + 5 * cap + 8) maxRpn := by
    calc Assn.list (base + 5 * cap + 8) rpnW *
          Assn.free (base + 5 * cap + 8 + rpnW.length) (maxRpn - rpnW.length)
        ≤ Assn.block (base + 5 * cap + 8) rpnW.length *
          Assn.block (base + 5 * cap + 8 + rpnW.length) (maxRpn - rpnW.length) :=
            Assn.mul_le_mul_of_le (Assn.list_le_block rfl) (Assn.free_le_block _ _)
      _ = Assn.block (base + 5 * cap + 8) (rpnW.length + (maxRpn - rpnW.length)) :=
            (Assn.block_add _ _ _).symm
      _ = Assn.block (base + 5 * cap + 8) maxRpn := by congr 1; wr_omega
  have hb : ∀ a n m a', a' = a + n → Assn.block a n * Assn.block a' m = Assn.block a (n + m) := by
    intro a n m a' h; subst h; exact (Assn.block_add a n m).symm
  calc Assn.block base (5 * cap) *
        Assn.block (base + 5 * cap) 8 *
        Assn.list (base + 5 * cap + 8) rpnW *
        Assn.free (base + 5 * cap + 8 + rpnW.length) (maxRpn - rpnW.length) *
        Assn.block (base + 5 * cap + 8 + maxRpn) (5 * maxDepth) *
        Assn.block (base + 5 * cap + 8 + maxRpn + 5 * maxDepth) σ *
        Assn.block (base + 5 * cap + 8 + maxRpn + 5 * maxDepth + σ) 2
      = Assn.block base (5 * cap) *
        Assn.block (base + 5 * cap) 8 *
        (Assn.list (base + 5 * cap + 8) rpnW *
          Assn.free (base + 5 * cap + 8 + rpnW.length) (maxRpn - rpnW.length)) *
        Assn.block (base + 5 * cap + 8 + maxRpn) (5 * maxDepth) *
        Assn.block (base + 5 * cap + 8 + maxRpn + 5 * maxDepth) σ *
        Assn.block (base + 5 * cap + 8 + maxRpn + 5 * maxDepth + σ) 2 := by ac_rfl
    _ ≤ Assn.block base (5 * cap) *
        Assn.block (base + 5 * cap) 8 *
        Assn.block (base + 5 * cap + 8) maxRpn *
        Assn.block (base + 5 * cap + 8 + maxRpn) (5 * maxDepth) *
        Assn.block (base + 5 * cap + 8 + maxRpn + 5 * maxDepth) σ *
        Assn.block (base + 5 * cap + 8 + maxRpn + 5 * maxDepth + σ) 2 := by
        gcongr
    _ = Assn.block base (5 * cap + 8 + maxRpn + 5 * maxDepth + σ + 2) := by
        rw [hb _ _ _ _ rfl, hb _ _ _ _ (by wr_omega), hb _ _ _ _ (by wr_omega),
            hb _ _ _ _ (by wr_omega), hb _ _ _ _ (by wr_omega)]
    _ ≤ _ := Assn.le_mul_gc _

theorem split_runtime_init_free (hp compileMem budget r : ℕ)
    (hcm : 1 + compileMem ≤ budget) :
    Assn.free hp (budget + r) ≤
      (hp ↦ 0) *
      Assn.free (hp + 1) compileMem *
      Assn.free (hp + 1 + compileMem) (budget - 1 - compileMem + r) *
      Assn.gc := by
  have h1 : budget + r = 1 + (compileMem + (budget - 1 - compileMem + r)) := by wr_omega
  rw [h1, Assn.free_add', Assn.free_add']
  have hpt : Assn.free hp 1 = (hp ↦ 0) := by simp [Assn.free, Assn.list]
  rw [hpt]
  exact (Assn.le_mul_gc _).trans (le_of_eq (by ac_rfl))

theorem merge_runtime_all_blocks (hp hdrSize tblPtr deltaLen Q deadAfter bump btMem dpLen nT : ℕ)
    {resL : List ℕ} (hres : resL.length = 6)
    (htbl_ge : hp + 1 + hdrSize + 6 ≤ tblPtr)
    (htbl_end : tblPtr + (deltaLen + Q) + deadAfter = hp + 1 + hdrSize + 6 + bump) :
    let endArena := hp + 1 + hdrSize + 6 + bump
    let endPtr := endArena + btMem + dpLen + nT + nT
    Assn.block (hp + 1) hdrSize *
    Assn.list (hp + 1 + hdrSize) resL *
    Assn.block (hp + 1 + hdrSize + 6) (tblPtr - (hp + 1 + hdrSize + 6)) *
    Assn.block tblPtr (deltaLen + Q) *
    Assn.block (tblPtr + deltaLen + Q) deadAfter *
    Assn.block endArena btMem *
    Assn.block (endArena + btMem) dpLen *
    Assn.block (endArena + btMem + dpLen) nT *
    Assn.block (endArena + btMem + dpLen + nT) nT ≤
      Assn.block (hp + 1) (endPtr - (hp + 1)) * Assn.gc := by
  dsimp only
  have hb : ∀ a n m a', a' = a + n → Assn.block a n * Assn.block a' m = Assn.block a (n + m) := by
    intro a n m a' h; subst h; exact (Assn.block_add a n m).symm
  have hrl : Assn.list (hp + 1 + hdrSize) resL ≤ Assn.block (hp + 1 + hdrSize) 6 :=
    Assn.list_le_block hres
  calc _ ≤ Assn.block (hp + 1) hdrSize *
        Assn.block (hp + 1 + hdrSize) 6 *
        Assn.block (hp + 1 + hdrSize + 6) (tblPtr - (hp + 1 + hdrSize + 6)) *
        Assn.block tblPtr (deltaLen + Q) *
        Assn.block (tblPtr + deltaLen + Q) deadAfter *
        Assn.block (hp + 1 + hdrSize + 6 + bump) btMem *
        Assn.block (hp + 1 + hdrSize + 6 + bump + btMem) dpLen *
        Assn.block (hp + 1 + hdrSize + 6 + bump + btMem + dpLen) nT *
        Assn.block (hp + 1 + hdrSize + 6 + bump + btMem + dpLen + nT) nT := by gcongr
    _ = Assn.block (hp + 1) (hp + 1 + hdrSize + 6 + bump + btMem + dpLen + nT + nT - (hp + 1)) := by
        rw [hb _ _ _ _ rfl, hb _ _ _ _ (by wr_omega), hb _ _ _ _ (by wr_omega),
            hb _ _ _ _ (by wr_omega), hb _ _ _ _ (by wr_omega), hb _ _ _ _ (by wr_omega),
            hb _ _ _ _ (by wr_omega), hb _ _ _ _ (by wr_omega)]
        congr 1; wr_omega
    _ ≤ _ := Assn.le_mul_gc _

end MinorDecomp.Mso
