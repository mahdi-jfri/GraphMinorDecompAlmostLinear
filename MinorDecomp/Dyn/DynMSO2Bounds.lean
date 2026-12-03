module

public import MinorDecomp.Dyn.WramFormulaCompile
public import MinorDecomp.Mso.Fits

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tower bounds on the compiler of the witness automaton

The constant `c` of `DynMSO2Contract` must bound every cost and size of the dynamic structure that
does not grow with the graph (`DynMSO2Params.lean`). The largest of them come from the automaton of
the formula: `witnessDTA ℓ numColors φ`, and the heap, word and time needs of its compiler
`compileWitnessDTA` (`WramFormulaCompile.lean`). This file and `DynMSO2BoundsQuery.lean` bound
them by a tower of 2s whose height depends only on the length of `φ.encode`.

The compiler works on a tagged tree formula `t : TaggedTF n`. For the query, the size of `t`
grows with `2 ^ numColors` and with `ℓ`, so a tower whose height is the size of `t` would not do.
Instead we follow the number of states. At `and` the numbers of states multiply, and at `ex` the
new number is a power of 2. So a bound `logStates t` on the logarithm of the number of states adds
up at `and` and is a power of 2 at `ex`. It is at most a tower whose height is the nesting depth of
`ex` (`logStates_le_tower2`). At each node, the need of the compiler is at most a polynomial in
`2 ^ logStates t`, the size of the alphabet and `2 ^ n`. So each need is at most `size t` units
(`heapNeed_le`, `wsNeed_le`, `timeNeed_le`), and a tower two levels above the depth of `ex`
(`heapNeed_le_tower2`, `wsNeed_le_tower2`, `timeNeed_le_tower2`). These and
`numStates_le_tower2` are the results used in `DynMSO2BoundsQuery.lean`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open MinorDecomp.Mso

/-! ## 1. Towers -/

/-- Towers of the same height on bases at least `1` add up below the tower on the sum. -/
theorem tower2_add_tower2_le (h : ℕ) {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    tower2 h x + tower2 h y ≤ tower2 h (x + y) := by
  induction h with
  | zero => exact le_rfl
  | succ h ih =>
    have ha : 2 ≤ 2 ^ tower2 h x :=
      le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (le_trans hx (le_tower2 h x)))
    have hb : 2 ≤ 2 ^ tower2 h y :=
      le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (le_trans hy (le_tower2 h y)))
    have hsum : 2 ^ tower2 h x + 2 ^ tower2 h y ≤ 2 ^ (tower2 h x + tower2 h y) := by
      rw [pow_add]; wr_nlinarith
    exact le_trans hsum (Nat.pow_le_pow_right (by norm_num) ih)

/-- A tower on a tower is a taller tower. -/
theorem tower2_tower2 (h h' b : ℕ) : tower2 h (tower2 h' b) = tower2 (h + h') b := by
  induction h with
  | zero => simp [tower2]
  | succ h ih => rw [show h + 1 + h' = (h + h') + 1 by wr_omega]; simp only [tower2, ih]

theorem two_pow_le_tower2_succ {h b x : ℕ} (hx : x ≤ tower2 h b) : 2 ^ x ≤ tower2 (h + 1) b :=
  Nat.pow_le_pow_right (by norm_num) hx

/-- If `x ≤ 2 ^ (c * T)` for the tower `T` of height `h` and `c * T ≤ 2 ^ T`, then `x` is at most
the tower of height `h + 2`. -/
theorem le_tower2_add_two {h b c x : ℕ} (hc : c * tower2 h b ≤ 2 ^ tower2 h b)
    (hx : x ≤ 2 ^ (c * tower2 h b)) : x ≤ tower2 (h + 2) b :=
  le_trans hx (Nat.pow_le_pow_right (by norm_num) hc)

/-- `c * T ≤ 2 ^ T` for `c ≤ 8` and `T ≥ 8`. -/
theorem mul_le_two_pow_of_le {c T : ℕ} (hc : c ≤ 8) (hT : 8 ≤ T) : c * T ≤ 2 ^ T :=
  le_trans (Nat.mul_le_mul_right T (le_trans hc hT)) (sq_le_two_pow (by wr_omega))

/-! ## 2. The needs of the compiler on a tagged tree formula -/

namespace TaggedTF

/-- A bound on the logarithm of the number of states of the automaton of `t` (`numStates_le`):
`and` multiplies the numbers of states, and `ex` takes a power of 2. -/
def logStates : {n : ℕ} → TaggedTF n → ℕ
  | _, .bot => 2
  | _, .sub _ _ => 2
  | _, .labPred _ _ _ => 2
  | _, .isSingleton _ => 2
  | _, .leftChild _ _ => 2
  | _, .rightChild _ _ => 2
  | _, .neg φ => φ.logStates
  | _, .and φ ψ => φ.logStates + ψ.logStates
  | _, .ex φ => 2 ^ φ.logStates

/-- The nesting depth of `ex` in `t`. -/
def exDepth : {n : ℕ} → TaggedTF n → ℕ
  | _, .bot => 0
  | _, .sub _ _ => 0
  | _, .labPred _ _ _ => 0
  | _, .isSingleton _ => 0
  | _, .leftChild _ _ => 0
  | _, .rightChild _ _ => 0
  | _, .neg φ => φ.exDepth
  | _, .and φ ψ => max φ.exDepth ψ.exDepth
  | _, .ex φ => φ.exDepth + 1

/-- The largest parameter of a `labPred` node of `t`. -/
def maxParam : {n : ℕ} → TaggedTF n → ℕ
  | _, .bot => 0
  | _, .sub _ _ => 0
  | _, .labPred _ param _ => param
  | _, .isSingleton _ => 0
  | _, .leftChild _ _ => 0
  | _, .rightChild _ _ => 0
  | _, .neg φ => φ.maxParam
  | _, .and φ ψ => max φ.maxParam ψ.maxParam
  | _, .ex φ => φ.maxParam

theorem one_le_size {n : ℕ} (t : TaggedTF n) : 1 ≤ t.size := by
  cases t <;> simp only [size] <;> wr_omega

theorem numStates_toDTA (ℓ lv : ℕ) {n : ℕ} (t : TaggedTF n) :
    (t.toDTA ℓ lv).numStates = (t.toTreeFormula ℓ lv).stateCount :=
  TreeFormula.toDTA_numStates _

theorem numStates_neg (ℓ lv : ℕ) {n : ℕ} (φ : TaggedTF n) :
    ((TaggedTF.neg φ).toDTA ℓ lv).numStates = (φ.toDTA ℓ lv).numStates := by
  simp only [numStates_toDTA, toTreeFormula, TreeFormula.stateCount]

theorem numStates_and (ℓ lv : ℕ) {n : ℕ} (φ ψ : TaggedTF n) :
    ((TaggedTF.and φ ψ).toDTA ℓ lv).numStates =
      (φ.toDTA ℓ lv).numStates * (ψ.toDTA ℓ lv).numStates := by
  simp only [numStates_toDTA, toTreeFormula, TreeFormula.stateCount]

theorem numStates_ex (ℓ lv : ℕ) {n : ℕ} (φ : TaggedTF (n + 1)) :
    ((TaggedTF.ex φ).toDTA ℓ lv).numStates = 2 ^ (φ.toDTA ℓ lv).numStates := by
  simp only [numStates_toDTA, toTreeFormula, TreeFormula.stateCount]

/-- The automaton of `t` has at most `2 ^ logStates t` states. -/
theorem numStates_le (ℓ lv : ℕ) {n : ℕ} (t : TaggedTF n) :
    (t.toDTA ℓ lv).numStates ≤ 2 ^ t.logStates := by
  induction t with
  | bot | sub | labPred | isSingleton | leftChild | rightChild =>
    simp only [numStates_toDTA, toTreeFormula, TreeFormula.stateCount, logStates]; wr_omega
  | neg φ ih => rw [numStates_neg]; exact ih
  | and φ ψ ih₁ ih₂ =>
    rw [numStates_and, logStates, pow_add]; exact Nat.mul_le_mul ih₁ ih₂
  | ex φ ih => rw [numStates_ex, logStates]; exact Nat.pow_le_pow_right (by norm_num) ih

/-- **The tower bound on `logStates`.** Its height is the depth of `ex`, and its base is twice
the size. At `and` the two towers add up below one tower (`tower2_add_tower2_le`). -/
theorem logStates_le_tower2 {n : ℕ} (t : TaggedTF n) :
    t.logStates ≤ tower2 t.exDepth (2 * t.size) := by
  induction t with
  | bot | sub | labPred | isSingleton | leftChild | rightChild =>
    simp only [logStates, exDepth, size, tower2]; wr_omega
  | neg φ ih =>
    simp only [logStates, exDepth, size]
    exact le_trans ih (tower2_mono_right (by wr_omega))
  | and φ ψ ih₁ ih₂ =>
    simp only [logStates, exDepth, size]
    have h₁ := le_trans ih₁ (tower2_mono_left (h₂ := max φ.exDepth ψ.exDepth) (le_max_left _ _))
    have h₂ := le_trans ih₂ (tower2_mono_left (h₂ := max φ.exDepth ψ.exDepth) (le_max_right _ _))
    have hs₁ := one_le_size φ
    have hs₂ := one_le_size ψ
    have hadd := tower2_add_tower2_le (max φ.exDepth ψ.exDepth)
      (x := 2 * φ.size) (y := 2 * ψ.size) (by wr_omega) (by wr_omega)
    exact le_trans (Nat.add_le_add h₁ h₂) (le_trans hadd (tower2_mono_right (by wr_omega)))
  | ex φ ih =>
    simp only [logStates, exDepth, size]
    exact le_trans (two_pow_le_tower2_succ ih) (tower2_mono_right (by wr_omega))

/-! ### Arithmetic for one node -/

/-- The words of the tables of an automaton with at most `E` states. -/
theorem dtaTableWords_le {σ n Q E : ℕ} (hQ : Q ≤ E) :
    dtaTableWords σ n Q ≤ (σ + 1) * 2 ^ n * (E * E) := by
  unfold dtaTableWords
  have hP : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hQQ : Q * Q ≤ E * E := Nat.mul_le_mul hQ hQ
  have hQE : Q ≤ E * E := le_trans hQ (Nat.le_mul_self E)
  have h1 : σ * 2 ^ n * Q * Q ≤ σ * 2 ^ n * (E * E) := by
    rw [Nat.mul_assoc (σ * 2 ^ n)]; exact Nat.mul_le_mul_left _ hQQ
  have h2 : E * E ≤ 2 ^ n * (E * E) := Nat.le_mul_of_pos_left _ hP
  have h3 : (σ + 1) * 2 ^ n * (E * E) = σ * 2 ^ n * (E * E) + 2 ^ n * (E * E) := by ring
  wr_omega

theorem two_pow_add_two_mul (n s L : ℕ) :
    2 ^ (n + s + 2 * L) = 2 ^ n * 2 ^ s * (2 ^ L * 2 ^ L) := by
  rw [pow_add, pow_add, two_mul, pow_add]

/-- The memory of one node, other than its children, fits in one unit
`(σ + 8) * 2 ^ (n + s + 2 * L)`. -/
theorem node_le {σ n s L : ℕ} (hs : 1 ≤ s) :
    8 + 2 * 2 ^ L + 2 * ((σ + 1) * 2 ^ n * (2 ^ L * 2 ^ L)) ≤ (σ + 8) * 2 ^ (n + s + 2 * L) := by
  rw [two_pow_add_two_mul]
  have hP : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hS : 2 ≤ 2 ^ s := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hs)
  have hE : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  generalize 2 ^ n = P at *
  generalize 2 ^ s = S at *
  generalize 2 ^ L = E at *
  have hEE : E ≤ E * E := Nat.le_mul_self E
  have hPEE : E * E ≤ P * (E * E) := Nat.le_mul_of_pos_left _ hP
  have hS' : (σ + 8) * P * (E * E) * 2 ≤ (σ + 8) * P * (E * E) * S := Nat.mul_le_mul_left _ hS
  have h1 : (σ + 8) * P * S * (E * E) = (σ + 8) * P * (E * E) * S := by ring
  have h2 : (σ + 8) * P * (E * E) * 2 = 2 * ((σ + 1) * P * (E * E)) + 14 * (P * (E * E)) := by
    ring
  wr_linarith

/-- The word room of an `ex` node, other than its child, fits in one unit. -/
theorem node_ws_le {σ n s L : ℕ} (hs : 2 ≤ s) :
    2 * (σ * 2 ^ n * (2 ^ L * 2 ^ L)) + 2 ^ L * 2 ^ L + 2 * 2 ^ n + n ≤
      (σ + 8) * 2 ^ (n + s + 2 * L) := by
  rw [two_pow_add_two_mul]
  have hP : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hn : n ≤ 2 ^ n := le_of_lt Nat.lt_two_pow_self
  have hS : 4 ≤ 2 ^ s := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hs)
  have hE : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  generalize 2 ^ n = P at *
  generalize 2 ^ s = S at *
  generalize 2 ^ L = E at *
  have hPEE : E * E ≤ P * (E * E) := Nat.le_mul_of_pos_left _ hP
  have hEE : 1 ≤ E * E := Nat.mul_le_mul hE hE
  have hPE : P ≤ P * (E * E) := Nat.le_mul_of_pos_right _ hEE
  have hS' : (σ + 8) * P * (E * E) * 4 ≤ (σ + 8) * P * (E * E) * S := Nat.mul_le_mul_left _ hS
  have h1 : (σ + 8) * P * S * (E * E) = (σ + 8) * P * (E * E) * S := by ring
  have h2 : (σ + 8) * P * (E * E) * 4 = 4 * (σ * P * (E * E)) + 32 * (P * (E * E)) := by ring
  have h0 : 0 ≤ σ * P * (E * E) := Nat.zero_le _
  wr_linarith

/-- The memory of a leaf: a table with at most 4 states, and the label table of `labPred`. -/
theorem leaf_heap_le {σ n Q : ℕ} (hQ : Q ≤ 4) :
    σ + dtaTableWords σ n Q ≤ 1 * ((σ + 8) * 2 ^ (n + 1 + 2 * 2)) := by
  have hT := dtaTableWords_le (σ := σ) (n := n) hQ
  have hP : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hσ : σ ≤ σ * 2 ^ n := Nat.le_mul_of_pos_right σ hP
  have h1 : (σ + 1) * 2 ^ n * (4 * 4) = 16 * (σ * 2 ^ n) + 16 * 2 ^ n := by ring
  have h2 : 1 * ((σ + 8) * 2 ^ (n + 1 + 2 * 2)) = 32 * (σ * 2 ^ n) + 256 * 2 ^ n := by
    rw [show n + 1 + 2 * 2 = n + 5 by ring, pow_add]; ring
  wr_omega

/-- The time of a leaf fits in one unit `(A + 4000) * (σ + 1) * 2 ^ (n + 1 + 4 * 2)`. -/
theorem leaf_time_le {A σ n c : ℕ}
    (hc : c ≤ A * (σ * 2 ^ n + 1) + 4000 * (σ * 2 ^ n) + 80 * n + 500) :
    c ≤ 1 * ((A + 4000) * (σ + 1) * 2 ^ (n + 1 + 4 * 2)) := by
  have hP : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hn : n ≤ 2 ^ n := le_of_lt Nat.lt_two_pow_self
  have hA : A ≤ A * 2 ^ n := Nat.le_mul_of_pos_right A hP
  have h1 : A * (σ * 2 ^ n + 1) = A * (σ * 2 ^ n) + A := by ring
  have h2 : 1 * ((A + 4000) * (σ + 1) * 2 ^ (n + 1 + 4 * 2)) =
      512 * (A * (σ * 2 ^ n)) + 512 * (A * 2 ^ n) + 2048000 * (σ * 2 ^ n) + 2048000 * 2 ^ n := by
    rw [show n + 1 + 4 * 2 = n + 9 by ring, pow_add]; ring
  wr_omega

/-- The time of one node, other than its children, fits in one unit
`(A + 4000) * (σ + 1) * 2 ^ (n + s + 4 * L)`. -/
theorem node_time_le {A σ n s L c : ℕ}
    (hc : c ≤ (A + 2000) * ((σ + 1) * 2 ^ n * (2 ^ L * 2 ^ L * (2 ^ L * 2 ^ L)))) :
    c ≤ (A + 4000) * (σ + 1) * 2 ^ (n + s + 4 * L) := by
  have hpow : 2 ^ (n + s + 4 * L) = 2 ^ n * 2 ^ s * (2 ^ L * 2 ^ L * (2 ^ L * 2 ^ L)) := by
    ring
  rw [hpow]
  have hS : 1 ≤ 2 ^ s := Nat.one_le_two_pow
  generalize 2 ^ n = P at *
  generalize 2 ^ s = S at *
  generalize 2 ^ L * 2 ^ L * (2 ^ L * 2 ^ L) = F at *
  have h1 : (A + 2000) * ((σ + 1) * P * F) ≤ (A + 4000) * ((σ + 1) * P * F) :=
    Nat.mul_le_mul_right _ (by wr_omega)
  have h2 : (A + 4000) * ((σ + 1) * P * F) * 1 ≤ (A + 4000) * ((σ + 1) * P * F) * S :=
    Nat.mul_le_mul_left _ hS
  have h3 : (A + 4000) * (σ + 1) * (P * S * F) = (A + 4000) * ((σ + 1) * P * F) * S := by ring
  calc c ≤ _ := hc
    _ ≤ _ := h1
    _ = (A + 4000) * ((σ + 1) * P * F) * 1 := (mul_one _).symm
    _ ≤ _ := h2
    _ = _ := h3.symm

/-- The word room of a leaf. -/
theorem leaf_ws_le (σ n : ℕ) : 2 ^ n + n ≤ (σ + 8) * 2 ^ (n + 1 + 2 * 2) := by
  have hn : n ≤ 2 ^ n := le_of_lt Nat.lt_two_pow_self
  have h : (σ + 8) * 2 ^ (n + 1 + 2 * 2) = 32 * (σ * 2 ^ n) + 256 * 2 ^ n := by
    rw [show n + 1 + 2 * 2 = n + 5 by ring, pow_add]; ring
  wr_omega

/-- Facts on the unit `X = (σ + 1) * 2 ^ n * E ^ 4` of time, for `E ≥ 1`. -/
theorem time_unit_facts (σ n : ℕ) {E : ℕ} (hE : 1 ≤ E) :
    1 ≤ E * E ∧ E ≤ E * E ∧ E * E ≤ E * E * (E * E) ∧
      E * E * (E * E) ≤ (σ + 1) * 2 ^ n * (E * E * (E * E)) ∧
      σ * 2 ^ n * (E * E) ≤ σ * 2 ^ n * (E * E * (E * E)) ∧
      σ * 2 ^ n * (E * E * (E * E)) + 1 ≤ (σ + 1) * 2 ^ n * (E * E * (E * E)) := by
  have hEE : 1 ≤ E * E := Nat.mul_le_mul hE hE
  have h4 : E * E ≤ E * E * (E * E) := Nat.le_mul_of_pos_right _ hEE
  have hσP : 0 < (σ + 1) * 2 ^ n := Nat.mul_pos (by wr_omega) (Nat.two_pow_pos n)
  have hP4 : 1 ≤ 2 ^ n * (E * E * (E * E)) :=
    Nat.mul_le_mul (Nat.one_le_two_pow) (le_trans hEE h4)
  refine ⟨hEE, Nat.le_mul_self E, h4, Nat.le_mul_of_pos_left _ hσP,
    Nat.mul_le_mul_left _ h4, ?_⟩
  have h : (σ + 1) * 2 ^ n * (E * E * (E * E)) =
      σ * 2 ^ n * (E * E * (E * E)) + 2 ^ n * (E * E * (E * E)) := by ring
  wr_omega

/-! ### The three needs -/

/-- **The heap need**, at most `size t` units. -/
theorem heapNeed_le (ℓ lv : ℕ) {n : ℕ} (t : TaggedTF n) :
    t.heapNeed ℓ lv ≤
      t.size * ((treeAlphabetSize ℓ lv 1 + 8) * 2 ^ (n + t.size + 2 * t.logStates)) := by
  induction t with
  | bot | sub | isSingleton | leftChild | rightChild =>
    exact le_trans (Nat.le_add_left _ (treeAlphabetSize ℓ lv 1)) (leaf_heap_le (by norm_num))
  | labPred => exact leaf_heap_le (by norm_num)
  | @neg n φ ih =>
    simp only [heapNeed, size, logStates]
    have hT := dtaTableWords_le (σ := treeAlphabetSize ℓ lv 1) (n := n) (numStates_le ℓ lv φ)
    have hN := node_le (σ := treeAlphabetSize ℓ lv 1) (n := n) (s := 1 + φ.size)
      (L := φ.logStates) (by wr_omega)
    have hm : φ.size * ((treeAlphabetSize ℓ lv 1 + 8) * 2 ^ (n + φ.size + 2 * φ.logStates)) ≤
        φ.size * ((treeAlphabetSize ℓ lv 1 + 8) * 2 ^ (n + (1 + φ.size) + 2 * φ.logStates)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by wr_omega)))
    generalize (treeAlphabetSize ℓ lv 1 + 8) * 2 ^ (n + (1 + φ.size) + 2 * φ.logStates) = U at *
    have h1 : (1 + φ.size) * U = U + φ.size * U := by ring
    wr_omega
  | @and n φ ψ ih₁ ih₂ =>
    simp only [heapNeed, size, logStates]
    have hQ : (φ.toDTA ℓ lv).numStates * (ψ.toDTA ℓ lv).numStates ≤
        2 ^ (φ.logStates + ψ.logStates) := by
      rw [pow_add]; exact Nat.mul_le_mul (numStates_le ℓ lv φ) (numStates_le ℓ lv ψ)
    have hT := dtaTableWords_le (σ := treeAlphabetSize ℓ lv 1) (n := n) hQ
    have hN := node_le (σ := treeAlphabetSize ℓ lv 1) (n := n) (s := 1 + φ.size + ψ.size)
      (L := φ.logStates + ψ.logStates) (by wr_omega)
    have hm₁ : φ.size * ((treeAlphabetSize ℓ lv 1 + 8) * 2 ^ (n + φ.size + 2 * φ.logStates)) ≤
        φ.size * ((treeAlphabetSize ℓ lv 1 + 8) * 2 ^ (n + (1 + φ.size + ψ.size) +
          2 * (φ.logStates + ψ.logStates))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by wr_omega)))
    have hm₂ : ψ.size * ((treeAlphabetSize ℓ lv 1 + 8) * 2 ^ (n + ψ.size + 2 * ψ.logStates)) ≤
        ψ.size * ((treeAlphabetSize ℓ lv 1 + 8) * 2 ^ (n + (1 + φ.size + ψ.size) +
          2 * (φ.logStates + ψ.logStates))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by wr_omega)))
    generalize (treeAlphabetSize ℓ lv 1 + 8) * 2 ^ (n + (1 + φ.size + ψ.size) +
      2 * (φ.logStates + ψ.logStates)) = U at *
    have h1 : (1 + φ.size + ψ.size) * U = U + φ.size * U + ψ.size * U := by ring
    wr_omega
  | @ex n φ ih =>
    simp only [heapNeed, size, logStates]
    have hQ : (φ.toDTA ℓ lv).numStates ≤ 2 ^ φ.logStates := numStates_le ℓ lv φ
    have hL : 2 ^ φ.logStates ≤ 2 ^ 2 ^ φ.logStates := le_of_lt Nat.lt_two_pow_self
    have hT := dtaTableWords_le (σ := treeAlphabetSize ℓ lv 1) (n := n)
      (Nat.pow_le_pow_right (by norm_num) hQ : 2 ^ (φ.toDTA ℓ lv).numStates ≤ 2 ^ 2 ^ φ.logStates)
    have hN := node_le (σ := treeAlphabetSize ℓ lv 1) (n := n) (s := 1 + φ.size)
      (L := 2 ^ φ.logStates) (by wr_omega)
    have hm : φ.size * ((treeAlphabetSize ℓ lv 1 + 8) * 2 ^ (n + 1 + φ.size + 2 * φ.logStates)) ≤
        φ.size * ((treeAlphabetSize ℓ lv 1 + 8) * 2 ^ (n + (1 + φ.size) + 2 * 2 ^ φ.logStates)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by
        have := (Nat.lt_two_pow_self : φ.logStates < 2 ^ φ.logStates); wr_omega)))
    generalize (treeAlphabetSize ℓ lv 1 + 8) * 2 ^ (n + (1 + φ.size) + 2 * 2 ^ φ.logStates) = U at *
    have h1 : (1 + φ.size) * U = U + φ.size * U := by ring
    wr_omega

/-- **The word need**, at most one unit plus the largest parameter and `256`. -/
theorem wsNeed_le (ℓ lv : ℕ) {n : ℕ} (t : TaggedTF n) :
    t.wsNeed ℓ lv ≤ (treeAlphabetSize ℓ lv 1 + 8) * 2 ^ (n + t.size + 2 * t.logStates) +
      t.maxParam + 256 := by
  induction t with
  | @bot n =>
    have := leaf_ws_le (treeAlphabetSize ℓ lv 1) n
    simp only [wsNeed, size, logStates, maxParam]; wr_omega
  | @sub n _ _ =>
    have := leaf_ws_le (treeAlphabetSize ℓ lv 1) n
    simp only [wsNeed, size, logStates, maxParam]; wr_omega
  | @labPred n _ _ _ =>
    have := leaf_ws_le (treeAlphabetSize ℓ lv 1) n
    simp only [wsNeed, size, logStates, maxParam]; wr_omega
  | @isSingleton n _ =>
    have := leaf_ws_le (treeAlphabetSize ℓ lv 1) n
    simp only [wsNeed, size, logStates, maxParam]; wr_omega
  | @leftChild n _ _ =>
    have := leaf_ws_le (treeAlphabetSize ℓ lv 1) n
    simp only [wsNeed, size, logStates, maxParam]; wr_omega
  | @rightChild n _ _ =>
    have := leaf_ws_le (treeAlphabetSize ℓ lv 1) n
    simp only [wsNeed, size, logStates, maxParam]; wr_omega
  | @neg n φ ih =>
    simp only [wsNeed, size, logStates, maxParam]
    have hQ := numStates_le ℓ lv φ
    have hN := node_le (σ := treeAlphabetSize ℓ lv 1) (n := n) (s := 1 + φ.size)
      (L := φ.logStates) (by wr_omega)
    have hm : (treeAlphabetSize ℓ lv 1 + 8) * 2 ^ (n + φ.size + 2 * φ.logStates) ≤
        (treeAlphabetSize ℓ lv 1 + 8) * 2 ^ (n + (1 + φ.size) + 2 * φ.logStates) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by wr_omega))
    generalize (treeAlphabetSize ℓ lv 1 + 8) * 2 ^ (n + (1 + φ.size) + 2 * φ.logStates) = U
      at *
    exact max_le (by wr_omega) (by wr_omega)
  | @and n φ ψ ih₁ ih₂ =>
    simp only [wsNeed, size, logStates, maxParam]
    have hQ₁ := numStates_le ℓ lv φ
    have hQ₂ := numStates_le ℓ lv ψ
    have hE₁ : 2 ^ φ.logStates ≤ 2 ^ (φ.logStates + ψ.logStates) :=
      Nat.pow_le_pow_right (by norm_num) (by wr_omega)
    have hE₂ : 2 ^ ψ.logStates ≤ 2 ^ (φ.logStates + ψ.logStates) :=
      Nat.pow_le_pow_right (by norm_num) (by wr_omega)
    have hQQ : (φ.toDTA ℓ lv).numStates * (ψ.toDTA ℓ lv).numStates ≤
        2 ^ (φ.logStates + ψ.logStates) := by
      rw [pow_add]; exact Nat.mul_le_mul hQ₁ hQ₂
    have hN := node_le (σ := treeAlphabetSize ℓ lv 1) (n := n) (s := 1 + φ.size + ψ.size)
      (L := φ.logStates + ψ.logStates) (by wr_omega)
    have hm₁ : (treeAlphabetSize ℓ lv 1 + 8) * 2 ^ (n + φ.size + 2 * φ.logStates) ≤
        (treeAlphabetSize ℓ lv 1 + 8) * 2 ^ (n + (1 + φ.size + ψ.size) +
          2 * (φ.logStates + ψ.logStates)) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by wr_omega))
    have hm₂ : (treeAlphabetSize ℓ lv 1 + 8) * 2 ^ (n + ψ.size + 2 * ψ.logStates) ≤
        (treeAlphabetSize ℓ lv 1 + 8) * 2 ^ (n + (1 + φ.size + ψ.size) +
          2 * (φ.logStates + ψ.logStates)) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by wr_omega))
    generalize (φ.toDTA ℓ lv).numStates = Q₁ at *
    generalize (ψ.toDTA ℓ lv).numStates = Q₂ at *
    generalize 2 ^ (φ.logStates + ψ.logStates) = E at *
    have hsq : Q₁ * Q₂ * (Q₁ * Q₂) ≤ (treeAlphabetSize ℓ lv 1 + 1) * 2 ^ n * (E * E) :=
      le_trans (Nat.mul_le_mul hQQ hQQ) (Nat.le_mul_of_pos_left _
        (Nat.mul_pos (by wr_omega) (Nat.two_pow_pos n)))
    generalize (treeAlphabetSize ℓ lv 1 + 8) * 2 ^ (n + (1 + φ.size + ψ.size) +
      2 * (φ.logStates + ψ.logStates)) = U at *
    exact max_le (max_le (by wr_omega) (by wr_omega)) (by wr_omega)
  | @ex n φ ih =>
    simp only [wsNeed, size, logStates, maxParam]
    have hQ := numStates_le ℓ lv φ
    have hLE : φ.logStates < 2 ^ φ.logStates := Nat.lt_two_pow_self
    have hLE' : 2 ^ φ.logStates < 2 ^ 2 ^ φ.logStates := Nat.lt_two_pow_self
    have hP : 2 ^ (φ.toDTA ℓ lv).numStates ≤ 2 ^ 2 ^ φ.logStates :=
      Nat.pow_le_pow_right (by norm_num) hQ
    have hN := node_ws_le (σ := treeAlphabetSize ℓ lv 1) (n := n) (s := 1 + φ.size)
      (L := 2 ^ φ.logStates) (by have := one_le_size φ; wr_omega)
    have hm : (treeAlphabetSize ℓ lv 1 + 8) * 2 ^ (n + 1 + φ.size + 2 * φ.logStates) ≤
        (treeAlphabetSize ℓ lv 1 + 8) * 2 ^ (n + (1 + φ.size) + 2 * 2 ^ φ.logStates) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by wr_omega))
    have hQE : (φ.toDTA ℓ lv).numStates ≤ 2 ^ 2 ^ φ.logStates := by wr_omega
    have h1 : treeAlphabetSize ℓ lv 1 * 2 ^ (n + 1) * (φ.toDTA ℓ lv).numStates *
        (φ.toDTA ℓ lv).numStates ≤
        2 * (treeAlphabetSize ℓ lv 1 * 2 ^ n * (2 ^ 2 ^ φ.logStates * 2 ^ 2 ^ φ.logStates)) := by
      rw [pow_succ]
      have := Nat.mul_le_mul hQE hQE
      calc treeAlphabetSize ℓ lv 1 * (2 ^ n * 2) * (φ.toDTA ℓ lv).numStates *
            (φ.toDTA ℓ lv).numStates =
            2 * (treeAlphabetSize ℓ lv 1 * 2 ^ n *
              ((φ.toDTA ℓ lv).numStates * (φ.toDTA ℓ lv).numStates)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ this)
    have h2 : 2 ^ (φ.toDTA ℓ lv).numStates * 2 ^ (φ.toDTA ℓ lv).numStates ≤
        2 ^ 2 ^ φ.logStates * 2 ^ 2 ^ φ.logStates := Nat.mul_le_mul hP hP
    have h3 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
    generalize (treeAlphabetSize ℓ lv 1 + 8) * 2 ^ (n + (1 + φ.size) + 2 * 2 ^ φ.logStates) = U
      at *
    exact max_le (by wr_omega) (by wr_omega)

/-- **The time need**, at most `size t` units, when filling and copying `x` words take at most
`A * (x + 1)` steps. -/
theorem timeNeed_le {Tfill Tcopy : ℕ → ℕ} {A : ℕ} (hfill : ∀ x, Tfill x ≤ A * (x + 1))
    (hcopy : ∀ x, Tcopy x ≤ A * (x + 1)) (ℓ lv : ℕ) {n : ℕ} (t : TaggedTF n) :
    t.timeNeed Tfill Tcopy ℓ lv ≤ t.size * ((A + 4000) * (treeAlphabetSize ℓ lv 1 + 1) *
      2 ^ (n + t.size + 4 * t.logStates)) := by
  induction t with
  | @bot n =>
    simp only [timeNeed, size, logStates]
    refine leaf_time_le ?_
    have := hfill (treeAlphabetSize ℓ lv 1 * 2 ^ n)
    wr_omega
  | @sub n _ _ =>
    simp only [timeNeed, size, logStates]; refine leaf_time_le ?_; wr_omega
  | @labPred n _ _ _ =>
    simp only [timeNeed, size, logStates]; refine leaf_time_le ?_
    have := Nat.le_mul_of_pos_right (treeAlphabetSize ℓ lv 1) (Nat.two_pow_pos n)
    wr_omega
  | @isSingleton n _ =>
    simp only [timeNeed, size, logStates]; refine leaf_time_le ?_; wr_omega
  | @leftChild n _ _ =>
    simp only [timeNeed, size, logStates]; refine leaf_time_le ?_; wr_omega
  | @rightChild n _ _ =>
    simp only [timeNeed, size, logStates]; refine leaf_time_le ?_; wr_omega
  | @neg n φ ih =>
    simp only [timeNeed, size, logStates]
    have hm : φ.size * ((A + 4000) * (treeAlphabetSize ℓ lv 1 + 1) *
          2 ^ (n + φ.size + 4 * φ.logStates)) ≤
        φ.size * ((A + 4000) * (treeAlphabetSize ℓ lv 1 + 1) *
          2 ^ (n + (1 + φ.size) + 4 * φ.logStates)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by wr_omega)))
    have hnode := node_time_le (A := A) (σ := treeAlphabetSize ℓ lv 1) (n := n)
      (s := 1 + φ.size) (L := φ.logStates)
      (c := Tcopy (treeAlphabetSize ℓ lv 1 * 2 ^ n * (φ.toDTA ℓ lv).numStates *
        (φ.toDTA ℓ lv).numStates) + 60 * (φ.toDTA ℓ lv).numStates + 450) (by
      have hQ := numStates_le ℓ lv φ
      have hc := hcopy (treeAlphabetSize ℓ lv 1 * 2 ^ n * (φ.toDTA ℓ lv).numStates *
        (φ.toDTA ℓ lv).numStates)
      obtain ⟨hEE, hE2, h4, hX4, hXσ2, hXσ⟩ :=
        time_unit_facts (treeAlphabetSize ℓ lv 1) n (Nat.one_le_two_pow (n := φ.logStates))
      have hsq : treeAlphabetSize ℓ lv 1 * 2 ^ n * (φ.toDTA ℓ lv).numStates *
          (φ.toDTA ℓ lv).numStates ≤
          treeAlphabetSize ℓ lv 1 * 2 ^ n * (2 ^ φ.logStates * 2 ^ φ.logStates) := by
        rw [Nat.mul_assoc (treeAlphabetSize ℓ lv 1 * 2 ^ n)]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hQ)
      have hAX := Nat.mul_le_mul_left A (Nat.add_le_add_right (le_trans hsq hXσ2) 1)
      generalize (φ.toDTA ℓ lv).numStates = Q at *
      generalize treeAlphabetSize ℓ lv 1 * 2 ^ n * Q * Q = y at *
      generalize 2 ^ φ.logStates = E at *
      generalize (treeAlphabetSize ℓ lv 1 + 1) * 2 ^ n * (E * E * (E * E)) = X at *
      generalize treeAlphabetSize ℓ lv 1 * 2 ^ n * (E * E * (E * E)) = Y at *
      have hAX' : A * (Y + 1) ≤ A * X := Nat.mul_le_mul_left A hXσ
      have h5 : (A + 2000) * X = A * X + 2000 * X := by ring
      wr_omega)
    have := Nat.add_le_add (le_trans ih hm) hnode
    wr_linarith
  | @and n φ ψ ih₁ ih₂ =>
    simp only [timeNeed, size, logStates]
    have hm₁ : φ.size * ((A + 4000) * (treeAlphabetSize ℓ lv 1 + 1) *
          2 ^ (n + φ.size + 4 * φ.logStates)) ≤
        φ.size * ((A + 4000) * (treeAlphabetSize ℓ lv 1 + 1) *
          2 ^ (n + (1 + φ.size + ψ.size) + 4 * (φ.logStates + ψ.logStates))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by wr_omega)))
    have hm₂ : ψ.size * ((A + 4000) * (treeAlphabetSize ℓ lv 1 + 1) *
          2 ^ (n + ψ.size + 4 * ψ.logStates)) ≤
        ψ.size * ((A + 4000) * (treeAlphabetSize ℓ lv 1 + 1) *
          2 ^ (n + (1 + φ.size + ψ.size) + 4 * (φ.logStates + ψ.logStates))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by wr_omega)))
    have hnode := node_time_le (A := A) (σ := treeAlphabetSize ℓ lv 1) (n := n)
      (s := 1 + φ.size + ψ.size) (L := φ.logStates + ψ.logStates)
      (c := 80 * ((φ.toDTA ℓ lv).numStates * (ψ.toDTA ℓ lv).numStates) +
        140 * (treeAlphabetSize ℓ lv 1 * 2 ^ n * ((φ.toDTA ℓ lv).numStates *
          (ψ.toDTA ℓ lv).numStates * ((φ.toDTA ℓ lv).numStates *
            (ψ.toDTA ℓ lv).numStates))) + 650) (by
      have hR : (φ.toDTA ℓ lv).numStates * (ψ.toDTA ℓ lv).numStates ≤
          2 ^ (φ.logStates + ψ.logStates) := by
        rw [pow_add]; exact Nat.mul_le_mul (numStates_le ℓ lv φ) (numStates_le ℓ lv ψ)
      obtain ⟨hEE, hE2, h4, hX4, hXσ2, hXσ⟩ := time_unit_facts (treeAlphabetSize ℓ lv 1) n
        (Nat.one_le_two_pow (n := φ.logStates + ψ.logStates))
      generalize (φ.toDTA ℓ lv).numStates * (ψ.toDTA ℓ lv).numStates = R at *
      generalize 2 ^ (φ.logStates + ψ.logStates) = E at *
      have hRR : treeAlphabetSize ℓ lv 1 * 2 ^ n * (R * R) ≤
          treeAlphabetSize ℓ lv 1 * 2 ^ n * (E * E) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hR hR)
      generalize (treeAlphabetSize ℓ lv 1 + 1) * 2 ^ n * (E * E * (E * E)) = X at *
      generalize treeAlphabetSize ℓ lv 1 * 2 ^ n * (E * E * (E * E)) = Y at *
      have h5 : (A + 2000) * X = A * X + 2000 * X := by ring
      have h6 : A * X ≥ 0 := Nat.zero_le _
      wr_omega)
    have := Nat.add_le_add (Nat.add_le_add (le_trans ih₁ hm₁) (le_trans ih₂ hm₂)) hnode
    wr_linarith
  | @ex n φ ih =>
    simp only [timeNeed, size, logStates]
    have hLE : φ.logStates < 2 ^ φ.logStates := Nat.lt_two_pow_self
    have hm : φ.size * ((A + 4000) * (treeAlphabetSize ℓ lv 1 + 1) *
          2 ^ (n + 1 + φ.size + 4 * φ.logStates)) ≤
        φ.size * ((A + 4000) * (treeAlphabetSize ℓ lv 1 + 1) *
          2 ^ (n + (1 + φ.size) + 4 * 2 ^ φ.logStates)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by wr_omega)))
    have hnode := node_time_le (A := A) (σ := treeAlphabetSize ℓ lv 1) (n := n)
      (s := 1 + φ.size) (L := 2 ^ φ.logStates)
      (c := 80 * (φ.toDTA ℓ lv).numStates +
        2 ^ (φ.toDTA ℓ lv).numStates * (90 * (φ.toDTA ℓ lv).numStates + 80) +
        treeAlphabetSize ℓ lv 1 * 2 ^ n *
          (2 ^ (φ.toDTA ℓ lv).numStates * 2 ^ (φ.toDTA ℓ lv).numStates) *
          ((φ.toDTA ℓ lv).numStates * (110 * (φ.toDTA ℓ lv).numStates + 120) +
            110 * (φ.toDTA ℓ lv).numStates + 200) + 700) (by
      have hQ := numStates_le ℓ lv φ
      have hLE' : 2 ^ φ.logStates < 2 ^ 2 ^ φ.logStates := Nat.lt_two_pow_self
      have hP : 2 ^ (φ.toDTA ℓ lv).numStates ≤ 2 ^ 2 ^ φ.logStates :=
        Nat.pow_le_pow_right (by norm_num) hQ
      have hQE : (φ.toDTA ℓ lv).numStates ≤ 2 ^ 2 ^ φ.logStates := by wr_omega
      obtain ⟨hEE, hE2, h4, hX4, hXσ2, hXσ⟩ := time_unit_facts (treeAlphabetSize ℓ lv 1) n
        (Nat.one_le_two_pow (n := 2 ^ φ.logStates))
      generalize 2 ^ (φ.toDTA ℓ lv).numStates = P at *
      generalize (φ.toDTA ℓ lv).numStates = Q at *
      generalize 2 ^ 2 ^ φ.logStates = E at *
      have hQQ : Q * Q ≤ E * E := Nat.mul_le_mul hQE hQE
      have hPP : P * P ≤ E * E := Nat.mul_le_mul hP hP
      have hPQ : P * (90 * Q + 80) ≤ 170 * (E * E * (E * E)) := by
        have h1 : P * (90 * Q + 80) ≤ E * (90 * E + 80) := Nat.mul_le_mul hP (by wr_omega)
        have h2 : E * (90 * E + 80) = 90 * (E * E) + 80 * E := by ring
        wr_omega
      have hpoly : Q * (110 * Q + 120) + 110 * Q + 200 ≤ 540 * (E * E) := by
        have h1 : Q * (110 * Q + 120) = 110 * (Q * Q) + 120 * Q := by ring
        wr_omega
      have hbig : treeAlphabetSize ℓ lv 1 * 2 ^ n * (P * P) *
          (Q * (110 * Q + 120) + 110 * Q + 200) ≤
          540 * (treeAlphabetSize ℓ lv 1 * 2 ^ n * (E * E * (E * E))) := by
        calc treeAlphabetSize ℓ lv 1 * 2 ^ n * (P * P) * (Q * (110 * Q + 120) + 110 * Q + 200)
            ≤ treeAlphabetSize ℓ lv 1 * 2 ^ n * (E * E) * (540 * (E * E)) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ hPP) hpoly
          _ = 540 * (treeAlphabetSize ℓ lv 1 * 2 ^ n * (E * E * (E * E))) := by ring
      generalize treeAlphabetSize ℓ lv 1 * 2 ^ n * (P * P) *
        (Q * (110 * Q + 120) + 110 * Q + 200) = Z at *
      generalize P * (90 * Q + 80) = V at *
      generalize (treeAlphabetSize ℓ lv 1 + 1) * 2 ^ n * (E * E * (E * E)) = X at *
      generalize treeAlphabetSize ℓ lv 1 * 2 ^ n * (E * E * (E * E)) = Y at *
      have h5 : (A + 2000) * X = A * X + 2000 * X := by ring
      have h6 : A * X ≥ 0 := Nat.zero_le _
      wr_omega)
    have := Nat.add_le_add (le_trans ih hm) hnode
    wr_linarith
/-! ### Towers -/

/-- **The states as a tower.** -/
theorem numStates_le_tower2 (ℓ lv : ℕ) {n : ℕ} (t : TaggedTF n) {b : ℕ} (hb : 2 * t.size ≤ b) :
    (t.toDTA ℓ lv).numStates ≤ tower2 (t.exDepth + 1) b :=
  le_trans (numStates_le ℓ lv t)
    (two_pow_le_tower2_succ (le_trans (logStates_le_tower2 t) (tower2_mono_right hb)))

/-- **The heap need as a tower**, two levels above the depth of `ex`. -/
theorem heapNeed_le_tower2 (ℓ lv A : ℕ) {n : ℕ} (t : TaggedTF n) {b : ℕ}
    (hb : treeAlphabetSize ℓ lv 1 + A + n + 2 * t.size + t.maxParam + 4000 ≤ b) :
    t.heapNeed ℓ lv ≤ tower2 (t.exDepth + 2) b := by
  have hbT : b ≤ tower2 t.exDepth b := le_tower2 _ _
  have hL : t.logStates ≤ tower2 t.exDepth b :=
    le_trans (logStates_le_tower2 t) (tower2_mono_right (by wr_omega))
  refine le_tower2_add_two (c := 4) (mul_le_two_pow_of_le (by norm_num) (by wr_omega)) ?_
  generalize tower2 t.exDepth b = T at *
  have hs : t.size * (treeAlphabetSize ℓ lv 1 + 8) ≤ 2 ^ T :=
    le_trans (Nat.mul_le_mul (by wr_omega : t.size ≤ T) (by wr_omega : _ ≤ T))
      (sq_le_two_pow (by wr_omega))
  calc t.heapNeed ℓ lv ≤ _ := heapNeed_le ℓ lv t
    _ = t.size * (treeAlphabetSize ℓ lv 1 + 8) * 2 ^ (n + t.size + 2 * t.logStates) := by ring
    _ ≤ 2 ^ T * 2 ^ (3 * T) := Nat.mul_le_mul hs (Nat.pow_le_pow_right (by norm_num) (by wr_omega))
    _ = 2 ^ (4 * T) := by rw [← pow_add]; ring_nf

/-- **The word need as a tower**, two levels above the depth of `ex`. -/
theorem wsNeed_le_tower2 (ℓ lv A : ℕ) {n : ℕ} (t : TaggedTF n) {b : ℕ}
    (hb : treeAlphabetSize ℓ lv 1 + A + n + 2 * t.size + t.maxParam + 4000 ≤ b) :
    t.wsNeed ℓ lv ≤ tower2 (t.exDepth + 2) b := by
  have hbT : b ≤ tower2 t.exDepth b := le_tower2 _ _
  have hL : t.logStates ≤ tower2 t.exDepth b :=
    le_trans (logStates_le_tower2 t) (tower2_mono_right (by wr_omega))
  refine le_tower2_add_two (c := 5) (mul_le_two_pow_of_le (by norm_num) (by wr_omega)) ?_
  generalize tower2 t.exDepth b = T at *
  have hσ : treeAlphabetSize ℓ lv 1 + 8 ≤ 2 ^ T :=
    le_trans (by wr_omega : _ ≤ T) (le_of_lt Nat.lt_two_pow_self)
  have h1 : (treeAlphabetSize ℓ lv 1 + 8) * 2 ^ (n + t.size + 2 * t.logStates) ≤ 2 ^ (4 * T) :=
    calc _ ≤ 2 ^ T * 2 ^ (3 * T) :=
          Nat.mul_le_mul hσ (Nat.pow_le_pow_right (by norm_num) (by wr_omega))
      _ = 2 ^ (4 * T) := by rw [← pow_add]; ring_nf
  have h2 : t.maxParam + 256 ≤ 2 ^ (4 * T) :=
    le_trans (by wr_omega : _ ≤ 4 * T) (le_of_lt Nat.lt_two_pow_self)
  have h3 : 2 ^ (5 * T) = 2 ^ T * 2 ^ (4 * T) := by rw [← pow_add]; ring_nf
  have h4 : 2 * 2 ^ (4 * T) ≤ 2 ^ T * 2 ^ (4 * T) :=
    Nat.mul_le_mul_right _ (le_trans (by wr_omega : 2 ≤ T) (le_of_lt Nat.lt_two_pow_self))
  have := wsNeed_le ℓ lv t
  wr_omega

/-- **The time need as a tower**, two levels above the depth of `ex`. -/
theorem timeNeed_le_tower2 {Tfill Tcopy : ℕ → ℕ} {A : ℕ} (hfill : ∀ x, Tfill x ≤ A * (x + 1))
    (hcopy : ∀ x, Tcopy x ≤ A * (x + 1)) (ℓ lv : ℕ) {n : ℕ} (t : TaggedTF n) {b : ℕ}
    (hb : treeAlphabetSize ℓ lv 1 + A + n + 2 * t.size + t.maxParam + 4000 ≤ b) :
    t.timeNeed Tfill Tcopy ℓ lv ≤ tower2 (t.exDepth + 2) b := by
  have hbT : b ≤ tower2 t.exDepth b := le_tower2 _ _
  have hL : t.logStates ≤ tower2 t.exDepth b :=
    le_trans (logStates_le_tower2 t) (tower2_mono_right (by wr_omega))
  refine le_tower2_add_two (c := 6) (mul_le_two_pow_of_le (by norm_num) (by wr_omega)) ?_
  have hb3 : t.size * (A + 4000) * (treeAlphabetSize ℓ lv 1 + 1) ≤ 2 ^ b := by
    have h1 : t.size * (A + 4000) * (treeAlphabetSize ℓ lv 1 + 1) ≤ b * b * b :=
      Nat.mul_le_mul (Nat.mul_le_mul (by wr_omega) (by wr_omega)) (by wr_omega)
    have h2 : b * b * b ≤ b ^ 4 := by
      rw [show b ^ 4 = b * b * b * b by ring]; exact Nat.le_mul_of_pos_right _ (by wr_omega)
    exact le_trans h1 (le_trans h2 (pow_four_le_two_pow (by wr_omega)))
  generalize tower2 t.exDepth b = T at *
  have hbT' : 2 ^ b ≤ 2 ^ T := Nat.pow_le_pow_right (by norm_num) hbT
  calc t.timeNeed Tfill Tcopy ℓ lv ≤ _ := timeNeed_le hfill hcopy ℓ lv t
    _ = t.size * (A + 4000) * (treeAlphabetSize ℓ lv 1 + 1) *
        2 ^ (n + t.size + 4 * t.logStates) := by ring
    _ ≤ 2 ^ T * 2 ^ (5 * T) :=
        Nat.mul_le_mul (le_trans hb3 hbT') (Nat.pow_le_pow_right (by norm_num) (by wr_omega))
    _ = 2 ^ (6 * T) := by rw [← pow_add]; ring_nf

end TaggedTF

end MinorDecomp.Dyn
