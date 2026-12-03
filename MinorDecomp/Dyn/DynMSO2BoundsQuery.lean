module

public import MinorDecomp.Dyn.DynMSO2Bounds

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tower bounds on the witness automaton of a formula

This file applies the tower bounds of `DynMSO2Bounds.lean` to the tagged formula
`queryToTaggedTF ℓ numColors φ` that the compiler `compileWitnessDTA` builds from the formula
`φ`. Section 1 bounds the size, the depth of `ex` and the largest label parameter of the macros
`inc` and `col`, and Section 2 those of the query: the size is at most a polynomial in
`ℓ`, `2 ^ numColors` and `|φ.encode|`, the depth of `ex` is at most `|φ.encode| + 8`, and the
parameters are at most `3 ^ ℓ + 2 ^ numColors`. Section 3 gives the results used later, with the
base `x = dynFormulaBase ℓ numColors |φ.encode| A` (the constant `A` bounds the steps per word of
filling and copying):

* `witnessDTA_numStates_le`: the automaton has at most `tower2 (|φ.encode| + 11) x` states;
* `compileWitHeapNeed_le`, `compileWitWsNeed_le`, `compileWitTimeNeed_le`: the heap, word and
  time needs of the compiler are at most `tower2 (|φ.encode| + 13) x`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open MinorDecomp.Mso

namespace TaggedTF

/-! ## 1. Sizes of the macros -/

theorem size_or {n : ℕ} (φ ψ : TaggedTF n) : (or φ ψ).size = φ.size + ψ.size + 4 := by
  simp only [or, size]; wr_omega

theorem exDepth_or {n : ℕ} (φ ψ : TaggedTF n) :
    (or φ ψ).exDepth = max φ.exDepth ψ.exDepth := by
  simp only [or, exDepth]

theorem maxParam_or {n : ℕ} (φ ψ : TaggedTF n) :
    (or φ ψ).maxParam = max φ.maxParam ψ.maxParam := by
  simp only [or, maxParam]

theorem size_bigOr_le {n a : ℕ} (fs : List (TaggedTF n)) (h : ∀ f ∈ fs, f.size ≤ a) :
    (bigOr fs).size ≤ fs.length * (a + 4) + 1 := by
  induction fs with
  | nil => simp [bigOr, size]
  | cons f fs ih =>
    simp only [bigOr, size_or, List.length_cons]
    have h1 := h f (by simp)
    have h2 := ih fun g hg => h g (by simp [hg])
    rw [Nat.add_mul]; wr_omega

theorem exDepth_bigOr_le {n d : ℕ} (fs : List (TaggedTF n)) (h : ∀ f ∈ fs, f.exDepth ≤ d) :
    (bigOr fs).exDepth ≤ d := by
  induction fs with
  | nil => simp [bigOr, exDepth]
  | cons f fs ih =>
    simp only [bigOr, exDepth_or]
    exact max_le (h f (by simp)) (ih fun g hg => h g (by simp [hg]))

theorem maxParam_bigOr_le {n m : ℕ} (fs : List (TaggedTF n)) (h : ∀ f ∈ fs, f.maxParam ≤ m) :
    (bigOr fs).maxParam ≤ m := by
  induction fs with
  | nil => simp [bigOr, maxParam]
  | cons f fs ih =>
    simp only [bigOr, maxParam_or]
    exact max_le (h f (by simp)) (ih fun g hg => h g (by simp [hg]))

theorem size_incBranch {n : ℕ} (c : ℕ) (x y : Fin n) : (incBranch c x y).size = 146 := by
  simp [size, incBranch, ownerBag, bagAlive, all, imp, or]

theorem exDepth_incBranch {n : ℕ} (c : ℕ) (x y : Fin n) : (incBranch c x y).exDepth = 6 := by
  simp [exDepth, incBranch, ownerBag, bagAlive, all, imp, or]

theorem maxParam_incBranch_le {n : ℕ} (c : ℕ) (x y : Fin n) :
    (incBranch c x y).maxParam ≤ 3 ^ c := by
  simp [maxParam, incBranch, ownerBag, bagAlive, all, imp, or]
  exact le_of_lt (Nat.lt_pow_self (by norm_num))

theorem size_inc_le (ℓ : ℕ) {n : ℕ} (x y : Fin n) : (inc ℓ x y).size ≤ 150 * (ℓ + 1) + 1 := by
  have := size_bigOr_le (a := 146) ((List.finRange (ℓ + 1)).map fun c => incBranch c.1 x y)
    (by simp [size_incBranch])
  simp only [List.length_map, List.length_finRange] at this
  unfold inc; wr_omega

theorem exDepth_inc_le (ℓ : ℕ) {n : ℕ} (x y : Fin n) : (inc ℓ x y).exDepth ≤ 6 :=
  exDepth_bigOr_le _ (by simp [exDepth_incBranch])

theorem maxParam_inc_le (ℓ : ℕ) {n : ℕ} (x y : Fin n) : (inc ℓ x y).maxParam ≤ 3 ^ ℓ :=
  maxParam_bigOr_le _ (by
    simp only [List.mem_map, List.mem_finRange, true_and, forall_exists_index,
      forall_apply_eq_imp_iff]
    intro c
    exact le_trans (maxParam_incBranch_le _ x y)
      (Nat.pow_le_pow_right (by norm_num) (Nat.lt_succ_iff.mp c.2)))

theorem col_facts (numColors : ℕ) (c : Fin numColors) {n : ℕ} (x : Fin n) :
    (col numColors c x).size ≤ 5 * 2 ^ numColors + 1 ∧ (col numColors c x).exDepth = 0 ∧
      (col numColors c x).maxParam ≤ 2 ^ numColors := by
  wr_set fs := (List.finRange (2 ^ numColors)).filterMap fun lbl : Fin (2 ^ numColors) =>
    if lbl.1.testBit c.1 then some (TaggedTF.labPred (n := n) 6 lbl.1 x) else none
  have hmem : ∀ f ∈ fs, ∃ lbl : Fin (2 ^ numColors), f = TaggedTF.labPred 6 lbl.1 x := by
    intro f hf
    simp only [fs, List.mem_filterMap, List.mem_finRange, true_and] at hf
    obtain ⟨lbl, hlbl⟩ := hf
    split_ifs at hlbl with h
    exact ⟨lbl, (Option.some.inj hlbl).symm⟩
  have hlen : fs.length ≤ 2 ^ numColors :=
    le_trans (List.length_filterMap_le _ _) (by simp)
  refine ⟨?_, ?_, ?_⟩
  · have := size_bigOr_le (a := 1) fs (fun f hf => by
      obtain ⟨lbl, rfl⟩ := hmem f hf; simp [size])
    change (bigOr fs).size ≤ _; wr_omega
  · have := exDepth_bigOr_le (d := 0) fs (fun f hf => by
      obtain ⟨lbl, rfl⟩ := hmem f hf; simp [exDepth])
    change (bigOr fs).exDepth = 0; wr_omega
  · exact maxParam_bigOr_le fs (fun f hf => by
      obtain ⟨lbl, rfl⟩ := hmem f hf; simp only [maxParam]; wr_omega)


/-! ## 2. The tagged formula of the query -/

/-- The size, the depth of `ex` and the largest parameter of the tagged formula of `φ`. -/
theorem msoToTaggedTF_facts (ℓ numColors : ℕ) (φ : MSO2Formula numColors) :
    ∀ stk : List (ℕ × ℕ),
      (msoToTaggedTF ℓ numColors stk φ).size ≤
          φ.encode.length * (150 * (ℓ + 1) + 5 * 2 ^ numColors + 8) ∧
        (msoToTaggedTF ℓ numColors stk φ).exDepth ≤ φ.encode.length + 6 ∧
        (msoToTaggedTF ℓ numColors stk φ).maxParam ≤ 3 ^ ℓ + 2 ^ numColors := by
  induction φ with
  | bot =>
    intro stk
    simp only [msoToTaggedTF, size, exDepth, maxParam, MSO2Formula.encode, List.length_cons,
      List.length_nil]
    generalize 3 ^ ℓ = T at *
    generalize 2 ^ numColors = P at *
    wr_omega
  | vEq _ _ | eEq _ _ | vMem _ _ | eMem _ _ =>
    intro stk; simp only [msoToTaggedTF, MSO2Formula.encode, List.length_cons, List.length_nil]
    generalize 3 ^ ℓ = T at *
    generalize 2 ^ numColors = P at *
    split <;> simp only [size, exDepth, maxParam] <;> wr_omega
  | inc x e =>
    intro stk; simp only [msoToTaggedTF, MSO2Formula.encode, List.length_cons, List.length_nil]
    split
    · rename_i ix ie _ _
      have h1 := size_inc_le ℓ ix ie
      have h2 := exDepth_inc_le ℓ ix ie
      have h3 := maxParam_inc_le ℓ ix ie
      generalize 3 ^ ℓ = T at *
      generalize 2 ^ numColors = P at *
      wr_omega
    · simp only [size, exDepth, maxParam]
      generalize 3 ^ ℓ = T at *
      generalize 2 ^ numColors = P at *
      wr_omega
  | col c x =>
    intro stk; simp only [msoToTaggedTF, MSO2Formula.encode, List.length_cons, List.length_nil]
    split
    · rename_i ix _
      have := col_facts numColors c ix
      generalize 3 ^ ℓ = T at *
      generalize 2 ^ numColors = P at *
      wr_omega
    · simp only [size, exDepth, maxParam]
      generalize 3 ^ ℓ = T at *
      generalize 2 ^ numColors = P at *
      wr_omega
  | neg φ ih =>
    intro stk
    obtain ⟨h1, h2, h3⟩ := ih stk
    simp only [msoToTaggedTF, MSO2Formula.encode, List.length_cons, size, exDepth, maxParam]
    refine ⟨?_, by wr_omega, h3⟩
    have hS := Nat.le_add_left 8 (150 * (ℓ + 1) + 5 * 2 ^ numColors)
    generalize 150 * (ℓ + 1) + 5 * 2 ^ numColors + 8 = S at *
    have : (φ.encode.length + 1) * S = φ.encode.length * S + S := by ring
    wr_omega
  | and φ ψ ih₁ ih₂ =>
    intro stk
    obtain ⟨h1, h2, h3⟩ := ih₁ stk
    obtain ⟨h4, h5, h6⟩ := ih₂ stk
    simp only [msoToTaggedTF, MSO2Formula.encode, List.length_cons, List.length_append, size,
      exDepth, maxParam]
    refine ⟨?_, by wr_omega, max_le h3 h6⟩
    have hS := Nat.le_add_left 8 (150 * (ℓ + 1) + 5 * 2 ^ numColors)
    generalize 150 * (ℓ + 1) + 5 * 2 ^ numColors + 8 = S at *
    have : (φ.encode.length + ψ.encode.length + 1) * S =
        φ.encode.length * S + ψ.encode.length * S + S := by ring
    wr_omega
  | existsV x φ ih =>
    intro stk
    obtain ⟨h1, h2, h3⟩ := ih ((0, x) :: stk)
    simp only [msoToTaggedTF, MSO2Formula.encode, List.length_cons, size, exDepth, maxParam]
    refine ⟨?_, by wr_omega, by simp only [Nat.zero_max]; exact h3⟩
    have hS := Nat.le_add_left 8 (150 * (ℓ + 1) + 5 * 2 ^ numColors)
    generalize 150 * (ℓ + 1) + 5 * 2 ^ numColors + 8 = S at *
    have : (φ.encode.length + 1 + 1) * S = φ.encode.length * S + 2 * S := by ring
    wr_omega
  | existsE e φ ih =>
    intro stk
    obtain ⟨h1, h2, h3⟩ := ih ((1, e) :: stk)
    simp only [msoToTaggedTF, MSO2Formula.encode, List.length_cons, size, exDepth, maxParam]
    refine ⟨?_, by wr_omega, by simp only [Nat.zero_max]; exact h3⟩
    have hS := Nat.le_add_left 8 (150 * (ℓ + 1) + 5 * 2 ^ numColors)
    generalize 150 * (ℓ + 1) + 5 * 2 ^ numColors + 8 = S at *
    have : (φ.encode.length + 1 + 1) * S = φ.encode.length * S + 2 * S := by ring
    wr_omega
  | existsVS X φ ih =>
    intro stk
    obtain ⟨h1, h2, h3⟩ := ih ((2, X) :: stk)
    simp only [msoToTaggedTF, MSO2Formula.encode, List.length_cons, size, exDepth, maxParam]
    refine ⟨?_, by wr_omega, by simp only [Nat.zero_max]; exact h3⟩
    have hS := Nat.le_add_left 8 (150 * (ℓ + 1) + 5 * 2 ^ numColors)
    generalize 150 * (ℓ + 1) + 5 * 2 ^ numColors + 8 = S at *
    have : (φ.encode.length + 1 + 1) * S = φ.encode.length * S + 2 * S := by ring
    wr_omega
  | existsES Y φ ih =>
    intro stk
    obtain ⟨h1, h2, h3⟩ := ih ((3, Y) :: stk)
    simp only [msoToTaggedTF, MSO2Formula.encode, List.length_cons, size, exDepth, maxParam]
    refine ⟨?_, by wr_omega, by simp only [Nat.zero_max]; exact h3⟩
    have hS := Nat.le_add_left 8 (150 * (ℓ + 1) + 5 * 2 ^ numColors)
    generalize 150 * (ℓ + 1) + 5 * 2 ^ numColors + 8 = S at *
    have : (φ.encode.length + 1 + 1) * S = φ.encode.length * S + 2 * S := by ring
    wr_omega

/-- The size, the depth of `ex` and the largest parameter of the tagged formula of the query. -/
theorem queryToTaggedTF_facts (ℓ numColors : ℕ) (φ : MSO2Formula numColors) :
    (queryToTaggedTF ℓ numColors φ).size ≤
        φ.encode.length * (150 * (ℓ + 1) + 5 * 2 ^ numColors + 8) + 30 ∧
      (queryToTaggedTF ℓ numColors φ).exDepth ≤ φ.encode.length + 8 ∧
      (queryToTaggedTF ℓ numColors φ).maxParam ≤ 3 ^ ℓ + 2 ^ numColors := by
  obtain ⟨h1, h2, h3⟩ := msoToTaggedTF_facts ℓ numColors φ [(0, 0), (4, 0)]
  simp only [queryToTaggedTF, size, exDepth, maxParam, top, imp, or]
  generalize 3 ^ ℓ = T at *
  generalize 2 ^ numColors = P at *
  wr_omega

end TaggedTF

/-! ## 3. The results -/

/-- The base of the towers for the formula: `ℓ`, the number of colors, the length `len` of the
code of the formula, and the constant `A` of filling and copying. -/
def dynFormulaBase (ℓ numColors len A : ℕ) : ℕ := ℓ + numColors + len + A + 64

/-- The polynomial part of the bounds: the sizes below are at most `1000000 * Y * Y` for
`Y = 2 ^ dynFormulaBase …`, which is at most `tower2 2` of the base. -/
theorem dynFormulaBase_facts (ℓ numColors len A : ℕ) :
    let x := dynFormulaBase ℓ numColors len A
    1000000 ≤ 2 ^ x ∧ ℓ + 1 ≤ 2 ^ x ∧ numColors ≤ 2 ^ x ∧ len ≤ 2 ^ x ∧ A ≤ 2 ^ x ∧
      2 ^ numColors ≤ 2 ^ x ∧ 3 ^ (ℓ + 1) ≤ 2 ^ x * 2 ^ x ∧
      1000000 * (2 ^ x * 2 ^ x) ≤ tower2 2 x := by
  intro x
  have hx : x < 2 ^ x := Nat.lt_two_pow_self
  have hx64 : 64 ≤ x := by simp only [x, dynFormulaBase]; wr_omega
  have hℓ : ℓ + 1 ≤ x := by simp only [x, dynFormulaBase]; wr_omega
  have h3 : 3 ^ (ℓ + 1) ≤ 2 ^ x * 2 ^ x := by
    calc 3 ^ (ℓ + 1) ≤ 4 ^ (ℓ + 1) := Nat.pow_le_pow_left (by norm_num) _
      _ = 2 ^ (2 * (ℓ + 1)) := by rw [Nat.pow_mul]
      _ ≤ 2 ^ (2 * x) := Nat.pow_le_pow_right (by norm_num) (by wr_omega)
      _ = 2 ^ x * 2 ^ x := by rw [two_mul, pow_add]
  have hY : 1000000 ≤ 2 ^ x :=
    le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hx64 : 2 ^ 64 ≤ 2 ^ x)
  have h4 : 1000000 * (2 ^ x * 2 ^ x) ≤ (2 ^ x) ^ 4 := by
    rw [show (2 ^ x) ^ 4 = 2 ^ x * 2 ^ x * (2 ^ x * 2 ^ x) by ring]
    exact Nat.mul_le_mul_right _ (le_trans hY (Nat.le_mul_self _))
  have hle : numColors ≤ x ∧ len ≤ x ∧ A ≤ x := by simp only [x, dynFormulaBase]; wr_omega
  refine ⟨hY, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
    Nat.pow_le_pow_right (by norm_num) (by simp only [x, dynFormulaBase]; wr_omega), h3,
    le_trans h4 (pow_four_le_two_pow (by wr_omega))⟩

/-- The base of the towers of `DynMSO2Bounds.lean` for the query is at most `tower2 2` of
`dynFormulaBase`. -/
theorem queryBase_le (ℓ numColors A : ℕ) (φ : MSO2Formula numColors) :
    treeAlphabetSize ℓ (2 ^ numColors) 1 + A + 1 + 2 * (queryToTaggedTF ℓ numColors φ).size +
        (queryToTaggedTF ℓ numColors φ).maxParam + 4000 ≤
      tower2 2 (dynFormulaBase ℓ numColors φ.encode.length A) := by
  obtain ⟨hY, hℓ, -, hlen, hA, hP, h3, h500⟩ :=
    dynFormulaBase_facts ℓ numColors φ.encode.length A
  obtain ⟨hs, -, hm⟩ := TaggedTF.queryToTaggedTF_facts ℓ numColors φ
  have h3' : 3 ^ ℓ ≤ 3 ^ (ℓ + 1) := Nat.pow_le_pow_right (by norm_num) (by wr_omega)
  have hlP : (ℓ + 1) * 2 ^ numColors ≤ 2 ^ dynFormulaBase ℓ numColors φ.encode.length A *
      2 ^ dynFormulaBase ℓ numColors φ.encode.length A := Nat.mul_le_mul hℓ hP
  have hll : (ℓ + 1) * (ℓ + 1) * 1 ≤ 2 ^ dynFormulaBase ℓ numColors φ.encode.length A *
      2 ^ dynFormulaBase ℓ numColors φ.encode.length A := by
    rw [Nat.mul_one]; exact Nat.mul_le_mul hℓ hℓ
  have hsz : φ.encode.length * (150 * (ℓ + 1) + 5 * 2 ^ numColors + 8) ≤
      2 ^ dynFormulaBase ℓ numColors φ.encode.length A *
        (163 * 2 ^ dynFormulaBase ℓ numColors φ.encode.length A) :=
    Nat.mul_le_mul hlen (by wr_omega)
  unfold treeAlphabetSize
  generalize 2 ^ dynFormulaBase ℓ numColors φ.encode.length A = Y at *
  have h163 : Y * (163 * Y) = 163 * (Y * Y) := by ring
  have hYY : Y ≤ Y * Y := Nat.le_mul_self Y
  generalize 3 ^ ℓ = T at *
  generalize 3 ^ (ℓ + 1) = T' at *
  generalize 2 ^ numColors = P at *
  wr_omega

/-- **The states of the witness automaton**, at most a tower of height `|φ.encode| + 11`. -/
theorem witnessDTA_numStates_le (ℓ numColors A : ℕ) (φ : MSO2Formula numColors) :
    (witnessDTA ℓ numColors φ).numStates ≤
      tower2 (φ.encode.length + 11) (dynFormulaBase ℓ numColors φ.encode.length A) := by
  rw [← toDTA_queryToTaggedTF]
  have hb := queryBase_le ℓ numColors A φ
  have h := TaggedTF.numStates_le_tower2 ℓ (2 ^ numColors) (queryToTaggedTF ℓ numColors φ)
    (b := tower2 2 (dynFormulaBase ℓ numColors φ.encode.length A)) (by wr_omega)
  rw [tower2_tower2] at h
  obtain ⟨-, hd, -⟩ := TaggedTF.queryToTaggedTF_facts ℓ numColors φ
  exact le_trans h (tower2_mono_left (by wr_omega))

/-- The tower of height `|φ.encode| + 12` bounds the three needs of the tagged formula of the
query. -/
theorem queryNeeds_le {Tfill Tcopy : ℕ → ℕ} {A : ℕ} (hfill : ∀ x, Tfill x ≤ A * (x + 1))
    (hcopy : ∀ x, Tcopy x ≤ A * (x + 1)) (ℓ numColors : ℕ) (φ : MSO2Formula numColors) :
    let t := queryToTaggedTF ℓ numColors φ
    let T := tower2 (φ.encode.length + 12) (dynFormulaBase ℓ numColors φ.encode.length A)
    t.heapNeed ℓ (2 ^ numColors) ≤ T ∧ t.wsNeed ℓ (2 ^ numColors) ≤ T ∧
      t.timeNeed Tfill Tcopy ℓ (2 ^ numColors) ≤ T := by
  intro t T
  have hb := queryBase_le ℓ numColors A φ
  have hb' : treeAlphabetSize ℓ (2 ^ numColors) 1 + A + 1 + 2 * t.size + t.maxParam + 4000 ≤
      tower2 2 (dynFormulaBase ℓ numColors φ.encode.length A) := hb
  obtain ⟨-, hd, -⟩ := TaggedTF.queryToTaggedTF_facts ℓ numColors φ
  have hd' : t.exDepth ≤ φ.encode.length + 8 := hd
  have hmono : tower2 (t.exDepth + 2) (tower2 2 (dynFormulaBase ℓ numColors φ.encode.length A)) ≤
      T := by
    rw [tower2_tower2]; exact tower2_mono_left (by wr_omega)
  exact ⟨le_trans (TaggedTF.heapNeed_le_tower2 ℓ _ A t hb') hmono,
    le_trans (TaggedTF.wsNeed_le_tower2 ℓ _ A t hb') hmono,
    le_trans (TaggedTF.timeNeed_le_tower2 hfill hcopy ℓ _ t hb') hmono⟩

/-- The time of emitting the tagged formula: at most the length of the code times a number that
is linear in the stack depth `d`, the length, `ℓ`, the number of colors and `2 ^ numColors`. -/
theorem msoEmitCost_le (ℓ numColors : ℕ) (φ : MSO2Formula numColors) :
    ∀ d, msoEmitCost ℓ numColors d φ ≤ φ.encode.length * (160 * (d + φ.encode.length) +
      4400 * (ℓ + 1) + 40 * numColors + 200 * 2 ^ numColors + 1000) := by
  induction φ with
  | bot => intro d; simp only [msoEmitCost, MSO2Formula.encode, List.length_cons,
      List.length_nil]; generalize 2 ^ numColors = P; wr_omega
  | vEq _ _ | eEq _ _ | vMem _ _ | eMem _ _ | inc _ _ | col _ _ =>
    intro d
    simp only [msoEmitCost, MSO2Formula.encode, List.length_cons, List.length_nil]
    generalize 2 ^ numColors = P
    wr_omega
  | neg φ ih =>
    intro d
    have h := ih d
    simp only [msoEmitCost, MSO2Formula.encode, List.length_cons]
    generalize 2 ^ numColors = P at *
    generalize φ.encode.length = l at *
    wr_nlinarith
  | and φ ψ ih₁ ih₂ =>
    intro d
    have h₁ := ih₁ d
    have h₂ := ih₂ d
    simp only [msoEmitCost, MSO2Formula.encode, List.length_cons, List.length_append]
    generalize 2 ^ numColors = P at *
    generalize φ.encode.length = l₁ at *
    generalize ψ.encode.length = l₂ at *
    wr_nlinarith
  | existsV _ φ ih | existsE _ φ ih | existsVS _ φ ih | existsES _ φ ih =>
    intro d
    have h := ih (d + 1)
    simp only [msoEmitCost, MSO2Formula.encode, List.length_cons]
    generalize 2 ^ numColors = P at *
    generalize φ.encode.length = l at *
    wr_nlinarith

/-- The tower of height `|φ.encode| + 12` is at least twice the polynomial part. -/
theorem poly_le_tower2_query (ℓ numColors A : ℕ) (φ : MSO2Formula numColors) :
    1000000 * (2 ^ dynFormulaBase ℓ numColors φ.encode.length A *
        2 ^ dynFormulaBase ℓ numColors φ.encode.length A) ≤
      tower2 (φ.encode.length + 12) (dynFormulaBase ℓ numColors φ.encode.length A) :=
  le_trans (dynFormulaBase_facts ℓ numColors φ.encode.length A).2.2.2.2.2.2.2
    (tower2_mono_left (by wr_omega))

theorem two_mul_tower2_query (ℓ numColors A : ℕ) (φ : MSO2Formula numColors) :
    2 * tower2 (φ.encode.length + 12) (dynFormulaBase ℓ numColors φ.encode.length A) ≤
      tower2 (φ.encode.length + 13) (dynFormulaBase ℓ numColors φ.encode.length A) :=
  two_mul_le_two_pow (le_trans (by simp only [dynFormulaBase]; wr_omega) (le_tower2 _ _))

/-- **The heap need of the compiler**, at most a tower of height `|φ.encode| + 13`. -/
theorem compileWitHeapNeed_le (ℓ numColors A : ℕ) (φ : MSO2Formula numColors) :
    compileWitHeapNeed ℓ numColors φ ≤
      tower2 (φ.encode.length + 13) (dynFormulaBase ℓ numColors φ.encode.length A) := by
  have hT := (queryNeeds_le (Tfill := fun _ => 0) (Tcopy := fun _ => 0) (A := A)
    (fun _ => Nat.zero_le _) (fun _ => Nat.zero_le _) ℓ numColors φ).1
  have hpoly := poly_le_tower2_query ℓ numColors A φ
  have h2 := two_mul_tower2_query ℓ numColors A φ
  obtain ⟨hY, hℓ, -, hlen, -, hP, -, -⟩ := dynFormulaBase_facts ℓ numColors φ.encode.length A
  have hm : φ.encode.length * (230 * (ℓ + 1) + 8 * 2 ^ numColors + 20) ≤
      2 ^ dynFormulaBase ℓ numColors φ.encode.length A *
        (500 * 2 ^ dynFormulaBase ℓ numColors φ.encode.length A) :=
    Nat.mul_le_mul hlen (by wr_omega)
  unfold compileWitHeapNeed compileWitPrepWords
  dsimp only
  generalize 2 ^ dynFormulaBase ℓ numColors φ.encode.length A = Y at *
  have h500 : Y * (500 * Y) = 500 * (Y * Y) := by ring
  have hYY : Y ≤ Y * Y := Nat.le_mul_self Y
  generalize 2 ^ numColors = P at *
  wr_omega

/-- **The word need of the compiler**, at most a tower of height `|φ.encode| + 13`. -/
theorem compileWitWsNeed_le (ℓ numColors A : ℕ) (φ : MSO2Formula numColors) :
    compileWitWsNeed ℓ numColors φ ≤
      tower2 (φ.encode.length + 13) (dynFormulaBase ℓ numColors φ.encode.length A) := by
  have hT := (queryNeeds_le (Tfill := fun _ => 0) (Tcopy := fun _ => 0) (A := A)
    (fun _ => Nat.zero_le _) (fun _ => Nat.zero_le _) ℓ numColors φ).2.1
  have hpoly := poly_le_tower2_query ℓ numColors A φ
  have h2 := two_mul_tower2_query ℓ numColors A φ
  obtain ⟨hY, hℓ, hnc, hlen, -, hP, h3, -⟩ := dynFormulaBase_facts ℓ numColors φ.encode.length A
  have hlP : (ℓ + 1) * 2 ^ numColors ≤ 2 ^ dynFormulaBase ℓ numColors φ.encode.length A *
      2 ^ dynFormulaBase ℓ numColors φ.encode.length A := Nat.mul_le_mul hℓ hP
  have hll : (ℓ + 1) * (ℓ + 1) * 1 ≤ 2 ^ dynFormulaBase ℓ numColors φ.encode.length A *
      2 ^ dynFormulaBase ℓ numColors φ.encode.length A := by
    rw [Nat.mul_one]; exact Nat.mul_le_mul hℓ hℓ
  unfold compileWitWsNeed treeAlphabetSize
  dsimp only
  generalize 2 ^ dynFormulaBase ℓ numColors φ.encode.length A = Y at *
  have hYY : Y ≤ Y * Y := Nat.le_mul_self Y
  generalize 3 ^ (ℓ + 1) = T' at *
  generalize 2 ^ numColors = P at *
  wr_omega

/-- **The time need of the compiler**, at most a tower of height `|φ.encode| + 13`, when filling
and copying `x` words take at most `A * (x + 1)` steps. -/
theorem compileWitTimeNeed_le {Tfill Tcopy : ℕ → ℕ} {A : ℕ} (hfill : ∀ x, Tfill x ≤ A * (x + 1))
    (hcopy : ∀ x, Tcopy x ≤ A * (x + 1)) (ℓ numColors : ℕ) (φ : MSO2Formula numColors) :
    compileWitTimeNeed Tfill Tcopy ℓ numColors φ ≤
      tower2 (φ.encode.length + 13) (dynFormulaBase ℓ numColors φ.encode.length A) := by
  have hT := (queryNeeds_le hfill hcopy ℓ numColors φ).2.2
  have hpoly := poly_le_tower2_query ℓ numColors A φ
  have h2 := two_mul_tower2_query ℓ numColors A φ
  have he := msoEmitCost_le ℓ numColors φ 2
  obtain ⟨hY, hℓ, hnc, hlen, -, hP, -, -⟩ := dynFormulaBase_facts ℓ numColors φ.encode.length A
  have hm : φ.encode.length * (160 * (2 + φ.encode.length) + 4400 * (ℓ + 1) + 40 * numColors +
      200 * 2 ^ numColors + 1000) ≤ 2 ^ dynFormulaBase ℓ numColors φ.encode.length A *
        (6000 * 2 ^ dynFormulaBase ℓ numColors φ.encode.length A) :=
    Nat.mul_le_mul hlen (by wr_omega)
  unfold compileWitTimeNeed
  generalize 2 ^ dynFormulaBase ℓ numColors φ.encode.length A = Y at *
  have h6 : Y * (6000 * Y) = 6000 * (Y * Y) := by ring
  have hYY : Y ≤ Y * Y := Nat.le_mul_self Y
  generalize 2 ^ numColors = P at *
  wr_omega

end MinorDecomp.Dyn
