module

public import MinorDecomp.Dyn.HornerWitness

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Verified Witness Automaton Local Helpers (`witDecodePi`, `witIdxInSorted`, `witChildLt`)

Provides three verified deterministic Word-RAM helpers for the computable Horner-ordered witness
automaton evaluator `witEval`:
* `witDecodePi` (`O(B + 1)`): decodes a base-`B` index `idx < B ^ B` into `pPi[0..B)` matching
  `localColDigits ℓ (hornerDecodeLocalCol ℓ idx)`;
* `witIdxInSorted` (`O(len + 1)`): finds the position of `v` in a list (or returns `len` on miss);
* `witChildLt` (`O(k + P * (1 + Q) + 1)`): compares two serialized child pairs
  `(Y, q₁)` and `(Z, q₂)` in exact `hornerChildLt` order.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 1: Base-`B` Local Colouring Decoder (`witDecodePi`, `O(B + 1)`) -/

section WramWitDecodePi

/-- Decodes `idx < B ^ B` into `pPi[0..B)` with `pPi[i] = (idx / B^(B - 1 - i)) % B`. -/
wram_def witDecodePi (pPi, idx, B) {
  t := idx
  i := B
  while 0 < i {
    i := i - 1
    mem[pPi + i] := t % B
    t := t / B
  }
  return 0
}

def witDecodePiSpec (ws : ℕ) : Spec (ℕ × ℕ) where
  pre := fun (ℓ, idx) args =>
    ⨆ pPi : ℕ,
      let B := ℓ + 1
      ⌜args = [pPi, idx, B] ∧ idx < localColCount ℓ ∧ localColCount ℓ + 16 < 2 ^ ws⌝ *
      Assn.block pPi B
  post := fun (ℓ, idx) args o =>
    ⨆ pPi : ℕ,
      let B := ℓ + 1
      ⌜args = [pPi, idx, B] ∧ o = 0⌝ *
      Assn.list pPi (localColDigits ℓ (hornerDecodeLocalCol ℓ idx))

private def decodeSuffix (B idx : ℕ) (rem : ℕ) : List ℕ :=
  (List.range (B - rem)).map fun j => (idx / B ^ (B - 1 - (rem + j))) % B

private lemma decodeSuffix_self (B idx : ℕ) : decodeSuffix B idx B = [] := by
  simp [decodeSuffix]

private lemma decodeSuffix_zero (ℓ idx : ℕ) :
    decodeSuffix (ℓ + 1) idx 0 = localColDigits ℓ (hornerDecodeLocalCol ℓ idx) := by
  unfold decodeSuffix localColDigits hornerDecodeLocalCol
  apply List.ext_getElem (by simp)
  intro i hi1 hi2
  simp only [Nat.sub_zero, List.getElem_map, List.getElem_range, List.getElem_finRange,
    Nat.zero_add, Fin.val_cast]
  congr 3

private lemma decodeSuffix_pred (B idx : ℕ) {r : ℕ} (hr : 1 ≤ r) (hrB : r ≤ B) :
    decodeSuffix B idx (r - 1) =
      ((idx / B ^ (B - r)) % B) :: decodeSuffix B idx r := by
  unfold decodeSuffix
  have hsub : B - (r - 1) = (B - r) + 1 := by wr_omega
  rw [hsub, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · congr 3; wr_omega
  · apply List.map_congr_left
    intro j _; simp only [Function.comp_apply]; congr 3; wr_omega

set_option maxHeartbeats 600000 in
theorem witDecodePi_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some witDecodePi) :
    Meets ws prog f ((witDecodePiSpec ws).withCost fun (ℓ, _) _ => 60 * (ℓ + 1) + 25) := by
  sep_enter ⟨ℓ, idx⟩ with hidx hlc_ws
  sep_apply (show Assn.block pPi (ℓ + 1) = ⨆ initPi : List ℕ, ⌜initPi.length = ℓ + 1⌝ * Assn.list pPi initPi from rfl)
  sep_words
  wr_set B := ℓ + 1
  have hpPi_end : pPi + B ≤ 2 ^ ws := hwords (List.ne_nil_of_length_pos (by wr_omega)) |>.trans_eq rfl |> fun h' => by wr_omega
  sep_apply (Assn.list_le_block (a := pPi) h)
  have hB_pos : 0 < B := Nat.succ_pos ℓ
  have hB_le_lc : B ≤ localColCount ℓ := by
    unfold localColCount
    calc B = B ^ 1 := (Nat.pow_one B).symm
      _ ≤ B ^ B := Nat.pow_le_pow_right hB_pos (by wr_omega)
  have h1 : 1 < 2 ^ ws := by wr_omega
  sep_step -- t := idx
  sep_step -- i := B
  sep_apply (show Assn.block pPi B = Assn.block pPi B * Assn.list (pPi + B) (decodeSuffix B idx B) by
    rw [decodeSuffix_self, Assn.list_nil, mul_one])
  sep_while (fun r : ℕ =>
    (⟨[pPi, idx, B, idx / B ^ (B - r), r],
      r ≤ B,
      60 * r + 12,
      [Assn.block pPi r, Assn.list (pPi + r) (decodeSuffix B idx r)]⟩ : SInv))
    (fun r => r)
    from B with r
  · have hr_pos : 1 ≤ r := by wr_omega
    have hblk_split : Assn.block pPi r = Assn.block pPi (r - 1) * Assn.block (pPi + (r - 1)) 1 := by
      rw [← Assn.block_add]; congr 1; wr_omega
    have hpts1 : Assn.block (pPi + (r - 1)) 1 = ⨆ v : ℕ, ((pPi + (r - 1)) ↦ v) := by
      simp only [Assn.block]; apply le_antisymm
      · rw [iSup_le_iff]; intro l
        by_cases hl : l.length = 1
        · match l, hl with | [v], _ => simp; exact le_iSup (fun v' => ((pPi + (r - 1)) ↦ v')) v
        · simp [hl, Assn.pure_false_mul]
      · rw [iSup_le_iff]; intro v
        exact le_trans (by simp)
          (le_iSup (fun l : List ℕ => ⌜l.length = 1⌝ * Assn.list (pPi + (r - 1)) l) [v])
    sep_apply hblk_split
    sep_apply hpts1
    have ht_le : idx / B ^ (B - r) ≤ idx := Nat.div_le_self _ _
    have hmod_lt : (idx / B ^ (B - r)) % B < B := Nat.mod_lt _ hB_pos
    have hdiv_le : (idx / B ^ (B - r)) / B ≤ idx := le_trans (Nat.div_le_self _ _) ht_le
    sep_step -- i := i - 1
    sep_step -- mem[pPi + i] := t % B
    have hdiv_eq : (idx / B ^ (B - r)) / B = idx / B ^ (B - (r - 1)) := by
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]; congr 2; wr_omega
    sep_apply (show ((pPi + (r - 1)) ↦ (idx / B ^ (B - r)) % B) *
        Assn.list (pPi + r) (decodeSuffix B idx r) =
        Assn.list (pPi + (r - 1)) (decodeSuffix B idx (r - 1)) by
      rw [decodeSuffix_pred B idx hr_pos hinv, Assn.list_cons]
      congr 2; wr_omega)
    sep_step -- t := t / B
  · have hr0 : r = 0 := by wr_omega
    subst hr0
    sep_apply (Assn.block_zero pPi)
    sep_apply (show Assn.list (pPi + 0) (decodeSuffix B idx 0) =
        Assn.list pPi (localColDigits ℓ (hornerDecodeLocalCol ℓ idx)) by
      rw [Nat.add_zero, decodeSuffix_zero])
    sep_step -- return 0

end WramWitDecodePi

/-! ## Section 2: Linear Search in a List (`witIdxInSorted`, `O(len + 1)`) -/

section WramWitIdxInSorted

/-- Finds the first index `i < len` with `pArr[i] = v`, or returns `len` if absent. -/
wram_def witIdxInSorted (pArr, len, v) {
  i := 0
  while i < len {
    x := mem[pArr + i]
    if x == v {
      return i
    }
    i := i + 1
  }
  return len
}

def witIdxInSortedSpec (ws : ℕ) : Spec (List ℕ × ℕ) where
  pre := fun (xs, v) args =>
    ⨆ pArr : ℕ,
      ⌜args = [pArr, xs.length, v] ∧ xs.length + 16 < 2 ^ ws ∧ v < 2 ^ ws⌝ *
      Assn.list pArr xs
  post := fun (xs, v) args o =>
    ⨆ pArr : ℕ,
      ⌜args = [pArr, xs.length, v] ∧
        o = if v ∈ xs then natIdxOf v xs else xs.length⌝ *
      Assn.list pArr xs

private lemma natIdxOf_drop_eq (v : ℕ) (xs : List ℕ) :
    ∀ k (hk : k ≤ xs.length), (∀ j (hj : j < k), xs[j]'(by wr_omega) ≠ v) →
      (if v ∈ xs then natIdxOf v xs else xs.length) =
        k + if v ∈ xs.drop k then natIdxOf v (xs.drop k) else (xs.drop k).length := by
  induction xs with
  | nil =>
    intro k hk _
    have : k = 0 := by simp at hk; wr_omega
    subst this; simp
  | cons a as ih =>
    intro k hk hno
    cases k with
    | zero => simp
    | succ k' =>
      have ha : a ≠ v := hno 0 (by wr_omega)
      have hne : v ≠ a := ha.symm
      have hsub := ih k' (by simp at hk; wr_omega) (fun j hj => hno (j + 1) (by wr_omega))
      simp only [List.mem_cons, hne, false_or, natIdxOf, ↓reduceIte, List.length_cons,
        List.drop_succ_cons]
      by_cases hmem : v ∈ as
      · simp only [hmem, ↓reduceIte] at hsub ⊢; wr_omega
      · simp only [hmem, ↓reduceIte] at hsub ⊢; wr_omega

private def NotFoundBefore (xs : List ℕ) (v k : ℕ) : Prop :=
  k ≤ xs.length ∧ ∀ j, j < k → xs.getD j 0 ≠ v

theorem witIdxInSorted_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some witIdxInSorted) :
    Meets ws prog f ((witIdxInSortedSpec ws).withCost fun (xs, _) _ => 45 * xs.length + 25) := by
  sep_enter ⟨xs, v⟩ with hws hv
  sep_words
  have hpA_end : 0 < xs.length → pArr + xs.length ≤ 2 ^ ws := fun hpos =>
    hwords (List.ne_nil_of_length_pos hpos)
  have h1 : 1 < 2 ^ ws := by wr_omega
  sep_step -- i := 0
  sep_while (fun st : ℕ × ℕ =>
    let k := st.1
    (⟨[pArr, xs.length, v, k, st.2],
      NotFoundBefore xs v k,
      45 * (xs.length - k) + 12,
      [Assn.list pArr xs]⟩ : SInv))
    (fun st => xs.length - st.1)
    from (0, 0) with st
  · rcases st with ⟨k, _⟩
    dsimp only at hinv hcond ⊢
    obtain ⟨hk_le, hno⟩ := hinv
    have hk_lt : k < xs.length := by wr_omega
    have hpA_k : pArr + k < 2 ^ ws := by have := hpA_end (by wr_omega); wr_omega
    sep_step -- x := mem[pArr + i]
    sep_step -- if x == v
    · have hdrop : xs.drop k = xs[k]'hk_lt :: xs.drop (k + 1) := List.drop_eq_getElem_cons hk_lt
      have hno' : ∀ j (hj : j < k), xs[j]'(by wr_omega) ≠ v := fun j hj => by
        have := hno j hj; rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this
      have hres : (if v ∈ xs then natIdxOf v xs else xs.length) = k := by
        rw [natIdxOf_drop_eq v xs k (by wr_omega) hno', hdrop]
        simp only [List.mem_cons, show v = xs[k]'hk_lt by wr_omega, true_or, ↓reduceIte, natIdxOf,
          Nat.add_zero]
      sep_step -- return i
    · have hno' : NotFoundBefore xs v (k + 1) := by
        refine ⟨by wr_omega, fun j hj => ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjk | rfl
        · exact hno j hjk
        · rw [List.getD_eq_getElem _ _ hk_lt]; wr_omega
      sep_step -- skip
      sep_step -- i := i + 1
  · rcases st with ⟨k, _⟩
    dsimp only at hinv hcond ⊢
    obtain ⟨hk_le, hno⟩ := hinv
    have hk_eq : k = xs.length := by wr_omega
    subst hk_eq
    have hno' : ∀ j (hj : j < xs.length), xs[j]'hj ≠ v := fun j hj => by
      have := hno j hj; rwa [List.getD_eq_getElem _ _ hj] at this
    have hres : (if v ∈ xs then natIdxOf v xs else xs.length) = xs.length := by
      rw [natIdxOf_drop_eq v xs xs.length le_rfl hno']; simp
    sep_step -- return len

end WramWitIdxInSorted

/-! ## Section 3: Exact `hornerChildLt` Comparator (`witChildLt`, `O(k + P * (1 + Q) + 1)`) -/

section WramWitChildLt

/-- Compares two flat child encodings `(pAdhZ, kZ, pStateZ)` and `(pAdhY, kY, pStateY)` under
the exact `hornerChildLt` order, returning `1` iff `hornerChildLt (Z, q₂) (Y, q₁) = true`. -/
wram_def witChildLt (pAdhZ, kZ, pStateZ, pAdhY, kY, pStateY, P, Q, n) {
  if kZ < kY {
    return 1
  }
  if kY < kZ {
    return 0
  }
  i := 0
  while i < kZ {
    a := mem[pAdhZ + i]
    b := mem[pAdhY + i]
    if a < b {
      return 1
    }
    if b < a {
      return 0
    }
    i := i + 1
  }
  i := 0
  while i < P {
    a := mem[pStateZ + i]
    b := mem[pStateY + i]
    if a < b {
      return 1
    }
    if b < a {
      return 0
    }
    i := i + 1
  }
  tot := P * Q
  i := 0
  while i < tot {
    a := mem[pStateZ + P + i]
    b := mem[pStateY + P + i]
    if a == b {
      i := i + 1
    } else {
      if a == n {
        return 1
      }
      if b == n {
        return 0
      }
      if a < b {
        return 1
      }
      return 0
    }
  }
  return 0
}

private lemma listNatLt_append_of_eq_len {a₁ a₂ b₁ b₂ : List ℕ} (hlen : a₁.length = a₂.length) :
    listNatLt (a₁ ++ b₁) (a₂ ++ b₂) =
      if a₁ = a₂ then listNatLt b₁ b₂ else listNatLt a₁ a₂ := by
  induction a₁ generalizing a₂ with
  | nil =>
    cases a₂ with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases a₂ with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.cons_append, listNatLt, List.cons.injEq]
      by_cases hxy : x < y
      · simp [hxy, Nat.ne_of_lt hxy]
      · by_cases hyx : y < x
        · simp [hxy, hyx, Nat.ne_of_gt hyx]
        · have heq : x = y := by wr_omega
          subst heq
          simp only [lt_irrefl, ↓reduceIte, true_and]
          exact ih (by simp at hlen; exact hlen)

private lemma listNatLt_drop_eq {xs ys : List ℕ} (hlen : xs.length = ys.length) :
    ∀ k (_hk : k ≤ xs.length), (∀ j, j < k → xs.getD j 0 = ys.getD j 0) →
      listNatLt xs ys = listNatLt (xs.drop k) (ys.drop k) := by
  induction xs generalizing ys with
  | nil =>
    intro k hk _
    have : k = 0 := by simp at hk; wr_omega
    subst this; cases ys <;> simp at hlen ⊢
  | cons a as ih =>
    cases ys with
    | nil => intro _ _ _; simp at hlen
    | cons b bs =>
      intro k hk heq
      cases k with
      | zero => rfl
      | succ k' =>
        have hab : a = b := by simpa [List.getD] using heq 0 (by wr_omega)
        subst hab
        simp only [listNatLt, lt_irrefl, ↓reduceIte, List.drop_succ_cons]
        exact ih (by simp at hlen; exact hlen) k' (by simp at hk; wr_omega)
          (fun j hj => by simpa [List.getD] using heq (j + 1) (by wr_omega))

private lemma optNatKey_lt_iff {n : ℕ} {x y : Option ℕ}
    (hx : ∀ a, x = some a → a < n) (hy : ∀ b, y = some b → b < n) :
    listNatLt (optNatKey x) (optNatKey y) =
      let a := encodeOptWit n x
      let b := encodeOptWit n y
      if a = b then false else if a = n then true else if b = n then false else decide (a < b) := by
  cases x with
  | none =>
    cases y with
    | none => simp [optNatKey, listNatLt, encodeOptWit]
    | some b =>
      have hb := hy b rfl
      simp [optNatKey, listNatLt, encodeOptWit, Nat.ne_of_gt hb]
  | some a =>
    have ha := hx a rfl
    cases y with
    | none => simp [optNatKey, listNatLt, encodeOptWit, Nat.ne_of_lt ha]
    | some b =>
      have hb := hy b rfl
      simp only [optNatKey, listNatLt, encodeOptWit, lt_irrefl, ↓reduceIte,
        Nat.ne_of_lt ha, Nat.ne_of_lt hb]
      by_cases hab : a = b
      · subst hab; simp
      · by_cases hlt : a < b
        · simp [hab, hlt]
        · have hgt : b < a := by wr_omega
          simp [hab, hlt, hgt]

private lemma encodeOptWit_eq_iff {n : ℕ} {x y : Option ℕ}
    (hx : ∀ a, x = some a → a < n) (hy : ∀ b, y = some b → b < n) :
    encodeOptWit n x = encodeOptWit n y ↔ x = y := by
  cases x <;> cases y <;> simp [encodeOptWit]
  · intro h; have := hy _ rfl; wr_omega
  · intro h; have := hx _ rfl; wr_omega

/-- Flat witness-slice comparison matching the fourth segment of `hornerChildKey`. -/
private lemma witSlice_listNatLt_iff {ℓ n Q : ℕ}
    (q₁ q₂ : WitnessStateOf ℓ Q)
    (hq₁ : ∀ π t a, q₁.wit π t = some a → a < n)
    (hq₂ : ∀ π t a, q₂.wit π t = some a → a < n) :
    let w₁ := (hornerLocalCols ℓ).flatMap fun π => (List.finRange Q).map fun s => encodeOptWit n (q₁.wit π s)
    let w₂ := (hornerLocalCols ℓ).flatMap fun π => (List.finRange Q).map fun s => encodeOptWit n (q₂.wit π s)
    let k₁ := (hornerLocalCols ℓ).flatMap fun π => (List.finRange Q).flatMap fun s => optNatKey (q₁.wit π s)
    let k₂ := (hornerLocalCols ℓ).flatMap fun π => (List.finRange Q).flatMap fun s => optNatKey (q₂.wit π s)
    listNatLt k₁ k₂ =
      match (List.range w₁.length).find? fun i => decide (w₁.getD i 0 ≠ w₂.getD i 0) with
      | none => false
      | some i =>
        let a := w₁.getD i 0
        let b := w₂.getD i 0
        if a = n then true else if b = n then false else decide (a < b) := by
  intro w₁ w₂ k₁ k₂
  have hgen : ∀ (os₁ os₂ : List (Option ℕ)),
      os₁.length = os₂.length →
      (∀ x ∈ os₁, ∀ a, x = some a → a < n) →
      (∀ y ∈ os₂, ∀ b, y = some b → b < n) →
      listNatLt (os₁.flatMap optNatKey) (os₂.flatMap optNatKey) =
        let e₁ := os₁.map (encodeOptWit n)
        let e₂ := os₂.map (encodeOptWit n)
        match (List.range e₁.length).find? fun i => decide (e₁.getD i 0 ≠ e₂.getD i 0) with
        | none => false
        | some i =>
          let a := e₁.getD i 0
          let b := e₂.getD i 0
          if a = n then true else if b = n then false else decide (a < b) := by
    intro os₁
    induction os₁ with
    | nil =>
      intro os₂ hlen _ _
      cases os₂ with
      | nil => simp [listNatLt]
      | cons _ _ => simp at hlen
    | cons x xs ih =>
      intro os₂ hlen hx hy
      cases os₂ with
      | nil => simp at hlen
      | cons y ys =>
        have hx0 := hx x List.mem_cons_self
        have hy0 := hy y List.mem_cons_self
        simp only [List.flatMap_cons, List.map_cons, List.length_cons]
        rw [listNatLt_append_of_eq_len (by cases x <;> cases y <;> rfl)]
        rw [List.range_succ_eq_map, List.find?_cons]
        simp only [List.getD_cons_zero]
        by_cases heq : encodeOptWit n x = encodeOptWit n y
        · have hxy : x = y := (encodeOptWit_eq_iff hx0 hy0).mp heq
          subst hxy
          simp only [↓reduceIte, ne_eq, not_true_eq_false, decide_false]
          have hsub := ih ys (by simp at hlen; exact hlen)
            (fun u hu => hx u (List.mem_cons_of_mem _ hu))
            (fun u hu => hy u (List.mem_cons_of_mem _ hu))
          rw [hsub]
          have hfind : ((List.range (xs.map (encodeOptWit n)).length).map Nat.succ).find?
              (fun i => decide ((encodeOptWit n x :: xs.map (encodeOptWit n)).getD i 0 ≠
                (encodeOptWit n x :: ys.map (encodeOptWit n)).getD i 0)) =
              ((List.range (xs.map (encodeOptWit n)).length).find?
                (fun a => decide ((xs.map (encodeOptWit n)).getD a 0 ≠
                  (ys.map (encodeOptWit n)).getD a 0))).map Nat.succ := by
            rw [List.find?_map]; congr 1
          rw [hfind]
          dsimp only
          cases (List.range (xs.map (encodeOptWit n)).length).find?
              (fun a => decide ((xs.map (encodeOptWit n)).getD a 0 ≠ (ys.map (encodeOptWit n)).getD a 0)) with
          | none => rfl
          | some i => simp [List.getD]
        · have hne : optNatKey x ≠ optNatKey y := fun h => heq (congrArg (encodeOptWit n) (optNatKey_injective h))
          simp only [hne, ↓reduceIte, ne_eq, heq, not_false_eq_true, decide_true]
          rw [optNatKey_lt_iff hx0 hy0]
          simp [heq]
  let os₁ : List (Option ℕ) := (hornerLocalCols ℓ).flatMap fun π => (List.finRange Q).map fun s => q₁.wit π s
  let os₂ : List (Option ℕ) := (hornerLocalCols ℓ).flatMap fun π => (List.finRange Q).map fun s => q₂.wit π s
  have hfm_fm : ∀ {α β γ : Type} (L : List α) (f : α → List β) (g : β → List γ),
      (L.flatMap f).flatMap g = L.flatMap (fun a => (f a).flatMap g) := by
    intro α β γ L f g; induction L with
    | nil => rfl
    | cons a as ih => simp [List.flatMap_cons, List.flatMap_append, ih]
  have h1 : os₁.flatMap optNatKey = k₁ := by
    simp [os₁, k₁, hfm_fm, List.flatMap_map]
  have h2 : os₂.flatMap optNatKey = k₂ := by
    simp [os₂, k₂, hfm_fm, List.flatMap_map]
  have he1 : os₁.map (encodeOptWit n) = w₁ := by
    simp [os₁, w₁, List.map_flatMap, List.map_map]; rfl
  have he2 : os₂.map (encodeOptWit n) = w₂ := by
    simp [os₂, w₂, List.map_flatMap, List.map_map]; rfl
  have hlen : os₁.length = os₂.length := by
    have hfl : ∀ (q : WitnessStateOf ℓ Q) (L : List (LocalCol ℓ)),
        (L.flatMap fun π => (List.finRange Q).map fun s => q.wit π s).length = L.length * Q := by
      intro q L; induction L with
      | nil => simp
      | cons _ _ ih => simp [List.flatMap_cons, ih]; ring
    simp [os₁, os₂, hfl]
  rw [← h1, ← h2]
  have h := hgen os₁ os₂ hlen
    (fun x hx => by
      simp only [os₁, List.mem_flatMap, List.mem_map] at hx
      rcases hx with ⟨π, _, s, _, rfl⟩; exact hq₁ π s)
    (fun y hy => by
      simp only [os₂, List.mem_flatMap, List.mem_map] at hy
      rcases hy with ⟨π, _, s, _, rfl⟩; exact hq₂ π s)
  simpa only [he1, he2] using h

structure WitChildLtIn where
  ℓ : ℕ
  n : ℕ
  Q : ℕ
  Z : Finset ℕ
  Y : Finset ℕ
  qZ : WitnessStateOf ℓ Q
  qY : WitnessStateOf ℓ Q

def witChildLtSpec (ws : ℕ) : Spec WitChildLtIn where
  pre := fun d args =>
    ⨆ (pAdhZ : ℕ) (pStateZ : ℕ) (pAdhY : ℕ) (pStateY : ℕ),
      let P := localColCount d.ℓ
      ⌜args = [pAdhZ, d.Z.card, pStateZ, pAdhY, d.Y.card, pStateY, P, d.Q, d.n] ∧
        (∀ π t a, d.qZ.wit π t = some a → a < d.n) ∧
        (∀ π t a, d.qY.wit π t = some a → a < d.n) ∧
        d.Z.card + d.Y.card + P * (1 + d.Q) + d.n + 16 < 2 ^ ws⌝ *
      Assn.list pAdhZ (d.Z.sort (· ≤ ·)) *
      Assn.list pAdhY (d.Y.sort (· ≤ ·)) *
      Assn.list pStateZ (encodeWitState d.ℓ d.n d.Q d.qZ) *
      Assn.list pStateY (encodeWitState d.ℓ d.n d.Q d.qY)
  post := fun d args o =>
    ⨆ (pAdhZ : ℕ) (pStateZ : ℕ) (pAdhY : ℕ) (pStateY : ℕ),
      let P := localColCount d.ℓ
      ⌜args = [pAdhZ, d.Z.card, pStateZ, pAdhY, d.Y.card, pStateY, P, d.Q, d.n] ∧
        o = if hornerChildLt (d.Z, d.qZ) (d.Y, d.qY) then 1 else 0⌝ *
      Assn.list pAdhZ (d.Z.sort (· ≤ ·)) *
      Assn.list pAdhY (d.Y.sort (· ≤ ·)) *
      Assn.list pStateZ (encodeWitState d.ℓ d.n d.Q d.qZ) *
      Assn.list pStateY (encodeWitState d.ℓ d.n d.Q d.qY)

private def PrefixEq (xs ys : List ℕ) (n k : ℕ) : Prop :=
  k ≤ n ∧ ∀ j, j < k → xs.getD j 0 = ys.getD j 0

set_option maxHeartbeats 1200000 in
theorem witChildLt_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some witChildLt) :
    Meets ws prog f ((witChildLtSpec ws).withCost fun d _ =>
      80 * d.Z.card + 80 * localColCount d.ℓ + 100 * (localColCount d.ℓ * d.Q) + 120) := by
  sep_enter d with hqZ hqY hws_all
  sep_words
  rcases d with ⟨ℓ, n, Q, Z, Y, qZ, qY⟩
  dsimp only at hqZ hqY hws_all ⊢
  wr_set P := localColCount ℓ
  wr_set zL := Z.sort (· ≤ ·)
  wr_set yL := Y.sort (· ≤ ·)
  wr_set bZ := (hornerLocalCols ℓ).map fun π => (qZ.base π).1
  wr_set bY := (hornerLocalCols ℓ).map fun π => (qY.base π).1
  wr_set wZ := (hornerLocalCols ℓ).flatMap fun π => (List.finRange Q).map fun s => encodeOptWit n (qZ.wit π s)
  wr_set wY := (hornerLocalCols ℓ).flatMap fun π => (List.finRange Q).map fun s => encodeOptWit n (qY.wit π s)
  have h1 : 1 < 2 ^ ws := by wr_omega
  have hzL_len : zL.length = Z.card := Finset.length_sort _
  have hyL_len : yL.length = Y.card := Finset.length_sort _
  have hbZ_len : bZ.length = P := by simp [bZ, hornerLocalCols, P]
  have hbY_len : bY.length = P := by simp [bY, hornerLocalCols, P]
  have hP_pos : 0 < P := Nat.pow_pos (Nat.succ_pos ℓ)
  have hpZ_end : 0 < Z.card → pAdhZ + Z.card ≤ 2 ^ ws := fun hpos => by
    have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpY_end : 0 < Y.card → pAdhY + Y.card ≤ 2 ^ ws := fun hpos => by
    have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hsZ_end : pStateZ + P * (1 + Q) ≤ 2 ^ ws := by
    have hlen := encodeWitState_length ℓ n Q qZ
    have := hwords_3 (List.ne_nil_of_length_pos (by rw [hlen]; exact Nat.mul_pos hP_pos (by wr_omega)))
    rw [hlen] at this; exact this
  have hsY_end : pStateY + P * (1 + Q) ≤ 2 ^ ws := by
    have hlen := encodeWitState_length ℓ n Q qY
    have := hwords_4 (List.ne_nil_of_length_pos (by rw [hlen]; exact Nat.mul_pos hP_pos (by wr_omega)))
    rw [hlen] at this; exact this
  have hP_le : P ≤ P * (1 + Q) := Nat.le_mul_of_pos_right P (by wr_omega)
  have hPQ_eq : P + P * Q = P * (1 + Q) := by ring
  have hwZ_len : wZ.length = P * Q := by
    have := encodeWitState_length ℓ n Q qZ
    unfold encodeWitState at this
    rw [List.length_append] at this
    change bZ.length + wZ.length = P * (1 + Q) at this
    rw [hbZ_len] at this; wr_nlinarith
  have hwY_len : wY.length = P * Q := by
    have := encodeWitState_length ℓ n Q qY
    unfold encodeWitState at this
    rw [List.length_append] at this
    change bY.length + wY.length = P * (1 + Q) at this
    rw [hbY_len] at this; wr_nlinarith
  have hPQ_ws : P * Q < 2 ^ ws := by
    have : P * Q ≤ P * (1 + Q) := Nat.mul_le_mul_left P (by wr_omega)
    wr_omega
  sep_step -- if kZ < kY
  · have hlt : hornerChildLt (Z, qZ) (Y, qY) = true := by
      unfold hornerChildLt hornerChildKey
      simp [listNatLt, hcond]
    sep_step -- return 1
  · sep_step -- skip
    sep_step -- if kY < kZ
    · have hgt : hornerChildLt (Z, qZ) (Y, qY) = false := by
        unfold hornerChildLt hornerChildKey
        simp [listNatLt, show ¬ Z.card < Y.card by wr_omega, hcond_1]
      sep_step -- return 0
    · sep_step -- skip
      have hcard_eq : Z.card = Y.card := by wr_omega
      have hkey_tail : hornerChildLt (Z, qZ) (Y, qY) =
          if zL = yL then
            if bZ = bY then
              listNatLt
                ((hornerLocalCols ℓ).flatMap fun π => (List.finRange Q).flatMap fun s => optNatKey (qZ.wit π s))
                ((hornerLocalCols ℓ).flatMap fun π => (List.finRange Q).flatMap fun s => optNatKey (qY.wit π s))
            else listNatLt bZ bY
          else listNatLt zL yL := by
        unfold hornerChildLt hornerChildKey
        simp only [List.append_assoc, List.cons_append, List.nil_append, listNatLt, hcard_eq,
          lt_irrefl, ↓reduceIte]
        rw [listNatLt_append_of_eq_len (by change zL.length = yL.length; wr_omega)]
        change (if zL = yL then listNatLt (bZ ++ _) (bY ++ _) else listNatLt zL yL) = _
        by_cases hzy : zL = yL
        · simp only [hzy, ↓reduceIte]
          rw [listNatLt_append_of_eq_len (by wr_omega)]
        · simp [hzy]
      sep_step -- i := 0
      -- Loop 1: compare zL vs yL
      sep_while (fun st : ℕ × ℕ × ℕ =>
        let k := st.1
        (⟨[pAdhZ, Z.card, pStateZ, pAdhY, Y.card, pStateY, P, Q, n, k, st.2.1, st.2.2, 0],
          PrefixEq zL yL Z.card k,
          80 * (Z.card - k) + 80 * P + 100 * (P * Q) + 80,
          [Assn.list pAdhZ zL, Assn.list pAdhY yL,
           Assn.list pStateZ (encodeWitState ℓ n Q qZ), Assn.list pStateY (encodeWitState ℓ n Q qY)]⟩ : SInv))
        (fun st => Z.card - st.1)
        from (0, 0, 0) with st
      · rcases st with ⟨k, _, _⟩
        dsimp only at hinv hcond_2 ⊢
        obtain ⟨hk_le, heq_pre⟩ := hinv
        have hk_lt : k < Z.card := by wr_omega
        sep_step -- a
        sep_step -- b
        sep_step -- if a < b
        · have hne : zL ≠ yL := fun h => by
            have := congrArg (fun l => l.getD k 0) h
            simp [show k < zL.length by wr_omega, show k < yL.length by wr_omega] at this
            wr_omega
          have hdz : zL.drop k = zL[k]'(by wr_omega) :: zL.drop (k + 1) := List.drop_eq_getElem_cons (by wr_omega)
          have hdy : yL.drop k = yL[k]'(by wr_omega) :: yL.drop (k + 1) := List.drop_eq_getElem_cons (by wr_omega)
          have hlt_zy : listNatLt zL yL = true := by
            rw [listNatLt_drop_eq (by wr_omega) k (by wr_omega) heq_pre, hdz, hdy]
            simp [listNatLt, hcond_3]
          have hres : (if hornerChildLt (Z, qZ) (Y, qY) = true then 1 else 0) = 1 := by
            rw [hkey_tail]; simp [hne, hlt_zy]
          sep_step -- return 1
        · sep_step -- skip
          sep_step -- if b < a
          · have hne : zL ≠ yL := fun h => by
              have := congrArg (fun l => l.getD k 0) h
              simp [show k < zL.length by wr_omega, show k < yL.length by wr_omega] at this
              wr_omega
            have hdz : zL.drop k = zL[k]'(by wr_omega) :: zL.drop (k + 1) := List.drop_eq_getElem_cons (by wr_omega)
            have hdy : yL.drop k = yL[k]'(by wr_omega) :: yL.drop (k + 1) := List.drop_eq_getElem_cons (by wr_omega)
            have hgt_zy : listNatLt zL yL = false := by
              rw [listNatLt_drop_eq (by wr_omega) k (by wr_omega) heq_pre, hdz, hdy]
              simp [listNatLt, show ¬ zL[k]'(by wr_omega) < yL[k]'(by wr_omega) by wr_omega, hcond_4]
            have hres : (if hornerChildLt (Z, qZ) (Y, qY) = true then 1 else 0) = 0 := by
              rw [hkey_tail]; simp [hne, hgt_zy]
            sep_step -- return 0
          · sep_step -- skip
            have heq_pre' : PrefixEq zL yL Z.card (k + 1) := by
              refine ⟨by wr_omega, fun j hj => ?_⟩
              rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjk | rfl
              · exact heq_pre j hjk
              · rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)]; wr_omega
            sep_step -- i := i + 1
      · rcases st with ⟨k, _, _⟩
        dsimp only at hinv hcond_2 ⊢
        obtain ⟨hk_le, heq_zy⟩ := hinv
        have hk_eq : k = Z.card := by wr_omega
        subst hk_eq
        have hzy_eq : zL = yL := List.ext_getElem (by wr_omega) fun j hj1 hj2 => by
          have := heq_zy j (by wr_omega)
          rwa [List.getD_eq_getElem _ _ hj1, List.getD_eq_getElem _ _ hj2] at this
        -- Split `encodeWitState` into `bZ ++ wZ` and `bY ++ wY`!
        sep_apply (show Assn.list pStateZ (encodeWitState ℓ n Q qZ) =
            Assn.list pStateZ bZ * Assn.list (pStateZ + P) wZ by
          unfold encodeWitState; rw [Assn.list_append, show (List.map _ _).length = P from hbZ_len])
        sep_apply (show Assn.list pStateY (encodeWitState ℓ n Q qY) =
            Assn.list pStateY bY * Assn.list (pStateY + P) wY by
          unfold encodeWitState; rw [Assn.list_append, show (List.map _ _).length = P from hbY_len])
        sep_step -- i := 0
        -- Loop 2: compare bZ vs bY
        sep_while (fun st2 : ℕ × ℕ × ℕ =>
          let k := st2.1
          (⟨[pAdhZ, Z.card, pStateZ, pAdhY, Y.card, pStateY, P, Q, n, k, st2.2.1, st2.2.2, 0],
            PrefixEq bZ bY P k,
            80 * (P - k) + 100 * (P * Q) + 55,
            [Assn.list pAdhZ zL, Assn.list pAdhY yL,
             Assn.list pStateZ bZ, Assn.list (pStateZ + P) wZ,
             Assn.list pStateY bY, Assn.list (pStateY + P) wY]⟩ : SInv))
          (fun st2 => P - st2.1)
          from (0, _, _) with st2
        · rcases st2 with ⟨k, _, _⟩
          dsimp only at hinv hcond_3 ⊢
          obtain ⟨hk_le, heq_pre⟩ := hinv
          have hk_lt : k < P := by wr_omega
          sep_step -- a
          sep_step -- b
          sep_step -- if a < b
          · have hne : bZ ≠ bY := fun h => by
              have := congrArg (fun l => l.getD k 0) h
              simp [show k < bZ.length by wr_omega, show k < bY.length by wr_omega] at this
              wr_omega
            have hdz : bZ.drop k = bZ[k]'(by wr_omega) :: bZ.drop (k + 1) := List.drop_eq_getElem_cons (by wr_omega)
            have hdy : bY.drop k = bY[k]'(by wr_omega) :: bY.drop (k + 1) := List.drop_eq_getElem_cons (by wr_omega)
            have hlt_b : listNatLt bZ bY = true := by
              rw [listNatLt_drop_eq (by wr_omega) k (by wr_omega) heq_pre, hdz, hdy]
              simp [listNatLt, hcond_4]
            have hres : (if hornerChildLt (Z, qZ) (Y, qY) = true then 1 else 0) = 1 := by
              rw [hkey_tail]; simp [hzy_eq, hne, hlt_b]
            sep_apply (show Assn.list pStateZ bZ * Assn.list (pStateZ + P) wZ =
                Assn.list pStateZ (encodeWitState ℓ n Q qZ) by
              unfold encodeWitState; rw [Assn.list_append, show (List.map _ _).length = P from hbZ_len])
            sep_apply (show Assn.list pStateY bY * Assn.list (pStateY + P) wY =
                Assn.list pStateY (encodeWitState ℓ n Q qY) by
              unfold encodeWitState; rw [Assn.list_append, show (List.map _ _).length = P from hbY_len])
            sep_step -- return 1
          · sep_step -- skip
            sep_step -- if b < a
            · have hne : bZ ≠ bY := fun h => by
                have := congrArg (fun l => l.getD k 0) h
                simp [show k < bZ.length by wr_omega, show k < bY.length by wr_omega] at this
                wr_omega
              have hdz : bZ.drop k = bZ[k]'(by wr_omega) :: bZ.drop (k + 1) := List.drop_eq_getElem_cons (by wr_omega)
              have hdy : bY.drop k = bY[k]'(by wr_omega) :: bY.drop (k + 1) := List.drop_eq_getElem_cons (by wr_omega)
              have hgt_b : listNatLt bZ bY = false := by
                rw [listNatLt_drop_eq (by wr_omega) k (by wr_omega) heq_pre, hdz, hdy]
                simp [listNatLt, show ¬ bZ[k]'(by wr_omega) < bY[k]'(by wr_omega) by wr_omega, hcond_5]
              have hres : (if hornerChildLt (Z, qZ) (Y, qY) = true then 1 else 0) = 0 := by
                rw [hkey_tail]; simp [hzy_eq, hne, hgt_b]
              sep_apply (show Assn.list pStateZ bZ * Assn.list (pStateZ + P) wZ =
                  Assn.list pStateZ (encodeWitState ℓ n Q qZ) by
                unfold encodeWitState; rw [Assn.list_append, show (List.map _ _).length = P from hbZ_len])
              sep_apply (show Assn.list pStateY bY * Assn.list (pStateY + P) wY =
                  Assn.list pStateY (encodeWitState ℓ n Q qY) by
                unfold encodeWitState; rw [Assn.list_append, show (List.map _ _).length = P from hbY_len])
              sep_step -- return 0
            · sep_step -- skip
              have heq_pre' : PrefixEq bZ bY P (k + 1) := by
                refine ⟨by wr_omega, fun j hj => ?_⟩
                rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjk | rfl
                · exact heq_pre j hjk
                · rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)]; wr_omega
              sep_step -- i := i + 1
        · rcases st2 with ⟨k, _, _⟩
          dsimp only at hinv hcond_3 ⊢
          obtain ⟨hk_le, heq_b⟩ := hinv
          have hk_eq : k = P := by wr_omega
          subst hk_eq
          have hb_eq : bZ = bY := List.ext_getElem (by wr_omega) fun j hj1 hj2 => by
            have := heq_b j (by wr_omega)
            rwa [List.getD_eq_getElem _ _ hj1, List.getD_eq_getElem _ _ hj2] at this
          have hws_lt := witSlice_listNatLt_iff qZ qY hqZ hqY
          sep_step -- tot := P * Q
          sep_step -- i := 0
          -- Loop 3: compare wZ vs wY under `optNatKey` order
          sep_while (fun st3 : ℕ × ℕ × ℕ =>
            let k := st3.1
            (⟨[pAdhZ, Z.card, pStateZ, pAdhY, Y.card, pStateY, P, Q, n, k, st3.2.1, st3.2.2, P * Q],
              PrefixEq wZ wY (P * Q) k,
              100 * (P * Q - k) + 30,
              [Assn.list pAdhZ zL, Assn.list pAdhY yL,
               Assn.list pStateZ bZ, Assn.list (pStateZ + P) wZ,
               Assn.list pStateY bY, Assn.list (pStateY + P) wY]⟩ : SInv))
            (fun st3 => P * Q - st3.1)
            from (0, _, _) with st3
          · rcases st3 with ⟨k, _, _⟩
            dsimp only at hinv hcond_4 ⊢
            obtain ⟨hk_le, heq_pre⟩ := hinv
            have hk_lt : k < P * Q := by wr_omega
            sep_step -- a := mem[pStateZ + P + i]
            sep_step -- b := mem[pStateY + P + i]
            sep_step -- if a == b
            · have heq_pre' : PrefixEq wZ wY (P * Q) (k + 1) := by
                refine ⟨by wr_omega, fun j hj => ?_⟩
                rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjk | rfl
                · exact heq_pre j hjk
                · rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)]; wr_omega
              sep_step -- i := i + 1
            · have hfind_k : (List.range wZ.length).find? (fun i => decide (wZ.getD i 0 ≠ wY.getD i 0)) = some k := by
                rw [List.find?_eq_some_iff_append]
                refine ⟨by simp [show k < wZ.length by wr_omega, show k < wY.length by wr_omega]; wr_omega,
                  List.range k, (List.range (wZ.length - (k + 1))).map (· + (k + 1)), ?_, ?_⟩
                · conv_lhs => rw [show wZ.length = k + (1 + (wZ.length - (k + 1))) by wr_omega]
                  rw [List.range_add, List.range_add]
                  simp [List.range_one, List.map_map]
                  intro a _; wr_omega
                · intro j hj
                  have hj_lt : j < k := List.mem_range.mp hj
                  rw [heq_pre j hj_lt]; simp
              have hres_eq : hornerChildLt (Z, qZ) (Y, qY) =
                  let a := wZ[k]'(by wr_omega)
                  let b := wY[k]'(by wr_omega)
                  if a = n then true else if b = n then false else decide (a < b) := by
                rw [hkey_tail, hzy_eq, hb_eq, hws_lt, hfind_k]
                simp only [↓reduceIte]
                change (if wZ.getD k 0 = n then true else if wY.getD k 0 = n then false else decide (wZ.getD k 0 < wY.getD k 0)) = _
                rw [List.getD_eq_getElem _ _ (show k < wZ.length by wr_omega),
                  List.getD_eq_getElem _ _ (show k < wY.length by wr_omega)]
              sep_apply (show Assn.list pStateZ bZ * Assn.list (pStateZ + P) wZ =
                  Assn.list pStateZ (encodeWitState ℓ n Q qZ) by
                unfold encodeWitState; rw [Assn.list_append, show (List.map _ _).length = P from hbZ_len])
              sep_apply (show Assn.list pStateY bY * Assn.list (pStateY + P) wY =
                  Assn.list pStateY (encodeWitState ℓ n Q qY) by
                unfold encodeWitState; rw [Assn.list_append, show (List.map _ _).length = P from hbY_len])
              sep_step -- if a == n
              · have : (if hornerChildLt (Z, qZ) (Y, qY) = true then 1 else 0) = 1 := by
                  rw [hres_eq]; simp [hcond_6]
                sep_step
              · sep_step -- skip
                sep_step -- if b == n
                · have : (if hornerChildLt (Z, qZ) (Y, qY) = true then 1 else 0) = 0 := by
                    rw [hres_eq]; simp [show wZ[k]'(by wr_omega) ≠ n by wr_omega, hcond_7]
                  sep_step
                · sep_step -- skip
                  sep_step -- if a < b
                  · have : (if hornerChildLt (Z, qZ) (Y, qY) = true then 1 else 0) = 1 := by
                      rw [hres_eq]; simp [show wZ[k]'(by wr_omega) ≠ n by wr_omega,
                        show wY[k]'(by wr_omega) ≠ n by wr_omega, hcond_8]
                    sep_step
                  · have : (if hornerChildLt (Z, qZ) (Y, qY) = true then 1 else 0) = 0 := by
                      rw [hres_eq]; simp [show wZ[k]'(by wr_omega) ≠ n by wr_omega,
                        show wY[k]'(by wr_omega) ≠ n by wr_omega,
                        show ¬ wZ[k]'(by wr_omega) < wY[k]'(by wr_omega) by wr_omega]
                    sep_step -- skip
                    sep_step -- return 0
          · rcases st3 with ⟨k, _, _⟩
            dsimp only at hinv hcond_4 ⊢
            obtain ⟨hk_le, heq_w⟩ := hinv
            have hk_eq : k = P * Q := by wr_omega
            subst hk_eq
            have hfind_none : (List.range wZ.length).find? (fun i => decide (wZ.getD i 0 ≠ wY.getD i 0)) = none := by
              rw [List.find?_eq_none]
              intro j hj
              have hj_lt : j < P * Q := by rw [List.mem_range, hwZ_len] at hj; exact hj
              rw [heq_w j hj_lt]; simp
            have hres : (if hornerChildLt (Z, qZ) (Y, qY) = true then 1 else 0) = 0 := by
              rw [hkey_tail, hzy_eq, hb_eq, hws_lt, hfind_none]; simp
            sep_apply (show Assn.list pStateZ bZ * Assn.list (pStateZ + P) wZ =
                Assn.list pStateZ (encodeWitState ℓ n Q qZ) by
              unfold encodeWitState; rw [Assn.list_append, show (List.map _ _).length = P from hbZ_len])
            sep_apply (show Assn.list pStateY bY * Assn.list (pStateY + P) wY =
                Assn.list pStateY (encodeWitState ℓ n Q qY) by
              unfold encodeWitState; rw [Assn.list_append, show (List.map _ _).length = P from hbY_len])
            sep_step -- return 0

end WramWitChildLt

end MinorDecomp.Dyn
