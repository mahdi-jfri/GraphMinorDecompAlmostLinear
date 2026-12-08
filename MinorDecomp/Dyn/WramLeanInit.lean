module

public import MinorDecomp.Dyn.WramLeanBinTree
public import WordRAM.Std.Array

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Array Initialization Helpers for `tdLeanToShallow` (`leanInitMod`)

Three minimal linear-time Word-RAM helpers preparing the binarized tree arrays from
`tdBinarizeTree` for `rcShallowLoop`:
* `tdRemapSentinel`: in-place sentinel remapping `mCap ↦ m` on `pArr[0..m)` (`O(m + 1)`).
* `tdInitRange`: writes `0, 1, ..., m - 1` into `pArr[0..m)` (`O(m + 1)`).
* `tdWidenBagRows`: copies `m` bag rows of width `B0` from `pTopBag` into the first `B0` words
  of each `3 * B0`-wide row of zeroed `pOutBag` (`O(m · (B0 + 1) + 1)`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std
open scoped Classical

section WramLeanInit

/-! ## 1. `tdRemapSentinel` (`O(m + 1)`) -/

/-- In-place remapping of sentinel `mCap` to `m` on `pArr[0..m)`. -/
wram_def tdRemapSentinel (pArr, m, mCap) {
  i := 0
  while i < m {
    v := mem[pArr + i]
    if v == mCap {
      mem[pArr + i] := m
    } else {
      skip
    }
    i := i + 1
  }
  return 0
}

def tdRemapSentinelSpec (ws : ℕ) : Spec (ℕ × ℕ × List ℕ) where
  pre := fun (m, mCap, xs) args =>
    ⨆ (pArr : ℕ),
      ⌜args = [pArr, m, mCap] ∧ xs.length = m ∧
        pArr + m < 2 ^ ws ∧ mCap + m + 16 < 2 ^ ws⌝ *
      Assn.list pArr xs
  post := fun (m, mCap, xs) args _ =>
    ⨆ (pArr : ℕ),
      ⌜args = [pArr, m, mCap]⌝ *
      Assn.list pArr (xs.map fun v => if v = mCap then m else v)

theorem tdRemapSentinel_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some tdRemapSentinel) :
    Meets ws prog f ((tdRemapSentinelSpec ws).withCost fun (m, _, _) _ => 60 * m + 25) := by
  sep_enter ⟨m, mCap, xs⟩ with hlen hpA hws
  sep_words
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  sep_step -- i := 0
  sep_apply (show Assn.list pArr xs =
      Assn.list pArr ((xs.take 0).map fun v => if v = mCap then m else v) *
      Assn.list (pArr + 0) (xs.drop 0) by
    simp [Assn.list])
  sep_while (fun st : ℕ × ℕ =>
    (⟨[pArr, m, mCap, st.1, st.2],
      st.1 ≤ m,
      60 * (m - st.1) + 12,
      [Assn.list pArr ((xs.take st.1).map fun v => if v = mCap then m else v),
       Assn.list (pArr + st.1) (xs.drop st.1)]⟩ : SInv))
    (fun st => m - st.1)
    from (0, 0)
    with ⟨i, v0⟩
  · have hi_lt : i < m := by wr_omega
    have hi_xs : i < xs.length := by wr_omega
    have hdrop : xs.drop i = xs[i]'hi_xs :: xs.drop (i + 1) := List.drop_eq_getElem_cons hi_xs
    sep_apply (show Assn.list (pArr + i) (xs.drop i) =
        (pArr + i ↦ xs[i]'hi_xs) * Assn.list (pArr + i + 1) (xs.drop (i + 1)) by
      rw [hdrop, Assn.list_cons])
    sep_step -- v := mem[pArr + i]
    sep_step -- if v == mCap
    · have heq : xs[i]'hi_xs = mCap := hcond_1
      sep_step -- mem[pArr + i] := m
      sep_apply (show Assn.list pArr ((xs.take i).map fun v => if v = mCap then m else v) *
          (pArr + i ↦ m) =
          Assn.list pArr ((xs.take (i + 1)).map fun v => if v = mCap then m else v) by
        rw [List.take_add_one, List.getElem?_eq_getElem hi_xs, Option.toList_some, List.map_append,
          List.map_cons, List.map_nil, if_pos heq, Assn.list_append, List.length_map,
          List.length_take, Nat.min_eq_left (by wr_omega)]
        simp [Assn.list])
      sep_step -- i := i + 1
    · have hne : xs[i]'hi_xs ≠ mCap := hcond_1
      sep_step -- skip
      sep_apply (show Assn.list pArr ((xs.take i).map fun v => if v = mCap then m else v) *
          (pArr + i ↦ xs[i]'hi_xs) =
          Assn.list pArr ((xs.take (i + 1)).map fun v => if v = mCap then m else v) by
        rw [List.take_add_one, List.getElem?_eq_getElem hi_xs, Option.toList_some, List.map_append,
          List.map_cons, List.map_nil, if_neg hne, Assn.list_append, List.length_map,
          List.length_take, Nat.min_eq_left (by wr_omega)]
        simp [Assn.list])
      sep_step -- i := i + 1
  · have hi_eq : i = m := by wr_omega
    subst i
    have htake : xs.take m = xs := List.take_of_length_le (by wr_omega)
    have hdrop : xs.drop m = [] := List.drop_eq_nil_of_le (by wr_omega)
    rw [htake, hdrop]
    sep_apply (show Assn.list (pArr + m) [] = 1 by rfl)
    sep_step -- return 0

/-! ## 2. `tdInitRange` (`O(m + 1)`) -/

private lemma block_one_eq_iSup_li (p : ℕ) : Assn.block p 1 = ⨆ v, (p ↦ v) := by
  simp only [Assn.block]
  apply le_antisymm
  · rw [iSup_le_iff]; intro l
    rcases l with _ | ⟨v, _ | ⟨w, tl⟩⟩
    · simp only [List.length_nil, Nat.zero_ne_one, Assn.pure_false_mul]; exact bot_le
    · simp only [List.length_cons, List.length_nil, Assn.pure_true, one_mul, Assn.list_cons,
        Assn.list_nil, mul_one]
      exact le_iSup (fun v' => p ↦ v') v
    · simp only [List.length_cons, show tl.length + 1 + 1 ≠ 1 by wr_omega, Assn.pure_false_mul]; exact bot_le
  · rw [iSup_le_iff]; intro v
    exact le_trans (by simp [Assn.list])
      (le_iSup (fun l : List ℕ => ⌜l.length = 1⌝ * Assn.list p l) [v])

/-- Writes `0, 1, ..., m - 1` into `pArr[0..m)`. -/
wram_def tdInitRange (pArr, m) {
  i := 0
  while i < m {
    mem[pArr + i] := i
    i := i + 1
  }
  return 0
}

def tdInitRangeSpec (ws : ℕ) : Spec ℕ where
  pre := fun m args =>
    ⨆ (pArr : ℕ),
      ⌜args = [pArr, m] ∧ pArr + m < 2 ^ ws ∧ m + 16 < 2 ^ ws⌝ *
      Assn.block pArr m
  post := fun m args _ =>
    ⨆ (pArr : ℕ),
      ⌜args = [pArr, m]⌝ *
      Assn.list pArr (List.range m)

theorem tdInitRange_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some tdInitRange) :
    Meets ws prog f ((tdInitRangeSpec ws).withCost fun m _ => 35 * m + 20) := by
  sep_enter m with hpA hws
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  sep_step -- i := 0
  sep_apply (show Assn.block pArr m =
      Assn.list pArr (List.range 0) * Assn.block (pArr + 0) (m - 0) by
    simp)
  sep_while (fun i : ℕ =>
    (⟨[pArr, m, i],
      i ≤ m,
      35 * (m - i) + 12,
      [Assn.list pArr (List.range i), Assn.block (pArr + i) (m - i)]⟩ : SInv))
    (fun i => m - i)
    from 0
    with i
  · have hi_lt : i < m := by wr_omega
    sep_apply (show Assn.block (pArr + i) (m - i) =
        Assn.block (pArr + i) 1 * Assn.block (pArr + i + 1) (m - i - 1) by
      rw [← Assn.block_add]; congr 1; wr_omega)
    sep_apply (block_one_eq_iSup_li (pArr + i))
    sep_step -- mem[pArr + i] := i
    sep_apply (show Assn.list pArr (List.range i) * (pArr + i ↦ i) =
        Assn.list pArr (List.range (i + 1)) by
      rw [List.range_succ, Assn.list_append, List.length_range]; simp [Assn.list])
    sep_apply (show Assn.block (pArr + i + 1) (m - i - 1) =
        Assn.block (pArr + (i + 1)) (m - (i + 1)) by congr 1 <;> wr_omega)
    sep_step -- i := i + 1
  · have hi_eq : i = m := by wr_omega
    subst i
    sep_apply (show Assn.block (pArr + m) (m - m) = 1 by rw [Nat.sub_self]; exact Assn.block_zero _)
    sep_step -- return 0

/-! ## 3. `tdWidenBagRows` (`O(m · (B0 + 1) + 1)`) -/

/-- Pure widened bag-table model: row `i` is `flatRow topBag B0 i ++ replicate (2 * B0) 0`. -/
def widenBagRowsModel (topBag : List ℕ) (B0 : ℕ) : ℕ → List ℕ
  | 0 => []
  | i + 1 => widenBagRowsModel topBag B0 i ++ (flatRow topBag B0 i ++ List.replicate (2 * B0) 0)

lemma widenBagRowsModel_length {topBag : List ℕ} {m B0 : ℕ} (hlen : topBag.length = m * B0) :
    ∀ k ≤ m, (widenBagRowsModel topBag B0 k).length = k * (3 * B0)
  | 0, _ => by simp [widenBagRowsModel]
  | k + 1, hk => by
    simp only [widenBagRowsModel, List.length_append, List.length_replicate,
      widenBagRowsModel_length hlen k (by wr_omega)]
    have hrow : (flatRow topBag B0 k).length = B0 := by
      unfold flatRow; rw [List.length_take, List.length_drop, hlen]
      have : (k + 1) * B0 ≤ m * B0 := Nat.mul_le_mul_right B0 hk
      have : k * B0 + B0 = (k + 1) * B0 := by ring
      wr_omega
    rw [hrow]; ring

lemma flatRow_widenBagRowsModel {topBag : List ℕ} {m B0 k i : ℕ}
    (hlen : topBag.length = m * B0) (hi : i < k) (hk : k ≤ m) :
    flatRow (widenBagRowsModel topBag B0 k) (3 * B0) i =
      flatRow topBag B0 i ++ List.replicate (2 * B0) 0 := by
  induction k with
  | zero => wr_omega
  | succ k ih =>
    have hpref_len : (widenBagRowsModel topBag B0 k).length = k * (3 * B0) :=
      widenBagRowsModel_length hlen k (by wr_omega)
    have hrow_len : (flatRow topBag B0 k ++ List.replicate (2 * B0) 0).length = 3 * B0 := by
      rw [List.length_append, List.length_replicate]
      unfold flatRow; rw [List.length_take, List.length_drop, hlen]
      have : (k + 1) * B0 ≤ m * B0 := Nat.mul_le_mul_right B0 hk
      have : k * B0 + B0 = (k + 1) * B0 := by ring
      wr_omega
    dsimp only [widenBagRowsModel]
    by_cases hik : i < k
    · unfold flatRow
      rw [List.drop_append_of_le_length (by rw [hpref_len]; exact Nat.mul_le_mul_right _ (by wr_omega)),
        List.take_append_of_le_length (by
          rw [List.length_drop, hpref_len]
          have : (i + 1) * (3 * B0) ≤ k * (3 * B0) := Nat.mul_le_mul_right _ hik
          have : i * (3 * B0) + 3 * B0 = (i + 1) * (3 * B0) := by ring
          wr_omega)]
      exact ih hik (by wr_omega)
    · have hieq : i = k := by wr_omega
      subst hieq
      unfold flatRow at hrow_len ⊢
      rw [List.drop_append, List.drop_eq_nil_of_le (le_of_eq hpref_len),
        List.nil_append, hpref_len, Nat.sub_self, List.drop_zero,
        List.take_of_length_le (le_of_eq hrow_len)]

/-- Copies each of the `m` rows of width `B0` from `pTopBag` into the first `B0` slots of each
`3 * B0`-wide zeroed row in `pOutBag`. -/
wram_def tdWidenBagRows (copyP : ℕ) (pTopBag, pOutBag, m, B0) {
  B3 := 3 * B0
  i := 0
  while i < m {
    _r := copyP(pTopBag + i * B0, pOutBag + i * B3, B0)
    i := i + 1
  }
  return 0
}

def tdWidenBagRowsSpec (ws : ℕ) : Spec (ℕ × ℕ × List ℕ) where
  pre := fun (m, B0, topBag) args =>
    ⨆ (pTopBag : ℕ) (pOutBag : ℕ),
      ⌜args = [pTopBag, pOutBag, m, B0] ∧ topBag.length = m * B0 ∧
        pTopBag + m * B0 < 2 ^ ws ∧ pOutBag + m * (3 * B0) < 2 ^ ws ∧
        m * (3 * B0) + 3 * B0 + m + 16 < 2 ^ ws⌝ *
      Assn.list pTopBag topBag * Assn.list pOutBag (List.replicate (m * (3 * B0)) 0)
  post := fun (m, B0, topBag) args _ =>
    ⨆ (pTopBag : ℕ) (pOutBag : ℕ),
      ⌜args = [pTopBag, pOutBag, m, B0]⌝ *
      Assn.list pTopBag topBag * Assn.list pOutBag (widenBagRowsModel topBag B0 m)

theorem tdWidenBagRows_meets {ws : ℕ} {prog : Program} {f copyP : ℕ} {Kcopy : ℕ}
    (hp : prog.procs[f]? = some (tdWidenBagRows copyP))
    (hcopy : Meets ws prog copyP ((copySpec ws).withCost fun (xs, _) _ => Kcopy * (xs.length + 1))) :
    Meets ws prog f ((tdWidenBagRowsSpec ws).withCost fun (m, B0, _) _ =>
      (Kcopy + 55) * (m * (B0 + 1) + 1)) := by
  sep_enter ⟨m, B0, topBag⟩ with hlen hpT hpO hws
  sep_words
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have h3B_ws : 3 * B0 < 2 ^ ws := by wr_omega
  sep_step -- B3 := 3 * B0
  sep_step -- i := 0
  sep_apply (show Assn.list pOutBag (List.replicate (m * (3 * B0)) 0) =
      Assn.list pOutBag (widenBagRowsModel topBag B0 0) *
      Assn.list (pOutBag + 0 * (3 * B0)) (List.replicate ((m - 0) * (3 * B0)) 0) by
    simp [widenBagRowsModel])
  sep_while (fun i : ℕ =>
    (⟨[pTopBag, pOutBag, m, B0, 3 * B0, i, 0],
      i ≤ m,
      (Kcopy + 55) * ((m - i) * (B0 + 1)) + 15,
      [Assn.list pTopBag topBag,
       Assn.list pOutBag (widenBagRowsModel topBag B0 i),
       Assn.list (pOutBag + i * (3 * B0)) (List.replicate ((m - i) * (3 * B0)) 0)]⟩ : SInv))
    (fun i => m - i)
    from 0
    with i
  · have hi_lt : i < m := by wr_omega
    have hi1_B : (i + 1) * B0 ≤ m * B0 := Nat.mul_le_mul_right B0 hi_lt
    have hi_B_add : i * B0 + B0 = (i + 1) * B0 := by ring
    have hrow_len : (flatRow topBag B0 i).length = B0 := by
      unfold flatRow; rw [List.length_take, List.length_drop, hlen]; wr_omega
    have hsplit_top : topBag = topBag.take (i * B0) ++ flatRow topBag B0 i ++ topBag.drop ((i + 1) * B0) := by
      unfold flatRow
      have h1 : topBag = topBag.take (i * B0) ++ topBag.drop (i * B0) := (List.take_append_drop (i * B0) topBag).symm
      have h2 : topBag.drop (i * B0) = (topBag.drop (i * B0)).take B0 ++ topBag.drop ((i + 1) * B0) := by
        have h := (List.take_append_drop B0 (topBag.drop (i * B0))).symm
        rwa [List.drop_drop, hi_B_add] at h
      rw [List.append_assoc, ← h2]
      exact h1
    have htake_len : (topBag.take (i * B0)).length = i * B0 := by
      rw [List.length_take, hlen, Nat.min_eq_left (by wr_omega)]
    sep_apply (show Assn.list pTopBag topBag =
        Assn.list pTopBag (topBag.take (i * B0)) *
        Assn.list (pTopBag + i * B0) (flatRow topBag B0 i) *
        Assn.list (pTopBag + (i + 1) * B0) (topBag.drop ((i + 1) * B0)) by
      conv_lhs => rw [hsplit_top]
      rw [Assn.list_append, Assn.list_append, List.length_append, htake_len, hrow_len, hi_B_add])
    have hrem_split : (m - i) * (3 * B0) = B0 + (2 * B0 + (m - (i + 1)) * (3 * B0)) := by
      have : m - i = 1 + (m - (i + 1)) := by wr_omega
      rw [this]; ring
    sep_apply (show Assn.list (pOutBag + i * (3 * B0)) (List.replicate ((m - i) * (3 * B0)) 0) =
        Assn.list (pOutBag + i * (3 * B0)) (List.replicate B0 0) *
        Assn.list (pOutBag + i * (3 * B0) + B0) (List.replicate (2 * B0) 0) *
        Assn.list (pOutBag + (i + 1) * (3 * B0)) (List.replicate ((m - (i + 1)) * (3 * B0)) 0) by
      rw [hrem_split, List.replicate_add, List.replicate_add, Assn.list_append, Assn.list_append,
        List.length_replicate, List.length_replicate]
      have : pOutBag + i * (3 * B0) + B0 + 2 * B0 = pOutBag + (i + 1) * (3 * B0) := by ring
      rw [this, mul_assoc])
    have hi_3B_le : i * (3 * B0) ≤ m * (3 * B0) := Nat.mul_le_mul_right _ (by wr_omega)
    have hi_B_le : i * B0 ≤ m * B0 := Nat.mul_le_mul_right _ (by wr_omega)
    have hi_3B_ws : i * (3 * B0) < 2 ^ ws := by wr_omega
    have hi_B_ws : i * B0 < 2 ^ ws := by wr_omega
    have hpO_i : pOutBag + i * (3 * B0) < 2 ^ ws := by wr_omega
    have hpT_i : pTopBag + i * B0 < 2 ^ ws := by wr_omega
    sep_step from (flatRow topBag B0 i, List.replicate B0 0)
    sep_apply (show Assn.list pTopBag (topBag.take (i * B0)) *
        Assn.list (pTopBag + i * B0) (flatRow topBag B0 i) *
        Assn.list (pTopBag + (i + 1) * B0) (topBag.drop ((i + 1) * B0)) =
        Assn.list pTopBag topBag by
      conv_rhs => rw [hsplit_top]
      rw [Assn.list_append, Assn.list_append, List.length_append, htake_len, hrow_len, hi_B_add])
    sep_apply (show Assn.list pOutBag (widenBagRowsModel topBag B0 i) *
        Assn.list (pOutBag + i * (3 * B0)) (flatRow topBag B0 i) *
        Assn.list (pOutBag + i * (3 * B0) + B0) (List.replicate (2 * B0) 0) =
        Assn.list pOutBag (widenBagRowsModel topBag B0 (i + 1)) by
      dsimp only [widenBagRowsModel]
      rw [Assn.list_append, Assn.list_append, widenBagRowsModel_length hlen i (by wr_omega), hrow_len,
        mul_assoc])
    sep_step -- i := i + 1
    · have hsub : m - i = 1 + (m - (i + 1)) := by wr_omega
      have hsubZ : ((m - i : ℕ) : ℤ) * ((B0 : ℤ) + 1) = ((B0 : ℤ) + 1) + ((m - (i + 1) : ℕ) : ℤ) * ((B0 : ℤ) + 1) := by
        rw [hsub]; push_cast; ring
      push_cast; wr_nlinarith
  · have hi_eq : i = m := by wr_omega
    subst i
    rw [Nat.sub_self, Nat.zero_mul, List.replicate_zero]
    sep_apply (show Assn.list (pOutBag + m * (3 * B0)) [] = 1 by rfl)
    sep_step -- return 0

/-- Deterministic Word-RAM module for `tdRemapSentinel`, `tdInitRange`, and `tdWidenBagRows`. -/
def leanInitMod : Module String :=
  ⟨[
    ("tdRemapSentinel", fun _ => tdRemapSentinel),
    ("tdInitRange", fun _ => tdInitRange),
    ("tdWidenBagRows", fun i => tdWidenBagRows (i "copy"))
  ]⟩

theorem leanInitMod_noRand : leanInitMod.NoRand := by
  wram_no_rand

end WramLeanInit

end MinorDecomp.Dyn
