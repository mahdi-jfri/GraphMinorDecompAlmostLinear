module

public import MinorDecomp.Dyn.WramPrefixData
public import WordRAM.Std.Array

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Phase 2a of Refinement Grafting: Sorted Interface Computation (`WramRefineGraftComp1`)

Computes for every component `cid < numComps` (both unblocked components `C` of `H - X` and
isolated blockages `b` with `adhesion(b) ⊆ X`) its strictly sorted, deduplicated interface
`iface[cid] ⊆ X` of length `≤ B` in flat storage `pIface[cid * B .. cid * B + ifaceLen[cid])`:

* `refGraftContains`: linear membership check in `row[0..len)` (`O(len + 1)`).
* `refGraftInsertUnique`: backward-shift insertion into strictly sorted `row[0..len)` (`O(len + 1)`).
* `refGraftInsertSorted`: idempotent sorted insertion into `row[0..len)` (`O(len + 1)`).
* `refGraftIfaceFromEdges`: inserts cross-edge `X`-endpoints into `iface[cid]` (`O(nEdges · (B + 1) + 1)`).
* `refGraftIfaceBlkRow` / `refGraftIfaceFromBlks`: inserts `D.bag b ∩ X` for each blockage `b` into
  `iface[compId[numV + bIdx]]` (`O(nBlk · (B² + 1) + 1)`).
* `refGraftComputeIfaces`: composes `fill`, `refGraftIfaceFromEdges`, and `refGraftIfaceFromBlks`
  (`O(numComps + nEdges · (B + 1) + nBlk · (B² + 1) + 1)`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std
open scoped Classical

/-! ## Section 1: Sorted Row Insertion (`refGraftContains`, `refGraftInsertUnique`, `refGraftInsertSorted`) -/

section RefGraftInsertSorted

/-- `1` if `val ∈ row.take len`, else `0`. -/
def refGraftContainsVal (row : List ℕ) (len val : ℕ) : ℕ :=
  if val ∈ row.take len then 1 else 0

lemma refGraftContainsVal_succ (row : List ℕ) (i val : ℕ) (hi : i < row.length) :
    refGraftContainsVal row (i + 1) val =
      if row.getD i 0 = val then 1 else refGraftContainsVal row i val := by
  unfold refGraftContainsVal
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.getD_eq_getElem _ _ hi]
  by_cases heq : row[i] = val
  · have hm : val ∈ row.take i ++ [row[i]] := List.mem_append.mpr (Or.inr (List.mem_singleton.mpr heq.symm))
    rw [ite_eq_left_iff.mpr fun h => absurd hm h, ite_eq_left_iff.mpr fun h => absurd heq h]
  · rw [ite_eq_right_iff.mpr fun h => absurd h heq]
    by_cases hm : val ∈ row.take i
    · have hm' : val ∈ row.take i ++ [row[i]] := List.mem_append.mpr (Or.inl hm)
      rw [ite_eq_left_iff.mpr fun h => absurd hm' h, ite_eq_left_iff.mpr fun h => absurd hm h]
    · have hm' : val ∉ row.take i ++ [row[i]] := by
        rw [List.mem_append, List.mem_singleton]; rintro (h1 | h2); exact hm h1; exact heq h2.symm
      rw [ite_eq_right_iff.mpr fun h => absurd h hm', ite_eq_right_iff.mpr fun h => absurd h hm]

wram_def refGraftContains (pRow, len, val) {
  i := 0
  found := 0
  while i < len {
    x := mem[pRow + i]
    if x == val {
      found := 1
    }
    i := i + 1
  }
  return found
}

structure RefGraftContainsIn where
  len : ℕ
  val : ℕ
  row : List ℕ

def refGraftContainsSpec (ws : ℕ) : Spec RefGraftContainsIn where
  pre := fun d args =>
    ⨆ (pRow : ℕ),
      ⌜args = [pRow, d.len, d.val] ∧ d.len ≤ d.row.length ∧ d.row.length + 32 < 2 ^ ws⌝ *
      Assn.list pRow d.row
  post := fun d args out =>
    ⨆ (pRow : ℕ),
      ⌜args = [pRow, d.len, d.val] ∧ out = refGraftContainsVal d.row d.len d.val⌝ *
      Assn.list pRow d.row

private irreducible_def RefGraftContainsInv (d : RefGraftContainsIn) (i found : ℕ) : Prop :=
  i ≤ d.len ∧ found = refGraftContainsVal d.row i d.val

set_option maxHeartbeats 400000 in
theorem refGraftContains_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some refGraftContains) :
    Meets ws prog f ((refGraftContainsSpec ws).withCost fun d _ => 45 * d.len + 25) := by
  sep_enter d with hlen hws
  sep_words
  have hp_end : 0 < d.row.length → pRow + d.row.length ≤ 2 ^ ws := fun h =>
    hwords (List.ne_nil_of_length_pos h)
  sep_step -- i := 0
  sep_step -- found := 0
  sep_while (fun st : ℕ × ℕ × ℕ =>
    (⟨[pRow, d.len, d.val, st.1, st.2.1, st.2.2],
      RefGraftContainsInv d st.1 st.2.1,
      45 * (d.len - st.1) + 10,
      [Assn.list pRow d.row]⟩ : SInv))
    (fun st => d.len - st.1)
    from (0, 0, 0)
    with ⟨i, found, x0⟩
  · rw [RefGraftContainsInv_def] at hinv
    rcases hinv with ⟨hi_le, hfound⟩
    have hi_lt : i < d.row.length := by wr_omega
    wr_set xVal := d.row[i]'hi_lt
    have hx_get : d.row.getD i 0 = xVal := List.getD_eq_getElem _ _ hi_lt
    have hp_i : pRow + i < 2 ^ ws := by have := hp_end (by wr_omega); wr_omega
    sep_step -- x := mem[pRow + i]
    have hx1 : x = xVal := hx; subst hx1
    sep_step -- if x == val
    · sep_step -- found := 1
      have hinv' : RefGraftContainsInv d (i + 1) 1 := by
        rw [RefGraftContainsInv_def]
        refine ⟨by wr_omega, ?_⟩
        rw [refGraftContainsVal_succ d.row i d.val hi_lt, hx_get,
          ite_eq_left_iff.mpr fun h => absurd hcond_1 h]
      sep_step -- i := i + 1
    · sep_step -- skip
      have hinv' : RefGraftContainsInv d (i + 1) found := by
        rw [RefGraftContainsInv_def]
        refine ⟨by wr_omega, ?_⟩
        rw [refGraftContainsVal_succ d.row i d.val hi_lt, hx_get,
          ite_eq_right_iff.mpr fun h => absurd h hcond_1, hfound]
      sep_step -- i := i + 1
  · rw [RefGraftContainsInv_def] at hinv
    rcases hinv with ⟨hi_le, hfound⟩
    have hi_eq : i = d.len := by wr_omega
    subst hi_eq; subst hfound
    sep_step -- return found
  · rw [RefGraftContainsInv_def]; exact ⟨Nat.zero_le _, by simp [refGraftContainsVal]⟩

/-- Insertion position for `val` in `row[0..len)`: smallest `pos ≤ len` such that
`∀ j, pos ≤ j < len → val < row[j]`. -/
def refGraftInsertUniquePos (row : List ℕ) (len val : ℕ) : ℕ :=
  match len with
  | 0 => 0
  | i + 1 => if val < row.getD i 0 then refGraftInsertUniquePos row i val else i + 1

lemma refGraftInsertUniquePos_le (row : List ℕ) (len val : ℕ) :
    refGraftInsertUniquePos row len val ≤ len := by
  induction len with
  | zero => simp [refGraftInsertUniquePos]
  | succ i ih =>
    simp only [refGraftInsertUniquePos]
    split_ifs <;> wr_omega

lemma refGraftInsertUniquePos_lt_of_gt (row : List ℕ) (len val : ℕ) :
    ∀ j, refGraftInsertUniquePos row len val ≤ j → j < len → val < row.getD j 0 := by
  induction len with
  | zero => intro j _ hj; wr_omega
  | succ i ih =>
    intro j hlo hhi
    simp only [refGraftInsertUniquePos] at hlo
    by_cases hlt : val < row.getD i 0
    · rw [ite_eq_left_iff.mpr fun h => absurd hlt h] at hlo
      by_cases hji : j = i
      · subst hji; exact hlt
      · exact ih j hlo (by wr_omega)
    · rw [ite_eq_right_iff.mpr fun h => absurd h hlt] at hlo; wr_omega

lemma refGraftInsertUniquePos_prev_le (row : List ℕ) (len val : ℕ) :
    0 < refGraftInsertUniquePos row len val →
    row.getD (refGraftInsertUniquePos row len val - 1) 0 ≤ val := by
  induction len with
  | zero => simp [refGraftInsertUniquePos]
  | succ i ih =>
    simp only [refGraftInsertUniquePos]
    by_cases hlt : val < row.getD i 0
    · rw [ite_eq_left_iff.mpr fun h => absurd hlt h]; exact ih
    · rw [ite_eq_right_iff.mpr fun h => absurd h hlt]; intro _; rw [Nat.add_sub_cancel]; wr_omega

/-- Resulting row after inserting `val` into `row[0..len)` at `refGraftInsertUniquePos`. -/
def refGraftInsertUniqueModel (row : List ℕ) (len val : ℕ) : List ℕ :=
  let pos := refGraftInsertUniquePos row len val
  row.take pos ++ [val] ++ (row.drop pos).take (len - pos) ++ row.drop (len + 1)

lemma refGraftInsertUniqueModel_length (row : List ℕ) (len val : ℕ) (hlen : len < row.length) :
    (refGraftInsertUniqueModel row len val).length = row.length := by
  unfold refGraftInsertUniqueModel
  wr_set pos := refGraftInsertUniquePos row len val
  have hpos : pos ≤ len := refGraftInsertUniquePos_le row len val
  simp only [List.length_append, List.length_take, List.length_drop, List.length_singleton]
  wr_omega

lemma refGraftInsertUniqueModel_take (row : List ℕ) (len val : ℕ) (hlen : len < row.length) :
    (refGraftInsertUniqueModel row len val).take (len + 1) =
      row.take (refGraftInsertUniquePos row len val) ++ [val] ++
      (row.drop (refGraftInsertUniquePos row len val)).take (len - refGraftInsertUniquePos row len val) := by
  unfold refGraftInsertUniqueModel
  wr_set pos := refGraftInsertUniquePos row len val
  have hpos : pos ≤ len := refGraftInsertUniquePos_le row len val
  have hlen1 : (row.take pos ++ [val] ++ (row.drop pos).take (len - pos)).length = len + 1 := by
    simp only [List.length_append, List.length_take, List.length_drop, List.length_singleton]; wr_omega
  rw [List.take_append_of_le_length (by wr_omega), ← hlen1, List.take_length]

lemma refGraftInsertUniqueModel_mem (row : List ℕ) (len val : ℕ) (hlen : len < row.length) (x : ℕ) :
    x ∈ (refGraftInsertUniqueModel row len val).take (len + 1) ↔ x = val ∨ x ∈ row.take len := by
  rw [refGraftInsertUniqueModel_take row len val hlen]
  wr_set pos := refGraftInsertUniquePos row len val
  have hpos : pos ≤ len := refGraftInsertUniquePos_le row len val
  have hsplit : row.take len = row.take pos ++ (row.drop pos).take (len - pos) := by
    conv_lhs => rw [← List.take_append_drop pos (row.take len)]
    rw [List.take_take, Nat.min_eq_left hpos, List.drop_take]
  rw [hsplit]
  simp only [List.mem_append, List.mem_singleton]
  tauto

lemma refGraftInsertUniqueModel_pairwise (row : List ℕ) (len val : ℕ)
    (hlen : len < row.length) (hsort : (row.take len).Pairwise (· < ·)) (hnotmem : val ∉ row.take len) :
    ((refGraftInsertUniqueModel row len val).take (len + 1)).Pairwise (· < ·) := by
  rw [refGraftInsertUniqueModel_take row len val hlen]
  wr_set pos := refGraftInsertUniquePos row len val
  have hpos : pos ≤ len := refGraftInsertUniquePos_le row len val
  have hsplit : row.take len = row.take pos ++ (row.drop pos).take (len - pos) := by
    conv_lhs => rw [← List.take_append_drop pos (row.take len)]
    rw [List.take_take, Nat.min_eq_left hpos, List.drop_take]
  rw [hsplit, List.pairwise_append] at hsort
  rcases hsort with ⟨hsortL, hsortR, hLR⟩
  have hL_lt_val : ∀ a ∈ row.take pos, a < val := by
    intro a ha
    have hpos_pos : 0 < pos := by
      by_contra h0; push Not at h0
      have hp0 : pos = 0 := by wr_omega
      rw [hp0, List.take_zero] at ha; cases ha
    have hprev_le : row.getD (pos - 1) 0 ≤ val := refGraftInsertUniquePos_prev_le row len val hpos_pos
    have hprev_mem : row[pos - 1]'(by wr_omega) ∈ row.take len := by
      rw [List.mem_iff_getElem]
      exact ⟨pos - 1, by rw [List.length_take]; wr_omega, by simp⟩
    have hprev_ne : row[pos - 1]'(by wr_omega) ≠ val := fun heq => hnotmem (heq ▸ hprev_mem)
    rw [List.getD_eq_getElem _ _ (by wr_omega)] at hprev_le
    rw [List.mem_iff_getElem] at ha
    rcases ha with ⟨i, hi, rfl⟩
    have hi_pos : i < pos := by rw [List.length_take] at hi; wr_omega
    have htake_eq : (row.take pos)[i]'hi = row[i]'(by wr_omega) := List.getElem_take
    rw [htake_eq]
    by_cases hil : i = pos - 1
    · subst hil; wr_omega
    · have hlt := List.pairwise_iff_getElem.mp hsortL i (pos - 1) (by rw [List.length_take]; wr_omega)
        (by rw [List.length_take]; wr_omega) (by wr_omega)
      simp only [List.getElem_take] at hlt; wr_omega
  have hval_lt_R : ∀ b ∈ (row.drop pos).take (len - pos), val < b := by
    intro b hb
    rw [List.mem_iff_getElem] at hb
    rcases hb with ⟨j, hj, rfl⟩
    have hj_lt : j < len - pos := by rw [List.length_take, List.length_drop] at hj; wr_omega
    have hget : ((row.drop pos).take (len - pos))[j]'hj = row[pos + j]'(by wr_omega) := by
      rw [List.getElem_take, List.getElem_drop]
    rw [hget]
    have := refGraftInsertUniquePos_lt_of_gt row len val (pos + j) (by wr_omega) (by wr_omega)
    rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this
  rw [List.append_assoc, List.pairwise_append]
  refine ⟨hsortL, List.pairwise_cons.mpr ⟨hval_lt_R, hsortR⟩, fun a ha b hb => ?_⟩
  rcases List.mem_cons.mp hb with rfl | hbR
  · exact hL_lt_val a ha
  · exact hLR a ha b hbR

wram_def refGraftInsertUnique (pRow, len, val) {
  i := len
  done := 0
  while done == 0 {
    if i == 0 {
      done := 1
    } else {
      prev := mem[pRow + i - 1]
      if val < prev {
        mem[pRow + i] := prev
        i := i - 1
      } else {
        done := 1
      }
    }
  }
  mem[pRow + i] := val
  return len + 1
}

structure RefGraftInsertUniqueIn where
  len : ℕ
  val : ℕ
  row : List ℕ

def refGraftInsertUniqueSpec (ws : ℕ) : Spec RefGraftInsertUniqueIn where
  pre := fun d args =>
    ⨆ (pRow : ℕ),
      ⌜args = [pRow, d.len, d.val] ∧ d.len < d.row.length ∧ d.row.length + 32 < 2 ^ ws⌝ *
      Assn.list pRow d.row
  post := fun d args out =>
    ⨆ (pRow : ℕ),
      ⌜args = [pRow, d.len, d.val] ∧ out = d.len + 1⌝ *
      Assn.list pRow (refGraftInsertUniqueModel d.row d.len d.val)

private irreducible_def RefGraftInsertUniqueInv (d : RefGraftInsertUniqueIn)
    (i done : ℕ) (rowCur : List ℕ) : Prop :=
  i ≤ d.len ∧ done ≤ 1 ∧ rowCur.length = d.row.length ∧
  rowCur.take i = d.row.take i ∧
  rowCur.drop (i + 1) = (d.row.drop i).take (d.len - i) ++ d.row.drop (d.len + 1) ∧
  refGraftInsertUniquePos d.row i d.val = refGraftInsertUniquePos d.row d.len d.val ∧
  (done = 1 → i = refGraftInsertUniquePos d.row d.len d.val)

set_option maxHeartbeats 600000 in
theorem refGraftInsertUnique_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some refGraftInsertUnique) :
    Meets ws prog f ((refGraftInsertUniqueSpec ws).withCost fun d _ => 65 * (d.len + 1) + 30) := by
  sep_enter d with hlen hws
  sep_words
  have hp_end : pRow + d.row.length ≤ 2 ^ ws :=
    hwords (List.ne_nil_of_length_pos (by wr_omega))
  sep_step -- i := len
  sep_step -- done := 0
  sep_while (fun st : ℕ × ℕ × List ℕ × ℕ =>
    (⟨[pRow, d.len, d.val, st.1, st.2.1, st.2.2.2],
      RefGraftInsertUniqueInv d st.1 st.2.1 st.2.2.1,
      65 * (st.1 + (1 - st.2.1)) + 15,
      [Assn.list pRow st.2.2.1]⟩ : SInv))
    (fun st => st.1 + (1 - st.2.1))
    from (d.len, 0, d.row, 0)
    with ⟨i, done, rowCur, prev0⟩
  · rw [RefGraftInsertUniqueInv_def] at hinv
    rcases hinv with ⟨hi_le, hdone_le, hlen_cur, htake_cur, hdrop_cur, hpos_cur, hdone_eq⟩
    have hdone0 : done = 0 := hcond
    subst hdone0
    sep_step -- if i == 0
    · have hi0 : i = 0 := hcond_1
      subst hi0
      have hpos0 : refGraftInsertUniquePos d.row d.len d.val = 0 := by
        rw [← hpos_cur]; rfl
      have hinv' : RefGraftInsertUniqueInv d 0 1 rowCur := by
        rw [RefGraftInsertUniqueInv_def]
        exact ⟨Nat.zero_le _, by wr_omega, hlen_cur, htake_cur, hdrop_cur, hpos_cur, fun _ => hpos0.symm⟩
      sep_step -- done := 1
    · have hi_pos : 0 < i := by wr_omega
      have hp_im1 : pRow + (i - 1) < 2 ^ ws := by wr_omega
      have hp_i : pRow + i < 2 ^ ws := by wr_omega
      wr_set prevVal := rowCur[i - 1]'(by wr_omega)
      have hprev_eq_row : prevVal = d.row[i - 1]'(by wr_omega) := by
        have h1 : (rowCur.take i)[i - 1]'(by rw [List.length_take]; wr_omega) = prevVal := List.getElem_take
        have h2 : (d.row.take i)[i - 1]'(by rw [List.length_take]; wr_omega) = d.row[i - 1]'(by wr_omega) := List.getElem_take
        rw [← h1, ← h2]; congr 1
      have hrow_get : d.row.getD (i - 1) 0 = prevVal := by
        rw [List.getD_eq_getElem _ _ (by wr_omega), ← hprev_eq_row]
      sep_step -- prev := mem[pRow + i - 1]
      have hprev1 : prev = prevVal := hprev; subst hprev1
      sep_step -- if val < prev
      · sep_step -- mem[pRow + i] := prev
        have htake' : (rowCur.set i prevVal).take (i - 1) = d.row.take (i - 1) := by
          apply List.ext_getElem
          · simp [hlen_cur]
          · intro j hj1 hj2
            rw [List.getElem_take, List.getElem_take, List.getElem_set_ne (by rw [List.length_take] at hj2; wr_omega)]
            have hj_i : j < i := by rw [List.length_take] at hj2; wr_omega
            have h1 : (rowCur.take i)[j]'(by rw [List.length_take]; wr_omega) = rowCur[j]'(by wr_omega) := List.getElem_take
            have h2 : (d.row.take i)[j]'(by rw [List.length_take]; wr_omega) = d.row[j]'(by wr_omega) := List.getElem_take
            rw [← h1, ← h2]; congr 1
        have hdrop' : (rowCur.set i prevVal).drop i =
            (d.row.drop (i - 1)).take (d.len - (i - 1)) ++ d.row.drop (d.len + 1) := by
          have h1 : (rowCur.set i prevVal).drop i = prevVal :: rowCur.drop (i + 1) := by
            apply List.ext_getElem
            · simp [hlen_cur]; wr_omega
            · intro j hj1 hj2
              rw [List.getElem_drop]
              cases j with
              | zero => simp [List.getElem_set_self]
              | succ j' =>
                simp only [List.getElem_cons_succ, List.getElem_drop]
                rw [List.getElem_set_ne (by wr_omega)]
                congr 1; wr_omega
          have h2 : (d.row.drop (i - 1)).take (d.len - (i - 1)) =
              prevVal :: (d.row.drop i).take (d.len - i) := by
            apply List.ext_getElem
            · simp only [List.length_take, List.length_drop, List.length_cons]; wr_omega
            · intro j hj1 hj2
              cases j with
              | zero =>
                simp only [List.getElem_take, List.getElem_drop, add_zero, List.getElem_cons_zero]
                exact hprev_eq_row.symm
              | succ j' =>
                simp only [List.getElem_take, List.getElem_drop, List.getElem_cons_succ]
                congr 1; wr_omega
          rw [h1, hdrop_cur, h2, List.cons_append]
        have hpos' : refGraftInsertUniquePos d.row (i - 1) d.val = refGraftInsertUniquePos d.row d.len d.val := by
          rw [← hpos_cur]
          conv_rhs => rw [show i = (i - 1) + 1 by wr_omega]
          dsimp only [refGraftInsertUniquePos]
          rw [hrow_get, ite_eq_left_iff.mpr fun h => absurd hcond_2 h]
        have hinv' : RefGraftInsertUniqueInv d (i - 1) 0 (rowCur.set i prevVal) := by
          rw [RefGraftInsertUniqueInv_def]
          refine ⟨by wr_omega, by wr_omega, by rw [List.length_set, hlen_cur], htake', ?_, hpos', fun h => by wr_omega⟩
          rwa [show i - 1 + 1 = i by wr_omega]
        sep_step -- i := i - 1
      · have hpos_eq : i = refGraftInsertUniquePos d.row d.len d.val := by
          rw [← hpos_cur]
          conv_rhs => rw [show i = (i - 1) + 1 by wr_omega]
          dsimp only [refGraftInsertUniquePos]
          rw [hrow_get, ite_eq_right_iff.mpr fun h => by wr_omega]; wr_omega
        have hinv' : RefGraftInsertUniqueInv d i 1 rowCur := by
          rw [RefGraftInsertUniqueInv_def]
          exact ⟨hi_le, by wr_omega, hlen_cur, htake_cur, hdrop_cur, hpos_cur, fun _ => hpos_eq⟩
        sep_step -- done := 1
  · rw [RefGraftInsertUniqueInv_def] at hinv
    rcases hinv with ⟨hi_le, hdone_le, hlen_cur, htake_cur, hdrop_cur, hpos_cur, hdone_eq⟩
    have hdone1 : done = 1 := by wr_omega
    have hi_pos : i = refGraftInsertUniquePos d.row d.len d.val := hdone_eq hdone1
    have hp_i : pRow + i < 2 ^ ws := by wr_omega
    sep_step -- mem[pRow + i] := val
    have hset_eq : rowCur.set i d.val = refGraftInsertUniqueModel d.row d.len d.val := by
      have hdecomp : rowCur.set i d.val = rowCur.take i ++ [d.val] ++ rowCur.drop (i + 1) := by
        apply List.ext_getElem
        · simp [hlen_cur]; wr_omega
        · intro j hj1 hj2
          have hti : (rowCur.take i).length = i := by rw [List.length_take, hlen_cur]; wr_omega
          by_cases hji : j < i
          · rw [List.getElem_set_ne (by wr_omega), List.getElem_append_left (by simp [hti]; wr_omega),
              List.getElem_append_left (by wr_omega), List.getElem_take]
          · by_cases hje : j = i
            · subst hje
              rw [List.getElem_set_self, List.getElem_append_left (by simp [hti]),
                List.getElem_append_right (by wr_omega)]
              simp [hti]
            · rw [List.getElem_set_ne (by wr_omega), List.getElem_append_right (by simp [hti]; wr_omega),
                List.getElem_drop]
              congr 1; simp [hti]; wr_omega
      rw [hdecomp, htake_cur, hdrop_cur, hi_pos]
      unfold refGraftInsertUniqueModel
      simp only [List.append_assoc]
    rw [hset_eq]
    sep_step -- return len + 1

/-- Idempotent sorted insertion into `row[0..len)`. -/
def refGraftInsertSortedModel (len val : ℕ) (row : List ℕ) : ℕ × List ℕ :=
  if val ∈ row.take len then (len, row)
  else (len + 1, refGraftInsertUniqueModel row len val)

lemma refGraftInsertSortedModel_props (len val : ℕ) (row : List ℕ)
    (hlen : len ≤ row.length) (hsort : (row.take len).Pairwise (· < ·))
    (hcap : val ∈ row.take len ∨ len < row.length) :
    let r := refGraftInsertSortedModel len val row
    r.2.length = row.length ∧ r.1 ≤ row.length ∧
    (r.2.take r.1).Pairwise (· < ·) ∧
    (∀ x, x ∈ r.2.take r.1 ↔ x = val ∨ x ∈ row.take len) := by
  unfold refGraftInsertSortedModel
  by_cases hm : val ∈ row.take len
  · rw [ite_eq_left_iff.mpr fun h => absurd hm h]
    exact ⟨rfl, hlen, hsort, fun x => ⟨Or.inr, fun h => h.elim (fun he => he ▸ hm) id⟩⟩
  · rw [ite_eq_right_iff.mpr fun h => absurd h hm]
    have hlt : len < row.length := hcap.resolve_left hm
    exact ⟨refGraftInsertUniqueModel_length row len val hlt, by wr_omega,
      refGraftInsertUniqueModel_pairwise row len val hlt hsort hm,
      refGraftInsertUniqueModel_mem row len val hlt⟩

wram_def refGraftInsertSorted (containsP insUniqP : ℕ) (pRow, len, val) {
  c := containsP(pRow, len, val)
  if c == 0 {
    res := insUniqP(pRow, len, val)
  } else {
    res := len
  }
  return res
}

structure RefGraftInsertSortedIn where
  len : ℕ
  val : ℕ
  row : List ℕ

def refGraftInsertSortedSpec (ws : ℕ) : Spec RefGraftInsertSortedIn where
  pre := fun d args =>
    ⨆ (pRow : ℕ),
      ⌜args = [pRow, d.len, d.val] ∧ d.len ≤ d.row.length ∧
        (d.val ∈ d.row.take d.len ∨ d.len < d.row.length) ∧
        d.row.length + 32 < 2 ^ ws⌝ *
      Assn.list pRow d.row
  post := fun d args out =>
    ⨆ (pRow : ℕ),
      let r := refGraftInsertSortedModel d.len d.val d.row
      ⌜args = [pRow, d.len, d.val] ∧ out = r.1⌝ *
      Assn.list pRow r.2

set_option maxHeartbeats 400000 in
theorem refGraftInsertSorted_meets {ws : ℕ} {prog : Program} {f containsP insUniqP : ℕ}
    (hp : prog.procs[f]? = some (refGraftInsertSorted containsP insUniqP))
    (hcnt : Meets ws prog containsP ((refGraftContainsSpec ws).withCost fun d _ => 45 * d.len + 25))
    (hins : Meets ws prog insUniqP ((refGraftInsertUniqueSpec ws).withCost fun d _ => 65 * (d.len + 1) + 30)) :
    Meets ws prog f ((refGraftInsertSortedSpec ws).withCost fun d _ => 110 * d.len + 145) := by
  sep_enter d with hlen hcap hws
  sep_words
  sep_step from (RefGraftContainsIn.mk d.len d.val d.row)
  have hc1 : c = refGraftContainsVal d.row d.len d.val := hc; subst hc1
  sep_step -- if c == 0
  · have hnotmem : d.val ∉ d.row.take d.len := by
      intro hm; unfold refGraftContainsVal at hcond
      rw [ite_eq_left_iff.mpr fun h => absurd hm h] at hcond; wr_omega
    have hlt : d.len < d.row.length := hcap.resolve_left hnotmem
    sep_step from (RefGraftInsertUniqueIn.mk d.len d.val d.row)
    have hmod : refGraftInsertSortedModel d.len d.val d.row =
        (d.len + 1, refGraftInsertUniqueModel d.row d.len d.val) := by
      unfold refGraftInsertSortedModel; rw [ite_eq_right_iff.mpr fun h => absurd h hnotmem]
    rw [hmod]
    sep_step -- return res
  · have hmem : d.val ∈ d.row.take d.len := by
      by_contra hnotmem; unfold refGraftContainsVal at hcond
      rw [ite_eq_right_iff.mpr fun h => absurd h hnotmem] at hcond; exact hcond rfl
    sep_step -- res := len
    have hmod : refGraftInsertSortedModel d.len d.val d.row = (d.len, d.row) := by
      unfold refGraftInsertSortedModel; rw [ite_eq_left_iff.mpr fun h => absurd hmem h]
    rw [hmod]
    sep_step -- return res

end RefGraftInsertSorted

/-! ## Section 2: Inserting Cross-Edge Interfaces (`refGraftIfaceFromEdges`) -/

section RefGraftIfaceFromEdges

/-- Pure model of inserting cross-edge `X`-endpoints from edges `0 .. k - 1` into `(ifaceLen, ifaceFlat)`. -/
def refGraftIfaceFromEdgesModel (B : ℕ) (edgeU edgeV inX mapV compId : List ℕ) :
    ℕ → List ℕ → List ℕ → List ℕ × List ℕ
  | 0, lenL, flatL => (lenL, flatL)
  | k + 1, lenL, flatL =>
    let r := refGraftIfaceFromEdgesModel B edgeU edgeV inX mapV compId k lenL flatL
    let u := edgeU.getD k 0
    let v := edgeV.getD k 0
    let xu := inX.getD u 0
    let xv := inX.getD v 0
    if xu = 0 then
      if xv = 1 then
        let cid := compId.getD (mapV.getD u 0 - 1) 0
        let curLen := r.1.getD cid 0
        let ins := refGraftInsertSortedModel curLen v (flatRow r.2 B cid)
        (r.1.set cid ins.1, flatSetRow r.2 B cid ins.2)
      else r
    else
      if xv = 0 then
        let cid := compId.getD (mapV.getD v 0 - 1) 0
        let curLen := r.1.getD cid 0
        let ins := refGraftInsertSortedModel curLen u (flatRow r.2 B cid)
        (r.1.set cid ins.1, flatSetRow r.2 B cid ins.2)
      else r

/-- Target `Finset` of `X`-endpoints contributed to `cid` by edges `0 .. k - 1`. -/
def refGraftEdgeIfaceSet (edgeU edgeV inX mapV compId : List ℕ) (k cid : ℕ) : Finset ℕ :=
  ((Finset.range k).filter fun e =>
      inX.getD (edgeU.getD e 0) 0 = 0 ∧ inX.getD (edgeV.getD e 0) 0 = 1 ∧
      compId.getD (mapV.getD (edgeU.getD e 0) 0 - 1) 0 = cid).image (fun e => edgeV.getD e 0) ∪
  ((Finset.range k).filter fun e =>
      inX.getD (edgeU.getD e 0) 0 ≠ 0 ∧ inX.getD (edgeV.getD e 0) 0 = 0 ∧
      compId.getD (mapV.getD (edgeV.getD e 0) 0 - 1) 0 = cid).image (fun e => edgeU.getD e 0)

lemma refGraftIfaceFromEdgesModel_props (numComps B nEdges : ℕ)
    (edgeU edgeV inX mapV compId : List ℕ)
    (hcid_ok : ∀ e < nEdges,
      (inX.getD (edgeU.getD e 0) 0 = 0 → inX.getD (edgeV.getD e 0) 0 = 1 →
        compId.getD (mapV.getD (edgeU.getD e 0) 0 - 1) 0 < numComps) ∧
      (inX.getD (edgeU.getD e 0) 0 ≠ 0 → inX.getD (edgeV.getD e 0) 0 = 0 →
        compId.getD (mapV.getD (edgeV.getD e 0) 0 - 1) 0 < numComps))
    (len0 flat0 : List ℕ)
    (hlen0 : len0.length = numComps) (hflat0 : flat0.length = numComps * B)
    (hinit : ∀ cid < numComps, len0.getD cid 0 = 0)
    (hcard_le : ∀ cid < numComps, (refGraftEdgeIfaceSet edgeU edgeV inX mapV compId nEdges cid).card ≤ B) :
    ∀ k ≤ nEdges,
      let r := refGraftIfaceFromEdgesModel B edgeU edgeV inX mapV compId k len0 flat0
      r.1.length = numComps ∧ r.2.length = numComps * B ∧
      ∀ cid < numComps,
        r.1.getD cid 0 ≤ B ∧
        ((flatRow r.2 B cid).take (r.1.getD cid 0)).Pairwise (· < ·) ∧
        (∀ x, x ∈ (flatRow r.2 B cid).take (r.1.getD cid 0) ↔
          x ∈ refGraftEdgeIfaceSet edgeU edgeV inX mapV compId k cid) ∧
        r.1.getD cid 0 = (refGraftEdgeIfaceSet edgeU edgeV inX mapV compId k cid).card := by
  intro k hk
  induction k with
  | zero =>
    dsimp only [refGraftIfaceFromEdgesModel]
    refine ⟨hlen0, hflat0, fun cid hcid => ?_⟩
    have h0 := hinit cid hcid
    rw [h0, List.take_zero]
    refine ⟨Nat.zero_le _, List.Pairwise.nil, fun x => ?_, ?_⟩
    · simp [refGraftEdgeIfaceSet]
    · simp [refGraftEdgeIfaceSet]
  | succ k ih =>
    rcases ih (by wr_omega) with ⟨hr1_len, hr2_len, hr_cid⟩
    simp only [refGraftIfaceFromEdgesModel]
    wr_set r := refGraftIfaceFromEdgesModel B edgeU edgeV inX mapV compId k len0 flat0
    wr_set u := edgeU.getD k 0
    wr_set v := edgeV.getD k 0
    wr_set xu := inX.getD u 0
    wr_set xv := inX.getD v 0
    have hset_step : ∀ cid, cid < numComps →
        ∀ (w : ℕ),
        (∀ c < numComps,
          refGraftEdgeIfaceSet edgeU edgeV inX mapV compId (k + 1) c =
            if c = cid then insert w (refGraftEdgeIfaceSet edgeU edgeV inX mapV compId k c)
            else refGraftEdgeIfaceSet edgeU edgeV inX mapV compId k c) →
        let curLen := r.1.getD cid 0
        let ins := refGraftInsertSortedModel curLen w (flatRow r.2 B cid)
        (r.1.set cid ins.1).length = numComps ∧
        (flatSetRow r.2 B cid ins.2).length = numComps * B ∧
        ∀ c < numComps,
          (r.1.set cid ins.1).getD c 0 ≤ B ∧
          ((flatRow (flatSetRow r.2 B cid ins.2) B c).take ((r.1.set cid ins.1).getD c 0)).Pairwise (· < ·) ∧
          (∀ x, x ∈ (flatRow (flatSetRow r.2 B cid ins.2) B c).take ((r.1.set cid ins.1).getD c 0) ↔
            x ∈ refGraftEdgeIfaceSet edgeU edgeV inX mapV compId (k + 1) c) ∧
          (r.1.set cid ins.1).getD c 0 = (refGraftEdgeIfaceSet edgeU edgeV inX mapV compId (k + 1) c).card := by
      intro cid hcid w hS_upd
      wr_set curLen := r.1.getD cid 0
      wr_set row0 := flatRow r.2 B cid
      have hrow0_len : row0.length = B := flatRow_length hr2_len hcid
      rcases hr_cid cid hcid with ⟨hcur_le, hcur_sort, hcur_mem, hcur_card⟩
      have hsub_final : refGraftEdgeIfaceSet edgeU edgeV inX mapV compId (k + 1) cid ⊆
          refGraftEdgeIfaceSet edgeU edgeV inX mapV compId nEdges cid := by
        unfold refGraftEdgeIfaceSet
        exact Finset.union_subset_union
          (Finset.image_subset_image (Finset.filter_subset_filter _ (Finset.range_mono (by wr_omega))))
          (Finset.image_subset_image (Finset.filter_subset_filter _ (Finset.range_mono (by wr_omega))))
      have hcap : w ∈ row0.take curLen ∨ curLen < row0.length := by
        by_cases hm : w ∈ row0.take curLen
        · exact Or.inl hm
        · right
          have hw_not : w ∉ refGraftEdgeIfaceSet edgeU edgeV inX mapV compId k cid := fun h => hm ((hcur_mem w).mpr h)
          have hcard_lt : (refGraftEdgeIfaceSet edgeU edgeV inX mapV compId k cid).card <
              (insert w (refGraftEdgeIfaceSet edgeU edgeV inX mapV compId k cid)).card := by
            rw [Finset.card_insert_of_notMem hw_not]; wr_omega
          have hcard_le' : (insert w (refGraftEdgeIfaceSet edgeU edgeV inX mapV compId k cid)).card ≤ B := by
            have := hS_upd cid hcid; simp only [↓reduceIte] at this
            rw [← this]
            exact le_trans (Finset.card_le_card hsub_final) (hcard_le cid hcid)
          wr_omega
      have hins := refGraftInsertSortedModel_props curLen w row0 (by wr_omega) hcur_sort hcap
      wr_set ins := refGraftInsertSortedModel curLen w row0
      rcases hins with ⟨hins_rlen, hins_len_le, hins_sort, hins_mem⟩
      refine ⟨by rw [List.length_set, hr1_len], flatSetRow_length hr2_len (by rw [hins_rlen, hrow0_len]) hcid, fun c hc => ?_⟩
      by_cases hcc : c = cid
      · subst hcc
        have hlen_c : (r.1.set c ins.1).getD c 0 = ins.1 := by
          rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hr1_len]; exact hc), List.getElem_set_self]
        have hrow_c : flatRow (flatSetRow r.2 B c ins.2) B c = ins.2 :=
          flatRow_flatSetRow_self hr2_len (by rw [hins_rlen, hrow0_len]) hc
        rw [hlen_c, hrow_c, hS_upd c hc, ite_eq_left_iff.mpr fun h => absurd rfl h]
        have hmem_c : ∀ x, x ∈ ins.2.take ins.1 ↔
            x ∈ insert w (refGraftEdgeIfaceSet edgeU edgeV inX mapV compId k c) := fun x => by
          rw [hins_mem x, Finset.mem_insert, hcur_mem x]
        have hnodup : (ins.2.take ins.1).Nodup := hins_sort.imp (fun h => ne_of_lt h)
        have hfin_eq : (ins.2.take ins.1).toFinset = insert w (refGraftEdgeIfaceSet edgeU edgeV inX mapV compId k c) := by
          ext x; rw [List.mem_toFinset, hmem_c x]
        have hcard_eq : ins.1 = (insert w (refGraftEdgeIfaceSet edgeU edgeV inX mapV compId k c)).card := by
          rw [← hfin_eq, List.toFinset_card_of_nodup hnodup, List.length_take]; wr_omega
        exact ⟨by wr_omega, hins_sort, hmem_c, hcard_eq⟩
      · have hlen_c : (r.1.set cid ins.1).getD c 0 = r.1.getD c 0 := by
          rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hr1_len]; exact hc),
            List.getElem_set_ne (Ne.symm hcc), ← List.getD_eq_getElem _ _ (by wr_omega)]
        have hrow_c : flatRow (flatSetRow r.2 B cid ins.2) B c = flatRow r.2 B c :=
          flatRow_flatSetRow_ne hr2_len (by rw [hins_rlen, hrow0_len]) hcid hc hcc
        rw [hlen_c, hrow_c, hS_upd c hc, ite_eq_right_iff.mpr fun h => absurd h hcc]
        exact hr_cid c hc
    have hnoop : (∀ c < numComps,
        refGraftEdgeIfaceSet edgeU edgeV inX mapV compId (k + 1) c =
          refGraftEdgeIfaceSet edgeU edgeV inX mapV compId k c) →
        r.1.length = numComps ∧ r.2.length = numComps * B ∧
        ∀ c < numComps,
          r.1.getD c 0 ≤ B ∧ ((flatRow r.2 B c).take (r.1.getD c 0)).Pairwise (· < ·) ∧
          (∀ x, x ∈ (flatRow r.2 B c).take (r.1.getD c 0) ↔
            x ∈ refGraftEdgeIfaceSet edgeU edgeV inX mapV compId (k + 1) c) ∧
          r.1.getD c 0 = (refGraftEdgeIfaceSet edgeU edgeV inX mapV compId (k + 1) c).card := by
      intro heq
      refine ⟨hr1_len, hr2_len, fun c hc => ?_⟩
      rw [heq c hc]; exact hr_cid c hc
    by_cases hxu : xu = 0
    · rw [ite_eq_left_iff.mpr fun h => absurd hxu h]
      by_cases hxv : xv = 1
      · rw [ite_eq_left_iff.mpr fun h => absurd hxv h]
        wr_set cid := compId.getD (mapV.getD u 0 - 1) 0
        have hcid : cid < numComps := (hcid_ok k (by wr_omega)).1 hxu hxv
        refine hset_step cid hcid v fun c hc => ?_
        ext x
        by_cases hcc : c = cid
        · subst hcc
          simp only [↓reduceIte, Finset.mem_insert, refGraftEdgeIfaceSet,
            Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
          constructor
          · rintro (⟨e, ⟨he, h1, h2, h3⟩, rfl⟩ | ⟨e, ⟨he, h1, h2, h3⟩, rfl⟩)
            · by_cases hek : e = k
              · subst hek; exact Or.inl rfl
              · exact Or.inr (Or.inl ⟨e, ⟨by wr_omega, h1, h2, h3⟩, rfl⟩)
            · by_cases hek : e = k
              · subst hek; exact absurd hxu h1
              · exact Or.inr (Or.inr ⟨e, ⟨by wr_omega, h1, h2, h3⟩, rfl⟩)
          · rintro (rfl | ⟨e, ⟨he, h1, h2, h3⟩, rfl⟩ | ⟨e, ⟨he, h1, h2, h3⟩, rfl⟩)
            · exact Or.inl ⟨k, ⟨by wr_omega, hxu, hxv, rfl⟩, rfl⟩
            · exact Or.inl ⟨e, ⟨by wr_omega, h1, h2, h3⟩, rfl⟩
            · exact Or.inr ⟨e, ⟨by wr_omega, h1, h2, h3⟩, rfl⟩
        · simp only [hcc, ↓reduceIte, refGraftEdgeIfaceSet,
            Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
          constructor
          · rintro (⟨e, ⟨he, h1, h2, h3⟩, rfl⟩ | ⟨e, ⟨he, h1, h2, h3⟩, rfl⟩)
            · by_cases hek : e = k
              · subst hek; exact absurd h3.symm hcc
              · exact Or.inl ⟨e, ⟨by wr_omega, h1, h2, h3⟩, rfl⟩
            · by_cases hek : e = k
              · subst hek; exact absurd hxu h1
              · exact Or.inr ⟨e, ⟨by wr_omega, h1, h2, h3⟩, rfl⟩
          · rintro (⟨e, ⟨he, h1, h2, h3⟩, rfl⟩ | ⟨e, ⟨he, h1, h2, h3⟩, rfl⟩)
            · exact Or.inl ⟨e, ⟨by wr_omega, h1, h2, h3⟩, rfl⟩
            · exact Or.inr ⟨e, ⟨by wr_omega, h1, h2, h3⟩, rfl⟩
      · rw [ite_eq_right_iff.mpr fun h => absurd h hxv]
        refine hnoop fun c hc => ?_
        ext x; unfold refGraftEdgeIfaceSet
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro (⟨e, ⟨he, h1, h2, h3⟩, rfl⟩ | ⟨e, ⟨he, h1, h2, h3⟩, rfl⟩)
          · by_cases hek : e = k
            · subst hek; exact absurd h2 hxv
            · exact Or.inl ⟨e, ⟨by wr_omega, h1, h2, h3⟩, rfl⟩
          · by_cases hek : e = k
            · subst hek; exact absurd hxu h1
            · exact Or.inr ⟨e, ⟨by wr_omega, h1, h2, h3⟩, rfl⟩
        · rintro (⟨e, ⟨he, h1, h2, h3⟩, rfl⟩ | ⟨e, ⟨he, h1, h2, h3⟩, rfl⟩)
          · exact Or.inl ⟨e, ⟨by wr_omega, h1, h2, h3⟩, rfl⟩
          · exact Or.inr ⟨e, ⟨by wr_omega, h1, h2, h3⟩, rfl⟩
    · rw [ite_eq_right_iff.mpr fun h => absurd h hxu]
      by_cases hxv : xv = 0
      · rw [ite_eq_left_iff.mpr fun h => absurd hxv h]
        wr_set cid := compId.getD (mapV.getD v 0 - 1) 0
        have hcid : cid < numComps := (hcid_ok k (by wr_omega)).2 hxu hxv
        refine hset_step cid hcid u fun c hc => ?_
        ext x
        by_cases hcc : c = cid
        · subst hcc
          simp only [↓reduceIte, Finset.mem_insert, refGraftEdgeIfaceSet,
            Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
          constructor
          · rintro (⟨e, ⟨he, h1, h2, h3⟩, rfl⟩ | ⟨e, ⟨he, h1, h2, h3⟩, rfl⟩)
            · by_cases hek : e = k
              · subst hek; exact absurd h1 hxu
              · exact Or.inr (Or.inl ⟨e, ⟨by wr_omega, h1, h2, h3⟩, rfl⟩)
            · by_cases hek : e = k
              · subst hek; exact Or.inl rfl
              · exact Or.inr (Or.inr ⟨e, ⟨by wr_omega, h1, h2, h3⟩, rfl⟩)
          · rintro (rfl | ⟨e, ⟨he, h1, h2, h3⟩, rfl⟩ | ⟨e, ⟨he, h1, h2, h3⟩, rfl⟩)
            · exact Or.inr ⟨k, ⟨by wr_omega, hxu, hxv, rfl⟩, rfl⟩
            · exact Or.inl ⟨e, ⟨by wr_omega, h1, h2, h3⟩, rfl⟩
            · exact Or.inr ⟨e, ⟨by wr_omega, h1, h2, h3⟩, rfl⟩
        · simp only [hcc, ↓reduceIte, refGraftEdgeIfaceSet,
            Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
          constructor
          · rintro (⟨e, ⟨he, h1, h2, h3⟩, rfl⟩ | ⟨e, ⟨he, h1, h2, h3⟩, rfl⟩)
            · by_cases hek : e = k
              · subst hek; exact absurd h1 hxu
              · exact Or.inl ⟨e, ⟨by wr_omega, h1, h2, h3⟩, rfl⟩
            · by_cases hek : e = k
              · subst hek; exact absurd h3.symm hcc
              · exact Or.inr ⟨e, ⟨by wr_omega, h1, h2, h3⟩, rfl⟩
          · rintro (⟨e, ⟨he, h1, h2, h3⟩, rfl⟩ | ⟨e, ⟨he, h1, h2, h3⟩, rfl⟩)
            · exact Or.inl ⟨e, ⟨by wr_omega, h1, h2, h3⟩, rfl⟩
            · exact Or.inr ⟨e, ⟨by wr_omega, h1, h2, h3⟩, rfl⟩
      · rw [ite_eq_right_iff.mpr fun h => absurd h hxv]
        refine hnoop fun c hc => ?_
        ext x; unfold refGraftEdgeIfaceSet
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro (⟨e, ⟨he, h1, h2, h3⟩, rfl⟩ | ⟨e, ⟨he, h1, h2, h3⟩, rfl⟩)
          · by_cases hek : e = k
            · subst hek; exact absurd h1 hxu
            · exact Or.inl ⟨e, ⟨by wr_omega, h1, h2, h3⟩, rfl⟩
          · by_cases hek : e = k
            · subst hek; exact absurd h2 hxv
            · exact Or.inr ⟨e, ⟨by wr_omega, h1, h2, h3⟩, rfl⟩
        · rintro (⟨e, ⟨he, h1, h2, h3⟩, rfl⟩ | ⟨e, ⟨he, h1, h2, h3⟩, rfl⟩)
          · exact Or.inl ⟨e, ⟨by wr_omega, h1, h2, h3⟩, rfl⟩
          · exact Or.inr ⟨e, ⟨by wr_omega, h1, h2, h3⟩, rfl⟩

wram_def refGraftIfaceFromEdges (insSortedP : ℕ)
    (nEdges, B, pEdgeU, pEdgeV, pInX, pMapV, pCompId, pIfaceLen, pIface) {
  e := 0
  while e < nEdges {
    u := mem[pEdgeU + e]
    v := mem[pEdgeV + e]
    xu := mem[pInX + u]
    xv := mem[pInX + v]
    if xu == 0 {
      if xv == 1 {
        uid := mem[pMapV + u] - 1
        cid := mem[pCompId + uid]
        len := mem[pIfaceLen + cid]
        off := cid * B
        len2 := insSortedP(pIface + off, len, v)
        mem[pIfaceLen + cid] := len2
      }
    } else {
      if xv == 0 {
        vid := mem[pMapV + v] - 1
        cid := mem[pCompId + vid]
        len := mem[pIfaceLen + cid]
        off := cid * B
        len2 := insSortedP(pIface + off, len, u)
        mem[pIfaceLen + cid] := len2
      }
    }
    e := e + 1
  }
  return 0
}

structure RefGraftIfaceFromEdgesIn where
  nEdges : ℕ
  numComps : ℕ
  B : ℕ
  edgeU : List ℕ
  edgeV : List ℕ
  inX : List ℕ
  mapV : List ℕ
  compId : List ℕ
  ifaceLen0 : List ℕ
  ifaceFlat0 : List ℕ

def refGraftIfaceFromEdgesSpec (ws : ℕ) : Spec RefGraftIfaceFromEdgesIn where
  pre := fun d args =>
    ⨆ (pEdgeU : ℕ) (pEdgeV : ℕ) (pInX : ℕ) (pMapV : ℕ) (pCompId : ℕ) (pIfaceLen : ℕ) (pIface : ℕ),
      ⌜args = [d.nEdges, d.B, pEdgeU, pEdgeV, pInX, pMapV, pCompId, pIfaceLen, pIface] ∧
        d.nEdges ≤ d.edgeU.length ∧ d.nEdges ≤ d.edgeV.length ∧
        d.mapV.length = d.inX.length ∧
        d.ifaceLen0.length = d.numComps ∧ d.ifaceFlat0.length = d.numComps * d.B ∧
        (∀ cid < d.numComps, d.ifaceLen0.getD cid 0 = 0) ∧
        (∀ e < d.nEdges,
          let u := d.edgeU.getD e 0; let v := d.edgeV.getD e 0
          u < d.inX.length ∧ v < d.inX.length ∧
          (d.inX.getD u 0 = 0 → d.inX.getD v 0 = 1 →
            1 ≤ d.mapV.getD u 0 ∧ d.mapV.getD u 0 - 1 < d.compId.length ∧
            d.compId.getD (d.mapV.getD u 0 - 1) 0 < d.numComps) ∧
          (d.inX.getD u 0 ≠ 0 → d.inX.getD v 0 = 0 →
            1 ≤ d.mapV.getD v 0 ∧ d.mapV.getD v 0 - 1 < d.compId.length ∧
            d.compId.getD (d.mapV.getD v 0 - 1) 0 < d.numComps)) ∧
        (∀ cid < d.numComps, (refGraftEdgeIfaceSet d.edgeU d.edgeV d.inX d.mapV d.compId d.nEdges cid).card ≤ d.B) ∧
        d.nEdges + d.numComps * d.B + d.B + 64 < 2 ^ ws⌝ *
      Assn.list pEdgeU d.edgeU * Assn.list pEdgeV d.edgeV * Assn.list pInX d.inX *
      Assn.list pMapV d.mapV * Assn.list pCompId d.compId *
      Assn.list pIfaceLen d.ifaceLen0 * Assn.list pIface d.ifaceFlat0
  post := fun d args o =>
    ⨆ (pEdgeU : ℕ) (pEdgeV : ℕ) (pInX : ℕ) (pMapV : ℕ) (pCompId : ℕ) (pIfaceLen : ℕ) (pIface : ℕ),
      let r := refGraftIfaceFromEdgesModel d.B d.edgeU d.edgeV d.inX d.mapV d.compId d.nEdges d.ifaceLen0 d.ifaceFlat0
      ⌜args = [d.nEdges, d.B, pEdgeU, pEdgeV, pInX, pMapV, pCompId, pIfaceLen, pIface] ∧ o = 0⌝ *
      Assn.list pEdgeU d.edgeU * Assn.list pEdgeV d.edgeV * Assn.list pInX d.inX *
      Assn.list pMapV d.mapV * Assn.list pCompId d.compId *
      Assn.list pIfaceLen r.1 * Assn.list pIface r.2

private irreducible_def RefGraftIfaceFromEdgesInv (d : RefGraftIfaceFromEdgesIn)
    (e : ℕ) (lenCur flatCur : List ℕ) : Prop :=
  let r := refGraftIfaceFromEdgesModel d.B d.edgeU d.edgeV d.inX d.mapV d.compId e d.ifaceLen0 d.ifaceFlat0
  e ≤ d.nEdges ∧ lenCur = r.1 ∧ flatCur = r.2

set_option maxHeartbeats 1200000 in
theorem refGraftIfaceFromEdges_meets {ws : ℕ} {prog : Program} {f insSortedP : ℕ}
    (hp : prog.procs[f]? = some (refGraftIfaceFromEdges insSortedP))
    (hins : Meets ws prog insSortedP ((refGraftInsertSortedSpec ws).withCost fun d _ => 110 * d.len + 145)) :
    Meets ws prog f ((refGraftIfaceFromEdgesSpec ws).withCost fun d _ =>
      d.nEdges * (110 * d.B + 250) + 30) := by
  sep_enter d with hUL hVL hML hIL hIFL hinit hedgeOk hcard_le hws
  sep_words
  have hcid_ok : ∀ e < d.nEdges,
      (d.inX.getD (d.edgeU.getD e 0) 0 = 0 → d.inX.getD (d.edgeV.getD e 0) 0 = 1 →
        d.compId.getD (d.mapV.getD (d.edgeU.getD e 0) 0 - 1) 0 < d.numComps) ∧
      (d.inX.getD (d.edgeU.getD e 0) 0 ≠ 0 → d.inX.getD (d.edgeV.getD e 0) 0 = 0 →
        d.compId.getD (d.mapV.getD (d.edgeV.getD e 0) 0 - 1) 0 < d.numComps) := fun e he =>
    ⟨fun h1 h2 => ((hedgeOk e he).2.2.1 h1 h2).2.2, fun h1 h2 => ((hedgeOk e he).2.2.2 h1 h2).2.2⟩
  have hpU_end : 0 < d.edgeU.length → pEdgeU + d.edgeU.length ≤ 2 ^ ws := fun h =>
    hwords (List.ne_nil_of_length_pos h)
  have hpV_end : 0 < d.edgeV.length → pEdgeV + d.edgeV.length ≤ 2 ^ ws := fun h =>
    hwords_2 (List.ne_nil_of_length_pos h)
  have hpX_end : 0 < d.inX.length → pInX + d.inX.length ≤ 2 ^ ws := fun h =>
    hwords_3 (List.ne_nil_of_length_pos h)
  have hpM_end : 0 < d.mapV.length → pMapV + d.mapV.length ≤ 2 ^ ws := fun h =>
    hwords_4 (List.ne_nil_of_length_pos h)
  have hpC_end : 0 < d.compId.length → pCompId + d.compId.length ≤ 2 ^ ws := fun h =>
    hwords_5 (List.ne_nil_of_length_pos h)
  have hpL_end : 0 < d.numComps → pIfaceLen + d.numComps ≤ 2 ^ ws := fun h => by
    have := hwords_6 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpF_end : 0 < d.numComps * d.B → pIface + d.numComps * d.B ≤ 2 ^ ws := fun h => by
    have := hwords_7 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  sep_step -- e := 0
  sep_while (fun st : ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
    (⟨[d.nEdges, d.B, pEdgeU, pEdgeV, pInX, pMapV, pCompId, pIfaceLen, pIface,
       st.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2.1,
       st.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.2.1,
       st.2.2.2.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.2.2.2.2],
      RefGraftIfaceFromEdgesInv d st.1 st.2.1 st.2.2.1,
      (d.nEdges - st.1) * (110 * d.B + 250) + 10,
      [Assn.list pEdgeU d.edgeU, Assn.list pEdgeV d.edgeV, Assn.list pInX d.inX,
       Assn.list pMapV d.mapV, Assn.list pCompId d.compId,
       Assn.list pIfaceLen st.2.1, Assn.list pIface st.2.2.1]⟩ : SInv))
    (fun st => d.nEdges - st.1)
    from (0, d.ifaceLen0, d.ifaceFlat0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0)
    with ⟨e, lenCur, flatCur, u0, v0, xu0, xv0, uid0, cid0, l0, off0, l20, vid0⟩
  · rw [RefGraftIfaceFromEdgesInv_def] at hinv
    rcases hinv with ⟨he_le, hlenCur, hflatCur⟩
    have he_lt : e < d.nEdges := by wr_omega
    have hprops := refGraftIfaceFromEdgesModel_props d.numComps d.B d.nEdges d.edgeU d.edgeV d.inX
      d.mapV d.compId hcid_ok d.ifaceLen0 d.ifaceFlat0 hIL hIFL hinit hcard_le e (by wr_omega)
    rcases hprops with ⟨hr1_len, hr2_len, hr_cid⟩
    have hlenCur_len : lenCur.length = d.numComps := by rw [hlenCur]; exact hr1_len
    have hflatCur_len : flatCur.length = d.numComps * d.B := by rw [hflatCur]; exact hr2_len
    have hmul_sub : (d.nEdges - e) * (110 * d.B + 250) =
        (110 * d.B + 250) + (d.nEdges - (e + 1)) * (110 * d.B + 250) := by
      have : d.nEdges - e = 1 + (d.nEdges - (e + 1)) := by wr_omega
      rw [this]; ring
    wr_set uVal := d.edgeU[e]'(by wr_omega)
    wr_set vVal := d.edgeV[e]'(by wr_omega)
    have hu_get : d.edgeU.getD e 0 = uVal := List.getD_eq_getElem _ _ (by wr_omega)
    have hv_get : d.edgeV.getD e 0 = vVal := List.getD_eq_getElem _ _ (by wr_omega)
    obtain ⟨hu_lt, hv_lt, hcase1, hcase2⟩ := hedgeOk e he_lt
    rw [hu_get] at hu_lt hcase1 hcase2
    rw [hv_get] at hv_lt hcase1 hcase2
    wr_set xuVal := d.inX[uVal]'hu_lt
    wr_set xvVal := d.inX[vVal]'hv_lt
    have hxu_get : d.inX.getD uVal 0 = xuVal := List.getD_eq_getElem _ _ hu_lt
    have hxv_get : d.inX.getD vVal 0 = xvVal := List.getD_eq_getElem _ _ hv_lt
    have hpU_e : pEdgeU + e < 2 ^ ws := by have := hpU_end (by wr_omega); wr_omega
    have hpV_e : pEdgeV + e < 2 ^ ws := by have := hpV_end (by wr_omega); wr_omega
    have hpX_u : pInX + uVal < 2 ^ ws := by have := hpX_end (by wr_omega); wr_omega
    have hpX_v : pInX + vVal < 2 ^ ws := by have := hpX_end (by wr_omega); wr_omega
    sep_step -- u := mem[pEdgeU + e]
    have hu1 : u = uVal := hu; subst hu1
    sep_step -- v := mem[pEdgeV + e]
    have hv1 : v = vVal := hv; subst hv1
    sep_step -- xu := mem[pInX + u]
    have hxu1 : xu = xuVal := hxu; subst hxu1
    sep_step -- xv := mem[pInX + v]
    have hxv1 : xv = xvVal := hxv; subst hxv1
    sep_step -- if xu == 0
    · have hxu0 : d.inX.getD uVal 0 = 0 := by rw [hxu_get]; exact hcond_1
      sep_step -- if xv == 1
      · have hxv1 : d.inX.getD vVal 0 = 1 := by rw [hxv_get]; exact hcond_2
        obtain ⟨hmu_pos, hmu_lt, hcid_lt⟩ := hcase1 hxu0 hxv1
        have hpM_u : pMapV + uVal < 2 ^ ws := by have := hpM_end (by wr_omega); wr_omega
        wr_set muVal := d.mapV[uVal]'(by wr_omega)
        have hmu_get : d.mapV.getD uVal 0 = muVal := List.getD_eq_getElem _ _ (by wr_omega)
        rw [hmu_get] at hmu_pos hmu_lt hcid_lt
        have hpC_uid : pCompId + (muVal - 1) < 2 ^ ws := by have := hpC_end (by wr_omega); wr_omega
        wr_set cidVal := d.compId[muVal - 1]'hmu_lt
        have hcid_get : d.compId.getD (muVal - 1) 0 = cidVal := List.getD_eq_getElem _ _ hmu_lt
        rw [hcid_get] at hcid_lt
        have hpL_cid : pIfaceLen + cidVal < 2 ^ ws := by have := hpL_end (by wr_omega); wr_omega
        wr_set curLen := lenCur[cidVal]'(by wr_omega)
        have hcurLen_get : lenCur.getD cidVal 0 = curLen := List.getD_eq_getElem _ _ (by wr_omega)
        rcases hr_cid cidVal hcid_lt with ⟨hcur_le, hcur_sort, hcur_mem, hcur_card⟩
        rw [← hlenCur, hcurLen_get] at hcur_le hcur_sort hcur_mem hcur_card
        rw [← hflatCur] at hcur_sort hcur_mem
        have hoff_le : cidVal * d.B ≤ d.numComps * d.B := Nat.mul_le_mul_right d.B (le_of_lt hcid_lt)
        have hoff1_le : (cidVal + 1) * d.B ≤ d.numComps * d.B := Nat.mul_le_mul_right d.B hcid_lt
        have hoff_ws : cidVal * d.B < 2 ^ ws := by wr_omega
        have hpF_off : pIface + cidVal * d.B < 2 ^ ws := by
          by_cases hB0 : d.B = 0
          · rw [hB0]; simp; assumption
          · have hpos : 0 < d.numComps * d.B := Nat.mul_pos (by wr_omega) (by wr_omega)
            have := hpF_end hpos
            have hadd : cidVal * d.B + d.B = (cidVal + 1) * d.B := by ring
            wr_omega
        have hrow_len : (flatRow flatCur d.B cidVal).length = d.B := flatRow_length hflatCur_len hcid_lt
        have hcap_v : vVal ∈ (flatRow flatCur d.B cidVal).take curLen ∨ curLen < (flatRow flatCur d.B cidVal).length := by
          by_cases hm : vVal ∈ (flatRow flatCur d.B cidVal).take curLen
          · exact Or.inl hm
          · right
            have hv_not : vVal ∉ refGraftEdgeIfaceSet d.edgeU d.edgeV d.inX d.mapV d.compId e cidVal :=
              fun h => hm ((hcur_mem vVal).mpr h)
            have hv_in_fin : vVal ∈ refGraftEdgeIfaceSet d.edgeU d.edgeV d.inX d.mapV d.compId d.nEdges cidVal := by
              unfold refGraftEdgeIfaceSet
              apply Finset.mem_union_left
              exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr he_lt,
                by rw [hu_get]; exact hxu0, by rw [hv_get]; exact hxv1,
                by rw [hu_get, hmu_get, hcid_get]⟩, hv_get⟩
            have hsub : insert vVal (refGraftEdgeIfaceSet d.edgeU d.edgeV d.inX d.mapV d.compId e cidVal) ⊆
                refGraftEdgeIfaceSet d.edgeU d.edgeV d.inX d.mapV d.compId d.nEdges cidVal := by
              intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact hv_in_fin
              · unfold refGraftEdgeIfaceSet at hx' ⊢
                exact Finset.union_subset_union
                  (Finset.image_subset_image (Finset.filter_subset_filter _ (Finset.range_mono (by wr_omega))))
                  (Finset.image_subset_image (Finset.filter_subset_filter _ (Finset.range_mono (by wr_omega)))) hx'
            have hlt_c := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem hv_not] at hlt_c
            have := hcard_le cidVal hcid_lt; wr_omega
        have hins_props := refGraftInsertSortedModel_props curLen vVal (flatRow flatCur d.B cidVal)
          (by wr_omega) hcur_sort hcap_v
        wr_set ins := refGraftInsertSortedModel curLen vVal (flatRow flatCur d.B cidVal)
        sep_step -- seq_assoc
        sep_step -- uid := mem[pMapV + u] - 1
        have huid1 : uid = muVal - 1 := huid; subst huid1
        sep_step -- seq_assoc
        sep_step -- cid := mem[pCompId + uid]
        have hcid1 : cid = cidVal := hcid; subst hcid1
        sep_step -- seq_assoc
        sep_step -- len := mem[pIfaceLen + cid]
        sep_step -- seq_assoc
        sep_step -- off := cid * B
        have hoff1 : off = cidVal * d.B := hoff; subst hoff1
        sep_step -- seq_assoc
        sep_apply (assn_flat_split_row pIface hflatCur_len hcid_lt)
        sep_step from (RefGraftInsertSortedIn.mk curLen vVal (flatRow flatCur d.B cidVal))
        sep_apply (assn_flat_set_row pIface hflatCur_len (by rw [hins_props.1, hrow_len]) hcid_lt).symm
        sep_step -- mem[pIfaceLen + cid] := len2
        have hinv' : RefGraftIfaceFromEdgesInv d (e + 1) (lenCur.set cidVal ins.1) (flatSetRow flatCur d.B cidVal ins.2) := by
          rw [RefGraftIfaceFromEdgesInv_def]; dsimp only [refGraftIfaceFromEdgesModel]
          rw [hu_get, hv_get, hxu_get, hxv_get, ite_eq_left_iff.mpr fun h => absurd hcond_1 h,
            ite_eq_left_iff.mpr fun h => absurd hcond_2 h, hmu_get, hcid_get, ← hlenCur, ← hflatCur, hcurLen_get]
          exact ⟨by wr_omega, rfl, rfl⟩
        sep_step -- e := e + 1
      · sep_step -- skip
        have hinv' : RefGraftIfaceFromEdgesInv d (e + 1) lenCur flatCur := by
          rw [RefGraftIfaceFromEdgesInv_def]; dsimp only [refGraftIfaceFromEdgesModel]
          rw [hu_get, hv_get, hxu_get, hxv_get, ite_eq_left_iff.mpr fun h => absurd hcond_1 h,
            ite_eq_right_iff.mpr fun h => absurd h hcond_2]
          exact ⟨by wr_omega, hlenCur, hflatCur⟩
        sep_step -- e := e + 1
    · have hxuNe : d.inX.getD uVal 0 ≠ 0 := by rw [hxu_get]; exact hcond_1
      sep_step -- if xv == 0
      · have hxv0 : d.inX.getD vVal 0 = 0 := by rw [hxv_get]; exact hcond_2
        obtain ⟨hmv_pos, hmv_lt, hcid_lt⟩ := hcase2 hxuNe hxv0
        have hpM_v : pMapV + vVal < 2 ^ ws := by have := hpM_end (by wr_omega); wr_omega
        wr_set mvVal := d.mapV[vVal]'(by wr_omega)
        have hmv_get : d.mapV.getD vVal 0 = mvVal := List.getD_eq_getElem _ _ (by wr_omega)
        rw [hmv_get] at hmv_pos hmv_lt hcid_lt
        have hpC_vid : pCompId + (mvVal - 1) < 2 ^ ws := by have := hpC_end (by wr_omega); wr_omega
        wr_set cidVal := d.compId[mvVal - 1]'hmv_lt
        have hcid_get : d.compId.getD (mvVal - 1) 0 = cidVal := List.getD_eq_getElem _ _ hmv_lt
        rw [hcid_get] at hcid_lt
        have hpL_cid : pIfaceLen + cidVal < 2 ^ ws := by have := hpL_end (by wr_omega); wr_omega
        wr_set curLen := lenCur[cidVal]'(by wr_omega)
        have hcurLen_get : lenCur.getD cidVal 0 = curLen := List.getD_eq_getElem _ _ (by wr_omega)
        rcases hr_cid cidVal hcid_lt with ⟨hcur_le, hcur_sort, hcur_mem, hcur_card⟩
        rw [← hlenCur, hcurLen_get] at hcur_le hcur_sort hcur_mem hcur_card
        rw [← hflatCur] at hcur_sort hcur_mem
        have hoff_le : cidVal * d.B ≤ d.numComps * d.B := Nat.mul_le_mul_right d.B (le_of_lt hcid_lt)
        have hoff1_le : (cidVal + 1) * d.B ≤ d.numComps * d.B := Nat.mul_le_mul_right d.B hcid_lt
        have hoff_ws : cidVal * d.B < 2 ^ ws := by wr_omega
        have hpF_off : pIface + cidVal * d.B < 2 ^ ws := by
          by_cases hB0 : d.B = 0
          · rw [hB0]; simp; assumption
          · have hpos : 0 < d.numComps * d.B := Nat.mul_pos (by wr_omega) (by wr_omega)
            have := hpF_end hpos
            have hadd : cidVal * d.B + d.B = (cidVal + 1) * d.B := by ring
            wr_omega
        have hrow_len : (flatRow flatCur d.B cidVal).length = d.B := flatRow_length hflatCur_len hcid_lt
        have hcap_u : uVal ∈ (flatRow flatCur d.B cidVal).take curLen ∨ curLen < (flatRow flatCur d.B cidVal).length := by
          by_cases hm : uVal ∈ (flatRow flatCur d.B cidVal).take curLen
          · exact Or.inl hm
          · right
            have hu_not : uVal ∉ refGraftEdgeIfaceSet d.edgeU d.edgeV d.inX d.mapV d.compId e cidVal :=
              fun h => hm ((hcur_mem uVal).mpr h)
            have hu_in_fin : uVal ∈ refGraftEdgeIfaceSet d.edgeU d.edgeV d.inX d.mapV d.compId d.nEdges cidVal := by
              unfold refGraftEdgeIfaceSet
              apply Finset.mem_union_right
              exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr he_lt,
                by rw [hu_get]; exact hxuNe, by rw [hv_get]; exact hxv0,
                by rw [hv_get, hmv_get, hcid_get]⟩, hu_get⟩
            have hsub : insert uVal (refGraftEdgeIfaceSet d.edgeU d.edgeV d.inX d.mapV d.compId e cidVal) ⊆
                refGraftEdgeIfaceSet d.edgeU d.edgeV d.inX d.mapV d.compId d.nEdges cidVal := by
              intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact hu_in_fin
              · unfold refGraftEdgeIfaceSet at hx' ⊢
                exact Finset.union_subset_union
                  (Finset.image_subset_image (Finset.filter_subset_filter _ (Finset.range_mono (by wr_omega))))
                  (Finset.image_subset_image (Finset.filter_subset_filter _ (Finset.range_mono (by wr_omega)))) hx'
            have hlt_c := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem hu_not] at hlt_c
            have := hcard_le cidVal hcid_lt; wr_omega
        have hins_props := refGraftInsertSortedModel_props curLen uVal (flatRow flatCur d.B cidVal)
          (by wr_omega) hcur_sort hcap_u
        wr_set ins := refGraftInsertSortedModel curLen uVal (flatRow flatCur d.B cidVal)
        sep_step -- seq_assoc
        sep_step -- vid := mem[pMapV + v] - 1
        have hvid1 : vid = mvVal - 1 := hvid; subst hvid1
        sep_step -- seq_assoc
        sep_step -- cid := mem[pCompId + vid]
        have hcid1 : cid = cidVal := hcid; subst hcid1
        sep_step -- seq_assoc
        sep_step -- len := mem[pIfaceLen + cid]
        sep_step -- seq_assoc
        sep_step -- off := cid * B
        have hoff1 : off = cidVal * d.B := hoff; subst hoff1
        sep_step -- seq_assoc
        sep_apply (assn_flat_split_row pIface hflatCur_len hcid_lt)
        sep_step from (RefGraftInsertSortedIn.mk curLen uVal (flatRow flatCur d.B cidVal))
        sep_apply (assn_flat_set_row pIface hflatCur_len (by rw [hins_props.1, hrow_len]) hcid_lt).symm
        sep_step -- mem[pIfaceLen + cid] := len2
        have hinv' : RefGraftIfaceFromEdgesInv d (e + 1) (lenCur.set cidVal ins.1) (flatSetRow flatCur d.B cidVal ins.2) := by
          rw [RefGraftIfaceFromEdgesInv_def]; dsimp only [refGraftIfaceFromEdgesModel]
          rw [hu_get, hv_get, hxu_get, hxv_get, ite_eq_right_iff.mpr fun h => absurd h hcond_1,
            ite_eq_left_iff.mpr fun h => absurd hcond_2 h, hmv_get, hcid_get, ← hlenCur, ← hflatCur, hcurLen_get]
          exact ⟨by wr_omega, rfl, rfl⟩
        sep_step -- e := e + 1
      · sep_step -- skip
        have hinv' : RefGraftIfaceFromEdgesInv d (e + 1) lenCur flatCur := by
          rw [RefGraftIfaceFromEdgesInv_def]; dsimp only [refGraftIfaceFromEdgesModel]
          rw [hu_get, hv_get, hxu_get, hxv_get, ite_eq_right_iff.mpr fun h => absurd h hcond_1,
            ite_eq_right_iff.mpr fun h => absurd h hcond_2]
          exact ⟨by wr_omega, hlenCur, hflatCur⟩
        sep_step -- e := e + 1
  · rw [RefGraftIfaceFromEdgesInv_def] at hinv
    rcases hinv with ⟨he_le, hlenCur, hflatCur⟩
    have he_eq : e = d.nEdges := by wr_omega
    subst he_eq; subst hlenCur; subst hflatCur
    sep_step -- return 0
  · rw [RefGraftIfaceFromEdgesInv_def]; exact ⟨Nat.zero_le _, rfl, rfl⟩

end RefGraftIfaceFromEdges

/-! ## Section 3: Inserting Blockage Interfaces (`refGraftIfaceBlkRow`, `refGraftIfaceFromBlks`) -/

section RefGraftIfaceFromBlks

/-- Inner pure model: scans `j = 0 .. k - 1` of `bagRow`, inserting `v` into `(curLen, ifaceRow)`
whenever `inX[v] = 1`. -/
def refGraftIfaceBlkRowModel (bagRow inX : List ℕ) : ℕ → ℕ → List ℕ → ℕ × List ℕ
  | 0, curLen, ifaceRow => (curLen, ifaceRow)
  | j + 1, curLen, ifaceRow =>
    let r := refGraftIfaceBlkRowModel bagRow inX j curLen ifaceRow
    let v := bagRow.getD j 0
    if inX.getD v 0 = 1 then
      refGraftInsertSortedModel r.1 v r.2
    else r

/-- `Finset` of `X`-vertices in `bagRow[0..k)`. -/
def refGraftBagRowXSet (bagRow inX : List ℕ) (k : ℕ) : Finset ℕ :=
  ((Finset.range k).filter fun j => inX.getD (bagRow.getD j 0) 0 = 1).image (fun j => bagRow.getD j 0)

lemma refGraftIfaceBlkRowModel_props (bagRow inX : List ℕ) (bLen curLen0 : ℕ) (ifaceRow0 : List ℕ)
    (hlen0 : curLen0 ≤ ifaceRow0.length) (hsort0 : (ifaceRow0.take curLen0).Pairwise (· < ·))
    (hcard_le : ((ifaceRow0.take curLen0).toFinset ∪ refGraftBagRowXSet bagRow inX bLen).card ≤ ifaceRow0.length) :
    ∀ k ≤ bLen,
      let r := refGraftIfaceBlkRowModel bagRow inX k curLen0 ifaceRow0
      r.2.length = ifaceRow0.length ∧ r.1 ≤ ifaceRow0.length ∧
      (r.2.take r.1).Pairwise (· < ·) ∧
      (∀ x, x ∈ r.2.take r.1 ↔ x ∈ ifaceRow0.take curLen0 ∨ x ∈ refGraftBagRowXSet bagRow inX k) ∧
      r.1 = ((ifaceRow0.take curLen0).toFinset ∪ refGraftBagRowXSet bagRow inX k).card := by
  intro k hk
  induction k with
  | zero =>
    dsimp only [refGraftIfaceBlkRowModel]
    have hnodup0 : (ifaceRow0.take curLen0).Nodup := hsort0.imp (fun h => ne_of_lt h)
    refine ⟨rfl, hlen0, hsort0, fun x => by simp [refGraftBagRowXSet], ?_⟩
    simp only [refGraftBagRowXSet, Finset.range_zero, Finset.filter_empty, Finset.image_empty, Finset.union_empty]
    rw [List.toFinset_card_of_nodup hnodup0, List.length_take]; wr_omega
  | succ k ih =>
    rcases ih (by wr_omega) with ⟨hr_rlen, hr_len_le, hr_sort, hr_mem, hr_card⟩
    simp only [refGraftIfaceBlkRowModel]
    wr_set r := refGraftIfaceBlkRowModel bagRow inX k curLen0 ifaceRow0
    wr_set v := bagRow.getD k 0
    by_cases hvX : inX.getD v 0 = 1
    · rw [ite_eq_left_iff.mpr fun h => absurd hvX h]
      have hset_upd : refGraftBagRowXSet bagRow inX (k + 1) = insert v (refGraftBagRowXSet bagRow inX k) := by
        ext x; unfold refGraftBagRowXSet
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
        constructor
        · rintro ⟨j, ⟨hj, hjx⟩, rfl⟩
          by_cases hjk : j = k
          · subst hjk; exact Or.inl rfl
          · exact Or.inr ⟨j, ⟨by wr_omega, hjx⟩, rfl⟩
        · rintro (rfl | ⟨j, ⟨hj, hjx⟩, rfl⟩)
          · exact ⟨k, ⟨by wr_omega, hvX⟩, rfl⟩
          · exact ⟨j, ⟨by wr_omega, hjx⟩, rfl⟩
      have hcap : v ∈ r.2.take r.1 ∨ r.1 < r.2.length := by
        by_cases hm : v ∈ r.2.take r.1
        · exact Or.inl hm
        · right
          have hv_not : v ∉ (ifaceRow0.take curLen0).toFinset ∪ refGraftBagRowXSet bagRow inX k := by
            rw [Finset.mem_union, List.mem_toFinset]; intro h; exact hm ((hr_mem v).mpr h)
          have hsub : insert v ((ifaceRow0.take curLen0).toFinset ∪ refGraftBagRowXSet bagRow inX k) ⊆
              (ifaceRow0.take curLen0).toFinset ∪ refGraftBagRowXSet bagRow inX bLen := by
            rw [← Finset.union_insert, ← hset_upd]
            exact Finset.union_subset_union_right
              (Finset.image_subset_image (Finset.filter_subset_filter _ (Finset.range_mono (by wr_omega))))
          have hc := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hv_not] at hc; wr_omega
      have hins := refGraftInsertSortedModel_props r.1 v r.2 (by wr_omega) hr_sort hcap
      wr_set ins := refGraftInsertSortedModel r.1 v r.2
      rcases hins with ⟨hins_rlen, hins_len, hins_sort, hins_mem⟩
      have hmem_f : ∀ x, x ∈ ins.2.take ins.1 ↔ x ∈ ifaceRow0.take curLen0 ∨ x ∈ refGraftBagRowXSet bagRow inX (k + 1) := by
        intro x; rw [hins_mem x, hr_mem x, hset_upd, Finset.mem_insert]; tauto
      have hnodup : (ins.2.take ins.1).Nodup := hins_sort.imp (fun h => ne_of_lt h)
      have hfin : (ins.2.take ins.1).toFinset = (ifaceRow0.take curLen0).toFinset ∪ refGraftBagRowXSet bagRow inX (k + 1) := by
        ext x; rw [List.mem_toFinset, Finset.mem_union, List.mem_toFinset, hmem_f x]
      have hcard_eq : ins.1 = ((ifaceRow0.take curLen0).toFinset ∪ refGraftBagRowXSet bagRow inX (k + 1)).card := by
        rw [← hfin, List.toFinset_card_of_nodup hnodup, List.length_take]; wr_omega
      exact ⟨by rw [hins_rlen, hr_rlen], by wr_omega, hins_sort, hmem_f, hcard_eq⟩
    · rw [ite_eq_right_iff.mpr fun h => absurd h hvX]
      have hset_eq : refGraftBagRowXSet bagRow inX (k + 1) = refGraftBagRowXSet bagRow inX k := by
        ext x; unfold refGraftBagRowXSet
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨j, ⟨hj, hjx⟩, rfl⟩
          by_cases hjk : j = k
          · subst hjk; exact absurd hjx hvX
          · exact ⟨j, ⟨by wr_omega, hjx⟩, rfl⟩
        · rintro ⟨j, ⟨hj, hjx⟩, rfl⟩
          exact ⟨j, ⟨by wr_omega, hjx⟩, rfl⟩
      rw [hset_eq]; exact ⟨hr_rlen, hr_len_le, hr_sort, hr_mem, hr_card⟩

wram_def refGraftIfaceBlkRow (insSortedP : ℕ) (pBagRow, bLen, pInX, pIfaceRow, curLen) {
  j := 0
  len := curLen
  while j < bLen {
    v := mem[pBagRow + j]
    xv := mem[pInX + v]
    if xv == 1 {
      len := insSortedP(pIfaceRow, len, v)
    }
    j := j + 1
  }
  return len
}

structure RefGraftIfaceBlkRowIn where
  bLen : ℕ
  curLen0 : ℕ
  bagRow : List ℕ
  inX : List ℕ
  ifaceRow0 : List ℕ

def refGraftIfaceBlkRowSpec (ws : ℕ) : Spec RefGraftIfaceBlkRowIn where
  pre := fun d args =>
    ⨆ (pBagRow : ℕ) (pInX : ℕ) (pIfaceRow : ℕ),
      ⌜args = [pBagRow, d.bLen, pInX, pIfaceRow, d.curLen0] ∧
        d.bLen ≤ d.bagRow.length ∧ d.curLen0 ≤ d.ifaceRow0.length ∧
        (d.ifaceRow0.take d.curLen0).Pairwise (· < ·) ∧
        (∀ j < d.bLen, d.bagRow.getD j 0 < d.inX.length) ∧
        ((d.ifaceRow0.take d.curLen0).toFinset ∪ refGraftBagRowXSet d.bagRow d.inX d.bLen).card ≤ d.ifaceRow0.length ∧
        d.bagRow.length + d.ifaceRow0.length + 64 < 2 ^ ws⌝ *
      Assn.list pBagRow d.bagRow * Assn.list pInX d.inX * Assn.list pIfaceRow d.ifaceRow0
  post := fun d args outLen =>
    ⨆ (pBagRow : ℕ) (pInX : ℕ) (pIfaceRow : ℕ),
      let r := refGraftIfaceBlkRowModel d.bagRow d.inX d.bLen d.curLen0 d.ifaceRow0
      ⌜args = [pBagRow, d.bLen, pInX, pIfaceRow, d.curLen0] ∧ outLen = r.1⌝ *
      Assn.list pBagRow d.bagRow * Assn.list pInX d.inX * Assn.list pIfaceRow r.2

private irreducible_def RefGraftIfaceBlkRowInv (d : RefGraftIfaceBlkRowIn)
    (j len : ℕ) (rowCur : List ℕ) : Prop :=
  let r := refGraftIfaceBlkRowModel d.bagRow d.inX j d.curLen0 d.ifaceRow0
  j ≤ d.bLen ∧ len = r.1 ∧ rowCur = r.2

set_option maxHeartbeats 800000 in
theorem refGraftIfaceBlkRow_meets {ws : ℕ} {prog : Program} {f insSortedP : ℕ}
    (hp : prog.procs[f]? = some (refGraftIfaceBlkRow insSortedP))
    (hins : Meets ws prog insSortedP ((refGraftInsertSortedSpec ws).withCost fun d _ => 110 * d.len + 145)) :
    Meets ws prog f ((refGraftIfaceBlkRowSpec ws).withCost fun d _ =>
      d.bLen * (110 * d.ifaceRow0.length + 200) + 30) := by
  sep_enter d with hbL hcur0 hsort0 hbagOk hcard_le hws
  sep_words
  have hpB_end : 0 < d.bagRow.length → pBagRow + d.bagRow.length ≤ 2 ^ ws := fun h =>
    hwords (List.ne_nil_of_length_pos h)
  have hpX_end : 0 < d.inX.length → pInX + d.inX.length ≤ 2 ^ ws := fun h =>
    hwords_2 (List.ne_nil_of_length_pos h)
  sep_step -- j := 0
  sep_step -- len := curLen
  sep_while (fun st : ℕ × ℕ × List ℕ × ℕ × ℕ =>
    (⟨[pBagRow, d.bLen, pInX, pIfaceRow, d.curLen0, st.1, st.2.1, st.2.2.2.1, st.2.2.2.2],
      RefGraftIfaceBlkRowInv d st.1 st.2.1 st.2.2.1,
      (d.bLen - st.1) * (110 * d.ifaceRow0.length + 200) + 12,
      [Assn.list pBagRow d.bagRow, Assn.list pInX d.inX, Assn.list pIfaceRow st.2.2.1]⟩ : SInv))
    (fun st => d.bLen - st.1)
    from (0, d.curLen0, d.ifaceRow0, 0, 0)
    with ⟨j, len, rowCur, v0, xv0⟩
  · rw [RefGraftIfaceBlkRowInv_def] at hinv
    rcases hinv with ⟨hj_le, hlen_eq, hrow_eq⟩
    have hj_lt : j < d.bLen := by wr_omega
    have hprops := refGraftIfaceBlkRowModel_props d.bagRow d.inX d.bLen d.curLen0 d.ifaceRow0
      hcur0 hsort0 hcard_le j (by wr_omega)
    rcases hprops with ⟨hr_rlen, hr_len, hr_sort, hr_mem, hr_card⟩
    rw [← hlen_eq] at hr_len hr_sort hr_mem hr_card
    rw [← hrow_eq] at hr_rlen hr_sort hr_mem
    have hmul_sub : (d.bLen - j) * (110 * d.ifaceRow0.length + 200) =
        (110 * d.ifaceRow0.length + 200) + (d.bLen - (j + 1)) * (110 * d.ifaceRow0.length + 200) := by
      have : d.bLen - j = 1 + (d.bLen - (j + 1)) := by wr_omega
      rw [this]; ring
    wr_set vVal := d.bagRow[j]'(by wr_omega)
    have hv_get : d.bagRow.getD j 0 = vVal := List.getD_eq_getElem _ _ (by wr_omega)
    have hv_lt : vVal < d.inX.length := by have := hbagOk j hj_lt; rwa [hv_get] at this
    wr_set xvVal := d.inX[vVal]'hv_lt
    have hxv_get : d.inX.getD vVal 0 = xvVal := List.getD_eq_getElem _ _ hv_lt
    have hpB_j : pBagRow + j < 2 ^ ws := by have := hpB_end (by wr_omega); wr_omega
    have hpX_v : pInX + vVal < 2 ^ ws := by have := hpX_end (by wr_omega); wr_omega
    sep_step -- v := mem[pBagRow + j]
    have hv1 : v = vVal := hv; subst hv1
    sep_step -- xv := mem[pInX + v]
    have hxv1 : xv = xvVal := hxv; subst hxv1
    sep_step -- if xv == 1
    · have hxv1 : d.inX.getD vVal 0 = 1 := by rw [hxv_get]; exact hcond_1
      have hcap : vVal ∈ rowCur.take len ∨ len < rowCur.length := by
        by_cases hm : vVal ∈ rowCur.take len
        · exact Or.inl hm
        · right
          have hv_not : vVal ∉ (d.ifaceRow0.take d.curLen0).toFinset ∪ refGraftBagRowXSet d.bagRow d.inX j := by
            rw [Finset.mem_union, List.mem_toFinset]; intro h; exact hm ((hr_mem vVal).mpr h)
          have hv_in : vVal ∈ refGraftBagRowXSet d.bagRow d.inX d.bLen := by
            unfold refGraftBagRowXSet
            exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_lt,
              by rw [hv_get]; exact hxv1⟩, hv_get⟩
          have hsub : insert vVal ((d.ifaceRow0.take d.curLen0).toFinset ∪ refGraftBagRowXSet d.bagRow d.inX j) ⊆
              (d.ifaceRow0.take d.curLen0).toFinset ∪ refGraftBagRowXSet d.bagRow d.inX d.bLen := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact Finset.mem_union_right _ hv_in
            · exact Finset.union_subset_union_right
                (Finset.image_subset_image (Finset.filter_subset_filter _ (Finset.range_mono (by wr_omega)))) hx'
          have hc := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hv_not] at hc; wr_omega
      sep_step from (RefGraftInsertSortedIn.mk len vVal rowCur)
      have hinv' : RefGraftIfaceBlkRowInv d (j + 1)
          (refGraftInsertSortedModel len vVal rowCur).1
          (refGraftInsertSortedModel len vVal rowCur).2 := by
        rw [RefGraftIfaceBlkRowInv_def]; dsimp only [refGraftIfaceBlkRowModel]
        rw [hv_get, hxv_get, ite_eq_left_iff.mpr fun h => absurd hcond_1 h, ← hlen_eq, ← hrow_eq]
        exact ⟨by wr_omega, rfl, rfl⟩
      sep_step -- j := j + 1
    · sep_step -- skip
      have hinv' : RefGraftIfaceBlkRowInv d (j + 1) len rowCur := by
        rw [RefGraftIfaceBlkRowInv_def]; dsimp only [refGraftIfaceBlkRowModel]
        rw [hv_get, hxv_get, ite_eq_right_iff.mpr fun h => absurd h hcond_1]
        exact ⟨by wr_omega, hlen_eq, hrow_eq⟩
      sep_step -- j := j + 1
  · rw [RefGraftIfaceBlkRowInv_def] at hinv
    rcases hinv with ⟨hj_le, hlen_eq, hrow_eq⟩
    have hj_eq : j = d.bLen := by wr_omega
    subst hj_eq; subst hlen_eq; subst hrow_eq
    sep_step -- return len
  · rw [RefGraftIfaceBlkRowInv_def]; exact ⟨Nat.zero_le _, rfl, rfl⟩

/-- Outer pure model: scans blockages `bIdx = 0 .. k - 1`, inserting `D.bag (blk[bIdx]) ∩ X`
into `iface[compId[numV + bIdx]]`. -/
def refGraftIfaceFromBlksModel (numV B : ℕ) (blk bagLen bagFlat inX compId : List ℕ) :
    ℕ → List ℕ → List ℕ → List ℕ × List ℕ
  | 0, lenL, flatL => (lenL, flatL)
  | k + 1, lenL, flatL =>
    let r := refGraftIfaceFromBlksModel numV B blk bagLen bagFlat inX compId k lenL flatL
    let b := blk.getD k 0
    let bLen := bagLen.getD b 0
    let cid := compId.getD (numV + k) 0
    let curLen := r.1.getD cid 0
    let res := refGraftIfaceBlkRowModel (flatRow bagFlat B b) inX bLen curLen (flatRow r.2 B cid)
    (r.1.set cid res.1, flatSetRow r.2 B cid res.2)

/-- `Finset` of `X`-vertices contributed to `cid` by blockages `0 .. k - 1`. -/
def refGraftBlkIfaceSet (numV B : ℕ) (blk bagLen bagFlat inX compId : List ℕ) (k cid : ℕ) : Finset ℕ :=
  ((Finset.range k).filter fun bIdx => compId.getD (numV + bIdx) 0 = cid).biUnion fun bIdx =>
    refGraftBagRowXSet (flatRow bagFlat B (blk.getD bIdx 0)) inX (bagLen.getD (blk.getD bIdx 0) 0)

lemma refGraftIfaceFromBlksModel_props (numComps numV nBlk B : ℕ)
    (blk bagLen bagFlat inX compId : List ℕ)
    (hcid_ok : ∀ bIdx < nBlk, compId.getD (numV + bIdx) 0 < numComps)
    (len0 flat0 : List ℕ) (S0 : ℕ → Finset ℕ)
    (hlen0 : len0.length = numComps) (hflat0 : flat0.length = numComps * B)
    (hinit : ∀ cid < numComps,
      len0.getD cid 0 ≤ B ∧
      ((flatRow flat0 B cid).take (len0.getD cid 0)).Pairwise (· < ·) ∧
      (∀ x, x ∈ (flatRow flat0 B cid).take (len0.getD cid 0) ↔ x ∈ S0 cid) ∧
      len0.getD cid 0 = (S0 cid).card)
    (hcard_le : ∀ cid < numComps,
      (S0 cid ∪ refGraftBlkIfaceSet numV B blk bagLen bagFlat inX compId nBlk cid).card ≤ B) :
    ∀ k ≤ nBlk,
      let r := refGraftIfaceFromBlksModel numV B blk bagLen bagFlat inX compId k len0 flat0
      r.1.length = numComps ∧ r.2.length = numComps * B ∧
      ∀ cid < numComps,
        r.1.getD cid 0 ≤ B ∧
        ((flatRow r.2 B cid).take (r.1.getD cid 0)).Pairwise (· < ·) ∧
        (∀ x, x ∈ (flatRow r.2 B cid).take (r.1.getD cid 0) ↔
          x ∈ S0 cid ∪ refGraftBlkIfaceSet numV B blk bagLen bagFlat inX compId k cid) ∧
        r.1.getD cid 0 = (S0 cid ∪ refGraftBlkIfaceSet numV B blk bagLen bagFlat inX compId k cid).card := by
  intro k hk
  induction k with
  | zero =>
    dsimp only [refGraftIfaceFromBlksModel]
    refine ⟨hlen0, hflat0, fun cid hcid => ?_⟩
    simp only [refGraftBlkIfaceSet, Finset.range_zero, Finset.filter_empty, Finset.biUnion_empty, Finset.union_empty]
    exact hinit cid hcid
  | succ k ih =>
    rcases ih (by wr_omega) with ⟨hr1_len, hr2_len, hr_cid⟩
    simp only [refGraftIfaceFromBlksModel]
    wr_set r := refGraftIfaceFromBlksModel numV B blk bagLen bagFlat inX compId k len0 flat0
    wr_set b := blk.getD k 0
    wr_set bLen := bagLen.getD b 0
    wr_set cid := compId.getD (numV + k) 0
    have hcid : cid < numComps := hcid_ok k (by wr_omega)
    wr_set curLen := r.1.getD cid 0
    wr_set row0 := flatRow r.2 B cid
    have hrow0_len : row0.length = B := flatRow_length hr2_len hcid
    rcases hr_cid cid hcid with ⟨hcur_le, hcur_sort, hcur_mem, hcur_card⟩
    have hfin0 : (row0.take curLen).toFinset = S0 cid ∪ refGraftBlkIfaceSet numV B blk bagLen bagFlat inX compId k cid := by
      ext x; rw [List.mem_toFinset, hcur_mem x]
    have hblk_upd : ∀ c < numComps,
        refGraftBlkIfaceSet numV B blk bagLen bagFlat inX compId (k + 1) c =
          if c = cid then
            refGraftBlkIfaceSet numV B blk bagLen bagFlat inX compId k c ∪
              refGraftBagRowXSet (flatRow bagFlat B b) inX bLen
          else refGraftBlkIfaceSet numV B blk bagLen bagFlat inX compId k c := by
      intro c hc
      ext x; unfold refGraftBlkIfaceSet
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range]
      by_cases hcc : c = cid
      · subst hcc; simp only [↓reduceIte, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨j, ⟨hj, hjc⟩, hxj⟩
          by_cases hjk : j = k
          · subst hjk; exact Or.inr hxj
          · exact Or.inl ⟨j, ⟨by wr_omega, hjc⟩, hxj⟩
        · rintro (⟨j, ⟨hj, hjc⟩, hxj⟩ | hxk)
          · exact ⟨j, ⟨by wr_omega, hjc⟩, hxj⟩
          · exact ⟨k, ⟨by wr_omega, rfl⟩, hxk⟩
      · simp only [hcc, ↓reduceIte, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨j, ⟨hj, hjc⟩, hxj⟩
          by_cases hjk : j = k
          · subst hjk; exact absurd hjc.symm hcc
          · exact ⟨j, ⟨by wr_omega, hjc⟩, hxj⟩
        · rintro ⟨j, ⟨hj, hjc⟩, hxj⟩
          exact ⟨j, ⟨by wr_omega, hjc⟩, hxj⟩
    have hcard_row : ((row0.take curLen).toFinset ∪ refGraftBagRowXSet (flatRow bagFlat B b) inX bLen).card ≤ row0.length := by
      rw [hrow0_len, hfin0, Finset.union_assoc]
      have hsub : refGraftBlkIfaceSet numV B blk bagLen bagFlat inX compId k cid ∪
            refGraftBagRowXSet (flatRow bagFlat B b) inX bLen ⊆
          refGraftBlkIfaceSet numV B blk bagLen bagFlat inX compId nBlk cid := by
        have h1 := hblk_upd cid hcid; simp only [↓reduceIte] at h1
        rw [← h1]
        unfold refGraftBlkIfaceSet
        exact Finset.biUnion_subset_biUnion_of_subset_left _
          (Finset.filter_subset_filter _ (Finset.range_mono (by wr_omega)))
      exact le_trans (Finset.card_le_card (Finset.union_subset_union_right hsub)) (hcard_le cid hcid)
    have hrow_props := refGraftIfaceBlkRowModel_props (flatRow bagFlat B b) inX bLen curLen row0
      (by wr_omega) hcur_sort hcard_row bLen le_rfl
    wr_set res := refGraftIfaceBlkRowModel (flatRow bagFlat B b) inX bLen curLen row0
    rcases hrow_props with ⟨hres_rlen, hres_len, hres_sort, hres_mem, hres_card⟩
    refine ⟨by rw [List.length_set, hr1_len], flatSetRow_length hr2_len (by rw [hres_rlen, hrow0_len]) hcid, fun c hc => ?_⟩
    by_cases hcc : c = cid
    · subst hcc
      have hlen_c : (r.1.set cid res.1).getD cid 0 = res.1 := by
        rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hr1_len]; exact hc), List.getElem_set_self]
      have hrow_c : flatRow (flatSetRow r.2 B cid res.2) B cid = res.2 :=
        flatRow_flatSetRow_self hr2_len (by rw [hres_rlen, hrow0_len]) hc
      rw [hlen_c, hrow_c, hblk_upd cid hc, ite_eq_left_iff.mpr fun h => absurd rfl h]
      refine ⟨by wr_omega, hres_sort, fun x => ?_, ?_⟩
      · rw [hres_mem x, hcur_mem x, Finset.mem_union, Finset.mem_union, Finset.mem_union]; tauto
      · rw [hres_card, hfin0, Finset.union_assoc]
    · have hlen_c : (r.1.set cid res.1).getD c 0 = r.1.getD c 0 := by
        rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hr1_len]; exact hc),
          List.getElem_set_ne (Ne.symm hcc), ← List.getD_eq_getElem _ _ (by wr_omega)]
      have hrow_c : flatRow (flatSetRow r.2 B cid res.2) B c = flatRow r.2 B c :=
        flatRow_flatSetRow_ne hr2_len (by rw [hres_rlen, hrow0_len]) hcid hc hcc
      rw [hlen_c, hrow_c, hblk_upd c hc, ite_eq_right_iff.mpr fun h => absurd h hcc]
      exact hr_cid c hc

wram_def refGraftIfaceFromBlks (blkRowP : ℕ)
    (nBlk, numV, B, pBlk, pBagLen, pBag, pInX, pCompId, pIfaceLen, pIface) {
  bIdx := 0
  while bIdx < nBlk {
    b := mem[pBlk + bIdx]
    bLen := mem[pBagLen + b]
    cid := mem[pCompId + (numV + bIdx)]
    curLen := mem[pIfaceLen + cid]
    bOff := b * B
    cOff := cid * B
    newLen := blkRowP(pBag + bOff, bLen, pInX, pIface + cOff, curLen)
    mem[pIfaceLen + cid] := newLen
    bIdx := bIdx + 1
  }
  return 0
}

structure RefGraftIfaceFromBlksIn where
  nBlk : ℕ
  numV : ℕ
  numComps : ℕ
  cap : ℕ
  B : ℕ
  blk : List ℕ
  bagLen : List ℕ
  bagFlat : List ℕ
  inX : List ℕ
  compId : List ℕ
  ifaceLen0 : List ℕ
  ifaceFlat0 : List ℕ
  S0 : ℕ → Finset ℕ

def refGraftIfaceFromBlksSpec (ws : ℕ) : Spec RefGraftIfaceFromBlksIn where
  pre := fun d args =>
    ⨆ (pBlk : ℕ) (pBagLen : ℕ) (pBag : ℕ) (pInX : ℕ) (pCompId : ℕ) (pIfaceLen : ℕ) (pIface : ℕ),
      ⌜args = [d.nBlk, d.numV, d.B, pBlk, pBagLen, pBag, pInX, pCompId, pIfaceLen, pIface] ∧
        d.nBlk ≤ d.blk.length ∧ d.bagLen.length = d.cap ∧ d.bagFlat.length = d.cap * d.B ∧
        d.numV + d.nBlk ≤ d.compId.length ∧
        d.ifaceLen0.length = d.numComps ∧ d.ifaceFlat0.length = d.numComps * d.B ∧
        (∀ bIdx < d.nBlk,
          let b := d.blk.getD bIdx 0
          b < d.cap ∧ d.bagLen.getD b 0 ≤ d.B ∧
          d.compId.getD (d.numV + bIdx) 0 < d.numComps ∧
          ∀ j < d.bagLen.getD b 0, (flatRow d.bagFlat d.B b).getD j 0 < d.inX.length) ∧
        (∀ cid < d.numComps,
          d.ifaceLen0.getD cid 0 ≤ d.B ∧
          ((flatRow d.ifaceFlat0 d.B cid).take (d.ifaceLen0.getD cid 0)).Pairwise (· < ·) ∧
          (∀ x, x ∈ (flatRow d.ifaceFlat0 d.B cid).take (d.ifaceLen0.getD cid 0) ↔ x ∈ d.S0 cid) ∧
          d.ifaceLen0.getD cid 0 = (d.S0 cid).card) ∧
        (∀ cid < d.numComps,
          (d.S0 cid ∪ refGraftBlkIfaceSet d.numV d.B d.blk d.bagLen d.bagFlat d.inX d.compId d.nBlk cid).card ≤ d.B) ∧
        d.cap * d.B + d.numComps * d.B + d.numV + d.nBlk + d.B + 64 < 2 ^ ws⌝ *
      Assn.list pBlk d.blk * Assn.list pBagLen d.bagLen * Assn.list pBag d.bagFlat *
      Assn.list pInX d.inX * Assn.list pCompId d.compId *
      Assn.list pIfaceLen d.ifaceLen0 * Assn.list pIface d.ifaceFlat0
  post := fun d args o =>
    ⨆ (pBlk : ℕ) (pBagLen : ℕ) (pBag : ℕ) (pInX : ℕ) (pCompId : ℕ) (pIfaceLen : ℕ) (pIface : ℕ),
      let r := refGraftIfaceFromBlksModel d.numV d.B d.blk d.bagLen d.bagFlat d.inX d.compId d.nBlk d.ifaceLen0 d.ifaceFlat0
      ⌜args = [d.nBlk, d.numV, d.B, pBlk, pBagLen, pBag, pInX, pCompId, pIfaceLen, pIface] ∧ o = 0⌝ *
      Assn.list pBlk d.blk * Assn.list pBagLen d.bagLen * Assn.list pBag d.bagFlat *
      Assn.list pInX d.inX * Assn.list pCompId d.compId *
      Assn.list pIfaceLen r.1 * Assn.list pIface r.2

private irreducible_def RefGraftIfaceFromBlksInv (d : RefGraftIfaceFromBlksIn)
    (bIdx : ℕ) (lenCur flatCur : List ℕ) : Prop :=
  let r := refGraftIfaceFromBlksModel d.numV d.B d.blk d.bagLen d.bagFlat d.inX d.compId bIdx d.ifaceLen0 d.ifaceFlat0
  bIdx ≤ d.nBlk ∧ lenCur = r.1 ∧ flatCur = r.2

set_option maxHeartbeats 1200000 in
theorem refGraftIfaceFromBlks_meets {ws : ℕ} {prog : Program} {f blkRowP : ℕ}
    (hp : prog.procs[f]? = some (refGraftIfaceFromBlks blkRowP))
    (hrow : Meets ws prog blkRowP ((refGraftIfaceBlkRowSpec ws).withCost fun d _ =>
      d.bLen * (110 * d.ifaceRow0.length + 200) + 30)) :
    Meets ws prog f ((refGraftIfaceFromBlksSpec ws).withCost fun d _ =>
      d.nBlk * (110 * (d.B * d.B) + 200 * d.B + 110) + 30) := by
  sep_enter d with hblkL hblL hbfL hcompL hIL hIFL hblkOk hinit hcard_le hws
  sep_words
  have hcid_ok : ∀ bIdx < d.nBlk, d.compId.getD (d.numV + bIdx) 0 < d.numComps := fun bIdx hb =>
    (hblkOk bIdx hb).2.2.1
  have hpBlk_end : 0 < d.blk.length → pBlk + d.blk.length ≤ 2 ^ ws := fun h =>
    hwords (List.ne_nil_of_length_pos h)
  have hpBL_end : 0 < d.cap → pBagLen + d.cap ≤ 2 ^ ws := fun h => by
    have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpBF_end : 0 < d.cap * d.B → pBag + d.cap * d.B ≤ 2 ^ ws := fun h => by
    have := hwords_3 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpC_end : 0 < d.compId.length → pCompId + d.compId.length ≤ 2 ^ ws := fun h =>
    hwords_5 (List.ne_nil_of_length_pos h)
  have hpL_end : 0 < d.numComps → pIfaceLen + d.numComps ≤ 2 ^ ws := fun h => by
    have := hwords_6 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpF_end : 0 < d.numComps * d.B → pIface + d.numComps * d.B ≤ 2 ^ ws := fun h => by
    have := hwords_7 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  sep_step -- bIdx := 0
  sep_while (fun st : ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
    (⟨[d.nBlk, d.numV, d.B, pBlk, pBagLen, pBag, pInX, pCompId, pIfaceLen, pIface,
       st.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2.1,
       st.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.2],
      RefGraftIfaceFromBlksInv d st.1 st.2.1 st.2.2.1,
      (d.nBlk - st.1) * (110 * (d.B * d.B) + 200 * d.B + 110) + 12,
      [Assn.list pBlk d.blk, Assn.list pBagLen d.bagLen, Assn.list pBag d.bagFlat,
       Assn.list pInX d.inX, Assn.list pCompId d.compId,
       Assn.list pIfaceLen st.2.1, Assn.list pIface st.2.2.1]⟩ : SInv))
    (fun st => d.nBlk - st.1)
    from (0, d.ifaceLen0, d.ifaceFlat0, 0, 0, 0, 0, 0, 0, 0)
    with ⟨bIdx, lenCur, flatCur, b0, bl0, cid0, cl0, boff0, coff0, nl0⟩
  · rw [RefGraftIfaceFromBlksInv_def] at hinv
    rcases hinv with ⟨hb_le, hlenCur, hflatCur⟩
    have hb_lt : bIdx < d.nBlk := by wr_omega
    have hprops := refGraftIfaceFromBlksModel_props d.numComps d.numV d.nBlk d.B d.blk d.bagLen
      d.bagFlat d.inX d.compId hcid_ok d.ifaceLen0 d.ifaceFlat0 d.S0 hIL hIFL hinit hcard_le bIdx (by wr_omega)
    rcases hprops with ⟨hr1_len, hr2_len, hr_cid⟩
    have hlenCur_len : lenCur.length = d.numComps := by rw [hlenCur]; exact hr1_len
    have hflatCur_len : flatCur.length = d.numComps * d.B := by rw [hflatCur]; exact hr2_len
    have hmul_sub : (d.nBlk - bIdx) * (110 * (d.B * d.B) + 200 * d.B + 110) =
        (110 * (d.B * d.B) + 200 * d.B + 110) + (d.nBlk - (bIdx + 1)) * (110 * (d.B * d.B) + 200 * d.B + 110) := by
      have : d.nBlk - bIdx = 1 + (d.nBlk - (bIdx + 1)) := by wr_omega
      rw [this]; ring
    wr_set bVal := d.blk[bIdx]'(by wr_omega)
    have hb_get : d.blk.getD bIdx 0 = bVal := List.getD_eq_getElem _ _ (by wr_omega)
    obtain ⟨hb_cap, hbLen_le, hcid_lt, hbag_inX⟩ := hblkOk bIdx hb_lt
    rw [hb_get] at hb_cap hbLen_le hbag_inX
    wr_set bLenVal := d.bagLen[bVal]'(by wr_omega)
    have hbLen_get : d.bagLen.getD bVal 0 = bLenVal := List.getD_eq_getElem _ _ (by wr_omega)
    rw [hbLen_get] at hbLen_le hbag_inX
    wr_set cidVal := d.compId[d.numV + bIdx]'(by wr_omega)
    have hcid_get : d.compId.getD (d.numV + bIdx) 0 = cidVal := List.getD_eq_getElem _ _ (by wr_omega)
    rw [hcid_get] at hcid_lt
    wr_set curLenVal := lenCur[cidVal]'(by wr_omega)
    have hcurLen_get : lenCur.getD cidVal 0 = curLenVal := List.getD_eq_getElem _ _ (by wr_omega)
    rcases hr_cid cidVal hcid_lt with ⟨hcur_le, hcur_sort, hcur_mem, hcur_card⟩
    rw [← hlenCur, hcurLen_get] at hcur_le hcur_sort hcur_mem hcur_card
    rw [← hflatCur] at hcur_sort hcur_mem
    have hbrow_len : (flatRow d.bagFlat d.B bVal).length = d.B := flatRow_length hbfL hb_cap
    have hirow_len : (flatRow flatCur d.B cidVal).length = d.B := flatRow_length hflatCur_len hcid_lt
    have hboff_le : bVal * d.B ≤ d.cap * d.B := Nat.mul_le_mul_right d.B (le_of_lt hb_cap)
    have hboff1_le : (bVal + 1) * d.B ≤ d.cap * d.B := Nat.mul_le_mul_right d.B hb_cap
    have hcoff_le : cidVal * d.B ≤ d.numComps * d.B := Nat.mul_le_mul_right d.B (le_of_lt hcid_lt)
    have hcoff1_le : (cidVal + 1) * d.B ≤ d.numComps * d.B := Nat.mul_le_mul_right d.B hcid_lt
    have hpBlk_i : pBlk + bIdx < 2 ^ ws := by have := hpBlk_end (by wr_omega); wr_omega
    have hpBL_b : pBagLen + bVal < 2 ^ ws := by have := hpBL_end (by wr_omega); wr_omega
    have hpC_v : pCompId + (d.numV + bIdx) < 2 ^ ws := by have := hpC_end (by wr_omega); wr_omega
    have hpL_c : pIfaceLen + cidVal < 2 ^ ws := by have := hpL_end (by wr_omega); wr_omega
    have hpB_off : pBag + bVal * d.B < 2 ^ ws := by
      by_cases hB0 : d.B = 0
      · rw [hB0]; simp; assumption
      · have := hpBF_end (Nat.mul_pos (by wr_omega) (by wr_omega))
        have hadd : bVal * d.B + d.B = (bVal + 1) * d.B := by ring
        wr_omega
    have hpF_off : pIface + cidVal * d.B < 2 ^ ws := by
      by_cases hB0 : d.B = 0
      · rw [hB0]; simp; assumption
      · have := hpF_end (Nat.mul_pos (by wr_omega) (by wr_omega))
        have hadd : cidVal * d.B + d.B = (cidVal + 1) * d.B := by ring
        wr_omega
    have hcard_row : (((flatRow flatCur d.B cidVal).take curLenVal).toFinset ∪
        refGraftBagRowXSet (flatRow d.bagFlat d.B bVal) d.inX bLenVal).card ≤
        (flatRow flatCur d.B cidVal).length := by
      rw [hirow_len]
      have hfin0 : ((flatRow flatCur d.B cidVal).take curLenVal).toFinset =
          d.S0 cidVal ∪ refGraftBlkIfaceSet d.numV d.B d.blk d.bagLen d.bagFlat d.inX d.compId bIdx cidVal := by
        ext x; rw [List.mem_toFinset, hcur_mem x]
      rw [hfin0, Finset.union_assoc]
      have hsub : refGraftBlkIfaceSet d.numV d.B d.blk d.bagLen d.bagFlat d.inX d.compId bIdx cidVal ∪
            refGraftBagRowXSet (flatRow d.bagFlat d.B bVal) d.inX bLenVal ⊆
          refGraftBlkIfaceSet d.numV d.B d.blk d.bagLen d.bagFlat d.inX d.compId d.nBlk cidVal := by
        intro x hx
        unfold refGraftBlkIfaceSet at hx ⊢
        rcases Finset.mem_union.mp hx with hx1 | hx2
        · exact Finset.biUnion_subset_biUnion_of_subset_left _
            (Finset.filter_subset_filter _ (Finset.range_mono (by wr_omega))) hx1
        · exact Finset.mem_biUnion.mpr ⟨bIdx, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb_lt, hcid_get⟩,
            by rw [hb_get, hbLen_get]; exact hx2⟩
      exact le_trans (Finset.card_le_card (Finset.union_subset_union_right hsub)) (hcard_le cidVal hcid_lt)
    have hrow_props := refGraftIfaceBlkRowModel_props (flatRow d.bagFlat d.B bVal) d.inX bLenVal curLenVal
      (flatRow flatCur d.B cidVal) (by wr_omega) hcur_sort hcard_row bLenVal le_rfl
    wr_set res := refGraftIfaceBlkRowModel (flatRow d.bagFlat d.B bVal) d.inX bLenVal curLenVal (flatRow flatCur d.B cidVal)
    sep_step -- b := mem[pBlk + bIdx]
    have hb1 : b = bVal := hb; subst hb1
    sep_step -- bLen := mem[pBagLen + b]
    have hbl1 : bLen = bLenVal := hbLen; subst hbl1
    sep_step -- cid := mem[pCompId + (numV + bIdx)]
    have hcid1 : cid = cidVal := hcid; subst hcid1
    sep_step -- curLen := mem[pIfaceLen + cid]
    sep_step -- bOff := b * B
    have hboff1 : bOff = bVal * d.B := hbOff; subst hboff1
    sep_step -- cOff := cid * B
    have hcoff1 : cOff = cidVal * d.B := hcOff; subst hcoff1
    have hws_row : (flatRow d.bagFlat d.B bVal).length + (flatRow flatCur d.B cidVal).length + 64 < 2 ^ ws := by
      rw [hbrow_len, hirow_len]
      have : d.B ≤ d.cap * d.B := Nat.le_mul_of_pos_left _ (by wr_omega)
      have : d.B ≤ d.numComps * d.B := Nat.le_mul_of_pos_left _ (by wr_omega)
      wr_omega
    sep_apply (assn_flat_split_row pBag hbfL hb_cap)
    sep_apply (assn_flat_split_row pIface hflatCur_len hcid_lt)
    sep_step from (RefGraftIfaceBlkRowIn.mk bLenVal curLenVal (flatRow d.bagFlat d.B bVal) d.inX (flatRow flatCur d.B cidVal))
    sep_apply (assn_flat_split_row pBag hbfL hb_cap).symm
    sep_apply (assn_flat_set_row pIface hflatCur_len (by rw [hrow_props.1, hirow_len]) hcid_lt).symm
    sep_step -- mem[pIfaceLen + cid] := newLen
    have hinv' : RefGraftIfaceFromBlksInv d (bIdx + 1) (lenCur.set cidVal res.1) (flatSetRow flatCur d.B cidVal res.2) := by
      rw [RefGraftIfaceFromBlksInv_def]; dsimp only [refGraftIfaceFromBlksModel]
      rw [hb_get, hbLen_get, hcid_get, ← hlenCur, ← hflatCur, hcurLen_get]
      exact ⟨by wr_omega, rfl, rfl⟩
    sep_step -- bIdx := bIdx + 1
    · rw [hirow_len]
      have hmul_b : bLenVal * (110 * d.B + 200) ≤ d.B * (110 * d.B + 200) := Nat.mul_le_mul_right _ hbLen_le
      have hmul_B : d.B * (110 * d.B + 200) = 110 * (d.B * d.B) + 200 * d.B := by ring
      have hsub_z : ((d.nBlk : ℤ) - bIdx) * (110 * ((d.B : ℤ) * d.B) + 200 * d.B + 110) -
          ((d.nBlk : ℤ) - (bIdx + 1 : ℕ)) * (110 * ((d.B : ℤ) * d.B) + 200 * d.B + 110) =
          110 * ((d.B : ℤ) * d.B) + 200 * d.B + 110 := by push_cast; ring
      wr_omega
  · rw [RefGraftIfaceFromBlksInv_def] at hinv
    rcases hinv with ⟨hb_le, hlenCur, hflatCur⟩
    have hb_eq : bIdx = d.nBlk := by wr_omega
    subst hb_eq; subst hlenCur; subst hflatCur
    sep_step -- return 0
  · rw [RefGraftIfaceFromBlksInv_def]; exact ⟨Nat.zero_le _, rfl, rfl⟩

end RefGraftIfaceFromBlks

/-! ## Section 4: Top-Level Interface Computation (`refGraftComputeIfaces`) -/

section RefGraftComputeIfaces

/-- Complete Phase 2a target interface `Finset` for component `cid`: all `X`-endpoints of
cross-edges incident to `cid` union all `X`-vertices of blockages assigned to `cid`. -/
def refGraftTargetIfaceSet (nEdges nBlk numV B : ℕ)
    (edgeU edgeV blk bagLen bagFlat inX mapV compId : List ℕ) (cid : ℕ) : Finset ℕ :=
  refGraftEdgeIfaceSet edgeU edgeV inX mapV compId nEdges cid ∪
  refGraftBlkIfaceSet numV B blk bagLen bagFlat inX compId nBlk cid

/-- Complete Phase 2a pure model returning `(ifaceLen, ifaceFlat)`. -/
def refGraftComputeIfacesModel (numComps nEdges nBlk numV B : ℕ)
    (edgeU edgeV blk bagLen bagFlat inX mapV compId ifaceFlat0 : List ℕ) :
    List ℕ × List ℕ :=
  let r1 := refGraftIfaceFromEdgesModel B edgeU edgeV inX mapV compId nEdges
    (List.replicate numComps 0) ifaceFlat0
  refGraftIfaceFromBlksModel numV B blk bagLen bagFlat inX compId nBlk r1.1 r1.2

/-- Pure correctness theorem for `refGraftComputeIfacesModel`: every component `cid < numComps`
gets a strictly increasing deduplicated list of length `≤ B` equal to `refGraftTargetIfaceSet`. -/
theorem refGraftComputeIfacesModel_spec (numComps nEdges nBlk numV B : ℕ)
    (edgeU edgeV blk bagLen bagFlat inX mapV compId ifaceFlat0 : List ℕ)
    (hflat0 : ifaceFlat0.length = numComps * B)
    (hcid_e : ∀ e < nEdges,
      (inX.getD (edgeU.getD e 0) 0 = 0 → inX.getD (edgeV.getD e 0) 0 = 1 →
        compId.getD (mapV.getD (edgeU.getD e 0) 0 - 1) 0 < numComps) ∧
      (inX.getD (edgeU.getD e 0) 0 ≠ 0 → inX.getD (edgeV.getD e 0) 0 = 0 →
        compId.getD (mapV.getD (edgeV.getD e 0) 0 - 1) 0 < numComps))
    (hcid_b : ∀ bIdx < nBlk, compId.getD (numV + bIdx) 0 < numComps)
    (hcard_le : ∀ cid < numComps,
      (refGraftTargetIfaceSet nEdges nBlk numV B edgeU edgeV blk bagLen bagFlat inX mapV compId cid).card ≤ B) :
    let r := refGraftComputeIfacesModel numComps nEdges nBlk numV B edgeU edgeV blk bagLen bagFlat inX mapV compId ifaceFlat0
    r.1.length = numComps ∧ r.2.length = numComps * B ∧
    ∀ cid < numComps,
      r.1.getD cid 0 ≤ B ∧
      ((flatRow r.2 B cid).take (r.1.getD cid 0)).Pairwise (· < ·) ∧
      (∀ x, x ∈ (flatRow r.2 B cid).take (r.1.getD cid 0) ↔
        x ∈ refGraftTargetIfaceSet nEdges nBlk numV B edgeU edgeV blk bagLen bagFlat inX mapV compId cid) := by
  have hcard_e : ∀ cid < numComps, (refGraftEdgeIfaceSet edgeU edgeV inX mapV compId nEdges cid).card ≤ B :=
    fun cid hcid => le_trans (Finset.card_le_card Finset.subset_union_left) (hcard_le cid hcid)
  have h1 := refGraftIfaceFromEdgesModel_props numComps B nEdges edgeU edgeV inX mapV compId hcid_e
    (List.replicate numComps 0) ifaceFlat0 (List.length_replicate) hflat0
    (fun cid hcid => by rw [List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact hcid), List.getElem_replicate])
    hcard_e nEdges le_rfl
  rcases h1 with ⟨h1_l, h1_f, h1_c⟩
  have h2 := refGraftIfaceFromBlksModel_props numComps numV nBlk B blk bagLen bagFlat inX compId hcid_b
    _ _ (refGraftEdgeIfaceSet edgeU edgeV inX mapV compId nEdges) h1_l h1_f h1_c hcard_le nBlk le_rfl
  rcases h2 with ⟨h2_l, h2_f, h2_c⟩
  exact ⟨h2_l, h2_f, fun cid hcid => ⟨(h2_c cid hcid).1, (h2_c cid hcid).2.1, (h2_c cid hcid).2.2.1⟩⟩

wram_def refGraftComputeIfaces (fillP fromEdgesP fromBlksP : ℕ)
    (numComps, nEdges, nBlk, numV, B, pEdgeU, pEdgeV, pBlk, pBagLen, pBag, pInX, pMapV, pCompId, pIfaceLen, pIface) {
  _r0 := fillP(pIfaceLen, numComps, 0)
  _r1 := fromEdgesP(nEdges, B, pEdgeU, pEdgeV, pInX, pMapV, pCompId, pIfaceLen, pIface)
  _r2 := fromBlksP(nBlk, numV, B, pBlk, pBagLen, pBag, pInX, pCompId, pIfaceLen, pIface)
  return 0
}

structure RefGraftComputeIfacesIn where
  numComps : ℕ
  nEdges : ℕ
  nBlk : ℕ
  numV : ℕ
  cap : ℕ
  B : ℕ
  edgeU : List ℕ
  edgeV : List ℕ
  blk : List ℕ
  bagLen : List ℕ
  bagFlat : List ℕ
  inX : List ℕ
  mapV : List ℕ
  compId : List ℕ
  ifaceLen0 : List ℕ
  ifaceFlat0 : List ℕ

def refGraftComputeIfacesSpec (ws : ℕ) : Spec RefGraftComputeIfacesIn where
  pre := fun d args =>
    ⨆ (pEdgeU : ℕ) (pEdgeV : ℕ) (pBlk : ℕ) (pBagLen : ℕ) (pBag : ℕ)
      (pInX : ℕ) (pMapV : ℕ) (pCompId : ℕ) (pIfaceLen : ℕ) (pIface : ℕ),
      ⌜args = [d.numComps, d.nEdges, d.nBlk, d.numV, d.B,
        pEdgeU, pEdgeV, pBlk, pBagLen, pBag, pInX, pMapV, pCompId, pIfaceLen, pIface] ∧
        d.nEdges ≤ d.edgeU.length ∧ d.nEdges ≤ d.edgeV.length ∧
        d.nBlk ≤ d.blk.length ∧ d.bagLen.length = d.cap ∧ d.bagFlat.length = d.cap * d.B ∧
        d.mapV.length = d.inX.length ∧ d.numV + d.nBlk ≤ d.compId.length ∧
        d.ifaceLen0.length = d.numComps ∧ d.ifaceFlat0.length = d.numComps * d.B ∧
        (∀ e < d.nEdges,
          let u := d.edgeU.getD e 0; let v := d.edgeV.getD e 0
          u < d.inX.length ∧ v < d.inX.length ∧
          (d.inX.getD u 0 = 0 → d.inX.getD v 0 = 1 →
            1 ≤ d.mapV.getD u 0 ∧ d.mapV.getD u 0 - 1 < d.compId.length ∧
            d.compId.getD (d.mapV.getD u 0 - 1) 0 < d.numComps) ∧
          (d.inX.getD u 0 ≠ 0 → d.inX.getD v 0 = 0 →
            1 ≤ d.mapV.getD v 0 ∧ d.mapV.getD v 0 - 1 < d.compId.length ∧
            d.compId.getD (d.mapV.getD v 0 - 1) 0 < d.numComps)) ∧
        (∀ bIdx < d.nBlk,
          let b := d.blk.getD bIdx 0
          b < d.cap ∧ d.bagLen.getD b 0 ≤ d.B ∧
          d.compId.getD (d.numV + bIdx) 0 < d.numComps ∧
          ∀ j < d.bagLen.getD b 0, (flatRow d.bagFlat d.B b).getD j 0 < d.inX.length) ∧
        (∀ cid < d.numComps,
          (refGraftTargetIfaceSet d.nEdges d.nBlk d.numV d.B d.edgeU d.edgeV d.blk d.bagLen d.bagFlat d.inX d.mapV d.compId cid).card ≤ d.B) ∧
        d.cap * d.B + d.numComps * d.B + d.nEdges + d.numV + d.nBlk + d.B + 64 < 2 ^ ws⌝ *
      Assn.list pEdgeU d.edgeU * Assn.list pEdgeV d.edgeV * Assn.list pBlk d.blk *
      Assn.list pBagLen d.bagLen * Assn.list pBag d.bagFlat * Assn.list pInX d.inX *
      Assn.list pMapV d.mapV * Assn.list pCompId d.compId *
      Assn.list pIfaceLen d.ifaceLen0 * Assn.list pIface d.ifaceFlat0
  post := fun d args o =>
    ⨆ (pEdgeU : ℕ) (pEdgeV : ℕ) (pBlk : ℕ) (pBagLen : ℕ) (pBag : ℕ)
      (pInX : ℕ) (pMapV : ℕ) (pCompId : ℕ) (pIfaceLen : ℕ) (pIface : ℕ),
      let r := refGraftComputeIfacesModel d.numComps d.nEdges d.nBlk d.numV d.B
        d.edgeU d.edgeV d.blk d.bagLen d.bagFlat d.inX d.mapV d.compId d.ifaceFlat0
      ⌜args = [d.numComps, d.nEdges, d.nBlk, d.numV, d.B,
        pEdgeU, pEdgeV, pBlk, pBagLen, pBag, pInX, pMapV, pCompId, pIfaceLen, pIface] ∧ o = 0⌝ *
      Assn.list pEdgeU d.edgeU * Assn.list pEdgeV d.edgeV * Assn.list pBlk d.blk *
      Assn.list pBagLen d.bagLen * Assn.list pBag d.bagFlat * Assn.list pInX d.inX *
      Assn.list pMapV d.mapV * Assn.list pCompId d.compId *
      Assn.list pIfaceLen r.1 * Assn.list pIface r.2

set_option maxHeartbeats 800000 in
theorem refGraftComputeIfaces_meets {ws : ℕ} {prog : Program} {f fillP fromEdgesP fromBlksP : ℕ}
    {Kfill : ℕ}
    (hp : prog.procs[f]? = some (refGraftComputeIfaces fillP fromEdgesP fromBlksP))
    (hfill : Meets ws prog fillP ((fillSpec ws).withCost fun x _ => Kfill * (x.1.length + 1)))
    (hedge : Meets ws prog fromEdgesP ((refGraftIfaceFromEdgesSpec ws).withCost fun d _ =>
      d.nEdges * (110 * d.B + 250) + 30))
    (hblk : Meets ws prog fromBlksP ((refGraftIfaceFromBlksSpec ws).withCost fun d _ =>
      d.nBlk * (110 * (d.B * d.B) + 200 * d.B + 110) + 30)) :
    Meets ws prog f ((refGraftComputeIfacesSpec ws).withCost fun d _ =>
      Kfill * (d.numComps + 1) + d.nEdges * (110 * d.B + 250) +
      d.nBlk * (110 * (d.B * d.B) + 200 * d.B + 110) + 120) := by
  sep_enter d with hUL hVL hblkL hblL hbfL hML hcompL hIL hIFL hedgeOk hblkOk hcard_le hws
  sep_words
  have hcard_e : ∀ cid < d.numComps, (refGraftEdgeIfaceSet d.edgeU d.edgeV d.inX d.mapV d.compId d.nEdges cid).card ≤ d.B :=
    fun cid hcid => le_trans (Finset.card_le_card Finset.subset_union_left) (hcard_le cid hcid)
  have hcid_e : ∀ e < d.nEdges,
      (d.inX.getD (d.edgeU.getD e 0) 0 = 0 → d.inX.getD (d.edgeV.getD e 0) 0 = 1 →
        d.compId.getD (d.mapV.getD (d.edgeU.getD e 0) 0 - 1) 0 < d.numComps) ∧
      (d.inX.getD (d.edgeU.getD e 0) 0 ≠ 0 → d.inX.getD (d.edgeV.getD e 0) 0 = 0 →
        d.compId.getD (d.mapV.getD (d.edgeV.getD e 0) 0 - 1) 0 < d.numComps) := fun e he =>
    ⟨fun h1 h2 => ((hedgeOk e he).2.2.1 h1 h2).2.2, fun h1 h2 => ((hedgeOk e he).2.2.2 h1 h2).2.2⟩
  have h1 := refGraftIfaceFromEdgesModel_props d.numComps d.B d.nEdges d.edgeU d.edgeV d.inX d.mapV d.compId hcid_e
    (List.replicate d.numComps 0) d.ifaceFlat0 List.length_replicate hIFL
    (fun cid hcid => by rw [List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact hcid), List.getElem_replicate])
    hcard_e d.nEdges le_rfl
  wr_set r1 := refGraftIfaceFromEdgesModel d.B d.edgeU d.edgeV d.inX d.mapV d.compId d.nEdges
    (List.replicate d.numComps 0) d.ifaceFlat0
  rcases h1 with ⟨hr1_l, hr1_f, hr1_c⟩
  have hinit0 : ∀ cid < d.numComps, (List.replicate d.numComps 0).getD cid 0 = 0 := fun cid hcid => by
    rw [List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact hcid), List.getElem_replicate]
  sep_step from ((d.ifaceLen0, 0))
  sep_step from (RefGraftIfaceFromEdgesIn.mk d.nEdges d.numComps d.B d.edgeU d.edgeV d.inX d.mapV
    d.compId (List.replicate d.numComps 0) d.ifaceFlat0)
  sep_step from (RefGraftIfaceFromBlksIn.mk d.nBlk d.numV d.numComps d.cap d.B d.blk d.bagLen
    d.bagFlat d.inX d.compId r1.1 r1.2 (refGraftEdgeIfaceSet d.edgeU d.edgeV d.inX d.mapV d.compId d.nEdges))
  have hmulK : Kfill * (d.ifaceLen0.length + 1) = Kfill * (d.numComps + 1) := by rw [hIL]
  sep_step -- return 0

end RefGraftComputeIfaces

end MinorDecomp.Dyn
