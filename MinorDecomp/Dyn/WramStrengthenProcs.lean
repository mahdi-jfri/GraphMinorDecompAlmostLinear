module

public import MinorDecomp.Dyn.WramStrengthenMath

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Verified Bag-Insertion & Matrix-Expansion Procedures (`WramStrengthenProcs`, `[Dyn2023, §7.1]`)

Implements and verifies the low-level deterministic Word-RAM procedures used by edge-insertion
strengthening (`dynStrengthen`) to insert a vertex `u` into sorted bags and expand flat `B × B`
closure adjacency matrices along a prefix `W`:

* `stFindInsertPos` (`O(kB + 1)`): computes `insertPosSorted xs u` on a strictly sorted bag row.
* `stInsertBagRow` (`O(kB + 1)`): inserts `u` at `pos` into a sorted bag row via a `B`-word scratch
  buffer and `copy`, producing `insertAtList xs pos u = (insert u S).sort (· ≤ ·)`.
* `stReadShiftedCell` (`O(1)`), `stInsertZeroRow` (`O(B + 1)`), and `stInsertZeroRowCol`
  (`O(B² + 1)`): expands a `B × B` flat adjacency matrix row with a zero row and column at `pos`,
  producing `insertZeroRowCol B kB pos mat`.
* `stInsertVertBag` (`O(B² + 1)`): updates `(bagLen[x], bag[x], edges[x])` for one node `x ∈ W`
  to represent `⟨insert u (bag x), edges x⟩` (no-op if `u ∈ bag x`).
* `stInsertVertOnPrefix` (`O(|W| · B² + 1)`): applies `stInsertVertBag` across `W` and updates
  `top[u] := root`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD
open scoped Classical

/-! ## Section 1: Bag-Row Insertion & Adjacency-Matrix Expansion -/

section StrengthenBagOps

private lemma block_pop_one_sd (p k : ℕ) (h : 0 < k) :
    Assn.block p k = (⨆ v : ℕ, Assn.list p [v]) * Assn.block (p + 1) (k - 1) := by
  have hk : k = 1 + (k - 1) := by wr_omega
  conv_lhs => rw [hk, Assn.block_add]
  congr 1
  simp only [Assn.block]
  apply le_antisymm
  · rw [iSup_le_iff]; intro l
    by_cases hl : l.length = 1
    · cases l with
      | nil => simp at hl
      | cons a t =>
        cases t with
        | nil => simp only [hl, Assn.pure_true, one_mul]; exact le_iSup (fun v : ℕ => Assn.list p [v]) a
        | cons _ _ => simp at hl
    · simp only [hl, Assn.pure_false_mul]; exact bot_le
  · rw [iSup_le_iff]; intro v
    exact le_trans (by simp) (le_iSup (fun l : List ℕ => ⌜l.length = 1⌝ * Assn.list p l) [v])

private lemma countLt_eq_insertPosSorted : ∀ (xs : List ℕ) (u : ℕ),
    xs.Pairwise (· < ·) →
    (xs.countP fun v => decide (v < u)) = insertPosSorted xs u
  | [], _, _ => by simp [insertPosSorted]
  | x :: xs, u, hpw => by
    rw [List.pairwise_cons] at hpw
    unfold insertPosSorted
    by_cases hxu : x < u
    · simp only [List.countP_cons, hxu, decide_true, ↓reduceIte]
      rw [countLt_eq_insertPosSorted xs u hpw.2]
    · simp only [List.countP_cons, hxu, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      have hall : ∀ y ∈ xs, ¬ y < u := fun y hy => by have := hpw.1 y hy; wr_omega
      have h0 : xs.countP (fun v => decide (v < u)) = 0 := by
        rw [List.countP_eq_zero]; intro y hy; simp [hall y hy]
      exact h0

/-- Finds the lower-bound insertion position `insertPosSorted xs u` in strictly sorted
`pBagRow[0..kB)` (`O(kB + 1)`). -/
wram_def stFindInsertPos (pBagRow, kB, u) {
  pos := 0
  i := 0
  while i < kB {
    v := mem[pBagRow + i]
    if v < u {
      pos := pos + 1
    }
    i := i + 1
  }
  return pos
}

def stFindInsertPosSpec (ws : ℕ) : Spec (List ℕ × ℕ) where
  pre := fun (xs, u) args =>
    ⨆ (pBagRow : ℕ),
      ⌜args = [pBagRow, xs.length, u] ∧
        xs.Pairwise (· < ·) ∧ xs.length + 16 < 2 ^ ws⌝ *
      Assn.list pBagRow xs
  post := fun (xs, u) args pos =>
    ⨆ (pBagRow : ℕ),
      ⌜args = [pBagRow, xs.length, u] ∧ pos = insertPosSorted xs u⌝ *
      Assn.list pBagRow xs

theorem stFindInsertPos_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some stFindInsertPos) :
    Meets ws prog f ((stFindInsertPosSpec ws).withCost fun (xs, _) _ => 45 * xs.length + 25) := by
  sep_enter ⟨xs, u⟩ with hpw hws
  sep_words
  have hpB_end : 0 < xs.length → pBagRow + xs.length ≤ 2 ^ ws := fun h => by
    have := hwords (List.ne_nil_of_length_pos h); wr_omega
  sep_step -- pos := 0
  sep_step -- i := 0
  sep_while (fun st : ℕ × ℕ =>
    let k := st.1
    (⟨[pBagRow, xs.length, u, (xs.take k).countP (fun v => decide (v < u)), k, st.2],
      k ≤ xs.length,
      45 * (xs.length - k) + 12,
      [Assn.list pBagRow xs]⟩ : SInv))
    (fun st => xs.length - st.1)
    from (0, 0) with st
  · rcases st with ⟨k, _⟩
    dsimp only at hinv hcond ⊢
    have hk_lt : k < xs.length := by wr_omega
    have hcnt_le : (xs.take k).countP (fun v => decide (v < u)) ≤ k :=
      le_trans (List.countP_le_length) (List.length_take_le k xs)
    have hpB_k : pBagRow + k < 2 ^ ws := by have := hpB_end (by wr_omega); wr_omega
    have htake_nxt : xs.take (k + 1) = xs.take k ++ [xs[k]'hk_lt] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hk_lt, Option.toList_some]
    sep_step -- v := mem[pBagRow + i]
    sep_step -- if v < u
    · have hnxt : (xs.take (k + 1)).countP (fun x => decide (x < u)) =
          (xs.take k).countP (fun x => decide (x < u)) + 1 := by
        rw [htake_nxt, List.countP_append, List.countP_singleton, decide_eq_true hcond_1]; rfl
      sep_step -- pos := pos + 1
      sep_step -- i := i + 1
    · have hnxt : (xs.take (k + 1)).countP (fun x => decide (x < u)) =
          (xs.take k).countP (fun x => decide (x < u)) := by
        rw [htake_nxt, List.countP_append, List.countP_singleton, decide_eq_false (by wr_omega)]; simp
      sep_step -- skip
      sep_step -- i := i + 1
  · rcases st with ⟨k, _⟩
    dsimp only at hinv hcond ⊢
    have hk_eq : k = xs.length := by wr_omega
    subst k
    have hret : (xs.take xs.length).countP (fun v => decide (v < u)) = insertPosSorted xs u := by
      rw [List.take_length]; exact countLt_eq_insertPosSorted xs u hpw
    sep_step -- return pos

/-- Inserts `u` at index `pos` (`0 ≤ pos ≤ kB`) into `pBagRow[0..kB)` (writing into `pTmpBag[0..kB+1)`
and copying back into `pBagRow[0..kB+1)` via `copyP`) (`O(kB + 1)`). -/
wram_def stInsertBagRow (copyP : ℕ) (pBagRow, kB, pos, u, pTmpBag) {
  i := 0
  k1 := kB + 1
  while i < k1 {
    if i < pos {
      v := mem[pBagRow + i]
      mem[pTmpBag + i] := v
    } else {
      if i == pos {
        mem[pTmpBag + i] := u
      } else {
        v := mem[pBagRow + (i - 1)]
        mem[pTmpBag + i] := v
      }
    }
    i := i + 1
  }
  _r := copyP(pTmpBag, pBagRow, k1)
  return 0
}

def stInsertBagRowSpec (ws : ℕ) : Spec (List ℕ × ℕ × ℕ) where
  pre := fun (xs, pos, u) args =>
    ⨆ (pBagRow : ℕ) (pTmpBag : ℕ),
      ⌜args = [pBagRow, xs.length, pos, u, pTmpBag] ∧
        pos ≤ xs.length ∧ xs.length + 16 < 2 ^ ws⌝ *
      Assn.list pBagRow xs * Assn.block (pBagRow + xs.length) 1 *
      Assn.block pTmpBag (xs.length + 1)
  post := fun (xs, pos, u) args r =>
    ⨆ (pBagRow : ℕ) (pTmpBag : ℕ),
      ⌜args = [pBagRow, xs.length, pos, u, pTmpBag] ∧ r = 0⌝ *
      Assn.list pBagRow (insertAtList xs pos u) *
      Assn.block pTmpBag (xs.length + 1)

theorem stInsertBagRow_meets {ws : ℕ} {prog : Program} {f copyP : ℕ} {Kcp : ℕ}
    (hf : prog.procs[f]? = some (stInsertBagRow copyP))
    (hcp : Meets ws prog copyP ((copySpec ws).withCost fun x _ => Kcp * (x.1.length + 1))) :
    Meets ws prog f ((stInsertBagRowSpec ws).withCost fun (xs, _, _) _ =>
      (2 * Kcp + 70) * (xs.length + 1) + 70) := by
  sep_enter ⟨xs, pos, u⟩ with hpos hws
  sep_apply (show Assn.block (pBagRow + xs.length) 1 =
    ⨆ pad0 : List ℕ, ⌜pad0.length = 1⌝ * Assn.list (pBagRow + xs.length) pad0 from rfl)
  sep_apply (show Assn.block pTmpBag (xs.length + 1) =
    ⨆ tmp0 : List ℕ, ⌜tmp0.length = xs.length + 1⌝ * Assn.list pTmpBag tmp0 from rfl)
  sep_words
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have hpB_end : 0 < xs.length → pBagRow + xs.length ≤ 2 ^ ws := fun h => by
    have := hwords (List.ne_nil_of_length_pos h); wr_omega
  have hpT_end : pTmpBag + (xs.length + 1) ≤ 2 ^ ws := by
    have := hwords_3 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  sep_apply (Assn.list_le_block (a := pTmpBag) ‹tmp0.length = xs.length + 1›)
  wr_set dst := insertAtList xs pos u
  have hdst_len : dst.length = xs.length + 1 := insertAtList_length hpos
  sep_apply (show Assn.block pTmpBag (xs.length + 1) =
    Assn.list pTmpBag (dst.take 0) * Assn.block (pTmpBag + 0) (xs.length + 1 - 0) from by simp)
  have hcost : 65 * (xs.length + 1) + Kcp * (xs.length + 2) + 45 ≤ (2 * Kcp + 70) * (xs.length + 1) + 70 := by
    have hK : Kcp ≤ Kcp * (xs.length + 1) := Nat.le_mul_of_pos_right Kcp (Nat.succ_pos _)
    have h1 : (2 * Kcp + 70) * (xs.length + 1) = 2 * (Kcp * (xs.length + 1)) + 70 * (xs.length + 1) := by ring
    have h2 : Kcp * (xs.length + 2) = Kcp * (xs.length + 1) + Kcp := by ring
    wr_omega
  sep_step -- i := 0
  sep_step -- k1 := kB + 1
  sep_while (fun st : ℕ × ℕ =>
    let k := st.1
    (⟨[pBagRow, xs.length, pos, u, pTmpBag, k, xs.length + 1, st.2, 0],
      k ≤ xs.length + 1,
      65 * (xs.length + 1 - k) + Kcp * (xs.length + 2) + 32,
      [Assn.list pBagRow xs, Assn.list (pBagRow + xs.length) pad0,
       Assn.list pTmpBag (dst.take k),
       Assn.block (pTmpBag + k) (xs.length + 1 - k)]⟩ : SInv))
    (fun st => xs.length + 1 - st.1)
    from (0, 0) with st
  · rcases st with ⟨k, _⟩
    dsimp only at hinv hcond ⊢
    have hk_lt : k < xs.length + 1 := by wr_omega
    have htk_len : (dst.take k).length = k := by rw [List.length_take, Nat.min_eq_left (by wr_omega)]
    have htake_nxt : dst.take (k + 1) = dst.take k ++ [dst[k]'(by wr_omega)] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by wr_omega), Option.toList_some]
    have hpT_k : pTmpBag + k < 2 ^ ws := by wr_omega
    sep_step -- if i < pos
    · have hpB_k : pBagRow + k < 2 ^ ws := by have := hpB_end (by wr_omega); wr_omega
      have hget : dst[k]'(by wr_omega) = xs[k]'(by wr_omega) := insertAtList_getElem_lt hpos hcond_1
      sep_step -- seq_assoc
      sep_step -- v := mem[pBagRow + i]
      sep_apply (block_pop_one_sd (pTmpBag + k) (xs.length + 1 - k) (by wr_omega))
      sep_step -- mem[pTmpBag + i] := v
      sep_apply (show Assn.list pTmpBag (dst.take k) * Assn.list (pTmpBag + k) ([v].set 0 (xs[k]'(by wr_omega))) =
        Assn.list pTmpBag (dst.take (k + 1)) from by rw [List.set_cons_zero, htake_nxt, hget, Assn.list_append, htk_len])
      sep_apply (show Assn.block (pTmpBag + k + 1) (xs.length + 1 - k - 1) =
        Assn.block (pTmpBag + (k + 1)) (xs.length + 1 - (k + 1)) from by simp [Nat.add_assoc, Nat.sub_sub])
      sep_step -- i := i + 1
    · sep_step -- if i == pos
      · have hget : dst[k]'(by wr_omega) = u := by subst hcond_2; exact insertAtList_getElem_eq hpos
        sep_apply (block_pop_one_sd (pTmpBag + k) (xs.length + 1 - k) (by wr_omega))
        sep_step -- mem[pTmpBag + i] := u
        sep_apply (show Assn.list pTmpBag (dst.take k) * Assn.list (pTmpBag + k) [u] =
          Assn.list pTmpBag (dst.take (k + 1)) from by rw [htake_nxt, hget, Assn.list_append, htk_len])
        sep_apply (show Assn.block (pTmpBag + k + 1) (xs.length + 1 - k - 1) =
          Assn.block (pTmpBag + (k + 1)) (xs.length + 1 - (k + 1)) from by simp [Nat.add_assoc, Nat.sub_sub])
        sep_step -- i := i + 1
      · have hpB_k1 : pBagRow + (k - 1) < 2 ^ ws := by have := hpB_end (by wr_omega); wr_omega
        have hget : dst[k]'(by wr_omega) = xs[k - 1]'(by wr_omega) :=
          insertAtList_getElem_gt hpos (by wr_omega) hk_lt
        sep_step -- seq_assoc
        sep_step -- v := mem[pBagRow + (i - 1)]
        sep_apply (block_pop_one_sd (pTmpBag + k) (xs.length + 1 - k) (by wr_omega))
        sep_step -- mem[pTmpBag + i] := v
        sep_apply (show Assn.list pTmpBag (dst.take k) * Assn.list (pTmpBag + k) ([v_1].set 0 v) =
          Assn.list pTmpBag (dst.take (k + 1)) from by rw [List.set_cons_zero, hv, htake_nxt, hget, Assn.list_append, htk_len])
        sep_apply (show Assn.block (pTmpBag + k + 1) (xs.length + 1 - k - 1) =
          Assn.block (pTmpBag + (k + 1)) (xs.length + 1 - (k + 1)) from by simp [Nat.add_assoc, Nat.sub_sub])
        sep_step -- i := i + 1
  · rcases st with ⟨k, _⟩
    dsimp only at hinv hcond ⊢
    have hk_eq : k = xs.length + 1 := by wr_omega
    subst k
    sep_apply (show Assn.list pTmpBag (dst.take (xs.length + 1)) *
        Assn.block (pTmpBag + (xs.length + 1)) (xs.length + 1 - (xs.length + 1)) =
      Assn.list pTmpBag dst from by
      rw [Nat.sub_self, Assn.block_zero, mul_one, ← hdst_len, List.take_length])
    sep_apply (show Assn.list pBagRow xs * Assn.list (pBagRow + xs.length) pad0 =
      Assn.list pBagRow (xs ++ pad0) from by rw [Assn.list_append])
    have hcat_len : (xs ++ pad0).length = dst.length := by rw [List.length_append, hdst_len]; wr_omega
    sep_step from (dst, xs ++ pad0) -- copyP
    sep_apply (Assn.list_le_block (a := pTmpBag) hdst_len)
    have hdst_cp : Kcp * (dst.length + 1) = Kcp * (xs.length + 2) := by rw [hdst_len]
    have hdst_cpZ : ((Kcp * (dst.length + 1) : ℕ) : ℤ) = (Kcp : ℤ) * ((xs.length : ℤ) + 2) := by
      rw [hdst_cp]; push_cast; ring
    sep_step -- return 0

/-- Reads the pre-insertion cell `(r0, c0)` of flat `B × B` matrix `pMat`, where
`r0 = if r < pos then r else r - 1` and `c0 = if c < pos then c else c - 1` (`O(1)`). -/
wram_def stReadShiftedCell (pMat, B, pos, r, c) {
  if r < pos {
    r0 := r
  } else {
    r0 := r - 1
  }
  if c < pos {
    c0 := c
  } else {
    c0 := c - 1
  }
  val := mem[pMat + (r0 * B + c0)]
  return val
}

structure StReadShiftIn where
  B : ℕ
  pos : ℕ
  r : ℕ
  c : ℕ
  mat : List ℕ

def stReadShiftedCellSpec (ws : ℕ) : Spec StReadShiftIn where
  pre := fun d args =>
    ⨆ (pMat : ℕ),
      ⌜args = [pMat, d.B, d.pos, d.r, d.c] ∧
        d.r < d.B ∧ d.c < d.B ∧ d.r ≠ d.pos ∧ d.c ≠ d.pos ∧
        d.mat.length = d.B * d.B ∧ d.B * d.B + 32 < 2 ^ ws⌝ *
      Assn.list pMat d.mat
  post := fun d args val =>
    ⨆ (pMat : ℕ),
      let r0 := if d.r < d.pos then d.r else d.r - 1
      let c0 := if d.c < d.pos then d.c else d.c - 1
      ⌜args = [pMat, d.B, d.pos, d.r, d.c] ∧ val = d.mat.getD (r0 * d.B + c0) 0⌝ *
      Assn.list pMat d.mat

theorem stReadShiftedCell_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some stReadShiftedCell) :
    Meets ws prog f ((stReadShiftedCellSpec ws).withCost fun _ _ => 45) := by
  sep_enter d with hr hc hrp hcp hmlen hws
  sep_words
  have hB_pos : 0 < d.B := by wr_omega
  have hpM_end : pMat + d.B * d.B ≤ 2 ^ ws := by
    have := hwords (List.ne_nil_of_length_pos (by rw [hmlen]; exact Nat.mul_pos hB_pos hB_pos)); wr_omega
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have hidx_lt : ∀ r0 c0 : ℕ, r0 < d.B → c0 < d.B → r0 * d.B + c0 < d.B * d.B := fun r0 c0 hr0 hc0 => by
    have h1 : (r0 + 1) * d.B ≤ d.B * d.B := Nat.mul_le_mul_right d.B (by wr_omega)
    have h2 : (r0 + 1) * d.B = r0 * d.B + d.B := by ring
    wr_omega
  sep_step -- if r < pos
  · sep_step -- r0 := r
    sep_step -- if c < pos
    · sep_step -- c0 := c
      have hi : d.r * d.B + d.c < d.B * d.B := hidx_lt d.r d.c hr hc
      sep_step -- val := mem[...]
      have hret : d.mat[d.r * d.B + d.c]'(by wr_omega) =
          d.mat.getD ((if d.r < d.pos then d.r else d.r - 1) * d.B +
            (if d.c < d.pos then d.c else d.c - 1)) 0 := by
        simp only [hcond, hcond_1, ↓reduceIte]; exact (List.getD_eq_getElem _ 0 (by wr_omega)).symm
      sep_step -- return val
    · sep_step -- c0 := c - 1
      have hi : d.r * d.B + (d.c - 1) < d.B * d.B := hidx_lt d.r (d.c - 1) hr (by wr_omega)
      sep_step -- val := mem[...]
      have hret : d.mat[d.r * d.B + (d.c - 1)]'(by wr_omega) =
          d.mat.getD ((if d.r < d.pos then d.r else d.r - 1) * d.B +
            (if d.c < d.pos then d.c else d.c - 1)) 0 := by
        simp only [hcond, show ¬ d.c < d.pos by wr_omega, ↓reduceIte]
        exact (List.getD_eq_getElem _ 0 (by wr_omega)).symm
      sep_step -- return val
  · sep_step -- r0 := r - 1
    sep_step -- if c < pos
    · sep_step -- c0 := c
      have hi : (d.r - 1) * d.B + d.c < d.B * d.B := hidx_lt (d.r - 1) d.c (by wr_omega) hc
      sep_step -- val := mem[...]
      have hret : d.mat[(d.r - 1) * d.B + d.c]'(by wr_omega) =
          d.mat.getD ((if d.r < d.pos then d.r else d.r - 1) * d.B +
            (if d.c < d.pos then d.c else d.c - 1)) 0 := by
        simp only [show ¬ d.r < d.pos by wr_omega, hcond_1, ↓reduceIte]
        exact (List.getD_eq_getElem _ 0 (by wr_omega)).symm
      sep_step -- return val
    · sep_step -- c0 := c - 1
      have hi : (d.r - 1) * d.B + (d.c - 1) < d.B * d.B := hidx_lt (d.r - 1) (d.c - 1) (by wr_omega) (by wr_omega)
      sep_step -- val := mem[...]
      have hret : d.mat[(d.r - 1) * d.B + (d.c - 1)]'(by wr_omega) =
          d.mat.getD ((if d.r < d.pos then d.r else d.r - 1) * d.B +
            (if d.c < d.pos then d.c else d.c - 1)) 0 := by
        simp only [show ¬ d.r < d.pos by wr_omega, show ¬ d.c < d.pos by wr_omega, ↓reduceIte]
        exact (List.getD_eq_getElem _ 0 (by wr_omega)).symm
      sep_step -- return val

/-- Fills row `r` (`0 ≤ r < B`) of `insertZeroRowCol B kB pos mat` into `pTmpRow[0..B)` (`O(B + 1)`). -/
wram_def stInsertZeroRow (readCellP : ℕ) (pMat, B, kB, pos, r, pTmpRow) {
  c := 0
  while c < B {
    if kB < r {
      mem[pTmpRow + c] := 0
    } else {
      if kB < c {
        mem[pTmpRow + c] := 0
      } else {
        if r == pos {
          mem[pTmpRow + c] := 0
        } else {
          if c == pos {
            mem[pTmpRow + c] := 0
          } else {
            val := readCellP(pMat, B, pos, r, c)
            mem[pTmpRow + c] := val
          }
        }
      }
    }
    c := c + 1
  }
  return 0
}

structure StInsZeroRowIn where
  B : ℕ
  kB : ℕ
  pos : ℕ
  r : ℕ
  mat : List ℕ

def stInsertZeroRowSpec (ws : ℕ) : Spec StInsZeroRowIn where
  pre := fun d args =>
    ⨆ (pMat : ℕ) (pTmpRow : ℕ),
      ⌜args = [pMat, d.B, d.kB, d.pos, d.r, pTmpRow] ∧
        d.pos ≤ d.kB ∧ d.kB < d.B ∧ d.r < d.B ∧
        d.mat.length = d.B * d.B ∧
        d.B * d.B + 32 < 2 ^ ws⌝ *
      Assn.list pMat d.mat * Assn.block pTmpRow d.B
  post := fun d args res =>
    ⨆ (pMat : ℕ) (pTmpRow : ℕ),
      ⌜args = [pMat, d.B, d.kB, d.pos, d.r, pTmpRow] ∧ res = 0⌝ *
      Assn.list pMat d.mat *
      Assn.list pTmpRow (flatRow (insertZeroRowCol d.B d.kB d.pos d.mat) d.B d.r)

private lemma flatRow_insertZeroRowCol_getElem {B kB pos r c : ℕ} {mat : List ℕ}
    (hr : r < B) (hc : c < B) :
    (flatRow (insertZeroRowCol B kB pos mat) B r)[c]'(by
      rw [flatRow_length (insertZeroRowCol_length B kB pos mat) hr]; exact hc) =
    if r ≤ kB ∧ c ≤ kB ∧ r ≠ pos ∧ c ≠ pos then
      mat.getD ((if r < pos then r else r - 1) * B + (if c < pos then c else c - 1)) 0
    else 0 := by
  have hB_pos : 0 < B := by wr_omega
  have hidx : r * B + c < B * B := by
    have h1 : (r + 1) * B ≤ B * B := Nat.mul_le_mul_right B (by wr_omega)
    have h2 : (r + 1) * B = r * B + B := by ring
    wr_omega
  have hdiv : (r * B + c) / B = r := by
    rw [Nat.mul_comm, Nat.mul_add_div hB_pos, Nat.div_eq_of_lt hc, Nat.add_zero]
  have hmod : (r * B + c) % B = c := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
  unfold flatRow
  rw [List.getElem_take, List.getElem_drop]
  simp only [insertZeroRowCol, List.getElem_map, List.getElem_range, hdiv, hmod]

theorem stInsertZeroRow_meets {ws : ℕ} {prog : Program} {f readCellP : ℕ}
    (hp : prog.procs[f]? = some (stInsertZeroRow readCellP))
    (hrc : Meets ws prog readCellP ((stReadShiftedCellSpec ws).withCost fun _ _ => 45)) :
    Meets ws prog f ((stInsertZeroRowSpec ws).withCost fun d _ => 110 * d.B + 30) := by
  sep_enter d with hpos hkB hr hmlen hws
  sep_apply (show Assn.block pTmpRow d.B =
    ⨆ tr0 : List ℕ, ⌜tr0.length = d.B⌝ * Assn.list pTmpRow tr0 from rfl)
  sep_words
  have hB_pos : 0 < d.B := by wr_omega
  have hpM_end : pMat + d.B * d.B ≤ 2 ^ ws := by
    have := hwords (List.ne_nil_of_length_pos (by rw [hmlen]; exact Nat.mul_pos hB_pos hB_pos)); wr_omega
  have hpT_end : pTmpRow + d.B ≤ 2 ^ ws := by
    have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  sep_apply (Assn.list_le_block (a := pTmpRow) ‹tr0.length = d.B›)
  wr_set row := flatRow (insertZeroRowCol d.B d.kB d.pos d.mat) d.B d.r
  have hrow_len : row.length = d.B := flatRow_length (insertZeroRowCol_length d.B d.kB d.pos d.mat) hr
  sep_apply (show Assn.block pTmpRow d.B =
    Assn.list pTmpRow (row.take 0) * Assn.block (pTmpRow + 0) (d.B - 0) from by simp)
  sep_step -- c := 0
  sep_while (fun st : ℕ × ℕ =>
    let k := st.1
    (⟨[pMat, d.B, d.kB, d.pos, d.r, pTmpRow, k, st.2],
      k ≤ d.B,
      110 * (d.B - k) + 12,
      [Assn.list pMat d.mat, Assn.list pTmpRow (row.take k),
       Assn.block (pTmpRow + k) (d.B - k)]⟩ : SInv))
    (fun st => d.B - st.1)
    from (0, 0) with st
  · rcases st with ⟨k, _⟩
    dsimp only at hinv hcond ⊢
    have hk_lt : k < d.B := by wr_omega
    have htk_len : (row.take k).length = k := by rw [List.length_take, Nat.min_eq_left (by wr_omega)]
    have htake_nxt : row.take (k + 1) = row.take k ++ [row[k]'(by wr_omega)] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by wr_omega), Option.toList_some]
    have hpT_k : pTmpRow + k < 2 ^ ws := by wr_omega
    have hget_row := flatRow_insertZeroRowCol_getElem (B := d.B) (kB := d.kB) (pos := d.pos) (mat := d.mat) hr hk_lt
    sep_step -- if kB < r
    · have h0 : row[k]'(by wr_omega) = 0 := by
        dsimp only [row]; rw [hget_row]; rw [ite_eq_right (fun h => by wr_omega)]
      sep_apply (block_pop_one_sd (pTmpRow + k) (d.B - k) (by wr_omega))
      sep_step
      sep_apply (show Assn.list pTmpRow (row.take k) * Assn.list (pTmpRow + k) [0] =
        Assn.list pTmpRow (row.take (k + 1)) from by rw [htake_nxt, h0, Assn.list_append, htk_len])
      sep_apply (show Assn.block (pTmpRow + k + 1) (d.B - k - 1) =
        Assn.block (pTmpRow + (k + 1)) (d.B - (k + 1)) from by simp [Nat.add_assoc, Nat.sub_sub])
      sep_step
    · sep_step -- if kB < c
      · have h0 : row[k]'(by wr_omega) = 0 := by
          dsimp only [row]; rw [hget_row]; rw [ite_eq_right (fun h => by wr_omega)]
        sep_apply (block_pop_one_sd (pTmpRow + k) (d.B - k) (by wr_omega))
        sep_step
        sep_apply (show Assn.list pTmpRow (row.take k) * Assn.list (pTmpRow + k) [0] =
          Assn.list pTmpRow (row.take (k + 1)) from by rw [htake_nxt, h0, Assn.list_append, htk_len])
        sep_apply (show Assn.block (pTmpRow + k + 1) (d.B - k - 1) =
          Assn.block (pTmpRow + (k + 1)) (d.B - (k + 1)) from by simp [Nat.add_assoc, Nat.sub_sub])
        sep_step
      · sep_step -- if r == pos
        · have h0 : row[k]'(by wr_omega) = 0 := by
            dsimp only [row]; rw [hget_row]; rw [ite_eq_right (fun h => h.2.2.1 hcond_3)]
          sep_apply (block_pop_one_sd (pTmpRow + k) (d.B - k) (by wr_omega))
          sep_step -- mem[pTmpRow + c] := 0
          sep_apply (show Assn.list pTmpRow (row.take k) * Assn.list (pTmpRow + k) [0] =
            Assn.list pTmpRow (row.take (k + 1)) from by rw [htake_nxt, h0, Assn.list_append, htk_len])
          sep_apply (show Assn.block (pTmpRow + k + 1) (d.B - k - 1) =
            Assn.block (pTmpRow + (k + 1)) (d.B - (k + 1)) from by simp [Nat.add_assoc, Nat.sub_sub])
          sep_step -- c := c + 1
        · sep_step -- if c == pos
          · have h0 : row[k]'(by wr_omega) = 0 := by
              dsimp only [row]; rw [hget_row]; rw [ite_eq_right (fun h => h.2.2.2 hcond_4)]
            sep_apply (block_pop_one_sd (pTmpRow + k) (d.B - k) (by wr_omega))
            sep_step -- mem[pTmpRow + c] := 0
            sep_apply (show Assn.list pTmpRow (row.take k) * Assn.list (pTmpRow + k) [0] =
              Assn.list pTmpRow (row.take (k + 1)) from by rw [htake_nxt, h0, Assn.list_append, htk_len])
            sep_apply (show Assn.block (pTmpRow + k + 1) (d.B - k - 1) =
              Assn.block (pTmpRow + (k + 1)) (d.B - (k + 1)) from by simp [Nat.add_assoc, Nat.sub_sub])
            sep_step -- c := c + 1
          · wr_set r0 := if d.r < d.pos then d.r else d.r - 1
            wr_set c0 := if k < d.pos then k else k - 1
            have hv_eq : row[k]'(by wr_omega) = d.mat.getD (r0 * d.B + c0) 0 := by
              dsimp only [row]; rw [hget_row]
              simp [hcond_1, hcond_2, hcond_3, hcond_4]
            sep_step -- seq_assoc
            sep_step from (⟨d.B, d.pos, d.r, k, d.mat⟩ : StReadShiftIn)
            subst val
            sep_apply (block_pop_one_sd (pTmpRow + k) (d.B - k) (by wr_omega))
            sep_step -- mem[pTmpRow + c] := val
            sep_apply (show Assn.list pTmpRow (row.take k) * Assn.list (pTmpRow + k) [d.mat.getD (r0 * d.B + c0) 0] =
              Assn.list pTmpRow (row.take (k + 1)) from by rw [htake_nxt, hv_eq, Assn.list_append, htk_len])
            sep_apply (show Assn.block (pTmpRow + k + 1) (d.B - k - 1) =
              Assn.block (pTmpRow + (k + 1)) (d.B - (k + 1)) from by simp [Nat.add_assoc, Nat.sub_sub])
            sep_step -- c := c + 1
  · rcases st with ⟨k, _⟩
    dsimp only at hinv hcond ⊢
    have hk_eq : k = d.B := by wr_omega
    subst k
    sep_apply (show Assn.list pTmpRow (row.take d.B) * Assn.block (pTmpRow + d.B) 0 =
      Assn.list pTmpRow row from by rw [← hrow_len, List.take_length, Assn.block_zero, mul_one])
    sep_step -- return 0

/-- Expands `pMat[0..B²)` by inserting a zero row & column at `pos` via `rowP` and `copyP` (`O(B² + 1)`). -/
wram_def stInsertZeroRowCol (rowP copyP : ℕ) (pMat, B, kB, pos, pTmpMat) {
  r := 0
  while r < B {
    _r := rowP(pMat, B, kB, pos, r, pTmpMat + r * B)
    r := r + 1
  }
  _r := copyP(pTmpMat, pMat, B * B)
  return 0
}

structure StInsZeroMatIn where
  B : ℕ
  kB : ℕ
  pos : ℕ
  mat : List ℕ

def stInsertZeroRowColSpec (ws : ℕ) : Spec StInsZeroMatIn where
  pre := fun d args =>
    ⨆ (pMat : ℕ) (pTmpMat : ℕ),
      ⌜args = [pMat, d.B, d.kB, d.pos, pTmpMat] ∧
        d.pos ≤ d.kB ∧ d.kB < d.B ∧ d.mat.length = d.B * d.B ∧
        d.B * d.B + 32 < 2 ^ ws⌝ *
      Assn.list pMat d.mat * Assn.block pTmpMat (d.B * d.B)
  post := fun d args res =>
    ⨆ (pMat : ℕ) (pTmpMat : ℕ),
      ⌜args = [pMat, d.B, d.kB, d.pos, pTmpMat] ∧ res = 0⌝ *
      Assn.list pMat (insertZeroRowCol d.B d.kB d.pos d.mat) * Assn.block pTmpMat (d.B * d.B)

theorem stInsertZeroRowCol_meets {ws : ℕ} {prog : Program} {f rowP copyP : ℕ} {Kcp : ℕ}
    (hf : prog.procs[f]? = some (stInsertZeroRowCol rowP copyP))
    (hrow : Meets ws prog rowP ((stInsertZeroRowSpec ws).withCost fun d _ => 110 * d.B + 30))
    (hcp : Meets ws prog copyP ((copySpec ws).withCost fun x _ => Kcp * (x.1.length + 1))) :
    Meets ws prog f ((stInsertZeroRowColSpec ws).withCost fun d _ =>
      (Kcp + 190) * (d.B * d.B + 1)) := by
  sep_enter d with hpos hkB hmlen hws
  sep_apply (show Assn.block pTmpMat (d.B * d.B) =
    ⨆ tm0 : List ℕ, ⌜tm0.length = d.B * d.B⌝ * Assn.list pTmpMat tm0 from rfl)
  sep_words
  have hB_pos : 0 < d.B := by wr_omega
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have hpT_end : pTmpMat + d.B * d.B ≤ 2 ^ ws := by
    have := hwords_2 (List.ne_nil_of_length_pos (by rw [‹tm0.length = d.B * d.B›]; exact Nat.mul_pos hB_pos hB_pos)); wr_omega
  sep_apply (Assn.list_le_block (a := pTmpMat) ‹tm0.length = d.B * d.B›)
  wr_set dst := insertZeroRowCol d.B d.kB d.pos d.mat
  have hdst_len : dst.length = d.B * d.B := insertZeroRowCol_length d.B d.kB d.pos d.mat
  wr_set stepC := 110 * d.B + 55 with hsc_def
  have hcost : d.B * stepC + Kcp * (d.B * d.B + 1) + 45 ≤ (Kcp + 190) * (d.B * d.B + 1) := by
    have hB_le : d.B ≤ d.B * d.B := Nat.le_mul_self d.B
    have h1 : d.B * stepC = 110 * (d.B * d.B) + 55 * d.B := by rw [hsc_def]; ring
    have h2 : (Kcp + 190) * (d.B * d.B + 1) = Kcp * (d.B * d.B + 1) + 190 * (d.B * d.B) + 190 := by ring
    wr_omega
  have hcostZ : (((d.B : ℤ) - (0 : ℕ)) * (stepC : ℤ) + (Kcp : ℤ) * ((d.B : ℤ) * (d.B : ℤ) + 1) + 45) ≤
      (((Kcp + 190) * (d.B * d.B + 1) : ℕ) : ℤ) := by
    have : (((d.B * stepC + Kcp * (d.B * d.B + 1) + 45 : ℕ) : ℤ)) ≤
        (((Kcp + 190) * (d.B * d.B + 1) : ℕ) : ℤ) := by exact_mod_cast hcost
    push_cast at this ⊢; wr_linarith
  sep_apply (show Assn.block pTmpMat (d.B * d.B) =
    Assn.list pTmpMat (dst.take (0 * d.B)) * Assn.block (pTmpMat + 0 * d.B) ((d.B - 0) * d.B) from by simp)
  sep_step -- r := 0
  sep_while (fun st : ℕ × ℕ =>
    let k := st.1
    (⟨[pMat, d.B, d.kB, d.pos, pTmpMat, k, st.2],
      k ≤ d.B,
      (d.B - k) * stepC + Kcp * (d.B * d.B + 1) + 32,
      [Assn.list pMat d.mat, Assn.list pTmpMat (dst.take (k * d.B)),
       Assn.block (pTmpMat + k * d.B) ((d.B - k) * d.B)]⟩ : SInv))
    (fun st => d.B - st.1)
    from (0, 0) with st
  · rcases st with ⟨k, _⟩
    dsimp only at hinv hcond ⊢
    have hk_lt : k < d.B := by wr_omega
    have hkB_le : k * d.B ≤ d.B * d.B := Nat.mul_le_mul_right d.B (by wr_omega)
    have hsplit : (d.B - k) * d.B = d.B + (d.B - (k + 1)) * d.B := by
      have : d.B - k = 1 + (d.B - (k + 1)) := by wr_omega
      rw [this, Nat.add_mul, Nat.one_mul]
    have haddr : pTmpMat + k * d.B + d.B = pTmpMat + (k + 1) * d.B := by
      have : (k + 1) * d.B = k * d.B + d.B := by ring
      wr_omega
    have hpT_k : pTmpMat + k * d.B < 2 ^ ws := by
      have h1 : (k + 1) * d.B ≤ d.B * d.B := Nat.mul_le_mul_right d.B (by wr_omega)
      have h2 : (k + 1) * d.B = k * d.B + d.B := by ring
      wr_omega
    sep_apply (show Assn.block (pTmpMat + k * d.B) ((d.B - k) * d.B) =
      Assn.block (pTmpMat + k * d.B) d.B * Assn.block (pTmpMat + (k + 1) * d.B) ((d.B - (k + 1)) * d.B) from by
      rw [hsplit, Assn.block_add, haddr])
    sep_step from (⟨d.B, d.kB, d.pos, k, d.mat⟩ : StInsZeroRowIn)
    have htk_len : (dst.take (k * d.B)).length = k * d.B := by
      rw [List.length_take, Nat.min_eq_left (by wr_omega)]
    have htake_nxt : dst.take ((k + 1) * d.B) = dst.take (k * d.B) ++ flatRow dst d.B k := by
      unfold flatRow
      have h1 : (k + 1) * d.B = k * d.B + d.B := by ring
      rw [h1, List.take_add]
    sep_apply (show Assn.list pTmpMat (dst.take (k * d.B)) * Assn.list (pTmpMat + k * d.B) (flatRow dst d.B k) =
      Assn.list pTmpMat (dst.take ((k + 1) * d.B)) from by rw [htake_nxt, Assn.list_append, htk_len])
    have hrem : (d.B - k) * stepC = (d.B - (k + 1)) * stepC + stepC := by
      have : d.B - k = (d.B - (k + 1)) + 1 := by wr_omega
      rw [this, Nat.add_mul, Nat.one_mul]
    have hremZ : (((d.B : ℤ) - (k : ℤ)) * (stepC : ℤ)) =
        (((d.B : ℤ) - ((k + 1 : ℕ) : ℤ)) * (stepC : ℤ)) + (stepC : ℤ) := by
      push_cast; ring
    sep_step -- r := r + 1
  · rcases st with ⟨k, _⟩
    dsimp only at hinv hcond ⊢
    have hk_eq : k = d.B := by wr_omega
    subst k
    sep_apply (show Assn.list pTmpMat (dst.take (d.B * d.B)) * Assn.block (pTmpMat + d.B * d.B) ((d.B - d.B) * d.B) =
      Assn.list pTmpMat dst from by rw [Nat.sub_self, Nat.zero_mul, Assn.block_zero, mul_one, ← hdst_len, List.take_length])
    sep_step from (dst, d.mat) -- copyP
    sep_apply (Assn.list_le_block (a := pTmpMat) hdst_len)
    have hdst_cpZ : ((Kcp * (dst.length + 1) : ℕ) : ℤ) = (Kcp : ℤ) * ((d.B : ℤ) * (d.B : ℤ) + 1) := by
      rw [hdst_len]; push_cast; ring
    sep_step -- return 0

end StrengthenBagOps

/-! ## Section 2: Node Insertion, Prefix Sweep, `dynStrengthen`, and `strengthenDriverMod` -/

section StrengthenDriver

/-- Inserts vertex `u` into bag `x` (`blList[x]`, `bagFlat[x]`, `edgesFlat[x]`) if not already
present, maintaining sorted bags and canonical `encodeClAdj B` (`O(B² + 1)`). -/
wram_def stInsertVertBag (findPosP insBagP insMatP : ℕ)
    (pBagLen, pBag, pEdges, B, x, u, pTmpBag, pTmpMat) {
  kB := mem[pBagLen + x]
  pRow := pBag + x * B
  pos := findPosP(pRow, kB, u)
  present := 0
  if pos < kB {
    w := mem[pRow + pos]
    if w == u {
      present := 1
    }
  }
  if present == 0 {
    _r := insBagP(pRow, kB, pos, u, pTmpBag)
    mem[pBagLen + x] := kB + 1
    _r := insMatP(pEdges + x * (B * B), B, kB, pos, pTmpMat)
  }
  return 0
}

/-- Pure one-node update model for `stInsertVertBag`. -/
noncomputable def insertVertBagModel (B x u : ℕ) (H : FinGraph)
    (blList bagFlat edgesFlat : List ℕ) : List ℕ × List ℕ × List ℕ :=
  if u ∈ H.verts then (blList, bagFlat, edgesFlat)
  else
    let H' : FinGraph := ⟨insert u H.verts, H.edges⟩
    (blList.set x H'.verts.card,
     flatSetRow bagFlat B x (encodeBagRow B H'.verts),
     flatSetRow edgesFlat (B * B) x (encodeClAdj B H'))

structure StInsVertBagIn where
  cap : ℕ
  B : ℕ
  x : ℕ
  u : ℕ
  H : FinGraph
  blList : List ℕ
  bagFlat : List ℕ
  edgesFlat : List ℕ

def stInsertVertBagSpec (ws : ℕ) : Spec StInsVertBagIn where
  pre := fun d args =>
    ⨆ (pBagLen : ℕ) (pBag : ℕ) (pEdges : ℕ) (pTmpBag : ℕ) (pTmpMat : ℕ),
      ⌜args = [pBagLen, pBag, pEdges, d.B, d.x, d.u, pTmpBag, pTmpMat] ∧
        d.x < d.cap ∧ 1 ≤ d.B ∧
        d.blList.length = d.cap ∧ d.bagFlat.length = d.cap * d.B ∧
        d.edgesFlat.length = d.cap * (d.B * d.B) ∧
        d.H.IsCanonical ∧ (d.u ∉ d.H.verts → d.H.verts.card < d.B) ∧
        d.H.verts.card ≤ d.B ∧
        d.blList.getD d.x 0 = d.H.verts.card ∧
        flatRow d.bagFlat d.B d.x = encodeBagRow d.B d.H.verts ∧
        flatRow d.edgesFlat (d.B * d.B) d.x = encodeClAdj d.B d.H ∧
        d.cap * (d.B * d.B) + d.B * d.B + 64 < 2 ^ ws⌝ *
      Assn.list pBagLen d.blList * Assn.list pBag d.bagFlat * Assn.list pEdges d.edgesFlat *
      Assn.block pTmpBag d.B * Assn.block pTmpMat (d.B * d.B)
  post := fun d args r =>
    ⨆ (pBagLen : ℕ) (pBag : ℕ) (pEdges : ℕ) (pTmpBag : ℕ) (pTmpMat : ℕ),
      let res := insertVertBagModel d.B d.x d.u d.H d.blList d.bagFlat d.edgesFlat
      ⌜args = [pBagLen, pBag, pEdges, d.B, d.x, d.u, pTmpBag, pTmpMat] ∧ r = 0⌝ *
      Assn.list pBagLen res.1 * Assn.list pBag res.2.1 * Assn.list pEdges res.2.2 *
      Assn.block pTmpBag d.B * Assn.block pTmpMat (d.B * d.B)

private lemma mem_iff_pos_eq_u {S : Finset ℕ} {u : ℕ} :
    let xs := S.sort (· ≤ ·)
    let pos := insertPosSorted xs u
    u ∈ S ↔ (pos < xs.length ∧ xs.getD pos 0 = u) := by
  intro xs pos
  have hpw_le : xs.Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
  have hnd : xs.Nodup := Finset.sort_nodup S (· ≤ ·)
  have hpw_lt : xs.Pairwise (· < ·) :=
    List.Pairwise.imp_of_mem (fun {a b} _ _ h => lt_of_le_of_ne h.1 h.2)
      (List.pairwise_and_iff.mpr ⟨hpw_le, hnd⟩)
  constructor
  · intro hu
    have hmem : u ∈ xs := (Finset.mem_sort _).mpr hu
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
    have hge_pos : pos ≤ i := by
      by_contra hlt
      have h1 := insertPosSorted_lt_of_lt xs u i (by wr_omega)
      rw [List.getD_eq_getElem _ _ hi, hget] at h1; wr_omega
    have hpos_lt : pos < xs.length := by wr_omega
    refine ⟨hpos_lt, ?_⟩
    have hge := insertPosSorted_ge_of_ge xs u pos hpw_lt le_rfl hpos_lt
    by_cases hpi : pos = i
    · subst hpi; rw [List.getD_eq_getElem _ _ hi, hget]
    · have hlt := (List.pairwise_iff_getElem.mp hpw_lt) pos i hpos_lt hi (by wr_omega)
      rw [hget] at hlt; rw [List.getD_eq_getElem _ _ hpos_lt] at hge; wr_omega
  · rintro ⟨hpos_lt, hget⟩
    rw [List.getD_eq_getElem _ _ hpos_lt] at hget
    exact (Finset.mem_sort _).mp (hget ▸ List.getElem_mem hpos_lt)

theorem stInsertVertBag_meets {ws : ℕ} {prog : Program} {f findPosP insBagP insMatP : ℕ} {Kbag Kmat : ℕ}
    (hf : prog.procs[f]? = some (stInsertVertBag findPosP insBagP insMatP))
    (hfind : Meets ws prog findPosP ((stFindInsertPosSpec ws).withCost fun (xs, _) _ => 45 * xs.length + 25))
    (hbag : Meets ws prog insBagP ((stInsertBagRowSpec ws).withCost fun (xs, _, _) _ => Kbag * (xs.length + 1)))
    (hmat : Meets ws prog insMatP ((stInsertZeroRowColSpec ws).withCost fun d _ => Kmat * (d.B * d.B + 1))) :
    Meets ws prog f ((stInsertVertBagSpec ws).withCost fun d _ =>
      (Kbag + Kmat + 200) * (d.B * d.B + 1)) := by
  sep_enter d with hx_cap hB1 hbl_l hbag_l hedg_l hcan hu_lt hcard_le hbl_x hbag_x hedg_x hws
  sep_words
  have hB_pos : 0 < d.B := by wr_omega
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  wr_set xs := d.H.verts.sort (· ≤ ·)
  have hxs_len : xs.length = d.H.verts.card := Finset.length_sort _
  have hpw_lt : xs.Pairwise (· < ·) :=
    List.Pairwise.imp_of_mem (fun {a b} _ _ h => lt_of_le_of_ne h.1 h.2)
      (List.pairwise_and_iff.mpr ⟨Finset.pairwise_sort _ _, Finset.sort_nodup _ _⟩)
  have hpBL_end : pBagLen + d.cap ≤ 2 ^ ws := by
    have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpBag_end : pBag + d.cap * d.B ≤ 2 ^ ws := by
    have := hwords_2 (List.ne_nil_of_length_pos (by rw [hbag_l]; exact Nat.mul_pos (by wr_omega) hB_pos)); wr_omega
  have hpEdg_end : pEdges + d.cap * (d.B * d.B) ≤ 2 ^ ws := by
    have := hwords_3 (List.ne_nil_of_length_pos (by rw [hedg_l]; exact Nat.mul_pos (by wr_omega) (Nat.mul_pos hB_pos hB_pos))); wr_omega
  have hxB_lt : d.x * d.B < d.cap * d.B := Nat.mul_lt_mul_of_pos_right hx_cap hB_pos
  have hxB2_lt : d.x * (d.B * d.B) < d.cap * (d.B * d.B) := Nat.mul_lt_mul_of_pos_right hx_cap (Nat.mul_pos hB_pos hB_pos)
  have hkB_get : d.blList[d.x]'(by wr_omega) = d.H.verts.card := by
    rw [← hbl_x]; exact (List.getD_eq_getElem _ 0 (by wr_omega)).symm
  sep_step; rw [hkB_get] at hkB; subst hkB
  sep_step; subst pRow
  sep_apply (assn_flat_split_row pBag hbag_l hx_cap)
  sep_apply (show Assn.list (pBag + d.x * d.B) (flatRow d.bagFlat d.B d.x) =
    Assn.list (pBag + d.x * d.B) xs *
    Assn.list (pBag + d.x * d.B + xs.length) (List.replicate (d.B - d.H.verts.card) 0) from by
    rw [hbag_x, hxs_len, assn_encodeBagRow_split])
  have hxs_ws : xs.length + 16 < 2 ^ ws := by
    have : d.B ≤ d.B * d.B := Nat.le_mul_self d.B; wr_omega
  sep_step from (xs, d.u) -- pos := findPosP
  subst pos
  wr_set pos := insertPosSorted xs d.u
  have hpos_le : pos ≤ xs.length := insertPosSorted_le_length xs d.u
  sep_step -- present := 0
  have hmem_iff := mem_iff_pos_eq_u (S := d.H.verts) (u := d.u)
  have hB_le_B2 : d.B ≤ d.B * d.B := Nat.le_mul_self d.B
  have hflat_edg_len : (flatRow d.edgesFlat (d.B * d.B) d.x).length = d.B * d.B :=
    flatRow_length hedg_l hx_cap
  have hcost_all : 45 * xs.length + Kbag * (xs.length + 1) + Kmat * (d.B * d.B + 1) + 140 ≤
      (Kbag + Kmat + 200) * (d.B * d.B + 1) := by
    have m1 : Kbag * (xs.length + 1) ≤ Kbag * (d.B * d.B + 1) := Nat.mul_le_mul_left Kbag (by wr_omega)
    have hs : (Kbag + Kmat + 200) * (d.B * d.B + 1) =
      Kbag * (d.B * d.B + 1) + Kmat * (d.B * d.B + 1) + 200 * (d.B * d.B + 1) := by ring
    wr_omega
  have hcost_allZ : ((45 * xs.length + 25 : ℕ) : ℤ) + ((Kbag * (xs.length + 1) : ℕ) : ℤ) +
      ((Kmat * (d.B * d.B + 1) : ℕ) : ℤ) + 100 ≤ (((Kbag + Kmat + 200) * (d.B * d.B + 1) : ℕ) : ℤ) := by
    have : ((45 * xs.length + Kbag * (xs.length + 1) + Kmat * (d.B * d.B + 1) + 140 : ℕ) : ℤ) ≤
        (((Kbag + Kmat + 200) * (d.B * d.B + 1) : ℕ) : ℤ) := by exact_mod_cast hcost_all
    push_cast at this ⊢; wr_linarith
  sep_step -- if pos < kB
  · have hpRow_pos : pBag + d.x * d.B + pos < 2 ^ ws := by
      have h1 : (d.x + 1) * d.B ≤ d.cap * d.B := Nat.mul_le_mul_right d.B (by wr_omega)
      have h2 : (d.x + 1) * d.B = d.x * d.B + d.B := by ring
      wr_omega
    sep_step -- seq_assoc
    sep_step -- w := mem[pRow + pos]
    have hw_get : xs[pos]'(by wr_omega) = xs.getD pos 0 := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
    sep_step -- if w == u
    · have hu_mem : d.u ∈ d.H.verts := hmem_iff.mpr ⟨by dsimp only [pos, xs] at hcond hxs_len ⊢; wr_omega, by rw [← hw_get]; exact hcond_1⟩
      sep_step -- present := 1
      sep_step -- if present == 0 (false!)
      sep_step -- skip
      sep_apply (show Assn.list (pBag + d.x * d.B) xs *
          Assn.list (pBag + d.x * d.B + xs.length) (List.replicate (d.B - d.H.verts.card) 0) =
        Assn.list (pBag + d.x * d.B) (flatRow d.bagFlat d.B d.x) from by
        rw [hbag_x, hxs_len, assn_encodeBagRow_split])
      sep_apply (assn_flat_split_row pBag hbag_l hx_cap).symm
      have hmod : insertVertBagModel d.B d.x d.u d.H d.blList d.bagFlat d.edgesFlat =
          (d.blList, d.bagFlat, d.edgesFlat) := by simp [insertVertBagModel, hu_mem]
      rw [hmod]
      sep_step -- return 0
    · have hu_not : d.u ∉ d.H.verts := fun hm =>
        hcond_1 (by rw [hw_get]; exact (hmem_iff.mp hm).2)
      have hcard_lt : d.H.verts.card < d.B := hu_lt hu_not
      sep_step -- skip
      sep_step -- if present == 0 (true!)
      · sep_apply (show Assn.list (pBag + d.x * d.B + xs.length) (List.replicate (d.B - d.H.verts.card) 0) =
          Assn.list (pBag + d.x * d.B + xs.length) [0] *
          Assn.list (pBag + d.x * d.B + xs.length + 1) (List.replicate (d.B - (d.H.verts.card + 1)) 0) from by
          have h1 : d.B - d.H.verts.card = 1 + (d.B - (d.H.verts.card + 1)) := by wr_omega
          rw [h1, List.replicate_add, Assn.list_append]; simp)
        sep_apply (Assn.list_le_block (a := pBag + d.x * d.B + xs.length) (l := [0]) (n := 1) rfl)
        sep_apply (show Assn.block pTmpBag d.B =
          Assn.block pTmpBag (xs.length + 1) * Assn.block (pTmpBag + (xs.length + 1)) (d.B - (xs.length + 1)) from by
          rw [← Assn.block_add, Nat.add_sub_of_le (by wr_omega)])
        sep_step -- seq_assoc
        sep_step from (xs, pos, d.u) -- insBagP
        sep_apply (show Assn.block pTmpBag (xs.length + 1) * Assn.block (pTmpBag + (xs.length + 1)) (d.B - (xs.length + 1)) =
          Assn.block pTmpBag d.B from by rw [← Assn.block_add, Nat.add_sub_of_le (by wr_omega)])
        sep_step -- seq_assoc
        sep_step -- mem[pBagLen + x] := kB + 1
        sep_apply (assn_flat_split_row pEdges hedg_l hx_cap)
        sep_step from (⟨d.B, d.H.verts.card, pos, flatRow d.edgesFlat (d.B * d.B) d.x⟩ : StInsZeroMatIn)
        wr_set H' : FinGraph := ⟨insert d.u d.H.verts, d.H.edges⟩
        have hH'_card : H'.verts.card = d.H.verts.card + 1 := Finset.card_insert_of_notMem hu_not
        have hbag_new : Assn.list (pBag + d.x * d.B) (insertAtList xs pos d.u) *
            Assn.list (pBag + d.x * d.B + xs.length + 1) (List.replicate (d.B - (d.H.verts.card + 1)) 0) =
            Assn.list (pBag + d.x * d.B) (encodeBagRow d.B H'.verts) := by
          rw [insertAtList_eq_sort_insert d.H.verts hu_not, ← hH'_card,
            show pBag + d.x * d.B + xs.length + 1 = pBag + d.x * d.B + H'.verts.card by wr_omega,
            assn_encodeBagRow_split]
        sep_apply hbag_new
        sep_apply (assn_flat_set_row pBag hbag_l (encodeBagRow_length (by wr_omega)) hx_cap).symm
        have hedg_new : insertZeroRowCol d.B d.H.verts.card pos (flatRow d.edgesFlat (d.B * d.B) d.x) =
            encodeClAdj d.B H' := by
          rw [hedg_x]; exact insertZeroRowCol_encodeClAdj hcan hu_not hcard_lt
        rw [hedg_new]
        sep_apply (assn_flat_set_row pEdges hedg_l (encodeClAdj_length d.B H') hx_cap).symm
        have hmod : insertVertBagModel d.B d.x d.u d.H d.blList d.bagFlat d.edgesFlat =
            (d.blList.set d.x (d.H.verts.card + 1),
             flatSetRow d.bagFlat d.B d.x (encodeBagRow d.B H'.verts),
             flatSetRow d.edgesFlat (d.B * d.B) d.x (encodeClAdj d.B H')) := by
          simp [insertVertBagModel, hu_not, H', hH'_card]
        rw [hmod]
        sep_step -- return 0
  · have hu_not : d.u ∉ d.H.verts := fun hm => by
      have := (hmem_iff.mp hm).1; dsimp only [pos, xs] at *; wr_omega
    have hcard_lt : d.H.verts.card < d.B := hu_lt hu_not
    sep_step -- skip
    sep_step -- if present == 0 (true!)
    · sep_apply (show Assn.list (pBag + d.x * d.B + xs.length) (List.replicate (d.B - d.H.verts.card) 0) =
        Assn.list (pBag + d.x * d.B + xs.length) [0] *
        Assn.list (pBag + d.x * d.B + xs.length + 1) (List.replicate (d.B - (d.H.verts.card + 1)) 0) from by
        have h1 : d.B - d.H.verts.card = 1 + (d.B - (d.H.verts.card + 1)) := by wr_omega
        rw [h1, List.replicate_add, Assn.list_append]; simp)
      sep_apply (Assn.list_le_block (a := pBag + d.x * d.B + xs.length) (l := [0]) (n := 1) rfl)
      sep_apply (show Assn.block pTmpBag d.B =
        Assn.block pTmpBag (xs.length + 1) * Assn.block (pTmpBag + (xs.length + 1)) (d.B - (xs.length + 1)) from by
        rw [← Assn.block_add, Nat.add_sub_of_le (by wr_omega)])
      sep_step -- seq_assoc
      sep_step from (xs, pos, d.u) -- insBagP
      sep_apply (show Assn.block pTmpBag (xs.length + 1) * Assn.block (pTmpBag + (xs.length + 1)) (d.B - (xs.length + 1)) =
        Assn.block pTmpBag d.B from by rw [← Assn.block_add, Nat.add_sub_of_le (by wr_omega)])
      sep_step -- seq_assoc
      sep_step -- mem[pBagLen + x] := kB + 1
      sep_apply (assn_flat_split_row pEdges hedg_l hx_cap)
      sep_step from (⟨d.B, d.H.verts.card, pos, flatRow d.edgesFlat (d.B * d.B) d.x⟩ : StInsZeroMatIn)
      wr_set H' : FinGraph := ⟨insert d.u d.H.verts, d.H.edges⟩
      have hH'_card : H'.verts.card = d.H.verts.card + 1 := Finset.card_insert_of_notMem hu_not
      have hbag_new : Assn.list (pBag + d.x * d.B) (insertAtList xs pos d.u) *
          Assn.list (pBag + d.x * d.B + xs.length + 1) (List.replicate (d.B - (d.H.verts.card + 1)) 0) =
          Assn.list (pBag + d.x * d.B) (encodeBagRow d.B H'.verts) := by
        rw [insertAtList_eq_sort_insert d.H.verts hu_not, ← hH'_card,
          show pBag + d.x * d.B + xs.length + 1 = pBag + d.x * d.B + H'.verts.card by wr_omega,
          assn_encodeBagRow_split]
      sep_apply hbag_new
      sep_apply (assn_flat_set_row pBag hbag_l (encodeBagRow_length (by wr_omega)) hx_cap).symm
      have hedg_new : insertZeroRowCol d.B d.H.verts.card pos (flatRow d.edgesFlat (d.B * d.B) d.x) =
          encodeClAdj d.B H' := by
        rw [hedg_x]; exact insertZeroRowCol_encodeClAdj hcan hu_not hcard_lt
      rw [hedg_new]
      sep_apply (assn_flat_set_row pEdges hedg_l (encodeClAdj_length d.B H') hx_cap).symm
      have hmod : insertVertBagModel d.B d.x d.u d.H d.blList d.bagFlat d.edgesFlat =
          (d.blList.set d.x (d.H.verts.card + 1),
           flatSetRow d.bagFlat d.B d.x (encodeBagRow d.B H'.verts),
           flatSetRow d.edgesFlat (d.B * d.B) d.x (encodeClAdj d.B H')) := by
        simp [insertVertBagModel, hu_not, H', hH'_card]
      rw [hmod]
      sep_step -- return 0

/-- Inserts `u` into every bag `x ∈ pW[0..kW)` and sets `mem[pTop + u] := root` (`O(kW · B² + 1)`). -/
wram_def stInsertVertOnPrefix (insBagP : ℕ)
    (pBagLen, pBag, pEdges, pTop, B, root, u, pW, kW, pTmpBag, pTmpMat) {
  i := 0
  while i < kW {
    x := mem[pW + i]
    _r := insBagP(pBagLen, pBag, pEdges, B, x, u, pTmpBag, pTmpMat)
    i := i + 1
  }
  mem[pTop + u] := root
  return 0
}

/-- Pure prefix-insertion model: applies `insertVertBagModel` across all `x ∈ W`. -/
noncomputable def insertVertOnPrefixModel (B u : ℕ) (HOf : ℕ → FinGraph) (W : List ℕ)
    (blList bagFlat edgesFlat : List ℕ) : List ℕ × List ℕ × List ℕ :=
  W.foldl (fun st x => insertVertBagModel B x u (HOf x) st.1 st.2.1 st.2.2)
    (blList, bagFlat, edgesFlat)

lemma insertVertOnPrefixModel_lengths (B u : ℕ) (HOf : ℕ → FinGraph) (W : List ℕ)
    (bl0 bag0 edg0 : List ℕ) (cap : ℕ)
    (hbl : bl0.length = cap) (hbag : bag0.length = cap * B) (hedg : edg0.length = cap * (B * B))
    (hW : ∀ x ∈ W, x < cap)
    (hB : ∀ x ∈ W, (HOf x).verts.card + 1 ≤ B) :
    let res := insertVertOnPrefixModel B u HOf W bl0 bag0 edg0
    res.1.length = cap ∧ res.2.1.length = cap * B ∧ res.2.2.length = cap * (B * B) := by
  unfold insertVertOnPrefixModel
  induction W generalizing bl0 bag0 edg0 with
  | nil => exact ⟨hbl, hbag, hedg⟩
  | cons x xs ih =>
    simp only [List.foldl_cons]
    have hx : x < cap := hW x (List.mem_cons_self ..)
    have hBx : (HOf x).verts.card + 1 ≤ B := hB x (List.mem_cons_self ..)
    unfold insertVertBagModel
    split_ifs with hmem
    · exact ih bl0 bag0 edg0 hbl hbag hedg
        (fun y hy => hW y (List.mem_cons_of_mem _ hy))
        (fun y hy => hB y (List.mem_cons_of_mem _ hy))
    · refine ih _ _ _ (by simp [hbl])
        (flatSetRow_length hbag (encodeBagRow_length (le_trans (Finset.card_insert_le _ _) hBx)) hx)
        (flatSetRow_length hedg (encodeClAdj_length B _) hx)
        (fun y hy => hW y (List.mem_cons_of_mem _ hy))
        (fun y hy => hB y (List.mem_cons_of_mem _ hy))

lemma insertVertOnPrefixModel_slot_eq (B u : ℕ) (HOf : ℕ → FinGraph) (W : List ℕ)
    (bl0 bag0 edg0 : List ℕ) (cap : ℕ)
    (hbl : bl0.length = cap) (hbag : bag0.length = cap * B) (hedg : edg0.length = cap * (B * B))
    (hW : ∀ x ∈ W, x < cap) (hnd : W.Nodup)
    (hB : ∀ x ∈ W, (HOf x).verts.card + 1 ≤ B)
    (hinit : ∀ x ∈ W,
      bl0.getD x 0 = (HOf x).verts.card ∧
      flatRow bag0 B x = encodeBagRow B (HOf x).verts ∧
      flatRow edg0 (B * B) x = encodeClAdj B (HOf x)) :
    let res := insertVertOnPrefixModel B u HOf W bl0 bag0 edg0
    (∀ y < cap, y ∉ W →
      res.1.getD y 0 = bl0.getD y 0 ∧
      flatRow res.2.1 B y = flatRow bag0 B y ∧
      flatRow res.2.2 (B * B) y = flatRow edg0 (B * B) y) ∧
    (∀ x ∈ W,
      let H' : FinGraph := ⟨insert u (HOf x).verts, (HOf x).edges⟩
      res.1.getD x 0 = H'.verts.card ∧
      flatRow res.2.1 B x = encodeBagRow B H'.verts ∧
      flatRow res.2.2 (B * B) x = encodeClAdj B H') := by
  unfold insertVertOnPrefixModel
  induction W generalizing bl0 bag0 edg0 with
  | nil =>
    refine ⟨fun y _ _ => ⟨rfl, rfl, rfl⟩, fun x hx => by cases hx⟩
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [List.nodup_cons] at hnd
    have hx : x < cap := hW x (List.mem_cons_self ..)
    have hBx : (HOf x).verts.card + 1 ≤ B := hB x (List.mem_cons_self ..)
    have hxsW : ∀ z ∈ xs, z < cap := fun z hz => hW z (List.mem_cons_of_mem _ hz)
    have hxsB : ∀ z ∈ xs, (HOf z).verts.card + 1 ≤ B := fun z hz => hB z (List.mem_cons_of_mem _ hz)
    wr_set st1 := insertVertBagModel B x u (HOf x) bl0 bag0 edg0
    have hst1_len : st1.1.length = cap ∧ st1.2.1.length = cap * B ∧ st1.2.2.length = cap * (B * B) := by
      dsimp only [st1, insertVertBagModel]; split_ifs
      · exact ⟨hbl, hbag, hedg⟩
      · exact ⟨by simp [hbl],
          flatSetRow_length hbag (encodeBagRow_length (by have := Finset.card_insert_le u (HOf x).verts; wr_omega)) hx,
          flatSetRow_length hedg (encodeClAdj_length B _) hx⟩
    have hst1_ne : ∀ y < cap, y ≠ x →
        st1.1.getD y 0 = bl0.getD y 0 ∧
        flatRow st1.2.1 B y = flatRow bag0 B y ∧
        flatRow st1.2.2 (B * B) y = flatRow edg0 (B * B) y := by
      intro y hy hne
      dsimp only [st1, insertVertBagModel]; split_ifs
      · exact ⟨rfl, rfl, rfl⟩
      · refine ⟨?_, flatRow_flatSetRow_ne hbag (encodeBagRow_length (by have := Finset.card_insert_le u (HOf x).verts; wr_omega)) hx hy hne,
          flatRow_flatSetRow_ne hedg (encodeClAdj_length B _) hx hy hne⟩
        rw [List.getD_eq_getElem _ _ (by simp [hbl]; exact hy), List.getElem_set_ne (Ne.symm hne),
          ← List.getD_eq_getElem _ _ (by wr_omega)]
    have hst1_x :
        let H' : FinGraph := ⟨insert u (HOf x).verts, (HOf x).edges⟩
        st1.1.getD x 0 = H'.verts.card ∧
        flatRow st1.2.1 B x = encodeBagRow B H'.verts ∧
        flatRow st1.2.2 (B * B) x = encodeClAdj B H' := by
      intro H'
      dsimp only [st1, insertVertBagModel]; split_ifs with hm
      · have hHeq : H' = HOf x := by
          cases h : HOf x; simp only [H', h]; congr 1; exact Finset.insert_eq_of_mem (by simpa [h] using hm)
        rw [hHeq]; exact hinit x (List.mem_cons_self ..)
      · refine ⟨?_, flatRow_flatSetRow_self hbag (encodeBagRow_length (by have := Finset.card_insert_le u (HOf x).verts; wr_omega)) hx,
          flatRow_flatSetRow_self hedg (encodeClAdj_length B _) hx⟩
        rw [List.getD_eq_getElem _ _ (by simp [hbl]; exact hx), List.getElem_set_self]
    have hinit_xs : ∀ z ∈ xs,
        st1.1.getD z 0 = (HOf z).verts.card ∧
        flatRow st1.2.1 B z = encodeBagRow B (HOf z).verts ∧
        flatRow st1.2.2 (B * B) z = encodeClAdj B (HOf z) := fun z hz => by
      have hne : z ≠ x := fun heq => hnd.1 (heq ▸ hz)
      have h1 := hst1_ne z (hxsW z hz) hne
      rw [h1.1, h1.2.1, h1.2.2]
      exact hinit z (List.mem_cons_of_mem _ hz)
    have hres := ih st1.1 st1.2.1 st1.2.2 hst1_len.1 hst1_len.2.1 hst1_len.2.2 hxsW hnd.2 hxsB hinit_xs
    refine ⟨fun y hy hynot => ?_, fun z hz => ?_⟩
    · have hne : y ≠ x := fun heq => hynot (heq ▸ List.mem_cons_self ..)
      have hnotxs : y ∉ xs := fun h => hynot (List.mem_cons_of_mem _ h)
      have h1 := hres.1 y hy hnotxs
      have h2 := hst1_ne y hy hne
      exact ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩
    · rcases List.mem_cons.mp hz with hzx | hzs
      · subst hzx
        have h1 := hres.1 z hx hnd.1
        exact ⟨h1.1.trans hst1_x.1, h1.2.1.trans hst1_x.2.1, h1.2.2.trans hst1_x.2.2⟩
      · exact hres.2 z hzs

structure StInsPrefixIn where
  n : ℕ
  cap : ℕ
  B : ℕ
  root : ℕ
  u : ℕ
  W : List ℕ
  HOf : ℕ → FinGraph
  blList : List ℕ
  bagFlat : List ℕ
  edgesFlat : List ℕ
  topList : List ℕ

def stInsertVertOnPrefixSpec (ws : ℕ) : Spec StInsPrefixIn where
  pre := fun d args =>
    ⨆ (pBagLen : ℕ) (pBag : ℕ) (pEdges : ℕ) (pTop : ℕ) (pW : ℕ) (pTmpBag : ℕ) (pTmpMat : ℕ),
      ⌜args = [pBagLen, pBag, pEdges, pTop, d.B, d.root, d.u, pW, d.W.length, pTmpBag, pTmpMat] ∧
        1 ≤ d.B ∧ d.u < d.n ∧ d.root < d.cap ∧
        d.topList.length = d.n ∧ d.blList.length = d.cap ∧
        d.bagFlat.length = d.cap * d.B ∧ d.edgesFlat.length = d.cap * (d.B * d.B) ∧
        d.W.Nodup ∧ (∀ x ∈ d.W, x < d.cap) ∧
        (∀ x ∈ d.W, (d.HOf x).IsCanonical ∧ (d.HOf x).verts.card + 1 ≤ d.B ∧
          d.blList.getD x 0 = (d.HOf x).verts.card ∧
          flatRow d.bagFlat d.B x = encodeBagRow d.B (d.HOf x).verts ∧
          flatRow d.edgesFlat (d.B * d.B) x = encodeClAdj d.B (d.HOf x)) ∧
        d.cap * (d.B * d.B) + d.B * d.B + d.n + d.W.length + 64 < 2 ^ ws⌝ *
      Assn.list pBagLen d.blList * Assn.list pBag d.bagFlat * Assn.list pEdges d.edgesFlat *
      Assn.list pTop d.topList * Assn.list pW d.W *
      Assn.block pTmpBag d.B * Assn.block pTmpMat (d.B * d.B)
  post := fun d args r =>
    ⨆ (pBagLen : ℕ) (pBag : ℕ) (pEdges : ℕ) (pTop : ℕ) (pW : ℕ) (pTmpBag : ℕ) (pTmpMat : ℕ),
      let res := insertVertOnPrefixModel d.B d.u d.HOf d.W d.blList d.bagFlat d.edgesFlat
      ⌜args = [pBagLen, pBag, pEdges, pTop, d.B, d.root, d.u, pW, d.W.length, pTmpBag, pTmpMat] ∧ r = 0⌝ *
      Assn.list pBagLen res.1 * Assn.list pBag res.2.1 * Assn.list pEdges res.2.2 *
      Assn.list pTop (d.topList.set d.u d.root) * Assn.list pW d.W *
      Assn.block pTmpBag d.B * Assn.block pTmpMat (d.B * d.B)

theorem stInsertVertOnPrefix_meets {ws : ℕ} {prog : Program} {f insBagP : ℕ} {Kins : ℕ}
    (hf : prog.procs[f]? = some (stInsertVertOnPrefix insBagP))
    (hins : Meets ws prog insBagP ((stInsertVertBagSpec ws).withCost fun d _ =>
      Kins * (d.B * d.B + 1))) :
    Meets ws prog f ((stInsertVertOnPrefixSpec ws).withCost fun d _ =>
      d.W.length * (Kins * (d.B * d.B + 1) + 40) + 40) := by
  sep_enter d with hB1 hu hroot htop_l hbl_l hbag_l hedg_l hW_nd hW_lt hW_ok hws
  sep_words
  have hpW_end : 0 < d.W.length → pW + d.W.length ≤ 2 ^ ws := fun h => by
    have := hwords_5 (List.ne_nil_of_length_pos h); wr_omega
  have hpTop_end : pTop + d.n ≤ 2 ^ ws := by
    have := hwords_4 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  wr_set stepC := Kins * (d.B * d.B + 1) + 40 with hsc_def
  sep_step -- i := 0
  sep_while (fun st : ℕ × ℕ × ℕ =>
    let k := st.1
    let cur := insertVertOnPrefixModel d.B d.u d.HOf (d.W.take k) d.blList d.bagFlat d.edgesFlat
    (⟨[pBagLen, pBag, pEdges, pTop, d.B, d.root, d.u, pW, d.W.length, pTmpBag, pTmpMat, k, st.2.1, st.2.2],
      k ≤ d.W.length,
      (d.W.length - k) * stepC + 16,
      [Assn.list pBagLen cur.1, Assn.list pBag cur.2.1, Assn.list pEdges cur.2.2,
       Assn.list pTop d.topList, Assn.list pW d.W,
       Assn.block pTmpBag d.B, Assn.block pTmpMat (d.B * d.B)]⟩ : SInv))
    (fun st => d.W.length - st.1)
    from (0, 0, 0) with st
  · rcases st with ⟨k, _, _⟩
    dsimp only at hinv hcond ⊢
    have hk_lt : k < d.W.length := by wr_omega
    have hWk_sub : ∀ z ∈ d.W.take k, z ∈ d.W := fun z hz => List.mem_of_mem_take hz
    have hWk_nd : (d.W.take k).Nodup := hW_nd.sublist (List.take_sublist k d.W)
    have hcur_len := insertVertOnPrefixModel_lengths d.B d.u d.HOf (d.W.take k)
      d.blList d.bagFlat d.edgesFlat d.cap hbl_l hbag_l hedg_l
      (fun z hz => hW_lt z (hWk_sub z hz)) (fun z hz => (hW_ok z (hWk_sub z hz)).2.1)
    have hcur_slots := insertVertOnPrefixModel_slot_eq d.B d.u d.HOf (d.W.take k)
      d.blList d.bagFlat d.edgesFlat d.cap hbl_l hbag_l hedg_l
      (fun z hz => hW_lt z (hWk_sub z hz)) hWk_nd (fun z hz => (hW_ok z (hWk_sub z hz)).2.1)
      (fun z hz => let h := hW_ok z (hWk_sub z hz); ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩)
    wr_set x := d.W[k]'hk_lt
    have hx_mem : x ∈ d.W := List.getElem_mem hk_lt
    have hx_not_take : x ∉ d.W.take k := by
      intro hmem
      obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem
      rw [List.getElem_take] at hget
      have hjk : j < k := by rw [List.length_take] at hj; wr_omega
      have hjk_eq : j = k := Fin.mk.inj ((List.nodup_iff_injective_getElem.mp hW_nd)
        (a₁ := ⟨j, by wr_omega⟩) (a₂ := ⟨k, hk_lt⟩) hget)
      wr_omega
    have hx_slots := hcur_slots.1 x (hW_lt x hx_mem) hx_not_take
    have hx_lt : x < d.cap := hW_lt x hx_mem
    have hx_ok := hW_ok x hx_mem
    have hx_can : (d.HOf x).IsCanonical := hx_ok.1
    have hpW_k : pW + k < 2 ^ ws := by have := hpW_end (by wr_omega); wr_omega
    sep_step; subst x_1 -- x := mem[pW + i]
    wr_set cur := insertVertOnPrefixModel d.B d.u d.HOf (d.W.take k) d.blList d.bagFlat d.edgesFlat
    sep_step from (⟨d.cap, d.B, x, d.u, d.HOf x, cur.1, cur.2.1, cur.2.2⟩ : StInsVertBagIn)
    have htake_nxt : d.W.take (k + 1) = d.W.take k ++ [x] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hk_lt, Option.toList_some]
    have hnxt : insertVertOnPrefixModel d.B d.u d.HOf (d.W.take (k + 1)) d.blList d.bagFlat d.edgesFlat =
        insertVertBagModel d.B x d.u (d.HOf x) cur.1 cur.2.1 cur.2.2 := by
      unfold insertVertOnPrefixModel; rw [htake_nxt, List.foldl_append, List.foldl_cons, List.foldl_nil]; rfl
    sep_apply (show Assn.list pBagLen (insertVertBagModel d.B x d.u (d.HOf x) cur.1 cur.2.1 cur.2.2).1 *
        Assn.list pBag (insertVertBagModel d.B x d.u (d.HOf x) cur.1 cur.2.1 cur.2.2).2.1 *
        Assn.list pEdges (insertVertBagModel d.B x d.u (d.HOf x) cur.1 cur.2.1 cur.2.2).2.2 =
      Assn.list pBagLen (insertVertOnPrefixModel d.B d.u d.HOf (d.W.take (k + 1)) d.blList d.bagFlat d.edgesFlat).1 *
        Assn.list pBag (insertVertOnPrefixModel d.B d.u d.HOf (d.W.take (k + 1)) d.blList d.bagFlat d.edgesFlat).2.1 *
        Assn.list pEdges (insertVertOnPrefixModel d.B d.u d.HOf (d.W.take (k + 1)) d.blList d.bagFlat d.edgesFlat).2.2 from by
      rw [hnxt])
    have hrem : (d.W.length - k) * stepC = (d.W.length - (k + 1)) * stepC + stepC := by
      have : d.W.length - k = (d.W.length - (k + 1)) + 1 := by wr_omega
      rw [this, Nat.add_mul, Nat.one_mul]
    have hremZ : (((d.W.length : ℤ) - (k : ℤ)) * (stepC : ℤ)) =
        (((d.W.length : ℤ) - ((k + 1 : ℕ) : ℤ)) * (stepC : ℤ)) + (stepC : ℤ) := by
      push_cast; ring
    sep_step -- i := i + 1
  · rcases st with ⟨k, _, _⟩
    dsimp only at hinv hcond ⊢
    have hk_eq : k = d.W.length := by wr_omega
    subst k
    have hpTop_u : pTop + d.u < 2 ^ ws := by wr_omega
    sep_step -- mem[pTop + u] := root
    sep_apply (show Assn.list pBagLen (insertVertOnPrefixModel d.B d.u d.HOf (d.W.take d.W.length) d.blList d.bagFlat d.edgesFlat).1 *
        Assn.list pBag (insertVertOnPrefixModel d.B d.u d.HOf (d.W.take d.W.length) d.blList d.bagFlat d.edgesFlat).2.1 *
        Assn.list pEdges (insertVertOnPrefixModel d.B d.u d.HOf (d.W.take d.W.length) d.blList d.bagFlat d.edgesFlat).2.2 =
      Assn.list pBagLen (insertVertOnPrefixModel d.B d.u d.HOf d.W d.blList d.bagFlat d.edgesFlat).1 *
        Assn.list pBag (insertVertOnPrefixModel d.B d.u d.HOf d.W d.blList d.bagFlat d.edgesFlat).2.1 *
        Assn.list pEdges (insertVertOnPrefixModel d.B d.u d.HOf d.W d.blList d.bagFlat d.edgesFlat).2.2 from by simp)
    sep_step -- return 0


end StrengthenDriver

end MinorDecomp.Dyn
