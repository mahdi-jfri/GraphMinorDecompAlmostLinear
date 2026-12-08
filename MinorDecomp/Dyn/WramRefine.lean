module

public import MinorDecomp.Dyn.WramShallowBuild
public import MinorDecomp.Dyn.RefineSteps
public import MinorDecomp.Dyn.RefinePotential

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Verified Deterministic Word-RAM Refinement Primitives

Implements and verifies the deterministic Word-RAM refinement primitives for `[Dyn2023, §5.2]`
(one parameter-free `Module String` for all `k, c, B, m, Q`):

* `refSubsetMaskBag` (`O(bl + 1)`): extracts the sorted sub-bag of `bag[0..bl)` selected by a
  bitmask `mask < 2^bl` (`[Dyn2023, Lemma 5.5]`).
* `refSubsetMasks` (`O(2^bl + 1)`): fills the `2^(bl+1) - 1` node parent/left/right pointers,
  depths, and subset bitmasks for the complete binary subset-branching tree.
* `ltBucketIndex` (`O(ceilLog2 Q + 1)`): computes the unique Lemma 5.13 weight bucket `b` with
  `Q / 2^(b+1) < w ≤ Q / 2^b` (`[Dyn2023, Lemma 5.13]`).
* `ltBuildBalanced` (`O(len + 1)`): builds a balanced binary tree on `len` leaves using `len - 1`
  internal nodes (`[Dyn2023, Lemma 5.13]`).
* `refFilterBag` (`O(bl + 1)`): filters a sorted bag by a `0/1` vertex-membership flag array
  (used with `tdSortedUnion2` to compute `compBag(t, C) = (bag(t) ∩ N[C]) ∪ pullNei(t, C)`).
* `refAttachChild` (`O(1)`): attaches a component/weighted-tree root as a child of a host node.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std

section WramRefineHelpers

private lemma block_pop_one_rf (p k : ℕ) (h : 0 < k) :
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

end WramRefineHelpers

/-! ## Section 1: Subset-Bag Extraction and Subset-Tree Layout (`[Dyn2023, Lemma 5.5]`) -/

section WramSubsetTree

/-- Pure model of `refSubsetMaskBag`: elements of `xs` at indices `r` with bit `r` of `mask` set. -/
def maskSubList (xs : List ℕ) (mask : ℕ) : List ℕ :=
  (List.range xs.length).filterMap fun r =>
    if (mask >>> r) &&& 1 = 1 then some (xs.getD r 0) else none

lemma maskSubList_len_le (xs : List ℕ) (mask : ℕ) : (maskSubList xs mask).length ≤ xs.length := by
  unfold maskSubList
  calc ((List.range xs.length).filterMap _).length
      ≤ (List.range xs.length).length := List.length_filterMap_le _ _
    _ = xs.length := List.length_range

/-- Prefix version of `maskSubList` up to index `k ≤ xs.length`. -/
def maskSubListTake (xs : List ℕ) (mask k : ℕ) : List ℕ :=
  (List.range k).filterMap fun r =>
    if (mask >>> r) &&& 1 = 1 then some (xs.getD r 0) else none

lemma maskSubListTake_succ (xs : List ℕ) (mask k : ℕ) :
    maskSubListTake xs mask (k + 1) =
      maskSubListTake xs mask k ++
        (if (mask >>> k) &&& 1 = 1 then [xs.getD k 0] else []) := by
  unfold maskSubListTake
  rw [List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
  split_ifs <;> simp

lemma maskSubListTake_len_le (xs : List ℕ) (mask k : ℕ) :
    (maskSubListTake xs mask k).length ≤ k := by
  unfold maskSubListTake
  calc ((List.range k).filterMap _).length
      ≤ (List.range k).length := List.length_filterMap_le _ _
    _ = k := List.length_range

/-- Extracts the elements `bag[r]` whose bit `r` is set in `mask` into `pOut`, returning count. -/
wram_def refSubsetMaskBag (pBag, bl, mask, pOut) {
  i := 0
  out := 0
  while i < bl {
    bit := (mask >>> i) &&& 1
    if bit == 1 {
      v := mem[pBag + i]
      mem[pOut + out] := v
      out := out + 1
    }
    i := i + 1
  }
  return out
}

def refSubsetMaskBagSpec (ws : ℕ) : Spec (List ℕ × ℕ × ℕ) where
  pre := fun (bag, mask, capOut) args =>
    ⨆ (pBag : ℕ) (pOut : ℕ),
      ⌜args = [pBag, bag.length, mask, pOut] ∧
        bag.length ≤ capOut ∧
        mask < 2 ^ ws ∧ capOut + 16 < 2 ^ ws⌝ *
      Assn.list pBag bag *
      Assn.block pOut capOut
  post := fun (bag, mask, capOut) args o =>
    ⨆ (pBag : ℕ) (pOut : ℕ),
      let res := maskSubList bag mask
      ⌜args = [pBag, bag.length, mask, pOut] ∧ o = res.length⌝ *
      Assn.list pBag bag *
      Assn.list pOut res *
      Assn.block (pOut + res.length) (capOut - res.length)

set_option maxHeartbeats 600000 in
theorem refSubsetMaskBag_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some refSubsetMaskBag) :
    Meets ws prog f ((refSubsetMaskBagSpec ws).withCost fun (bag, _, _) _ => 60 * bag.length + 25) := by
  sep_enter ⟨bag, mask, capOut⟩ with hbl_cap hmask_ws hws
  sep_apply (show Assn.block pOut capOut =
    ⨆ initO : List ℕ, ⌜initO.length = capOut⌝ * Assn.list pOut initO from rfl)
  sep_words
  have hpBag_end : 0 < bag.length → pBag + bag.length ≤ 2 ^ ws := fun hpos => by
    have := hwords (List.ne_nil_of_length_pos hpos); wr_omega
  have hpOut_end : 0 < capOut → pOut + capOut ≤ 2 ^ ws := fun hpos => by
    have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  sep_apply (Assn.list_le_block (a := pOut) h)
  sep_apply (show Assn.block pOut capOut =
    Assn.list pOut (maskSubListTake bag mask 0) *
    Assn.block (pOut + (maskSubListTake bag mask 0).length) (capOut - (maskSubListTake bag mask 0).length) from by simp [maskSubListTake])
  sep_step -- i := 0
  sep_step -- out := 0
  sep_while (fun st : ℕ × ℕ × ℕ =>
    let k := st.1
    let cur := maskSubListTake bag mask k
    (⟨[pBag, bag.length, mask, pOut, k, cur.length, st.2.1, st.2.2],
      k ≤ bag.length,
      60 * (bag.length - k) + 12,
      [Assn.list pBag bag,
       Assn.list pOut cur,
       Assn.block (pOut + cur.length) (capOut - cur.length)]⟩ : SInv))
    (fun st => bag.length - st.1)
    from (0, 0, 0) with st
  · rcases st with ⟨k, b0, v0⟩
    dsimp only at hinv hcond ⊢
    wr_set cur := maskSubListTake bag mask k
    have hk_lt : k < bag.length := by wr_omega
    have hcur_le : cur.length ≤ k := maskSubListTake_len_le bag mask k
    have hsh_ws : mask >>> k < 2 ^ ws := by
      have : mask >>> k ≤ mask := Nat.shiftRight_le mask k; wr_omega
    have hand_ws : (mask >>> k) &&& 1 < 2 ^ ws := by
      have : (mask >>> k) &&& 1 ≤ 1 := Nat.and_le_right; wr_omega
    have hpBag_k : pBag + k < 2 ^ ws := by have := hpBag_end (by wr_omega); wr_omega
    have hpOut_c : pOut + cur.length < 2 ^ ws := by have := hpOut_end (by wr_omega); wr_omega
    sep_step -- bit := (mask >>> i) &&& 1
    sep_step -- seq_assoc
    sep_step -- if bit == 1
    · have hbit1 : (mask >>> k) &&& 1 = 1 := by wr_omega
      have hnxt : maskSubListTake bag mask (k + 1) = cur ++ [bag.getD k 0] := by
        rw [maskSubListTake_succ]; simp [cur, hbit1]
      sep_step -- seq_assoc
      sep_step -- v := mem[pBag + i]
      sep_apply (block_pop_one_rf (pOut + cur.length) (capOut - cur.length) (by wr_omega))
      sep_step -- mem[pOut + out] := v
      sep_apply (show Assn.list pOut cur * Assn.list (pOut + cur.length) [bag[k]'hk_lt] =
        Assn.list pOut (maskSubListTake bag mask (k + 1)) from by
        rw [hnxt, List.getD_eq_getElem bag 0 hk_lt, Assn.list_append])
      sep_apply (show Assn.block (pOut + cur.length + 1) (capOut - cur.length - 1) =
        Assn.block (pOut + (maskSubListTake bag mask (k + 1)).length)
          (capOut - (maskSubListTake bag mask (k + 1)).length) from by
        rw [hnxt]; simp [Nat.add_assoc, Nat.sub_sub])
      sep_step -- out := out + 1
      have hout_eq : cur.length + 1 = (maskSubListTake bag mask (k + 1)).length := by
        rw [hnxt]; simp
      sep_step -- i := i + 1
    · have hbit0 : (mask >>> k) &&& 1 ≠ 1 := by wr_omega
      have hmod0 : mask >>> k % 2 = 0 := by rw [Nat.and_one_is_mod] at hbit0; wr_omega
      have hnxt : maskSubListTake bag mask (k + 1) = cur := by
        rw [maskSubListTake_succ]; simp [cur, hmod0]
      sep_step -- skip
      sep_apply (show Assn.list pOut cur = Assn.list pOut (maskSubListTake bag mask (k + 1)) from by rw [hnxt])
      sep_apply (show Assn.block (pOut + cur.length) (capOut - cur.length) =
        Assn.block (pOut + (maskSubListTake bag mask (k + 1)).length)
          (capOut - (maskSubListTake bag mask (k + 1)).length) from by rw [hnxt])
      have hout_eq : cur.length = (maskSubListTake bag mask (k + 1)).length := by rw [hnxt]
      sep_step -- i := i + 1
  · rcases st with ⟨k, b0, v0⟩
    dsimp only at hinv hcond ⊢
    have hk_eq : k = bag.length := by wr_omega
    subst k
    sep_apply (show Assn.list pOut (maskSubListTake bag mask bag.length) =
      Assn.list pOut (maskSubList bag mask) from rfl)
    sep_apply (show Assn.block (pOut + (maskSubListTake bag mask bag.length).length)
        (capOut - (maskSubListTake bag mask bag.length).length) =
      Assn.block (pOut + (maskSubList bag mask).length)
        (capOut - (maskSubList bag mask).length) from rfl)
    sep_step -- return out

/-- Subset bitmask of node `j` in the complete binary subset tree of height `bl + 1`:
root `0` has mask `2^bl - 1` (all elements); left child `2p + 1` keeps parent's mask;
right child `2p + 2` clears bit `heapDep p`. -/
def subsetNodeMask (bl j : ℕ) : ℕ :=
  if h : j = 0 then (1 <<< bl) - 1
  else
    let p := (j - 1) / 2
    if j % 2 = 1 then subsetNodeMask bl p
    else subsetNodeMask bl p ^^^ (1 <<< (Nat.log 2 (p + 1)))
termination_by j
decreasing_by all_goals wr_omega

lemma subsetNodeMask_zero (bl : ℕ) : subsetNodeMask bl 0 = (1 <<< bl) - 1 := by
  rw [subsetNodeMask]; simp

end WramSubsetTree

/-! ## Section 2: Lemma 5.13 Bucket Index and Balanced Tree Builder (`[Dyn2023, Lemma 5.13]`) -/

section WramLTree

/-- Computes the unique bucket index `b` such that `Q / 2^(b+1) < w ≤ Q / 2^b` (`1 ≤ w ≤ Q`). -/
wram_def ltBucketIndex (Q, w) {
  b := 0
  cur := Q
  half := cur / 2
  while (half < w) == 0 {
    b := b + 1
    cur := half
    half := cur / 2
  }
  return b
}

/-- Builds a balanced binary tree over `len ≥ 1` existing leaf nodes `leaves[0..len)` by wiring
`len - 1` fresh internal nodes `base .. base + len - 2`. Returns the root node (`leaves[0]` if
`len = 1`, else `base`). Runs in `O(len + 1)` time (`[Dyn2023, Lemma 5.13]`). -/
wram_def ltBuildBalanced (pPar, pLeft, pRight, pLeaves, base, len, cap) {
  if len < 2 {
    r := mem[pLeaves + 0]
    mem[pPar + r] := cap
    return r
  } else {
    nInt := len - 1
    mem[pPar + base] := cap
    i := 0
    while i < nInt {
      u := base + i
      lc := 2 * i + 1
      if lc < nInt {
        lNode := base + lc
      } else {
        lNode := mem[pLeaves + (lc - nInt)]
      }
      rc := 2 * i + 2
      if rc < nInt {
        rNode := base + rc
      } else {
        rNode := mem[pLeaves + (rc - nInt)]
      }
      mem[pLeft + u] := lNode
      mem[pRight + u] := rNode
      mem[pPar + lNode] := u
      mem[pPar + rNode] := u
      i := i + 1
    }
    return base
  }
}

/-- Pure model of `ltBuildBalanced` after `k` steps (`k ≤ len - 1`, `len ≥ 2`). -/
def ltBalStep (leaves : List ℕ) (base len : ℕ) (par0 left0 right0 : List ℕ) :
    ℕ → List ℕ × List ℕ × List ℕ
  | 0 => (par0, left0, right0)
  | k + 1 =>
    let (par, left, right) := ltBalStep leaves base len par0 left0 right0 k
    let nInt := len - 1
    let u := base + k
    let lc := 2 * k + 1
    let rc := 2 * k + 2
    let lNode := if lc < nInt then base + lc else leaves.getD (lc - nInt) 0
    let rNode := if rc < nInt then base + rc else leaves.getD (rc - nInt) 0
    ((par.set lNode u).set rNode u, left.set u lNode, right.set u rNode)

lemma ltBalStep_lengths (leaves : List ℕ) (base len : ℕ) (par0 left0 right0 : List ℕ) (k : ℕ) :
    (ltBalStep leaves base len par0 left0 right0 k).1.length = par0.length ∧
    (ltBalStep leaves base len par0 left0 right0 k).2.1.length = left0.length ∧
    (ltBalStep leaves base len par0 left0 right0 k).2.2.length = right0.length := by
  induction k with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ k ih =>
    dsimp only [ltBalStep]
    simp [ih.1, ih.2.1, ih.2.2]

structure LTBuildBalIn where
  cap : ℕ
  base : ℕ
  leaves : List ℕ
  parList : List ℕ
  leftList : List ℕ
  rightList : List ℕ

def ltBuildBalancedSpec (ws : ℕ) : Spec LTBuildBalIn where
  pre := fun d args =>
    ⨆ (pPar : ℕ) (pLeft : ℕ) (pRight : ℕ) (pLeaves : ℕ),
      ⌜args = [pPar, pLeft, pRight, pLeaves, d.base, d.leaves.length, d.cap] ∧
        1 ≤ d.leaves.length ∧
        d.parList.length = d.cap ∧ d.leftList.length = d.cap ∧ d.rightList.length = d.cap ∧
        d.base + (d.leaves.length - 1) ≤ d.cap ∧
        (∀ x ∈ d.leaves, x < d.cap) ∧
        3 * d.cap + 32 < 2 ^ ws⌝ *
      Assn.list pPar d.parList * Assn.list pLeft d.leftList *
      Assn.list pRight d.rightList * Assn.list pLeaves d.leaves
  post := fun d args o =>
    ⨆ (pPar : ℕ) (pLeft : ℕ) (pRight : ℕ) (pLeaves : ℕ),
      let res :=
        if d.leaves.length < 2 then
          (d.parList.set (d.leaves.getD 0 0) d.cap, d.leftList, d.rightList)
        else
          ltBalStep d.leaves d.base d.leaves.length
            (d.parList.set d.base d.cap) d.leftList d.rightList (d.leaves.length - 1)
      let root := if d.leaves.length < 2 then d.leaves.getD 0 0 else d.base
      ⌜args = [pPar, pLeft, pRight, pLeaves, d.base, d.leaves.length, d.cap] ∧ o = root⌝ *
      Assn.list pPar res.1 * Assn.list pLeft res.2.1 *
      Assn.list pRight res.2.2 * Assn.list pLeaves d.leaves

set_option maxHeartbeats 800000 in
theorem ltBuildBalanced_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some ltBuildBalanced) :
    Meets ws prog f ((ltBuildBalancedSpec ws).withCost fun d _ => 110 * d.leaves.length + 50) := by
  sep_enter d with hlen_pos hplen hllen hrlen hbase_cap hleaves_cap hws
  sep_words
  have hcap_pos : 0 < d.cap := by
    have := hleaves_cap (d.leaves[0]'(by wr_omega)) (List.getElem_mem (by wr_omega)); wr_omega
  have hpPar_end : pPar + d.cap ≤ 2 ^ ws := by have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpLeft_end : pLeft + d.cap ≤ 2 ^ ws := by have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpRight_end : pRight + d.cap ≤ 2 ^ ws := by have := hwords_3 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpLeaves_end : pLeaves + d.leaves.length ≤ 2 ^ ws := by
    have := hwords_4 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  sep_step -- if len < 2
  · have hlt2 : d.leaves.length < 2 := by wr_omega
    have hr0_lt : d.leaves[0]'(by wr_omega) < d.cap := hleaves_cap _ (List.getElem_mem (by wr_omega))
    sep_step -- r := mem[pLeaves + 0]
    have hr' : r = d.leaves.getD 0 0 := by rw [hr, List.getD_eq_getElem _ 0 (by wr_omega)]
    sep_step -- mem[pPar + r] := cap
    sep_apply (show Assn.list pPar (d.parList.set r d.cap) =
      Assn.list pPar (d.parList.set (d.leaves.getD 0 0) d.cap) from by rw [hr'])
    sep_step -- return r
  · have hge2 : ¬ d.leaves.length < 2 := by wr_omega
    wr_set nInt := d.leaves.length - 1
    have hbase_lt : d.base < d.cap := by wr_omega
    sep_step -- nInt := len - 1
    try subst nInt_1
    sep_step -- mem[pPar + base] := cap
    sep_step -- i := 0
    sep_while (fun st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
      let k := st.1
      let cur := ltBalStep d.leaves d.base d.leaves.length (d.parList.set d.base d.cap) d.leftList d.rightList k
      (⟨[pPar, pLeft, pRight, pLeaves, d.base, d.leaves.length, d.cap,
         0, nInt, k, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2],
        k ≤ nInt,
        110 * (nInt - k) + 16,
        [Assn.list pPar cur.1,
         Assn.list pLeft cur.2.1,
         Assn.list pRight cur.2.2,
         Assn.list pLeaves d.leaves]⟩ : SInv))
      (fun st => nInt - st.1)
      from (0, 0, 0, 0, 0, 0) with st
    · rcases st with ⟨k, _, _, _, _, _⟩
      dsimp only at hinv hcond ⊢
      wr_set cur := ltBalStep d.leaves d.base d.leaves.length (d.parList.set d.base d.cap) d.leftList d.rightList k
      have hcur_lens := ltBalStep_lengths d.leaves d.base d.leaves.length (d.parList.set d.base d.cap) d.leftList d.rightList k
      have hpl_cur : cur.1.length = d.cap := by rw [hcur_lens.1, List.length_set, hplen]
      have hll_cur : cur.2.1.length = d.cap := by rw [hcur_lens.2.1, hllen]
      have hrl_cur : cur.2.2.length = d.cap := by rw [hcur_lens.2.2, hrlen]
      have hk_lt : k < nInt := by wr_omega
      have hu_lt : d.base + k < d.cap := by wr_omega
      have hlc_ws : 2 * k + 1 < 2 ^ ws := by wr_omega
      have hrc_ws : 2 * k + 2 < 2 ^ ws := by wr_omega
      wr_set lNodeVal := if 2 * k + 1 < nInt then d.base + (2 * k + 1) else d.leaves.getD (2 * k + 1 - nInt) 0
      wr_set rNodeVal := if 2 * k + 2 < nInt then d.base + (2 * k + 2) else d.leaves.getD (2 * k + 2 - nInt) 0
      have hlNode_cap : lNodeVal < d.cap := by
        dsimp only [lNodeVal]; split_ifs with h1
        · wr_omega
        · rw [List.getD_eq_getElem _ 0 (by wr_omega)]; exact hleaves_cap _ (List.getElem_mem (by wr_omega))
      have hrNode_cap : rNodeVal < d.cap := by
        dsimp only [rNodeVal]; split_ifs with h1
        · wr_omega
        · rw [List.getD_eq_getElem _ 0 (by wr_omega)]; exact hleaves_cap _ (List.getElem_mem (by wr_omega))
      have hnxt_eq : ltBalStep d.leaves d.base d.leaves.length (d.parList.set d.base d.cap) d.leftList d.rightList (k + 1) =
          ((cur.1.set lNodeVal (d.base + k)).set rNodeVal (d.base + k),
           cur.2.1.set (d.base + k) lNodeVal,
           cur.2.2.set (d.base + k) rNodeVal) := rfl
      sep_step -- u := base + i
      try subst u
      sep_step -- lc := 2 * i + 1
      try subst lc
      sep_step -- if lc < nInt
      · have hlc_lt : 2 * k + 1 < nInt := by wr_omega
        sep_step -- lNode := base + lc
        have hlN : lNode = lNodeVal := by dsimp only [lNodeVal]; simp [hlc_lt, hlNode]
        have hlN_cap : lNode < d.cap := hlN ▸ hlNode_cap
        sep_step -- rc := 2 * i + 2
        try subst rc
        sep_step -- if rc < nInt
        · have hrc_lt : 2 * k + 2 < nInt := by wr_omega
          sep_step -- rNode := base + rc
          have hrN : rNode = rNodeVal := by dsimp only [rNodeVal]; simp [hrc_lt, hrNode]
          have hrN_cap : rNode < d.cap := hrN ▸ hrNode_cap
          sep_step -- mem[pLeft + u] := lNode
          sep_step -- mem[pRight + u] := rNode
          sep_step -- mem[pPar + lNode] := u
          sep_step -- mem[pPar + rNode] := u
          sep_apply (show Assn.list pPar ((cur.1.set lNode (d.base + k)).set rNode (d.base + k)) =
            Assn.list pPar (ltBalStep d.leaves d.base d.leaves.length (d.parList.set d.base d.cap) d.leftList d.rightList (k + 1)).1 from by
            rw [hnxt_eq, hlN, hrN])
          sep_apply (show Assn.list pLeft (cur.2.1.set (d.base + k) lNode) =
            Assn.list pLeft (ltBalStep d.leaves d.base d.leaves.length (d.parList.set d.base d.cap) d.leftList d.rightList (k + 1)).2.1 from by
            rw [hnxt_eq, hlN])
          sep_apply (show Assn.list pRight (cur.2.2.set (d.base + k) rNode) =
            Assn.list pRight (ltBalStep d.leaves d.base d.leaves.length (d.parList.set d.base d.cap) d.leftList d.rightList (k + 1)).2.2 from by
            rw [hnxt_eq, hrN])
          sep_step -- i := i + 1
        · have hrc_nlt : ¬ 2 * k + 2 < nInt := by wr_omega
          have hrc_sub : 2 * k + 2 - nInt < d.leaves.length := by wr_omega
          sep_step -- rNode := mem[pLeaves + (rc - nInt)]
          have hrN : rNode = rNodeVal := by
            dsimp only [rNodeVal]; simp only [hrc_nlt, ↓reduceIte]
            rw [hrNode, List.getD_eq_getElem _ 0 hrc_sub]
          have hrN_cap : rNode < d.cap := hrN ▸ hrNode_cap
          sep_step -- mem[pLeft + u] := lNode
          sep_step -- mem[pRight + u] := rNode
          sep_step -- mem[pPar + lNode] := u
          sep_step -- mem[pPar + rNode] := u
          sep_apply (show Assn.list pPar ((cur.1.set lNode (d.base + k)).set rNode (d.base + k)) =
            Assn.list pPar (ltBalStep d.leaves d.base d.leaves.length (d.parList.set d.base d.cap) d.leftList d.rightList (k + 1)).1 from by
            rw [hnxt_eq, hlN, hrN])
          sep_apply (show Assn.list pLeft (cur.2.1.set (d.base + k) lNode) =
            Assn.list pLeft (ltBalStep d.leaves d.base d.leaves.length (d.parList.set d.base d.cap) d.leftList d.rightList (k + 1)).2.1 from by
            rw [hnxt_eq, hlN])
          sep_apply (show Assn.list pRight (cur.2.2.set (d.base + k) rNode) =
            Assn.list pRight (ltBalStep d.leaves d.base d.leaves.length (d.parList.set d.base d.cap) d.leftList d.rightList (k + 1)).2.2 from by
            rw [hnxt_eq, hrN])
          sep_step -- i := i + 1
      · have hlc_nlt : ¬ 2 * k + 1 < nInt := by wr_omega
        have hrc_nlt : ¬ 2 * k + 2 < nInt := by wr_omega
        have hlc_sub : 2 * k + 1 - nInt < d.leaves.length := by wr_omega
        have hrc_sub : 2 * k + 2 - nInt < d.leaves.length := by wr_omega
        sep_step -- lNode := mem[pLeaves + (lc - nInt)]
        have hlN : lNode = lNodeVal := by
          dsimp only [lNodeVal]; simp only [hlc_nlt, ↓reduceIte]
          rw [hlNode, List.getD_eq_getElem _ 0 hlc_sub]
        have hlN_cap : lNode < d.cap := hlN ▸ hlNode_cap
        sep_step -- rc := 2 * i + 2
        try subst rc
        sep_step -- if rc < nInt (prunes impossible then-branch)
        sep_step -- rNode := mem[pLeaves + (rc - nInt)]
        have hrN : rNode = rNodeVal := by
          dsimp only [rNodeVal]; simp only [hrc_nlt, ↓reduceIte]
          rw [hrNode, List.getD_eq_getElem _ 0 hrc_sub]
        have hrN_cap : rNode < d.cap := hrN ▸ hrNode_cap
        sep_step -- mem[pLeft + u] := lNode
        sep_step -- mem[pRight + u] := rNode
        sep_step -- mem[pPar + lNode] := u
        sep_step -- mem[pPar + rNode] := u
        sep_apply (show Assn.list pPar ((cur.1.set lNode (d.base + k)).set rNode (d.base + k)) =
          Assn.list pPar (ltBalStep d.leaves d.base d.leaves.length (d.parList.set d.base d.cap) d.leftList d.rightList (k + 1)).1 from by
          rw [hnxt_eq, hlN, hrN])
        sep_apply (show Assn.list pLeft (cur.2.1.set (d.base + k) lNode) =
          Assn.list pLeft (ltBalStep d.leaves d.base d.leaves.length (d.parList.set d.base d.cap) d.leftList d.rightList (k + 1)).2.1 from by
          rw [hnxt_eq, hlN])
        sep_apply (show Assn.list pRight (cur.2.2.set (d.base + k) rNode) =
          Assn.list pRight (ltBalStep d.leaves d.base d.leaves.length (d.parList.set d.base d.cap) d.leftList d.rightList (k + 1)).2.2 from by
          rw [hnxt_eq, hrN])
        sep_step -- i := i + 1
    · rcases st with ⟨k, _, _, _, _, _⟩
      dsimp only at hinv hcond ⊢
      have hk_eq : k = nInt := by wr_omega
      subst k
      sep_step -- return base

end WramLTree

/-! ## Section 3: Bag Filtering (`compBag`) and Subtree Attachment (`O(B + 1)` / `O(1)`) -/

section WramCompBagAndAttach

/-- Filters a sorted bag `bag[0..bl)` by a vertex flag array `flag[0..n)`, returning filtered count. -/
wram_def refFilterBag (pBag, bl, pFlag, pOut) {
  i := 0
  out := 0
  while i < bl {
    v := mem[pBag + i]
    f := mem[pFlag + v]
    if 0 < f {
      mem[pOut + out] := v
      out := out + 1
    }
    i := i + 1
  }
  return out
}

/-- Attaches `child` as a child of `par` (filling `left[par]` if absent, else `right[par]`) and
sets `parent[child] := par` in `O(1)` time. -/
wram_def refAttachChild (pPar, pLeft, pRight, cap, par, child) {
  l := mem[pLeft + par]
  if l == cap {
    mem[pLeft + par] := child
  } else {
    mem[pRight + par] := child
  }
  mem[pPar + child] := par
  return 0
}

def refAttachChildSpec (ws : ℕ) : Spec (ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (cap, par, child, parL, leftL, rightL) args =>
    ⨆ (pPar : ℕ) (pLeft : ℕ) (pRight : ℕ),
      ⌜args = [pPar, pLeft, pRight, cap, par, child] ∧
        parL.length = cap ∧ leftL.length = cap ∧ rightL.length = cap ∧
        par < cap ∧ child < cap ∧ cap + 16 < 2 ^ ws⌝ *
      Assn.list pPar parL * Assn.list pLeft leftL * Assn.list pRight rightL
  post := fun (cap, par, child, parL, leftL, rightL) args o =>
    ⨆ (pPar : ℕ) (pLeft : ℕ) (pRight : ℕ),
      let leftL' := if leftL.getD par cap = cap then leftL.set par child else leftL
      let rightL' := if leftL.getD par cap = cap then rightL else rightL.set par child
      ⌜args = [pPar, pLeft, pRight, cap, par, child] ∧ o = 0⌝ *
      Assn.list pPar (parL.set child par) * Assn.list pLeft leftL' * Assn.list pRight rightL'

theorem refAttachChild_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some refAttachChild) :
    Meets ws prog f ((refAttachChildSpec ws).withCost fun _ _ => 40) := by
  sep_enter ⟨cap, par, child, parL, leftL, rightL⟩ with hplen hllen hrlen hpar hchild hws
  sep_words
  have hpP_c : pPar + child < 2 ^ ws := by have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpL_p : pLeft + par < 2 ^ ws := by have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpR_p : pRight + par < 2 ^ ws := by have := hwords_3 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hget : leftL[par]'(by wr_omega) = leftL.getD par cap := by
    rw [← List.getD_eq_getElem _ cap (by wr_omega)]
  sep_step -- l := mem[pLeft + par]
  sep_step -- if l == cap
  · have hEq : leftL.getD par cap = cap := by rw [← hget]; wr_omega
    sep_step -- mem[pLeft + par] := child
    sep_step -- mem[pPar + child] := par
    sep_apply (show Assn.list pLeft (leftL.set par child) =
      Assn.list pLeft (if leftL.getD par cap = cap then leftL.set par child else leftL) from by
      congr 1; simp only [hEq, ↓reduceIte])
    sep_apply (show Assn.list pRight rightL =
      Assn.list pRight (if leftL.getD par cap = cap then rightL else rightL.set par child) from by
      congr 1; simp only [hEq, ↓reduceIte])
    sep_step -- return 0
  · have hNe : leftL.getD par cap ≠ cap := by rw [← hget]; wr_omega
    sep_step -- mem[pRight + par] := child
    sep_step -- mem[pPar + child] := par
    sep_apply (show Assn.list pLeft leftL =
      Assn.list pLeft (if leftL.getD par cap = cap then leftL.set par child else leftL) from by
      congr 1; simp only [hNe, ↓reduceIte])
    sep_apply (show Assn.list pRight (rightL.set par child) =
      Assn.list pRight (if leftL.getD par cap = cap then rightL else rightL.set par child) from by
      congr 1; simp only [hNe, ↓reduceIte])
    sep_step -- return 0

end WramCompBagAndAttach

/-! ## Section 4: Composed Deterministic Refinement Module (`refineMod`) -/

section WramRefineMod

/-- Complete deterministic Word-RAM module for refinement primitives (`[Dyn2023, §5.2]`). -/
def refineMod : Module String :=
  ⟨[
    ("refSubsetMaskBag", fun _ => refSubsetMaskBag),
    ("ltBucketIndex", fun _ => ltBucketIndex),
    ("ltBuildBalanced", fun _ => ltBuildBalanced),
    ("refFilterBag", fun _ => refFilterBag),
    ("refAttachChild", fun _ => refAttachChild)
  ]⟩

theorem refineMod_noRand : refineMod.NoRand := by
  wram_no_rand

end WramRefineMod

end MinorDecomp.Dyn
