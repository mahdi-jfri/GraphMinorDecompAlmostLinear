module

public import MinorDecomp.Dyn.WramRefineSubset2

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Subset-Tree Leaf Lookup and Full Lemma 5.5 Expansion (`WramRefineExpand`)

Implements and verifies:
* `refSubsetBitmask`: given sorted `pSrcBag[0..bl)` and `pSub[0..kSub)`, computes the `bl`-bit mask
  identifying the elements of `pSub` in `pSrcBag` in `O(bl · (kSub + 1) + 1)` time.
* `refFindSubsetLeaf`: walks `subsetMaskLeafGo` from `base` using `refSubsetBitmask`, returning
  the exact leaf index `base + subsetMaskLeafGo mask bl` in `O(bl · (kSub + 1) + 1)` time.
* `refExpandAllSubsets`: expands a flat binary shallow TD (`ms` nodes) into the Lemma 5.5 binary
  all-subsets TD (`mX ≤ (2^(B+1) + 1) · ms` nodes) by duplicating each node `t` into `(t, ms + t)`
  and attaching `refBuildSubsetSubtree` of size `2^(bl_t + 1) - 1` as the right child of `t`.
* `refineExpandMod`: composed deterministic module (`refineExpandMod_noRand`,
  `refineExpandMod_meetsO`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std
open scoped Classical

/-! ## Section 1: Subset Bitmask and Leaf Lookup (`refSubsetBitmask`, `refFindSubsetLeaf`) -/

section RefFindLeaf

/-- Pure bitmask of elements of `src` that appear in `sub`: bit `i` (`0 ≤ i < src.length`) is `1`
iff `src[i] ∈ sub`. -/
def subsetBitmaskOf (src sub : List ℕ) : ℕ :=
  (List.range src.length).foldl
    (fun acc i => if src.getD i 0 ∈ sub then acc ||| (1 <<< i) else acc) 0

private lemma subsetBitmaskOf_foldl_lt (src sub : List ℕ) :
    ∀ k ≤ src.length,
      (List.range k).foldl
        (fun acc i => if src.getD i 0 ∈ sub then acc ||| (1 <<< i) else acc) 0 < 2 ^ k
  | 0, _ => by simp
  | k + 1, hk => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hprev := subsetBitmaskOf_foldl_lt src sub k (by wr_omega)
    have hpow : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by decide) (by wr_omega)
    split_ifs
    · rw [Nat.one_shiftLeft]
      exact Nat.or_lt_two_pow (lt_trans hprev hpow) hpow
    · exact lt_trans hprev hpow

lemma subsetBitmaskOf_lt (src sub : List ℕ) :
    subsetBitmaskOf src sub < 2 ^ src.length :=
  subsetBitmaskOf_foldl_lt src sub src.length le_rfl

private lemma subsetBitmaskOf_foldl_testBit (src sub : List ℕ) :
    ∀ k ≤ src.length, ∀ j,
      ((List.range k).foldl
        (fun acc i => if src.getD i 0 ∈ sub then acc ||| (1 <<< i) else acc) 0).testBit j =
      if j < k then decide (src.getD j 0 ∈ sub) else false
  | 0, _, j => by simp
  | k + 1, hk, j => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hprev := subsetBitmaskOf_foldl_testBit src sub k (by wr_omega) j
    by_cases hmem : src.getD k 0 ∈ sub
    · simp only [hmem, ↓reduceIte]
      rw [Nat.testBit_or, hprev, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases hjk : j < k
      · have hne : k ≠ j := by wr_omega
        have hjk1 : j < k + 1 := by wr_omega
        simp [hjk, hjk1, hne]
      · by_cases hjeq : j = k
        · subst hjeq
          have hmem' : src[j]?.getD 0 ∈ sub := hmem
          simp [hmem']
        · have hne : k ≠ j := by wr_omega
          have hjk1 : ¬ j < k + 1 := by wr_omega
          simp [hjk, hjk1, hne]
    · simp only [hmem, ↓reduceIte]
      rw [hprev]
      by_cases hjk : j < k
      · have hjk1 : j < k + 1 := by wr_omega
        simp [hjk, hjk1]
      · by_cases hjeq : j = k
        · subst hjeq
          have hmem' : src[j]?.getD 0 ∉ sub := hmem
          simp [hmem']
        · have hjk1 : ¬ j < k + 1 := by wr_omega
          simp [hjk, hjk1]

lemma subsetBitmaskOf_testBit (src sub : List ℕ) (j : ℕ) :
    (subsetBitmaskOf src sub).testBit j =
      if j < src.length then decide (src.getD j 0 ∈ sub) else false :=
  subsetBitmaskOf_foldl_testBit src sub src.length le_rfl j

/-- If `sub ⊆ src` (as finsets), then filtering `src.sort (· ≤ ·)` by `subsetBitmaskOf`
recovers `sub.sort (· ≤ ·)` identically. -/
lemma maskSubList_subsetBitmaskOf_eq {S Sub : Finset ℕ} (hsub : Sub ⊆ S) :
    maskSubList (S.sort (· ≤ ·)) (subsetBitmaskOf (S.sort (· ≤ ·)) (Sub.sort (· ≤ ·))) =
      Sub.sort (· ≤ ·) := by
  wr_set src := S.sort (· ≤ ·)
  wr_set sub := Sub.sort (· ≤ ·)
  wr_set mask := subsetBitmaskOf src sub
  have hpw_src : src.Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
  have hnd_src : src.Nodup := Finset.sort_nodup S (· ≤ ·)
  have hpw_sub : sub.Pairwise (· ≤ ·) := Finset.pairwise_sort Sub (· ≤ ·)
  have hnd_sub : sub.Nodup := Finset.sort_nodup Sub (· ≤ ·)
  have hfilt : maskSubList src mask = src.filter (fun x => decide (x ∈ sub)) := by
    have hgen : ∀ k ≤ src.length,
        (List.range k).filterMap (fun i =>
          if (mask >>> i) % 2 = 1 then some (src.getD i 0) else none) =
        (src.take k).filter (fun x => decide (x ∈ sub)) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil, ih (by wr_omega)]
        have hklt : k < src.length := by wr_omega
        rw [List.take_add_one, List.getElem?_eq_getElem hklt, Option.toList_some, List.filter_append,
            List.filter_cons, List.filter_nil]
        have hbit : (mask >>> k % 2 = 1) ↔ src.getD k 0 ∈ sub := by
          have htb := subsetBitmaskOf_testBit src sub k
          simp only [hklt, ↓reduceIte] at htb
          rw [Nat.shiftRight_eq_div_pow]
          have h1 : (mask / 2 ^ k % 2 = 1) ↔ mask.testBit k = true := by
            rw [Nat.testBit_eq_decide_div_mod_eq]; simp
          rw [h1, htb]; simp
        rw [List.getD_eq_getElem _ 0 hklt] at hbit ⊢
        by_cases hm : src[k]'hklt ∈ sub
        · simp [hbit.mpr hm, hm]
        · have hn : ¬ mask >>> k % 2 = 1 := fun h1 => hm (hbit.mp h1)
          simp [hn, hm]
    simpa [maskSubList, List.take_length] using hgen src.length le_rfl
  rw [hfilt]
  have hpw_f : (src.filter fun x => decide (x ∈ sub)).Pairwise (· ≤ ·) := hpw_src.filter _
  have hnd_f : (src.filter fun x => decide (x ∈ sub)).Nodup := hnd_src.filter _
  have hperm : (src.filter fun x => decide (x ∈ sub)).Perm sub := by
    rw [List.perm_ext_iff_of_nodup hnd_f hnd_sub]
    intro x
    simp only [List.mem_filter, decide_eq_true_eq, src, sub, Finset.mem_sort]
    exact ⟨fun h => h.2, fun hx => ⟨hsub hx, hx⟩⟩
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) hpw_f hpw_sub hperm

/-- Checks if `x` occurs in `pSub[0..kSub)`, returning `1` if found and `0` otherwise. -/
wram_def refListMem (pSub, kSub, x) {
  j := 0
  found := 0
  while j < kSub {
    y := mem[pSub + j]
    if y == x {
      found := 1
    } else {
      found := found
    }
    j := j + 1
  }
  return found
}

def refListMemSpec (ws : ℕ) : Spec (List ℕ × ℕ) where
  pre := fun (xs, x) args =>
    ⨆ (pSub : ℕ),
      ⌜args = [pSub, xs.length, x] ∧ xs.length + 16 < 2 ^ ws⌝ *
      Assn.list pSub xs
  post := fun (xs, x) args r =>
    ⨆ (pSub : ℕ),
      ⌜args = [pSub, xs.length, x] ∧ r = if x ∈ xs then 1 else 0⌝ *
      Assn.list pSub xs

theorem refListMem_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hf : prog.procs[f]? = some refListMem) :
    Meets ws prog f ((refListMemSpec ws).withCost fun (xs, _) _ => 40 * xs.length + 25) := by
  sep_enter ⟨xs, x⟩ with hws
  sep_words
  sep_step -- j := 0
  sep_step -- found := 0
  sep_while (fun st : ℕ × ℕ =>
    let j := st.1
    (⟨[pSub, xs.length, x, j, if x ∈ xs.take j then 1 else 0, st.2],
      j ≤ xs.length,
      40 * (xs.length - j) + 12,
      [Assn.list pSub xs]⟩ : SInv))
    (fun st => xs.length - st.1)
    from (0, 0) with ⟨j, y0⟩
  · have hj_lt : j < xs.length := by wr_omega
    have htake : xs.take (j + 1) = xs.take j ++ [xs[j]'hj_lt] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hj_lt, Option.toList_some]
    sep_step -- y := mem[pSub + j]
    sep_step -- if y == x
    · have hmem : x ∈ xs.take (j + 1) := by rw [htake]; simp [hcond_1]
      sep_step -- found := 1
      sep_step -- j := j + 1
    · have hiff : (x ∈ xs.take (j + 1)) ↔ (x ∈ xs.take j) := by
        rw [htake, List.mem_append, List.mem_singleton]
        exact or_iff_left (Ne.symm hcond_1)
      sep_step -- found := found
      have hfound' : found = if x ∈ xs.take (j + 1) then 1 else 0 := by
        rw [hfound]; exact if_congr hiff.symm rfl rfl
      clear hfound; subst found
      sep_step -- j := j + 1
  · have hjeq : j = xs.length := by wr_omega
    subst hjeq
    rw [List.take_length]
    sep_step -- return found

/-- Computes `subsetBitmaskOf src sub` and walks `subsetMaskLeafGo` from `base`, returning
the exact leaf node index `base + subsetMaskLeafGo (subsetBitmaskOf src sub) bl`. -/
wram_def refFindSubsetLeaf (memP : ℕ) (pSrcBag, bl, pSub, kSub, base) {
  mask := 0
  i := 0
  while i < bl {
    x := mem[pSrcBag + i]
    f := memP(pSub, kSub, x)
    if f == 1 {
      mask := mask ||| (1 <<< i)
    } else {
      mask := mask
    }
    i := i + 1
  }
  j := 0
  d := 0
  while d < bl {
    b := (mask >>> d) &&& 1
    if b == 1 {
      j := 2 * j + 1
    } else {
      j := 2 * j + 2
    }
    d := d + 1
  }
  return base + j
}

def refFindSubsetLeafSpec (ws : ℕ) : Spec (List ℕ × List ℕ × ℕ) where
  pre := fun (src, sub, base) args =>
    ⨆ (pSrcBag : ℕ) (pSub : ℕ),
      ⌜args = [pSrcBag, src.length, pSub, sub.length, base] ∧
        base + 2 ^ (src.length + 1) + sub.length + 32 < 2 ^ ws⌝ *
      Assn.list pSrcBag src *
      Assn.list pSub sub
  post := fun (src, sub, base) args leaf =>
    ⨆ (pSrcBag : ℕ) (pSub : ℕ),
      ⌜args = [pSrcBag, src.length, pSub, sub.length, base] ∧
        leaf = base + subsetMaskLeafGo (subsetBitmaskOf src sub) src.length⌝ *
      Assn.list pSrcBag src *
      Assn.list pSub sub

theorem refFindSubsetLeaf_meets {ws : ℕ} {prog : Program} {f memP : ℕ} {Kmem : ℕ}
    (hf : prog.procs[f]? = some (refFindSubsetLeaf memP))
    (hmem : Meets ws prog memP ((refListMemSpec ws).withCost fun (xs, _) _ => Kmem * (xs.length + 1))) :
    Meets ws prog f ((refFindSubsetLeafSpec ws).withCost fun (src, sub, _) _ =>
      src.length * (Kmem * (sub.length + 1) + 90) + 60) := by
  sep_enter ⟨src, sub, base⟩ with hws
  sep_words
  wr_set bl := src.length
  have hpow1_pos : 1 ≤ 2 ^ bl := Nat.two_pow_pos bl
  have hpow2_eq : 2 ^ (bl + 1) = 2 * 2 ^ bl := by rw [Nat.pow_succ]; ring
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have hbl_lt_pow : bl < 2 ^ bl := Nat.lt_two_pow_self
  wr_set step1 := Kmem * (sub.length + 1) + 55 with hs1_def
  wr_set step2 := 35 with hs2_def
  sep_step -- mask := 0
  sep_step -- i := 0
  sep_while (fun st : ℕ × ℕ × ℕ =>
    let i := st.1
    let mask := (List.range i).foldl
      (fun acc r => if src.getD r 0 ∈ sub then acc ||| (1 <<< r) else acc) 0
    (⟨[pSrcBag, bl, pSub, sub.length, base, mask, i, st.2.1, st.2.2, 0, 0, 0],
      i ≤ bl,
      (bl - i) * step1 + bl * step2 + 25,
      [Assn.list pSrcBag src, Assn.list pSub sub]⟩ : SInv))
    (fun st => bl - st.1)
    from (0, 0, 0) with ⟨i, x0, f0⟩
  · have hi_lt : i < bl := by wr_omega
    wr_set maskCur := (List.range i).foldl
      (fun acc r => if src.getD r 0 ∈ sub then acc ||| (1 <<< r) else acc) 0
    have hmask_lt : maskCur < 2 ^ i := subsetBitmaskOf_foldl_lt src sub i (by wr_omega)
    have hpow_i : 2 ^ i < 2 ^ bl := Nat.pow_lt_pow_right (by decide) hi_lt
    have hsh_i : 1 <<< i = 2 ^ i := Nat.one_shiftLeft i
    have hpow_i_ws : 1 <<< i < 2 ^ ws := by rw [hsh_i]; wr_omega
    have hor_ws : maskCur ||| (1 <<< i) < 2 ^ ws := by
      rw [hsh_i]
      have h1 : maskCur ||| 2 ^ i < 2 ^ (i + 1) :=
        Nat.or_lt_two_pow (lt_trans hmask_lt (Nat.pow_lt_pow_right (by decide) (by wr_omega)))
          (Nat.pow_lt_pow_right (by decide) (by wr_omega))
      have h2 : 2 ^ (i + 1) ≤ 2 ^ bl := Nat.pow_le_pow_right (by decide) (by wr_omega)
      wr_omega
    have hstep1_split : ((bl : ℤ) - (i : ℤ)) * (step1 : ℤ) =
        ((bl : ℤ) - ((i + 1 : ℕ) : ℤ)) * (step1 : ℤ) + (step1 : ℤ) := by push_cast; ring
    have hrange_step : (List.range (i + 1)).foldl
        (fun acc r => if src.getD r 0 ∈ sub then acc ||| (1 <<< r) else acc) 0 =
        if src[i]'hi_lt ∈ sub then maskCur ||| (1 <<< i) else maskCur := by
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.getD_eq_getElem _ 0 hi_lt]
    sep_step -- x := mem[pSrcBag + i]
    sep_step from (sub, src[i]'hi_lt) -- f := memP(pSub, kSub, x)
    subst f_1
    sep_step -- if f == 1
    · have hmem_i : src[i]'hi_lt ∈ sub := by
        by_contra hn; simp [hn] at hcond_1
      have hnext_eq : maskCur ||| (1 <<< i) =
          (List.range (i + 1)).foldl
            (fun acc r => if src.getD r 0 ∈ sub then acc ||| (1 <<< r) else acc) 0 := by
        rw [hrange_step, ite_eq_left_iff.mpr (fun h => absurd hmem_i h)]
      sep_step -- mask := mask ||| (1 <<< i)
      subst mask
      rw [hnext_eq]
      sep_step -- i := i + 1
    · have hnot_i : src[i]'hi_lt ∉ sub := by
        intro hm; simp [hm] at hcond_1
      have hnext_eq : maskCur =
          (List.range (i + 1)).foldl
            (fun acc r => if src.getD r 0 ∈ sub then acc ||| (1 <<< r) else acc) 0 := by
        rw [hrange_step, ite_eq_right_iff.mpr (fun h => absurd h hnot_i)]
      sep_step -- mask := mask
      rw [hnext_eq]
      sep_step -- i := i + 1
  · have hieq : i = bl := by wr_omega
    subst hieq
    wr_set maskF := subsetBitmaskOf src sub
    have hmaskF_eq : (List.range bl).foldl
        (fun acc r => if src.getD r 0 ∈ sub then acc ||| (1 <<< r) else acc) 0 = maskF := rfl
    rw [hmaskF_eq]
    sep_step -- j := 0
    sep_step -- d := 0
    sep_while (fun st : ℕ × ℕ =>
      let d := st.1
      let j := subsetMaskLeafGo maskF d
      (⟨[pSrcBag, bl, pSub, sub.length, base, maskF, bl, x0, f0, j, d, st.2],
        d ≤ bl,
        (bl - d) * step2 + 12,
        [Assn.list pSrcBag src, Assn.list pSub sub]⟩ : SInv))
      (fun st => bl - st.1)
      from (0, 0) with ⟨d, b0⟩
    · have hd_lt : d < bl := by wr_omega
      have hj_bd := (subsetMaskLeafGo_bounds maskF d).2
      have hpow_d1 : 2 ^ (d + 1) ≤ 2 ^ bl := Nat.pow_le_pow_right (by decide) (by wr_omega)
      have h2j_ws : 2 * subsetMaskLeafGo maskF d + 2 < 2 ^ ws := by wr_omega
      have hsh_lt : maskF >>> d < 2 ^ ws := by
        have h1 : maskF >>> d ≤ maskF := Nat.shiftRight_le _ _
        have h2 : maskF < 2 ^ bl := subsetBitmaskOf_lt src sub
        wr_omega
      have hstep2_split : ((bl : ℤ) - (d : ℤ)) * (step2 : ℤ) =
          ((bl : ℤ) - ((d + 1 : ℕ) : ℤ)) * (step2 : ℤ) + (step2 : ℤ) := by push_cast; ring
      sep_step -- b := (mask >>> d) &&& 1
      subst b
      have hmod_bit : (maskF >>> d) &&& 1 = (maskF >>> d) % 2 := Nat.and_one_is_mod _
      sep_step -- if b == 1
      · have hbit : (maskF >>> d) % 2 = 1 := by rw [← hmod_bit]; exact hcond_2
        have hgo : 2 * subsetMaskLeafGo maskF d + 1 = subsetMaskLeafGo maskF (d + 1) := by
          conv_rhs => unfold subsetMaskLeafGo
          simp [hbit]
        sep_step -- j := 2 * j + 1
        subst j
        rw [hgo]
        sep_step -- d := d + 1
      · have hbit : (maskF >>> d) % 2 ≠ 1 := by rw [← hmod_bit]; exact hcond_2
        have hgo : 2 * subsetMaskLeafGo maskF d + 2 = subsetMaskLeafGo maskF (d + 1) := by
          conv_rhs => unfold subsetMaskLeafGo
          simp [hbit]
        sep_step -- j := 2 * j + 2
        subst j
        rw [hgo]
        sep_step -- d := d + 1
    · have hdeq : d = bl := by wr_omega
      subst hdeq
      have hj_bd := (subsetMaskLeafGo_bounds maskF bl).2
      have hret_ws : base + subsetMaskLeafGo maskF bl < 2 ^ ws := by wr_omega
      sep_step -- return base + j
  · have hstep_eq : src.length * (Kmem * (sub.length + 1) + 90) + 60 =
        bl * step1 + bl * step2 + 60 := by
      dsimp only [bl, step1, step2]; ring
    rw [hstep_eq]; simp only [Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_mul]; wr_omega

end RefFindLeaf

/-! ## Section 2: Lemma 5.5 Full Expansion Driver (`refExpandAllSubsets`) -/

section RefExpandAll

/-- Maps optional index `x` (sentinel `capIn`) to `off + x` if `x < capIn`, else `capX`. -/
wram_def refMapOpt (x, capIn, capX, off) {
  if x < capIn {
    return off + x
  } else {
    return capX
  }
}

/-- Helper for `refExpandAllSubsets`: writes the upper copy `t` and lower copy `ms + t` of
original node `t`, copying its bag row from `pInBag`, and returns `bl = inBL[t]`. -/
wram_def refExpandWritePair (mapOptP copyP : ℕ)
    (ms, B, capIn, pInPar, pInLeft, pInRight, pInBL, pInBag,
     capX, pXPar, pXLeft, pXRight, pXBL, pXBag, t, nxt) {
  bl := mem[pInBL + t]
  p := mem[pInPar + t]
  pv := mapOptP(p, capIn, capX, ms)
  mem[pXPar + t] := pv
  mem[pXLeft + t] := ms + t
  mem[pXRight + t] := nxt
  mem[pXBL + t] := bl
  _r := copyP(pInBag + t * B, pXBag + t * B, B)
  copyNode := ms + t
  mem[pXPar + copyNode] := t
  l := mem[pInLeft + t]
  lv := mapOptP(l, capIn, capX, 0)
  mem[pXLeft + copyNode] := lv
  r := mem[pInRight + t]
  rv := mapOptP(r, capIn, capX, 0)
  mem[pXRight + copyNode] := rv
  mem[pXBL + copyNode] := bl
  _r := copyP(pInBag + t * B, pXBag + copyNode * B, B)
  return bl
}

/-- Wrapper calling `buildSubP` on the bundled `expandInArrays` / `expandOutArrays` heap. -/
wram_def refExpandCallSub (buildSubP : ℕ)
    (t, pInBag, bl, B, capX, pXPar, pXLeft, pXRight, pXBL, pXBag, pMasks, pSubDep, nxt) {
  nxt2 := buildSubP(t, pInBag + t * B, bl, B, capX, pXPar, pXLeft, pXRight, pXBL, pXBag,
                    pMasks, pSubDep, nxt)
  return nxt2
}

/-- One iteration of `refExpandAllSubsets`: writes upper/lower copies of `t`, records
`subBase[t] := nxt`, and builds `t`'s complete binary subset tree, returning the new `nxt`. -/
wram_def refExpandOneStep (writePairP callSubP : ℕ)
    (ms, B, capIn, pInPar, pInLeft, pInRight, pInBL, pInBag,
     capX, pXPar, pXLeft, pXRight, pXBL, pXBag, pSubBase, pMasks, pSubDep, t, nxt) {
  bl := writePairP(ms, B, capIn, pInPar, pInLeft, pInRight, pInBL, pInBag,
                   capX, pXPar, pXLeft, pXRight, pXBL, pXBag, t, nxt)
  mem[pSubBase + t] := nxt
  nxt2 := callSubP(t, pInBag, bl, B, capX, pXPar, pXLeft, pXRight, pXBL, pXBag,
                   pMasks, pSubDep, nxt)
  return nxt2
}

/-- Expands a flat binary shallow TD (`ms` nodes, stride `B`, `capIn` null sentinel) into the
Lemma 5.5 binary all-subsets TD in `(pXPar, pXLeft, pXRight, pXBL, pXBag)` (capacity `capX`).
Node `t < ms` is the upper copy (children `ms + t` and `subBase[t]`); node `ms + t` is the lower
copy (children `inLeft[t], inRight[t]` remapped to `capX` if null); `subBase[t] ..` is the
complete binary subset tree of `bag(t)` built by `buildSubP`. Returns total node count `nxt`. -/
wram_def refExpandAllSubsets (oneStepP : ℕ)
    (ms, B, capIn, rootIn, pInPar, pInLeft, pInRight, pInBL, pInBag,
     capX, pXPar, pXLeft, pXRight, pXBL, pXBag, pSubBase, pMasks, pSubDep) {
  nxt := 2 * ms
  t := 0
  while t < ms {
    nxt := oneStepP(ms, B, capIn, pInPar, pInLeft, pInRight, pInBL, pInBag,
                    capX, pXPar, pXLeft, pXRight, pXBL, pXBag, pSubBase, pMasks, pSubDep, t, nxt)
    t := t + 1
  }
  return nxt
}

/-- Recursive starting offset of `t`'s subset tree (`2 * ms + ∑_{r < t} (2^(bl_r + 1) - 1)`). -/
def expandSubBase (blList : List ℕ) (ms : ℕ) : ℕ → ℕ
  | 0 => 2 * ms
  | t + 1 => expandSubBase blList ms t + (2 ^ (blList.getD t 0 + 1) - 1)

lemma expandSubBase_le (blList : List ℕ) (ms B : ℕ) (hbl : ∀ r < ms, blList.getD r 0 ≤ B) :
    ∀ t ≤ ms, expandSubBase blList ms t ≤ 2 * ms + t * (2 ^ (B + 1) - 1)
  | 0, _ => by simp [expandSubBase]
  | t + 1, ht => by
    have ih := expandSubBase_le blList ms B hbl t (by wr_omega)
    have hbt := hbl t (by wr_omega)
    have hpow : 2 ^ (blList.getD t 0 + 1) ≤ 2 ^ (B + 1) := Nat.pow_le_pow_right (by decide) (by wr_omega)
    have hpos : 1 ≤ 2 ^ (B + 1) := Nat.two_pow_pos _
    dsimp only [expandSubBase]
    have : (t + 1) * (2 ^ (B + 1) - 1) = t * (2 ^ (B + 1) - 1) + (2 ^ (B + 1) - 1) := by ring
    wr_omega

lemma expandSubBase_mono (blList : List ℕ) (ms : ℕ) :
    ∀ {a b : ℕ}, a ≤ b → expandSubBase blList ms a ≤ expandSubBase blList ms b := by
  intro a b hab
  induction b with
  | zero =>
    have ha0 : a = 0 := by wr_omega
    subst ha0; exact le_rfl
  | succ b ih =>
    by_cases h : a = b + 1
    · subst h; exact le_rfl
    · exact le_trans (ih (by wr_omega)) (Nat.le_add_right _ _)

lemma expandSubBase_ge (blList : List ℕ) (ms : ℕ) (t : ℕ) :
    2 * ms ≤ expandSubBase blList ms t :=
  expandSubBase_mono blList ms (Nat.zero_le t)

/-- Pure invariant of `refExpandAllSubsets` after processing nodes `0 .. t - 1`. -/
def ExpandAllInv (ms B capIn capX : ℕ)
    (inPar inLeft inRight inBL inBag : List ℕ)
    (xPar xLeft xRight xBL xBag subBase : List ℕ) (t : ℕ) : Prop :=
  xPar.length = capX ∧ xLeft.length = capX ∧ xRight.length = capX ∧
  xBL.length = capX ∧ xBag.length = capX * B ∧ subBase.length = t ∧
  (∀ r < t,
    let bl := inBL.getD r 0
    let base := expandSubBase inBL ms r
    let sz := 2 ^ (bl + 1) - 1
    let srcBag := (flatRow inBag B r).take bl
    subBase.getD r 0 = base ∧
    xPar.getD r capX = (if inPar.getD r capIn < capIn then ms + inPar.getD r capIn else capX) ∧
    xLeft.getD r capX = ms + r ∧
    xRight.getD r capX = base ∧
    xBL.getD r 0 = bl ∧
    flatRow xBag B r = flatRow inBag B r ∧
    xPar.getD (ms + r) capX = r ∧
    xLeft.getD (ms + r) capX = (if inLeft.getD r capIn < capIn then inLeft.getD r capIn else capX) ∧
    xRight.getD (ms + r) capX = (if inRight.getD r capIn < capIn then inRight.getD r capIn else capX) ∧
    xBL.getD (ms + r) 0 = bl ∧
    flatRow xBag B (ms + r) = flatRow inBag B r ∧
    ∀ j < sz,
      let u := base + j
      let m := subsetNodeMask bl j
      let sb := maskSubList srcBag m
      xPar.getD u capX = (if j = 0 then r else base + (j - 1) / 2) ∧
      xLeft.getD u capX = (if 2 * j + 1 < sz then base + (2 * j + 1) else capX) ∧
      xRight.getD u capX = (if 2 * j + 1 < sz then base + (2 * j + 2) else capX) ∧
      xBL.getD u 0 = sb.length ∧
      (flatRow xBag B u).take sb.length = sb)

structure RefExpandAllIn where
  ms : ℕ
  B : ℕ
  capIn : ℕ
  rootIn : ℕ
  inPar : List ℕ
  inLeft : List ℕ
  inRight : List ℕ
  inBL : List ℕ
  inBag : List ℕ
  capX : ℕ

def refExpandAllSubsetsSpec (ws : ℕ) : Spec RefExpandAllIn where
  pre := fun d args =>
    ⨆ (pInPar : ℕ) (pInLeft : ℕ) (pInRight : ℕ) (pInBL : ℕ) (pInBag : ℕ)
      (pXPar : ℕ) (pXLeft : ℕ) (pXRight : ℕ) (pXBL : ℕ) (pXBag : ℕ)
      (pSubBase : ℕ) (pMasks : ℕ) (pSubDep : ℕ),
      ⌜args = [d.ms, d.B, d.capIn, d.rootIn, pInPar, pInLeft, pInRight, pInBL, pInBag,
          d.capX, pXPar, pXLeft, pXRight, pXBL, pXBag, pSubBase, pMasks, pSubDep] ∧
        1 ≤ d.B ∧ d.ms ≤ d.capIn ∧
        d.inPar.length = d.capIn ∧ d.inLeft.length = d.capIn ∧ d.inRight.length = d.capIn ∧
        d.inBL.length = d.capIn ∧ d.inBag.length = d.capIn * d.B ∧
        (∀ r < d.ms, d.inBL.getD r 0 ≤ d.B) ∧
        (∀ r < d.ms, d.inPar.getD r d.capIn < d.capIn → d.inPar.getD r d.capIn < d.ms) ∧
        (∀ r < d.ms, d.inLeft.getD r d.capIn < d.capIn → d.inLeft.getD r d.capIn < d.ms) ∧
        (∀ r < d.ms, d.inRight.getD r d.capIn < d.capIn → d.inRight.getD r d.capIn < d.ms) ∧
        2 * d.ms + d.ms * (2 ^ (d.B + 1) - 1) ≤ d.capX ∧
        d.capX * d.B + d.capIn * d.B + 2 ^ (d.B + 1) + 2 * d.B + 64 < 2 ^ ws ∧
        pSubBase + d.ms ≤ 2 ^ ws ∧
        pMasks + (2 ^ (d.B + 1) - 1) ≤ 2 ^ ws ∧
        pSubDep + (2 ^ (d.B + 1) - 1) ≤ 2 ^ ws⌝ *
      Assn.list pInPar d.inPar * Assn.list pInLeft d.inLeft * Assn.list pInRight d.inRight *
      Assn.list pInBL d.inBL * Assn.list pInBag d.inBag *
      Assn.block pXPar d.capX * Assn.block pXLeft d.capX * Assn.block pXRight d.capX *
      Assn.block pXBL d.capX * Assn.block pXBag (d.capX * d.B) *
      Assn.block pSubBase d.ms * Assn.block pMasks (2 ^ (d.B + 1) - 1) *
      Assn.block pSubDep (2 ^ (d.B + 1) - 1)
  post := fun d args mX =>
    ⨆ (pInPar : ℕ) (pInLeft : ℕ) (pInRight : ℕ) (pInBL : ℕ) (pInBag : ℕ)
      (pXPar : ℕ) (pXLeft : ℕ) (pXRight : ℕ) (pXBL : ℕ) (pXBag : ℕ)
      (pSubBase : ℕ) (pMasks : ℕ) (pSubDep : ℕ)
      (xPar : List ℕ) (xLeft : List ℕ) (xRight : List ℕ) (xBL : List ℕ) (xBag : List ℕ)
      (subBase : List ℕ),
      ⌜args = [d.ms, d.B, d.capIn, d.rootIn, pInPar, pInLeft, pInRight, pInBL, pInBag,
          d.capX, pXPar, pXLeft, pXRight, pXBL, pXBag, pSubBase, pMasks, pSubDep] ∧
        mX = expandSubBase d.inBL d.ms d.ms ∧ mX ≤ d.capX ∧
        ExpandAllInv d.ms d.B d.capIn d.capX
          d.inPar d.inLeft d.inRight d.inBL d.inBag
          xPar xLeft xRight xBL xBag subBase d.ms⌝ *
      Assn.list pInPar d.inPar * Assn.list pInLeft d.inLeft * Assn.list pInRight d.inRight *
      Assn.list pInBL d.inBL * Assn.list pInBag d.inBag *
      Assn.list pXPar xPar * Assn.list pXLeft xLeft * Assn.list pXRight xRight *
      Assn.list pXBL xBL * Assn.list pXBag xBag *
      Assn.list pSubBase subBase * Assn.block pMasks (2 ^ (d.B + 1) - 1) *
      Assn.block pSubDep (2 ^ (d.B + 1) - 1)

private lemma block_pop_one_exp (p k : ℕ) (h : 0 < k) :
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

private lemma flatSetRow_take_drop_exp {xs row : List ℕ} {cap B u : ℕ}
    (hlen : xs.length = cap * B) (hrow : row.length = B) (hu : u < cap) :
    (flatSetRow xs B u row).take (u * B) = xs.take (u * B) ∧
    (flatSetRow xs B u row).drop ((u + 1) * B) = xs.drop ((u + 1) * B) := by
  have h1 : u * B ≤ xs.length := by rw [hlen]; exact Nat.mul_le_mul_right B (by wr_omega)
  have h2 : (xs.take (u * B)).length = u * B := by rw [List.length_take, Nat.min_eq_left h1]
  have h3 : (xs.take (u * B) ++ row).length = (u + 1) * B := by
    rw [List.length_append, h2, hrow]; ring
  unfold flatSetRow
  constructor
  · rw [List.append_assoc, List.take_append_of_le_length (le_of_eq h2.symm), List.take_of_length_le (le_of_eq h2)]
  · rw [List.drop_append, h3, Nat.sub_self, List.drop_zero, ← h3, List.drop_length, List.nil_append]

private lemma flatRow_focus_copy {cap B u : ℕ} {xs : List ℕ} (p : ℕ)
    (hu : u < cap) (hlen : xs.length = cap * B) :
    ∃ F : Assn,
      (Assn.list p xs = flatFrameAtom F * Assn.list (p + u * B) (flatRow xs B u)) ∧
      (∀ row : List ℕ, row.length = B →
        flatFrameAtom F * Assn.list (p + u * B) row = Assn.list p (flatSetRow xs B u row)) := by
  have hfull := assn_flat_split_row p hlen hu
  wr_set F := Assn.list p (xs.take (u * B)) * Assn.list (p + (u + 1) * B) (xs.drop ((u + 1) * B))
  refine ⟨F, ?_, ?_⟩
  · rw [hfull, flatFrameAtom_def]; dsimp only [F]; ac_rfl
  · intro row hrow
    have htd := flatSetRow_take_drop_exp hlen hrow hu
    have hset := assn_flat_split_row p (flatSetRow_length hlen hrow hu) hu
    rw [flatRow_flatSetRow_self hlen hrow hu, htd.1, htd.2] at hset
    rw [flatFrameAtom_def, hset]; dsimp only [F]; ac_rfl

private lemma flatRow_focus_src_prefix {cap B u bl : ℕ} {xs : List ℕ} (p : ℕ)
    (hu : u < cap) (hlen : xs.length = cap * B) (hbl : bl ≤ B) :
    ∃ F : Assn,
      Assn.list p xs = flatFrameAtom F * Assn.list (p + u * B) ((flatRow xs B u).take bl) := by
  have hfull := assn_flat_split_row p hlen hu
  have hrlen : (flatRow xs B u).length = B := flatRow_length hlen hu
  have hrow_split : flatRow xs B u = (flatRow xs B u).take bl ++ (flatRow xs B u).drop bl :=
    (List.take_append_drop bl _).symm
  have htlen : ((flatRow xs B u).take bl).length = bl := by rw [List.length_take, hrlen]; wr_omega
  wr_set F := Assn.list p (xs.take (u * B)) *
    Assn.list (p + u * B + bl) ((flatRow xs B u).drop bl) *
    Assn.list (p + (u + 1) * B) (xs.drop ((u + 1) * B))
  refine ⟨F, ?_⟩
  rw [hfull, flatFrameAtom_def]
  conv_lhs => rw [hrow_split, Assn.list_append, htlen]
  dsimp only [F]; ac_rfl

private lemma expandAllInv_step {ms B capIn capX t parV leftV rightV : ℕ}
    {inPar inLeft inRight inBL inBag : List ℕ}
    {xPar xLeft xRight xBL xBag subBase : List ℕ}
    {xPar' xLeft' xRight' xBL' xBag' masksF depF : List ℕ}
    (hinv : ExpandAllInv ms B capIn capX inPar inLeft inRight inBL inBag
      xPar xLeft xRight xBL xBag subBase t)
    (ht_lt : t < ms) (hms_cap : ms ≤ capIn)
    (hbl_len : inBL.length = capIn) (hbag_len : inBag.length = capIn * B)
    (hbl_t : inBL.getD t 0 ≤ B)
    (hbase_end : expandSubBase inBL ms t + (2 ^ (inBL.getD t 0 + 1) - 1) ≤ capX)
    (hparV : parV = if inPar.getD t capIn < capIn then ms + inPar.getD t capIn else capX)
    (hleftV : leftV = if inLeft.getD t capIn < capIn then inLeft.getD t capIn else capX)
    (hrightV : rightV = if inRight.getD t capIn < capIn then inRight.getD t capIn else capX)
    (hsub : BuildSubsetInv t (inBL.getD t 0) B capX (expandSubBase inBL ms t)
      ((flatRow inBag B t).take (inBL.getD t 0))
      ((xPar.set t parV).set (ms + t) t)
      ((xLeft.set t (ms + t)).set (ms + t) leftV)
      ((xRight.set t (expandSubBase inBL ms t)).set (ms + t) rightV)
      ((xBL.set t (inBL.getD t 0)).set (ms + t) (inBL.getD t 0))
      (flatSetRow (flatSetRow xBag B t (flatRow inBag B t)) B (ms + t) (flatRow inBag B t))
      xPar' xLeft' xRight' xBL' xBag' masksF depF (2 ^ (inBL.getD t 0 + 1) - 1)) :
    ExpandAllInv ms B capIn capX inPar inLeft inRight inBL inBag
      xPar' xLeft' xRight' xBL' xBag' (subBase ++ [expandSubBase inBL ms t]) (t + 1) := by
  rcases hinv with ⟨hpL, hlL, hrL, hblL, hbagL, hsbL, hprev⟩
  rcases hsub with ⟨hpL', hlL', hrL', hblL', hbagL', _, _, _, hsub_nodes, hsub_pres⟩
  wr_set base := expandSubBase inBL ms t
  wr_set bl := inBL.getD t 0
  wr_set sz := 2 ^ (bl + 1) - 1
  have hbase_ge : 2 * ms ≤ base := expandSubBase_ge inBL ms t
  have ht_capX : t < capX := by wr_omega
  have hmt_capX : ms + t < capX := by wr_omega
  have hrow_len : (flatRow inBag B t).length = B := flatRow_length hbag_len (by wr_omega)
  have hbag1_len : (flatSetRow xBag B t (flatRow inBag B t)).length = capX * B :=
    flatSetRow_length hbagL hrow_len ht_capX
  refine ⟨hpL', hlL', hrL', hblL', hbagL', by simp [hsbL], ?_⟩
  intro r hr
  by_cases hrt : r = t
  · subst hrt
    have hsb_r : (subBase ++ [base]).getD r 0 = base := by
      rw [List.getD_eq_getElem _ 0 (by simp [hsbL]), List.getElem_append_right (by wr_omega)]
      simp [hsbL]
    obtain ⟨hp_r, hl_r, hr_r, hbl_r, hbag_r⟩ := hsub_pres r ht_capX (Or.inl (by wr_omega))
    obtain ⟨hp_mr, hl_mr, hr_mr, hbl_mr, hbag_mr⟩ := hsub_pres (ms + r) hmt_capX (Or.inl (by wr_omega))
    have hne_rmr : ms + r ≠ r := by wr_omega
    refine ⟨hsb_r, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hp_r, List.getD_eq_getElem _ capX (by simp [hpL]; exact ht_capX),
          List.getElem_set_ne hne_rmr, List.getElem_set_self, hparV]
    · rw [hl_r, List.getD_eq_getElem _ capX (by simp [hlL]; exact ht_capX),
          List.getElem_set_ne hne_rmr, List.getElem_set_self]
    · rw [hr_r, List.getD_eq_getElem _ capX (by simp [hrL]; exact ht_capX),
          List.getElem_set_ne hne_rmr, List.getElem_set_self]
    · rw [hbl_r, List.getD_eq_getElem _ 0 (by simp [hblL]; exact ht_capX),
          List.getElem_set_ne hne_rmr, List.getElem_set_self]
    · rw [hbag_r, flatRow_flatSetRow_ne hbag1_len hrow_len hmt_capX ht_capX (Ne.symm hne_rmr),
          flatRow_flatSetRow_self hbagL hrow_len ht_capX]
    · rw [hp_mr, List.getD_eq_getElem _ capX (by simp [hpL]; exact hmt_capX), List.getElem_set_self]
    · rw [hl_mr, List.getD_eq_getElem _ capX (by simp [hlL]; exact hmt_capX), List.getElem_set_self, hleftV]
    · rw [hr_mr, List.getD_eq_getElem _ capX (by simp [hrL]; exact hmt_capX), List.getElem_set_self, hrightV]
    · rw [hbl_mr, List.getD_eq_getElem _ 0 (by simp [hblL]; exact hmt_capX), List.getElem_set_self]
    · rw [hbag_mr, flatRow_flatSetRow_self hbag1_len hrow_len hmt_capX]
    · intro j hj; exact hsub_nodes j hj
  · have hr' : r < t := by wr_omega
    obtain ⟨hsb_p, hp_p, hl_p, hr_p, hbl_p, hbag_p, hp_mp, hl_mp, hr_mp, hbl_mp, hbag_mp, hsub_p⟩ := hprev r hr'
    have hsb_r : (subBase ++ [base]).getD r 0 = expandSubBase inBL ms r := by
      rw [List.getD_eq_getElem _ 0 (by simp [hsbL]; wr_omega), List.getElem_append_left (by wr_omega),
          ← List.getD_eq_getElem _ 0 (by wr_omega)]
      exact hsb_p
    have hpres_u : ∀ u < base, u ≠ t → u ≠ ms + t →
        xPar'.getD u capX = xPar.getD u capX ∧
        xLeft'.getD u capX = xLeft.getD u capX ∧
        xRight'.getD u capX = xRight.getD u capX ∧
        xBL'.getD u 0 = xBL.getD u 0 ∧
        flatRow xBag' B u = flatRow xBag B u := fun u hu hne1 hne2 => by
      have huc : u < capX := by wr_omega
      obtain ⟨h1, h2, h3, h4, h5⟩ := hsub_pres u huc (Or.inl hu)
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [h1, List.getD_eq_getElem _ capX (by simp [hpL]; exact huc),
            List.getElem_set_ne (Ne.symm hne2), List.getElem_set_ne (Ne.symm hne1),
            ← List.getD_eq_getElem _ capX (by wr_omega)]
      · rw [h2, List.getD_eq_getElem _ capX (by simp [hlL]; exact huc),
            List.getElem_set_ne (Ne.symm hne2), List.getElem_set_ne (Ne.symm hne1),
            ← List.getD_eq_getElem _ capX (by wr_omega)]
      · rw [h3, List.getD_eq_getElem _ capX (by simp [hrL]; exact huc),
            List.getElem_set_ne (Ne.symm hne2), List.getElem_set_ne (Ne.symm hne1),
            ← List.getD_eq_getElem _ capX (by wr_omega)]
      · rw [h4, List.getD_eq_getElem _ 0 (by simp [hblL]; exact huc),
            List.getElem_set_ne (Ne.symm hne2), List.getElem_set_ne (Ne.symm hne1),
            ← List.getD_eq_getElem _ 0 (by wr_omega)]
      · rw [h5, flatRow_flatSetRow_ne hbag1_len hrow_len hmt_capX huc hne2,
            flatRow_flatSetRow_ne hbagL hrow_len ht_capX huc hne1]
    obtain ⟨h1r, h2r, h3r, h4r, h5r⟩ := hpres_u r (by wr_omega) (by wr_omega) (by wr_omega)
    obtain ⟨h1mr, h2mr, h3mr, h4mr, h5mr⟩ := hpres_u (ms + r) (by wr_omega) (by wr_omega) (by wr_omega)
    refine ⟨hsb_r, by rw [h1r, hp_p], by rw [h2r, hl_p], by rw [h3r, hr_p], by rw [h4r, hbl_p],
      by rw [h5r, hbag_p], by rw [h1mr, hp_mp], by rw [h2mr, hl_mp], by rw [h3mr, hr_mp],
      by rw [h4mr, hbl_mp], by rw [h5mr, hbag_mp], ?_⟩
    intro j hj
    have hr_base_end : expandSubBase inBL ms r + (2 ^ (inBL.getD r 0 + 1) - 1) ≤ base := by
      have : expandSubBase inBL ms (r + 1) ≤ expandSubBase inBL ms t :=
        expandSubBase_mono inBL ms (by wr_omega)
      simpa [expandSubBase] using this
    have hu_ge : 2 * ms ≤ expandSubBase inBL ms r + j :=
      le_trans (expandSubBase_ge inBL ms r) (Nat.le_add_right _ _)
    obtain ⟨h1u, h2u, h3u, h4u, h5u⟩ := hpres_u (expandSubBase inBL ms r + j) (by wr_omega) (by wr_omega) (by wr_omega)
    obtain ⟨q1, q2, q3, q4, q5⟩ := hsub_p j hj
    exact ⟨by rw [h1u, q1], by rw [h2u, q2], by rw [h3u, q3], by rw [h4u, q4], by rw [h5u, q5]⟩

def refMapOptSpec (ws : ℕ) : Spec (ℕ × ℕ × ℕ × ℕ) where
  pre := fun (x, capIn, capX, off) args =>
    ⌜args = [x, capIn, capX, off] ∧ 1 < 2 ^ ws ∧ (x < capIn → off + x < 2 ^ ws)⌝
  post := fun (x, capIn, capX, off) args r =>
    ⌜args = [x, capIn, capX, off] ∧ r = (if x < capIn then off + x else capX)⌝

theorem refMapOpt_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hf : prog.procs[f]? = some refMapOpt) :
    Meets ws prog f ((refMapOptSpec ws).withCost fun _ _ => 20) := by
  sep_enter ⟨x, capIn, capX, off⟩ with h1_ws hws
  sep_words
  sep_step -- if x < capIn
  · sep_step
  · sep_step

structure RefExpandPairIn where
  ms : ℕ
  B : ℕ
  capIn : ℕ
  inPar : List ℕ
  inLeft : List ℕ
  inRight : List ℕ
  inBL : List ℕ
  inBag : List ℕ
  capX : ℕ
  xPar : List ℕ
  xLeft : List ℕ
  xRight : List ℕ
  xBL : List ℕ
  xBag : List ℕ
  t : ℕ
  nxt : ℕ

irreducible_def expandInArrays (pInPar pInLeft pInRight pInBL pInBag : ℕ)
    (inPar inLeft inRight inBL inBag : List ℕ) : Assn :=
  Assn.list pInPar inPar * Assn.list pInLeft inLeft * Assn.list pInRight inRight *
  Assn.list pInBL inBL * Assn.list pInBag inBag

irreducible_def expandOutArrays (pXPar pXLeft pXRight pXBL pXBag : ℕ)
    (xPar xLeft xRight xBL xBag : List ℕ) : Assn :=
  Assn.list pXPar xPar * Assn.list pXLeft xLeft * Assn.list pXRight xRight *
  Assn.list pXBL xBL * Assn.list pXBag xBag

def refExpandWritePairSpec (ws : ℕ) : Spec RefExpandPairIn where
  pre := fun d args =>
    ⨆ (pInPar : ℕ) (pInLeft : ℕ) (pInRight : ℕ) (pInBL : ℕ) (pInBag : ℕ)
      (pXPar : ℕ) (pXLeft : ℕ) (pXRight : ℕ) (pXBL : ℕ) (pXBag : ℕ),
      ⌜args = [d.ms, d.B, d.capIn, pInPar, pInLeft, pInRight, pInBL, pInBag,
          d.capX, pXPar, pXLeft, pXRight, pXBL, pXBag, d.t, d.nxt] ∧
        1 ≤ d.B ∧ d.t < d.ms ∧ d.ms ≤ d.capIn ∧ 2 * d.ms ≤ d.capX ∧ d.nxt < d.capX ∧
        d.inPar.length = d.capIn ∧ d.inLeft.length = d.capIn ∧ d.inRight.length = d.capIn ∧
        d.inBL.length = d.capIn ∧ d.inBag.length = d.capIn * d.B ∧
        d.xPar.length = d.capX ∧ d.xLeft.length = d.capX ∧ d.xRight.length = d.capX ∧
        d.xBL.length = d.capX ∧ d.xBag.length = d.capX * d.B ∧
        (d.inPar.getD d.t d.capIn < d.capIn → d.inPar.getD d.t d.capIn < d.ms) ∧
        (d.inLeft.getD d.t d.capIn < d.capIn → d.inLeft.getD d.t d.capIn < d.ms) ∧
        (d.inRight.getD d.t d.capIn < d.capIn → d.inRight.getD d.t d.capIn < d.ms) ∧
        d.capX * d.B + d.capIn * d.B + 2 * d.B + 64 < 2 ^ ws⌝ *
      expandInArrays pInPar pInLeft pInRight pInBL pInBag d.inPar d.inLeft d.inRight d.inBL d.inBag *
      expandOutArrays pXPar pXLeft pXRight pXBL pXBag d.xPar d.xLeft d.xRight d.xBL d.xBag
  post := fun d args blOut =>
    ⨆ (pInPar : ℕ) (pInLeft : ℕ) (pInRight : ℕ) (pInBL : ℕ) (pInBag : ℕ)
      (pXPar : ℕ) (pXLeft : ℕ) (pXRight : ℕ) (pXBL : ℕ) (pXBag : ℕ),
      let bl := d.inBL.getD d.t 0
      let parV := if d.inPar.getD d.t d.capIn < d.capIn then d.ms + d.inPar.getD d.t d.capIn else d.capX
      let leftV := if d.inLeft.getD d.t d.capIn < d.capIn then d.inLeft.getD d.t d.capIn else d.capX
      let rightV := if d.inRight.getD d.t d.capIn < d.capIn then d.inRight.getD d.t d.capIn else d.capX
      let row := flatRow d.inBag d.B d.t
      ⌜args = [d.ms, d.B, d.capIn, pInPar, pInLeft, pInRight, pInBL, pInBag,
          d.capX, pXPar, pXLeft, pXRight, pXBL, pXBag, d.t, d.nxt] ∧
        blOut = bl⌝ *
      expandInArrays pInPar pInLeft pInRight pInBL pInBag d.inPar d.inLeft d.inRight d.inBL d.inBag *
      expandOutArrays pXPar pXLeft pXRight pXBL pXBag
        ((d.xPar.set d.t parV).set (d.ms + d.t) d.t)
        ((d.xLeft.set d.t (d.ms + d.t)).set (d.ms + d.t) leftV)
        ((d.xRight.set d.t d.nxt).set (d.ms + d.t) rightV)
        ((d.xBL.set d.t bl).set (d.ms + d.t) bl)
        (flatSetRow (flatSetRow d.xBag d.B d.t row) d.B (d.ms + d.t) row)

theorem refExpandWritePair_meets {ws : ℕ} {prog : Program} {f mapOptP copyP : ℕ} {Kcopy : ℕ}
    (hf : prog.procs[f]? = some (refExpandWritePair mapOptP copyP))
    (hmap : Meets ws prog mapOptP ((refMapOptSpec ws).withCost fun _ _ => 20))
    (hcopy : Meets ws prog copyP ((copySpec ws).withCost fun x _ => Kcopy * (x.1.length + 1))) :
    Meets ws prog f ((refExpandWritePairSpec ws).withCost fun d _ =>
      2 * (Kcopy * (d.B + 1)) + 200) := by
  sep_enter d with hB_pos ht_lt hms_cap h2ms hnxt_lt hplen hllen hrlen hbllen hbaglen
    hxp hxl hxr hxbl hxbag hpar_lt hleft_lt hright_lt hws
  sep_apply (expandInArrays_def pInPar pInLeft pInRight pInBL pInBag d.inPar d.inLeft d.inRight d.inBL d.inBag)
  sep_apply (expandOutArrays_def pXPar pXLeft pXRight pXBL pXBag d.xPar d.xLeft d.xRight d.xBL d.xBag)
  sep_words
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have hcapIn_pos : 1 ≤ d.capIn := by wr_omega
  have hcapX_pos : 1 ≤ d.capX := by wr_omega
  have ht_capX : d.t < d.capX := by wr_omega
  have hmt_capX : d.ms + d.t < d.capX := by wr_omega
  have hrow_len : (flatRow d.inBag d.B d.t).length = d.B := flatRow_length hbaglen (by wr_omega)
  have hrow_x0_len : (flatRow d.xBag d.B d.t).length = d.B := flatRow_length hxbag ht_capX
  have hxbag1_len : (flatSetRow d.xBag d.B d.t (flatRow d.inBag d.B d.t)).length = d.capX * d.B :=
    flatSetRow_length hxbag hrow_len ht_capX
  have hrow_x1_len : (flatRow (flatSetRow d.xBag d.B d.t (flatRow d.inBag d.B d.t)) d.B (d.ms + d.t)).length = d.B :=
    flatRow_length hxbag1_len hmt_capX
  have hpInBag_end : pInBag + d.capIn * d.B ≤ 2 ^ ws := by
    have := hwords_5 (List.ne_nil_of_length_pos (by rw [hbaglen]; exact Nat.mul_pos hcapIn_pos hB_pos))
    rwa [hbaglen] at this
  have hpXBag_end : pXBag + d.capX * d.B ≤ 2 ^ ws := by
    have := hwords_10 (List.ne_nil_of_length_pos (by rw [hxbag]; exact Nat.mul_pos hcapX_pos hB_pos))
    rwa [hxbag] at this
  have htB_in : d.t * d.B < d.capIn * d.B := Nat.mul_lt_mul_of_pos_right (by wr_omega) hB_pos
  have htB_x : d.t * d.B < d.capX * d.B := Nat.mul_lt_mul_of_pos_right ht_capX hB_pos
  have hmtB_x : (d.ms + d.t) * d.B < d.capX * d.B := Nat.mul_lt_mul_of_pos_right hmt_capX hB_pos
  have hbl_get : d.inBL[d.t]'(by wr_omega) = d.inBL.getD d.t 0 := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
  have hp_get : d.inPar[d.t]'(by wr_omega) = d.inPar.getD d.t d.capIn := (List.getD_eq_getElem _ d.capIn (by wr_omega)).symm
  have hl_get : d.inLeft[d.t]'(by wr_omega) = d.inLeft.getD d.t d.capIn := (List.getD_eq_getElem _ d.capIn (by wr_omega)).symm
  have hr_get : d.inRight[d.t]'(by wr_omega) = d.inRight.getD d.t d.capIn := (List.getD_eq_getElem _ d.capIn (by wr_omega)).symm
  sep_step -- bl := mem[pInBL + t]
  rw [hbl_get] at hbl; subst bl
  sep_step -- p := mem[pInPar + t]
  rw [hp_get] at hp; subst p
  sep_step from (d.inPar.getD d.t d.capIn, d.capIn, d.capX, d.ms) -- pv := mapOptP(...)
  subst pv
  sep_step -- mem[pXPar + t] := pv
  sep_step -- mem[pXLeft + t] := ms + t
  sep_step -- mem[pXRight + t] := nxt
  sep_step -- mem[pXBL + t] := bl
  obtain ⟨Fdst, hFdst_eq, hFdst_set⟩ := flatRow_focus_copy pXBag ht_capX hxbag
  have hsrc_split := assn_flat_split_row pInBag hbaglen (by wr_omega : d.t < d.capIn)
  sep_apply hFdst_eq; sep_apply hsrc_split
  sep_step from (flatRow d.inBag d.B d.t, flatRow d.xBag d.B d.t)
  sep_apply (hFdst_set (flatRow d.inBag d.B d.t) hrow_len); sep_apply hsrc_split.symm
  sep_step -- copyNode := ms + t
  subst copyNode
  sep_step -- mem[pXPar + copyNode] := t
  sep_step -- l := mem[pInLeft + t]
  rw [hl_get] at hl; subst l
  sep_step from (d.inLeft.getD d.t d.capIn, d.capIn, d.capX, 0) -- lv := mapOptP(...)
  subst lv
  have hlv0 : (if d.inLeft.getD d.t d.capIn < d.capIn then 0 + d.inLeft.getD d.t d.capIn else d.capX) =
      (if d.inLeft.getD d.t d.capIn < d.capIn then d.inLeft.getD d.t d.capIn else d.capX) := by simp
  rw [hlv0]
  sep_step -- mem[pXLeft + copyNode] := lv
  sep_step -- r := mem[pInRight + t]
  rw [hr_get] at hr; subst r
  sep_step from (d.inRight.getD d.t d.capIn, d.capIn, d.capX, 0) -- rv := mapOptP(...)
  subst rv
  have hrv0 : (if d.inRight.getD d.t d.capIn < d.capIn then 0 + d.inRight.getD d.t d.capIn else d.capX) =
      (if d.inRight.getD d.t d.capIn < d.capIn then d.inRight.getD d.t d.capIn else d.capX) := by simp
  rw [hrv0]
  sep_step -- mem[pXRight + copyNode] := rv
  sep_step -- mem[pXBL + copyNode] := bl
  obtain ⟨Fdst2, hFdst2_eq, hFdst2_set⟩ := flatRow_focus_copy pXBag hmt_capX hxbag1_len
  have hsrc_split2 := assn_flat_split_row pInBag hbaglen (by wr_omega : d.t < d.capIn)
  sep_apply hFdst2_eq; sep_apply hsrc_split2
  sep_step from (flatRow d.inBag d.B d.t, flatRow (flatSetRow d.xBag d.B d.t (flatRow d.inBag d.B d.t)) d.B (d.ms + d.t))
  sep_apply (hFdst2_set (flatRow d.inBag d.B d.t) hrow_len); sep_apply hsrc_split2.symm
  sep_apply (expandInArrays_def pInPar pInLeft pInRight pInBL pInBag d.inPar d.inLeft d.inRight d.inBL d.inBag).symm
  sep_apply (expandOutArrays_def pXPar pXLeft pXRight pXBL pXBag
    ((d.xPar.set d.t (if d.inPar.getD d.t d.capIn < d.capIn then d.ms + d.inPar.getD d.t d.capIn else d.capX)).set (d.ms + d.t) d.t)
    ((d.xLeft.set d.t (d.ms + d.t)).set (d.ms + d.t) (if d.inLeft.getD d.t d.capIn < d.capIn then d.inLeft.getD d.t d.capIn else d.capX))
    ((d.xRight.set d.t d.nxt).set (d.ms + d.t) (if d.inRight.getD d.t d.capIn < d.capIn then d.inRight.getD d.t d.capIn else d.capX))
    ((d.xBL.set d.t (d.inBL.getD d.t 0)).set (d.ms + d.t) (d.inBL.getD d.t 0))
    (flatSetRow (flatSetRow d.xBag d.B d.t (flatRow d.inBag d.B d.t)) d.B (d.ms + d.t) (flatRow d.inBag d.B d.t))).symm
  sep_step -- return bl
  rw [hrow_len]; push_cast; wr_omega

private lemma block_eq_iSup_exp (p n : ℕ) :
    Assn.block p n = ⨆ l : List ℕ, ⌜l.length = n⌝ * Assn.list p l := rfl

structure RefExpandStepIn where
  d : RefExpandAllIn
  xPar : List ℕ
  xLeft : List ℕ
  xRight : List ℕ
  xBL : List ℕ
  xBag : List ℕ
  subBase : List ℕ
  t : ℕ

irreducible_def expandHeap
    (pInPar pInLeft pInRight pInBL pInBag pXPar pXLeft pXRight pXBL pXBag pSubBase pMasks pSubDep : ℕ)
    (ms B t : ℕ)
    (inPar inLeft inRight inBL inBag xPar xLeft xRight xBL xBag subBase : List ℕ) : Assn :=
  expandInArrays pInPar pInLeft pInRight pInBL pInBag inPar inLeft inRight inBL inBag *
  expandOutArrays pXPar pXLeft pXRight pXBL pXBag xPar xLeft xRight xBL xBag *
  Assn.list pSubBase subBase * Assn.block (pSubBase + t) (ms - t) *
  Assn.block pMasks (2 ^ (B + 1) - 1) * Assn.block pSubDep (2 ^ (B + 1) - 1)

def refExpandOneStepSpec (ws : ℕ) : Spec RefExpandStepIn where
  pre := fun s args =>
    ⨆ (pInPar : ℕ) (pInLeft : ℕ) (pInRight : ℕ) (pInBL : ℕ) (pInBag : ℕ)
      (pXPar : ℕ) (pXLeft : ℕ) (pXRight : ℕ) (pXBL : ℕ) (pXBag : ℕ)
      (pSubBase : ℕ) (pMasks : ℕ) (pSubDep : ℕ),
      let d := s.d
      ⌜args = [d.ms, d.B, d.capIn, pInPar, pInLeft, pInRight, pInBL, pInBag,
          d.capX, pXPar, pXLeft, pXRight, pXBL, pXBag, pSubBase, pMasks, pSubDep,
          s.t, expandSubBase d.inBL d.ms s.t] ∧
        1 ≤ d.B ∧ s.t < d.ms ∧ d.ms ≤ d.capIn ∧
        d.inPar.length = d.capIn ∧ d.inLeft.length = d.capIn ∧ d.inRight.length = d.capIn ∧
        d.inBL.length = d.capIn ∧ d.inBag.length = d.capIn * d.B ∧
        (∀ r < d.ms, d.inBL.getD r 0 ≤ d.B) ∧
        (∀ r < d.ms, d.inPar.getD r d.capIn < d.capIn → d.inPar.getD r d.capIn < d.ms) ∧
        (∀ r < d.ms, d.inLeft.getD r d.capIn < d.capIn → d.inLeft.getD r d.capIn < d.ms) ∧
        (∀ r < d.ms, d.inRight.getD r d.capIn < d.capIn → d.inRight.getD r d.capIn < d.ms) ∧
        2 * d.ms + d.ms * (2 ^ (d.B + 1) - 1) ≤ d.capX ∧
        d.capX * d.B + d.capIn * d.B + 2 ^ (d.B + 1) + 2 * d.B + 64 < 2 ^ ws ∧
        pSubBase + d.ms ≤ 2 ^ ws ∧
        pMasks + (2 ^ (d.B + 1) - 1) ≤ 2 ^ ws ∧
        pSubDep + (2 ^ (d.B + 1) - 1) ≤ 2 ^ ws ∧
        ExpandAllInv d.ms d.B d.capIn d.capX d.inPar d.inLeft d.inRight d.inBL d.inBag
          s.xPar s.xLeft s.xRight s.xBL s.xBag s.subBase s.t⌝ *
      expandHeap pInPar pInLeft pInRight pInBL pInBag pXPar pXLeft pXRight pXBL pXBag
        pSubBase pMasks pSubDep d.ms d.B s.t
        d.inPar d.inLeft d.inRight d.inBL d.inBag s.xPar s.xLeft s.xRight s.xBL s.xBag s.subBase
  post := fun s args nxtOut =>
    ⨆ (pInPar : ℕ) (pInLeft : ℕ) (pInRight : ℕ) (pInBL : ℕ) (pInBag : ℕ)
      (pXPar : ℕ) (pXLeft : ℕ) (pXRight : ℕ) (pXBL : ℕ) (pXBag : ℕ)
      (pSubBase : ℕ) (pMasks : ℕ) (pSubDep : ℕ)
      (xPar' : List ℕ) (xLeft' : List ℕ) (xRight' : List ℕ) (xBL' : List ℕ) (xBag' : List ℕ),
      let d := s.d
      ⌜args = [d.ms, d.B, d.capIn, pInPar, pInLeft, pInRight, pInBL, pInBag,
          d.capX, pXPar, pXLeft, pXRight, pXBL, pXBag, pSubBase, pMasks, pSubDep,
          s.t, expandSubBase d.inBL d.ms s.t] ∧
        nxtOut = expandSubBase d.inBL d.ms (s.t + 1) ∧
        ExpandAllInv d.ms d.B d.capIn d.capX d.inPar d.inLeft d.inRight d.inBL d.inBag
          xPar' xLeft' xRight' xBL' xBag' (s.subBase ++ [expandSubBase d.inBL d.ms s.t]) (s.t + 1)⌝ *
      expandHeap pInPar pInLeft pInRight pInBL pInBag pXPar pXLeft pXRight pXBL pXBag
        pSubBase pMasks pSubDep d.ms d.B (s.t + 1)
        d.inPar d.inLeft d.inRight d.inBL d.inBag xPar' xLeft' xRight' xBL' xBag'
        (s.subBase ++ [expandSubBase d.inBL d.ms s.t])

def buildSubCost (Kbuild : ℕ) (dSub : RefBuildSubsetIn) : ℕ :=
  Kbuild * ((2 ^ (dSub.srcBag.length + 1) - 1) * (dSub.srcBag.length + 1) + 1)

structure RefExpandCallSubIn where
  t : ℕ
  capIn : ℕ
  inBag : List ℕ
  bl : ℕ
  B : ℕ
  capX : ℕ
  base : ℕ
  xPar : List ℕ
  xLeft : List ℕ
  xRight : List ℕ
  xBL : List ℕ
  xBag : List ℕ

def callSubCost (Kbuild : ℕ) (c : RefExpandCallSubIn) : ℕ :=
  Kbuild * ((2 ^ (c.B + 1) - 1) * (c.B + 1) + 1) + 40

def refExpandCallSubSpec (ws : ℕ) : Spec RefExpandCallSubIn where
  pre := fun c args =>
    ⨆ (pInBag : ℕ) (pXPar : ℕ) (pXLeft : ℕ) (pXRight : ℕ) (pXBL : ℕ) (pXBag : ℕ)
      (pMasks : ℕ) (pSubDep : ℕ),
      ⌜args = [c.t, pInBag, c.bl, c.B, c.capX, pXPar, pXLeft, pXRight, pXBL, pXBag, pMasks, pSubDep, c.base] ∧
        1 ≤ c.B ∧ c.t < c.capIn ∧ c.t ≤ c.capX ∧ c.bl ≤ c.B ∧
        c.inBag.length = c.capIn * c.B ∧
        c.xPar.length = c.capX ∧ c.xLeft.length = c.capX ∧ c.xRight.length = c.capX ∧
        c.xBL.length = c.capX ∧ c.xBag.length = c.capX * c.B ∧
        c.base + (2 ^ (c.bl + 1) - 1) ≤ c.capX ∧
        c.capX * c.B + c.capIn * c.B + 2 ^ (c.B + 1) + 2 * c.B + 64 < 2 ^ ws ∧
        pMasks + (2 ^ (c.B + 1) - 1) ≤ 2 ^ ws ∧
        pSubDep + (2 ^ (c.B + 1) - 1) ≤ 2 ^ ws⌝ *
      Assn.list pInBag c.inBag *
      expandOutArrays pXPar pXLeft pXRight pXBL pXBag c.xPar c.xLeft c.xRight c.xBL c.xBag *
      Assn.block pMasks (2 ^ (c.B + 1) - 1) * Assn.block pSubDep (2 ^ (c.B + 1) - 1)
  post := fun c args nxtOut =>
    ⨆ (pInBag : ℕ) (pXPar : ℕ) (pXLeft : ℕ) (pXRight : ℕ) (pXBL : ℕ) (pXBag : ℕ)
      (pMasks : ℕ) (pSubDep : ℕ)
      (parF : List ℕ) (leftF : List ℕ) (rightF : List ℕ) (blF : List ℕ) (bagF : List ℕ),
      ⌜args = [c.t, pInBag, c.bl, c.B, c.capX, pXPar, pXLeft, pXRight, pXBL, pXBag, pMasks, pSubDep, c.base] ∧
        nxtOut = c.base + (2 ^ (c.bl + 1) - 1) ∧
        ∃ masksF depF,
          BuildSubsetInv c.t c.bl c.B c.capX c.base ((flatRow c.inBag c.B c.t).take c.bl)
            c.xPar c.xLeft c.xRight c.xBL c.xBag parF leftF rightF blF bagF masksF depF
            (2 ^ (c.bl + 1) - 1)⌝ *
      Assn.list pInBag c.inBag *
      expandOutArrays pXPar pXLeft pXRight pXBL pXBag parF leftF rightF blF bagF *
      Assn.block pMasks (2 ^ (c.B + 1) - 1) * Assn.block pSubDep (2 ^ (c.B + 1) - 1)

theorem refExpandCallSub_meets {ws : ℕ} {prog : Program} {f buildSubP Kbuild : ℕ}
    (hf : prog.procs[f]? = some (refExpandCallSub buildSubP))
    (hbuild : Meets ws prog buildSubP ((refBuildSubsetSubtreeSpec ws).withCost fun dSub _ =>
      buildSubCost Kbuild dSub)) :
    Meets ws prog f ((refExpandCallSubSpec ws).withCost fun c _ => callSubCost Kbuild c) := by
  sep_enter c with hB_pos ht_in ht_capX hbl_B hbag_len hpL hlL hrL hblL hbagL hbase_end hws hpM_end hpD_end
  wr_set szT := 2 ^ (c.bl + 1) - 1
  wr_set szB := 2 ^ (c.B + 1) - 1
  have hpow_le : 2 ^ (c.bl + 1) ≤ 2 ^ (c.B + 1) := Nat.pow_le_pow_right (by decide) (by wr_omega)
  have hpow_t_pos : 1 ≤ 2 ^ (c.bl + 1) := Nat.two_pow_pos _
  have hsz_le : szT ≤ szB := by wr_omega
  have hM_sp : Assn.block pMasks szB = Assn.block pMasks szT * Assn.block (pMasks + szT) (szB - szT) := by
    rw [← Assn.block_add]; congr 1; wr_omega
  have hD_sp : Assn.block pSubDep szB = Assn.block pSubDep szT * Assn.block (pSubDep + szT) (szB - szT) := by
    rw [← Assn.block_add]; congr 1; wr_omega
  sep_apply hM_sp; sep_apply hD_sp
  sep_apply (expandOutArrays_def pXPar pXLeft pXRight pXBL pXBag c.xPar c.xLeft c.xRight c.xBL c.xBag)
  sep_words
  obtain ⟨Fsrc, hFsrc⟩ := flatRow_focus_src_prefix pInBag ht_in hbag_len hbl_B
  sep_apply hFsrc
  obtain ⟨src2, hsrc2⟩ : ∃ v, v = (flatRow c.inBag c.B c.t).take c.bl := ⟨_, rfl⟩
  have hsrc2_len : src2.length = c.bl := by
    rw [hsrc2, List.length_take, flatRow_length hbag_len ht_in]; wr_omega
  rw [← hsrc2]
  have hM_len : Assn.block pMasks szT = Assn.block pMasks (2 ^ (src2.length + 1) - 1) := by rw [hsrc2_len]
  have hD_len : Assn.block pSubDep szT = Assn.block pSubDep (2 ^ (src2.length + 1) - 1) := by rw [hsrc2_len]
  sep_apply hM_len; sep_apply hD_len
  wr_set Fsub : Assn :=
    flatFrameAtom Fsrc * Assn.block (pMasks + szT) (szB - szT) * Assn.block (pSubDep + szT) (szB - szT)
  sep_apply (show flatFrameAtom Fsrc * Assn.block (pMasks + szT) (szB - szT) * Assn.block (pSubDep + szT) (szB - szT) =
    flatFrameAtom Fsub from (flatFrameAtom_def _).symm)
  have htB_in : c.t * c.B < c.capIn * c.B := Nat.mul_lt_mul_of_pos_right ht_in hB_pos
  have hpInBag_end : pInBag + c.capIn * c.B ≤ 2 ^ ws := by
    have := ‹c.inBag ≠ [] → pInBag + c.inBag.length ≤ 2 ^ ws›
      (List.ne_nil_of_length_pos (by rw [hbag_len]; exact Nat.mul_pos (by wr_omega) hB_pos))
    rwa [hbag_len] at this
  have hcall_ws : c.capX * c.B + 2 ^ (src2.length + 1) + 2 * c.B + 64 < 2 ^ ws := by rw [hsrc2_len]; wr_omega
  have hbase_sz2 : c.base + (2 ^ (src2.length + 1) - 1) ≤ c.capX := by rw [hsrc2_len]; exact hbase_end
  have hpM_sz2 : pMasks + (2 ^ (src2.length + 1) - 1) ≤ 2 ^ ws := by rw [hsrc2_len]; wr_omega
  have hpD_sz2 : pSubDep + (2 ^ (src2.length + 1) - 1) ≤ 2 ^ ws := by rw [hsrc2_len]; wr_omega
  sep_step from (⟨c.t, src2, c.B, c.capX, c.base, c.xPar, c.xLeft, c.xRight, c.xBL, c.xBag⟩ : RefBuildSubsetIn)
  sep_apply (flatFrameAtom_def Fsub)
  dsimp only [Fsub]
  sep_apply hM_len.symm; sep_apply hD_len.symm
  rw [hsrc2]
  sep_apply hFsrc.symm; sep_apply hM_sp.symm; sep_apply hD_sp.symm
  sep_apply (expandOutArrays_def pXPar pXLeft pXRight pXBL pXBag parF leftF rightF blF bagF).symm
  have hbuild_le : buildSubCost Kbuild ⟨c.t, src2, c.B, c.capX, c.base,
        c.xPar, c.xLeft, c.xRight, c.xBL, c.xBag⟩ ≤
      Kbuild * ((2 ^ (c.B + 1) - 1) * (c.B + 1) + 1) := by
    unfold buildSubCost; dsimp only; rw [hsrc2_len]
    apply Nat.mul_le_mul_left
    have hmul : szT * (c.bl + 1) ≤ szB * (c.B + 1) := Nat.mul_le_mul hsz_le (by wr_omega)
    dsimp only [szT, szB] at hmul; wr_omega
  have hcost_u : callSubCost Kbuild c = Kbuild * ((2 ^ (c.B + 1) - 1) * (c.B + 1) + 1) + 40 := rfl
  have hsub_inv_post : ∃ masksF depF,
      BuildSubsetInv c.t c.bl c.B c.capX c.base ((flatRow c.inBag c.B c.t).take c.bl)
        c.xPar c.xLeft c.xRight c.xBL c.xBag parF leftF rightF blF bagF masksF depF
        (2 ^ (c.bl + 1) - 1) := by
    rw [← hsrc2, ← hsrc2_len]; assumption
  have hnxt2_eq : nxt2 = c.base + (2 ^ (c.bl + 1) - 1) := by rw [hnxt2, hsrc2_len]
  subst nxt2
  rw [hsrc2] at hbuild_le
  clear hsrc2 hcall_ws hbase_sz2 hpM_sz2 hpD_sz2
  sep_step -- return nxt2

def expandOneStepCost (Kcopy Kbuild : ℕ) (s : RefExpandStepIn) : ℕ :=
  2 * (Kcopy * (s.d.B + 1)) + Kbuild * ((2 ^ (s.d.B + 1) - 1) * (s.d.B + 1) + 1) + 320

theorem refExpandOneStep_meets {ws : ℕ} {prog : Program} {f writePairP callSubP : ℕ}
    {Kcopy Kbuild : ℕ}
    (hf : prog.procs[f]? = some (refExpandOneStep writePairP callSubP))
    (hwp : Meets ws prog writePairP ((refExpandWritePairSpec ws).withCost fun dPair _ =>
      2 * (Kcopy * (dPair.B + 1)) + 200))
    (hcall : Meets ws prog callSubP ((refExpandCallSubSpec ws).withCost fun c _ =>
      callSubCost Kbuild c)) :
    Meets ws prog f ((refExpandOneStepSpec ws).withCost fun s _ =>
      expandOneStepCost Kcopy Kbuild s) := by
  sep_enter s with hB_pos ht_lt hms_cap hplen hllen hrlen hbllen hbaglen hbl_all
    hpar_lt hleft_lt hright_lt hcapX_ge hws hpSB_end hpM_end hpD_end hinv_full
  have hinv_c := hinv_full
  rcases hinv_c with ⟨hpL, hlL, hrL, hblL, hbagL, hsbL, hprev_unused⟩
  clear hprev_unused
  wr_set d := s.d
  wr_set t := s.t
  have hpowB_pos : 1 ≤ 2 ^ (d.B + 1) - 1 := by
    have : 2 ≤ 2 ^ (d.B + 1) := by have := Nat.two_pow_pos d.B; rw [Nat.pow_succ]; wr_omega
    wr_omega
  have hbase_le : expandSubBase d.inBL d.ms t ≤ 2 * d.ms + t * (2 ^ (d.B + 1) - 1) :=
    expandSubBase_le d.inBL d.ms d.B hbl_all t (by wr_omega)
  have hbase_lt_capX : expandSubBase d.inBL d.ms t < d.capX := by
    have h1 : (t + 1) * (2 ^ (d.B + 1) - 1) ≤ d.ms * (2 ^ (d.B + 1) - 1) := Nat.mul_le_mul_right _ (by wr_omega)
    have h2 : (t + 1) * (2 ^ (d.B + 1) - 1) = t * (2 ^ (d.B + 1) - 1) + (2 ^ (d.B + 1) - 1) := by ring
    wr_omega
  have hbl_t : d.inBL.getD t 0 ≤ d.B := hbl_all t ht_lt
  have hpow_le : 2 ^ (d.inBL.getD t 0 + 1) ≤ 2 ^ (d.B + 1) := Nat.pow_le_pow_right (by decide) (by wr_omega)
  have hpow_t_pos : 1 ≤ 2 ^ (d.inBL.getD t 0 + 1) := Nat.two_pow_pos _
  have hbase_end : expandSubBase d.inBL d.ms t + (2 ^ (d.inBL.getD t 0 + 1) - 1) ≤ d.capX := by
    have h1 : (t + 1) * (2 ^ (d.B + 1) - 1) ≤ d.ms * (2 ^ (d.B + 1) - 1) := Nat.mul_le_mul_right _ (by wr_omega)
    have h2 : (t + 1) * (2 ^ (d.B + 1) - 1) = t * (2 ^ (d.B + 1) - 1) + (2 ^ (d.B + 1) - 1) := by ring
    wr_omega
  have hpar_t := hpar_lt t ht_lt
  have hleft_t := hleft_lt t ht_lt
  have hright_t := hright_lt t ht_lt
  sep_apply (expandHeap_def pInPar pInLeft pInRight pInBL pInBag pXPar pXLeft pXRight pXBL pXBag
    pSubBase pMasks pSubDep d.ms d.B t d.inPar d.inLeft d.inRight d.inBL d.inBag
    s.xPar s.xLeft s.xRight s.xBL s.xBag s.subBase)
  sep_step from (⟨d.ms, d.B, d.capIn, d.inPar, d.inLeft, d.inRight, d.inBL, d.inBag,
    d.capX, s.xPar, s.xLeft, s.xRight, s.xBL, s.xBag, t, expandSubBase d.inBL d.ms t⟩ : RefExpandPairIn)
  subst bl
  wr_set blT := d.inBL.getD t 0
  obtain ⟨par2, hpar2⟩ : ∃ v, v = (s.xPar.set t (if d.inPar.getD t d.capIn < d.capIn then d.ms + d.inPar.getD t d.capIn else d.capX)).set (d.ms + t) t := ⟨_, rfl⟩
  obtain ⟨left2, hleft2⟩ : ∃ v, v = (s.xLeft.set t (d.ms + t)).set (d.ms + t) (if d.inLeft.getD t d.capIn < d.capIn then d.inLeft.getD t d.capIn else d.capX) := ⟨_, rfl⟩
  obtain ⟨right2, hright2⟩ : ∃ v, v = (s.xRight.set t (expandSubBase d.inBL d.ms t)).set (d.ms + t) (if d.inRight.getD t d.capIn < d.capIn then d.inRight.getD t d.capIn else d.capX) := ⟨_, rfl⟩
  obtain ⟨bl2, hbl2⟩ : ∃ v, v = (s.xBL.set t blT).set (d.ms + t) blT := ⟨_, rfl⟩
  obtain ⟨bag2, hbag2⟩ : ∃ v, v = flatSetRow (flatSetRow s.xBag d.B t (flatRow d.inBag d.B t)) d.B (d.ms + t) (flatRow d.inBag d.B t) := ⟨_, rfl⟩
  rw [← hpar2, ← hleft2, ← hright2, ← hbl2, ← hbag2]
  sep_apply (block_pop_one_exp (pSubBase + t) (d.ms - t) (by wr_omega))
  sep_step -- mem[pSubBase + t] := nxt
  have hSB_m : Assn.list pSubBase s.subBase * Assn.list (pSubBase + t) [expandSubBase d.inBL d.ms t] =
      Assn.list pSubBase (s.subBase ++ [expandSubBase d.inBL d.ms t]) := by rw [Assn.list_append, hsbL]
  sep_apply hSB_m
  sep_apply (expandInArrays_def pInPar pInLeft pInRight pInBL pInBag d.inPar d.inLeft d.inRight d.inBL d.inBag)
  have hrow_len : (flatRow d.inBag d.B t).length = d.B := flatRow_length hbaglen (by wr_omega)
  have hpar2_len : par2.length = d.capX := by rw [hpar2]; simp [hpL]
  have hleft2_len : left2.length = d.capX := by rw [hleft2]; simp [hlL]
  have hright2_len : right2.length = d.capX := by rw [hright2]; simp [hrL]
  have hbl2_len : bl2.length = d.capX := by rw [hbl2]; simp [hblL]
  have hbag2_len : bag2.length = d.capX * d.B := by
    rw [hbag2]
    exact flatSetRow_length (flatSetRow_length hbagL hrow_len (by wr_omega)) hrow_len (by wr_omega)
  sep_step from (⟨t, d.capIn, d.inBag, blT, d.B, d.capX, expandSubBase d.inBL d.ms t,
    par2, left2, right2, bl2, bag2⟩ : RefExpandCallSubIn)
  sep_apply (expandInArrays_def pInPar pInLeft pInRight pInBL pInBag d.inPar d.inLeft d.inRight d.inBL d.inBag).symm
  sep_apply (expandHeap_def pInPar pInLeft pInRight pInBL pInBag pXPar pXLeft pXRight pXBL pXBag
    pSubBase pMasks pSubDep d.ms d.B (t + 1) d.inPar d.inLeft d.inRight d.inBL d.inBag
    parF leftF rightF blF bagF (s.subBase ++ [expandSubBase d.inBL d.ms t])).symm
  have hsub_inv_ex : ∃ masksF depF,
      BuildSubsetInv t blT d.B d.capX (expandSubBase d.inBL d.ms t)
        ((flatRow d.inBag d.B t).take blT)
        par2 left2 right2 bl2 bag2 parF leftF rightF blF bagF masksF depF
        (2 ^ (blT + 1) - 1) := by assumption
  obtain ⟨masksF, depF, hsub_inv⟩ := hsub_inv_ex
  rw [hpar2, hleft2, hright2, hbl2, hbag2] at hsub_inv
  have hinv' := expandAllInv_step hinv_full ht_lt hms_cap hbllen hbaglen hbl_t hbase_end rfl rfl rfl hsub_inv
  have hnxt_eq : nxt2 = expandSubBase d.inBL d.ms (t + 1) := by rw [hnxt2]; rfl
  subst nxt2
  have hcall_u : callSubCost Kbuild ⟨t, d.capIn, d.inBag, blT, d.B, d.capX, expandSubBase d.inBL d.ms t,
      par2, left2, right2, bl2, bag2⟩ = Kbuild * ((2 ^ (d.B + 1) - 1) * (d.B + 1) + 1) + 40 := rfl
  have hcost_u : expandOneStepCost Kcopy Kbuild s =
      2 * (Kcopy * (d.B + 1)) + Kbuild * ((2 ^ (d.B + 1) - 1) * (d.B + 1) + 1) + 320 := rfl
  clear hinv_full hsub_inv hpar2 hleft2 hright2 hbl2 hbag2
  sep_step -- return nxt2

private structure ExpandLoopSt where
  t : ℕ
  xPar : List ℕ
  xLeft : List ℕ
  xRight : List ℕ
  xBL : List ℕ
  xBag : List ℕ
  subBase : List ℕ

theorem refExpandAllSubsets_meets {ws : ℕ} {prog : Program} {f oneStepP : ℕ}
    {Kcopy Kbuild : ℕ}
    (hf : prog.procs[f]? = some (refExpandAllSubsets oneStepP))
    (hstep : Meets ws prog oneStepP ((refExpandOneStepSpec ws).withCost fun s _ =>
      expandOneStepCost Kcopy Kbuild s)) :
    Meets ws prog f ((refExpandAllSubsetsSpec ws).withCost fun d _ =>
      d.ms * (2 * (Kcopy * (d.B + 1)) + Kbuild * ((2 ^ (d.B + 1) - 1) * (d.B + 1) + 1) + 360) + 60) := by
  sep_enter d with hB_pos hms_cap hplen hllen hrlen hbllen hbaglen hbl_all hpar_lt hleft_lt hright_lt
    hcapX_ge hws hpSB_end hpM_end hpD_end
  sep_apply (block_eq_iSup_exp pXPar d.capX)
  sep_apply (block_eq_iSup_exp pXLeft d.capX)
  sep_apply (block_eq_iSup_exp pXRight d.capX)
  sep_apply (block_eq_iSup_exp pXBL d.capX)
  sep_apply (block_eq_iSup_exp pXBag (d.capX * d.B))
  sep_words
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  wr_set stepC := 2 * (Kcopy * (d.B + 1)) + Kbuild * ((2 ^ (d.B + 1) - 1) * (d.B + 1) + 1) + 360 with hsc_def
  sep_apply (show Assn.block pSubBase d.ms =
    Assn.list pSubBase ([] : List ℕ) * Assn.block (pSubBase + 0) (d.ms - 0) from by simp)
  sep_apply (expandInArrays_def pInPar pInLeft pInRight pInBL pInBag d.inPar d.inLeft d.inRight d.inBL d.inBag).symm
  sep_apply (expandOutArrays_def pXPar pXLeft pXRight pXBL pXBag l l_1 l_2 l_3 l_4).symm
  sep_apply (expandHeap_def pInPar pInLeft pInRight pInBL pInBag pXPar pXLeft pXRight pXBL pXBag
    pSubBase pMasks pSubDep d.ms d.B 0 d.inPar d.inLeft d.inRight d.inBL d.inBag l l_1 l_2 l_3 l_4 []).symm
  have hinv0 : ExpandAllInv d.ms d.B d.capIn d.capX d.inPar d.inLeft d.inRight d.inBL d.inBag
      l l_1 l_2 l_3 l_4 [] 0 :=
    ⟨by assumption, by assumption, by assumption, by assumption, by assumption, rfl, fun _ hr => by wr_omega⟩
  sep_step -- nxt := 2 * ms
  sep_step -- t := 0
  sep_while (fun st : ExpandLoopSt =>
    (⟨[d.ms, d.B, d.capIn, d.rootIn, pInPar, pInLeft, pInRight, pInBL, pInBag,
        d.capX, pXPar, pXLeft, pXRight, pXBL, pXBag, pSubBase, pMasks, pSubDep,
        expandSubBase d.inBL d.ms st.t, st.t],
      st.t ≤ d.ms ∧ ExpandAllInv d.ms d.B d.capIn d.capX d.inPar d.inLeft d.inRight d.inBL d.inBag
        st.xPar st.xLeft st.xRight st.xBL st.xBag st.subBase st.t,
      ((d.ms : ℤ) - (st.t : ℤ)) * (stepC : ℤ) + 14,
      [expandHeap pInPar pInLeft pInRight pInBL pInBag pXPar pXLeft pXRight pXBL pXBag
        pSubBase pMasks pSubDep d.ms d.B st.t
        d.inPar d.inLeft d.inRight d.inBL d.inBag st.xPar st.xLeft st.xRight st.xBL st.xBag st.subBase]⟩ : SInv))
    (fun st => d.ms - st.t)
    from (⟨0, l, l_1, l_2, l_3, l_4, []⟩ : ExpandLoopSt)
    with ⟨t, xPar, xLeft, xRight, xBL, xBag, subBase⟩
  · have ht_lt : t < d.ms := by wr_omega
    have hstep_split : ((d.ms : ℤ) - (t : ℤ)) * (stepC : ℤ) =
        ((d.ms : ℤ) - ((t + 1 : ℕ) : ℤ)) * (stepC : ℤ) + (stepC : ℤ) := by push_cast; ring
    have hstep_c : expandOneStepCost Kcopy Kbuild ⟨d, xPar, xLeft, xRight, xBL, xBag, subBase, t⟩ + 40 = stepC := by
      simp only [expandOneStepCost, hsc_def]
    sep_step from (⟨d, xPar, xLeft, xRight, xBL, xBag, subBase, t⟩ : RefExpandStepIn)
    subst nxt
    sep_step -- t := t + 1
    refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ (⟨t + 1, xPar', xLeft', xRight', xBL', xBag',
      subBase ++ [expandSubBase d.inBL d.ms t]⟩ : ExpandLoopSt)) le_rfl)
    have hcr : (0 : ℤ) ≤ ((d.ms : ℤ) - (t : ℤ)) * (stepC : ℤ) + 14 - 4 -
        ↑(expandOneStepCost Kcopy Kbuild ⟨d, xPar, xLeft, xRight, xBL, xBag, subBase, t⟩) - 25 -
        (((d.ms : ℤ) - ((t + 1 : ℕ) : ℤ)) * (stepC : ℤ) + 14) := by
      have hsc_z : (stepC : ℤ) = ↑(expandOneStepCost Kcopy Kbuild ⟨d, xPar, xLeft, xRight, xBL, xBag, subBase, t⟩) + 40 := by
        rw [← hstep_c]; push_cast; ring
      rw [hstep_split, hsc_z]; wr_omega
    have h1 : ($ (((d.ms : ℤ) - (t : ℤ)) * (stepC : ℤ) + 14 - 4 -
          ↑(expandOneStepCost Kcopy Kbuild ⟨d, xPar, xLeft, xRight, xBL, xBag, subBase, t⟩) - 25) : Assn) ≤
        ($ (((d.ms : ℤ) - ((t + 1 : ℕ) : ℤ)) * (stepC : ℤ) + 14) : Assn) * Assn.gc := by
      have heq : ((d.ms : ℤ) - (t : ℤ)) * (stepC : ℤ) + 14 - 4 -
            ↑(expandOneStepCost Kcopy Kbuild ⟨d, xPar, xLeft, xRight, xBL, xBag, subBase, t⟩) - 25 =
          (((d.ms : ℤ) - ((t + 1 : ℕ) : ℤ)) * (stepC : ℤ) + 14) +
          ((((d.ms : ℤ) - (t : ℤ)) * (stepC : ℤ) + 14 - 4 -
            ↑(expandOneStepCost Kcopy Kbuild ⟨d, xPar, xLeft, xRight, xBL, xBag, subBase, t⟩) - 25) -
           (((d.ms : ℤ) - ((t + 1 : ℕ) : ℤ)) * (stepC : ℤ) + 14)) := by ring
      rw [heq, Assn.credits_add]
      exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc hcr)
    have hlt_m : d.ms - (t + 1) < d.ms - t := by wr_omega
    have hle_t : t + 1 ≤ d.ms := by wr_omega
    have hinv'' : ExpandAllInv d.ms d.B d.capIn d.capX d.inPar d.inLeft d.inRight d.inBL d.inBag
        xPar' xLeft' xRight' xBL' xBag' (subBase ++ [expandSubBase d.inBL d.ms t]) (t + 1) := by assumption
    simp only [hlt_m, hle_t, hinv'', and_self, Assn.pure_true, one_mul]
    calc _ ≤ ($ (((d.ms : ℤ) - ((t + 1 : ℕ) : ℤ)) * (stepC : ℤ) + 14) * Assn.gc) * _ :=
            Assn.mul_le_mul_of_le h1 le_rfl
      _ = _ := by ac_rfl
  · have hteq : t = d.ms := by wr_omega
    subst hteq
    have hmX_le : expandSubBase d.inBL d.ms d.ms ≤ d.capX :=
      le_trans (expandSubBase_le d.inBL d.ms d.B hbl_all d.ms le_rfl) hcapX_ge
    sep_apply (expandHeap_def pInPar pInLeft pInRight pInBL pInBag pXPar pXLeft pXRight pXBL pXBag
      pSubBase pMasks pSubDep d.ms d.B d.ms d.inPar d.inLeft d.inRight d.inBL d.inBag xPar xLeft xRight xBL xBag subBase)
    sep_apply (expandInArrays_def pInPar pInLeft pInRight pInBL pInBag d.inPar d.inLeft d.inRight d.inBL d.inBag)
    sep_apply (expandOutArrays_def pXPar pXLeft pXRight pXBL pXBag xPar xLeft xRight xBL xBag)
    sep_apply (show Assn.block (pSubBase + d.ms) (d.ms - d.ms) = 1 from by simp)
    sep_step -- return nxt

/-- Deterministic Word-RAM module for subset-tree leaf lookup and full Lemma 5.5 expansion. -/
def refineExpandMod : WordRAM.Module String :=
  ⟨[("refListMem", fun _ => refListMem),
    ("refFindSubsetLeaf", fun idx => refFindSubsetLeaf (idx "refListMem")),
    ("refMapOpt", fun _ => refMapOpt),
    ("refExpandWritePair", fun idx => refExpandWritePair (idx "refMapOpt") (idx "copy")),
    ("refExpandCallSub", fun idx => refExpandCallSub (idx "refBuildSubsetSubtree")),
    ("refExpandOneStep", fun idx => refExpandOneStep (idx "refExpandWritePair") (idx "refExpandCallSub")),
    ("refExpandAllSubsets", fun idx => refExpandAllSubsets (idx "refExpandOneStep"))]⟩

theorem refineExpandMod_noRand : refineExpandMod.NoRand := by
  intro ⟨name, body⟩ hmem idx
  simp only [refineExpandMod, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h <;> cases h <;>
    simp [refListMem, refFindSubsetLeaf, refMapOpt, refExpandWritePair, refExpandCallSub,
      refExpandOneStep, refExpandAllSubsets, Stmt.NoRand]

theorem refineExpandMod_meetsO :
    ∃ Kfind Kexp : ℕ, ∀ {ws : ℕ} {prog : Program} {idx : String → ℕ},
      arrayMod.Placed prog idx →
      refineMod.Placed prog idx →
      refineSubsetMod.Placed prog idx →
      refineExpandMod.Placed prog idx →
      Meets ws prog (idx "refFindSubsetLeaf")
        ((refFindSubsetLeafSpec ws).withCost fun (src, sub, _) _ =>
          Kfind * (src.length * (sub.length + 1) + 1)) ∧
      Meets ws prog (idx "refExpandAllSubsets")
        ((refExpandAllSubsetsSpec ws).withCost fun d _ =>
          Kexp * (d.ms * ((2 ^ (d.B + 1) - 1) * (d.B + 1) + 1) + 1)) := by
  let Kcopy : ℕ := 17
  let Kmask : ℕ := 60
  refine ⟨130, 2 * Kcopy + Kmask + 700, fun {ws prog idx} ha hr hs he => ?_⟩
  have hcopy : Meets ws prog (idx "copy")
      ((copySpec ws).withCost fun (xs, _) _ => Kcopy * (xs.length + 1)) :=
    (copy_meets (w := ws) (ha "copy" (fun _ => copy) (by first | mem_step | simp [arrayMod]))).withCost_mono
      fun (xs, _) _ => by dsimp only [Kcopy]; wr_omega
  have hmask : Meets ws prog (idx "refSubsetMaskBag")
      ((refSubsetMaskBagSpec ws).withCost fun (bag, _, _) _ => Kmask * (bag.length + 1)) :=
    (refSubsetMaskBag_meets
      (hr "refSubsetMaskBag" (fun _ => refSubsetMaskBag) (by first | mem_step | simp [refineMod]))).withCost_mono
      fun (bag, _, _) _ => by dsimp only [Kmask]; wr_omega
  have hmem0 := refListMem_meets (ws := ws) (prog := prog)
    (he "refListMem" (fun _ => refListMem) (by first | mem_step | simp [refineExpandMod]))
  have hfind0 := refFindSubsetLeaf_meets (Kmem := 40)
    (he "refFindSubsetLeaf" (fun i => refFindSubsetLeaf (i "refListMem")) (by first | mem_step | simp [refineExpandMod]))
    (hmem0.withCost_mono fun (xs, _) _ => by dsimp only; wr_omega)
  have hmd0 := refBuildSubsetMaskDep_meets (ws := ws)
    (hs "refBuildSubsetMaskDep" (fun _ => refBuildSubsetMaskDep) (by first | mem_step | simp [refineSubsetMod]))
  have hwn0 := refBuildSubsetWriteNode_meets (Kmask := Kmask)
    (hs "refBuildSubsetWriteNode" (fun i => refBuildSubsetWriteNode (i "refSubsetMaskBag"))
      (by first | mem_step | simp [refineSubsetMod]))
    hmask
  have hbuild0 := refBuildSubsetSubtree_meets (Kmask := Kmask)
    (hs "refBuildSubsetSubtree" (fun i =>
      refBuildSubsetSubtree (i "refBuildSubsetMaskDep") (i "refBuildSubsetWriteNode"))
      (by first | mem_step | simp [refineSubsetMod]))
    hmd0 hwn0
  have hbuild1 : Meets ws prog (idx "refBuildSubsetSubtree")
      ((refBuildSubsetSubtreeSpec ws).withCost fun d _ => buildSubCost (Kmask + 240) d) :=
    hbuild0.withCost_mono fun d _ => by
      unfold buildSubCost
      have hpos : 1 ≤ 2 ^ (d.srcBag.length + 1) - 1 := by
        have := Nat.two_pow_pos d.srcBag.length; rw [Nat.pow_succ]; wr_omega
      wr_nlinarith
  have hmap0 := refMapOpt_meets (ws := ws)
    (he "refMapOpt" (fun _ => refMapOpt) (by first | mem_step | simp [refineExpandMod]))
  have hwp0 := refExpandWritePair_meets (Kcopy := Kcopy)
    (he "refExpandWritePair" (fun i => refExpandWritePair (i "refMapOpt") (i "copy")) (by first | mem_step | simp [refineExpandMod]))
    hmap0 hcopy
  have hcall0 := refExpandCallSub_meets (Kbuild := Kmask + 240)
    (he "refExpandCallSub" (fun i => refExpandCallSub (i "refBuildSubsetSubtree")) (by first | mem_step | simp [refineExpandMod]))
    hbuild1
  have hone0 := refExpandOneStep_meets (Kcopy := Kcopy) (Kbuild := Kmask + 240)
    (he "refExpandOneStep" (fun i => refExpandOneStep (i "refExpandWritePair") (i "refExpandCallSub"))
      (by first | mem_step | simp [refineExpandMod]))
    hwp0 hcall0
  have hexp0 := refExpandAllSubsets_meets (Kcopy := Kcopy) (Kbuild := Kmask + 240)
    (he "refExpandAllSubsets" (fun i => refExpandAllSubsets (i "refExpandOneStep"))
      (by first | mem_step | simp [refineExpandMod]))
    hone0
  refine ⟨hfind0.withCost_mono fun (src, sub, _) _ => by wr_nlinarith,
          hexp0.withCost_mono fun d _ => by
            have hsz_pos : 1 ≤ 2 ^ (d.B + 1) - 1 := by
              have := Nat.two_pow_pos d.B; rw [Nat.pow_succ]; wr_omega
            have hB1_le : d.B + 1 ≤ (2 ^ (d.B + 1) - 1) * (d.B + 1) + 1 := by wr_nlinarith
            have hc1 : 2 * (Kcopy * (d.B + 1)) ≤ 2 * Kcopy * ((2 ^ (d.B + 1) - 1) * (d.B + 1) + 1) := by
              have := Nat.mul_le_mul_left (2 * Kcopy) hB1_le; wr_nlinarith
            have hstep : 2 * (Kcopy * (d.B + 1)) + (Kmask + 240) * ((2 ^ (d.B + 1) - 1) * (d.B + 1) + 1) + 360 ≤
                (2 * Kcopy + Kmask + 600) * ((2 ^ (d.B + 1) - 1) * (d.B + 1) + 1) := by wr_nlinarith
            have hmul := Nat.mul_le_mul_left d.ms hstep
            wr_nlinarith⟩

end RefExpandAll

end MinorDecomp.Dyn
