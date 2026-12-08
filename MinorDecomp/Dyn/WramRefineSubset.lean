module

public import MinorDecomp.Dyn.WramRefine
public import MinorDecomp.Dyn.WramLeanShallow

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Bag Remapping, In-Place Sorting, and All-Subsets Expansion (`WramRefineSubset`)

Implements and verifies the bag-remapping and Lemma 5.5 subset-tree expansion stage of Step 2 of
refinement (`[Dyn2023, Lemma 5.5 & Lemma 5.6]`):

* `refSelSortMin` & `refSelSort` (`O(len² + 1)`): in-place selection sort on a small bag array,
  preserving `List.Perm` and producing a sorted (`Pairwise (· ≤ ·)`) list.
* `refRemapOneBag` & `refRemapAllBags` (`O(ms · B² + 1)`): maps every vertex `a ∈ Fin nX` in each
  bag of `D_out` (`tdLeanToShallow(2*k+1)`) through `xToV` and sorts the bag in place.
* `refSubsetLeafIdx`: pure O(B) bit-reversal / leaf-offset map from a `bl`-bit mask to the unique
  leaf of the complete binary subset tree of size `2^(bl+1) - 1` carrying that exact mask.
* `refBuildSubsetSubtree` (`O(2^bl · (bl + 1) + 1)`): builds the complete binary subset tree for
  one bag of length `bl` into flat TD arrays using `refSubsetMaskBag`.
* Composed deterministic module `refineSubsetMod`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD
open scoped Classical

/-! ## Section 1: In-Place Selection Sort (`refSelSortMin`, `refSelSort`) -/

section RefSelSort

/-- Finds an index `best ∈ [i, len)` minimizing `mem[pArr + best]`. -/
wram_def refSelSortMin (pArr, i, len) {
  best := i
  bestV := mem[pArr + i]
  j := i + 1
  while j < len {
    v := mem[pArr + j]
    if v < bestV {
      best := j
      bestV := v
    }
    j := j + 1
  }
  return best
}

def refSelSortMinSpec (ws : ℕ) : Spec (List ℕ × ℕ) where
  pre := fun (xs, i) args =>
    ⨆ (pArr : ℕ),
      ⌜args = [pArr, i, xs.length] ∧ i < xs.length ∧ xs.length + 16 < 2 ^ ws⌝ *
      Assn.list pArr xs
  post := fun (xs, i) args best =>
    ⨆ (pArr : ℕ),
      ⌜args = [pArr, i, xs.length] ∧ i ≤ best ∧ best < xs.length ∧
        ∀ (hbest : best < xs.length) r (hr : r < xs.length), i ≤ r → xs[best]'hbest ≤ xs[r]'hr⌝ *
      Assn.list pArr xs

theorem refSelSortMin_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hf : prog.procs[f]? = some refSelSortMin) :
    Meets ws prog f ((refSelSortMinSpec ws).withCost fun (xs, i) _ => 45 * (xs.length - i) + 35) := by
  sep_enter ⟨xs, i⟩ with hi hws
  sep_words
  sep_step -- best := i
  sep_step -- bestV := mem[pArr + i]
  have hgi0 : xs[i]'hi = xs.getD i 0 := (List.getD_eq_getElem _ 0 hi).symm
  rw [hgi0]
  sep_step -- j := i + 1
  sep_while (fun st : ℕ × ℕ × ℕ =>
    let j := st.1
    let best := st.2.1
    (⟨[pArr, i, xs.length, best, xs.getD best 0, j, st.2.2],
      i + 1 ≤ j ∧ j ≤ xs.length ∧ i ≤ best ∧ best < j ∧
        (∀ r, i ≤ r → r < j → xs.getD best 0 ≤ xs.getD r 0),
      45 * (xs.length - j) + 12,
      [Assn.list pArr xs]⟩ : SInv))
    (fun st => xs.length - st.1)
    from (i + 1, i, 0) with ⟨j, best, v0⟩
  · have hj_lt : j < xs.length := by wr_omega
    have hbest_lt : best < xs.length := by wr_omega
    have hmin := hinv_4
    sep_step -- v := mem[pArr + j]
    sep_step -- if v < bestV
    · -- v < bestV
      sep_step -- seq_assoc
      sep_step -- best := j
      sep_step -- bestV := v
      have hmin' : ∀ r, i ≤ r → r < j + 1 → xs.getD j 0 ≤ xs.getD r 0 := by
        intro r hr1 hr2
        by_cases hrj : r = j
        · subst hrj; exact le_rfl
        · have h1 := hmin r hr1 (by wr_omega)
          rw [List.getD_eq_getElem _ 0 hj_lt]
          wr_omega
      have hgj : xs[j]'hj_lt = xs.getD j 0 := (List.getD_eq_getElem _ 0 hj_lt).symm
      rw [hgj]
      sep_step -- j := j + 1
    · -- ¬ v < bestV
      sep_step -- skip
      have hmin' : ∀ r, i ≤ r → r < j + 1 → xs.getD best 0 ≤ xs.getD r 0 := by
        intro r hr1 hr2
        by_cases hrj : r = j
        · subst hrj; rw [List.getD_eq_getElem _ 0 hj_lt]; wr_omega
        · exact hmin r hr1 (by wr_omega)
      sep_step -- j := j + 1
  · have hjeq : j = xs.length := by wr_omega
    subst hjeq
    have hres : ∀ (hbest : best < xs.length) r (hr : r < xs.length), i ≤ r → xs[best]'hbest ≤ xs[r]'hr := by
      intro hbest r hr hir
      have h1 := hinv_4 r hir hr
      rwa [List.getD_eq_getElem _ 0 hbest, List.getD_eq_getElem _ 0 hr] at h1
    sep_step -- return best
  · intro r hr1 hr2
    have hri : r = i := by wr_omega
    subst hri
    exact le_rfl

/-- Swaps elements `i` and `j` of a list. -/
def listSwap (xs : List ℕ) (i j : ℕ) : List ℕ :=
  (xs.set i (xs.getD j 0)).set j (xs.getD i 0)

lemma listSwap_length (xs : List ℕ) (i j : ℕ) : (listSwap xs i j).length = xs.length := by
  simp [listSwap]

lemma listSwap_getElem {xs : List ℕ} {i j r : ℕ}
    (hi : i < xs.length) (hj : j < xs.length) (hr : r < xs.length) :
    (listSwap xs i j)[r]'(by rw [listSwap_length]; exact hr) =
      if r = j then xs[i]'hi else if r = i then xs[j]'hj else xs[r]'hr := by
  simp only [listSwap]
  by_cases hrj : r = j
  · subst hrj
    rw [List.getElem_set_self, List.getD_eq_getElem _ 0 hi]; simp
  · rw [List.getElem_set_ne (Ne.symm hrj)]
    by_cases hri : r = i
    · subst hri
      rw [List.getElem_set_self, List.getD_eq_getElem _ 0 hj]; simp [hrj]
    · rw [List.getElem_set_ne (Ne.symm hri)]; simp [hrj, hri]

lemma listSwap_perm {xs : List ℕ} {i j : ℕ} (hi : i < xs.length) (hj : j < xs.length) :
    (listSwap xs i j).Perm xs := by
  rw [List.perm_iff_count]
  intro a
  by_cases hij : i = j
  · subst hij
    have heq : listSwap xs i i = xs := by
      apply List.ext_getElem (listSwap_length xs i i)
      intro r hr _
      rw [listSwap_getElem hi hi (by simpa [listSwap_length] using hr)]
      split_ifs with h1 <;> [subst h1; rfl]
      rfl
    rw [heq]
  · have hsum : ∀ (l : List ℕ), l.count a = ((List.range l.length).map fun r => if l.getD r 0 = a then 1 else 0).sum := by
      intro l
      induction l with
      | nil => simp
      | cons x tl ih =>
        rw [List.count_cons, List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons,
            List.map_map, ih]
        simp only [Function.comp_def, List.getD_cons_zero, List.getD_cons_succ]
        by_cases hxa : x = a <;> simp [hxa] <;> wr_omega
    rw [hsum (listSwap xs i j), hsum xs, listSwap_length]
    wr_set f : ℕ → ℕ := fun r => if (listSwap xs i j).getD r 0 = a then 1 else 0
    wr_set g : ℕ → ℕ := fun r => if xs.getD r 0 = a then 1 else 0
    have hfg : ∀ r < xs.length, r ≠ i → r ≠ j → f r = g r := by
      intro r hr hri hrj
      dsimp only [f, g]
      rw [List.getD_eq_getElem _ 0 (by rw [listSwap_length]; exact hr),
          listSwap_getElem hi hj hr, ite_eq_right_iff.mpr (fun h => absurd h hrj),
          ite_eq_right_iff.mpr (fun h => absurd h hri), ← List.getD_eq_getElem _ 0 hr]
    have hfi : f i = g j := by
      dsimp only [f, g]
      rw [List.getD_eq_getElem _ 0 (by rw [listSwap_length]; exact hi),
          listSwap_getElem hi hj hi, ite_eq_right_iff.mpr (fun h => absurd h hij),
          ite_eq_left_iff.mpr (fun h => absurd rfl h), ← List.getD_eq_getElem _ 0 hj]
    have hfj : f j = g i := by
      dsimp only [f, g]
      rw [List.getD_eq_getElem _ 0 (by rw [listSwap_length]; exact hj),
          listSwap_getElem hi hj hj, ite_eq_left_iff.mpr (fun h => absurd rfl h),
          ← List.getD_eq_getElem _ 0 hi]
    have hsum_eq : ∀ n (hn : n ≤ xs.length),
        ((List.range n).map f).sum + (if i < n then g i else 0) + (if j < n then g j else 0) =
        ((List.range n).map g).sum + (if i < n then f i else 0) + (if j < n then f j else 0) := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn
        have ih' := ih (by wr_omega)
        rw [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, List.map_append, List.sum_append, List.map_cons,
            List.map_nil, List.sum_cons, List.sum_nil]
        by_cases hni : n = i
        · subst hni
          have hnj : n ≠ j := hij
          have hj_iff : (j < n + 1) ↔ (j < n) := by wr_omega
          simp only [Nat.lt_succ_self, Nat.lt_irrefl, ↓reduceIte, hj_iff] at ih' ⊢; wr_omega
        · by_cases hnj : n = j
          · subst hnj
            have hi_iff : (i < n + 1) ↔ (i < n) := by wr_omega
            simp only [Nat.lt_succ_self, Nat.lt_irrefl, ↓reduceIte, hi_iff] at ih' ⊢; wr_omega
          · have hi_iff : (i < n + 1) ↔ (i < n) := by wr_omega
            have hj_iff : (j < n + 1) ↔ (j < n) := by wr_omega
            have hfn := hfg n (by wr_omega) hni hnj
            simp only [hi_iff, hj_iff] at ih' ⊢; wr_omega
    have hfull := hsum_eq xs.length le_rfl
    simp only [hi, hj, ↓reduceIte] at hfull
    rw [hfi, hfj] at hfull
    wr_omega

/-- In-place selection sort on `pArr[0..len)` (`O(len² + 1)`). -/
wram_def refSelSort (minP : ℕ) (pArr, len) {
  i := 0
  while i < len {
    best := minP(pArr, i, len)
    vi := mem[pArr + i]
    vb := mem[pArr + best]
    mem[pArr + i] := vb
    mem[pArr + best] := vi
    i := i + 1
  }
  return 0
}

def refSelSortSpec (ws : ℕ) : Spec (List ℕ) where
  pre := fun xs args =>
    ⨆ (pArr : ℕ),
      ⌜args = [pArr, xs.length] ∧ xs.length + 16 < 2 ^ ws⌝ *
      Assn.list pArr xs
  post := fun xs args r =>
    ⨆ (pArr : ℕ) (ys : List ℕ),
      ⌜args = [pArr, xs.length] ∧ r = 0 ∧ ys.Perm xs ∧ ys.Pairwise (· ≤ ·)⌝ *
      Assn.list pArr ys

theorem refSelSort_meets {ws : ℕ} {prog : Program} {f minP : ℕ} {Kmin : ℕ}
    (hf : prog.procs[f]? = some (refSelSort minP))
    (hmin : Meets ws prog minP ((refSelSortMinSpec ws).withCost fun (xs, i) _ => Kmin * (xs.length - i) + 35)) :
    Meets ws prog f ((refSelSortSpec ws).withCost fun xs _ =>
      (Kmin + 80) * xs.length * xs.length + 80 * xs.length + 35) := by
  sep_enter xs with hws
  sep_words
  wr_set stepC := Kmin * xs.length + 80 with hsc_def
  have hpw0 : (xs.take 0).Pairwise (· ≤ ·) := by simp
  sep_step -- i := 0
  sep_while (fun st : ℕ × List ℕ × ℕ × ℕ × ℕ =>
    let i := st.1
    let cur := st.2.1
    (⟨[pArr, xs.length, i, st.2.2.1, st.2.2.2.1, st.2.2.2.2],
      i ≤ xs.length ∧ cur.Perm xs ∧
        (cur.take i).Pairwise (· ≤ ·) ∧
        (∀ a < i, ∀ b, i ≤ b → b < cur.length → cur.getD a 0 ≤ cur.getD b 0),
      stepC * (xs.length - i) + 12,
      [Assn.list pArr cur]⟩ : SInv))
    (fun st => xs.length - st.1)
    from (0, xs, 0, 0, 0) with ⟨i, cur, b0, vi0, vb0⟩
  · have hi_lt : i < xs.length := by wr_omega
    have hcur_len : cur.length = xs.length := hinv_1.length_eq
    sep_step from (cur, i) -- best := minP(pArr, i, len)
    have hbest_ge : i ≤ best := by assumption
    have hbest_lt : best < cur.length := by assumption
    have hbest_min : ∀ r (hr : r < cur.length), i ≤ r → cur[best]'hbest_lt ≤ cur[r]'hr :=
      (‹∀ (hbest : best < cur.length) r (hr : r < cur.length), i ≤ r → cur[best]'hbest ≤ cur[r]'hr›) hbest_lt
    sep_step -- vi := mem[pArr + i]
    sep_step -- vb := mem[pArr + best]
    sep_step -- mem[pArr + i] := vb
    sep_step -- mem[pArr + best] := vi
    wr_set cur' := listSwap cur i best
    have hcur'_eq : (cur.set i (cur[best]'hbest_lt)).set best (cur[i]'(by wr_omega)) = cur' := by
      dsimp only [cur', listSwap]
      rw [List.getD_eq_getElem _ 0 hbest_lt, List.getD_eq_getElem _ 0 (by wr_omega : i < cur.length)]
    rw [hcur'_eq]
    have hcur'_len : cur'.length = cur.length := listSwap_length cur i best
    have hperm' : cur'.Perm xs := (listSwap_perm (by wr_omega) hbest_lt).trans hinv_1
    have htake_eq : cur'.take (i + 1) = cur.take i ++ [cur[best]'hbest_lt] := by
      apply List.ext_getElem
      · simp [hcur'_len]; wr_omega
      · intro r hr1 hr2
        simp only [List.length_take, hcur'_len] at hr1
        have hr_le : r ≤ i := by wr_omega
        rw [List.getElem_take, listSwap_getElem (by wr_omega) hbest_lt (by wr_omega)]
        by_cases hri : r = i
        · subst r
          rw [List.getElem_append_right (by simp)]
          simp only [List.length_take, Nat.min_eq_left (by wr_omega : i ≤ cur.length), Nat.sub_self,
            List.getElem_singleton]
          split_ifs with h1
          · subst h1; rfl
          · rfl
        · have hlt_i : r < i := by wr_omega
          have hne_b : r ≠ best := by wr_omega
          rw [ite_eq_right_iff.mpr (fun h => absurd h hne_b),
              ite_eq_right_iff.mpr (fun h => absurd h hri),
              List.getElem_append_left (by simp; wr_omega), List.getElem_take]
    have hpw' : (cur'.take (i + 1)).Pairwise (· ≤ ·) := by
      rw [htake_eq, List.pairwise_append]
      refine ⟨hinv_2, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
      simp only [List.mem_singleton] at hy; subst hy
      obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hx
      simp only [List.length_take] at hr
      rw [List.getElem_take]
      have h1 := hinv_3 r (by wr_omega) best hbest_ge hbest_lt
      rwa [List.getD_eq_getElem _ 0 (by wr_omega), List.getD_eq_getElem _ 0 hbest_lt] at h1
    have hord' : ∀ a < i + 1, ∀ b, i + 1 ≤ b → b < cur'.length → cur'.getD a 0 ≤ cur'.getD b 0 := by
      intro a ha b hb1 hb2
      have ha_lt : a < cur.length := by wr_omega
      have hb_lt : b < cur.length := by wr_omega
      rw [List.getD_eq_getElem _ 0 (by wr_omega), listSwap_getElem (by wr_omega) hbest_lt ha_lt,
          List.getD_eq_getElem _ 0 (by wr_omega), listSwap_getElem (by wr_omega) hbest_lt hb_lt]
      have hbi : b ≠ i := by wr_omega
      rw [ite_eq_right_iff.mpr (fun h => absurd h hbi)]
      by_cases hai : a = i
      · subst a
        have hval_a : (if i = best then cur[i]'(by wr_omega) else cur[best]'hbest_lt) = cur[best]'hbest_lt := by
          split_ifs with h <;> [subst h; rfl]; rfl
        rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), hval_a]
        split_ifs with hbj
        · exact hbest_min i (by wr_omega) le_rfl
        · exact hbest_min b hb_lt (by wr_omega)
      · have hab : a ≠ best := by wr_omega
        rw [ite_eq_right_iff.mpr (fun h => absurd h hab),
            ite_eq_right_iff.mpr (fun h => absurd h hai)]
        split_ifs with hbj
        · have h1 := hinv_3 a (by wr_omega) i le_rfl (by wr_omega)
          rwa [List.getD_eq_getElem _ 0 ha_lt, List.getD_eq_getElem _ 0 (by wr_omega)] at h1
        · have h1 := hinv_3 a (by wr_omega) b (by wr_omega) hb_lt
          rwa [List.getD_eq_getElem _ 0 ha_lt, List.getD_eq_getElem _ 0 hb_lt] at h1
    have hcr : (0 : ℤ) ≤
        (stepC : ℤ) * ((xs.length : ℤ) - (i : ℤ)) + 12 - 4 - ((Kmin * (cur.length - i) + 35 : ℕ) : ℤ) - 33 -
          ((stepC : ℤ) * ((xs.length : ℤ) - ((i + 1 : ℕ) : ℤ)) + 12) := by
      rw [hcur_len]
      have hkm : Kmin * (xs.length - i) ≤ Kmin * xs.length := Nat.mul_le_mul_left Kmin (by wr_omega)
      rw [hsc_def]; push_cast; wr_linarith
    sep_step -- i := i + 1
  · have hieq : i = xs.length := by wr_omega
    subst hieq
    have hcur_len : cur.length = xs.length := hinv_1.length_eq
    have hpw : cur.Pairwise (· ≤ ·) := by rwa [← hcur_len, List.take_length] at hinv_2
    sep_step -- return 0
  · dsimp only [stepC]
    push_cast
    wr_nlinarith

/-- If `ys` is a sorted permutation of a duplicate-free list `xs`, then `ys = xs.toFinset.sort (· ≤ ·)`. -/
lemma sorted_perm_eq_finset_sort {xs ys : List ℕ} (hnd : xs.Nodup)
    (hperm : ys.Perm xs) (hpw : ys.Pairwise (· ≤ ·)) :
    ys = xs.toFinset.sort (· ≤ ·) := by
  have hnd_y : ys.Nodup := hperm.nodup_iff.mpr hnd
  have hnd_s : (xs.toFinset.sort (· ≤ ·)).Nodup := Finset.sort_nodup _ _
  have hpw_s : (xs.toFinset.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hperm_s : ys.Perm (xs.toFinset.sort (· ≤ ·)) := by
    rw [List.perm_ext_iff_of_nodup hnd_y hnd_s]
    intro v
    rw [Finset.mem_sort, List.mem_toFinset]
    exact hperm.mem_iff
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) hpw hpw_s hperm_s

end RefSelSort

/-! ## Section 2: Bag Remapping via `xToV` (`refRemapOneBag`, `refRemapAllBags`) -/

section RefRemapBags

/-- Maps each vertex `a` in `pBag[0..bl)` to `mem[pXToV + a]` and sorts `pBag[0..bl)` in place. -/
wram_def refRemapOneBag (sortP : ℕ) (pBag, bl, pXToV) {
  r := 0
  while r < bl {
    a := mem[pBag + r]
    v := mem[pXToV + a]
    mem[pBag + r] := v
    r := r + 1
  }
  _r := sortP(pBag, bl)
  return 0
}

def refRemapOneBagSpec (ws : ℕ) : Spec (List ℕ × List ℕ) where
  pre := fun (bag, xToV) args =>
    ⨆ (pBag : ℕ) (pXToV : ℕ),
      ⌜args = [pBag, bag.length, pXToV] ∧
        (∀ a ∈ bag, a < xToV.length) ∧
        bag.length + xToV.length + 32 < 2 ^ ws⌝ *
      Assn.list pBag bag *
      Assn.list pXToV xToV
  post := fun (bag, xToV) args r =>
    ⨆ (pBag : ℕ) (pXToV : ℕ) (ys : List ℕ),
      ⌜args = [pBag, bag.length, pXToV] ∧ r = 0 ∧
        ys.Perm (bag.map fun a => xToV.getD a 0) ∧
        ys.Pairwise (· ≤ ·)⌝ *
      Assn.list pBag ys *
      Assn.list pXToV xToV

theorem refRemapOneBag_meets {ws : ℕ} {prog : Program} {f sortP : ℕ} {Tsort : ℕ → ℕ}
    (hf : prog.procs[f]? = some (refRemapOneBag sortP))
    (hsort : Meets ws prog sortP ((refSelSortSpec ws).withCost fun xs _ => Tsort xs.length)) :
    Meets ws prog f ((refRemapOneBagSpec ws).withCost fun (bag, _) _ =>
      35 * bag.length + Tsort bag.length + 50) := by
  sep_enter ⟨bag, xToV⟩ with hmem hws
  sep_words
  sep_step -- r := 0
  sep_while (fun st : ℕ × ℕ × ℕ =>
    let r := st.1
    (⟨[pBag, bag.length, pXToV, r, st.2.1, st.2.2, 0],
      r ≤ bag.length,
      35 * (bag.length - r) + Tsort bag.length + 35,
      [Assn.list pBag ((bag.take r).map (fun a => xToV.getD a 0) ++ bag.drop r),
       Assn.list pXToV xToV]⟩ : SInv))
    (fun st => bag.length - st.1)
    from (0, 0, 0) with ⟨r, a0, v0⟩
  · have hr_lt : r < bag.length := by wr_omega
    wr_set cur := (bag.take r).map (fun a => xToV.getD a 0) ++ bag.drop r
    have hpref_len : ((bag.take r).map (fun a => xToV.getD a 0)).length = r := by simp; wr_omega
    have hcur_len : cur.length = bag.length := by simp [cur]; wr_omega
    have hget_r : cur[r]'(by wr_omega) = bag[r]'hr_lt := by
      dsimp only [cur]
      rw [List.getElem_append_right (by wr_omega)]
      simp [Nat.min_eq_left (by wr_omega : r ≤ bag.length)]
    have ha_lt : cur[r]'(by wr_omega) < xToV.length := by rw [hget_r]; exact hmem _ (List.getElem_mem hr_lt)
    sep_step -- a := mem[pBag + r]
    sep_step -- v := mem[pXToV + a]
    subst v
    sep_step -- mem[pBag + r] := v
    have hcur_next : cur.set r (xToV[cur[r]'(by wr_omega)]'ha_lt) =
        (bag.take (r + 1)).map (fun a => xToV.getD a 0) ++ bag.drop (r + 1) := by
      have ha_lt' : bag[r]'hr_lt < xToV.length := hmem _ (List.getElem_mem hr_lt)
      have hval : xToV[cur[r]'(by wr_omega)]'ha_lt = xToV[bag[r]'hr_lt]'ha_lt' := by
        congr 1
      rw [hval]
      dsimp only [cur]
      rw [List.set_append, ite_eq_right_iff.mpr (fun h => by wr_omega), hpref_len, Nat.sub_self,
          List.drop_eq_getElem_cons hr_lt, List.set_cons_zero, List.take_add_one,
          List.getElem?_eq_getElem hr_lt, Option.toList_some, List.map_append, List.map_cons,
          List.map_nil, List.append_assoc, List.singleton_append, List.getD_eq_getElem _ 0 ha_lt']
    rw [hcur_next]
    sep_step -- r := r + 1
  · have hreq : r = bag.length := by wr_omega
    subst hreq
    rw [List.take_length, List.drop_length, List.append_nil]
    sep_step from (bag.map fun a => xToV.getD a 0)
    sep_step -- return 0

/-- Remaps and sorts all `ms` bags of a flat TD `pOutBag` (stride `B`, lengths `pOutBL`) via `pXToV`. -/
wram_def refRemapAllBags (remapOneP : ℕ) (ms, B, pOutBL, pOutBag, pXToV) {
  t := 0
  while t < ms {
    bl := mem[pOutBL + t]
    _r := remapOneP(pOutBag + t * B, bl, pXToV)
    t := t + 1
  }
  return 0
}

/-! ## Section 3: Lemma 5.5 Subset-Tree Expansion (`refBuildSubsetSubtree`) -/

/-- Bitmask of node `j` in the complete binary subset tree of size `2^(bl+1) - 1` built by
`refBuildSubsetSubtree`: root `0` has `(1 <<< bl) - 1`, left child `2p+1` keeps parent's mask,
right child `2p+2` clears bit `depth(p)`. Matches `subsetNodeMask` in `WramRefine.lean`. -/
lemma subsetNodeMask_even_odd (bl p : ℕ) :
    subsetNodeMask bl (2 * p + 1) = subsetNodeMask bl p ∧
    subsetNodeMask bl (2 * p + 2) = subsetNodeMask bl p ^^^ (1 <<< Nat.log 2 (p + 1)) := by
  constructor
  · conv_lhs => rw [subsetNodeMask]
    have hne : 2 * p + 1 ≠ 0 := by wr_omega
    have hdiv : (2 * p + 1 - 1) / 2 = p := by wr_omega
    simp [hne, hdiv]
  · conv_lhs => rw [subsetNodeMask]
    have hdiv : (2 * p + 1) / 2 = p := by wr_omega
    have hmod : ¬ (2 * p + 2) % 2 = 1 := by wr_omega
    simp [hdiv, hmod]

/-- Leaf offset `j ∈ [2^bl - 1, 2^(bl+1) - 1)` carrying the exact bitmask `mask < 2^bl` in the
complete binary subset tree of depth `bl`: starts at `0`, and for bit `d = 0 .. bl - 1` moves to
left child `2*j + 1` if bit `d` of `mask` is `1`, or right child `2*j + 2` if bit `d` is `0`. -/
def subsetMaskLeafGo (mask : ℕ) : ℕ → ℕ
  | 0 => 0
  | d + 1 =>
    let p := subsetMaskLeafGo mask d
    if (mask >>> d) &&& 1 = 1 then 2 * p + 1 else 2 * p + 2

lemma subsetMaskLeafGo_bounds (mask : ℕ) :
    ∀ d, 2 ^ d - 1 ≤ subsetMaskLeafGo mask d ∧ subsetMaskLeafGo mask d < 2 ^ (d + 1) - 1
  | 0 => by simp [subsetMaskLeafGo]
  | d + 1 => by
    have ⟨h1, h2⟩ := subsetMaskLeafGo_bounds mask d
    have hp : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    have hpow1 : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ]; wr_omega
    have hpow2 : 2 ^ (d + 2) = 2 * 2 ^ (d + 1) := by rw [Nat.pow_succ]; wr_omega
    dsimp only [subsetMaskLeafGo]
    split_ifs <;> wr_omega

lemma subsetMaskLeafGo_log (mask d : ℕ) :
    Nat.log 2 (subsetMaskLeafGo mask d + 1) = d := by
  have ⟨h1, h2⟩ := subsetMaskLeafGo_bounds mask d
  have hp : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have hp2 : 1 ≤ 2 ^ (d + 1) := Nat.one_le_two_pow
  apply le_antisymm
  · exact Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by wr_omega)).mpr (by wr_omega))
  · exact (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by wr_omega)).mpr (by wr_omega)

lemma subsetNodeMask_leafGo (bl mask : ℕ) (hmask : mask < 2 ^ bl) :
    ∀ d ≤ bl,
      subsetNodeMask bl (subsetMaskLeafGo mask d) =
        ((1 <<< bl) - 1) ^^^ (((1 <<< d) - 1) ^^^ (mask &&& ((1 <<< d) - 1))) := by
  intro d
  induction d with
  | zero =>
    intro _
    simp [subsetMaskLeafGo, subsetNodeMask_zero]
  | succ d ih =>
    intro hd
    have hprev := ih (by wr_omega)
    dsimp only [subsetMaskLeafGo]
    have hlog := subsetMaskLeafGo_log mask d
    have hev := subsetNodeMask_even_odd bl (subsetMaskLeafGo mask d)
    have hbit_eq : ∀ k, ((((1 <<< bl) - 1) ^^^ (((1 <<< (d + 1)) - 1) ^^^ (mask &&& ((1 <<< (d + 1)) - 1)))).testBit k) =
        if k < bl then (if k < d + 1 then mask.testBit k else true) else false := by
      intro k
      simp only [Nat.testBit_xor, Nat.testBit_and, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]
      by_cases hkb : k < bl
      · by_cases hkd : k < d + 1
        · simp [hkb, hkd]
        · simp [hkb, hkd]
      · have hknd : ¬ k < d + 1 := by wr_omega
        simp [hkb, hknd]
    have hbit_prev : ∀ k, ((subsetNodeMask bl (subsetMaskLeafGo mask d)).testBit k) =
        if k < bl then (if k < d then mask.testBit k else true) else false := by
      intro k
      rw [hprev]
      simp only [Nat.testBit_xor, Nat.testBit_and, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]
      by_cases hkb : k < bl
      · by_cases hkd : k < d
        · simp [hkb, hkd]
        · simp [hkb, hkd]
      · have hknd : ¬ k < d := by wr_omega
        simp [hkb, hknd]
    apply Nat.eq_of_testBit_eq
    intro k
    rw [hbit_eq k]
    by_cases hb : (mask >>> d) &&& 1 = 1
    · have hmt : mask.testBit d = true := by
        rw [Nat.and_one_is_mod] at hb
        simp [Nat.testBit, hb]
      simp only [hb, ↓reduceIte, hev.1, hbit_prev k]
      by_cases hkb : k < bl
      · by_cases hkd : k < d
        · simp [hkb, hkd, show k < d + 1 by wr_omega]
        · by_cases hkeq : k = d
          · subst hkeq; simp [hkb, hmt]
          · simp [hkb, hkd, show ¬ k < d + 1 by wr_omega]
      · simp [hkb]
    · have hmf : mask.testBit d = false := by
        rw [Nat.and_one_is_mod] at hb
        have : mask >>> d % 2 = 0 := by wr_omega
        simp [Nat.testBit, this]
      simp only [hb, ↓reduceIte, hev.2, hlog, Nat.testBit_xor, hbit_prev k, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases hkb : k < bl
      · by_cases hkd : k < d
        · have hne : d ≠ k := by wr_omega
          simp [hkb, hkd, hne, show k < d + 1 by wr_omega]
        · by_cases hkeq : k = d
          · subst hkeq; simp [hkb, hmf]
          · have hne : d ≠ k := by wr_omega
            simp [hkb, hkd, hne, show ¬ k < d + 1 by wr_omega]
      · have hne : d ≠ k := by wr_omega
        simp [hkb, hne]

/-- Helper 1 for `refBuildSubsetSubtree`: computes `(mask, dep, par)` for offset `j < 2^(bl+1) - 1`,
writes `mem[pMasks + j] := mask` and `mem[pSubDep + j] := dep`, and returns `par`. -/
wram_def refBuildSubsetMaskDep (hostPar, bl, pMasks, pSubDep, base, j) {
  if j == 0 {
    mask := (1 <<< bl) - 1
    dep := 0
    par := hostPar
  } else {
    pj := (j - 1) / 2
    par := base + pj
    pdep := mem[pSubDep + pj]
    dep := pdep + 1
    pmask := mem[pMasks + pj]
    if (j &&& 1) == 1 {
      mask := pmask
    } else {
      mask := pmask ^^^ (1 <<< pdep)
    }
  }
  mem[pMasks + j] := mask
  mem[pSubDep + j] := dep
  return par
}

/-- Helper 2 for `refBuildSubsetSubtree`: writes parent, children, subset bag, and bag length for
node `u = base + j` in the complete binary subset tree. -/
wram_def refBuildSubsetWriteNode (maskBagP : ℕ)
    (pSrcBag, bl, B, capX, pPar, pLeft, pRight, pBL, pBag, base, sz, j, par, mask) {
  u := base + j
  mem[pPar + u] := par
  lj := 2 * j + 1
  if lj < sz {
    mem[pLeft + u] := base + lj
    mem[pRight + u] := base + lj + 1
  } else {
    mem[pLeft + u] := capX
    mem[pRight + u] := capX
  }
  blU := maskBagP(pSrcBag, bl, mask, pBag + u * B)
  mem[pBL + u] := blU
  return 0
}

/-- Builds the complete binary subset tree of size `2^(bl+1) - 1` for bag `pSrcBag[0..bl)` at
node indices `base .. base + 2^(bl+1) - 2`, storing parent/left/right/bagLen/bag, returning
`base + 2^(bl+1) - 1`. -/
wram_def refBuildSubsetSubtree (maskDepP writeNodeP : ℕ)
    (hostPar, pSrcBag, bl, B, capX, pPar, pLeft, pRight, pBL, pBag, pMasks, pSubDep, base) {
  sz := (1 <<< (bl + 1)) - 1
  j := 0
  while j < sz {
    par := maskDepP(hostPar, bl, pMasks, pSubDep, base, j)
    mask := mem[pMasks + j]
    _r := writeNodeP(pSrcBag, bl, B, capX, pPar, pLeft, pRight, pBL, pBag, base, sz, j, par, mask)
    j := j + 1
  }
  return base + sz
}

/-- Composed deterministic Word-RAM module for bag remapping & subset-tree building. -/
def refineSubsetMod : WordRAM.Module String :=
  ⟨[("refSelSortMin", fun _ => refSelSortMin),
    ("refSelSort", fun idx => refSelSort (idx "refSelSortMin")),
    ("refRemapOneBag", fun idx => refRemapOneBag (idx "refSelSort")),
    ("refRemapAllBags", fun idx => refRemapAllBags (idx "refRemapOneBag")),
    ("refBuildSubsetMaskDep", fun _ => refBuildSubsetMaskDep),
    ("refBuildSubsetWriteNode", fun idx => refBuildSubsetWriteNode (idx "refSubsetMaskBag")),
    ("refBuildSubsetSubtree", fun idx =>
      refBuildSubsetSubtree (idx "refBuildSubsetMaskDep") (idx "refBuildSubsetWriteNode"))]⟩

theorem refineSubsetMod_noRand : refineSubsetMod.NoRand := by
  intro ⟨name, body⟩ hmem idx
  simp only [refineSubsetMod, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h <;> cases h <;>
    simp [refSelSortMin, refSelSort, refRemapOneBag, refRemapAllBags,
      refBuildSubsetMaskDep, refBuildSubsetWriteNode, refBuildSubsetSubtree, Stmt.NoRand]

end RefRemapBags

end MinorDecomp.Dyn
