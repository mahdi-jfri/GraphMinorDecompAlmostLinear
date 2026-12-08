module

public import MinorDecomp.Crooked.SelectMath
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Word-RAM Endpoint-Order Crookedness Checker

This file implements and verifies the `O(u^2)` endpoint-order crookedness test
(`findCrookedSplit`) and crossing test (`crossesPosW`) used by the cap-restricting,
visit-restricting, and finalization loops of **Lemma 12.1** (`lem:r5s-selector`, Section 12):

* `insertOne` + `sortArr`: `O(len^2)` in-place insertion sort proving
  `Assn.list arrPtr xs ↦ Assn.list arrPtr (insertionSort xs)`.
* `checkPairSplit` + `checkCrookedSplitAt`: `O(u)` verification of `isCrookedSplitAt u E idxPairs s`.
* `findCrookedSplit`: copies `pairEnds idxPairs` into `ePtr`, sorts `ePtr`, and returns
  `findCrookedSplitIdx idxPairs` in `O(u^2)` time, leaving `insertionSort (pairEnds idxPairs)`
  in `ePtr` so finalization can read the four block extremes in `O(1)`.
* `betweenPosW` + `crossesPosW`: `O(1)` register-only tests matching `betweenPos` and `crossesPos`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep

/-! ## Section 1: Uniqueness of sorted permutations and swap-down insertion sort -/

/-- Any two sorted permutations of lists of natural numbers are equal. -/
theorem eq_of_perm_pairwise_le {l₁ l₂ : List ℕ}
    (hp : l₁.Perm l₂) (h1 : l₁.Pairwise (· ≤ ·)) (h2 : l₂.Pairwise (· ≤ ·)) :
    l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => exact hp.nil_eq
  | cons a as ih =>
    cases l₂ with
    | nil => exact absurd hp.symm.nil_eq.symm (List.cons_ne_nil _ _)
    | cons b bs =>
      rw [List.pairwise_cons] at h1 h2
      have hab : a = b := by
        rcases List.mem_cons.mp (hp.subset List.mem_cons_self) with rfl | ha_bs
        · rfl
        · rcases List.mem_cons.mp (hp.symm.subset List.mem_cons_self) with rfl | hb_as
          · rfl
          · have := h1.1 b hb_as; have := h2.1 a ha_bs; wr_omega
      subst hab
      exact congrArg (a :: ·) (ih ((List.perm_cons a).mp hp) h1.2 h2.2)

theorem eq_insertionSort_of_perm_sorted {xs cur : List ℕ}
    (hp : cur.Perm xs) (hs : cur.Pairwise (· ≤ ·)) :
    cur = insertionSort xs :=
  eq_of_perm_pairwise_le (hp.trans (insertionSort_perm xs).symm) hs (insertionSort_sorted xs)

/-- Invariant for swap-down insertion of position `pos` when `j` has bubbled down to `j ≤ pos`:
every pair `(p, q)` with `p < q ≤ pos` and `q ≠ j` satisfies `l.getD p 0 ≤ l.getD q 0`. -/
def InsertInv (l : List ℕ) (pos j : ℕ) : Prop :=
  j ≤ pos ∧ pos < l.length ∧
  ∀ p q, p < q → q ≤ pos → q ≠ j → l.getD p 0 ≤ l.getD q 0

theorem insertInv_init {l : List ℕ} {pos : ℕ} (hpos : pos < l.length)
    (hpre : (l.take pos).Pairwise (· ≤ ·)) :
    InsertInv l pos pos := by
  refine ⟨le_rfl, hpos, fun p q hpq hqpos hqne => ?_⟩
  rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)]
  have h1 := List.pairwise_iff_getElem.mp hpre p q (by rw [List.length_take]; wr_omega)
    (by rw [List.length_take]; wr_omega) hpq
  simpa [List.getElem_take] using h1

theorem insertInv_done {l : List ℕ} {pos j : ℕ} (hinv : InsertInv l pos j)
    (hstop : j = 0 ∨ ∀ _ : 0 < j, l.getD (j - 1) 0 ≤ l.getD j 0) :
    (l.take (pos + 1)).Pairwise (· ≤ ·) := by
  obtain ⟨hjle, hpos, hord⟩ := hinv
  rw [List.pairwise_iff_getElem]
  intro p q hp hq hpq
  rw [List.length_take] at hp hq
  simp only [List.getElem_take]
  rw [← List.getD_eq_getElem l 0 (by wr_omega), ← List.getD_eq_getElem l 0 (by wr_omega)]
  by_cases hqj : q = j
  · subst hqj
    rcases hstop with rfl | hle
    · wr_omega
    · have h1 := hle (by wr_omega)
      rcases eq_or_lt_of_le (show p ≤ q - 1 by wr_omega) with rfl | hlt
      · exact h1
      · have h2 := hord p (q - 1) hlt (by wr_omega) (by wr_omega)
        exact le_trans h2 h1
  · exact hord p q hpq (by wr_omega) hqj

theorem swap_adj_perm {l : List ℕ} {j : ℕ} (hj0 : 0 < j) (hj : j < l.length) :
    ((l.set (j - 1) (l[j]'hj)).set j (l[j - 1]'(by wr_omega))).Perm l := by
  have hsplit : l = l.take (j - 1) ++ l[j - 1]'(by wr_omega) :: l[j]'hj :: l.drop (j + 1) := by
    apply List.ext_getElem (by simp; wr_omega)
    intro i hi _
    by_cases h1 : i < j - 1
    · rw [List.getElem_append_left (by simp; wr_omega), List.getElem_take]
    · rw [List.getElem_append_right (by rw [List.length_take]; wr_omega)]
      simp only [List.length_take, Nat.min_eq_left (show j - 1 ≤ l.length by wr_omega)]
      by_cases h2 : i = j - 1
      · subst i; simp
      · by_cases h3 : i = j
        · subst i; simp [show j - (j - 1) = 1 by wr_omega]
        · have hsub : i - (j - 1) = (i - (j + 1)) + 2 := by wr_omega
          simp only [hsub, List.getElem_cons_succ, List.getElem_drop,
            show j + 1 + (i - (j + 1)) = i by wr_omega]
  have hsw : (l.set (j - 1) (l[j]'hj)).set j (l[j - 1]'(by wr_omega)) =
      l.take (j - 1) ++ l[j]'hj :: l[j - 1]'(by wr_omega) :: l.drop (j + 1) := by
    apply List.ext_getElem (by simp; wr_omega)
    intro i hi _
    have hil : i < l.length := by simpa using hi
    rw [List.getElem_set, List.getElem_set]
    by_cases h2 : j = i
    · subst i
      simp only [↓reduceIte]
      rw [List.getElem_append_right (by rw [List.length_take]; wr_omega)]
      simp [List.length_take, Nat.min_eq_left (show j - 1 ≤ l.length by wr_omega),
        show j - (j - 1) = 1 by wr_omega]
    · by_cases h1 : j - 1 = i
      · subst i
        simp only [eq_false h2, ↓reduceIte]
        rw [List.getElem_append_right (by rw [List.length_take]; wr_omega)]
        simp [List.length_take, Nat.min_eq_left (show j - 1 ≤ l.length by wr_omega)]
      · simp only [eq_false h2, eq_false h1, ↓reduceIte]
        by_cases hlt : i < j - 1
        · rw [List.getElem_append_left (by rw [List.length_take]; wr_omega), List.getElem_take]
        · rw [List.getElem_append_right (by rw [List.length_take]; wr_omega)]
          simp only [List.length_take, Nat.min_eq_left (show j - 1 ≤ l.length by wr_omega)]
          have hsub : i - (j - 1) = (i - (j + 1)) + 2 := by wr_omega
          simp only [hsub, List.getElem_cons_succ, List.getElem_drop,
            show j + 1 + (i - (j + 1)) = i by wr_omega]
  rw [hsw]
  conv_rhs => rw [hsplit]
  exact List.Perm.append_left _ (List.Perm.swap _ _ _)

theorem insertInv_step {l : List ℕ} {pos j : ℕ} (hinv : InsertInv l pos j)
    (hj0 : 0 < j) (hgt : l[j]'(by have := hinv.1; have := hinv.2.1; wr_omega) <
      l[j - 1]'(by have := hinv.1; have := hinv.2.1; wr_omega)) :
    InsertInv ((l.set (j - 1) (l[j]'(by have := hinv.1; have := hinv.2.1; wr_omega))).set j
      (l[j - 1]'(by have := hinv.1; have := hinv.2.1; wr_omega))) pos (j - 1) := by
  obtain ⟨hjle, hpos, hord⟩ := hinv
  refine ⟨by wr_omega, by simp [hpos], fun p q hpq hqpos hqne => ?_⟩
  rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getD_eq_getElem _ _ (by simp; wr_omega)]
  simp only [List.getElem_set]
  have hord' : ∀ (a b : ℕ) (hab : a < b) (hbp : b ≤ pos), b ≠ j →
      l[a]'(by wr_omega) ≤ l[b]'(by wr_omega) := fun a b hab hbp hbj => by
    have := hord a b hab hbp hbj
    rwa [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)] at this
  split_ifs with h1 h2 h2 h3 h4 h4
  · wr_omega
  · wr_omega
  · exact hord' (j - 1) q (by wr_omega) hqpos (by wr_omega)
  · exact le_of_lt hgt
  · wr_omega
  · exact le_trans (le_of_lt hgt) (hord' (j - 1) q (by wr_omega) hqpos (by wr_omega))
  · exact hord' p (j - 1) (by wr_omega) (by wr_omega) (by wr_omega)
  · wr_omega
  · exact hord' p q hpq hqpos (by wr_omega)

/-- Bubble element at `pos` down into the sorted prefix `arrPtr[0 .. pos - 1]`. -/
wram_def insertOne (arrPtr, pos) {
  j := pos
  done := 0
  while done == 0 {
    if j == 0 {
      done := 1
    } else {
      a := mem[arrPtr + (j - 1)]
      b := mem[arrPtr + j]
      if b < a {
        mem[arrPtr + (j - 1)] := b
        mem[arrPtr + j] := a
        j := j - 1
      } else {
        done := 1
      }
    }
  }
  return j
}

def insertOneSpec (w : ℕ) : Spec (List ℕ × ℕ) where
  pre := fun (xs, pos) args =>
    ⨆ arrPtr : ℕ,
      ⌜args = [arrPtr, pos] ∧ pos < xs.length ∧ (xs.take pos).Pairwise (· ≤ ·) ∧
        arrPtr + xs.length < 2 ^ w⌝ *
      Assn.list arrPtr xs
  post := fun (xs, pos) args _ =>
    ⨆ (arrPtr : ℕ) (ys : List ℕ),
      ⌜args = [arrPtr, pos] ∧ ys.Perm xs ∧ (ys.take (pos + 1)).Pairwise (· ≤ ·)⌝ *
      Assn.list arrPtr ys

def insertOneCost (pos : ℕ) : ℕ := 55 * pos + 60

theorem insertOne_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some insertOne) :
    Meets w p f ((insertOneSpec w).withCost fun x _ => insertOneCost x.2) := by
  sep_enter ⟨xs, pos⟩ with hpos hpre hafit
  sep_step -- j := pos
  sep_step -- done := 0
  sep_while (fun (st : List ℕ × ℕ × ℕ × ℕ × ℕ) =>
    let ys := st.1; let j := st.2.1; let done := st.2.2.1
    ⟨[arrPtr, pos, j, done, st.2.2.2.1, st.2.2.2.2],
      ys.Perm xs ∧ InsertInv ys pos j ∧
        (done = 0 ∨ (done = 1 ∧ (ys.take (pos + 1)).Pairwise (· ≤ ·))),
      if done = 0 then 55 * j + 45 else 15,
      [Assn.list arrPtr ys]⟩)
    (fun st => st.2.1 + if st.2.2.1 = 0 then 1 else 0)
    with ⟨ys, j, done, a_old, b_old⟩
  · -- Loop body (`done = 0`)
    have hdone0 : done = 0 := by wr_omega
    have hys_len : ys.length = xs.length := hinv.length_eq
    have hjle : j ≤ pos := hinv_1.1
    sep_step -- if j == 0
    · -- `j = 0`
      have hsr := insertInv_done hinv_1 (Or.inl hcond_1)
      sep_step -- done := 1
      all_goals first
        | exact Or.inr ⟨rfl, hsr⟩
        | simp [hdone0]
    · -- `j > 0`
      have hj0 : 0 < j := by wr_omega
      have h1 : arrPtr + (j - 1) - arrPtr = j - 1 := by wr_omega
      have h2 : arrPtr + j - arrPtr = j := by wr_omega
      sep_step -- a := mem[arrPtr + (j - 1)]
      sep_step -- b := mem[arrPtr + j]
      sep_step -- if b < a
      · -- `b < a`: swap and decrement `j`
        have hlt : ys[j]'(by wr_omega) < ys[j - 1]'(by wr_omega) := by simpa [ha, h1, h2] using hcond_2
        have hperm' : ((ys.set (j - 1) (ys[j]'(by wr_omega))).set j (ys[j - 1]'(by wr_omega))).Perm xs :=
          (swap_adj_perm hj0 (by wr_omega)).trans hinv
        have hinv' := insertInv_step hinv_1 hj0 hlt
        sep_step -- mem[arrPtr + (j - 1)] := b
        sep_step -- mem[arrPtr + j] := a
        sep_step -- j := j - 1
      · -- `a ≤ b`: sorted!
        have hle : ys.getD (j - 1) 0 ≤ ys.getD j 0 := by
          rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)]
          have : ys[j - 1]'(by wr_omega) ≤ ys[j]'(by wr_omega) := by simpa [ha, h1, h2] using hcond_2
          exact this
        have hsr := insertInv_done hinv_1 (Or.inr fun _ => hle)
        sep_step -- done := 1
        all_goals first
          | exact Or.inr ⟨rfl, hsr⟩
          | simp [hdone0]
  · -- Loop exit (`done ≠ 0`)
    have hsr : (ys.take (pos + 1)).Pairwise (· ≤ ·) := by
      rcases hinv_2 with h | ⟨_, h⟩
      · wr_omega
      · exact h
    sep_step -- return j
  · -- Init credit
    unfold insertOneCost; simp; wr_omega
  · -- Init invariant
    exact insertInv_init hpos hpre

/-- In-place insertion sort of `arrPtr[0 .. len - 1]` producing `insertionSort xs`. -/
wram_def sortArr (insP : ℕ) (arrPtr, len) {
  if len == 0 {
    return arrPtr
  } else {
    if len == 1 {
      return arrPtr
    } else {
      for i in 1 .. len {
        t := insP(arrPtr, i)
        t := 0
      }
      return arrPtr
    }
  }
}

def sortArrSpec (w : ℕ) : Spec (List ℕ) where
  pre := fun xs args =>
    ⨆ arrPtr : ℕ,
      ⌜args = [arrPtr, xs.length] ∧ arrPtr + xs.length < 2 ^ w⌝ *
      Assn.list arrPtr xs
  post := fun xs args ret =>
    ⨆ arrPtr : ℕ,
      ⌜args = [arrPtr, xs.length] ∧ ret = arrPtr⌝ *
      Assn.list arrPtr (insertionSort xs)

def sortArrCost (len : ℕ) : ℕ := len * (55 * len + 95) + 60

theorem sortArr_meets {w : ℕ} {p : Program} {f insP : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (sortArr insP))
    (hins : Meets w p insP ((insertOneSpec w).withCost fun x _ => insertOneCost x.2)) :
    Meets w p f ((sortArrSpec w).withCost fun xs _ => sortArrCost xs.length) := by
  sep_enter xs with hafit
  sep_step -- if len == 0
  · have hnil : xs = [] := List.eq_nil_of_length_eq_zero hcond
    subst hnil
    sep_run
    simp [sortArrCost]
  · sep_step -- if len == 1
    · have hsorted : xs.Pairwise (· ≤ ·) := by
        cases xs with
        | nil => exact List.Pairwise.nil
        | cons a tl =>
          cases tl with
          | nil => simp
          | cons _ _ => simp at hcond_1
      have heq : xs = insertionSort xs := eq_insertionSort_of_perm_sorted (List.Perm.refl _) hsorted
      sep_apply (congrArg (Assn.list arrPtr) heq)
      sep_run
      unfold sortArrCost; push_cast; wr_nlinarith
    · have hlen_ge : 2 ≤ xs.length := by wr_omega
      sep_for (fun i (cur : List ℕ) =>
        ⟨[arrPtr, xs.length, i, 0],
          1 ≤ i ∧ i ≤ xs.length ∧ cur.Perm xs ∧ (cur.take i).Pairwise (· ≤ ·),
          (xs.length - i) * (55 * xs.length + 85) + 25,
          [Assn.list arrPtr cur]⟩)
        with cur
      · have hclen : cur.length = xs.length := hinv_2.length_eq
        sep_step from (cur, i)
        sep_step -- t := 0
        · unfold insertOneCost; push_cast; wr_nlinarith
        · exact h.trans hinv_2
      · have hfull : cur.take xs.length = cur := List.take_of_length_le (le_of_eq hinv_2.length_eq)
        rw [hfull] at hinv_3
        have heq : cur = insertionSort xs := eq_insertionSort_of_perm_sorted hinv_2 hinv_3
        sep_apply (congrArg (Assn.list arrPtr) heq)
        sep_run
      · unfold sortArrCost
        have hsub1 : (↑(xs.length - 1) : ℤ) = ↑xs.length - 1 := by wr_omega
        push_cast; rw [hsub1]; wr_nlinarith
      · cases xs with
        | nil => simp
        | cons a tl => simp

/-! ## Section 2: `checkPairSplit`, `checkCrookedSplitAt`, and `findCrookedSplit` -/

/-- Pure-register predicate testing a single pair `(a, b)` against the four block extremes
`(e0, e1, e2, e3)`. -/
def pairSplitOk (e0 e1 e2 e3 a b : ℕ) : Bool :=
  let inA1 := decide (e0 ≤ a ∧ a ≤ e1)
  let inA2 := decide (e0 ≤ b ∧ b ≤ e1)
  (inA1 != inA2) &&
  !((a == e0 && b == e3) || (a == e3 && b == e0)) &&
  !((a == e1 && b == e2) || (a == e2 && b == e1))

/-- Register-only test for `lo ≤ v ∧ v ≤ hi` (returns `1` if true, `0` if false). -/
wram_def inRangeW (lo, hi, v) {
  if v < lo {
    return 0
  } else {
    if hi < v { return 0 } else { return 1 }
  }
}

def inRangeWSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ) where
  pre := fun (lo, hi, v) args =>
    ⌜args = [lo, hi, v] ∧ lo < 2 ^ w ∧ hi < 2 ^ w ∧ v < 2 ^ w⌝
  post := fun (lo, hi, v) args ret =>
    ⌜args = [lo, hi, v] ∧ ret = if lo ≤ v ∧ v ≤ hi then 1 else 0⌝

def inRangeWCost : ℕ := 25

theorem inRangeW_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some inRangeW) :
    Meets w p f ((inRangeWSpec w).withCost fun _ _ => inRangeWCost) := by
  sep_enter ⟨lo, hi, v⟩ with hlo hhi hv
  unfold inRangeWCost
  sep_run

/-- Word-RAM register-only procedure computing `if (a = x ∧ b = y) ∨ (a = y ∧ b = x) then 1 else 0`. -/
wram_def eqPairW (a, b, x, y) {
  if a == x {
    if b == y { return 1 } else { skip }
  } else { skip }
  if a == y {
    if b == x { return 1 } else { return 0 }
  } else {
    return 0
  }
}

def eqPairWSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ × ℕ) where
  pre := fun (a, b, x, y) args =>
    ⌜args = [a, b, x, y] ∧ a < 2 ^ w ∧ b < 2 ^ w ∧ x < 2 ^ w ∧ y < 2 ^ w⌝
  post := fun (a, b, x, y) args ret =>
    ⌜args = [a, b, x, y] ∧ ret = if (a == x && b == y || a == y && b == x) then 1 else 0⌝

def eqPairWCost : ℕ := 35

theorem eqPairW_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some eqPairW) :
    Meets w p f ((eqPairWSpec w).withCost fun _ _ => eqPairWCost) := by
  sep_enter ⟨a, b, x, y⟩ with ha hb hx hy
  unfold eqPairWCost
  sep_run
  all_goals simp_all

/-- Word-RAM register-only procedure computing `if pairSplitOk e0 e1 e2 e3 a b then 1 else 0`. -/
wram_def checkPairSplit (inRP eqPP : ℕ) (e0, e1, e2, e3, a, b) {
  inA1 := inRP(e0, e1, a)
  inA2 := inRP(e0, e1, b)
  if inA1 == inA2 {
    return 0
  } else {
    b1 := eqPP(a, b, e0, e3)
    if b1 == 1 {
      return 0
    } else {
      b2 := eqPP(a, b, e1, e2)
      if b2 == 1 { return 0 } else { return 1 }
    }
  }
}

def checkPairSplitSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (e0, e1, e2, e3, a, b) args =>
    ⌜args = [e0, e1, e2, e3, a, b] ∧
      e0 < 2 ^ w ∧ e1 < 2 ^ w ∧ e2 < 2 ^ w ∧ e3 < 2 ^ w ∧ a < 2 ^ w ∧ b < 2 ^ w⌝
  post := fun (e0, e1, e2, e3, a, b) args ret =>
    ⌜args = [e0, e1, e2, e3, a, b] ∧ ret = if pairSplitOk e0 e1 e2 e3 a b then 1 else 0⌝

def checkPairSplitCost : ℕ := 170

theorem checkPairSplit_meets {w : ℕ} {p : Program} {f inRP eqPP : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (checkPairSplit inRP eqPP))
    (hinR : Meets w p inRP ((inRangeWSpec w).withCost fun _ _ => inRangeWCost))
    (heqP : Meets w p eqPP ((eqPairWSpec w).withCost fun _ _ => eqPairWCost)) :
    Meets w p f ((checkPairSplitSpec w).withCost fun _ _ => checkPairSplitCost) := by
  sep_enter ⟨e0, e1, e2, e3, a, b⟩ with he0 he1 he2 he3 ha hb
  sep_step from (e0, e1, a)
  sep_step from (e0, e1, b)
  sep_step -- if inA1 == inA2
  · have heq_inA : (decide (e0 ≤ a ∧ a ≤ e1) != decide (e0 ≤ b ∧ b ≤ e1)) = false := by
      by_cases h1 : e0 ≤ a ∧ a ≤ e1 <;> by_cases h2 : e0 ≤ b ∧ b ≤ e1
      · simp [h1, h2]
      · simp_all
      · simp_all
      · simp [h1, h2]
    unfold checkPairSplitCost inRangeWCost
    sep_run
    simp only [pairSplitOk, heq_inA, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  · have hne_inA : (decide (e0 ≤ a ∧ a ≤ e1) != decide (e0 ≤ b ∧ b ≤ e1)) = true := by
      by_cases h1 : e0 ≤ a ∧ a ≤ e1 <;> by_cases h2 : e0 ≤ b ∧ b ≤ e1
      · simp_all
      · simp [h1, h2]
      · simp [h1, h2]
      · simp_all
    sep_step from (a, b, e0, e3)
    sep_step -- if b1 == 1
    · unfold checkPairSplitCost inRangeWCost eqPairWCost
      sep_run
      have hb1' : (a == e0 && b == e3 || a == e3 && b == e0) = true := by
        split_ifs at hb1 with h <;> simp_all
      simp only [pairSplitOk, hne_inA, hb1', Bool.not_true, Bool.and_false, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte]
    · sep_step from (a, b, e1, e2)
      unfold checkPairSplitCost inRangeWCost eqPairWCost
      sep_run
      · have hb1' : (a == e0 && b == e3 || a == e3 && b == e0) = false := by
          split_ifs at hb1 with h <;> simp_all
        have hb2' : (a == e1 && b == e2 || a == e2 && b == e1) = true := by
          split_ifs at hb2 with h <;> simp_all
        simp only [pairSplitOk, hne_inA, hb1', hb2', Bool.not_true, Bool.and_false,
          Bool.false_eq_true, ↓reduceIte]
      · have hb1' : (a == e0 && b == e3 || a == e3 && b == e0) = false := by
          split_ifs at hb1 with h <;> simp_all
        have hb2' : (a == e1 && b == e2 || a == e2 && b == e1) = false := by
          split_ifs at hb2 with h <;> simp_all
        simp only [pairSplitOk, hne_inA, hb1', hb2', Bool.not_false, Bool.and_true, ↓reduceIte]

/-- Check `isCrookedSplitAt u E idxPairs s` in `O(u)` time, returning `1` if true else `0`. -/
wram_def checkCrookedSplitAt (pairP : ℕ) (u, ePtr, pairsPtr, s) {
  e0 := mem[ePtr + s]
  e1 := mem[ePtr + (s + u - 1)]
  e2 := mem[ePtr + (s + u)]
  e3Idx := 0
  if s == 0 {
    e3Idx := u + u - 1
  } else {
    e3Idx := s - 1
  }
  e3 := mem[ePtr + e3Idx]
  ok := 1
  for k in 0 .. u {
    a := mem[pairsPtr + (k + k)]
    b := mem[pairsPtr + (k + k + 1)]
    c := pairP(e0, e1, e2, e3, a, b)
    if c == 0 {
      ok := 0
    } else {
      skip
    }
  }
  return ok
}

def checkCrookedSplitAtSpec (w : ℕ) : Spec (List ℕ × List (ℕ × ℕ) × ℕ) where
  pre := fun (E, idxPairs, s) args =>
    ⨆ (ePtr : ℕ) (pairsPtr : ℕ),
      let u := idxPairs.length
      ⌜args = [u, ePtr, pairsPtr, s] ∧ 2 ≤ u ∧ E.length = 2 * u ∧ s < u ∧
        (∀ x ∈ E, x < 2 ^ w) ∧ (∀ x ∈ pairEnds idxPairs, x < 2 ^ w) ∧
        ePtr + 2 * u < 2 ^ w ∧ pairsPtr + 2 * u < 2 ^ w⌝ *
      Assn.list ePtr E * Assn.list pairsPtr (pairEnds idxPairs)
  post := fun (E, idxPairs, s) args ret =>
    ⨆ (ePtr : ℕ) (pairsPtr : ℕ),
      ⌜args = [idxPairs.length, ePtr, pairsPtr, s] ∧
        ret = if isCrookedSplitAt idxPairs.length E idxPairs s then 1 else 0⌝ *
      Assn.list ePtr E * Assn.list pairsPtr (pairEnds idxPairs)

def checkCrookedSplitAtCost (u : ℕ) : ℕ := 220 * u + 90

private theorem pairEnds_getElem_two {idxPairs : List (ℕ × ℕ)} {k : ℕ} (hk : k < idxPairs.length) :
    (pairEnds idxPairs)[k + k]'(by rw [length_pairEnds]; wr_omega) = (idxPairs[k]'hk).1 ∧
    (pairEnds idxPairs)[k + k + 1]'(by rw [length_pairEnds]; wr_omega) = (idxPairs[k]'hk).2 := by
  induction idxPairs generalizing k with
  | nil => simp at hk
  | cons p ps ih =>
    cases k with
    | zero => simp [pairEnds]
    | succ k' =>
      simp only [pairEnds, List.flatMap_cons, List.cons_append, List.nil_append,
        show k' + 1 + (k' + 1) = (k' + k') + 2 by wr_omega,
        List.getElem_cons_succ]
      exact ih (by simpa using hk)

theorem checkCrookedSplitAt_meets {w : ℕ} {p : Program} {f pairP : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (checkCrookedSplitAt pairP))
    (hpair : Meets w p pairP ((checkPairSplitSpec w).withCost fun _ _ => checkPairSplitCost)) :
    Meets w p f ((checkCrookedSplitAtSpec w).withCost fun x _ => checkCrookedSplitAtCost x.2.1.length) := by
  sep_enter ⟨E, idxPairs, s⟩ with hu hElen hsu hEfit hpfit heptr hpptr
  wr_set u := idxPairs.length
  have hpe_len : (pairEnds idxPairs).length = 2 * u := length_pairEnds idxPairs
  have he0_eq : E[s]'(by wr_omega) = E.getD s 0 := (List.getD_eq_getElem E 0 (by wr_omega)).symm
  have he1_eq : E[s + u - 1]'(by wr_omega) = E.getD (s + u - 1) 0 := (List.getD_eq_getElem E 0 (by wr_omega)).symm
  have he2_eq : E[s + u]'(by wr_omega) = E.getD (s + u) 0 := (List.getD_eq_getElem E 0 (by wr_omega)).symm
  have he3_idx_lt : (if s = 0 then 2 * u - 1 else s - 1) < E.length := by split_ifs <;> wr_omega
  have he3_eq : E[if s = 0 then 2 * u - 1 else s - 1]'he3_idx_lt =
      E.getD (if s = 0 then 2 * u - 1 else s - 1) 0 := (List.getD_eq_getElem E 0 he3_idx_lt).symm
  wr_set e0 := E.getD s 0
  wr_set e1 := E.getD (s + u - 1) 0
  wr_set e2 := E.getD (s + u) 0
  wr_set e3 := E.getD (if s = 0 then 2 * u - 1 else s - 1) 0
  have he0_lt : e0 < 2 ^ w := by rw [← he0_eq]; exact hEfit _ (List.getElem_mem _)
  have he1_lt : e1 < 2 ^ w := by rw [← he1_eq]; exact hEfit _ (List.getElem_mem _)
  have he2_lt : e2 < 2 ^ w := by rw [← he2_eq]; exact hEfit _ (List.getElem_mem _)
  have he3_lt : e3 < 2 ^ w := by rw [← he3_eq]; exact hEfit _ (List.getElem_mem _)
  sep_step -- e0 := mem[ePtr + s]
  sep_step -- e1 := mem[ePtr + (s + u - 1)]
  sep_step -- e2 := mem[ePtr + (s + u)]
  sep_step -- e3Idx := 0
  sep_step -- if s == 0
  · -- `s = 0`
    sep_step -- e3Idx := u + u - 1
    sep_step -- e3 := mem[ePtr + e3Idx]
    sep_step -- ok := 1
    sep_for (fun k (st : ℕ × ℕ × ℕ) =>
      let bOk := (idxPairs.take k).all fun q => pairSplitOk e0 e1 e2 e3 q.1 q.2
      ⟨[u, ePtr, pairsPtr, 0, e0, e1, e2, u + u - 1, e3, if bOk then 1 else 0, k, st.1, st.2.1, st.2.2],
        k ≤ u,
        205 * (u - k) + 25,
        [Assn.list ePtr E, Assn.list pairsPtr (pairEnds idxPairs)]⟩)
      with ⟨a_old, b_old, c_old⟩
    · have hget := pairEnds_getElem_two (idxPairs := idxPairs) hhi
      have ha_lt : (idxPairs[k]'hhi).1 < 2 ^ w := hpfit _ (mem_pairEnds_iff.mpr ⟨_, List.getElem_mem hhi, Or.inl rfl⟩)
      have hb_lt : (idxPairs[k]'hhi).2 < 2 ^ w := hpfit _ (mem_pairEnds_iff.mpr ⟨_, List.getElem_mem hhi, Or.inr rfl⟩)
      have htake : idxPairs.take (k + 1) = idxPairs.take k ++ [idxPairs[k]'hhi] := List.take_succ_eq_append_getElem hhi
      sep_step -- a
      sep_step -- b
      sep_step from (e0, e1, e2, e3, (idxPairs[k]'hhi).1, (idxPairs[k]'hhi).2)
      sep_step -- if c == 0
      · sep_step -- ok := 0
        · unfold checkPairSplitCost; push_cast; wr_omega
        · have hpf : pairSplitOk e0 e1 e2 e3 (idxPairs[k]'hhi).1 (idxPairs[k]'hhi).2 = false := by
            cases h : pairSplitOk e0 e1 e2 e3 (idxPairs[k]'hhi).1 (idxPairs[k]'hhi).2 <;> simp_all
          simp only [htake, List.all_append, List.all_cons, List.all_nil, Bool.and_true, hpf,
            Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      · sep_step -- skip
        · unfold checkPairSplitCost; push_cast; wr_omega
        · have hpt : pairSplitOk e0 e1 e2 e3 (idxPairs[k]'hhi).1 (idxPairs[k]'hhi).2 = true := by
            cases h : pairSplitOk e0 e1 e2 e3 (idxPairs[k]'hhi).1 (idxPairs[k]'hhi).2 <;> simp_all
          simp only [htake, List.all_append, List.all_cons, List.all_nil, Bool.and_true, hpt]
    · have hfull : idxPairs.take u = idxPairs := List.take_of_length_le le_rfl
      sep_run
      simp only [hfull, isCrookedSplitAt, pairSplitOk, e0, e1, e2, e3, hcond, ↓reduceIte, u]
    · unfold checkCrookedSplitAtCost; simp only [Nat.sub_zero]; push_cast; wr_omega
    · simp only [he3Idx, show u + u - 1 = 2 * u - 1 by wr_omega, e3, hcond, ↓reduceIte]
      exact (List.getD_eq_getElem E 0 (by wr_omega)).symm
  · -- `s ≠ 0`
    sep_step -- e3Idx := s - 1
    sep_step -- e3 := mem[ePtr + e3Idx]
    sep_step -- ok := 1
    sep_for (fun k (st : ℕ × ℕ × ℕ) =>
      let bOk := (idxPairs.take k).all fun q => pairSplitOk e0 e1 e2 e3 q.1 q.2
      ⟨[u, ePtr, pairsPtr, s, e0, e1, e2, s - 1, e3, if bOk then 1 else 0, k, st.1, st.2.1, st.2.2],
        k ≤ u,
        205 * (u - k) + 25,
        [Assn.list ePtr E, Assn.list pairsPtr (pairEnds idxPairs)]⟩)
      with ⟨a_old, b_old, c_old⟩
    · have hget := pairEnds_getElem_two (idxPairs := idxPairs) hhi
      have ha_lt : (idxPairs[k]'hhi).1 < 2 ^ w := hpfit _ (mem_pairEnds_iff.mpr ⟨_, List.getElem_mem hhi, Or.inl rfl⟩)
      have hb_lt : (idxPairs[k]'hhi).2 < 2 ^ w := hpfit _ (mem_pairEnds_iff.mpr ⟨_, List.getElem_mem hhi, Or.inr rfl⟩)
      have htake : idxPairs.take (k + 1) = idxPairs.take k ++ [idxPairs[k]'hhi] := List.take_succ_eq_append_getElem hhi
      sep_step -- a
      sep_step -- b
      sep_step from (e0, e1, e2, e3, (idxPairs[k]'hhi).1, (idxPairs[k]'hhi).2)
      sep_step -- if c == 0
      · sep_step -- ok := 0
        · unfold checkPairSplitCost; push_cast; wr_omega
        · have hpf : pairSplitOk e0 e1 e2 e3 (idxPairs[k]'hhi).1 (idxPairs[k]'hhi).2 = false := by
            cases h : pairSplitOk e0 e1 e2 e3 (idxPairs[k]'hhi).1 (idxPairs[k]'hhi).2 <;> simp_all
          simp only [htake, List.all_append, List.all_cons, List.all_nil, Bool.and_true, hpf,
            Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      · sep_step -- skip
        · unfold checkPairSplitCost; push_cast; wr_omega
        · have hpt : pairSplitOk e0 e1 e2 e3 (idxPairs[k]'hhi).1 (idxPairs[k]'hhi).2 = true := by
            cases h : pairSplitOk e0 e1 e2 e3 (idxPairs[k]'hhi).1 (idxPairs[k]'hhi).2 <;> simp_all
          simp only [htake, List.all_append, List.all_cons, List.all_nil, Bool.and_true, hpt]
    · have hfull : idxPairs.take u = idxPairs := List.take_of_length_le le_rfl
      sep_run
      simp only [hfull, isCrookedSplitAt, pairSplitOk, e0, e1, e2, e3, eq_false hcond, ↓reduceIte, u]
    · unfold checkCrookedSplitAtCost; simp only [Nat.sub_zero]; push_cast; wr_omega
    · simp only [he3_1, e3, eq_false hcond, ↓reduceIte]
      exact (List.getD_eq_getElem E 0 (by wr_omega)).symm

/-- Copy `2 * u` endpoints from `pairsPtr` into `ePtr`, sort `ePtr`, and return
`findCrookedSplitIdx idxPairs` (`< u` on crooked hit, `u` on miss). Leaves
`insertionSort (pairEnds idxPairs)` in `ePtr`. -/
wram_def findCrookedSplit (sortP checkP : ℕ) (u, pairsPtr, ePtr) {
  m := u + u
  for i in 0 .. m {
    v := mem[pairsPtr + i]
    mem[ePtr + i] := v
  }
  t := sortP(ePtr, m)
  ans := u
  for s in 0 .. u {
    if ans == u {
      ok := checkP(u, ePtr, pairsPtr, s)
      if ok == 1 {
        ans := s
      } else {
        skip
      }
    } else {
      skip
    }
  }
  return ans
}

def findCrookedSplitSpec (w : ℕ) : Spec (List (ℕ × ℕ) × List ℕ) where
  pre := fun (idxPairs, initE) args =>
    ⨆ (pairsPtr : ℕ) (ePtr : ℕ),
      let u := idxPairs.length
      ⌜args = [u, pairsPtr, ePtr] ∧ 2 ≤ u ∧ initE.length = 2 * u ∧
        (∀ x ∈ pairEnds idxPairs, x < 2 ^ w) ∧
        pairsPtr + 2 * u < 2 ^ w ∧ ePtr + 2 * u < 2 ^ w⌝ *
      Assn.list pairsPtr (pairEnds idxPairs) * Assn.list ePtr initE
  post := fun (idxPairs, _) args ret =>
    ⨆ (pairsPtr : ℕ) (ePtr : ℕ),
      ⌜args = [idxPairs.length, pairsPtr, ePtr] ∧ ret = findCrookedSplitIdx idxPairs⌝ *
      Assn.list pairsPtr (pairEnds idxPairs) *
      Assn.list ePtr (insertionSort (pairEnds idxPairs))

def findCrookedSplitCost (u : ℕ) : ℕ := 500 * (u * u) + 560 * u + 280

private def copyIntoPrefix (src dst : List ℕ) (i : ℕ) : List ℕ :=
  src.take i ++ dst.drop i

private theorem copyIntoPrefix_length {src dst : List ℕ} {i : ℕ}
    (hlen : src.length = dst.length) (hi : i ≤ src.length) :
    (copyIntoPrefix src dst i).length = src.length := by
  simp [copyIntoPrefix]; wr_omega

private theorem copyIntoPrefix_set {src dst : List ℕ} {i : ℕ}
    (hlen : src.length = dst.length) (hi : i < src.length) :
    (copyIntoPrefix src dst i).set i (src[i]'hi) = copyIntoPrefix src dst (i + 1) := by
  have h1 := copyIntoPrefix_length hlen (show i ≤ src.length by wr_omega)
  have h2 := copyIntoPrefix_length hlen (show i + 1 ≤ src.length by wr_omega)
  apply List.ext_getElem (by simp [h1, h2])
  intro j hj _
  have hjs : j < src.length := by simp [h1] at hj; exact hj
  rw [List.getElem_set]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, copyIntoPrefix]
    rw [List.getElem_append_left (by simp; wr_omega), List.getElem_take]
  · simp only [hij, ↓reduceIte, copyIntoPrefix]
    by_cases hlt : j < i
    · rw [List.getElem_append_left (by simp; wr_omega), List.getElem_take,
        List.getElem_append_left (by simp; wr_omega), List.getElem_take]
    · rw [List.getElem_append_right (by simp; wr_omega), List.getElem_drop,
        List.getElem_append_right (by simp; wr_omega), List.getElem_drop]
      simp only [List.length_take, Nat.min_eq_left (show i ≤ src.length by wr_omega),
        Nat.min_eq_left (show i + 1 ≤ src.length by wr_omega)]
      congr 1; wr_omega

/-- Helper matching `findCrookedSplit`'s forward `s` loop to `findCrookedSplitIdx`. -/
private def firstSplitUpTo (u : ℕ) (E : List ℕ) (idxPairs : List (ℕ × ℕ)) : ℕ → ℕ
  | 0 => u
  | s + 1 =>
    let prev := firstSplitUpTo u E idxPairs s
    if prev = u then
      if isCrookedSplitAt u E idxPairs s then s else u
    else prev

private theorem firstSplitUpTo_spec (u : ℕ) (E : List ℕ) (idxPairs : List (ℕ × ℕ)) (s : ℕ)
    (hs : s ≤ u) :
    (firstSplitUpTo u E idxPairs s < s ∧
      isCrookedSplitAt u E idxPairs (firstSplitUpTo u E idxPairs s) = true ∧
      ∀ t < firstSplitUpTo u E idxPairs s, isCrookedSplitAt u E idxPairs t = false) ∨
    (firstSplitUpTo u E idxPairs s = u ∧
      ∀ t < s, isCrookedSplitAt u E idxPairs t = false) := by
  induction s with
  | zero => exact Or.inr ⟨rfl, fun _ h => by wr_omega⟩
  | succ s ih =>
    simp only [firstSplitUpTo]
    rcases ih (by wr_omega) with ⟨hlt, hok, hmin⟩ | ⟨heq, hnone⟩
    · have hne : firstSplitUpTo u E idxPairs s ≠ u := by wr_omega
      simp only [eq_false hne, ↓reduceIte]
      exact Or.inl ⟨by wr_omega, hok, hmin⟩
    · simp only [heq, ↓reduceIte]
      split_ifs with hok
      · exact Or.inl ⟨by wr_omega, hok, hnone⟩
      · refine Or.inr ⟨rfl, fun t ht => ?_⟩
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ ht) with ht' | hteq
        · exact hnone t ht'
        · subst t; cases hc : isCrookedSplitAt u E idxPairs s <;> simp_all

private theorem firstSplitUpTo_le (u : ℕ) (E : List ℕ) (idxPairs : List (ℕ × ℕ)) (s : ℕ)
    (hs : s ≤ u) :
    firstSplitUpTo u E idxPairs s ≤ u := by
  rcases firstSplitUpTo_spec u E idxPairs s hs with ⟨hlt, _, _⟩ | ⟨heq, _⟩ <;> wr_omega

private theorem findCrookedSplitIdx_go_eq_first (u : ℕ) (E : List ℕ) (idxPairs : List (ℕ × ℕ))
    (s : ℕ) (hs : s ≤ u) (hnone : ∀ t < s, isCrookedSplitAt u E idxPairs t = false) :
    findCrookedSplitIdxGo u E idxPairs s = firstSplitUpTo u E idxPairs u := by
  rcases firstSplitUpTo_spec u E idxPairs u le_rfl with ⟨hlt, hok, hmin⟩ | ⟨heq, hall⟩
  · have hge : s ≤ firstSplitUpTo u E idxPairs u := by
      by_contra hlt'
      have := hnone (firstSplitUpTo u E idxPairs u) (by wr_omega)
      rw [hok] at this; exact absurd this (by decide)
    unfold findCrookedSplitIdxGo
    have hsu : s < u := by wr_omega
    simp only [hsu, ↓reduceIte]
    split_ifs with hc
    · have : s = firstSplitUpTo u E idxPairs u := by
        by_contra hne
        have := hmin s (by wr_omega); rw [hc] at this; exact absurd this (by decide)
      exact this
    · exact findCrookedSplitIdx_go_eq_first u E idxPairs (s + 1) (by wr_omega) (fun t ht => by
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ ht) with ht' | hteq
        · exact hnone t ht'
        · subst t; cases h : isCrookedSplitAt u E idxPairs s <;> simp_all)
  · rw [heq]
    unfold findCrookedSplitIdxGo
    split_ifs with hsu hc
    · have := hall s hsu; rw [hc] at this; exact absurd this (by decide)
    · exact (findCrookedSplitIdx_go_eq_first u E idxPairs (s + 1) (by wr_omega) (fun t ht => hall t (by wr_omega))).trans heq
    · rfl
termination_by u - s

private theorem firstSplitUpTo_eq_findCrookedSplitIdx (idxPairs : List (ℕ × ℕ)) :
    firstSplitUpTo idxPairs.length (insertionSort (pairEnds idxPairs)) idxPairs idxPairs.length =
      findCrookedSplitIdx idxPairs :=
  (findCrookedSplitIdx_go_eq_first idxPairs.length (insertionSort (pairEnds idxPairs)) idxPairs
    0 (Nat.zero_le _) (fun _ h => by wr_omega)).symm

theorem findCrookedSplit_meets {w : ℕ} {p : Program} {f sortP checkP : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (findCrookedSplit sortP checkP))
    (hsort : Meets w p sortP ((sortArrSpec w).withCost fun xs _ => sortArrCost xs.length))
    (hcheck : Meets w p checkP ((checkCrookedSplitAtSpec w).withCost fun x _ => checkCrookedSplitAtCost x.2.1.length)) :
    Meets w p f ((findCrookedSplitSpec w).withCost fun x _ => findCrookedSplitCost x.1.length) := by
  sep_enter ⟨idxPairs, initE⟩ with hu hElen hpfit hpptr heptr
  wr_set u := idxPairs.length
  have hpe_len : (pairEnds idxPairs).length = 2 * u := length_pairEnds idxPairs
  sep_step -- m := u + u
  sep_apply (show Assn.list ePtr initE = Assn.list ePtr (copyIntoPrefix (pairEnds idxPairs) initE 0) by
    simp [copyIntoPrefix])
  sep_for (fun i (v_old : ℕ) =>
    ⟨[u, pairsPtr, ePtr, u + u, i, v_old, 0, 0, 0, 0],
      i ≤ 2 * u,
      30 * (2 * u - i) + (490 * (u * u) + 420 * u + 220),
      [Assn.list pairsPtr (pairEnds idxPairs),
       Assn.list ePtr (copyIntoPrefix (pairEnds idxPairs) initE i)]⟩)
    with v_old
  · have hlen := copyIntoPrefix_length (show (pairEnds idxPairs).length = initE.length by wr_omega)
      (show i ≤ (pairEnds idxPairs).length by wr_omega)
    sep_run
    rw [hv, copyIntoPrefix_set (by wr_omega) (by wr_omega)]
  · have hfull : copyIntoPrefix (pairEnds idxPairs) initE (2 * u) = pairEnds idxPairs := by
      simp [copyIntoPrefix, List.take_of_length_le (show (pairEnds idxPairs).length ≤ 2 * u by wr_omega),
        List.drop_of_length_le (show initE.length ≤ 2 * u by wr_omega)]
    sep_apply (congrArg (Assn.list ePtr) hfull)
    sep_step from (pairEnds idxPairs)
    wr_set E := insertionSort (pairEnds idxPairs)
    have hE_perm : E.Perm (pairEnds idxPairs) := insertionSort_perm _
    have hE_len' : E.length = 2 * u := by rw [hE_perm.length_eq, hpe_len]
    have hE_fit : ∀ x ∈ E, x < 2 ^ w := fun x hx => hpfit x (hE_perm.subset hx)
    sep_step -- ans := u
    sep_for (fun s (ok_old : ℕ) =>
      ⟨[u, pairsPtr, ePtr, u + u, u + u, v_old, ePtr, firstSplitUpTo u E idxPairs s, s, ok_old],
        s ≤ u,
        (u - s) * (220 * u + 130) + 25,
        [Assn.list pairsPtr (pairEnds idxPairs), Assn.list ePtr E]⟩)
      with ok_old
    · have hle := firstSplitUpTo_le u E idxPairs s (by wr_omega)
      sep_step -- if ans == u
      · -- `ans = u`
        sep_step from (E, idxPairs, s)
        sep_step -- if ok == 1
        · sep_step -- ans := s
          · unfold checkCrookedSplitAtCost; push_cast; wr_nlinarith
          · have hok' : isCrookedSplitAt idxPairs.length E idxPairs s = true := by
              split_ifs at hok with h <;> simp_all
            simp [firstSplitUpTo, hcond, u, hok']
        · sep_step -- skip
          · unfold checkCrookedSplitAtCost; push_cast; wr_nlinarith
          · have hok' : isCrookedSplitAt idxPairs.length E idxPairs s = false := by
              split_ifs at hok with h <;> simp_all
            simp [firstSplitUpTo, hcond, u, hok']
      · -- `ans ≠ u`
        sep_step -- skip
        simp [firstSplitUpTo, hcond]
    · sep_run
      exact firstSplitUpTo_eq_findCrookedSplitIdx idxPairs
    · unfold sortArrCost
      rw [hpe_len]
      simp only [Nat.sub_zero]
      push_cast; wr_nlinarith
  · unfold findCrookedSplitCost; simp only [Nat.sub_zero]; push_cast; wr_nlinarith

/-! ## Section 3: Register-only `betweenPosW` and `crossesPosW` -/

/-- Word-RAM register-only procedure computing `if betweenPos x y z then 1 else 0`. -/
wram_def betweenPosW (x, y, z) {
  if x < y {
    if x < z {
      if z < y { return 1 } else { return 0 }
    } else {
      return 0
    }
  } else {
    if x < z {
      return 1
    } else {
      if z < y { return 1 } else { return 0 }
    }
  }
}

def betweenPosWSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ) where
  pre := fun (x, y, z) args =>
    ⌜args = [x, y, z] ∧ x < 2 ^ w ∧ y < 2 ^ w ∧ z < 2 ^ w⌝
  post := fun (x, y, z) args ret =>
    ⌜args = [x, y, z] ∧ ret = if betweenPos x y z then 1 else 0⌝

def betweenPosWCost : ℕ := 35

theorem betweenPosW_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some betweenPosW) :
    Meets w p f ((betweenPosWSpec w).withCost fun _ _ => betweenPosWCost) := by
  sep_enter ⟨x, y, z⟩ with hx hy hz
  unfold betweenPosWCost
  sep_run
  all_goals (unfold betweenPos; split_ifs <;> simp_all <;> wr_omega)

/-- Word-RAM register-only procedure computing `if crossesPos a b c d then 1 else 0`. -/
wram_def crossesPosW (betP : ℕ) (a, b, c, d) {
  b1 := betP(a, b, c)
  b2 := betP(b, a, d)
  if b1 == 1 {
    if b2 == 1 { return 1 } else { skip }
  } else { skip }
  b3 := betP(a, b, d)
  b4 := betP(b, a, c)
  if b3 == 1 {
    if b4 == 1 { return 1 } else { return 0 }
  } else {
    return 0
  }
}

def crossesPosWSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ × ℕ) where
  pre := fun (a, b, c, d) args =>
    ⌜args = [a, b, c, d] ∧ a < 2 ^ w ∧ b < 2 ^ w ∧ c < 2 ^ w ∧ d < 2 ^ w⌝
  post := fun (a, b, c, d) args ret =>
    ⌜args = [a, b, c, d] ∧ ret = if crossesPos a b c d then 1 else 0⌝

def crossesPosWCost : ℕ := 220

theorem crossesPosW_meets {w : ℕ} {p : Program} {f betP : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (crossesPosW betP))
    (hbet : Meets w p betP ((betweenPosWSpec w).withCost fun _ _ => betweenPosWCost)) :
    Meets w p f ((crossesPosWSpec w).withCost fun _ _ => crossesPosWCost) := by
  sep_enter ⟨a, b, c, d⟩ with ha hb hc hd
  sep_step from (a, b, c)
  sep_step from (b, a, d)
  sep_step -- if b1 == 1
  · sep_step -- if b2 == 1
    · unfold crossesPosWCost betweenPosWCost
      sep_run
      have h1 : betweenPos a b c = true := by cases h : betweenPos a b c <;> simp_all
      have h2 : betweenPos b a d = true := by cases h : betweenPos b a d <;> simp_all
      simp [crossesPos, h1, h2]
    · sep_step -- skip
      sep_step from (a, b, d)
      sep_step from (b, a, c)
      unfold crossesPosWCost betweenPosWCost
      sep_run
      all_goals (
        have h2 : betweenPos b a d = false := by cases h : betweenPos b a d <;> simp_all
        cases h3 : betweenPos a b d <;> cases h4 : betweenPos b a c <;> simp_all [crossesPos])
  · sep_step -- skip
    sep_step from (a, b, d)
    sep_step from (b, a, c)
    unfold crossesPosWCost betweenPosWCost
    sep_run
    all_goals (
      have h1 : betweenPos a b c = false := by cases h : betweenPos a b c <;> simp_all
      cases h3 : betweenPos a b d <;> cases h4 : betweenPos b a c <;> simp_all [crossesPos])

end MinorDecomp
