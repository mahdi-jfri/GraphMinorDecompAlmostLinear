module

public import MinorDecomp.Drivers.WidthScan
import WordRAM.Syntax
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Scanning all bags for the width test

The scan follows the length prefixes of the encoded bags. It stops at the
first oversized bag or reaches the end, reusing the marker array at each call.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep

/-- Return one if all bags obey the bound and zero as soon as one exceeds it. -/
wram_def checkBagLists (countP self : ℕ) (a, num, marks, mark, limit) {
  if num {
    len := mem[a]
    c := countP(a + 1, len, marks, mark)
    if limit < c {
      return 0
    } else {
      ok := self(a + 1 + len, num - 1, marks, mark + 1, limit)
      return ok
    }
  } else {
    return 1
  }
}

/-- Scan the body of a length-prefixed bag encoding. Distinct marker values
are available up to the last bag in the list. -/
def checkBagListsSpec (w : ℕ) : Spec (List (List ℕ) × List ℕ × ℕ × ℕ) where
  pre := fun (bags, tags, mark, limit) args => ⨆ (a : ℕ) (m : ℕ),
    ⌜args = [a, bags.length, m, mark, limit] ∧ 1 < 2 ^ w ∧ limit < 2 ^ w ∧
      mark + bags.length < 2 ^ w ∧ a + (bags.flatMap encList).length < 2 ^ w ∧
      m + tags.length < 2 ^ w ∧ (∀ bag ∈ bags, ∀ v ∈ bag, v < tags.length) ∧
      (∀ v < tags.length, tags.getD v 0 < mark)⌝ *
    Assn.list a (bags.flatMap encList) * Assn.list m tags
  post := fun (bags, tags, mark, limit) args ok => ⨆ (a : ℕ) (m : ℕ) (next : List ℕ),
    ⌜args = [a, bags.length, m, mark, limit] ∧
      ok = (if ∀ bag ∈ bags, bag.toFinset.card ≤ limit then 1 else 0) ∧
      next.length = tags.length⌝ *
    Assn.list a (bags.flatMap encList) * Assn.list m next

/-- The bag-list scan of Lemma 5.3 costs linear time in the bag encoding. -/
theorem checkBagLists_meets {w : ℕ} {p : Program} {f countP : ℕ}
    (hp : p.procs[f]? = some (checkBagLists countP f))
    (hc : p.procs[countP]? = some countBag) :
    Meets w p f ((checkBagListsSpec w).withCost fun x _ => 120 * (x.1.flatMap encList).length + 20) := by
  classical
  have hcount := countBag_meets (w := w) hc
  refine meets_of_below (fun x _ => x.1.length) hp fun N hN => ?_
  sep_enter ⟨bags, tags, mark, limit⟩ with hNlen hw hlim hmark ha hm hvertices htags
  cases bags with
  | nil =>
    simp only [List.length_nil, List.flatMap_nil] at *
    sep_run
  | cons bag rest =>
    have hlen : ((bag :: rest).flatMap encList).length =
        1 + bag.length + (rest.flatMap encList).length := by
      simp [encList, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
    have ha' : a + 1 + bag.length < 2 ^ w := by wr_omega
    have hmark' : mark < 2 ^ w := by
      have h : mark ≤ mark + (bag :: rest).length := Nat.le_add_right _ _
      exact h.trans_lt hmark
    have hverts : ∀ v ∈ bag, v < tags.length := hvertices bag (by simp)
    have hmem : (bag :: rest).flatMap encList = bag.length :: (bag ++ rest.flatMap encList) := rfl
    rw [hmem]
    sep_apply Assn.list_cons a bag.length (bag ++ rest.flatMap encList)
    sep_apply Assn.list_append (a + 1) bag (rest.flatMap encList)
    have hn : (bag :: rest).length ≠ 0 := by simp
    sep_step
    sep_step
    sep_step from (bag, tags, mark) with hcount' hlenNext htagsNext
    sep_step
    · have hlarge : ¬ ∀ b ∈ bag :: rest, b.toFinset.card ≤ limit :=
        fun h => (Nat.not_le_of_lt hcond_1) (htagsNext.symm ▸ h bag (by simp))
      have hout : (if ∀ b ∈ bag :: rest, b.toFinset.card ≤ limit then 1 else 0) = 0 := by
        exact ite_eq_right hlarge
      sep_apply (Assn.list_append (a + 1) bag (rest.flatMap encList)).symm
      sep_apply (Assn.list_cons a bag.length (bag ++ rest.flatMap encList)).symm
      sep_run
    · have hsmall : bag.toFinset.card ≤ limit := htagsNext ▸ hcond_1
      have hvRest : ∀ b ∈ rest, ∀ v ∈ b, v < next.length := by
        intro b hb v hv
        rw [hcount']
        exact hvertices b (List.mem_cons_of_mem _ hb) v hv
      have htagRest : ∀ v < next.length, next.getD v 0 < mark + 1 :=
        fun v hv => Nat.lt_succ_of_le (hlenNext v hv)
      have hmeas : rest.length < N := by simpa using hNlen
      have hRestMark : mark + 1 + rest.length < 2 ^ w := by
        simp only [List.length_cons] at hmark
        wr_omega
      have hRestAddr : a + 1 + bag.length + (rest.flatMap encList).length < 2 ^ w := by wr_omega
      have hRestMem : m + next.length < 2 ^ w := by rwa [hcount']
      have hRestBudget : (bag ++ rest.flatMap encList).length = bag.length +
          (rest.flatMap encList).length := List.length_append
      sep_step from (rest, next, mark + 1, limit)
      have hresult : ok = (if ∀ b ∈ bag :: rest, b.toFinset.card ≤ limit then 1 else 0) := by
        have hpred : (∀ b ∈ bag :: rest, b.toFinset.card ≤ limit) ↔
            ∀ b ∈ rest, b.toFinset.card ≤ limit := by simp [hsmall]
        simpa only [hpred] using hok
      have hnext : next_1.length = tags.length := h_1.trans hcount'
      have hfit : ok < 2 ^ w := by
        rw [hok]
        split <;> wr_omega
      sep_apply (Assn.list_append (a + 1) bag (rest.flatMap encList)).symm
      sep_apply (Assn.list_cons a bag.length (bag ++ rest.flatMap encList)).symm
      sep_run

end MinorDecomp
