module

public import MinorDecomp.Drivers.DecomposeContracts
public import WordRAM.Sep.CostSpec
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import WordRAM.Std.Bfs
import MinorDecomp.Wram.FastArithHook

/-!
# Counting the vertices of a bag

Lemma 5.3 tests bag order. Its input lists can repeat a vertex, so the scan
uses a marker array and counts a vertex on its first occurrence. A new marker
value permits reuse of the array on the next bag.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep

/-- Count distinct vertices in one bag, using the given positive marker value. -/
wram_def countBag (a, len, marks, mark) {
  i := 0
  count := 0
  while i < len {
    v := mem[a + i]
    old := mem[marks + v]
    if old == mark {
      skip
    } else {
      mem[marks + v] := mark
      count := count + 1
    }
    i := i + 1
  }
  return count
}

/-- A bag scan preserves the list and raises markers to at most the current
marker value. The next bag can reuse the array with a larger marker. -/
def countBagSpec (w : ℕ) : Spec (List ℕ × List ℕ × ℕ) where
  pre := fun (bag, tags, mark) args => ⨆ (a : ℕ) (m : ℕ),
    ⌜args = [a, bag.length, m, mark] ∧ 1 < 2 ^ w ∧ mark < 2 ^ w ∧
      a + bag.length < 2 ^ w ∧ m + tags.length < 2 ^ w ∧
      (∀ v ∈ bag, v < tags.length) ∧ (∀ v < tags.length, tags.getD v 0 < mark)⌝ *
    Assn.list a bag * Assn.list m tags
  post := fun (bag, tags, mark) args count => ⨆ (a : ℕ) (m : ℕ) (next : List ℕ),
    ⌜args = [a, bag.length, m, mark] ∧ count = bag.toFinset.card ∧
      next.length = tags.length ∧ (∀ v < next.length, next.getD v 0 ≤ mark)⌝ *
    Assn.list a bag * Assn.list m next

private def BagScanFact (bag : List ℕ) (n mark i count : ℕ) (tags : List ℕ) : Prop :=
  i ≤ bag.length ∧ tags.length = n ∧ count = (bag.take i).toFinset.card ∧
    ∀ v < n, tags.getD v 0 ≤ mark ∧ (tags.getD v 0 = mark ↔ v ∈ bag.take i)

private theorem count_take_le (bag : List ℕ) (i : ℕ) : (bag.take i).toFinset.card ≤ i :=
  (List.toFinset_card_le (l := bag.take i)).trans (by simp)

private theorem count_take_succ {bag : List ℕ} {i : ℕ} (hi : i < bag.length) :
    (bag.take (i + 1)).toFinset = insert bag[i] (bag.take i).toFinset := by
  rw [List.take_succ_eq_append_getElem hi]
  ext v
  simp only [List.mem_toFinset, List.mem_append, List.mem_singleton, Finset.mem_insert, or_comm]

private theorem count_step_new {bag tags : List ℕ} {n mark i count : ℕ}
    (h : BagScanFact bag n mark i count tags) (hi : i < bag.length)
    (hv : bag[i] < n) (hnew : tags.getD bag[i] 0 ≠ mark) :
    BagScanFact bag n mark (i + 1) (count + 1) (tags.set bag[i] mark) := by
  have hnot : bag[i] ∉ (bag.take i).toFinset := by
    simpa using fun hm => hnew ((h.2.2.2 _ hv).2.mpr hm)
  refine ⟨hi, by simpa using h.2.1, ?_, ?_⟩
  · rw [count_take_succ hi, Finset.card_insert_of_notMem hnot, h.2.2.1]
  · intro v hvn
    by_cases he : v = bag[i]
    · subst v
      have hidx : bag[i] < tags.length := h.2.1.symm ▸ hv
      rw [WordRAM.Std.getD_set_self hidx]
      simp only [le_refl, true_and, true_iff]
      rw [← List.mem_toFinset, count_take_succ hi]
      exact Finset.mem_insert_self _ _
    · rw [WordRAM.Std.getD_set_ne he]
      refine ⟨(h.2.2.2 _ hvn).1, (h.2.2.2 _ hvn).2.trans ?_⟩
      simp only [← List.mem_toFinset, count_take_succ hi, Finset.mem_insert, he, false_or]

private theorem count_step_old {bag tags : List ℕ} {n mark i count : ℕ}
    (h : BagScanFact bag n mark i count tags) (hi : i < bag.length)
    (hv : bag[i] < n) (hold : tags.getD bag[i] 0 = mark) :
    BagScanFact bag n mark (i + 1) count tags := by
  have hp : bag[i] ∈ (bag.take i).toFinset :=
    List.mem_toFinset.mpr ((h.2.2.2 _ hv).2.mp hold)
  have heq : (bag.take (i + 1)).toFinset = (bag.take i).toFinset := by
    rw [count_take_succ hi, Finset.insert_eq_of_mem hp]
  refine ⟨hi, h.2.1, heq ▸ h.2.2.1, fun v hvn => ?_⟩
  simpa only [← List.mem_toFinset, heq] using h.2.2.2 v hvn

/-- The distinct-vertex scan used in Lemma 5.3 takes linear time in the bag list. -/
theorem countBag_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some countBag) :
    Meets w p f ((countBagSpec w).withCost fun x _ => 60 * x.1.length + 25) := by
  sep_enter ⟨bag, tags, mark⟩ with hw hmark ha hm hv htags
  sep_step
  sep_step
  have hinit : BagScanFact bag tags.length mark 0 0 tags := by
    refine ⟨Nat.zero_le _, rfl, by simp, fun v h => ?_⟩
    exact ⟨(htags v h).le, iff_of_false (htags v h).ne (by simp)⟩
  sep_while (fun (st : ℕ × ℕ × List ℕ × ℕ × ℕ) =>
      (⟨[a, bag.length, m, mark, st.1, st.2.1, st.2.2.2.1, st.2.2.2.2],
        BagScanFact bag tags.length mark st.1 st.2.1 st.2.2.1,
        55 * (bag.length - st.1) + 12,
        [Assn.list a bag, Assn.list m st.2.2.1]⟩ : SInv))
      (fun st => bag.length - st.1) from (0, 0, tags, 0, 0) with ⟨i, count, cur, v0, old0⟩
  · have hlen := hinv.2.1
    have hvi : bag[i] < tags.length := hv _ (List.getElem_mem hcond)
    have hci : count ≤ i := hinv.2.2.1 ▸ count_take_le bag i
    sep_step
    sep_step
    sep_step
    · have hstep := count_step_old hinv hcond hvi
          (by rw [List.getD_eq_getElem _ _ (by wr_omega), ← hold]; exact hcond_1)
      sep_run
    · have hstep := count_step_new hinv hcond hvi
          (by rw [List.getD_eq_getElem _ _ (by wr_omega), ← hold]; exact hcond_1)
      sep_run
  · have hi : i = bag.length := le_antisymm hinv.1 hcond
    have hcount : count = bag.toFinset.card := by simpa [hi] using hinv.2.2.1
    have hlen := hinv.2.1
    have hvalues : ∀ v < cur.length, cur.getD v 0 ≤ mark :=
      fun v hv => (hinv.2.2.2 v (hlen ▸ hv)).1
    have hfit : count < 2 ^ w := by
      rw [hcount]
      exact lt_of_le_of_lt (List.toFinset_card_le bag) (by wr_omega)
    sep_run

end MinorDecomp
