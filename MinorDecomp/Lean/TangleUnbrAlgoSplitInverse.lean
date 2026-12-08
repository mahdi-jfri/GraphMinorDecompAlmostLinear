module

public import WordRAM.Std.Array
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Updating reverse arena labels after a chipping split

The split of Lemma 11.4 gives the new arena edge for each moved chip edge.
The child's local copy numbers those edges consecutively. Writing each
index at its new arena edge updates the reverse lookup used when a queued
arena edge is sent to the local search store. The update visits only the
moved list, rather than the whole arena label array.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- Reverse-label array after the first `i` moved-edge entries have been
assigned their consecutive local indices. -/
def connChipSplitInversePrefix (R A : List ℕ) : ℕ → List ℕ
  | 0 => R
  | i+1 => (connChipSplitInversePrefix R A i).set (A.getD i 0) i

/-- Reverse-label writes retain the reserved array length. -/
theorem connChipSplitInversePrefix_length (R A : List ℕ) (i : ℕ) :
    (connChipSplitInversePrefix R A i).length = R.length := by
  induction i with
  | zero => rfl
  | succ i ih => simpa only [connChipSplitInversePrefix,List.length_set] using ih

wram_def connChipSplitInverse (inP, n, reverseP) {
  for i in 0 .. n {
    e := mem[inP+i]
    mem[reverseP+e] := i
  }
  return 0
}

/-- Only the moved prefix is read. Each arena edge in that prefix indexes
the existing reverse-label array. Repeated indices have last-write meaning. -/
def connChipSplitInverseSpec (w : ℕ) : Spec (List ℕ × List ℕ × ℕ) where
  pre := fun (A,R,n) args => ⨆ (inP : ℕ) (reverseP : ℕ),
    ⌜args = [inP,n,reverseP] ∧ n ≤ A.length ∧
      (∀ i < n, A.getD i 0 < R.length) ∧ n+1 < 2^w ∧
      inP+A.length < 2^w ∧ reverseP+R.length < 2^w⌝ *
    Assn.list inP A * Assn.list reverseP R
  post := fun (A,R,n) args result => ⨆ (inP : ℕ) (reverseP : ℕ),
    ⌜args = [inP,n,reverseP] ∧ result = 0⌝ *
    Assn.list inP A * Assn.list reverseP (connChipSplitInversePrefix R A n)

/-- Updating the child's reverse labels takes linear time in the moved
prefix, independent of the allocated arena capacity. -/
theorem connChipSplitInverse_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some connChipSplitInverse) :
    Meets w prog f ((connChipSplitInverseSpec w).withCost fun x _ => 60*x.2.2+100) := by
  sep_enter ⟨A,R,n⟩ with hn hidx hnWord hinWord hrWord
  sep_for (fun i (e0 : ℕ) => ⟨[inP,n,reverseP,i,e0], i ≤ n,
    30*(n-i)+5, [Assn.list inP A,Assn.list reverseP (connChipSplitInversePrefix R A i)]⟩)
    with e0
  · have hi : i < A.length := lt_of_lt_of_le hhi hn
    have hGet : A[i]'hi = A.getD i 0 := (List.getD_eq_getElem A 0 hi).symm
    have hIndex : A.getD i 0 < (connChipSplitInversePrefix R A i).length := by
      rw [connChipSplitInversePrefix_length]
      exact hidx i hhi
    have hrWord' : reverseP+(connChipSplitInversePrefix R A i).length < 2^w := by
      rwa [connChipSplitInversePrefix_length]
    sep_run
    simp only [connChipSplitInversePrefix,hGet]
  · sep_run

end MinorDecomp
