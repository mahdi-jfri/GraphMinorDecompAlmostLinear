module

public import MinorDecomp.Statement.Graph
public import WordRAM.Sep.CostSpec
public import WordRAM.Sep.Layout
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Skipping the lists in a rooted-minor witness

The rooted query returns original branch trees, while Theorem 2.1 needs
the branch vertex lists and the joining edges. A scan of the length words
locates the end of each list block without reading its entries.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep

/-- Locate the end of length-prefixed lists in a rooted-minor witness. -/
wram_def skipEncodedLists (self : ℕ) (a, num) {
  if num {
    len := mem[a]
    endPtr := self(a + 1 + len, num - 1)
    return endPtr
  } else {
    return a
  }
}

def skipEncodedListsSpec (w : ℕ) : Spec (List (List ℕ)) where
  pre := fun xs args => ⨆ a : ℕ,
    ⌜args = [a, xs.length] ∧ 1 < 2 ^ w ∧ a + (xs.flatMap encList).length < 2 ^ w⌝ *
    Assn.list a (xs.flatMap encList)
  post := fun xs args v => ⨆ a : ℕ,
    ⌜args = [a, xs.length] ∧ v = a + (xs.flatMap encList).length⌝ *
    Assn.list a (xs.flatMap encList)

/-- The list-block scan reads one word per list. -/
theorem skipEncodedLists_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some (skipEncodedLists f)) :
    Meets w p f ((skipEncodedListsSpec w).withCost fun xs _ => 45 * xs.length + 10) := by
  refine meets_of_below (fun xs _ => xs.length) hp fun N hN => ?_
  sep_enter xs with hNlen hw hfit
  cases xs with
  | nil =>
    simp only [List.length_nil, List.flatMap_nil] at *
    sep_run
  | cons l ls =>
    have hmem : (l :: ls).flatMap encList = l.length :: (l ++ ls.flatMap encList) := rfl
    have hlen : ((l :: ls).flatMap encList).length =
        1 + l.length + (ls.flatMap encList).length := by
      rw [hmem, List.length_cons, List.length_append]
      wr_omega
    have hfit' : a + 1 + l.length + (ls.flatMap encList).length < 2 ^ w := by wr_omega
    have hmeas : ls.length < N := by simpa using hNlen
    have hn : (l :: ls).length ≠ 0 := by simp
    rw [hmem]
    sep_apply Assn.list_cons a l.length _
    sep_apply Assn.list_append (a + 1) l (ls.flatMap encList)
    sep_step
    sep_step
    sep_step from ls
    have hretFit : endPtr < 2 ^ w := by wr_omega
    have hret : endPtr = a + ((l :: ls).flatMap encList).length := by wr_omega
    sep_apply (Assn.list_append (a + 1) l (ls.flatMap encList)).symm
    sep_apply (Assn.list_cons a l.length _).symm
    sep_run

end MinorDecomp
