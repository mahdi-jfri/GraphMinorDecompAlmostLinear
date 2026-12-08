module

public import MinorDecomp.Lean.TangleUnbrAlgoSplitInverse
import MinorDecomp.Wram.FastArithHook

/-!
# Updating local and arena edge labels after a chipping split

The split operation returns the new arena IDs of the moved chip edges. The
child's local store uses consecutive edge IDs, followed by its boundary
edge. This entry copies the moved labels to that store, writes their reverse
labels, and installs the two new boundary labels. It changes only those
labels, with cost linear in the moved prefix length.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- Forward labels of the remaining and child local stores, the global
reverse labels, and the moved-edge prefix returned by the split operation. -/
structure ConnChipSplitLabelsIn where
  parent : List ℕ
  child : List ℕ
  reverse : List ℕ
  moved : List ℕ
  n : ℕ
  parentLocal : ℕ
  parentArena : ℕ
  childArena : ℕ

wram_def connChipSplitLabels (copyP inverseP : ℕ)
    (parentP, childP, reverseP, movedP, n, parentLocal, parentArena, childArena) {
  z := copyP(movedP, 0, childP, 0, n)
  z := inverseP(movedP, n, reverseP)
  mem[childP+n] := childArena
  mem[parentP+parentLocal] := parentArena
  mem[reverseP+parentArena] := parentLocal
  mem[reverseP+childArena] := n
  return 0
}

/-- The child prefix and both boundary mappings are retained exactly. The
source moved list and all array capacities are preserved. -/
def connChipSplitLabelsSpec (w : ℕ) : Spec ConnChipSplitLabelsIn where
  pre x args := ⨆ (parentP : ℕ) (childP : ℕ) (reverseP : ℕ) (movedP : ℕ),
    ⌜args = [parentP,childP,reverseP,movedP,x.n,x.parentLocal,x.parentArena,x.childArena] ∧
      x.n ≤ x.moved.length ∧ x.n < x.child.length ∧ x.parentLocal < x.parent.length ∧
      x.parentArena < x.reverse.length ∧ x.childArena < x.reverse.length ∧
      (∀ i < x.n, x.moved.getD i 0 < x.reverse.length) ∧ x.n+1 < 2^w ∧
      parentP+x.parent.length < 2^w ∧ childP+x.child.length < 2^w ∧
      reverseP+x.reverse.length < 2^w ∧ movedP+x.moved.length < 2^w⌝ *
    Assn.list parentP x.parent * Assn.list childP x.child * Assn.list reverseP x.reverse *
    Assn.list movedP x.moved
  post x args result := ⨆ (parentP : ℕ) (childP : ℕ) (reverseP : ℕ) (movedP : ℕ),
    ⌜args = [parentP,childP,reverseP,movedP,x.n,x.parentLocal,x.parentArena,x.childArena] ∧
      result = 0⌝ *
    Assn.list parentP (x.parent.set x.parentLocal x.parentArena) *
    Assn.list childP ((x.moved.take x.n ++ x.child.drop x.n).set x.n x.childArena) *
    Assn.list reverseP (((connChipSplitInversePrefix x.reverse x.moved x.n).set
      x.parentArena x.parentLocal).set x.childArena x.n) * Assn.list movedP x.moved

/-- The label update uses the standard slice copier and the verified moved
prefix scatter. Its cost depends on the chip length, not the arena capacity. -/
theorem connChipSplitLabels_meets {w : ℕ} {prog : Program} {f copyP inverseP : ℕ}
    (hp : prog.procs[f]? = some (connChipSplitLabels copyP inverseP))
    (hcopy : Meets w prog copyP ((copySliceSpec w).withCost fun x _ => 21*x.2.2.2.2+15))
    (hinverse : Meets w prog inverseP ((connChipSplitInverseSpec w).withCost fun x _ =>
      60*x.2.2+100)) :
    Meets w prog f ((connChipSplitLabelsSpec w).withCost fun x _ => 100*x.n+250) := by
  sep_enter x with hn hChild hParent hParentArena hChildArena hIdx hnWord hpWord hcWord hrWord hmWord
  have hw : 1 < 2^w := by wr_omega
  sep_step from (x.moved,x.child,0,0,x.n)
  have hChildShape : x.child.take 0 ++ ((x.moved.drop 0).take x.n ++ x.child.drop (0+x.n)) =
      x.moved.take x.n ++ x.child.drop x.n := by simp only [List.take_zero,List.drop_zero,
        List.nil_append,Nat.zero_add]
  sep_apply (congrArg (Assn.list childP) hChildShape)
  sep_step from (x.moved,x.reverse,x.n)
  have hChildLen : (x.moved.take x.n ++ x.child.drop x.n).length = x.child.length := by
    simp only [List.length_append,List.length_take,List.length_drop,Nat.min_eq_left hn]
    wr_omega
  have hRLen := connChipSplitInversePrefix_length x.reverse x.moved x.n
  have hRSetLen : ((connChipSplitInversePrefix x.reverse x.moved x.n).set
      x.parentArena x.parentLocal).length = x.reverse.length := by
    simpa only [List.length_set] using hRLen
  sep_run

end MinorDecomp
