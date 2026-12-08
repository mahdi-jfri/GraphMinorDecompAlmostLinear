module

public import MinorDecomp.Lean.TDToSBDAff
import MinorDecomp.Wram.FastArithHook

/-!
# Initial local and arena edge labels for the chipping loop

The copied source and the initial star's center both number their edges
consecutively. The initial forward and reverse maps therefore contain the
identity prefix. This entry reuses the affine writer for both arrays and
leaves all reserved suffix cells unchanged. Its work is linear in the actual
edge count, independent of the reserved capacities.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

wram_def connChipInitLabels (affP : ℕ) (forwardP, reverseP, n) {
  z := affP(forwardP,n,1,0,1,0)
  z := affP(reverseP,n,1,0,1,0)
  return 0
}

/-- The two label arrays have room for the source's edge count, with direct
word bounds on their actual allocation addresses. -/
def connChipInitLabelsSpec (w : ℕ) : Spec (List ℕ × List ℕ × ℕ) where
  pre := fun (F,R,n) args => ⨆ (forwardP : ℕ) (reverseP : ℕ),
    ⌜args = [forwardP,reverseP,n] ∧ n ≤ F.length ∧ n ≤ R.length ∧
      forwardP+F.length < 2^w ∧ reverseP+R.length < 2^w ∧ n+1 < 2^w⌝ *
    Assn.list forwardP F * Assn.list reverseP R
  post := fun (F,R,n) args result => ⨆ (forwardP : ℕ) (reverseP : ℕ),
    ⌜args = [forwardP,reverseP,n] ∧ result = 0⌝ *
    Assn.list forwardP (affList F 1 0 1 0 n) * Assn.list reverseP (affList R 1 0 1 0 n)

/-- Initializing both maps visits only their used edge prefix. -/
theorem connChipInitLabels_meets {w : ℕ} {prog : Program} {f affP : ℕ}
    (hp : prog.procs[f]? = some (connChipInitLabels affP))
    (haff : Meets w prog affP ((affWriteSpec w).withCost fun x _ => 25*x.2.1+12)) :
    Meets w prog f ((connChipInitLabelsSpec w).withCost fun x _ => 70*x.2.2+100) := by
  sep_enter ⟨F,R,n⟩ with hF hR hfWord hrWord hnWord
  have hFitF : n = 0 ∨ 1*(n-1)+0 < F.length := by wr_omega
  have hFitR : n = 0 ∨ 1*(n-1)+0 < R.length := by wr_omega
  have hForward : forwardP+1*n+0 < 2^w := by wr_omega
  have hReverse : reverseP+1*n+0 < 2^w := by wr_omega
  have hValue : 1*n+0 < 2^w := by wr_omega
  have hw : 1 < 2^w := by wr_omega
  sep_step from (F,n,1,0,1,0)
  sep_step from (R,n,1,0,1,0)
  sep_run

/-- A used label of either initialized array is the edge's own index. -/
theorem connChipInitLabels_getD {F : List ℕ} {n i : ℕ} (hn : n ≤ F.length) (hi : i < n) :
    (affList F 1 0 1 0 n).getD i 0 = i := by
  simpa only [Nat.one_mul,Nat.add_zero] using
    getD_affList_hit (xs := F) (s := 1) (o := 0) (c := 1) (d := 0)
      (n := n) (i := i) (p := i) (by wr_omega) hi (by wr_omega) (lt_of_lt_of_le hi hn)

end MinorDecomp
