module

public import MinorDecomp.Drivers.DecomposeContracts
public import MinorDecomp.Planar.Statement
import MinorDecomp.Planar.Main
import Mathlib.Analysis.SpecialFunctions.Log.Base
import MinorDecomp.Wram.FastArithHook

/-!
# Planar targets and the cost by recursion level

The planar forcing bound rules out a width-test miss after the unrooted query
has excluded the target. For a nonplanar target, the sum of the costs at one
depth uses the total size of that level. The logarithmic number of depths
uses only the second half of the requested exponent.
-/

public section

namespace MinorDecomp

open scoped BigOperators

/-- Planar branch of Theorem 2.1 (Section 5). On a planar-target miss in the
minor query, the width test at the forcing bound must return a decomposition. -/
theorem widthTest_planar_hit {H G : Graph} (hH : H.IsSimple) (hp : H.EmbedsIn 2 True)
    (hG : G.IsValid) (hm : ¬ H.HasMinor G) {res : Option TreeDecomp}
    (hr : WidthTestResult G (planarForcingBound H.n) res) :
    ∃ D, res = some D ∧ D.IsTreeDecomposition G ∧
      ∀ t : Fin D.k, (D.bag t).card ≤ widthTestBound (planarForcingBound H.n) := by
  cases res with
  | some D => exact ⟨D, rfl, hr⟩
  | none => exact (hm (leaf_seymour H G hH hp hG hr)).elim

end MinorDecomp
