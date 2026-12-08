module

public import MinorDecomp.Nest.PlanarSplitHelpers
public import MinorDecomp.Nest.SphereInnerMerge
public import MinorDecomp.Nest.TwoHoleDiskBuild
public import MinorDecomp.Nest.Lemma107PlanarExt
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import MinorDecomp.Wram.FastArithHook

/-!
# Planar Band Inner-Merge Split (`m_lvl = some m0`, Lemma 10.8)

`planarMergeRingLt`: for a level `i < 3n + 2` of the two stacks of nested face cycles, the cycle
`g + 1 + i` exists when `g + 3n + 3 < s`.
-/

namespace MinorDecomp

public theorem planarMergeRingLt {s n g i : ℕ} (hi : i < 3 * n + 2) (hg : g + 3 * n + 3 < s) :
    g + 1 + i < s := by omega

public section

end

end MinorDecomp
