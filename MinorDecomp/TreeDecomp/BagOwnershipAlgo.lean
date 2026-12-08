module

public import MinorDecomp.TreeDecomp.BagOwnershipCorrect
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 11.2 algorithm — Part 5: scratch space of the tree-rooting stage

For **Lemma 11.2 (Bag ownership)** (Section 11), `setupSpace n k teLen` is the
number of tank words used to root the decomposition tree, compute parents and highest bags, and
count the adhesion-pair records.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- Tank words used to root the decomposition tree, compute parents and highest bags, and count
the adhesion-pair records. -/
def setupSpace (n k teLen : ℕ) : ℕ :=
  4 * teLen + (k + 1 + 2 * teLen) + (k + k) + k + n

end MinorDecomp
