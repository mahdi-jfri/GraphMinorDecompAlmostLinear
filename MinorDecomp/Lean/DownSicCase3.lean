module

public import MinorDecomp.Lean.DownSicSplitNode
public import MinorDecomp.Lean.DownWLCase3
import WordRAM.Std.Sort
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 9.2 at one node, inside the loop

The program `dwCase3` of Lemma 9.9 with `scSplitNode` runs Lemma 9.2 at the node `y`. Its proof
is an immediate specialization of `dwCase3_meets_gen`.
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

open DownWL

namespace SBDState

/-- **Lemma 9.2 at one node, in the loop.** -/
@[expose] abbrev scCase3Spec (w : ℕ) : Spec DwCase3In :=
  dwCase3SpecGen w (fun kk => 1 ≤ kk) (ScSplitOk w)

theorem scCase3_meets {w : ℕ} {p : Program} {f splitP : ℕ}
    (hp : p.procs[f]? = some (dwCase3 splitP))
    (hsplit : Meets w p splitP ((scSplitNodeSpec w).withCost fun x _ =>
      dwSplitCost x.kk x.kk (x.S.childArena x.y).length
        (lsSumInc x.S.hg.toHGraph (x.S.childArena x.y)))) :
    Meets w p f ((scCase3Spec w).withCost fun x _ =>
      dwSplitCost x.kk x.kk (x.S.childArena x.y).length
        (lsSumInc x.S.hg.toHGraph (x.S.childArena x.y)) + 100) :=
  dwCase3_meets_gen (costFn := fun S y kk =>
    dwSplitCost kk kk (S.childArena y).length (lsSumInc S.hg.toHGraph (S.childArena y)))
    hp hsplit

end SBDState

end MinorDecomp
