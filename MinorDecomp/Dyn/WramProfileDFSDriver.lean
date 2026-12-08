module

public import MinorDecomp.Dyn.WramProfileDFSPush
import MinorDecomp.Wram.FastArithHook

/-!
# Top-Down Profile DFS Outer Driver (`[Dyn2023, Lemma 4.23, Step 2]`)

Verifies the outer loop `cqProfileDFS` (in `O(maxSteps · (B² + 1) + 1)`) and assembles
`profileDfsMod`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std
open scoped Classical

section CqProfileDFS

/-- Outer top-down profile DFS loop (`[Dyn2023, Lemma 4.23, Step 2]`): repeatedly invokes
`stepP` while `0 < top`, writing final `(nExp, nBlk)` into `pRes[1..3)` and returning `nExp`. -/
wram_def cqProfileDFS (stepP : ℕ)
    (pLeft, pRight, pBagLen, pBag, pInX, pProfFlat,
     pStack, top0, pExp, nExp0, pBlk, nBlk0, pRes, cap, B) {
  top := top0
  nExp := nExp0
  nBlk := nBlk0
  while 0 < top {
    _r := stepP(pLeft, pRight, pBagLen, pBag, pInX, pProfFlat,
                pStack, top, pExp, nExp, pBlk, nBlk, pRes, cap, B)
    top := mem[pRes]
    nExp := mem[pRes + 1]
    nBlk := mem[pRes + 2]
  }
  return nExp
}

def profileDfsMod : Module String :=
  ⟨[
    ("cqDfsPushChildren", fun _ => cqDfsPushChildren),
    ("cqProfileDfsStep", fun i => cqProfileDfsStep (i "cqCheckBlockage") (i "cqDfsPushChildren")),
    ("cqProfileDFS", fun i => cqProfileDFS (i "cqProfileDfsStep"))
  ]⟩

theorem profileDfsMod_noRand : profileDfsMod.NoRand := by
  wram_no_rand

end CqProfileDFS

end MinorDecomp.Dyn
