module

public import MinorDecomp.Dyn.WramHeightImprove
import MinorDecomp.Wram.FastArithHook

/-!
# Outer Unbalanced-Prefix Driver (`[Dyn2023, §6.2, Claim 6.3]`)

Implements `hiGetUnbalStep` and `hiGetUnbalLoop`, the outer stack-driven DFS loop of the search
for the unbalanced prefix of `[Dyn2023, §6.2, Claim 6.3]`. Each step pops `(r, j)` from
`(pStN, pStJ)`, finds a longest root-to-leaf path and side-children via `hiLongestPath`, and
pushes qualifying side-children via `hiFilterPush`. The pure model of one step is
`hiUnbalStepModel`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std
open scoped Classical

section HiGetUnbalDriver

/-- Mutable stack state of `hiGetUnbalLoop`. -/
structure HiUnbalState where
  stN : List ℕ
  stJ : List ℕ
  outW : List ℕ

/-- Pure model of one popped `(r, j)` iteration of the unbalanced-prefix search
(`[Dyn2023, Claim 6.3]`):
pops `(r, j)` from the top of `(stN, stJ)`, appends the longest path from `r` to `outW`,
and if `j < a` pushes qualifying side-children at level `j + 1` via `hiFilterPushModel`. -/
def hiUnbalStepModel (cap a : ℕ) (leftList rightList heightList sizeList seqHList seqNList : List ℕ)
    (st : HiUnbalState) : HiUnbalState :=
  let top1 := st.stN.length - 1
  let r := st.stN.getD top1 0
  let j := st.stJ.getD top1 0
  let stN1 := st.stN.take top1
  let stJ1 := st.stJ.take top1
  let H := heightList.getD r 0
  let lp := hiLongestPathModel cap leftList rightList heightList H r
  let outW' := st.outW ++ lp.1
  if j < a then
    let hNext := seqHList.getD (j + 1) 0
    let nNext := seqNList.getD (j + 1) 0
    let pushed := hiFilterPushModel lp.2 heightList sizeList hNext nNext
    { stN := stN1 ++ pushed, stJ := stJ1 ++ List.replicate pushed.length (j + 1), outW := outW' }
  else
    { stN := stN1, stJ := stJ1, outW := outW' }

/-- One popped-pair step of the unbalanced-prefix search (`O(height(r) + 1)`): writes
`(top', wLen')` to `pRes[0..2)`. -/
wram_def hiGetUnbalStep (longPathP filterPushP : ℕ)
    (pLeft, pRight, pHeight, pSize, pSeqH, pSeqN,
     pStN, pStJ, top, pOutW, wLen, pSide, pSLenBox, pRes, cap, a) {
  top1 := top - 1
  r := mem[pStN + top1]
  j := mem[pStJ + top1]
  pLen := longPathP(pLeft, pRight, pHeight, cap, r, pOutW + wLen, pSide, pSLenBox)
  wLen1 := wLen + pLen
  if j < a {
    j1 := j + 1
    hNext := mem[pSeqH + j1]
    nNext := mem[pSeqN + j1]
    sLen := mem[pSLenBox]
    top2 := filterPushP(pSide, sLen, pHeight, pSize, hNext, nNext, j1, pStN, pStJ, top1)
    mem[pRes] := top2
    mem[pRes + 1] := wLen1
    return 0
  } else {
    mem[pRes] := top1
    mem[pRes + 1] := wLen1
    return 0
  }
}

/-- Outer stack-driven DFS loop of the unbalanced-prefix search (`[Dyn2023, Claim 6.3]`): runs
`stepP` while `0 < top`, returning the total prefix length `wLen`. -/
wram_def hiGetUnbalLoop (stepP : ℕ)
    (pLeft, pRight, pHeight, pSize, pSeqH, pSeqN,
     pStN, pStJ, top0, pOutW, wLen0, pSide, pSLenBox, pRes, cap, a) {
  top := top0
  wLen := wLen0
  while 0 < top {
    _r := stepP(pLeft, pRight, pHeight, pSize, pSeqH, pSeqN,
                pStN, pStJ, top, pOutW, wLen, pSide, pSLenBox, pRes, cap, a)
    top := mem[pRes]
    wLen := mem[pRes + 1]
  }
  return wLen
}

structure HiUnbalStepIn where
  cap : ℕ
  a : ℕ
  capSt : ℕ
  capW : ℕ
  capSide : ℕ
  leftList : List ℕ
  rightList : List ℕ
  heightList : List ℕ
  sizeList : List ℕ
  seqHList : List ℕ
  seqNList : List ℕ
  st : HiUnbalState

end HiGetUnbalDriver

end MinorDecomp.Dyn
