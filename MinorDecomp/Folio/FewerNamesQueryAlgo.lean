module

public import MinorDecomp.Folio.ExtendRowEmitAlgo
public import WordRAM.Std.Array
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Word-RAM Operation 2: Answering Queries for Fewer Names (Section 14)

This file implements:
1. `posContainsProg`: checks whether `target ∈ pos`.
2. `buildExtraPosProg`: builds the list `extra` of the name positions `i < a` that are not in `pos`.
3. `queryFewerNamesProg`: answers a query row `R` on fewer names `Y ⊆ X`
   (specified by `pos[0..posLen-1]` with `pos[j] = X.idxOf (Y[j])`) from a folio table on `X`,
   enumerating all placements `pl ∈ allLists (R.graph.n + 1) extra.length` and calling
   `tableLookupProg` until hit or miss.
4. `tableQueryMod`: deterministic linkable `Module String` bundling all table-query procedures.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 1: `posContainsProg` and `buildExtraPosProg` -/

wram_def posContainsProg (posLen, posPtr, target) {
  j := 0
  while j < posLen {
    pj := mem[posPtr + j]
    if pj == target {
      return 1
    } else {
      skip
    }
    j := j + 1
  }
  return 0
}

wram_def buildExtraPosProg (containsP : ℕ) (a, posLen, posPtr, extraBuf) {
  extraLen := 0
  i := 0
  while i < a {
    found := containsP(posLen, posPtr, i)
    if found == 0 {
      mem[extraBuf + extraLen] := i
      extraLen := extraLen + 1
    } else {
      skip
    }
    i := i + 1
  }
  return extraLen
}

/-! ## Section 2: `queryFewerNamesProg` -/

wram_def queryOnePlacementProg (extEmitP lookupP : ℕ)
    (a, rPtr, posPtr, extraLen, extraBuf, plBuf, extRowBuf, tblPtr, outPtr, lkpScr) {
  x := extEmitP(rPtr, posPtr, extraLen, extraBuf, plBuf, extRowBuf)
  endOut := lookupP(a, extRowBuf, tblPtr, outPtr, lkpScr)
  return endOut
}

/-- **Operation 2 Word-RAM procedure** (Section 14):
answers a query row `R` on fewer names `Y ⊆ X` (specified by `pos[0..posLen-1]` with
`pos[j] = X.idxOf (Y[j])`) from a folio table on `X` (`a = X.length`) at `tblPtr`.
Returns `endOut > outPtr` with a valid original witness at `outPtr` on hit, or `outPtr` on miss. -/
wram_def queryFewerNamesProg (extraPosP fillP odomP onePlP : ℕ)
    (a, posLen, posPtr, rPtr, tblPtr, outPtr, scratch) {
  rN := mem[rPtr]
  rM := mem[rPtr + 1]
  extraBuf := scratch
  plBuf := extraBuf + a
  extRowBuf := plBuf + a
  extLen := 2 + rM + rM + 1 + rN + a
  lkpScr := extRowBuf + extLen
  extraLen := extraPosP(a, posLen, posPtr, extraBuf)
  x := fillP(plBuf, extraLen, 0)
  base := rN + 1
  more := 1
  while more == 1 {
    endOut := onePlP(a, rPtr, posPtr, extraLen, extraBuf, plBuf, extRowBuf, tblPtr, outPtr, lkpScr)
    if outPtr < endOut {
      return endOut
    } else {
      more := odomP(extraLen, base, plBuf)
      skip
    }
  }
  return outPtr
}

/-! ## Section 3: Deterministic module `tableQueryMod` -/

/-- Deterministic linkable module bundling `tableLookup`, `extractFolioVec`, `extendRowEmit`,
and `queryFewerNames`. -/
def tableQueryMod : Module String := ⟨[
  ("rm_skipSrcEntry", fun idx => skipSrcEntryProg (idx "rm_skipEncLists")),
  ("rm_scanRowInSrc", fun idx => scanRowInSrcProg (idx "rm_rowIsoCheck") (idx "rm_skipSrcEntry")),
  ("rm_tableLookupHit", fun idx => tableLookupHitProg (idx "rm_skipEncLists") (idx "rm_pullbackWitness")),
  ("rm_tableLookup", fun idx => tableLookupProg (idx "rm_rowIsoCheck") (idx "rm_tableLookupHit") (idx "rm_skipSrcEntry")),
  ("rm_extractFolioVec", fun idx => extractFolioVecProg (idx "rm_specToRow") (idx "rm_scanRowInSrc")),
  ("rm_mapOrigLabels", fun _ => mapOrigLabelsProg),
  ("rm_appendExtraLabels", fun _ => appendExtraLabelsProg),
  ("rm_extendRowLabels", fun idx => extendRowLabelsProg (idx "rm_mapOrigLabels") (idx "rm_appendExtraLabels")),
  ("rm_extendRowEmit", fun idx => extendRowEmitProg (idx "copy") (idx "rm_extendRowLabels")),
  ("rm_posContains", fun _ => posContainsProg),
  ("rm_buildExtraPos", fun idx => buildExtraPosProg (idx "rm_posContains")),
  ("rm_queryOnePlacement", fun idx => queryOnePlacementProg (idx "rm_extendRowEmit") (idx "rm_tableLookup")),
  ("rm_queryFewerNames", fun idx => queryFewerNamesProg (idx "rm_buildExtraPos") (idx "fill")
    (idx "gfOdomNext") (idx "rm_queryOnePlacement"))
]⟩

theorem tableQueryMod_noRand : tableQueryMod.NoRand := by
  unfold tableQueryMod; wram_no_rand

end MinorDecomp
