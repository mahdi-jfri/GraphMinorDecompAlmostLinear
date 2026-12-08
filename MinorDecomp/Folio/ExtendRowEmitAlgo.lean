module

public import MinorDecomp.Folio.TableQueryAlgo
public import WordRAM.Std.Array
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Concrete Row Extension Emitter (`ExtendRowEmitAlgo`, Operation 2)

Implements `extendRowEmitProg` (used by Operation 2 in Section 14)
via three clean single-loop procedures:
1. `mapOrigLabelsProg`: maps a single branch's original label list through `pos`.
2. `appendExtraLabelsProg`: appends the extra names placed on branch `u` by `pl`.
3. `extendRowEmitProg`: emits at `dstPtr` the encoding of the row `R` with its labels mapped
   through `pos` and the extra names placed by `pl`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 1: `mapOrigLabelsProg` -/

wram_def mapOrigLabelsProg (q, len, posPtr, out) {
  j := 0
  while j < len {
    idx := mem[q + j]
    nm := mem[posPtr + idx]
    mem[out + j] := nm
    j := j + 1
  }
  return out + len
}

/-! ## Section 2: `appendExtraLabelsProg` -/

wram_def appendExtraLabelsProg (u, extraLen, extraPtr, plPtr, out) {
  t := 0
  cnt := 0
  while t < extraLen {
    pt := mem[plPtr + t]
    if pt == u {
      nm := mem[extraPtr + t]
      mem[out + cnt] := nm
      cnt := cnt + 1
    } else {
      skip
    }
    t := t + 1
  }
  return cnt
}

/-! ## Section 3: `extendRowLabelsProg` and `extendRowEmitProg` -/

wram_def extendRowLabelsProg (mapLblP appExP : ℕ) (rN, q, posPtr, extraLen, extraPtr, plPtr, out) {
  mem[out] := rN
  out := out + 1
  q := q + 1
  u := 0
  while u < rN {
    len := mem[q]
    q := q + 1
    cntPos := out
    out := out + 1
    out := mapLblP(q, len, posPtr, out)
    q := q + len
    exCnt := appExP(u, extraLen, extraPtr, plPtr, out)
    out := out + exCnt
    mem[cntPos] := len + exCnt
    u := u + 1
  }
  return out
}

wram_def extendRowEmitProg (copyP lblLoopP : ℕ) (rPtr, posPtr, extraLen, extraPtr, plPtr, dstPtr) {
  rN := mem[rPtr]
  rM := mem[rPtr + 1]
  mem[dstPtr] := rN
  mem[dstPtr + 1] := rM
  x := copyP(rPtr + 2, dstPtr + 2, rM + rM)
  endOut := lblLoopP(rN, rPtr + 2 + rM + rM, posPtr, extraLen, extraPtr, plPtr, dstPtr + 2 + rM + rM)
  return endOut
}

end MinorDecomp
