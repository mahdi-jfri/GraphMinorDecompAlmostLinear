module

public import MinorDecomp.Nest.BandAlgoLetterBuildProcs
import all MinorDecomp.Surface.PasteWords
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Sequential Simple-Face Paste Chains for the letter build (`BandAlgoLetterBuildPaste`)

Implements and verifies deterministic linear-time Word-RAM multi-paste chains for the letter build
of Lemma 10.7 (`lem:band-step` of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition
in Almost-Linear Time* (version of November 27, 2026)):

1. `lbPasteStep`: glues two encoded `NodeMap`s via `lbSimplePaste` (`NodeMap.pasteN`) and remaps
   tracked flag lists of both sides in place (`pasteInLN` and `pasteInRN`).
2. `lbPaste3`: 3 sequential pastes (`M₀ ⊕ M₁ ⊕ M₂ ⊕ M₃`), for the crosscap host (`χ = 1`).
3. `lbPaste4`: 4 sequential pastes (`M₀ ⊕ M₁ ⊕ M₂ ⊕ M₃ ⊕ M₄`), for the crosscap prism cycle
   (`k = 4`) and handle host (`χ = 0`).
4. `lbPaste8`: 8 sequential pastes (`M₀ ⊕ M₁ ⊕ … ⊕ M₈`), for the handle prism cycle (`k = 8`).
-/

namespace MinorDecomp.Nest

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp

/-! ## 1. `lbPasteStep`: Simple-Face Paste with Dual Flag Remapping -/

@[expose] public section

/-- Glue `(M₁, x1)` and `(M₂, x2)` along simple faces of length `m` via `lbSimplePaste`, then
in-place remap `c1` flags of `M₁` at `pF1` via `NodeMap.pasteInLN` (`addOff = 0`) and `c2` flags
of `M₂` at `pF2` via `NodeMap.pasteInRN` (`addOff = n1 = rk1[F1]`). Returns `P.encode.length`. -/
wram_def lbPasteStep (pasteP remapP : ℕ)
    (pM1, x1, pM2, x2, m, pWk, pOut, pF1, c1, pF2, c2) {
  f1 := mem[pM1]
  f2 := mem[pM2]
  k := pasteP(pM1, x1, pM2, x2, m, pWk, pOut)
  rk1 := pWk + 2 * f1
  n1 := mem[rk1 + f1]
  rk2 := pWk + 3 * f1 + 1 + 2 * f2
  t1 := remapP(pF1, c1, rk1, 0)
  t2 := remapP(pF2, c2, rk2, n1)
  return k
}

end

/-! ## 2. Sequential Multi-Paste Chains (`lbPaste3`, `lbPaste4`, `lbPaste8`) -/

@[expose] public section

/-- Three sequential simple-face pastes (`M₀ ⊕ M₁ ⊕ M₂ ⊕ M₃`), reading the updated seam flags
from `pTr[trOff + 0 .. trOff + 2]` after each step. Used directly for the crosscap host (`χ = 1`)
and as a building block for `lbPaste4` and `lbPaste8`. -/
wram_def lbPaste3 (stepP : ℕ)
    (pM0, pM1, y1, m1, pM2, y2, m2, pM3, y3, m3,
     pTr, cTr, trOff, pF1, c1, pF2, c2, pF3, c3,
     pWk1, pWk2, pWk3, pOut1, pOut2, pOut3) {
  xa1 := mem[pTr + trOff + 0]
  k1 := stepP(pM0, xa1, pM1, y1, m1, pWk1, pOut1, pTr, cTr, pF1, c1)
  xa2 := mem[pTr + trOff + 1]
  k2 := stepP(pOut1, xa2, pM2, y2, m2, pWk2, pOut2, pTr, cTr, pF2, c2)
  xa3 := mem[pTr + trOff + 2]
  k3 := stepP(pOut2, xa3, pM3, y3, m3, pWk3, pOut3, pTr, cTr, pF3, c3)
  return k3
}

/-- Four sequential simple-face pastes (`M₀ ⊕ M₁ ⊕ M₂ ⊕ M₃ ⊕ M₄`), built from `lbPaste3` plus one
`lbPasteStep`. Used for the crosscap prism cycle (`k = 4`) and handle host (`χ = 0`, `k = 4`). -/
wram_def lbPaste4 (paste3P stepP : ℕ)
    (pM0, pM1, y1, m1, pM2, y2, m2, pM3, y3, m3, pM4, y4, m4,
     pTr, cTr, trOff, pF1, c1, pF2, c2, pF3, c3, pF4, c4,
     pWk1, pWk2, pWk3, pWk4, pOut1, pOut2, pOut3, pOut4) {
  k3 := paste3P(pM0, pM1, y1, m1, pM2, y2, m2, pM3, y3, m3,
    pTr, cTr, trOff, pF1, c1, pF2, c2, pF3, c3,
    pWk1, pWk2, pWk3, pOut1, pOut2, pOut3)
  xa4 := mem[pTr + trOff + 3]
  k4 := stepP(pOut3, xa4, pM4, y4, m4, pWk4, pOut4, pTr, cTr, pF4, c4)
  return k4
}

/-- Eight sequential simple-face pastes (`M₀ ⊕ M₁ ⊕ … ⊕ M₈`), built from two calls to `lbPaste4`
at `trOff = 0` and `trOff = 4`. Used for the handle prism cycle (`k = 8`). -/
wram_def lbPaste8 (paste4P : ℕ)
    (pM0,
     pM1, y1, m1, pM2, y2, m2, pM3, y3, m3, pM4, y4, m4,
     pM5, y5, m5, pM6, y6, m6, pM7, y7, m7, pM8, y8, m8,
     pTr, cTr,
     pF1, c1, pF2, c2, pF3, c3, pF4, c4,
     pF5, c5, pF6, c6, pF7, c7, pF8, c8,
     pWk1, pWk2, pWk3, pWk4, pWk5, pWk6, pWk7, pWk8,
     pOut1, pOut2, pOut3, pOut4, pOut5, pOut6, pOut7, pOut8) {
  k4 := paste4P(pM0, pM1, y1, m1, pM2, y2, m2, pM3, y3, m3, pM4, y4, m4,
    pTr, cTr, 0, pF1, c1, pF2, c2, pF3, c3, pF4, c4,
    pWk1, pWk2, pWk3, pWk4, pOut1, pOut2, pOut3, pOut4)
  k8 := paste4P(pOut4, pM5, y5, m5, pM6, y6, m6, pM7, y7, m7, pM8, y8, m8,
    pTr, cTr, 4, pF5, c5, pF6, c6, pF7, c7, pF8, c8,
    pWk5, pWk6, pWk7, pWk8, pOut5, pOut6, pOut7, pOut8)
  return k8
}

end

@[expose] public section

end

@[expose] public section

end


end MinorDecomp.Nest
