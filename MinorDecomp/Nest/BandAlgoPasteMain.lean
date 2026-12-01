/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPasteTwo
public import MinorDecomp.Nest.BandAlgoPasteMath
public import WordRAM.Module
import WordRAM.Sep.Tactic

/-!
# Self-Contained Deterministic Word-RAM Module for Band Skeletons & Multi-Face Pasting (P3)

Completes the Word-RAM half of the skeleton-and-pasting component of the band-layers step for
**Lemma 10.7** (`lem:band-step`):

1. `bandPasteMany`: sequentially pastes `q` CSR-packed
   patches onto a host map while tracking all remaining patch host flags and output face flags, in
   `O(∑_{i < q} (F_i + F_patch_i + q + |tracked|))` time (linear at fixed `q ∈ {2, 3, 4, 8}`).
2. `bandPasteMod : Module String`: self-contained deterministic Word-RAM module with public entries
   `"bandBuildSkel"`, `"bandPasteTwo"`, `"bandPasteMany"` and verified `Meets` theorems.
-/

namespace MinorDecomp
open WordRAM WordRAM.Sep WordRAM.Std

/-! ## 1. Multi-Face Pasting (`bandPasteMany`) -/

@[expose] public section

/-- Sequentially paste `q` CSR-packed patches (`patchBuf`, `pOffs`, `pFlags`) onto `curBuf`
using `tmpBuf` and scratch arrays, remapping all remaining patch host flags and tracked output
flags in `allFlags` (`hFlags0 ++ tFlags0`) in place, returning the final encoded length. -/
wram_def bandPasteMany (pasteTwo copy zeroP : ℕ)
    (curBuf, patchBuf, pOffs, pFlags, allFlags, q, nTrack, tmpBuf,
      mk1, wl1, rk1, mk2, wl2, rk2) {
  curLen := 1 + 4 * mem[curBuf]
  for i in 0 .. q {
    hx := mem[allFlags + i]
    poff := mem[pOffs + i]
    px := mem[pFlags + i]
    rem := q + nTrack - i - 1
    outLen := pasteTwo(curBuf, hx, patchBuf + poff, px,
      mk1, wl1, rk1, mk2, wl2, rk2, allFlags + i + 1, rem, tmpBuf)
    r := zeroP(curBuf, curLen)
    r := copy(tmpBuf, curBuf, outLen)
    r := zeroP(tmpBuf, outLen)
    curLen := outLen
  }
  return curLen
}

end

/-! ## 2. Self-Contained Deterministic Word-RAM Module (`bandPasteMod`) -/

@[expose] public section

/-- Self-contained deterministic Word-RAM module for P3 skeleton construction and multi-face
pasting, with public entries `"bandBuildSkel"`, `"bandPasteTwo"`, `"bandPasteMany"`. -/
def bandPasteMod : Module String :=
  ⟨[("bp.subOne", fun _ => bandSubdivideOne),
    ("bp.subEdge", fun idx => bandSubdivideEdge (idx "bp.subOne")),
    ("bp.initBase", fun _ => bandInitBase),
    ("bp.buildTables", fun idx => bandBuildSkelTables (idx "bp.initBase") (idx "bp.subEdge")),
    ("bp.emitMap", fun _ => bandEmitEncodedMap),
    ("bandBuildSkel", fun idx => bandBuildSkelMain (idx "bp.buildTables") (idx "bp.emitMap")),
    ("bp.zero", fun _ => bandZero),
    ("bp.copy", fun _ => bandCopy),
    ("bp.remap", fun _ => bandRemapFlags),
    ("bp.pcPeriod", fun _ => pcPeriod),
    ("bp.pcMark", fun _ => pcMark),
    ("bp.pcRank", fun _ => pcRank),
    ("bp.pcEmitA", fun _ => pcEmitA),
    ("bp.pcEmitT2", fun _ => pcEmitT2),
    ("bp.pcEmitL", fun _ => pcEmitL),
    ("bp.pcEmitMap", fun idx => pcEmitMap
      (idx "bp.pcEmitA") (idx "bp.pcEmitT2") (idx "bp.pcEmitL")),
    ("bandPasteTwo", fun idx => bandPasteTwo
      (idx "bp.pcPeriod") (idx "bp.pcMark") (idx "bp.pcRank")
      (idx "bp.pcEmitMap") (idx "bp.remap") (idx "bp.zero")),
    ("bandPasteMany", fun idx => bandPasteMany
      (idx "bandPasteTwo") (idx "bp.copy") (idx "bp.zero"))]⟩

end

public theorem bandPasteMod_noRand : bandPasteMod.NoRand :=
  Module.noRand_of_check fun _ => rfl

/-- **P3 deterministic Word-RAM theorem (band & prism skeletons):** whenever `bandPasteMod` is
placed in a program `p`, `"bandBuildSkel"` constructs any of the five band/prism skeletons into
`NodeMap.encode` in linear time `O(E₀ + |flat|)`. -/
public theorem bandPasteMod_skel_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : bandPasteMod.Placed p idx) :
    Meets w p (idx "bandBuildSkel")
      ((bandBuildSkelMainSpec w).withCost fun x _ =>
        1100 * x.2.1 + 900 * x.2.2.2.2.2.2.2.length + 200) := by
  have hSub1 := bandSubdivideOne_meets (w := w) (hpl.get (n := "bp.subOne") (by simp [bandPasteMod]; rfl))
  have hSubE := bandSubdivideEdge_meets (w := w) (hpl.get (n := "bp.subEdge") (by simp [bandPasteMod]; rfl)) hSub1
  have hInit := bandInitBase_meets (w := w) (hpl.get (n := "bp.initBase") (by simp [bandPasteMod]; rfl))
  have hBld := bandBuildSkelTables_meets (w := w) (hpl.get (n := "bp.buildTables") (by simp [bandPasteMod]; rfl)) hInit hSubE
  have hEmi := bandEmitEncodedMap_meets (w := w) (hpl.get (n := "bp.emitMap") (by simp [bandPasteMod]; rfl))
  exact bandBuildSkelMain_meets (w := w) (hpl.get (n := "bandBuildSkel") (by simp [bandPasteMod]; rfl)) hBld hEmi

end MinorDecomp
