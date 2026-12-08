/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereChordPiecesNeeds
import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereChordPiecesNeedsA
import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereChordPiecesNeedsB
import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereChordPiecesNeedsOk
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d), Item 1: Proof of `LhRunChordPiecesNeedsOfPre`

Assembles `lhRunChordPiecesNeedsOfPre_holds : LhRunChordPiecesNeedsOfPre` from:
- the structural, boundary, path, and edge-count lemmas in
  `BandAlgoLetterHandleRunSphereChordPiecesNeedsA.lean`,
- the space and cost budget lemmas in `BandAlgoLetterHandleRunSphereChordPiecesNeedsB.lean`, and
- `lhRunChordPiecesNeeds_ok_room` in `BandAlgoLetterHandleRunSphereChordPiecesNeedsOk.lean`.
-/

namespace MinorDecomp

/-- **Proof of `LhRunChordPiecesNeedsOfPre`:** the pure facts of the precondition of
`lhRunBuildChordPiecesSpec` imply every field of `LhRunChordPiecesNeeds w idx st`. -/
public theorem lhRunChordPiecesNeedsOfPre_holds : LhRunChordPiecesNeedsOfPre := by
  intro w idx st pIn pCr pRc0 pRc1 pRf hp rem hℓ hpre hst hpIn hpCr hpRc0 hpRc1 hpRf hhp hw128
  have hHole := lhRunChordPiecesNeeds_hole_lt w idx st pIn pCr pRc0 pRc1 pRf hp rem
    hℓ hpre hst hpIn hpCr hpRc0 hpRc1 hpRf hhp hw128
  have hLens := lhRunChordPiecesNeeds_lens w idx st pIn pCr pRc0 pRc1 pRf hp rem
    hℓ hpre hst hpIn hpCr hpRc0 hpRc1 hpRf hhp hw128
  have hRails := lhRunChordPiecesNeeds_rails w idx st pIn pCr pRc0 pRc1 pRf hp rem
    hℓ hpre hst hpIn hpCr hpRc0 hpRc1 hpRf hhp hw128
  have hOkRoom := lhRunChordPiecesNeeds_ok_room w idx st pIn pCr pRc0 pRc1 pRf hp rem
    hℓ hpre hst hpIn hpCr hpRc0 hpRc1 hpRf hhp hw128
  exact {
    n_ge := lhRunChordPiecesNeeds_n_ge w idx st pIn pCr pRc0 pRc1 pRf hp rem
      hℓ hpre hst hpIn hpCr hpRc0 hpRc1 hpRf hhp hw128
    hole_lt := hHole
    parts := lhRunChordPiecesNeeds_parts w idx st pIn pCr pRc0 pRc1 pRf hp rem
      hℓ hpre hst hpIn hpCr hpRc0 hpRc1 hpRf hhp hw128
    corners := lhRunChordPiecesNeeds_corners w idx st pIn pCr pRc0 pRc1 pRf hp rem
      hℓ hpre hst hpIn hpCr hpRc0 hpRc1 hpRf hhp hw128
    meta0 := lhRunChordPiecesNeeds_meta0 w idx st pIn pCr pRc0 pRc1 pRf hp rem
      hℓ hpre hst hpIn hpCr hpRc0 hpRc1 hpRf hhp hw128 hHole
    banks := lhRunChordPiecesNeeds_banks w idx st pIn pCr pRc0 pRc1 pRf hp rem
      hℓ hpre hst hpIn hpCr hpRc0 hpRc1 hpRf hhp hw128
    xb_len := hLens.1
    yb_len := hLens.2.1
    lam_len := hLens.2.2.1
    om_len := hLens.2.2.2.1
    gap_len := hLens.2.2.2.2
    rails_len := hRails.1
    rails_e := hRails.2
    ok := hOkRoom.1
    room := hOkRoom.2
    edges_len := lhRunChordPiecesNeeds_edges_len w idx st pIn pCr pRc0 pRc1 pRf hp rem
      hℓ hpre hst hpIn hpCr hpRc0 hpRc1 hpRf hhp hw128
    space := lhRunChordPiecesNeeds_space w idx st pIn pCr pRc0 pRc1 pRf hp rem
      hℓ hpre hst hpIn hpCr hpRc0 hpRc1 hpRf hhp hw128
    cost := lhRunChordPiecesNeeds_cost w idx st pIn pCr pRc0 pRc1 pRf hp rem
      hℓ hpre hst hpIn hpCr hpRc0 hpRc1 hpRf hhp hw128
  }

end MinorDecomp
