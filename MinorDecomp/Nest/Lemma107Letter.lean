module

public import MinorDecomp.Nest.Lemma107LetterHandleData
public import MinorDecomp.Nest.Lemma107LetterHandleSides
public import MinorDecomp.Nest.Lemma107LetterHandleSetupEx
public import MinorDecomp.Nest.LetterHandleRays
public import MinorDecomp.Nest.LetterHandleInput
public import MinorDecomp.Nest.Lemma107LetterCrossKind
public import MinorDecomp.Nest.Lemma107LetterHandleEnc
public import MinorDecomp.Nest.Lemma107LetterCrossRail
public import MinorDecomp.Nest.Lemma107LetterHandleRail
public import MinorDecomp.Nest.LetterHandleHost
public import MinorDecomp.Nest.LetterHandleHostSrcCells
public import MinorDecomp.Nest.Lemma107Full
public import MinorDecomp.Surface.Lemma101
public import MinorDecomp.Surface.Contract
public import MinorDecomp.Wall.CrosscapLemma106
import all MinorDecomp.Nest.Lemma107Full
import all MinorDecomp.Nest.Lemma107BandResult
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 10.7 for one letter

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) treats three kinds of band.
Lemma 10.1 uses it only for one letter: a crosscap `AA` or a handle `ABA^RB^R`. Here we put the two
letters together (`lemma107Letter`), each from its `BandSphereData` (`letterCrossKindData`,
`letterHandleData`) through `Lemma107KindHyp.ofData`, with the constant `wallBandStepD`.

All the parts are proved. For a crosscap, they are Lemma 10.6 (`Wall.lemma_10_6_single_crosscap`)
and the closed insides of the traces (`letterCrossEnclose_of_rail letterCrossRail`). For a
handle, they are the pieces of the band (`letterHandleSetup`), its traced sphere
(`letterHandleSphere`), the input of its host (`letterHandleInput`), its gap radial paths
(`letterHandleRays`), its host (`letterHandleHost`), and the closed insides of the traces. The
middle paths of these insides rest on one fact about the cells of the sources
(`letterHandleRail_of_cells letterHandleCells`). From the two letters we give Lemma 10.1 its
hypothesis `Lemma107Hyp` (`letterLemma107Hyp`, by `Lemma107Hyp.ofLetters`).
-/

namespace MinorDecomp

@[expose] public section

/-- **Lemma 10.7 for one letter**, for the crosscap and the handle, with the
computable constant `wallBandStepD`. Each letter has its `BandSphereData`
(`letterCrossKindData` with Lemma 10.6 for a crosscap, `letterHandleData`), and the last step of
lean2 turns it into Lemma 10.7 for that kind (`Lemma107KindHyp.ofData`). The middle paths of a
crosscap are `letterCrossRail`. The pieces of a handle band are `letterHandleSetup`, its traced
sphere is `letterHandleSphere`, the input of its host is `letterHandleInput`, its gap radial paths
are `letterHandleRays`, its host is `letterHandleHost`, and its middle paths come from
`letterHandleRail_of_cells letterHandleCells`. -/
def lemma107Letter : (ℓ : SurfaceLetter) → Lemma107KindHyp (.letter ℓ)
  | .crosscap => Lemma107KindHyp.ofData wallBandStepD wallBandStepD_computable
      (letterCrossKindData Wall.lemma_10_6_single_crosscap
        (letterCrossEnclose_of_rail letterCrossRail))
  | .handle => Lemma107KindHyp.ofData wallBandStepD wallBandStepD_computable
      (letterHandleData letterHandleSetup letterHandleSphere
        (letterHandleEnclose_of_rail (letterHandleRail_of_cells letterHandleCells))
        letterHandleInput letterHandleRays letterHandleHost)

/-- The hypothesis `Lemma107Hyp` of Lemma 10.1, from Lemma 10.7 for the two letters
(`Lemma107Hyp.ofLetters`). -/
def letterLemma107Hyp : Lemma107Hyp :=
  Lemma107Hyp.ofLetters lemma107Letter

/-- The constant of `letterLemma107Hyp` is `wallBandStepD`. -/
theorem letterLemma107Hyp_D (p : ℕ) :
    letterLemma107Hyp.D p = wallBandStepD p :=
  max_self (wallBandStepD p)

end

end MinorDecomp
