module

public import MinorDecomp.Nest.Lemma107LetterCrossData
public import MinorDecomp.Nest.Lemma107LetterCrossSphere
import MinorDecomp.Wram.FastArithHook

/-!
# The sphere data of a crosscap band, with the traced sphere

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026), for a band of one crosscap.
`letterCrossData` builds the `BandSphereData` from the traced sphere and the closed insides of its
traces. Here we put in the traced sphere (`letterCrossSphere`), so that only the closed insides
(`LetterCrossEncloseStatement`) and Lemma 10.6 for a crosscap are left as hypotheses.
-/

namespace MinorDecomp

@[expose] public section

/-- **The sphere data of a crosscap band, given the closed insides** (Lemma 10.7). This is
`letterCrossData` with the traced sphere `letterCrossSphere`. -/
theorem letterCrossKindData (hX : Wall.Lemma106CrosscapStatement)
    (hEnc : LetterCrossEncloseStatement) :
    Lemma107KindData wallBandStepD (.letter .crosscap) :=
  letterCrossData hX letterCrossSphere hEnc

end

end MinorDecomp
