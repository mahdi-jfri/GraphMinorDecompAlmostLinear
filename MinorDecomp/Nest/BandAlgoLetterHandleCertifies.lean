module

public import MinorDecomp.Nest.BandAlgoLetterHandleCertChild
public import MinorDecomp.Nest.BandAlgoLetterHandleCertStrip
public import MinorDecomp.Nest.BandAlgoLetterHandleCertSkel
public import MinorDecomp.Nest.BandAlgoLetterBuildMain
import MinorDecomp.Wram.FastArithHook

/-!
# The handle program answers Lemma 10.7

Here we show that the words that `"bandLetterBuild"` writes for the handle program
`letterHandleDet idx st` answer Lemma 10.7 (`letterHandleDet_certifies`), for every strip output
`st` that meets the post of the strip cuts.

The proof gathers the parts built before. The strip output gives a run of the proof that the
program follows (`letterHandleRun_of_hit`). The run gives the chords of the sphere
(`lhPasteCert_nonempty`), and with them the given objects `G` of the handle, whose sphere and host
are those of the program (`lhGivenW_exists`). The band data of `G` has a child at level `0`
(`BandSphereData.l107ChildOf`), and the program writes the words of that child
(`letterHandleDet_cyl`), its vortex (`letterHandleDet_Vh`, `letterHandleDet_Eh`) and its embedding
(`letterHandleDet_vEmb`, `letterHandleDet_eEmb`). Then `bandLetterBuild_certifies_handle` gives the
answer.
-/

namespace MinorDecomp

open MinorDecomp.Nest

public section

attribute [local irreducible] letterHandleSphereDet letterPasteRingDet letterRing8SkelDet

/-- **The handle program answers Lemma 10.7.** For a handle band that meets the hypotheses of
Lemma 10.7, and a strip output `st` that meets the post of the strip cuts for some restriction of
the band, the words that `"bandLetterBuild"` writes for `letterHandleDet idx st` are an answer of
Lemma 10.7. -/
theorem letterHandleDet_certifies (idx : Lemma107Idx) (hℓ : idx.ℓ = .handle)
    (hpre : Lemma107Pre wallBandStepD idx) {st : LetterHandleStripOut}
    (hst : ∃ (H : LetterHandlePre idx) (cc : LetterHandleCropCert H) (M_CI0 : List ℕ) (rem : ℕ),
      LetterHandleStripHyp (letterHandleStripInput cc M_CI0 rem) st) :
    IsLemma107Answer wallBandStepD idx (letterHandleDet idx st).answerWords := by
  -- The facts of the band read off `Lemma107Pre`. They are proofs of one proposition, so they
  -- are the facts of the restricted graph in `hst`.
  have H := letterHandlePre_of idx hℓ hpre
  obtain ⟨_, cc, M_CI0, rem, hhyp⟩ := hst
  obtain ⟨run, hrun⟩ := letterHandleRun_of_hit cc hhyp
  obtain ⟨pc⟩ := lhPasteCert_nonempty hrun
  obtain ⟨G, hG, hGH, hG0⟩ := lhGivenW_exists pc
  have hA := lhData_isAssign G
  exact bandLetterBuild_certifies_handle idx hℓ H.hn H.hCyl H.hs H.hc_room H.hP H.hK H.hlink
    H.hgap (lhSetup hrun) G (letterHandleDet idx st) hGH.symm hG0.symm (lhRcD_Zl hrun).1
    (lhRcD_Zl hrun).2 (letterHandleDet_Vh G pc hG) (letterHandleDet_Eh G pc hG) (lhChild G hA)
    (letterHandleDet_vEmb G pc hG hA) (letterHandleDet_eEmb G pc hG hA)
    (letterHandleDet_cyl G pc hG hA)

end

end MinorDecomp
