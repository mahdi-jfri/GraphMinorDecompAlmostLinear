/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunSpheresSpec
public import MinorDecomp.Nest.BandAlgoGluePlanar
public import MinorDecomp.Nest.BandAlgoGluePlanarSphere
import MinorDecomp.Wram.FastArithHook

/-!
# The Spec of Stage (f) (`lpRunPack`)

Stage (f) of the planar picture run (call 28) writes the output words `planarPictureWordsDet I st`
and stores their pointer and length at `hp`, `hp + 1`. It reads the tables of stage (e) through its
descriptor, the selector mask `zMask` of stage (b), the number `g` of stage (a), and the cycles of
stage (d) (the cycles of the two spheres are the cycles `D1`, `D2` of stage (d)).

`lpRunPack` makes six calls:

1. the pointer and size tables of the sphere of opening `0` (`lpRunPackSphPrep`), from the
   descriptors of stages (d) and (e), at `q`;
2. the words of that sphere (`lpPackSphereWords`) at `q + 86`;
3. the same two steps for opening `1`, with its tables at `q + 25`, and its words right after the
   words of the first sphere;
4. the pointer and size tables of the band (`lpRunPackBandPrep`) at `q + 50`;
5. the output words (`lpPackBandWords`) right after the words of the two spheres.

The free memory of stage (f) starts at `q` (`lpRunPackSpace`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- The words of stage (f) from `q`: the tables of the two spheres and of the band, the words of
the two spheres, and the output words. -/
noncomputable def lpRunPackSpace (I : Lemma107PlanarInput) (st : PlanarStripOut) : ℕ :=
  86 + (lpSphereWords (planarPictureDet I st).sh.sph0).length +
    (lpSphereWords (planarPictureDet I st).sh.sph1).length + (planarPictureWordsDet I st).length

/-- The facts that stage (f) needs: the lengths of the parts of the output words, the lengths
of the face lists of the two spheres, and the number of level masks of the two spheres. -/
structure LpRunPackFacts (I : Lemma107PlanarInput) (st : PlanarStripOut) : Prop where
  hlens : (PlanarBandPackInput.ofDet I st).ValidLens
  hfa0 : (planarPictureDet I st).sh.sph0.faceAs.length =
    (planarPictureDet I st).sh.sph0.cells.length
  hfb0 : (planarPictureDet I st).sh.sph0.faceBs.length =
    (planarPictureDet I st).sh.sph0.cells.length
  hfa1 : (planarPictureDet I st).sh.sph1.faceAs.length =
    (planarPictureDet I st).sh.sph1.cells.length
  hfb1 : (planarPictureDet I st).sh.sph1.faceBs.length =
    (planarPictureDet I st).sh.sph1.cells.length
  hinV0 : (planarPictureDet I st).sh.sph0.insideV.length = 3 * I.n + 2
  hinV1 : (planarPictureDet I st).sh.sph1.insideV.length = 3 * I.n + 2

/-- The numbers that stage (f) writes as words fit in a word. -/
def LpRunPackBounds (I : Lemma107PlanarInput) (st : PlanarStripOut) (w : ℕ) : Prop :=
  let pic := planarPictureDet I st
  pic.sh.sph0.fOpen < 2 ^ w ∧ pic.sh.sph0.fOut < 2 ^ w ∧ pic.sh.sph1.fOpen < 2 ^ w ∧
    pic.sh.sph1.fOut < 2 ^ w ∧ pic.cr.g < 2 ^ w ∧ pic.sh.hole0 < 2 ^ w ∧ pic.sh.hole1 < 2 ^ w ∧
    20 < 2 ^ w

/-- Stage (f): the output words of the planar picture step. -/
wram_def lpRunPack (prepSP packSP prepBP packBP : ℕ) (nI, gn, gm, pCD, pRD, pYD, pSD, hp, q) {
  r := prepSP(nI, pYD, pSD, 0, q)
  len0 := packSP(q, q + 18, q + 86)
  r := prepSP(nI, pYD, pSD, 1, q + 25)
  len1 := packSP(q + 25, q + 43, q + 86 + len0)
  r := prepBP(nI, gn, gm, pCD, pRD, pSD, q + 50, q + 86, len0, len1)
  len := packBP(q + 50, q + 62, q + 71, q + 86 + len0 + len1, hp)
  return len
}

/-- Time of stage (f): the words of the two spheres, the output words, and `1000` for the tables
and the glue. It is linear in the number of output words. -/
noncomputable def lpRunPackCost (I : Lemma107PlanarInput) (st : PlanarStripOut) : ℕ :=
  lpPackSphereWordsCost (planarPictureDet I st).sh.sph0 +
    lpPackSphereWordsCost (planarPictureDet I st).sh.sph1 +
    lpPackBandWordsCost (PlanarBandPackInput.ofDet I st) + 1000

end

end MinorDecomp
