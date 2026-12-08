/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunHostAt
public import MinorDecomp.Nest.BandAlgoPlanarRunSpheresBand
import MinorDecomp.Wram.FastArithHook

/-!
# The Spec of Stage (e) (`lpRunSpheresHost`)

Stage (e) of the planar picture run (calls 21 to 27) builds the two opening spheres, the host
rendition and the outputs of the band, from the tables of stages (a) to (d). It works in five
parts, each a call:

1. the slot size `S` (`lpRunSpheresCap`): each slot of `S` words holds one table of a sphere or of
   the host;
2. the sphere of opening `0`, then of opening `1` (`lpRunSpheresSphAt`), each in `31` slots and
   the masks of all levels;
3. the host peel (`lpRunHostAt`) in `34` slots;
4. the outputs of the band (`lpRunSpheresBandAt`);
5. the descriptor of stage (e) (`lpRunSpheresDescAt`).

The memory of stage (e) starts at `hp`: the `67` words of the descriptor, the two spheres, the
host, and the block of the band outputs (`lpRunSpheresSpace`). The post holds the tables of
`lpRunSpheresTabs` with the descriptor at `hp`.

The facts that stage (e) needs (`LpRunSpheresFacts`) are the facts of the two sphere peels, of the
host peel and of the band outputs, the ends of the two openings, and the chord tables of the two
spheres.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- The slot size of stage (e): each slot holds the largest table put there, namely twice the
flags of the refined band, ten words for each cell, the flat lists of the cells and of the
traces, the two lists of an opening, and the levels. The peeled maps have at most the flags of the
refined band, so these bounds also cover the tables of the peeled maps. -/
noncomputable def lpRunSpheresCapOf (I : Lemma107PlanarInput) (st : PlanarStripOut) : ℕ :=
  let rc2 := planarRectDet I (planarCropDet I) st
  let rb := lpRunRB I st
  let cyc := planarCyclesDet I (planarCropDet I) rc2 rb
  4 * rb.M_ref.F + 14 * rb.surfCells.length + (rb.surfCells.map Cell.ports).flatten.length +
    (rb.surfCells.map Cell.verts).flatten.length + (rb.surfCells.map Cell.edges).flatten.length +
    3 * (cyc.Γ1.flatten.length + cyc.Γ2.flatten.length) + rc2.inR.length + rc2.inL.length +
    rb.inG1.length + rb.inG2.length + 3 * I.n + 30

/-- The data of stage (e) with the chord table `surfCh` of stage (c). -/
noncomputable abbrev lpRunSphZ (I : Lemma107PlanarInput) (st : PlanarStripOut) (surfCh : List ℕ)
    (hout : (lpRunRB I st).outer_ref < (lpRunRB I st).M_ref.F) : LpRunSphStIn :=
  ⟨I, st, surfCh, lpRunSpheresCapOf I st, hout⟩

/-- The data of the band outputs of stage (e), as values of `planarPictureDet`. -/
noncomputable def lpRunBandData (I : Lemma107PlanarInput) (st : PlanarStripOut) : LpRunBandIn :=
  let cr := planarCropDet I
  let rc2 := planarRectDet I cr st
  let cyc := planarCyclesDet I cr rc2 (planarRefBandDet cr rc2)
  let sh := (planarPictureDet I st).sh
  ⟨I, sh.sph0.ports, sh.sph1.ports, cyc.D1.map Cycle.verts, cyc.D2.map Cycle.verts, sh.sph0.M,
    sh.sph1.M, cr.vMask_g, rc2.zMask, rc2.rectVMask, cr.eMask_g, rc2.rectEMask, rc2.selAll⟩

/-- The words of the block of the band outputs: the scratch words of the out masks, `Vout`,
`Eout`, six work masks, the cuts and joins of both openings, the selector and the entry arrays. -/
def lpRunBandSpace (n m nI g0 g1 : ℕ) : ℕ := 2 + 5 * m + 8 * n + 3 * g0 + 3 * g1 + nI

/-- The words of stage (e) from `hp`: the descriptor, the two spheres, the host and the band. -/
noncomputable def lpRunSpheresSpace (I : Lemma107PlanarInput) (st : PlanarStripOut) : ℕ :=
  let S := lpRunSpheresCapOf I st
  let G := I.S.graph
  67 + 2 * lpRunSphSpace S I.n G.n G.m + 34 * S +
    lpRunBandSpace G.n G.m I.n (I.nG ⟨0, by decide⟩) (I.nG ⟨1, by decide⟩)

/-- The facts that stage (e) needs: the outer face of the refined band is a face; the facts of the
two sphere peels, of the host peel and of the band outputs; the ends of the two openings are
vertices; and the chord tables that the sphere peels build agree with the chords of the
spheres. -/
structure LpRunSpheresFacts (I : Lemma107PlanarInput) (st : PlanarStripOut) (surfCh : List ℕ) :
    Prop where
  hout : (lpRunRB I st).outer_ref < (lpRunRB I st).M_ref.F
  hsph0 : ((lpRunSphZ I st surfCh hout).sph 0).Ok
  hsph1 : ((lpRunSphZ I st surfCh hout).sph 1).Ok
  hhost : (lpRunSphZ I st surfCh hout).host.Ok
  hband : (lpRunBandData I st).Ok
  hends : (planarRectDet I (planarCropDet I) st).x1 < I.S.graph.n ∧
    (planarRectDet I (planarCropDet I) st).xR < I.S.graph.n ∧
    (planarRectDet I (planarCropDet I) st).yR < I.S.graph.n ∧
    (planarRectDet I (planarCropDet I) st).y1 < I.S.graph.n
  hch0 : LpSphChordOk (planarPictureDet I st).sh.sph0 ((lpRunSphZ I st surfCh hout).sph 0).pl.ch
  hch1 : LpSphChordOk (planarPictureDet I st).sh.sph1 ((lpRunSphZ I st surfCh hout).sph 1).pl.ch

/-- Stage (e): the two opening spheres, the host rendition and the outputs of the band. It returns
the first word after the words it uses, which the descriptor part `lpRunSpheresDescAt` computes:
the end of the band block. The returns of the other parts are not used, so they share the
register `r` (fewer registers make each proof step cheaper). -/
wram_def lpRunSpheresHost (capP sphAtP hostAtP bandAtP descAtP : ℕ)
    (nI, s, gn, gm, pIn, pCD, pRD, pFD, pYD, hp) {
  S := capP(nI, pRD, pFD, pYD)
  sz := 31 * S + (3 * nI + 2) * gn + (3 * nI + 2) * gm + (3 * nI + 2) * gn + (3 * nI + 2) * gm +
    (3 * nI + 2) * (5 * S)
  b0 := hp + 67
  b1 := b0 + sz
  bh := b1 + sz
  q := bh + 34 * S
  r := sphAtP(0, nI, gn, gm, S, pRD, pFD, pYD, b0)
  r := sphAtP(1, nI, gn, gm, S, pRD, pFD, pYD, b1)
  hl := hostAtP(nI, S, pFD, pYD, bh, b0 + 26 * S, b1 + 26 * S)
  r := bandAtP(pIn, s, nI, gn, gm, S, pCD, pRD, pFD, pYD, b0, b1, q)
  r := descAtP(pIn, nI, gn, gm, S, pRD, pFD, pYD, hp, b0, b1, bh, q, hl)
  return r
}

/-- Spec of stage (e). The input is the input of the run, the output of the strip call, the
place of the input words, the pointer records of stages (a) to (d) and the chord table of
stage (c). The pre holds the input words and the tables of stages (a) to (d); the post adds the
tables of stage (e) (`lpRunSpheresTabs`), with the descriptor at `hp` and chord tables that agree
with the chords of the two spheres, and the return value is `hp + lpRunSpheresSpace I st`. -/
noncomputable def lpRunSpheresHostSpec (w : ℕ) :
    Spec (Lemma107PlanarInput × PlanarStripOut × ℕ × LpRunCropPtrs × LpRunRectPtrs ×
      LpRunRefBandPtrs × LpRunCyclesPtrs × List ℕ) where
  pre := fun (I, st, inPtr, ptCrop, ptRect, ptRef, ptCyc, surfCh) args =>
    ⨆ (hp : ℕ),
      ⌜args = [I.n, I.s, I.S.graph.n, I.S.graph.m, inPtr, ptCrop.pDesc, ptRect.pDesc,
          ptRef.pDesc, ptCyc.pDesc, hp] ∧
        LpRunSpheresFacts I st surfCh ∧
        surfCh.length = 10 * (lpRunRB I st).surfCells.length ∧
        ptCrop.Fits I w ∧ ptRect.Fits I st w ∧ ptRef.Fits I st w ∧ ptCyc.Fits I st w ∧
        inPtr + I.enc.length < 2 ^ w ∧ hp + lpRunSpheresSpace I st < 2 ^ w⌝ *
      Assn.list inPtr I.enc * lpRunCropTabs I ptCrop * lpRunRectTabs I st ptRect *
      lpRunRefBandTabs I st ptRef surfCh * lpRunCyclesTabs I st ptCyc *
      Assn.free hp (lpRunSpheresSpace I st)
  post := fun (I, st, inPtr, ptCrop, ptRect, ptRef, ptCyc, surfCh) args ret =>
    ⨆ (hp : ℕ) (pt : LpRunSpheresPtrs) (ch0 : List ℕ) (ch1 : List ℕ),
      ⌜args = [I.n, I.s, I.S.graph.n, I.S.graph.m, inPtr, ptCrop.pDesc, ptRect.pDesc,
          ptRef.pDesc, ptCyc.pDesc, hp] ∧ ret = hp + lpRunSpheresSpace I st ∧ pt.pDesc = hp ∧
        pt.Fits I st w ∧
        LpSphChordOk (planarPictureDet I st).sh.sph0 ch0 ∧
        LpSphChordOk (planarPictureDet I st).sh.sph1 ch1⌝ *
      Assn.list inPtr I.enc * lpRunCropTabs I ptCrop * lpRunRectTabs I st ptRect *
      lpRunRefBandTabs I st ptRef surfCh * lpRunCyclesTabs I st ptCyc *
      lpRunSpheresTabs I st pt ch0 ch1

/-- Time of stage (e): the two spheres, the host peel, the band outputs, and `2000` for the slot
size, the descriptor and the glue. The time of one sphere is linear in the slots times the
levels; the host peel and the band outputs are linear in their tables. -/
noncomputable def lpRunSpheresHostCost (I : Lemma107PlanarInput) (st : PlanarStripOut) : ℕ :=
  let S := lpRunSpheresCapOf I st
  let rc2 := planarRectDet I (planarCropDet I) st
  let rb := lpRunRB I st
  let cyc := planarCyclesDet I (planarCropDet I) rc2 rb
  let hostCost := if h : rb.outer_ref < rb.M_ref.F then lpRunHostCost ⟨I, rc2, rb, cyc, h, S⟩
    else 0
  2 * (lpRunSpheresSphCost S I.n + 400) + (hostCost + 200) +
    lpRunSpheresBandCost (lpRunBandData I st) + 2000

end

end MinorDecomp
