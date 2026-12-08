/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunSpheresSpec
public import MinorDecomp.Nest.BandAlgoPlanarCertStrip
public import MinorDecomp.Nest.Lemma107PlanarData
public import MinorDecomp.Nest.BandAlgoPlanarRunMainFootprintBase
public import Mathlib.Computability.Partrec
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (e) of the Planar Picture Program: the Facts it Needs (`BandAlgoPlanarRunSpheresFacts`)

The run calls stage (e) with the facts that it has: the hypotheses of Lemma 10.7 on the input
(`I.Pre lemma107PlanarD`), the post of the strip call, the size of the strip rendition, the chord
table of stage (c) (`LpSurfChordOk`), and the sizes of the tables of stages (b) and (c). We call
these facts `LpRunSpheresRunPre C_strip`, where `C_strip` is the constant of the strip call.
Stage (e) needs more: the facts of `LpRunSpheresFacts` (the outer face of the refined band is a
face, the facts of the two sphere peels, of the host peel and of the band outputs, the ends of
the openings, and the chord tables of the two spheres), and a size bound that puts its time and
memory inside the budget `planarPictureCost (lpRunSpheresC C_strip) I` of the run.

This file states each of these facts as a `Prop` of its own:

1. `LpRunSpheresOuterFact`: the outer face of the refined band is a face of its map.
2. `LpRunSpheresSphFact`: the facts of the two sphere peels (`LpRunSphIn.Ok`).
3. `LpRunSpheresHostFact`: the facts of the host peel (`LpRunHostIn.Ok`).
4. `LpRunSpheresBandFact`: the facts of the band outputs (`LpRunBandIn.Ok`).
5. `LpRunSpheresEndsFact`: the ends of the two openings are vertices.
6. `LpRunSpheresChordFact`: the chord tables that the sphere peels build agree with the chords
   of the spheres of `planarPictureDet`.
7. `LpRunSpheresSizeFact`: the memory and the time of stage (e), with `500` steps for the
   wrapper, are at most `planarPictureCost (lpRunSpheresC C_strip) I`.

`lpRunSpheresFacts_of_parts` puts 1–6 together into `LpRunSpheresFacts` and the length of the
chord table of stage (c).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- The facts that the run has when it calls stage (e):
1. `hpre`: the hypotheses of Lemma 10.7 on the input;
2. `hst`: the post of the strip call;
3. `hRle`: the strip rendition fits in the memory of the strip call (as for stage (b));
4. `hch`: the chord table of stage (c);
5. `hRectCard`, `hRefCard`: the tables of stages (b) and (c) fit in the memory of those stages.
The last three give the sizes of the refined band in terms of the input. -/
structure LpRunSpheresRunPre (C_strip : ℕ → ℕ) (I : Lemma107PlanarInput) (st : PlanarStripOut)
    (surfCh : List ℕ) : Prop where
  hpre : I.Pre lemma107PlanarD
  hst : ∃ (cc : PlanarCropCert I) (srem : ℕ),
    PlanarStripPost (planarStripInput cc (planarCropDet I).Gd_crop (planarCropDet I).mCI0 srem) st
  hRle : st.R_st.encode.length ≤ lpRunStripSpace C_strip I
  hch : LpSurfChordOk (lpRunRB I st) surfCh
  hRectCard : lpRectTabsCard I st ≤ lpRunRectSpace I st
  hRefCard : lpRefBandTabsCard I st surfCh ≤ lpRunRefBandSpace I st

/-- Fact 1: the outer face of the refined band is a face of its map. -/
def LpRunSpheresOuterFact (C_strip : ℕ → ℕ) : Prop :=
  ∀ (I : Lemma107PlanarInput) (st : PlanarStripOut) (surfCh : List ℕ),
    LpRunSpheresRunPre C_strip I st surfCh → (lpRunRB I st).outer_ref < (lpRunRB I st).M_ref.F

/-- Fact 2: the facts of the two sphere peels. -/
def LpRunSpheresSphFact (C_strip : ℕ → ℕ) : Prop :=
  ∀ (I : Lemma107PlanarInput) (st : PlanarStripOut) (surfCh : List ℕ)
    (hout : (lpRunRB I st).outer_ref < (lpRunRB I st).M_ref.F),
    LpRunSpheresRunPre C_strip I st surfCh →
      ((lpRunSphZ I st surfCh hout).sph 0).Ok ∧ ((lpRunSphZ I st surfCh hout).sph 1).Ok

/-- Fact 3: the facts of the host peel. -/
def LpRunSpheresHostFact (C_strip : ℕ → ℕ) : Prop :=
  ∀ (I : Lemma107PlanarInput) (st : PlanarStripOut) (surfCh : List ℕ)
    (hout : (lpRunRB I st).outer_ref < (lpRunRB I st).M_ref.F),
    LpRunSpheresRunPre C_strip I st surfCh → (lpRunSphZ I st surfCh hout).host.Ok

/-- Fact 4: the facts of the band outputs. -/
def LpRunSpheresBandFact (C_strip : ℕ → ℕ) : Prop :=
  ∀ (I : Lemma107PlanarInput) (st : PlanarStripOut) (surfCh : List ℕ),
    LpRunSpheresRunPre C_strip I st surfCh → (lpRunBandData I st).Ok

/-- Fact 5: the ends of the two openings are vertices of the graph of the input. -/
def LpRunSpheresEndsFact (C_strip : ℕ → ℕ) : Prop :=
  ∀ (I : Lemma107PlanarInput) (st : PlanarStripOut) (surfCh : List ℕ),
    LpRunSpheresRunPre C_strip I st surfCh →
      (planarRectDet I (planarCropDet I) st).x1 < I.S.graph.n ∧
      (planarRectDet I (planarCropDet I) st).xR < I.S.graph.n ∧
      (planarRectDet I (planarCropDet I) st).yR < I.S.graph.n ∧
      (planarRectDet I (planarCropDet I) st).y1 < I.S.graph.n

/-- Fact 6: the chord tables that the two sphere peels build agree with the chords of the
two spheres of `planarPictureDet`. -/
def LpRunSpheresChordFact (C_strip : ℕ → ℕ) : Prop :=
  ∀ (I : Lemma107PlanarInput) (st : PlanarStripOut) (surfCh : List ℕ)
    (hout : (lpRunRB I st).outer_ref < (lpRunRB I st).M_ref.F),
    LpRunSpheresRunPre C_strip I st surfCh →
      LpSphChordOk (planarPictureDet I st).sh.sph0 ((lpRunSphZ I st surfCh hout).sph 0).pl.ch ∧
      LpSphChordOk (planarPictureDet I st).sh.sph1 ((lpRunSphZ I st surfCh hout).sph 1).pl.ch

/-- The constant of stage (e) in the budget `planarPictureCost` of the run. The time of one
sphere is the number of levels `3n + 2` times the slot size, and the slot size is at most
`n + 1` times the size of the refined band, so the constant grows like `n²`. The size of the
refined band grows with the constant `C_strip` of the strip call, in the same way as the
constants of stages (b) and (c). -/
def lpRunSpheresC (C_strip : ℕ → ℕ) : ℕ × ℕ → ℕ := fun x =>
  (10000000000000 * C_strip x.1 + 100000000000000) * (x.2 + 1) * (x.2 + 1)

/-- Fact 7: the memory and the time of stage (e), with `500` steps for the wrapper that the
run calls, are at most the budget `planarPictureCost (lpRunSpheresC C_strip) I`. -/
def LpRunSpheresSizeFact (C_strip : ℕ → ℕ) : Prop :=
  ∀ (I : Lemma107PlanarInput) (st : PlanarStripOut) (surfCh : List ℕ),
    LpRunSpheresRunPre C_strip I st surfCh →
      lpRunSpheresSpace I st ≤ planarPictureCost (lpRunSpheresC C_strip) I ∧
      lpRunSpheresHostCost I st + 500 ≤ planarPictureCost (lpRunSpheresC C_strip) I

end

/-- `lpRunSpheresC C_strip` is computable when `C_strip` is. -/
public theorem lpRunSpheresC_computable {C_strip : ℕ → ℕ} (hC : Computable C_strip) :
    Computable (lpRunSpheresC C_strip) := by
  have h1 : Computable fun x : ℕ × ℕ => C_strip x.1 := hC.comp Computable.fst
  have h2 : Computable fun x : ℕ × ℕ => 10000000000000 * C_strip x.1 + 100000000000000 :=
    Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp (Computable.const _) h1)
      (Computable.const _)
  have h3 : Computable fun x : ℕ × ℕ => x.2 + 1 :=
    (Primrec.nat_add.comp Primrec.snd (Primrec.const 1)).to_comp
  exact Primrec.nat_mul.to_comp.comp (Primrec.nat_mul.to_comp.comp h2 h3) h3

/-- Facts 1–6 give the facts that stage (e) needs, and the chord table of stage (c) has
ten words for each cell (from `LpSurfChordOk`). -/
public theorem lpRunSpheresFacts_of_parts {C_strip : ℕ → ℕ} (hO : LpRunSpheresOuterFact C_strip)
    (hS : LpRunSpheresSphFact C_strip) (hH : LpRunSpheresHostFact C_strip)
    (hB : LpRunSpheresBandFact C_strip) (hE : LpRunSpheresEndsFact C_strip)
    (hC : LpRunSpheresChordFact C_strip)
    {I : Lemma107PlanarInput} {st : PlanarStripOut} {surfCh : List ℕ}
    (hpre : LpRunSpheresRunPre C_strip I st surfCh) :
    LpRunSpheresFacts I st surfCh ∧ surfCh.length = 10 * (lpRunRB I st).surfCells.length := by
  have hout := hO I st surfCh hpre
  exact ⟨⟨hout, (hS I st surfCh hout hpre).1, (hS I st surfCh hout hpre).2,
    hH I st surfCh hout hpre, hB I st surfCh hpre, hE I st surfCh hpre,
    (hC I st surfCh hout hpre).1, (hC I st surfCh hout hpre).2⟩, hpre.hch.hlen⟩

end MinorDecomp
