/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunTabs
public import MinorDecomp.Nest.BandAlgoPlanarRunMainFootprintBase
public import MinorDecomp.Nest.BandAlgoPlanarPictureModStrip
public import MinorDecomp.Nest.BandAlgoPlanarRunPackSpec
public import MinorDecomp.Nest.Lemma107PlanarRunSpec
import MinorDecomp.Wram.FastArithHook

/-!
# Stage Specifications for the Planar Picture Run (`BandAlgoPlanarRunMainSpecs`)

Defines the three stage specifications consumed by `bandPlanarPictureRun`
(`Nest/BandAlgoPlanarRunMain.lean`) for Stages (a), (e), and (f):

1. `lpRunMainCropSpec w C_crop` (Stage (a), `"lpRunCrop"`): consumes `I.enc` and
   `planarPictureCost C_crop I + rem` free words, preserves `I.enc`, and delivers
   `lpRunCropTabs I ptCrop` with `ptCrop.pDesc = hp`, `ptCrop.Fits I w`, and
   `hp ≤ ret ≤ hp + planarPictureCost C_crop I`.
2. `lpRunMainSpheresHostSpec w C_sh C_strip` (Stage (e), `"lpRunSpheresHost"`, with
   `C_strip := lpStripFactor` by default): consumes `I.enc` and the Stage (a)–(d) tables together
   with the six pure facts of `LpRunSpheresRunPre C_strip` (`I.Pre lemma107PlanarD`,
   `PlanarStripPost`, `st.R_st.encode.length ≤ lpRunStripSpace C_strip I`,
   `LpSurfChordOk rb surfCh`, `lpRectTabsCard I st ≤ lpRunRectSpace I st`, and
   `lpRefBandTabsCard I st surfCh ≤ lpRunRefBandSpace I st`) and `planarPictureCost C_sh I + rem`
   free words, preserves all earlier tables, and delivers `lpRunSpheresTabs I st ptSph ch0 ch1`
   with `ptSph.pDesc = hp`, `ptSph.Fits I st w`, `LpSphChordOk` for both opening spheres, and
   `hp ≤ ret ≤ hp + planarPictureCost C_sh I`.
3. `lpRunMainPackSpec w` (Stage (f), `"lpRunPack"`): consumes `I.enc` and the Stage (a), (b),
   (d), (e) tables together with `lpRunPackMainSpace I st + rem` free words, preserves those
   tables, writes `out = planarPictureWordsDet I st` at `outPtr` with `(outPtr, out.length)` at
   `(hp, hp + 1)`, and returns `ret` with
   `hp + 2 ≤ outPtr ∧ outPtr + out.length ≤ ret ≤ hp + lpRunPackMainSpace I st` in time
   `lpRunPackMainCost I st`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep MinorDecomp.Nest MinorDecomp.Wall

@[expose] public section

/-- Specification of Stage (a) (`"lpRunCrop"`, calls 1–10 of `bandPlanarPictureRun`):
reads `I.enc` at `inPtr`, carves at most `planarPictureCost C_crop I` words from `hp`, writes
`lpRunCropTabs I ptCrop` with its 49-word descriptor at `hp`, and returns `newHp` with
`hp ≤ newHp ≤ hp + planarPictureCost C_crop I`. -/
noncomputable def lpRunMainCropSpec (w : ℕ) (C_crop : ℕ × ℕ → ℕ) :
    Spec (Lemma107PlanarInput × ℕ) where
  pre := fun (I, rem) args =>
    ⨆ (inPtr : ℕ) (hp : ℕ),
      ⌜args = [I.p, I.n, I.c, I.r, inPtr, I.enc.length, hp] ∧
        I.Pre lemma107PlanarD ∧
        inPtr + I.enc.length < 2 ^ w ∧
        hp + planarPictureCost C_crop I + rem < 2 ^ w⌝ *
      Assn.list inPtr I.enc *
      Assn.free hp (planarPictureCost C_crop I + rem)
  post := fun (I, rem) args ret =>
    ⨆ (inPtr : ℕ) (hp : ℕ) (newHp : ℕ) (ptCrop : LpRunCropPtrs),
      ⌜args = [I.p, I.n, I.c, I.r, inPtr, I.enc.length, hp] ∧
        ret = newHp ∧ ptCrop.pDesc = hp ∧ ptCrop.Fits I w ∧
        hp ≤ newHp ∧ newHp ≤ hp + planarPictureCost C_crop I⌝ *
      Assn.list inPtr I.enc *
      lpRunCropTabs I ptCrop *
      Assn.free newHp rem * Assn.gc

/-- Specification of Stage (e) (`"lpRunSpheresHost"`, peeling the two opening spheres, peeling the
host rendition, and computing band masks/cuts/joins/entries/sel): reads `I.enc` and the Stage
(a)–(d) tables, carves at most `planarPictureCost C_sh I` words from `hp`, writes
`lpRunSpheresTabs I st ptSph ch0 ch1` with its 67-word descriptor at `hp` and `LpSphChordOk` for
both spheres, and returns `newHp` with `hp ≤ newHp ≤ hp + planarPictureCost C_sh I`. -/
noncomputable def lpRunMainSpheresHostSpec (w : ℕ) (C_sh : ℕ × ℕ → ℕ)
    (C_strip : ℕ → ℕ := lpStripFactor) :
    Spec (Lemma107PlanarInput × PlanarStripOut × ℕ × LpRunCropPtrs × LpRunRectPtrs ×
      LpRunRefBandPtrs × LpRunCyclesPtrs × List ℕ × ℕ) where
  pre := fun (I, st, inPtr, ptCrop, ptRect, ptRef, ptCyc, surfCh, rem) args =>
    let cr := planarCropDet I
    let rc2 := planarRectDet I cr st
    let rb := planarRefBandDet cr rc2
    ⨆ (hp : ℕ),
      ⌜args = [I.p, I.n, I.c, I.r, inPtr, I.enc.length, ptCrop.pDesc, ptRect.pDesc,
               ptRef.pDesc, ptCyc.pDesc, hp] ∧
        I.Pre lemma107PlanarD ∧
        (∃ (cc : PlanarCropCert I) (srem : ℕ),
          PlanarStripPost (planarStripInput cc cr.Gd_crop cr.mCI0 srem) st) ∧
        st.R_st.encode.length ≤ lpRunStripSpace C_strip I ∧
        LpSurfChordOk rb surfCh ∧
        lpRectTabsCard I st ≤ lpRunRectSpace I st ∧
        lpRefBandTabsCard I st surfCh ≤ lpRunRefBandSpace I st ∧
        inPtr + I.enc.length < 2 ^ w ∧
        ptCrop.Fits I w ∧ ptRect.Fits I st w ∧ ptRef.Fits I st w ∧ ptCyc.Fits I st w ∧
        hp + planarPictureCost C_sh I + rem < 2 ^ w⌝ *
      Assn.list inPtr I.enc *
      lpRunCropTabs I ptCrop *
      lpRunRectTabs I st ptRect *
      lpRunRefBandTabs I st ptRef surfCh *
      lpRunCyclesTabs I st ptCyc *
      Assn.free hp (planarPictureCost C_sh I + rem)
  post := fun (I, st, inPtr, ptCrop, ptRect, ptRef, ptCyc, surfCh, rem) args ret =>
    let pic := planarPictureDet I st
    ⨆ (hp : ℕ) (newHp : ℕ) (ptSph : LpRunSpheresPtrs) (ch0 : List ℕ) (ch1 : List ℕ),
      ⌜args = [I.p, I.n, I.c, I.r, inPtr, I.enc.length, ptCrop.pDesc, ptRect.pDesc,
               ptRef.pDesc, ptCyc.pDesc, hp] ∧
        ret = newHp ∧ ptSph.pDesc = hp ∧ ptSph.Fits I st w ∧
        LpSphChordOk pic.sh.sph0 ch0 ∧ LpSphChordOk pic.sh.sph1 ch1 ∧
        hp ≤ newHp ∧ newHp ≤ hp + planarPictureCost C_sh I⌝ *
      Assn.list inPtr I.enc *
      lpRunCropTabs I ptCrop *
      lpRunRectTabs I st ptRect *
      lpRunRefBandTabs I st ptRef surfCh *
      lpRunCyclesTabs I st ptCyc *
      lpRunSpheresTabs I st ptSph ch0 ch1 *
      Assn.free newHp rem * Assn.gc

/-- Exact free-heap space budget of Stage (f) (`lpRunPackMain`): `2` header words at `hp` plus
`lpRunPackSpace I st` words starting at `hp + 2`. -/
noncomputable def lpRunPackMainSpace (I : Lemma107PlanarInput) (st : PlanarStripOut) : ℕ :=
  2 + lpRunPackSpace I st

/-- Exact time budget of Stage (f) (`lpRunPackMain`): `lpRunPackCost I st` plus constant wrapper
overhead `200`. -/
noncomputable def lpRunPackMainCost (I : Lemma107PlanarInput) (st : PlanarStripOut) : ℕ :=
  lpRunPackCost I st + 200

/-- Specification of Stage (f) (`"lpRunPack"`, final packing of `planarPictureWordsDet I st`):
reads `I.enc` and the Stage (a), (b), (d), (e) tables, writes `out = planarPictureWordsDet I st`
at `outPtr` with `(outPtr, out.length)` at `(hp, hp + 1)`, and returns `ret` with
`hp + 2 ≤ outPtr ∧ outPtr + out.length ≤ ret ∧ ret ≤ hp + lpRunPackMainSpace I st`. -/
noncomputable def lpRunMainPackSpec (w : ℕ) :
    Spec (Lemma107PlanarInput × PlanarStripOut × ℕ × LpRunCropPtrs × LpRunRectPtrs ×
      LpRunCyclesPtrs × LpRunSpheresPtrs × List ℕ × List ℕ × ℕ) where
  pre := fun (I, st, inPtr, ptCrop, ptRect, ptCyc, ptSph, ch0, ch1, rem) args =>
    let cr := planarCropDet I
    let pic := planarPictureDet I st
    ⨆ (hp : ℕ),
      ⌜args = [I.p, I.n, inPtr, ptCrop.pDesc, ptRect.pDesc, ptCyc.pDesc, ptSph.pDesc, hp] ∧
        I.Pre lemma107PlanarD ∧
        (∃ (cc : PlanarCropCert I) (srem : ℕ),
          PlanarStripPost (planarStripInput cc cr.Gd_crop cr.mCI0 srem) st) ∧
        LpSphChordOk pic.sh.sph0 ch0 ∧ LpSphChordOk pic.sh.sph1 ch1 ∧
        inPtr + I.enc.length < 2 ^ w ∧
        ptCrop.Fits I w ∧ ptRect.Fits I st w ∧ ptCyc.Fits I st w ∧ ptSph.Fits I st w ∧
        hp + lpRunPackMainSpace I st + rem < 2 ^ w⌝ *
      Assn.list inPtr I.enc *
      lpRunCropTabs I ptCrop *
      lpRunRectTabs I st ptRect *
      lpRunCyclesTabs I st ptCyc *
      lpRunSpheresTabs I st ptSph ch0 ch1 *
      Assn.free hp (lpRunPackMainSpace I st + rem)
  post := fun (I, st, inPtr, ptCrop, ptRect, ptCyc, ptSph, ch0, ch1, rem) args ret =>
    ⨆ (hp : ℕ) (outPtr : ℕ) (out : List ℕ),
      ⌜args = [I.p, I.n, inPtr, ptCrop.pDesc, ptRect.pDesc, ptCyc.pDesc, ptSph.pDesc, hp] ∧
        hp + 2 ≤ outPtr ∧ outPtr + out.length ≤ ret ∧ ret ≤ hp + lpRunPackMainSpace I st ∧
        out = planarPictureWordsDet I st⌝ *
      Assn.list inPtr I.enc *
      lpRunCropTabs I ptCrop *
      lpRunRectTabs I st ptRect *
      lpRunCyclesTabs I st ptCyc *
      lpRunSpheresTabs I st ptSph ch0 ch1 *
      (hp ↦ outPtr) * (hp + 1 ↦ out.length) *
      Assn.block (hp + 2) (outPtr - (hp + 2)) *
      Assn.list outPtr out *
      Assn.block (outPtr + out.length) (ret - (outPtr + out.length)) *
      Assn.free ret rem * Assn.gc

end

end MinorDecomp
