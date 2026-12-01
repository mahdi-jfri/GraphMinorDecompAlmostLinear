/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoGlueHandle
public import MinorDecomp.Nest.BandAlgoGlueHandle2
public import MinorDecomp.Nest.BandAlgoLetterCrossModGlueChords
public import MinorDecomp.Nest.BandAlgoLetterCrossModGlueHost

/-!
# Handle-Specific Glue Sub-Module (`lhGlueMod`)

Packages the 19 handle-specific glue procedures beyond the shared crosscap glue sub-modules
(`lcGlueBaseMod`, `lcGlueChordsMod`, `lcGlueHostMod`, `lcGlueStripRectMod`):

- handle host glue (`lhHostCornerPair`, `lhHostAppendInner`, `lhHostAppendSide`, `lhHostLists`,
  `lhHostFlags` from `BandAlgoGlueHandle`);
- handle cycle-8 / chord-piece glue (`lhBuildBankLambda`, `lhBuildOmegaGaps`, `lhGlueFlagProc`,
  `lhFindMinMax`, `lhRing8CornersProc`, `lhRing8InnerEdges`, `lhRing8RadialEdges`,
  `lhRing8Outer03`, `lhRing8Outer47`, `lhFarCycleStep`, `lhFarCycleProc`, `lhRing8Lists`,
  `lhGlueFlags8`, `lhBuildChordPieces` from `BandAlgoGlueHandle2*`).

Proves `lhGlueMod_noRand` and verification theorems
for the exported handle glue entries.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Deterministic Word-RAM sub-module containing the 19 handle-specific glue procedures. -/
def lhGlueMod : Module String :=
  ⟨[("lhHostCornerPair", fun idx => lhHostCornerPair (idx "lcBankCornerIdx")),
    ("lhHostAppendInner", fun idx => lhHostAppendInner (idx "bl.copyOff")),
    ("lhHostAppendSide", fun idx => lhHostAppendSide (idx "lcWriteHostSide")),
    ("lhHostLists", fun idx => lhHostLists (idx "lhHostCornerPair")),
    ("lhHostFlags", fun idx => lhHostFlags
      (idx "lcBankSegLen") (idx "lcFaceStepPow") (idx "lcAlignFlagProc")),
    ("lhBuildBankLambda", fun idx => lhBuildBankLambda (idx "bl.copyOff")),
    ("lhBuildOmegaGaps", fun idx => lhBuildOmegaGaps
      (idx "bc.findIdx") (idx "bc.rotateCopy") (idx "bl.copyOff") (idx "lcFaceStepPow")),
    ("lhGlueFlagProc", fun idx => lhGlueFlagProc
      (idx "lcFindFaceRotProc") (idx "lcFaceStepPow")),
    ("lhFindMinMax", fun idx => lhFindMinMax (idx "bc.findIdx") (idx "lcMinMax")),
    ("lhRing8CornersProc", fun idx => lhRing8CornersProc (idx "lhFindMinMax")),
    ("lhRing8InnerEdges", fun idx => lhRing8InnerEdges (idx "lcCopySlice")),
    ("lhRing8RadialEdges", fun idx => lhRing8RadialEdges (idx "lcCopySlice")),
    ("lhRing8Outer03", fun idx => lhRing8Outer03 (idx "lcCopySlice3")),
    ("lhRing8Outer47", fun idx => lhRing8Outer47 (idx "lcCopySlice3")),
    ("lhFarCycleStep", fun idx => lhFarCycleStep (idx "lcFaceStepPow")),
    ("lhFarCycleProc", fun idx => lhFarCycleProc
      (idx "lcFaceStepPow") (idx "lhFarCycleStep")),
    ("lhRing8Lists", fun idx => lhRing8Lists
      (idx "lhRing8CornersProc") (idx "lhRing8InnerEdges") (idx "lhRing8Outer03")
      (idx "lhRing8Outer47") (idx "lhRing8RadialEdges")),
    ("lhGlueFlags8", fun idx => lhGlueFlags8 (idx "lhGlueFlagProc")),
    ("lhBuildChordPieces", fun idx => lhBuildChordPieces
      (idx "lhRing8Lists") (idx "lhGlueFlags8") (idx "lhFarCycleProc"))]⟩

/-- Procedure names of `lhGlueMod`. -/
def lhGlueModNames : List String :=
  ["lhHostCornerPair", "lhHostAppendInner", "lhHostAppendSide", "lhHostLists", "lhHostFlags",
   "lhBuildBankLambda", "lhBuildOmegaGaps", "lhGlueFlagProc", "lhFindMinMax",
   "lhRing8CornersProc", "lhRing8InnerEdges", "lhRing8RadialEdges", "lhRing8Outer03",
   "lhRing8Outer47", "lhFarCycleStep", "lhFarCycleProc", "lhRing8Lists", "lhGlueFlags8",
   "lhBuildChordPieces"]

end

public theorem lhGlueMod_noRand : lhGlueMod.NoRand :=
  Module.noRand_of_check fun _ => rfl

/-! ## Entry Verification Theorems for `lhGlueMod` -/

public section

theorem lhGlueMod_hostAppendInner_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : lhGlueMod.Placed p idx) (hBL : bandLayersMod.Placed p idx) :
    Meets w p (idx "lhHostAppendInner") ((lhHostAppendInnerSpec w).withCost fun x _ =>
      lhHostAppendInnerCost x.bank.length) :=
  lhHostAppendInner_meets (hpl.get (n := "lhHostAppendInner") (by simp [lhGlueMod]; rfl))
    (layerCopyOff_meets (hBL.get (n := "bl.copyOff") (by simp [bandLayersMod]; rfl)))

theorem lhGlueMod_hostAppendSide_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw1 : 1 < 2 ^ w) (hpl : lhGlueMod.Placed p idx) (hGH : lcGlueHostMod.Placed p idx)
    (hBC : bandCropMod.Placed p idx) (hBL : bandLayersMod.Placed p idx) :
    Meets w p (idx "lhHostAppendSide") ((lhHostAppendSideSpec w).withCost fun x _ =>
      lhHostAppendSideCost x.bank1.length x.nds.length x.bank2.length) := by
  have hfi := cropFindIdx_meets hw1 (hBC.get (n := "bc.findIdx") (by simp [bandCropMod]; rfl))
  have hcp := layerCopyOff_meets (w := w)
    (hBL.get (n := "bl.copyOff") (by simp [bandLayersMod]; rfl))
  have hcr := lcCopyRevOff_meets (w := w)
    (hGH.get (n := "lcCopyRevOff") (by simp [lcGlueHostMod]; rfl))
  have hbs := lcWriteBankSeg_meets
    (hGH.get (n := "lcWriteBankSeg") (by simp [lcGlueHostMod]; rfl)) hfi hcp hcr
  have hhs := lcWriteHostSide_meets
    (hGH.get (n := "lcWriteHostSide") (by simp [lcGlueHostMod]; rfl)) hbs hcr
  exact lhHostAppendSide_meets
    (hpl.get (n := "lhHostAppendSide") (by simp [lhGlueMod]; rfl)) hhs

theorem lhGlueMod_hostLists_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw1 : 1 < 2 ^ w) (hpl : lhGlueMod.Placed p idx) (hGH : lcGlueHostMod.Placed p idx)
    (hBC : bandCropMod.Placed p idx) :
    Meets w p (idx "lhHostLists") ((lhHostListsSpec w).withCost fun x _ =>
      lhHostListsCost x) := by
  have hfi := cropFindIdx_meets hw1 (hBC.get (n := "bc.findIdx") (by simp [bandCropMod]; rfl))
  have hci := lcBankCornerIdx_meets
    (hGH.get (n := "lcBankCornerIdx") (by simp [lcGlueHostMod]; rfl)) hfi
  have hcp := lhHostCornerPair_meets
    (hpl.get (n := "lhHostCornerPair") (by simp [lhGlueMod]; rfl)) hci
  exact lhHostLists_meets (hpl.get (n := "lhHostLists") (by simp [lhGlueMod]; rfl)) hcp

theorem lhGlueMod_hostFlags_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw1 : 1 < 2 ^ w) (hpl : lhGlueMod.Placed p idx) (hGH : lcGlueHostMod.Placed p idx)
    (hBC : bandCropMod.Placed p idx) :
    Meets w p (idx "lhHostFlags") ((lhHostFlagsSpec w).withCost fun x _ =>
      lhHostFlagsCost x.XbA.length x.XbB.length x.nearM.F) := by
  have hfi := cropFindIdx_meets hw1 (hBC.get (n := "bc.findIdx") (by simp [bandCropMod]; rfl))
  have hsl := lcBankSegLen_meets
    (hGH.get (n := "lcBankSegLen") (by simp [lcGlueHostMod]; rfl)) hfi
  have hfp := lcFaceStepPow_meets (w := w)
    (hGH.get (n := "lcFaceStepPow") (by simp [lcGlueHostMod]; rfl))
  have hfr := lcFindFaceRotProc_meets (w := w)
    (hGH.get (n := "lcFindFaceRotProc") (by simp [lcGlueHostMod]; rfl))
  have haf := lcAlignFlagProc_meets
    (hGH.get (n := "lcAlignFlagProc") (by simp [lcGlueHostMod]; rfl)) hfr hfp
  exact lhHostFlags_meets (hpl.get (n := "lhHostFlags") (by simp [lhGlueMod]; rfl)) hsl hfp haf

theorem lhGlueMod_buildBankLambda_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : lhGlueMod.Placed p idx) (hBL : bandLayersMod.Placed p idx) :
    Meets w p (idx "lhBuildBankLambda") ((lhBuildBankLambdaSpec w).withCost fun x _ =>
      lhBuildBankLambdaCost x.rc) :=
  lhBuildBankLambda_meets (hpl.get (n := "lhBuildBankLambda") (by simp [lhGlueMod]; rfl))
    (layerCopyOff_meets (hBL.get (n := "bl.copyOff") (by simp [bandLayersMod]; rfl)))

theorem lhGlueMod_buildOmegaGaps_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw1 : 1 < 2 ^ w) (hpl : lhGlueMod.Placed p idx) (hGH : lcGlueHostMod.Placed p idx)
    (hBC : bandCropMod.Placed p idx) (hBL : bandLayersMod.Placed p idx) :
    Meets w p (idx "lhBuildOmegaGaps") ((lhBuildOmegaGapsSpec w).withCost fun x _ =>
      lhBuildOmegaGapsCost x.Ω_g.length) :=
  lhBuildOmegaGaps_meets (hpl.get (n := "lhBuildOmegaGaps") (by simp [lhGlueMod]; rfl))
    (cropFindIdx_meets hw1 (hBC.get (n := "bc.findIdx") (by simp [bandCropMod]; rfl)))
    (cropRotateCopy_meets hw1 (hBC.get (n := "bc.rotateCopy") (by simp [bandCropMod]; rfl)))
    (layerCopyOff_meets (hBL.get (n := "bl.copyOff") (by simp [bandLayersMod]; rfl)))
    (lcFaceStepPow_meets (hGH.get (n := "lcFaceStepPow") (by simp [lcGlueHostMod]; rfl)))

end

end MinorDecomp
