/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoGlueHost
public import MinorDecomp.Nest.BandAlgoGlueHostRend
public import MinorDecomp.Nest.BandAlgoLetterCrossModGlueBase
import MinorDecomp.Wram.LinkAuto
import MinorDecomp.Wram.FastArithHook

/-!
# Host Glue Sub-Module for the Crosscap Letter Program (`lcGlueHostMod`)

Packages the 15 host-surface glue procedures used by Stage (e) (`lcRunHost`) and Stage (f)
(`lcRunOut`) of the crosscap Lemma 10.7 program:

- `lcOrMasks`, `lcBuildHoleLists` (`BandAlgoGlueHost`);
- `lcCopyRevOff`, `lcWriteBankSeg`, `lcWriteHostSide`, `lcFaceStepPow`, `lcFindFaceRotProc`,
  `lcAlignFlagProc` (`BandAlgoGlueHostPrims`);
- `lcBankCornerIdx`, `lcBankSegLen`, `lcCrossHostLists`, `lcCrossHostFlags`
  (`BandAlgoGlueHostLists`);
- `lcEmitHoleCell`, `lcEmitFarCells`, `lcBuildHostRend` (`BandAlgoGlueHostRend`; `lcEmitCell` is
  provided by `lcGlueBaseMod`).

Proves `lcGlueHostMod_noRand` and
verification theorems for the exported host entries.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Deterministic Word-RAM sub-module containing the 15 host-surface glue procedures of the
crosscap Lemma 10.7 program. -/
def lcGlueHostMod : Module String :=
  ⟨[("lcOrMasks", fun _ => lcOrMasks),
    ("lcBuildHoleLists", fun idx => lcBuildHoleLists (idx "lcOrMasks") (idx "bc.ascCompact")),
    ("lcCopyRevOff", fun _ => lcCopyRevOff),
    ("lcWriteBankSeg", fun idx => lcWriteBankSeg
      (idx "bc.findIdx") (idx "bl.copyOff") (idx "lcCopyRevOff")),
    ("lcWriteHostSide", fun idx => lcWriteHostSide
      (idx "lcWriteBankSeg") (idx "lcCopyRevOff")),
    ("lcFaceStepPow", fun _ => lcFaceStepPow),
    ("lcFindFaceRotProc", fun _ => lcFindFaceRotProc),
    ("lcAlignFlagProc", fun idx => lcAlignFlagProc
      (idx "lcFindFaceRotProc") (idx "lcFaceStepPow")),
    ("lcBankCornerIdx", fun idx => lcBankCornerIdx (idx "bc.findIdx")),
    ("lcBankSegLen", fun idx => lcBankSegLen (idx "bc.findIdx")),
    ("lcCrossHostLists", fun idx => lcCrossHostLists
      (idx "lcBankCornerIdx") (idx "bl.copyOff") (idx "lcCopyRevOff") (idx "lcWriteHostSide")),
    ("lcCrossHostFlags", fun idx => lcCrossHostFlags
      (idx "lcBankSegLen") (idx "lcFaceStepPow") (idx "lcAlignFlagProc")),
    ("lcEmitHoleCell", fun idx => lcEmitHoleCell (idx "bl.copyOff")),
    ("lcEmitFarCells", fun idx => lcEmitFarCells (idx "lcEmitCell")),
    ("lcBuildHostRend", fun idx => lcBuildHostRend
      (idx "bl.copyOff") (idx "lcEmitHoleCell"))]⟩

/-- Procedure names of `lcGlueHostMod`. -/
def lcGlueHostModNames : List String :=
  ["lcOrMasks", "lcBuildHoleLists", "lcCopyRevOff", "lcWriteBankSeg", "lcWriteHostSide",
   "lcFaceStepPow", "lcFindFaceRotProc", "lcAlignFlagProc", "lcBankCornerIdx", "lcBankSegLen",
   "lcCrossHostLists", "lcCrossHostFlags", "lcEmitHoleCell", "lcEmitFarCells", "lcBuildHostRend"]

end

public theorem lcGlueHostMod_noRand : lcGlueHostMod.NoRand :=
  Module.noRand_of_check fun _ => rfl

/-! ## Entry Verification Theorems for `lcGlueHostMod` -/

public section

theorem lcGlueHostMod_buildHoleLists_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw1 : 1 < 2 ^ w) (hpl : lcGlueHostMod.Placed p idx) (hBC : bandCropMod.Placed p idx) :
    Meets w p (idx "lcBuildHoleLists") ((lcBuildHoleListsSpec w).withCost fun x _ =>
      lcBuildHoleListsCost x.n x.m) :=
  lcBuildHoleLists_meets
    (get_proc hpl "lcBuildHoleLists")
    (lcOrMasks_meets (get_proc hpl "lcOrMasks"))
    (cropAscCompact_meets hw1 (get_proc hBC "bc.ascCompact"))

theorem lcGlueHostMod_crossHostLists_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw1 : 1 < 2 ^ w) (hpl : lcGlueHostMod.Placed p idx) (hBC : bandCropMod.Placed p idx)
    (hBL : bandLayersMod.Placed p idx) :
    Meets w p (idx "lcCrossHostLists") ((lcCrossHostListsSpec w).withCost fun x _ =>
      lcCrossHostListsCost x) := by
  have hfi := cropFindIdx_meets hw1 (get_proc hBC "bc.findIdx")
  have hcp := layerCopyOff_meets (w := w)
    (get_proc hBL "bl.copyOff")
  have hcr := lcCopyRevOff_meets (w := w)
    (get_proc hpl "lcCopyRevOff")
  have hbs := lcWriteBankSeg_meets
    (get_proc hpl "lcWriteBankSeg") hfi hcp hcr
  have hhs := lcWriteHostSide_meets
    (get_proc hpl "lcWriteHostSide") hbs hcr
  have hci := lcBankCornerIdx_meets
    (get_proc hpl "lcBankCornerIdx") hfi
  exact lcCrossHostLists_meets
    (get_proc hpl "lcCrossHostLists") hci hcp hcr hhs

theorem lcGlueHostMod_crossHostFlags_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw1 : 1 < 2 ^ w) (hpl : lcGlueHostMod.Placed p idx) (hBC : bandCropMod.Placed p idx) :
    Meets w p (idx "lcCrossHostFlags") ((lcCrossHostFlagsSpec w).withCost fun x _ =>
      lcCrossHostFlagsCost x.Xb.length x.nearM.F) := by
  have hfi := cropFindIdx_meets hw1 (get_proc hBC "bc.findIdx")
  have hsl := lcBankSegLen_meets
    (get_proc hpl "lcBankSegLen") hfi
  have hfp := lcFaceStepPow_meets (w := w)
    (get_proc hpl "lcFaceStepPow")
  have hfr := lcFindFaceRotProc_meets (w := w)
    (get_proc hpl "lcFindFaceRotProc")
  have haf := lcAlignFlagProc_meets
    (get_proc hpl "lcAlignFlagProc") hfr hfp
  exact lcCrossHostFlags_meets
    (get_proc hpl "lcCrossHostFlags") hsl hfp haf

theorem lcGlueHostMod_emitFarCells_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : lcGlueHostMod.Placed p idx) (hGB : lcGlueBaseMod.Placed p idx)
    (hBL : bandLayersMod.Placed p idx) :
    Meets w p (idx "lcEmitFarCells") ((lcEmitFarCellsSpec w).withCost fun x _ =>
      lcEmitFarCellsCost x.cells) :=
  lcEmitFarCells_meets (get_proc hpl "lcEmitFarCells")
    (lcGlueBaseMod_emitCell_meets (w := w) hGB hBL)

theorem lcGlueHostMod_buildHostRend_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : lcGlueHostMod.Placed p idx) (hBL : bandLayersMod.Placed p idx) :
    Meets w p (idx "lcBuildHostRend") ((lcBuildHostRendSpec w).withCost fun x _ =>
      lcBuildHostRendCost x) := by
  have hcp := layerCopyOff_meets (w := w)
    (get_proc hBL "bl.copyOff")
  have heh := lcEmitHoleCell_meets
    (get_proc hpl "lcEmitHoleCell") hcp
  exact lcBuildHostRend_meets
    (get_proc hpl "lcBuildHostRend") hcp heh

end

end MinorDecomp
