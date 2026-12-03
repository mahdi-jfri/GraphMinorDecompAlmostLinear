/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunCrop
public import MinorDecomp.Nest.BandAlgoLetterCrossModGlueBase

/-!
# Stage (a) Sub-Module for the Handle Letter Program (`lhRunCropMod`)

Packages all 28 Stage (a) (`lhRunCrop`) procedures into a deterministic linkable `Module String`
with pairwise distinct names and no randomness
(`lhRunCropMod_noRand`), and verifies (`lhRunCropMod_meets`) that in every placement of
`lhRunCropMod`, `lcGlueBaseMod`, `bandCropMod`, `bandLayersMod`, and `bandRectMod`, `"lhRunCrop"`
meets `lhRunCropSpec w` in linear time `lhRunCropCost`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Deterministic Word-RAM sub-module of Stage (a) (`lhRunCrop`, calls 1–11) of the handle
Lemma 10.7 program. Reuses `lcGlueBaseMod`, `bandCropMod`, `bandLayersMod`, and `bandRectMod`. -/
def lhRunCropMod : Module String :=
  ⟨[("lhRunCropReadHdr", fun _ => lhRunCropReadHdr),
    ("lhRunCropWriteScalars", fun _ => lhRunCropWriteScalars),
    ("lhRunCropWritePtrs", fun _ => lhRunCropWritePtrs),
    ("lhRunCropUnpackMap", fun idx => lhRunCropUnpackMap
      (idx "lcUnpackMap") (idx "br.unpackPeel") (idx "lcNodeMask")),
    ("lhRunCropUnpackCells", fun idx => lhRunCropUnpackCells
      (idx "lcReadCells") (idx "lcPortCodes") (idx "lcEdgeCellTab")
      (idx "lcCylChordTab") (idx "lcSelectShrunk")),
    ("lhRunCropScanRays", fun idx => lhRunCropScanRays
      (idx "bc.readPartMeta") (idx "bc.lastInMask")),
    ("lhRunCropTraceG1", fun idx => lhRunCropTraceG1
      (idx "bandTraceCycle") (idx "bc.peelMapScan") (idx "lcFlagLabels")),
    ("lhRunCropTraceG2", fun idx => lhRunCropTraceG2
      (idx "lcSetSlice") (idx "lhRunCropScanRays") (idx "lcOrientAlign")),
    ("lhRunCropMasks", fun idx => lhRunCropMasks
      (idx "lcInnerVertMask") (idx "bl.markSideCells") (idx "bandTraceCycle")
      (idx "bc.peelMapScan") (idx "lcFlagLabels")),
    ("lhRunCropPeelBand", fun idx => lhRunCropPeelBand (idx "bandCrop")),
    ("lhRunCropPeelFinish", fun idx => lhRunCropPeelFinish (idx "bc.mapIdxSlice")),
    ("lhRunCropOuter", fun idx => lhRunCropOuter (idx "lcFilterOuterCells")),
    ("lhRunCropFam", fun idx => lhRunCropFam
      (idx "bc.extractBanks") (idx "lcPackCropTx") (idx "bc.mapIdxSlice")),
    ("lhRunCropStage1A", fun idx => lhRunCropStage1A
      (idx "lhRunCropReadHdr") (idx "lhRunCropUnpackMap")),
    ("lhRunCropStage1B", fun idx => lhRunCropStage1B (idx "lhRunCropUnpackCells")),
    ("lhRunCropStage1", fun idx => lhRunCropStage1
      (idx "lhRunCropStage1A") (idx "lhRunCropStage1B")),
    ("lhRunCropStage2A", fun idx => lhRunCropStage2A
      (idx "lhRunCropTraceG1") (idx "lhRunCropTraceG2")),
    ("lhRunCropStage2B", fun idx => lhRunCropStage2B (idx "lhRunCropMasks")),
    ("lhRunCropStage2", fun idx => lhRunCropStage2
      (idx "lhRunCropStage2A") (idx "lhRunCropStage2B")),
    ("lhRunCropStage3A1", fun idx => lhRunCropStage3A1 (idx "lhRunCropPeelBand")),
    ("lhRunCropStage3A2", fun idx => lhRunCropStage3A2 (idx "lhRunCropPeelFinish")),
    ("lhRunCropStage3A", fun idx => lhRunCropStage3A
      (idx "lhRunCropStage3A1") (idx "lhRunCropStage3A2")),
    ("lhRunCropStage3B", fun idx => lhRunCropStage3B (idx "lhRunCropOuter")),
    ("lhRunCropStage3C1", fun idx => lhRunCropStage3C1 (idx "lhRunCropFam")),
    ("lhRunCropStage3C2A", fun idx => lhRunCropStage3C2A (idx "lhRunCropWriteScalars")),
    ("lhRunCropStage3C2B", fun idx => lhRunCropStage3C2B (idx "lhRunCropWritePtrs")),
    ("lhRunCropStage3C2", fun idx => lhRunCropStage3C2
      (idx "lhRunCropStage3C2A") (idx "lhRunCropStage3C2B")),
    ("lhRunCrop", fun idx => lhRunCrop
      (idx "lhRunCropStage1") (idx "lhRunCropStage2") (idx "lhRunCropStage3A")
      (idx "lhRunCropStage3B") (idx "lhRunCropStage3C1") (idx "lhRunCropStage3C2"))]⟩

/-- Procedure names of `lhRunCropMod`. -/
def lhRunCropModNames : List String :=
  ["lhRunCropReadHdr", "lhRunCropWriteScalars", "lhRunCropWritePtrs",
   "lhRunCropUnpackMap", "lhRunCropUnpackCells", "lhRunCropScanRays",
   "lhRunCropTraceG1", "lhRunCropTraceG2", "lhRunCropMasks",
   "lhRunCropPeelBand", "lhRunCropPeelFinish", "lhRunCropOuter", "lhRunCropFam",
   "lhRunCropStage1A", "lhRunCropStage1B", "lhRunCropStage1",
   "lhRunCropStage2A", "lhRunCropStage2B", "lhRunCropStage2",
   "lhRunCropStage3A1", "lhRunCropStage3A2", "lhRunCropStage3A",
   "lhRunCropStage3B", "lhRunCropStage3C1",
   "lhRunCropStage3C2A", "lhRunCropStage3C2B", "lhRunCropStage3C2",
   "lhRunCrop"]

end

public theorem lhRunCropMod_noRand : lhRunCropMod.NoRand :=
  Module.noRand_of_check fun _ => rfl

/-- **Verification of `lhRunCropMod`:** in every placement of `lhRunCropMod`, `lcGlueBaseMod`,
`bandCropMod`, `bandLayersMod`, and `bandRectMod`, `"lhRunCrop"` meets `lhRunCropSpec w` in
linear time `lhRunCropCost`. -/
public theorem lhRunCropMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : lhRunCropMod.Placed p idx)
    (hGB : lcGlueBaseMod.Placed p idx)
    (hBC : bandCropMod.Placed p idx)
    (hBL : bandLayersMod.Placed p idx)
    (hBR : bandRectMod.Placed p idx) :
    Meets w p (idx "lhRunCrop") ((lhRunCropSpec w).withCost fun x _ =>
      lhRunCropCost x.1.cylEnc.length x.1.linkEnc.length) := by
  by_cases hw2 : 2 < 2 ^ w
  · have hw1 : 1 < 2 ^ w := by wr_omega
    have hUP := rectUnpackPeelTables_meets (w := w)
      (hBR.get (n := "br.unpackPeel") (by simp [bandRectMod]; rfl))
    have hRM := cropReadPartMeta_meets (w := w)
      (hBC.get (n := "bc.readPartMeta") (by simp [bandCropMod]; rfl))
    have hLM := cropLastInMask_meets hw1
      (hBC.get (n := "bc.lastInMask") (by simp [bandCropMod]; rfl))
    have hMS := cropMapIdxSlice_meets hw1
      (hBC.get (n := "bc.mapIdxSlice") (by simp [bandCropMod]; rfl))
    have hEB := cropExtractBanks_meets
      (hBC.get (n := "bc.extractBanks") (by simp [bandCropMod]; rfl))
      (cropFindIdx_meets hw1 (hBC.get (n := "bc.findIdx") (by simp [bandCropMod]; rfl)))
      (cropRotateCopy_meets hw1 (hBC.get (n := "bc.rotateCopy") (by simp [bandCropMod]; rfl)))
      hMS
    have hTC := bandLayersMod_traceCycle_meets (w := w) hBL
    have hPS := peelMapScan_meets
      (hBC.get (n := "bc.peelMapScan") (by simp [bandCropMod]; rfl))
      (markCycleFlags_meets hw2 (hBC.get (n := "bc.markCycleFlags") (by simp [bandCropMod]; rfl)))
      (traceSideScan_meets hw1 (hBC.get (n := "bc.traceSideScan") (by simp [bandCropMod]; rfl))
        (traceRelaxFlag_meets hw1 (hBC.get (n := "bc.traceRelaxFlag")
          (by simp [bandCropMod]; rfl))))
      (alignCycleBySide_meets hw2 (hBC.get (n := "bc.alignCycleBySide")
        (by simp [bandCropMod]; rfl)))
    have hSC := layerMarkSideCells_meets
      (hBL.get (n := "bl.markSideCells") (by simp [bandLayersMod]; rfl))
      (layerMarkSlice_meets (w := w) (hBL.get (n := "bl.markSlice") (by simp [bandLayersMod]; rfl)))
    have hFL := lcGlueBaseMod_flagLabels_meets (w := w) hGB
    have hUnpackMap := lhRunCropUnpackMap_meets
      (hpl.get (n := "lhRunCropUnpackMap") (by simp [lhRunCropMod]; rfl))
      (lcGlueBaseMod_unpackMap_meets (w := w) hGB) hUP (lcGlueBaseMod_nodeMask_meets (w := w) hGB)
    have hUnpackCells := lhRunCropUnpackCells_meets
      (hpl.get (n := "lhRunCropUnpackCells") (by simp [lhRunCropMod]; rfl))
      (lcGlueBaseMod_readCells_meets (w := w) hGB hBL)
      (lcGlueBaseMod_portCodes_meets (w := w) hGB)
      (lcGlueBaseMod_edgeCellTab_meets (w := w) hGB)
      (lcGlueBaseMod_cylChordTab_meets (w := w) hGB)
      (lcGlueBaseMod_selectShrunk_meets (w := w) hGB)
    have hScanRays := lhRunCropScanRays_meets
      (hpl.get (n := "lhRunCropScanRays") (by simp [lhRunCropMod]; rfl)) hRM hLM
    have hTraceG1 := lhRunCropTraceG1_meets
      (hpl.get (n := "lhRunCropTraceG1") (by simp [lhRunCropMod]; rfl)) hTC hPS hFL
    have hTraceG2 := lhRunCropTraceG2_meets
      (hpl.get (n := "lhRunCropTraceG2") (by simp [lhRunCropMod]; rfl))
      (lcGlueBaseMod_setSlice_meets (w := w) hGB) hScanRays
      (lcGlueBaseMod_orientAlign_meets hw2 hGB hBC)
    have hMasks := lhRunCropMasks_meets
      (hpl.get (n := "lhRunCropMasks") (by simp [lhRunCropMod]; rfl))
      (lcGlueBaseMod_innerVertMask_meets (w := w) hGB hBL) hSC hTC hPS hFL
    have hPeelBand := lhRunCropPeelBand_meets
      (hpl.get (n := "lhRunCropPeelBand") (by simp [lhRunCropMod]; rfl))
      (bandCropMod_meets (w := w) hBC)
    have hPeelFin := lhRunCropPeelFinish_meets
      (hpl.get (n := "lhRunCropPeelFinish") (by simp [lhRunCropMod]; rfl)) hMS
    have hOuter := lhRunCropOuter_meets
      (hpl.get (n := "lhRunCropOuter") (by simp [lhRunCropMod]; rfl))
      (lcGlueBaseMod_filterOuterCells_meets (w := w) hGB hBL)
    have hFam := lhRunCropFam_meets
      (hpl.get (n := "lhRunCropFam") (by simp [lhRunCropMod]; rfl))
      hEB (lcGlueBaseMod_packCropTx_meets (w := w) hGB) hMS
    have hS1A := lhRunCropStage1A_meets
      (hpl.get (n := "lhRunCropStage1A") (by simp [lhRunCropMod]; rfl))
      (lhRunCropReadHdr_meets (w := w)
        (hpl.get (n := "lhRunCropReadHdr") (by simp [lhRunCropMod]; rfl)))
      hUnpackMap
    have hS1B := lhRunCropStage1B_meets
      (hpl.get (n := "lhRunCropStage1B") (by simp [lhRunCropMod]; rfl)) hUnpackCells
    have hS1 := lhRunCropStage1_meets
      (hpl.get (n := "lhRunCropStage1") (by simp [lhRunCropMod]; rfl)) hS1A hS1B
    have hS2A := lhRunCropStage2A_meets
      (hpl.get (n := "lhRunCropStage2A") (by simp [lhRunCropMod]; rfl)) hTraceG1 hTraceG2
    have hS2B := lhRunCropStage2B_meets
      (hpl.get (n := "lhRunCropStage2B") (by simp [lhRunCropMod]; rfl)) hMasks
    have hS2 := lhRunCropStage2_meets
      (hpl.get (n := "lhRunCropStage2") (by simp [lhRunCropMod]; rfl)) hS2A hS2B
    have hS3A1 := lhRunCropStage3A1_meets
      (hpl.get (n := "lhRunCropStage3A1") (by simp [lhRunCropMod]; rfl)) hPeelBand
    have hS3A2 := lhRunCropStage3A2_meets
      (hpl.get (n := "lhRunCropStage3A2") (by simp [lhRunCropMod]; rfl)) hPeelFin
    have hS3A := lhRunCropStage3A_meets
      (hpl.get (n := "lhRunCropStage3A") (by simp [lhRunCropMod]; rfl)) hS3A1 hS3A2
    have hS3B := lhRunCropStage3B_meets
      (hpl.get (n := "lhRunCropStage3B") (by simp [lhRunCropMod]; rfl)) hOuter
    have hS3C1 := lhRunCropStage3C1_meets
      (hpl.get (n := "lhRunCropStage3C1") (by simp [lhRunCropMod]; rfl)) hFam
    have hS3C2A := lhRunCropStage3C2A_meets
      (hpl.get (n := "lhRunCropStage3C2A") (by simp [lhRunCropMod]; rfl))
      (lhRunCropWriteScalars_meets (w := w)
        (hpl.get (n := "lhRunCropWriteScalars") (by simp [lhRunCropMod]; rfl)))
    have hS3C2B := lhRunCropStage3C2B_meets
      (hpl.get (n := "lhRunCropStage3C2B") (by simp [lhRunCropMod]; rfl))
      (lhRunCropWritePtrs_meets (w := w)
        (hpl.get (n := "lhRunCropWritePtrs") (by simp [lhRunCropMod]; rfl)))
    have hS3C2 := lhRunCropStage3C2_meets
      (hpl.get (n := "lhRunCropStage3C2") (by simp [lhRunCropMod]; rfl)) hS3C2A hS3C2B
    exact lhRunCrop_meets (hpl.get (n := "lhRunCrop") (by simp [lhRunCropMod]; rfl))
      hS1 hS2 hS3A hS3B hS3C1 hS3C2
  · refine ⟨_, hpl.get (n := "lhRunCrop") (by simp [lhRunCropMod]; rfl), fun x args => ?_⟩
    have hbot : ((lhRunCropSpec w).withCost fun x _ =>
        lhRunCropCost x.1.cylEnc.length x.1.linkEnc.length).pre x args ≤ ⊥ := by
      simp only [Spec.withCost, lhRunCropSpec, Assn.iSup_mul]
      refine iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => ?_
      simp only [mul_assoc]
      exact Assn.pure_mul_le.mpr fun ⟨_, _, _, _, _, _, hw100⟩ => (hw2 (by wr_omega)).elim
    refine Tri.mono_pre (Tri.pure_pre (P := fun _ => ⊤) fun (hf : False) => hf.elim) fun ρ => ?_
    calc ⌜ρ = argRegs args⌝ * ((lhRunCropSpec w).withCost fun x _ =>
            lhRunCropCost x.1.cylEnc.length x.1.linkEnc.length).pre x args
        ≤ ⌜ρ = argRegs args⌝ * ⊥ := Assn.mul_le_mul_of_le le_rfl hbot
      _ = ⊥ := Assn.mul_bot _
      _ ≤ ⌜False⌝ * ⊤ := bot_le

end MinorDecomp
