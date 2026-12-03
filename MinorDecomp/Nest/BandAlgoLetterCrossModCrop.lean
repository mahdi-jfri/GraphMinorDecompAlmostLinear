/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunCrop
public import MinorDecomp.Nest.BandAlgoCropMain
public import MinorDecomp.Nest.BandAlgoLayersMain
public import MinorDecomp.Nest.BandAlgoRectMain

/-!
# Stage (a) Sub-Module for the Crosscap Letter Program (`lcRunCropMod`)

Packages the 17 Stage (a) (`lcRunCrop`) procedures into a deterministic linkable `Module String`
with pairwise distinct names and no randomness (`lcRunCropMod_noRand`),
and verifies (`lcRunCropMod_meets`) that in every placement of `lcRunCropMod`, `bandCropMod`,
`bandLayersMod`, and `bandRectMod`, together with the external glue callees, `"lcRunCrop"` meets
`lcRunCropSpec w` in linear time `lcRunCropCost`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Deterministic Word-RAM sub-module of Stage (a) (`lcRunCrop`, calls 1–10) of the crosscap
Lemma 10.7 program. External callees in `bandCropMod`, `bandLayersMod`, `bandRectMod`, and the
crosscap glue sub-module are referenced by their module string names. -/
def lcRunCropMod : Module String :=
  ⟨[("lcRunCropInitMap", fun idx => lcRunCropInitMap
      (idx "lcUnpackMap") (idx "br.unpackPeel") (idx "lcNodeMask")),
    ("lcRunCropInitCells", fun idx => lcRunCropInitCells
      (idx "lcReadCells") (idx "lcPortCodes") (idx "lcCylChordTab")
      (idx "lcEdgeCellTab") (idx "lcSelectShrunk")),
    ("lcRunCropInit", fun idx => lcRunCropInit
      (idx "lcWrite10") (idx "lcRunCropInitMap") (idx "lcRunCropInitCells")),
    ("lcRunCropRays", fun idx => lcRunCropRays (idx "bc.lastInMask")),
    ("lcRunCropTraceOne", fun idx => lcRunCropTraceOne
      (idx "bandTraceCycle") (idx "bc.peelMapScan")),
    ("lcRunCropTraceR0", fun idx => lcRunCropTraceR0
      (idx "lcRunCropTraceOne") (idx "lcFlagLabels") (idx "lcInnerVertMask")),
    ("lcRunCropTraceGRays", fun idx => lcRunCropTraceGRays
      (idx "lcRunCropTraceOne") (idx "lcFlagLabels") (idx "lcSetSlice") (idx "lcRunCropRays")),
    ("lcRunCropTraceGMasks", fun idx => lcRunCropTraceGMasks
      (idx "lcOrientAlign") (idx "lcInnerVertMask") (idx "bl.markSideCells")),
    ("lcRunCropTrace", fun idx => lcRunCropTrace
      (idx "lcWrite10") (idx "lcRunCropTraceGRays") (idx "lcRunCropTraceGMasks")
      (idx "lcRunCropTraceR0")),
    ("lcRunCropBandCall", fun idx => lcRunCropBandCall (idx "bandCrop")),
    ("lcRunCropBandFinish", fun idx => lcRunCropBandFinish (idx "bc.mapIdxSlice")),
    ("lcRunCropDoBand", fun idx => lcRunCropDoBand
      (idx "lcRunCropBandCall") (idx "lcRunCropBandFinish")),
    ("lcRunCropDoPostA", fun idx => lcRunCropDoPostA
      (idx "lcPackCropTx") (idx "bc.mapIdxSlice")),
    ("lcRunCropDoPostB", fun idx => lcRunCropDoPostB (idx "lcFilterOuterCells")),
    ("lcRunCropWriteDesc", fun idx => lcRunCropWriteDesc (idx "lcWrite10")),
    ("lcRunCropTail", fun idx => lcRunCropTail
      (idx "lcRunCropDoBand") (idx "lcRunCropDoPostA") (idx "lcRunCropDoPostB")
      (idx "lcRunCropWriteDesc")),
    ("lcRunCrop", fun idx => lcRunCrop
      (idx "lcRunCropInit") (idx "lcRunCropTrace") (idx "lcRunCropTail"))]⟩

/-- Procedure names of `lcRunCropMod`. -/
def lcRunCropModNames : List String :=
  ["lcRunCropInitMap", "lcRunCropInitCells", "lcRunCropInit", "lcRunCropRays",
   "lcRunCropTraceOne", "lcRunCropTraceR0", "lcRunCropTraceGRays", "lcRunCropTraceGMasks",
   "lcRunCropTrace", "lcRunCropBandCall", "lcRunCropBandFinish", "lcRunCropDoBand",
   "lcRunCropDoPostA", "lcRunCropDoPostB", "lcRunCropWriteDesc", "lcRunCropTail",
   "lcRunCrop"]

end

public theorem lcRunCropMod_noRand : lcRunCropMod.NoRand :=
  Module.noRand_of_check fun _ => rfl

/-- **Verification of `lcRunCropMod`:** in every placement of `lcRunCropMod`, `bandCropMod`,
`bandLayersMod`, and `bandRectMod`, given the external glue callees, `"lcRunCrop"` meets
`lcRunCropSpec w` in linear time `lcRunCropCost`. -/
public theorem lcRunCropMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : lcRunCropMod.Placed p idx)
    (hBC : bandCropMod.Placed p idx)
    (hBL : bandLayersMod.Placed p idx)
    (hBR : bandRectMod.Placed p idx)
    (hW10 : Meets w p (idx "lcWrite10") ((lcWrite10Spec w).withCost fun _ _ => lcWrite10Cost))
    (hUM : Meets w p (idx "lcUnpackMap") ((lcUnpackMapSpec w).withCost fun x _ =>
      lcUnpackMapCost x.1.F))
    (hNM : Meets w p (idx "lcNodeMask") ((lcNodeMaskSpec w).withCost fun x _ =>
      lcNodeMaskCost x.1.F))
    (hRC : Meets w p (idx "lcReadCells") ((lcReadCellsSpec w).withCost fun x _ =>
      lcReadCellsCost x.cells.length (x.cells.flatMap Cell.encode).length))
    (hPC : Meets w p (idx "lcPortCodes") ((lcPortCodesSpec w).withCost fun x _ =>
      lcPortCodesCost x.1.length))
    (hCC : Meets w p (idx "lcCylChordTab") ((lcCylChordTabSpec w).withCost fun x _ =>
      lcCylChordTabCost x.cells.length))
    (hEC : Meets w p (idx "lcEdgeCellTab") ((lcEdgeCellTabSpec w).withCost fun x _ =>
      lcEdgeCellTabCost (x.1.map Cell.edges).flatten.length x.1.length))
    (hSS : Meets w p (idx "lcSelectShrunk") ((lcSelectShrunkSpec w).withCost fun x _ =>
      lcSelectShrunkCost x.2))
    (hFL : Meets w p (idx "lcFlagLabels") ((lcFlagLabelsSpec w).withCost fun x _ =>
      lcFlagLabelsCost x.2.2.length))
    (hSet : Meets w p (idx "lcSetSlice") ((lcSetSliceSpec w).withCost fun x _ =>
      55 * x.2.2.1 + 30))
    (hOA : 2 < 2 ^ w → Meets w p (idx "lcOrientAlign") ((lcOrientAlignSpec w).withCost fun x _ =>
      lcOrientAlignCost x.Ω.length x.C.length))
    (hIV : Meets w p (idx "lcInnerVertMask") ((lcInnerVertMaskSpec w).withCost fun x _ =>
      lcInnerVertMaskCost x))
    (hPK : Meets w p (idx "lcPackCropTx") ((lcPackCropTxSpec w).withCost fun x _ =>
      lcPackCropTxCost x))
    (hFO : Meets w p (idx "lcFilterOuterCells") ((lcFilterOuterCellsSpec w).withCost fun x _ =>
      lcFilterOuterCellsCost x)) :
    Meets w p (idx "lcRunCrop") ((lcRunCropSpec w).withCost fun x _ =>
      lcRunCropCost x.1.cylEnc.length x.1.linkEnc.length) := by
  by_cases hw2 : 2 < 2 ^ w
  · have hw1 : 1 < 2 ^ w := by wr_omega
    have hUP : Meets w p (idx "br.unpackPeel") ((rectUnpackPeelTablesSpec w).withCost fun x _ =>
        rectUnpackPeelTablesCost x.1.F) :=
      rectUnpackPeelTables_meets (hBR.get (n := "br.unpackPeel") (by simp [bandRectMod]; rfl))
    have hLM : Meets w p (idx "bc.lastInMask") ((cropLastInMaskSpec w).withCost fun x _ =>
        cropLastInMaskCost x.2.length) :=
      cropLastInMask_meets hw1 (hBC.get (n := "bc.lastInMask") (by simp [bandCropMod]; rfl))
    have hMS : Meets w p (idx "bc.mapIdxSlice") ((cropMapIdxSliceSpec w).withCost fun x _ =>
        cropMapIdxSliceCost x.len) :=
      cropMapIdxSlice_meets hw1 (hBC.get (n := "bc.mapIdxSlice") (by simp [bandCropMod]; rfl))
    have hTC : Meets w p (idx "bandTraceCycle") ((layerTraceCycleSpec w).withCost fun x _ =>
        320 * x.D.verts.length + 80) :=
      bandLayersMod_traceCycle_meets hBL
    have hPS : Meets w p (idx "bc.peelMapScan") ((peelMapScanSpec w).withCost fun s _ =>
        peelMapScanCost s.M.F s.C.length) :=
      peelMapScan_meets (hBC.get (n := "bc.peelMapScan") (by simp [bandCropMod]; rfl))
        (markCycleFlags_meets hw2 (hBC.get (n := "bc.markCycleFlags") (by simp [bandCropMod]; rfl)))
        (traceSideScan_meets hw1 (hBC.get (n := "bc.traceSideScan") (by simp [bandCropMod]; rfl))
          (traceRelaxFlag_meets hw1 (hBC.get (n := "bc.traceRelaxFlag")
            (by simp [bandCropMod]; rfl))))
        (alignCycleBySide_meets hw2 (hBC.get (n := "bc.alignCycleBySide")
          (by simp [bandCropMod]; rfl)))
    have hSC : Meets w p (idx "bl.markSideCells") ((layerMarkSideCellsSpec w).withCost fun x _ =>
        70 * x.1.flatten.length + 120 * x.1.length + 50) :=
      layerMarkSideCells_meets (hBL.get (n := "bl.markSideCells") (by simp [bandLayersMod]; rfl))
        (layerMarkSlice_meets (hBL.get (n := "bl.markSlice") (by simp [bandLayersMod]; rfl)))
    have hInitMap := lcRunCropInitMap_meets
      (hpl.get (n := "lcRunCropInitMap") (by simp [lcRunCropMod]; rfl)) hUM hUP hNM
    have hInitCells := lcRunCropInitCells_meets
      (hpl.get (n := "lcRunCropInitCells") (by simp [lcRunCropMod]; rfl)) hRC hPC hCC hEC hSS
    have hInit := lcRunCropInit_meets
      (hpl.get (n := "lcRunCropInit") (by simp [lcRunCropMod]; rfl)) hW10 hInitMap hInitCells
    have hRays := lcRunCropRays_meets
      (hpl.get (n := "lcRunCropRays") (by simp [lcRunCropMod]; rfl)) hLM
    have hTraceOne := lcRunCropTraceOne_meets
      (hpl.get (n := "lcRunCropTraceOne") (by simp [lcRunCropMod]; rfl)) hTC hPS
    have hTraceR0 := lcRunCropTraceR0_meets
      (hpl.get (n := "lcRunCropTraceR0") (by simp [lcRunCropMod]; rfl)) hTraceOne hFL hIV
    have hTraceGRays := lcRunCropTraceGRays_meets
      (hpl.get (n := "lcRunCropTraceGRays") (by simp [lcRunCropMod]; rfl))
      hTraceOne hFL hSet hRays
    have hTraceGMasks := lcRunCropTraceGMasks_meets
      (hpl.get (n := "lcRunCropTraceGMasks") (by simp [lcRunCropMod]; rfl))
      (hOA hw2) hIV hSC
    have hTrace := lcRunCropTrace_meets
      (hpl.get (n := "lcRunCropTrace") (by simp [lcRunCropMod]; rfl))
      hW10 hTraceGRays hTraceGMasks hTraceR0
    have hBandCall := lcRunCropBandCall_meets
      (hpl.get (n := "lcRunCropBandCall") (by simp [lcRunCropMod]; rfl))
      (bandCropMod_meets (w := w) hBC)
    have hBandFin := lcRunCropBandFinish_meets
      (hpl.get (n := "lcRunCropBandFinish") (by simp [lcRunCropMod]; rfl)) hMS
    have hDoBand := lcRunCropDoBand_meets
      (hpl.get (n := "lcRunCropDoBand") (by simp [lcRunCropMod]; rfl)) hBandCall hBandFin
    have hDoPostA := lcRunCropDoPostA_meets
      (hpl.get (n := "lcRunCropDoPostA") (by simp [lcRunCropMod]; rfl)) hPK hMS
    have hDoPostB := lcRunCropDoPostB_meets
      (hpl.get (n := "lcRunCropDoPostB") (by simp [lcRunCropMod]; rfl)) hFO
    have hWriteDesc := lcRunCropWriteDesc_meets
      (hpl.get (n := "lcRunCropWriteDesc") (by simp [lcRunCropMod]; rfl)) hW10
    have hTail := lcRunCropTail_meets
      (hpl.get (n := "lcRunCropTail") (by simp [lcRunCropMod]; rfl))
      hDoBand hDoPostA hDoPostB hWriteDesc
    exact lcRunCrop_meets (hpl.get (n := "lcRunCrop") (by simp [lcRunCropMod]; rfl))
      hInit hTrace hTail
  · refine ⟨_, hpl.get (n := "lcRunCrop") (by simp [lcRunCropMod]; rfl), fun x args => ?_⟩
    have hbot : ((lcRunCropSpec w).withCost fun x _ =>
        lcRunCropCost x.1.cylEnc.length x.1.linkEnc.length).pre x args ≤ ⊥ := by
      simp only [Spec.withCost, lcRunCropSpec, Assn.iSup_mul]
      refine iSup_le fun hp => ?_
      simp only [mul_assoc]
      exact Assn.pure_mul_le.mpr fun ⟨_, _, _, _, _, _, hw46⟩ => (hw2 (by wr_omega)).elim
    refine Tri.mono_pre (Tri.pure_pre (P := fun _ => ⊤) fun (hf : False) => hf.elim) fun ρ => ?_
    calc ⌜ρ = argRegs args⌝ * ((lcRunCropSpec w).withCost fun x _ =>
            lcRunCropCost x.1.cylEnc.length x.1.linkEnc.length).pre x args
        ≤ ⌜ρ = argRegs args⌝ * ⊥ := Assn.mul_le_mul_of_le le_rfl hbot
      _ = ⊥ := Assn.mul_bot _
      _ ≤ ⌜False⌝ * ⊤ := bot_le

end MinorDecomp
