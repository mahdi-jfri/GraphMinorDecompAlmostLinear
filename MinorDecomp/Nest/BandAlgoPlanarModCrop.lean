/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunCropMain
public import MinorDecomp.Nest.BandAlgoLetterCrossModGlueBase
import MinorDecomp.Wram.FastNames
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (a) Sub-Module for the Planar Picture Program (`lpRunCropMod`)

Packages all 22 Stage (a) (`lpRunCrop`) procedures into a deterministic linkable `Module String`
with pairwise distinct names (`lpRunCropMod_names_nodup`) and no randomness
(`lpRunCropMod_noRand`), and verifies (`lpRunCropMod_meets`) that in every
placement of `lpRunCropMod`, `lcGlueBaseMod`, `bandCropMod`, `bandLayersMod`, and `bandRectMod`,
`"lpRunCrop"` meets `lpRunMainCropSpec w lpRunCropC` with explicit linear cost
`planarPictureCost lpRunCropC`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Deterministic Word-RAM sub-module of Stage (a) (`lpRunCrop`, calls 1–10) of the planar
Lemma 10.7 picture program. Reuses `lcGlueBaseMod`, `bandCropMod`, `bandLayersMod`, and
`bandRectMod`. -/
def lpRunCropMod : Module String :=
  ⟨[("lpCropSetupA", fun idx => lpCropSetupA
      (idx "lcUnpackMap") (idx "br.unpackPeel") (idx "lcNodeMask")),
    ("lpCropSetupB1", fun idx => lpCropSetupB1
      (idx "lcReadCells") (idx "lcPortCodes")),
    ("lpCropSetupB2", fun idx => lpCropSetupB2
      (idx "lcEdgeCellTab") (idx "lcCylChordTab") (idx "lcSelectShrunk")),
    ("lpCropSetupB", fun idx => lpCropSetupB
      (idx "lpCropSetupB1") (idx "lpCropSetupB2")),
    ("lpCropSetupC", fun idx => lpCropSetupC (idx "bandTraceCycle")),
    ("lpCropSetup", fun idx => lpCropSetup
      (idx "lpCropSetupA") (idx "lpCropSetupB") (idx "lpCropSetupC")),
    ("lpCropPeelSide", fun idx => lpCropPeelSide
      (idx "bc.peelMapScan") (idx "lcFlagLabels")),
    ("lpCropOmMask", fun idx => lpCropOmMask (idx "lcSetSlice")),
    ("lpCropRayBounds", fun idx => lpCropRayBounds (idx "bc.lastInMask")),
    ("lpCropRayWrap", fun idx => lpCropRayWrap (idx "lpCropRayBounds")),
    ("lpCropAlignB", fun idx => lpCropAlignB (idx "lcOrientAlign")),
    ("lpCropOrient", fun idx => lpCropOrient
      (idx "lpCropPeelSide") (idx "lpCropOmMask")
      (idx "lpCropRayWrap") (idx "lpCropAlignB")),
    ("lpCropMasks", fun idx => lpCropMasks
      (idx "lcInnerVertMask") (idx "bl.markSideCells")),
    ("lpCropCallMain", fun idx => lpCropCallMain (idx "bandCrop")),
    ("lpCropPostMain", fun idx => lpCropPostMain (idx "bc.mapIdxSlice")),
    ("lpCropMain", fun idx => lpCropMain
      (idx "lpCropCallMain") (idx "lpCropPostMain")),
    ("lpCropPre", fun idx => lpCropPre
      (idx "lpCropSetup") (idx "lpCropOrient")
      (idx "lpCropMasks") (idx "lpCropMain")),
    ("lpCropTxAndR0", fun idx => lpCropTxAndR0
      (idx "lcPackCropTx") (idx "bc.mapIdxSlice")),
    ("lpCropOuterCells", fun idx => lpCropOuterCells (idx "lcFilterOuterCells")),
    ("lpCropPackDesc", fun _ => lpCropPackDesc),
    ("lpCropStage", fun idx => lpCropStage
      (idx "lpCropPre") (idx "lpCropTxAndR0")
      (idx "lpCropOuterCells") (idx "lpCropPackDesc")),
    ("lpRunCrop", fun idx => lpRunCrop (idx "lpCropStage"))]⟩

/-- Procedure names of `lpRunCropMod`. -/
def lpRunCropModNames : List String :=
  ["lpCropSetupA", "lpCropSetupB1", "lpCropSetupB2", "lpCropSetupB", "lpCropSetupC", "lpCropSetup",
   "lpCropPeelSide", "lpCropOmMask", "lpCropRayBounds", "lpCropRayWrap", "lpCropAlignB",
   "lpCropOrient", "lpCropMasks", "lpCropCallMain", "lpCropPostMain", "lpCropMain", "lpCropPre",
   "lpCropTxAndR0", "lpCropOuterCells", "lpCropPackDesc", "lpCropStage", "lpRunCrop"]

end

public theorem lpRunCropMod_names : lpRunCropMod.names = lpRunCropModNames := rfl

public theorem lpRunCropMod_names_nodup : lpRunCropMod.names.Nodup := by
  rw [lpRunCropMod_names]; fast_names_nodup

public theorem lpRunCropMod_noRand : lpRunCropMod.NoRand :=
  Module.noRand_of_check fun _ => rfl

/-- **Verification of `lpRunCropMod`:** in every placement of `lpRunCropMod`, `lcGlueBaseMod`,
`bandCropMod`, `bandLayersMod`, and `bandRectMod`, `"lpRunCrop"` meets
`lpRunMainCropSpec w lpRunCropC` with explicit linear cost `planarPictureCost lpRunCropC`. -/
public theorem lpRunCropMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : lpRunCropMod.Placed p idx)
    (hGB : lcGlueBaseMod.Placed p idx)
    (hBC : bandCropMod.Placed p idx)
    (hBL : bandLayersMod.Placed p idx)
    (hBR : bandRectMod.Placed p idx) :
    Meets w p (idx "lpRunCrop") ((lpRunMainCropSpec w lpRunCropC).withCost fun x _ =>
      planarPictureCost lpRunCropC x.1) := by
  by_cases hw2 : 2 < 2 ^ w
  · have hw1 : 1 < 2 ^ w := by wr_omega
    have hUP := rectUnpackPeelTables_meets (w := w)
      (hBR.get (n := "br.unpackPeel") (by simp [bandRectMod]; rfl))
    have hLM := cropLastInMask_meets hw1
      (hBC.get (n := "bc.lastInMask") (by simp [bandCropMod]; rfl))
    have hMS := cropMapIdxSlice_meets hw1
      (hBC.get (n := "bc.mapIdxSlice") (by simp [bandCropMod]; rfl))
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
    have hSetupA := lpCropSetupA_meets
      (hpl.get (n := "lpCropSetupA") (by simp [lpRunCropMod]; rfl))
      (lcGlueBaseMod_unpackMap_meets (w := w) hGB) hUP
      (lcGlueBaseMod_nodeMask_meets (w := w) hGB)
    have hSetupB1 := lpCropSetupB1_meets
      (hpl.get (n := "lpCropSetupB1") (by simp [lpRunCropMod]; rfl))
      (lcGlueBaseMod_readCells_meets (w := w) hGB hBL)
      (lcGlueBaseMod_portCodes_meets (w := w) hGB)
    have hSetupB2 := lpCropSetupB2_meets
      (hpl.get (n := "lpCropSetupB2") (by simp [lpRunCropMod]; rfl))
      (lcGlueBaseMod_edgeCellTab_meets (w := w) hGB)
      (lcGlueBaseMod_cylChordTab_meets (w := w) hGB)
      (lcGlueBaseMod_selectShrunk_meets (w := w) hGB)
    have hSetupB := lpCropSetupB_meets
      (hpl.get (n := "lpCropSetupB") (by simp [lpRunCropMod]; rfl)) hSetupB1 hSetupB2
    have hSetupC := lpCropSetupC_meets
      (hpl.get (n := "lpCropSetupC") (by simp [lpRunCropMod]; rfl)) hTC
    have hSetup := lpCropSetup_meets
      (hpl.get (n := "lpCropSetup") (by simp [lpRunCropMod]; rfl)) hSetupA hSetupB hSetupC
    have hPeelSide := lpCropPeelSide_meets
      (hpl.get (n := "lpCropPeelSide") (by simp [lpRunCropMod]; rfl)) hPS
      (lcGlueBaseMod_flagLabels_meets (w := w) hGB)
    have hOmMask := lpCropOmMask_meets
      (hpl.get (n := "lpCropOmMask") (by simp [lpRunCropMod]; rfl))
      (lcGlueBaseMod_setSlice_meets (w := w) hGB)
    have hRayBounds := lpCropRayBounds_meets
      (hpl.get (n := "lpCropRayBounds") (by simp [lpRunCropMod]; rfl)) hLM
    have hRayWrap := lpCropRayWrap_meets
      (hpl.get (n := "lpCropRayWrap") (by simp [lpRunCropMod]; rfl)) hRayBounds
    have hAlignB := lpCropAlignB_meets
      (hpl.get (n := "lpCropAlignB") (by simp [lpRunCropMod]; rfl))
      (lcGlueBaseMod_orientAlign_meets hw2 hGB hBC)
    have hOrient := lpCropOrient_meets
      (hpl.get (n := "lpCropOrient") (by simp [lpRunCropMod]; rfl))
      hPeelSide hOmMask hRayWrap hAlignB
    have hMasks := lpCropMasks_meets
      (hpl.get (n := "lpCropMasks") (by simp [lpRunCropMod]; rfl))
      (lcGlueBaseMod_innerVertMask_meets (w := w) hGB hBL) hSC
    have hCallMain := lpCropCallMain_meets
      (hpl.get (n := "lpCropCallMain") (by simp [lpRunCropMod]; rfl))
      (bandCropMod_meets (w := w) hBC)
    have hPostMain := lpCropPostMain_meets
      (hpl.get (n := "lpCropPostMain") (by simp [lpRunCropMod]; rfl)) hMS
    have hMain := lpCropMain_meets
      (hpl.get (n := "lpCropMain") (by simp [lpRunCropMod]; rfl)) hCallMain hPostMain
    have hPre := lpCropPre_meets
      (hpl.get (n := "lpCropPre") (by simp [lpRunCropMod]; rfl))
      hSetup hOrient hMasks hMain
    have hTxR0 := lpCropTxAndR0_meets
      (hpl.get (n := "lpCropTxAndR0") (by simp [lpRunCropMod]; rfl))
      (lcGlueBaseMod_packCropTx_meets (w := w) hGB) hMS
    have hOuter := lpCropOuterCells_meets
      (hpl.get (n := "lpCropOuterCells") (by simp [lpRunCropMod]; rfl))
      (lcGlueBaseMod_filterOuterCells_meets (w := w) hGB hBL)
    have hPack := lpCropPackDesc_meets (w := w)
      (hpl.get (n := "lpCropPackDesc") (by simp [lpRunCropMod]; rfl))
    have hStage := lpCropStage_meets
      (hpl.get (n := "lpCropStage") (by simp [lpRunCropMod]; rfl))
      hPre hTxR0 hOuter hPack
    exact lpRunCrop_meets
      (hpl.get (n := "lpRunCrop") (by simp [lpRunCropMod]; rfl)) hStage
  · refine ⟨_, hpl.get (n := "lpRunCrop") (by simp [lpRunCropMod]; rfl), fun x args => ?_⟩
    have hbot : ((lpRunMainCropSpec w lpRunCropC).withCost fun x _ =>
        planarPictureCost lpRunCropC x.1).pre x args ≤ ⊥ := by
      simp only [Spec.withCost, lpRunMainCropSpec, Assn.iSup_mul]
      refine iSup_le fun _ => iSup_le fun _ => ?_
      simp only [mul_assoc]
      exact Assn.pure_mul_le.mpr fun ⟨_, _, _, hhp⟩ =>
        (hw2 (by dsimp [planarPictureCost, lpRunCropC] at hhp; wr_omega)).elim
    refine Tri.mono_pre (Tri.pure_pre (P := fun _ => ⊤) fun (hf : False) => hf.elim) fun ρ => ?_
    calc ⌜ρ = argRegs args⌝ * ((lpRunMainCropSpec w lpRunCropC).withCost fun x _ =>
            planarPictureCost lpRunCropC x.1).pre x args
        ≤ ⌜ρ = argRegs args⌝ * ⊥ := Assn.mul_le_mul_of_le le_rfl hbot
      _ = ⊥ := Assn.mul_bot _
      _ ≤ ⌜False⌝ * ⊤ := bot_le

end MinorDecomp
