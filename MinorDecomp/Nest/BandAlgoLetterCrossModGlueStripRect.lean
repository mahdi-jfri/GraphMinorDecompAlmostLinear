/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoStripRectRunMod
public import MinorDecomp.Nest.BandAlgoLetterCrossModGlueBase
public import MinorDecomp.Nest.BandAlgoLetterCrossModGlueChords

/-!
# Strip-Decode and Rect-Filter Glue Sub-Module (`lcGlueStripRectMod`)

Packages the 12 shared glue procedures required by `bandStripRectMod` beyond `lcGlueBaseMod` and
`lcGlueChordsMod`:

- strip decoding (`lcTxPathOff`, `lcOrientTx`, `lcSelAll`, `lcMapRevSlice`, `lcPullTxPath`,
  `lcStripTables`, `lcStripEnds`, `lcDecodeStrip` from `BandAlgoGlueStrip`,
  `BandAlgoGlueStripMain`, `BandAlgoGlueStripDecode`);
- rectangle cell filtering (`lcMapCsrItem`, `lcFilterRectCellsCore`, `lcRectMasksAndIn`,
  `lcFilterRectCells` from `BandAlgoGlueRefineFilter`).

Proves `lcGlueStripRectMod_noRand` and
`lcGlueStripRectMod_bandStripRect_meets`: in every placement of `bandStripRectMod`,
`lcGlueStripRectMod`, `lcGlueBaseMod`, `lcGlueChordsMod`, `bandCropMod`, `bandLayersMod`, and
`bandRectMod`, `"bandStripRect"` meets `bandStripRectSpec w` in time `bandStripRectCost` with no
external word-size hypothesis (discharging `2 < 2 ^ w` from `hp + bandStripRectSpace x < 2 ^ w`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Deterministic Word-RAM sub-module containing the 12 strip-decoding and rectangle-filtering
glue procedures called by `bandStripRectMod`. -/
def lcGlueStripRectMod : Module String :=
  ⟨[("lcTxPathOff", fun _ => lcTxPathOff),
    ("lcOrientTx", fun idx => lcOrientTx (idx "lcCopyRevSlice")),
    ("lcSelAll", fun _ => lcSelAll),
    ("lcMapRevSlice", fun _ => lcMapRevSlice),
    ("lcPullTxPath", fun idx => lcPullTxPath (idx "lcTxPathOff") (idx "lcMapRevSlice")),
    ("lcStripTables", fun idx => lcStripTables
      (idx "bc.ascCompact") (idx "bc.mapIdxSlice") (idx "lcSetSlice")),
    ("lcStripEnds", fun idx => lcStripEnds
      (idx "lcTxPathOff") (idx "bc.findIdx") (idx "bc.mapIdxSlice")),
    ("lcDecodeStrip", fun idx => lcDecodeStrip
      (idx "lcStripTables") (idx "lcSetSlice") (idx "lcOrientTx")
      (idx "lcPackCropTx") (idx "lcSelAll") (idx "lcPullTxPath") (idx "lcStripEnds")),
    ("lcMapCsrItem", fun idx => lcMapCsrItem (idx "lcMapSliceOff")),
    ("lcFilterRectCellsCore", fun idx => lcFilterRectCellsCore (idx "lcMapCsrItem")),
    ("lcRectMasksAndIn", fun idx => lcRectMasksAndIn
      (idx "lcNodeMask") (idx "lcSetSlice") (idx "bc.mapIdxSlice")),
    ("lcFilterRectCells", fun idx => lcFilterRectCells
      (idx "lcFilterRectCellsCore") (idx "lcRectMasksAndIn"))]⟩

/-- Procedure names of `lcGlueStripRectMod`. -/
def lcGlueStripRectModNames : List String :=
  ["lcTxPathOff", "lcOrientTx", "lcSelAll", "lcMapRevSlice", "lcPullTxPath",
   "lcStripTables", "lcStripEnds", "lcDecodeStrip", "lcMapCsrItem",
   "lcFilterRectCellsCore", "lcRectMasksAndIn", "lcFilterRectCells"]

end

public theorem lcGlueStripRectMod_noRand : lcGlueStripRectMod.NoRand :=
  Module.noRand_of_check fun _ => rfl

/-! ## Entry Verification Theorems -/

public section

theorem lcGlueStripRectMod_decodeStrip_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw1 : 1 < 2 ^ w)
    (hpl : lcGlueStripRectMod.Placed p idx)
    (hGB : lcGlueBaseMod.Placed p idx)
    (hGC : lcGlueChordsMod.Placed p idx)
    (hBC : bandCropMod.Placed p idx) :
    Meets w p (idx "lcDecodeStrip")
      ((lcDecodeStripSpec w).withCost fun x _ => lcDecodeStripCost x) := by
  have hasc := cropAscCompact_meets hw1
    (hBC.get (n := "bc.ascCompact") (by simp [bandCropMod]; rfl))
  have hmap := cropMapIdxSlice_meets hw1
    (hBC.get (n := "bc.mapIdxSlice") (by simp [bandCropMod]; rfl))
  have hfi := cropFindIdx_meets hw1
    (hBC.get (n := "bc.findIdx") (by simp [bandCropMod]; rfl))
  have hset := lcGlueBaseMod_setSlice_meets (w := w) hGB
  have hst := lcStripTables_meets
    (hpl.get (n := "lcStripTables") (by simp [lcGlueStripRectMod]; rfl)) hasc hmap hset
  have hori := lcOrientTx_meets
    (hpl.get (n := "lcOrientTx") (by simp [lcGlueStripRectMod]; rfl))
    (lcGlueChordsMod_copyRevSlice_meets (w := w) hGC)
  have htxOff := lcTxPathOff_meets (w := w)
    (hpl.get (n := "lcTxPathOff") (by simp [lcGlueStripRectMod]; rfl))
  have hpul := lcPullTxPath_meets
    (hpl.get (n := "lcPullTxPath") (by simp [lcGlueStripRectMod]; rfl)) htxOff
    (lcMapRevSlice_meets (w := w)
      (hpl.get (n := "lcMapRevSlice") (by simp [lcGlueStripRectMod]; rfl)))
  have hend := lcStripEnds_meets
    (hpl.get (n := "lcStripEnds") (by simp [lcGlueStripRectMod]; rfl)) htxOff hfi hmap
  exact lcDecodeStrip_meets
    (hpl.get (n := "lcDecodeStrip") (by simp [lcGlueStripRectMod]; rfl))
    hst hset hori (lcGlueBaseMod_packCropTx_meets (w := w) hGB)
    (lcSelAll_meets (w := w) (hpl.get (n := "lcSelAll") (by simp [lcGlueStripRectMod]; rfl)))
    hpul hend

theorem lcGlueStripRectMod_filterRectCells_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw1 : 1 < 2 ^ w)
    (hpl : lcGlueStripRectMod.Placed p idx)
    (hGB : lcGlueBaseMod.Placed p idx)
    (hBC : bandCropMod.Placed p idx) :
    Meets w p (idx "lcFilterRectCells")
      ((lcFilterRectCellsSpec w).withCost fun x _ => lcFilterRectCellsCost x) := by
  have hmc := lcMapCsrItem_meets
    (hpl.get (n := "lcMapCsrItem") (by simp [lcGlueStripRectMod]; rfl))
    (lcGlueBaseMod_mapSliceOff_meets (w := w) hGB)
  have hfc := lcFilterRectCellsCore_meets
    (hpl.get (n := "lcFilterRectCellsCore") (by simp [lcGlueStripRectMod]; rfl)) hmc
  have hma := lcRectMasksAndIn_meets
    (hpl.get (n := "lcRectMasksAndIn") (by simp [lcGlueStripRectMod]; rfl))
    (lcGlueBaseMod_nodeMask_meets (w := w) hGB)
    (lcGlueBaseMod_setSlice_meets (w := w) hGB)
    (cropMapIdxSlice_meets hw1 (hBC.get (n := "bc.mapIdxSlice") (by simp [bandCropMod]; rfl)))
  exact lcFilterRectCells_meets
    (hpl.get (n := "lcFilterRectCells") (by simp [lcGlueStripRectMod]; rfl)) hfc hma

/-- **Unconditional verification of `"bandStripRect"` from its placed modules:** discharges
`2 < 2 ^ w` internally from `hp + bandStripRectSpace x < 2 ^ w` in `bandStripRectSpec.pre`. -/
theorem lcGlueStripRectMod_bandStripRect_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hBSR : bandStripRectMod.Placed p idx)
    (hGSR : lcGlueStripRectMod.Placed p idx)
    (hGB : lcGlueBaseMod.Placed p idx)
    (hGC : lcGlueChordsMod.Placed p idx)
    (hBC : bandCropMod.Placed p idx)
    (hBL : bandLayersMod.Placed p idx)
    (hBR : bandRectMod.Placed p idx) :
    Meets w p (idx "bandStripRect")
      ((bandStripRectSpec w).withCost fun x _ => bandStripRectCost x) := by
  by_cases hw2 : 2 < 2 ^ w
  · have hw1 : 1 < 2 ^ w := by wr_omega
    exact bandStripRectMod_meets hw2 hBSR hBR
      (lcGlueStripRectMod_decodeStrip_meets hw1 hGSR hGB hGC hBC)
      (lcGlueBaseMod_readCells_meets hGB hBL)
      (lcGlueBaseMod_bandRefineMap_meets hGB hBL hBR)
      (lcGlueStripRectMod_filterRectCells_meets hw1 hGSR hGB hBC)
  · refine ⟨_, hBSR.get (n := "bandStripRect") (by simp [bandStripRectMod]; rfl), fun x args => ?_⟩
    have hSp : 2 < bandStripRectSpace x := by
      unfold bandStripRectSpace bandStripRectSize; wr_omega
    have hbot : ((bandStripRectSpec w).withCost fun x _ => bandStripRectCost x).pre x args ≤ ⊥ := by
      simp only [Spec.withCost, bandStripRectSpec, Assn.iSup_mul]
      refine iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => iSup_le fun _ =>
        iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => iSup_le fun _ =>
        iSup_le fun _ => iSup_le fun hp => ?_
      simp only [mul_assoc]
      exact Assn.pure_mul_le.mpr fun ⟨_, _, _, hhp⟩ => (hw2 (by wr_omega)).elim
    refine Tri.mono_pre (Tri.pure_pre (P := fun _ => ⊤) fun (hf : False) => hf.elim) fun ρ => ?_
    calc ⌜ρ = argRegs args⌝ *
            ((bandStripRectSpec w).withCost fun x _ => bandStripRectCost x).pre x args
        ≤ ⌜ρ = argRegs args⌝ * ⊥ := Assn.mul_le_mul_of_le le_rfl hbot
      _ = ⊥ := Assn.mul_bot _
      _ ≤ ⌜False⌝ * ⊤ := bot_le

end

end MinorDecomp
