/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunSpheresHost
public import MinorDecomp.Nest.BandAlgoPlanarRunSpheresHostMain
public import MinorDecomp.Nest.BandAlgoLetterCrossModGlueChords
public import MinorDecomp.Nest.BandAlgoLayersMain
import WordRAM.Sep.Tactic

/-!
# The Module of Stage (e) of the Planar Picture (`lpRunSpheresHostMod`)

The module holds every procedure that stage (e) (`lpRunSpheresHost`) calls, under its own name,
except the procedures of three library modules that it uses as they are:
* `bandLayersMod`: the copy of a slice (`"bl.copyOff"`), the marks of a slice (`"bl.markSlice"`),
  the side masks of a level (`"bandSideMasks"`), the out masks, the opening, the cuts, the joins
  and the selector of a band;
* `lcGlueChordsMod`: the peel of a map along a cycle (`"lcPeelCycle"`), which uses
  `bandCropMod`.

The small glue procedures that stage (e) shares with the letter programs (the node mask, the flag
labels, the map of a slice, the copy of a list of a table, the two cell emitters, the unpacking
of the edges of a graph and the map emitter of the paste) are here under names that start with
`lp.`, so that the planar program does not need the glue modules of the letter programs.

The procedure `"lpRunSpheresHost"` meets `lpRunSpheresHostSpec` in every placement of this module
when the nine library procedures that it calls meet their specs (`LpRunSpheresHostBase`,
`lpRunSpheresHostMod_meets`). The entry for the run is the wrapper `"lpRunSpheresHostMain"`,
which meets `lpRunMainSpheresHostSpec` under the pure hypothesis of
`lpRunSpheresHostMain_meets_of` (`lpRunSpheresHostMod_main_meets_of`). There the library
modules are placed with their own index function `idxBase`, as in the stage hypotheses of
`bandPlanarPictureMod_closed`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- The procedures of stage (e) of the planar picture. -/
def lpRunSpheresHostMod : Module String :=
  ⟨[("lpRunSpheresHostMain", fun idx => lpRunSpheresHostMain (idx "lpRunSpheresHost")),
    ("lpRunSpheresHost", fun idx => lpRunSpheresHost (idx "lpRunSpheresCap")
      (idx "lpRunSpheresSphAt") (idx "lpRunHostAt") (idx "lpRunSpheresBandAt")
      (idx "lpRunSpheresDescAt")),
    ("lpRunSpheresCap", fun _ => lpRunSpheresCap),
    ("lpRunSpheresSphAt", fun idx => lpRunSpheresSphAt (idx "lpRunSpheresSph")),
    ("lpRunSpheresSph", fun idx => lpRunSpheresSph (idx "bandOpening") (idx "lpRunSpheresFetch")
      (idx "lpRunSpheresPeel") (idx "lpRunSpheresCopy") (idx "lpRunSpheresMasks")),
    ("lpRunSpheresFetch", fun idx => lpRunSpheresFetch (idx "bl.copyOff")),
    ("lpRunSpheresPeel", fun idx => lpRunSpheresPeel (idx "lpRunSpheresPtrs")
      (idx "lpPeelSphere")),
    ("lpRunSpheresPtrs", fun _ => lpRunSpheresPtrs),
    ("lpPeelSphere", fun idx => lpPeelSphere (idx "lcPeelCycle") (idx "lpFilterSphereCells")
      (idx "lpMapSphereTraces")),
    ("lpFilterSphereCells", fun idx => lpFilterSphereCells (idx "lpFilterSphereArrays")
      (idx "lpFilterSphereChTab")),
    ("lpFilterSphereArrays", fun idx => lpFilterSphereArrays (idx "lp.copyCsrItem")),
    ("lpFilterSphereChTab", fun idx => lpFilterSphereChTab (idx "lpRemapChordRow")),
    ("lpRemapChordRow", fun idx => lpRemapChordRow (idx "bl.copyOff") (idx "lp.mapSliceOff")),
    ("lpMapSphereTraces", fun idx => lpMapSphereTraces (idx "lp.mapSliceOff")
      (idx "lp.flagLabels")),
    ("lpRunSpheresCopy", fun idx => lpRunSpheresCopy (idx "lpRunSpheresEnc") (idx "bl.copyOff")),
    ("lpRunSpheresEnc", fun idx => lpRunSpheresEnc (idx "bl.copyOff")),
    ("lpRunSpheresMasks", fun idx => lpRunSpheresMasks (idx "lpRunSpheresLevel")),
    ("lpRunSpheresLevel", fun idx => lpRunSpheresLevel (idx "lpRunSpheresFetch")
      (idx "bandSideMasks")),
    ("lpRunHostAt", fun idx => lpRunHostAt (idx "lpRunHost")),
    ("lpRunHost", fun idx => lpRunHost (idx "lpRunSpheresFetch") (idx "lpRunHostPtrs")
      (idx "lpPeelHost")),
    ("lpRunHostPtrs", fun _ => lpRunHostPtrs),
    ("lpPeelHost", fun idx => lpPeelHost (idx "lcPeelCycle") (idx "lp.mapSliceOff")
      (idx "lpEmitHostRend")),
    ("lpEmitHostRend", fun idx => lpEmitHostRend (idx "lp.emitMap") (idx "lpEmitHostOutCells")
      (idx "lp.emitHoleCell")),
    ("lpEmitHostOutCells", fun idx => lpEmitHostOutCells (idx "lp.emitCell")),
    ("lpRunSpheresBandAt", fun idx => lpRunSpheresBandAt (idx "lpRunSpheresBand")),
    ("lpRunSpheresBand", fun idx => lpRunSpheresBand (idx "lpRunSpheresOut")
      (idx "lpRunSpheresMarks") (idx "lpRunSpheresCuts") (idx "bandSel")),
    ("lpRunSpheresOut", fun idx => lpRunSpheresOut (idx "lpRunSpheresCylPart")
      (idx "lp.unpackEdges") (idx "bl.markSlice") (idx "bandOutMasks")),
    ("lpRunSpheresCylPart", fun idx => lpRunSpheresCylPart (idx "bl.copyOff")),
    ("lpRunSpheresMarks", fun idx => lpRunSpheresMarks (idx "bl.markSlice") (idx "lp.nodeMask")),
    ("lpRunSpheresCuts", fun idx => lpRunSpheresCuts (idx "lpRunSpheresCutStep")),
    ("lpRunSpheresCutStep", fun idx => lpRunSpheresCutStep (idx "bandCut") (idx "bandJoin")),
    ("lpRunSpheresDescAt", fun idx => lpRunSpheresDescAt (idx "lpRunSpheresSphDesc")
      (idx "lpRunSpheresDescTail")),
    ("lpRunSpheresSphDesc", fun _ => lpRunSpheresSphDesc),
    ("lpRunSpheresDescTail", fun _ => lpRunSpheresDescTail),
    ("lp.nodeMask", fun _ => lcNodeMask),
    ("lp.flagLabels", fun _ => lcFlagLabels),
    ("lp.mapSliceOff", fun _ => lcMapSliceOff),
    ("lp.copyCsrItem", fun idx => lcCopyCsrItem (idx "bl.copyOff")),
    ("lp.emitCell", fun idx => lcEmitCell (idx "bl.copyOff")),
    ("lp.emitHoleCell", fun idx => lcEmitHoleCell (idx "bl.copyOff")),
    ("lp.unpackEdges", fun _ => lcRunUnpackGraphEdges),
    ("lp.emitMap", fun _ => bandEmitEncodedMap)]⟩

end

public theorem lpRunSpheresHostMod_names_nodup : lpRunSpheresHostMod.names.Nodup := by decide

public theorem lpRunSpheresHostMod_noRand : lpRunSpheresHostMod.NoRand :=
  Module.noRand_of_check fun _ => rfl

/-- The procedures of the library modules that stage (e) calls, each meeting its spec at its
name under `idx`: the copy and the marks of a slice, the side masks, the opening, the out masks,
the cut, the join and the selector of `bandLayersMod`, and the peel of a map along a cycle of
`lcGlueChordsMod`. -/
@[expose] public def LpRunSpheresHostBase (w : ℕ) (p : Program) (idx : String → ℕ) : Prop :=
  Meets w p (idx "bl.copyOff") ((layerCopyOffSpec w).withCost fun x _ => 45 * x.2.2.1 + 20) ∧
  Meets w p (idx "bl.markSlice") ((layerMarkSliceSpec w).withCost fun x _ =>
    55 * x.2.2.1 + 30) ∧
  Meets w p (idx "bandSideMasks") ((layerSideMasksSpec w).withCost fun x _ =>
    layerSideMasksCost x) ∧
  Meets w p (idx "bandOpening") ((layerBuildOpeningSpec w).withCost fun x _ =>
    55 * (x.2.2.1.length + x.2.2.2.length) + 70) ∧
  Meets w p (idx "bandOutMasks") ((layerOutMasksSpec w).withCost fun x _ =>
    110 * x.G.n + 130 * x.G.m + 60) ∧
  Meets w p (idx "bandCut") ((layerFindCutSpec w).withCost fun x _ =>
    80 * x.1.verts.length + 50) ∧
  Meets w p (idx "bandJoin") ((layerFindJoinSpec w).withCost fun x _ => 80 * x.2.1 + 50) ∧
  Meets w p (idx "bandSel") ((layerSliceSelSpec w).withCost fun x _ => 50 * x.2 + 40) ∧
  Meets w p (idx "lcPeelCycle") ((lcPeelCycleSpec w).withCost fun s _ =>
    lcPeelCycleCost s.M.F s.C.length)

/-- The library procedures that stage (e) calls meet their specs when `bandLayersMod`,
`lcGlueChordsMod` and `bandCropMod` are placed with `idx`. -/
public theorem lpRunSpheresHostBase_of_placed {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw2 : 2 < 2 ^ w) (hBL : bandLayersMod.Placed p idx) (hGC : lcGlueChordsMod.Placed p idx)
    (hBC : bandCropMod.Placed p idx) : LpRunSpheresHostBase w p idx :=
  ⟨layerCopyOff_meets (hBL.get (n := "bl.copyOff") (by simp [bandLayersMod]; rfl)),
    layerMarkSlice_meets (hBL.get (n := "bl.markSlice") (by simp [bandLayersMod]; rfl)),
    bandLayersMod_sideMasks_meets hw2 hBL, bandLayersMod_opening_meets hBL,
    bandLayersMod_outMasks_meets hBL, bandLayersMod_cut_meets hBL, bandLayersMod_join_meets hBL,
    bandLayersMod_sel_meets hBL, lcGlueChordsMod_peelCycle_meets hw2 hGC hBC⟩

/-- The library procedures that stage (e) calls meet their specs under `idx` when they do
under `idxBase` and the two index functions agree on their nine names. -/
public theorem lpRunSpheresHostBase_congr {w : ℕ} {p : Program} {idx idxBase : String → ℕ}
    (hag : ∀ s, s ∉ lpRunSpheresHostMod.names → s ≠ "lpRunSpheresHostMain" →
      idx s = idxBase s)
    (hB : LpRunSpheresHostBase w p idxBase) : LpRunSpheresHostBase w p idx := by
  unfold LpRunSpheresHostBase
  rw [hag "bl.copyOff" (by decide) (by decide), hag "bl.markSlice" (by decide) (by decide),
    hag "bandSideMasks" (by decide) (by decide), hag "bandOpening" (by decide) (by decide),
    hag "bandOutMasks" (by decide) (by decide), hag "bandCut" (by decide) (by decide),
    hag "bandJoin" (by decide) (by decide), hag "bandSel" (by decide) (by decide),
    hag "lcPeelCycle" (by decide) (by decide)]
  exact hB

/-- The copy of a slice and the map of a slice of the module. -/
theorem lpRunSpheresHostMod_fetch {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : lpRunSpheresHostMod.Placed p idx) (hB : LpRunSpheresHostBase w p idx) :
    Meets w p (idx "lpRunSpheresFetch") ((lpRunSpheresFetchSpec w).withCost fun x _ =>
      lpRunSpheresFetchCost (x.1.getD x.2 []).length) :=
  lpRunSpheresFetch_meets (hpl.get (n := "lpRunSpheresFetch") (by simp [lpRunSpheresHostMod]; rfl))
    hB.1

/-- The peel of one opening sphere (`lpPeelSphere`) in the module. -/
theorem lpRunSpheresHostMod_peelSphere {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : lpRunSpheresHostMod.Placed p idx) (hB : LpRunSpheresHostBase w p idx) :
    Meets w p (idx "lpPeelSphere") ((lpPeelSphereSpec w).withCost fun x _ =>
      lpPeelSphereCost x) := by
  have hcp := hB.1
  have hmp := lcMapSliceOff_meets (w := w)
    (hpl.get (n := "lp.mapSliceOff") (by simp [lpRunSpheresHostMod]; rfl))
  have hcc := lcCopyCsrItem_meets
    (hpl.get (n := "lp.copyCsrItem") (by simp [lpRunSpheresHostMod]; rfl)) hcp
  have harr := lpFilterSphereArrays_meets
    (hpl.get (n := "lpFilterSphereArrays") (by simp [lpRunSpheresHostMod]; rfl)) hcc
  have hrm := lpRemapChordRow_meets
    (hpl.get (n := "lpRemapChordRow") (by simp [lpRunSpheresHostMod]; rfl)) hcp hmp
  have hch := lpFilterSphereChTab_meets
    (hpl.get (n := "lpFilterSphereChTab") (by simp [lpRunSpheresHostMod]; rfl)) hrm
  have hfi := lpFilterSphereCells_meets
    (hpl.get (n := "lpFilterSphereCells") (by simp [lpRunSpheresHostMod]; rfl)) harr hch
  have hfl := lcFlagLabels_meets (w := w)
    (hpl.get (n := "lp.flagLabels") (by simp [lpRunSpheresHostMod]; rfl))
  have hmt := lpMapSphereTraces_meets
    (hpl.get (n := "lpMapSphereTraces") (by simp [lpRunSpheresHostMod]; rfl)) hmp hfl
  exact lpPeelSphere_meets (hpl.get (n := "lpPeelSphere") (by simp [lpRunSpheresHostMod]; rfl))
    hB.2.2.2.2.2.2.2.2 hfi hmt

/-- One opening sphere (`lpRunSpheresSphAt`) in the module. -/
theorem lpRunSpheresHostMod_sphAt {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : lpRunSpheresHostMod.Placed p idx) (hB : LpRunSpheresHostBase w p idx) :
    Meets w p (idx "lpRunSpheresSphAt") ((lpRunSpheresSphAtSpec w).withCost fun x _ =>
      lpRunSpheresSphAtCost x.1.S x.1.I.n) := by
  have hcp := hB.1
  have hfe := lpRunSpheresHostMod_fetch hpl hB
  have hpt := lpRunSpheresPtrs_meets (w := w)
    (hpl.get (n := "lpRunSpheresPtrs") (by simp [lpRunSpheresHostMod]; rfl))
  have hpe := lpRunSpheresPeel_meets
    (hpl.get (n := "lpRunSpheresPeel") (by simp [lpRunSpheresHostMod]; rfl)) hpt
    (lpRunSpheresHostMod_peelSphere hpl hB)
  have hen := lpRunSpheresEnc_meets
    (hpl.get (n := "lpRunSpheresEnc") (by simp [lpRunSpheresHostMod]; rfl)) hcp
  have hco := lpRunSpheresCopy_meets
    (hpl.get (n := "lpRunSpheresCopy") (by simp [lpRunSpheresHostMod]; rfl)) hen hcp
  have hlv := lpRunSpheresLevel_meets
    (hpl.get (n := "lpRunSpheresLevel") (by simp [lpRunSpheresHostMod]; rfl)) hfe hB.2.2.1
  have hma := lpRunSpheresMasks_meets
    (hpl.get (n := "lpRunSpheresMasks") (by simp [lpRunSpheresHostMod]; rfl)) hlv
  have hsp := lpRunSpheresSph_meets
    (hpl.get (n := "lpRunSpheresSph") (by simp [lpRunSpheresHostMod]; rfl))
    hB.2.2.2.1 hfe hpe hco hma
  exact lpRunSpheresSphAt_meets
    (hpl.get (n := "lpRunSpheresSphAt") (by simp [lpRunSpheresHostMod]; rfl)) hsp

/-- The host peel (`lpRunHostAt`) in the module. -/
theorem lpRunSpheresHostMod_hostAt {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : lpRunSpheresHostMod.Placed p idx) (hB : LpRunSpheresHostBase w p idx) :
    Meets w p (idx "lpRunHostAt") ((lpRunHostAtSpec w).withCost fun x _ =>
      lpRunHostAtCost x.1) := by
  have hcp := hB.1
  have hmp := lcMapSliceOff_meets (w := w)
    (hpl.get (n := "lp.mapSliceOff") (by simp [lpRunSpheresHostMod]; rfl))
  have hec := lcEmitCell_meets
    (hpl.get (n := "lp.emitCell") (by simp [lpRunSpheresHostMod]; rfl)) hcp
  have heh := lcEmitHoleCell_meets
    (hpl.get (n := "lp.emitHoleCell") (by simp [lpRunSpheresHostMod]; rfl)) hcp
  have hoc := lpEmitHostOutCells_meets
    (hpl.get (n := "lpEmitHostOutCells") (by simp [lpRunSpheresHostMod]; rfl)) hec
  have hem := bandEmitEncodedMap_meets (w := w)
    (hpl.get (n := "lp.emitMap") (by simp [lpRunSpheresHostMod]; rfl))
  have her := lpEmitHostRend_meets
    (hpl.get (n := "lpEmitHostRend") (by simp [lpRunSpheresHostMod]; rfl)) hem hoc heh
  have hph := lpPeelHost_meets
    (hpl.get (n := "lpPeelHost") (by simp [lpRunSpheresHostMod]; rfl))
    hB.2.2.2.2.2.2.2.2 hmp her
  have hpt := lpRunHostPtrs_meets (w := w)
    (hpl.get (n := "lpRunHostPtrs") (by simp [lpRunSpheresHostMod]; rfl))
  have hho := lpRunHost_meets (hpl.get (n := "lpRunHost") (by simp [lpRunSpheresHostMod]; rfl))
    (lpRunSpheresHostMod_fetch hpl hB) hpt hph
  exact lpRunHostAt_meets (hpl.get (n := "lpRunHostAt") (by simp [lpRunSpheresHostMod]; rfl)) hho

/-- The band outputs (`lpRunSpheresBandAt`) in the module. -/
theorem lpRunSpheresHostMod_bandAt {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : lpRunSpheresHostMod.Placed p idx) (hB : LpRunSpheresHostBase w p idx) :
    Meets w p (idx "lpRunSpheresBandAt") ((lpRunSpheresBandAtSpec w).withCost fun x _ =>
      lpRunSpheresBandAtCost x.1) := by
  obtain ⟨hcp, hms, -, -, hom, hct, hjn, hsl, -⟩ := hB
  have hcy := lpRunSpheresCylPart_meets
    (hpl.get (n := "lpRunSpheresCylPart") (by simp [lpRunSpheresHostMod]; rfl)) hcp
  have hun := lcRunUnpackGraphEdges_meets (w := w)
    (hpl.get (n := "lp.unpackEdges") (by simp [lpRunSpheresHostMod]; rfl))
  have hou := lpRunSpheresOut_meets
    (hpl.get (n := "lpRunSpheresOut") (by simp [lpRunSpheresHostMod]; rfl)) hcy hun hms hom
  have hnm := lcNodeMask_meets (w := w)
    (hpl.get (n := "lp.nodeMask") (by simp [lpRunSpheresHostMod]; rfl))
  have hmk := lpRunSpheresMarks_meets
    (hpl.get (n := "lpRunSpheresMarks") (by simp [lpRunSpheresHostMod]; rfl)) hms hnm
  have hst := lpRunSpheresCutStep_meets
    (hpl.get (n := "lpRunSpheresCutStep") (by simp [lpRunSpheresHostMod]; rfl)) hct hjn
  have hcu := lpRunSpheresCuts_meets
    (hpl.get (n := "lpRunSpheresCuts") (by simp [lpRunSpheresHostMod]; rfl)) hst
  have hba := lpRunSpheresBand_meets
    (hpl.get (n := "lpRunSpheresBand") (by simp [lpRunSpheresHostMod]; rfl)) hou hmk hcu hsl
  exact lpRunSpheresBandAt_meets
    (hpl.get (n := "lpRunSpheresBandAt") (by simp [lpRunSpheresHostMod]; rfl)) hba

/-- The procedure `"lpRunSpheresHost"` of the module meets the spec of stage (e) in every
placement of the module, when the library procedures that it calls meet their specs. -/
public theorem lpRunSpheresHostMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : lpRunSpheresHostMod.Placed p idx) (hB : LpRunSpheresHostBase w p idx) :
    Meets w p (idx "lpRunSpheresHost") ((lpRunSpheresHostSpec w).withCost fun x _ =>
      lpRunSpheresHostCost x.1 x.2.1) := by
  have hca := lpRunSpheresCap_meets (w := w)
    (hpl.get (n := "lpRunSpheresCap") (by simp [lpRunSpheresHostMod]; rfl))
  have hsd := lpRunSpheresSphDesc_meets (w := w)
    (hpl.get (n := "lpRunSpheresSphDesc") (by simp [lpRunSpheresHostMod]; rfl))
  have htl := lpRunSpheresDescTail_meets (w := w)
    (hpl.get (n := "lpRunSpheresDescTail") (by simp [lpRunSpheresHostMod]; rfl))
  have hda := lpRunSpheresDescAt_meets
    (hpl.get (n := "lpRunSpheresDescAt") (by simp [lpRunSpheresHostMod]; rfl)) hsd htl
  exact lpRunSpheresHost_meets
    (hpl.get (n := "lpRunSpheresHost") (by simp [lpRunSpheresHostMod]; rfl)) hca
    (lpRunSpheresHostMod_sphAt hpl hB) (lpRunSpheresHostMod_hostAt hpl hB)
    (lpRunSpheresHostMod_bandAt hpl hB) hda

/-- The entry of the module meets the form of stage (e) that the run calls, for any budget `C_sh`
that holds the words and the time of stage (e), given the pure hypothesis of
`lpRunSpheresHostMain_meets_of`. The module is placed with `idx`, the library modules that it
calls are placed with `idxBase`, and the two index functions agree outside the names of the
module. This is the form of the stage (e) hypothesis of `bandPlanarPictureMod_closed`
(`Lemma107PlanarContractClose.lean`), when `bandLayersMod`, `lcGlueChordsMod` and `bandCropMod`
are placed with `idxBase`. -/
public theorem lpRunSpheresHostMod_main_meets_of {w : ℕ} {p : Program}
    {idx idxBase : String → ℕ} {C_sh : ℕ × ℕ → ℕ} {C_strip : ℕ → ℕ}
    (hfacts : ∀ (I : Lemma107PlanarInput) (st : PlanarStripOut) (surfCh : List ℕ),
      LpRunSpheresRunPre C_strip I st surfCh →
        LpRunSpheresFacts I st surfCh ∧ lpRunSpheresSpace I st ≤ planarPictureCost C_sh I ∧
          lpRunSpheresHostCost I st + 500 ≤ planarPictureCost C_sh I)
    (hpl : lpRunSpheresHostMod.Placed p idx)
    (hBL : bandLayersMod.Placed p idxBase) (hGC : lcGlueChordsMod.Placed p idxBase)
    (hBC : bandCropMod.Placed p idxBase)
    (hag : ∀ s, s ∉ lpRunSpheresHostMod.names → s ≠ "lpRunSpheresHostMain" →
      idx s = idxBase s) :
    Meets w p (idx "lpRunSpheresHostMain") ((lpRunMainSpheresHostSpec w C_sh C_strip).withCost
      fun x _ => planarPictureCost C_sh x.1) :=
  lpRunSpheresHostMain_meets_of hfacts
    (hpl.get (n := "lpRunSpheresHostMain") (by simp [lpRunSpheresHostMod]; rfl))
    (fun hw2 => lpRunSpheresHostMod_meets hpl
      (lpRunSpheresHostBase_congr hag (lpRunSpheresHostBase_of_placed hw2 hBL hGC hBC)))

/-- The entry of the module meets the form of stage (e) that the run calls with the budget
`lpRunSpheresC C_strip`, given the seven facts of `BandAlgoPlanarRunSpheresFacts.lean`, in
the placements of `lpRunSpheresHostMod_main_meets_of`. -/
public theorem lpRunSpheresHostMod_main_meets {w : ℕ} {p : Program}
    {idx idxBase : String → ℕ} {C_strip : ℕ → ℕ}
    (hO : LpRunSpheresOuterFact C_strip) (hS : LpRunSpheresSphFact C_strip)
    (hH : LpRunSpheresHostFact C_strip) (hB : LpRunSpheresBandFact C_strip)
    (hE : LpRunSpheresEndsFact C_strip) (hC : LpRunSpheresChordFact C_strip)
    (hZ : LpRunSpheresSizeFact C_strip)
    (hpl : lpRunSpheresHostMod.Placed p idx)
    (hBL : bandLayersMod.Placed p idxBase) (hGC : lcGlueChordsMod.Placed p idxBase)
    (hBC : bandCropMod.Placed p idxBase)
    (hag : ∀ s, s ∉ lpRunSpheresHostMod.names → s ≠ "lpRunSpheresHostMain" →
      idx s = idxBase s) :
    Meets w p (idx "lpRunSpheresHostMain")
      ((lpRunMainSpheresHostSpec w (lpRunSpheresC C_strip) C_strip).withCost
        fun x _ => planarPictureCost (lpRunSpheresC C_strip) x.1) :=
  lpRunSpheresHostMod_main_meets_of (fun I st surfCh h =>
    ⟨(lpRunSpheresFacts_of_parts hO hS hH hB hE hC h).1, hZ I st surfCh h⟩) hpl hBL hGC hBC hag

end MinorDecomp
