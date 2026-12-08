/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunMain
public import MinorDecomp.Nest.BandAlgoLetterCrossModCrop
public import MinorDecomp.Nest.BandAlgoLetterCrossModStrip
public import MinorDecomp.Nest.BandAlgoLetterCrossModRect
public import MinorDecomp.Nest.BandAlgoLetterCrossModRefine
public import MinorDecomp.Nest.BandAlgoLetterCrossModGlueChords
public import MinorDecomp.Nest.BandAlgoLetterCrossModGlueHost
public import MinorDecomp.Nest.BandAlgoLetterCrossModGlueStripRect
public import MinorDecomp.Nest.BandAlgoLetterChildEntryCross
import MinorDecomp.Wram.FastNames
public import MinorDecomp.Nest.BandAlgoPasteMain
public import MinorDecomp.Nest.BandAlgoLetterBuildMain
import MinorDecomp.Nest.BandAlgoLetterChildEntryMeets
import MinorDecomp.Nest.BandAlgoLetterCrossCert
import MinorDecomp.Nest.BandAlgoLetterCrossRunOutFootprint
import MinorDecomp.Wall.StripCutsCrosscapContract
import MinorDecomp.Society.DiskAlgo
import MinorDecomp.Lean.TubrAlgoLeanContract
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.LinkAuto
import MinorDecomp.Wram.FastArithHook

/-!
# Top-Level Crosscap Letter Module (`bandLetterCrossMod`)

Assembles the deterministic linkable `WordRAM.Module String` `bandLetterCrossMod` for the crosscap
case of Lemma 10.7 (`lem:band-step`, Section 10 of the paper):

- the top-level run (`lcRunMainMod`: `"bandLetterCrossRun"`, `"lcRunMainStageAB"`,
  `"lcRunMainStageBC"`);
- the finished stage sub-modules (`lcRunCropMod`, `lcRunStripMod`, `lcRunRectMod`,
  `lcRunRefineMod`);
- the crosscap glue sub-modules (`lcGlueBaseMod`, `lcGlueChordsMod`, `lcGlueHostMod`);
- the child cylinder entry sub-module (`lcChildCylMod`: `"letterChildCylMapW"`,
  `"letterChildCylSphW"`, `"letterChildCylPack"`, `"letterChildCyl"`, `"letterChildCylCross"`);
- the library modules (`bandCropMod`, `bandLayersMod`, `bandRectMod`, `bandPasteMod`,
  `bandLetterBuildMod`, `WordRAM.Std.arrayMod`);
- the Lemma 10.6 crosscap strip module from `Wall.stripCutsCrosscapContract_of_diskContract`
  applied to `diskContract_of_leanContract leanContract`, prefixed with `"sc:"`.

Proves `bandLetterCrossMod_names_nodup`, `bandLetterCrossMod_noRand`,
`bandLetterCrossMod_entry_mem`, `bandLetterCrossMod_childCyl_meets`, and
`bandLetterCrossMod_meets_of_callees`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. Sub-Modules and Top-Level Module Definition -/

@[expose] public section

/-- Top-level driver sub-module of the crosscap Lemma 10.7 program: `lcRunMainStageAB`,
`lcRunMainStageBC`, and `bandLetterCrossRun`. -/
def lcRunMainMod : Module String :=
  ⟨[("lcRunMainStageAB", fun idx => lcRunMainStageAB (idx "lcRunCrop") (idx "lcRunStrip")),
    ("lcRunMainStageBC", fun idx => lcRunMainStageBC (idx "lcRunRect") (idx "lcRunRefine")),
    ("bandLetterCrossRun", fun idx => bandLetterCrossRun
      (idx "lcRunMainStageAB") (idx "lcRunMainStageBC")
      (idx "lcRunSphere") (idx "lcRunHost") (idx "lcRunOut"))]⟩

/-- Child cylinder entry sub-module for the crosscap Lemma 10.7 program: `letterChildCylMapW`,
`letterChildCylSphW`, `letterChildCylPack`, `letterChildCyl`, and `letterChildCylCross`. -/
def lcChildCylMod : Module String :=
  ⟨[("letterChildCylMapW", fun idx => letterChildCylMapW (idx "copy")),
    ("letterChildCylSphW", fun idx => letterChildCylSphW
      (idx "letterChildCylMapW") (idx "lpPackSphereWords")),
    ("letterChildCylPack", fun idx => letterChildCylPack
      (idx "letterChildCylSphW") (idx "fill")),
    ("letterChildCyl", fun idx => letterChildCyl
      (idx "letterChildCylPack") (idx "l107ChildCylCore")),
    ("letterChildCylCross", fun idx => letterChildCylCross (idx "letterChildCyl"))]⟩

/-- Fixed sub-modules linked into `bandLetterCrossMod` before the prefixed Lemma 10.6 strip
module. -/
def lcFixedMods (stripEntry : String) : List (Module String) :=
  [lcRunMainMod,
   lcRunCropMod,
   lcRunStripMod stripEntry,
   lcRunRectMod,
   lcRunRefineMod,
   lcChildCylMod,
   lcGlueBaseMod,
   lcGlueChordsMod,
   lcGlueHostMod,
   arrayMod,
   lcGlueStripRectMod,
   bandStripRectMod,
   bandCropMod,
   bandLayersMod,
   bandPasteMod,
   bandRectMod,
   bandLetterBuildMod]

end

private theorem lcStripContract : Wall.StripCutsCrosscapContract :=
  Wall.stripCutsCrosscapContract_of_diskContract (diskContract_of_leanContract leanContract)

private noncomputable def lcStripFactor : ℕ → ℕ :=
  Classical.choose lcStripContract

/-- Lemma 10.6 crosscap strip module extracted from `Wall.stripCutsCrosscapContract_of_diskContract`
and `diskContract_of_leanContract leanContract`. -/
public noncomputable def lcStripMod : Module String :=
  Classical.choose (Classical.choose_spec lcStripContract)

/-- Entry procedure name of `lcStripMod`. -/
public noncomputable def lcStripEntry : String :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec lcStripContract))

private theorem lcStripSpec :
    Computable lcStripFactor ∧ lcStripMod.NoRand ∧ lcStripMod.names.Nodup ∧
    lcStripEntry ∈ lcStripMod.names ∧
    ∀ (w : ℕ) (prog : Program) (idx : String → ℕ), lcStripMod.Placed prog idx →
      Meets w prog (idx lcStripEntry) (Wall.stripCutsCrosscapSpec w lcStripFactor) :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec lcStripContract))

@[expose] public section

/-- **Top-level deterministic Word-RAM module for the crosscap case of Lemma 10.7**, linking the
crosscap run, finished Stages (a)–(c) and 2a, the crosscap glue sub-modules, the child cylinder
entry, the shared library modules (`bandCropMod`, `bandLayersMod`, `bandRectMod`, `bandPasteMod`,
`bandLetterBuildMod`, `arrayMod`), and the Lemma 10.6 crosscap strip module under prefix `"sc:"`. -/
noncomputable def bandLetterCrossMod : Module String :=
  ⟨linkProcs (lcFixedMods ("sc:" ++ lcStripEntry) ++ [renameModule ("sc:" ++ ·) lcStripMod])⟩

end

/-! ## 2. Name Distinctness, Determinism, and Placement -/

private def lcRunMainModNames : List String :=
  ["lcRunMainStageAB", "lcRunMainStageBC", "bandLetterCrossRun"]

private def lcChildCylModNames : List String :=
  ["letterChildCylMapW", "letterChildCylSphW", "letterChildCylPack", "letterChildCyl",
   "letterChildCylCross"]

private def lcFixedNamesG1 : List String :=
  lcRunMainModNames ++ lcRunCropModNames ++ lcRunStripModNames ++
    lcRunRectModNames ++ lcRunRefineModNames ++ lcChildCylModNames

private def lcFixedNamesG2 : List String :=
  lcGlueBaseModNames

private def lcFixedNamesG3 : List String :=
  lcGlueChordsModNames

private def lcFixedNamesG4 : List String :=
  lcGlueHostModNames ++ arrayMod.names

private def lcFixedNamesG7 : List String :=
  lcGlueStripRectModNames ++ bandStripRectMod.names

private def lcFixedNamesG5 : List String :=
  bandCropMod.names ++ bandLayersMod.names ++ bandPasteMod.names

private def lcFixedNamesG6 : List String :=
  bandRectMod.names ++ bandLetterBuildMod.names

private def lcFixedNameGroups : List (List String) :=
  [lcFixedNamesG1, lcFixedNamesG2, lcFixedNamesG3, lcFixedNamesG4, lcFixedNamesG7,
   lcFixedNamesG5, lcFixedNamesG6]

private theorem lcFixedNames_eq (s : String) :
    (linkProcs (lcFixedMods s)).map Prod.fst = lcFixedNameGroups.flatten := by
  simp only [lcFixedMods, lcFixedNameGroups, lcFixedNamesG1, lcFixedNamesG2, lcFixedNamesG3,
    lcFixedNamesG4, lcFixedNamesG7, lcFixedNamesG5, lcFixedNamesG6, linkProcs,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append,
    List.flatten_cons, List.flatten_nil, List.append_assoc]
  rfl

private theorem lc_nodup_flatten {gs : List (List String)}
    (h1 : ∀ g ∈ gs, g.Nodup)
    (h2 : gs.Pairwise fun g₁ g₂ => ∀ x ∈ g₁, ∀ y ∈ g₂, x ≠ y) :
    gs.flatten.Nodup := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    simp only [List.flatten_cons, List.nodup_append]
    simp only [List.pairwise_cons] at h2
    refine ⟨h1 g List.mem_cons_self, ih (fun g' hg' => h1 g' (List.mem_cons_of_mem _ hg')) h2.2, ?_⟩
    intro x hx y hy
    obtain ⟨g', hg', hy'⟩ := List.mem_flatten.mp hy
    exact h2.1 g' hg' x hx y hy'

private theorem lcFixed_no_sc_prefix :
    ∀ g ∈ lcFixedNameGroups, ∀ x ∈ g, x.toList.take 3 ≠ "sc:".toList := by
  have hall : ∀ x ∈ lcFixedNameGroups.flatten, x.toList.take 3 ≠ "sc:".toList := by
    fast_names_no_prefix
  intro g hg x hx
  exact hall x (List.mem_flatten.mpr ⟨g, hg, hx⟩)

private theorem lcFixed_nodup : lcFixedNameGroups.flatten.Nodup := by
  fast_names_nodup

private theorem lc_prefix_injective (pfx : String) : Function.Injective (pfx ++ ·) := by
  intro x y h
  have hl := congrArg String.toList h
  rw [String.toList_append, String.toList_append] at hl
  exact String.toList_inj.mp (List.append_cancel_left hl)

private theorem bandLetterCrossMod_names :
    bandLetterCrossMod.names =
      lcFixedNameGroups.flatten ++ (renameModule ("sc:" ++ ·) lcStripMod).names := by
  simp only [bandLetterCrossMod, Module.names, linkProcs, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.map_append]
  rw [← lcFixedNames_eq ("sc:" ++ lcStripEntry)]
  rfl

public theorem bandLetterCrossMod_names_nodup : bandLetterCrossMod.names.Nodup := by
  rw [bandLetterCrossMod_names, List.nodup_append]
  refine ⟨lcFixed_nodup,
    renameModule_names_nodup (lc_prefix_injective "sc:") lcStripSpec.2.2.1, ?_⟩
  intro x hx y hy hxy
  obtain ⟨g, hg, hxg⟩ := List.mem_flatten.mp hx
  rw [renameModule_names, List.mem_map] at hy
  obtain ⟨s, -, rfl⟩ := hy
  have htake : ("sc:" ++ s).toList.take 3 = "sc:".toList := by
    rw [String.toList_append]
    exact List.take_left' (by decide)
  exact lcFixed_no_sc_prefix g hg x hxg (hxy.symm ▸ htake)

public theorem bandLetterCrossMod_entry_mem :
    "bandLetterCrossRun" ∈ bandLetterCrossMod.names := by
  rw [bandLetterCrossMod_names]
  exact List.mem_append_left _ (List.mem_flatten.mpr
    ⟨lcFixedNamesG1, by simp [lcFixedNameGroups], by decide⟩)

private theorem lcRunMainMod_noRand : lcRunMainMod.NoRand :=
  Module.noRand_of_check fun _ => rfl

private theorem lcChildCylMod_noRand : lcChildCylMod.NoRand :=
  Module.noRand_of_check fun _ => rfl

private theorem arrayMod_noRand' : arrayMod.NoRand :=
  Module.noRand_of_check fun _ => rfl

public theorem bandLetterCrossMod_noRand : bandLetterCrossMod.NoRand := by
  intro q hq idx
  simp only [bandLetterCrossMod, lcFixedMods, linkProcs, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.mem_append] at hq
  rcases hq with (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) | h
  · exact lcRunMainMod_noRand q h idx
  · exact lcRunCropMod_noRand q h idx
  · exact lcRunStripMod_noRand _ q h idx
  · exact lcRunRectMod_noRand q h idx
  · exact lcRunRefineMod_noRand q h idx
  · exact lcChildCylMod_noRand q h idx
  · exact lcGlueBaseMod_noRand q h idx
  · exact lcGlueChordsMod_noRand q h idx
  · exact lcGlueHostMod_noRand q h idx
  · exact arrayMod_noRand' q h idx
  · exact lcGlueStripRectMod_noRand q h idx
  · exact bandStripRectMod_noRand q h idx
  · exact bandCropMod_noRand q h idx
  · exact bandLayersMod_noRand q h idx
  · exact bandPasteMod_noRand q h idx
  · exact bandRectMod_noRand q h idx
  · exact bandLetterBuildMod_noRand q h idx
  · exact renameModule_noRand _ lcStripSpec.2.1 q h idx

/-- Any sub-module linked into `bandLetterCrossMod` is placed whenever `bandLetterCrossMod` is. -/
public theorem bandLetterCrossMod_sub_placed {p : Program} {idx : String → ℕ}
    (hpl : bandLetterCrossMod.Placed p idx) {m : Module String}
    (hm : m ∈ lcFixedMods ("sc:" ++ lcStripEntry) ++ [renameModule ("sc:" ++ ·) lcStripMod]) :
    m.Placed p idx :=
  fun n b hq => hpl n b (List.mem_flatMap.mpr ⟨m, hm, hq⟩)

/-! ## 3. Verification of `letterChildCylCross` and `bandLetterCrossRun` -/

/-- **Verification of `"letterChildCylCross"` in `bandLetterCrossMod`:** given `"l107ChildCylCore"`
meeting `l107ChildCylCoreSpec w`, `"letterChildCylCross"` meets `lcRunChildCylSpec w` in linear
time `letterChildCylCrossCost`. -/
public theorem bandLetterCrossMod_childCyl_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : bandLetterCrossMod.Placed p idx)
    (hCore : Meets w p (idx "l107ChildCylCore") (l107ChildCylCoreSpec w)) :
    Meets w p (idx "letterChildCylCross")
      ((lcRunChildCylSpec w).withCost fun x _ => letterChildCylCrossCost x) := by
  have hCC := bandLetterCrossMod_sub_placed hpl (m := lcChildCylMod) (by mem_step)
  have hGB := bandLetterCrossMod_sub_placed hpl (m := lcGlueBaseMod) (by mem_step)
  have hBL := bandLetterCrossMod_sub_placed hpl (m := bandLayersMod) (by mem_step)
  have hArr := bandLetterCrossMod_sub_placed hpl (m := arrayMod) (by mem_step)
  have hCopy := copy_meets (w := w) (get_proc hArr "copy")
  have hFill := fill_meets (w := w) (get_proc hArr "fill")
  have hMapW := letterChildCylMapW_meets
    (get_proc hCC "letterChildCylMapW") hCopy
  have hSphW := letterChildCylSphW_meets
    (get_proc hCC "letterChildCylSphW")
    hMapW (lcGlueBaseMod_packSphereWords_meets hGB hBL)
  have hPack := letterChildCylPack_meets
    (get_proc hCC "letterChildCylPack") hSphW hFill
  have hChild := letterChildCyl_meets
    (get_proc hCC "letterChildCyl") hPack hCore
  exact letterChildCylCross_meets
    (get_proc hCC "letterChildCylCross") hChild

private theorem bandLetterCrossRunC_computable
    {C_strip : ℕ → ℕ}
    (hCstrip : Computable C_strip) :
    Computable (bandLetterCrossRunC C_strip) := by
  unfold bandLetterCrossRunC
  have hCsph := lcRunSphereCapC_computable hCstrip
  have hChost := lcRunHostCapC_computable hCstrip
  have h1 : Computable fun pn : ℕ × ℕ => 43000000 * C_strip pn.1 :=
    Primrec.nat_mul.to_comp.comp (Computable.const 43000000) (hCstrip.comp Computable.fst)
  have h2 : Computable fun pn : ℕ × ℕ => 43000000 * C_strip pn.1 + 260000000 :=
    Primrec.nat_add.to_comp.comp h1 (Computable.const 260000000)
  have h3 : Computable fun pn : ℕ × ℕ => 43000000 * C_strip pn.1 + 260000000 +
      lcRunSphereCapC C_strip pn :=
    Primrec.nat_add.to_comp.comp h2 hCsph
  have h4 : Computable fun pn : ℕ × ℕ =>
      43000000 * C_strip pn.1 + 260000000 + lcRunSphereCapC C_strip pn +
        lcRunHostCapC C_strip pn :=
    Primrec.nat_add.to_comp.comp h3 hChost
  exact Primrec.nat_add.to_comp.comp h4 (lcRunOutCapC_computable hCsph hChost)

/-- **Top-level verification of `bandLetterCrossMod` from the four external callees:** there is a
computable factor `cCross` (independent of `w`, `p`, `idx`) such that in every placement of
`bandLetterCrossMod`, if the entries of Stages (d), (e), (f) (`"lcRunSphere"`, `"lcRunHost"`,
`"lcRunOut"`) and `"l107ChildCylCore"` meet their specifications, then `"bandLetterCrossRun"` meets
`lemma107LetterSpec w wallBandStepD cCross .crosscap`. -/
public theorem bandLetterCrossMod_meets_of_callees :
    ∃ cCross : ℕ × ℕ → ℕ, Computable cCross ∧
      ∀ (w : ℕ) (p : Program) (idx : String → ℕ),
        bandLetterCrossMod.Placed p idx →
        Meets w p (idx "lcRunSphere") ((lcRunMainSphereSpec w).withCost fun x _ =>
          lcRunSphereCost x.1 x.2.1) →
        Meets w p (idx "lcRunHost") ((lcRunMainHostSpec w).withCost fun x _ =>
          lcRunHostCost x.1 x.2.1) →
        Meets w p (idx "lcRunOut") ((lcRunMainOutSpec w).withCost fun x _ =>
          lcRunOutCost x.1 x.2.1) →
        Meets w p (idx "l107ChildCylCore") (l107ChildCylCoreSpec w) →
        Meets w p (idx "bandLetterCrossRun")
          (lemma107LetterSpec w wallBandStepD cCross .crosscap) := by
  refine ⟨bandLetterCrossRunC lcStripFactor,
    bandLetterCrossRunC_computable lcStripSpec.1, ?_⟩
  intro w p idx hpl hSphere hHost hOut hCore
  have _hChildCyl := bandLetterCrossMod_childCyl_meets hpl hCore
  have hMain := bandLetterCrossMod_sub_placed hpl (m := lcRunMainMod) (by mem_step)
  have hCropM := bandLetterCrossMod_sub_placed hpl (m := lcRunCropMod) (by mem_step)
  have hStripM := bandLetterCrossMod_sub_placed hpl
    (m := lcRunStripMod ("sc:" ++ lcStripEntry)) (by mem_step)
  have hRectM := bandLetterCrossMod_sub_placed hpl (m := lcRunRectMod) (by mem_step)
  have hRefM := bandLetterCrossMod_sub_placed hpl (m := lcRunRefineMod) (by mem_step)
  have hGB := bandLetterCrossMod_sub_placed hpl (m := lcGlueBaseMod) (by mem_step)
  have hGC := bandLetterCrossMod_sub_placed hpl (m := lcGlueChordsMod) (by mem_step)
  have hGSR := bandLetterCrossMod_sub_placed hpl (m := lcGlueStripRectMod) (by mem_step)
  have hBSR := bandLetterCrossMod_sub_placed hpl (m := bandStripRectMod) (by mem_step)
  have hBC := bandLetterCrossMod_sub_placed hpl (m := bandCropMod) (by mem_step)
  have hBL := bandLetterCrossMod_sub_placed hpl (m := bandLayersMod) (by mem_step)
  have hBR := bandLetterCrossMod_sub_placed hpl (m := bandRectMod) (by mem_step)
  have hSC : lcStripMod.Placed p (idx ∘ ("sc:" ++ ·)) :=
    placed_of_renameModule (bandLetterCrossMod_sub_placed hpl
      (m := renameModule ("sc:" ++ ·) lcStripMod) (by mem_step))
  have hStripRect := lcGlueStripRectMod_bandStripRect_meets (w := w) hBSR hGSR hGB hGC hBC hBL hBR
  have hCrop := lcRunCropMod_meets (w := w) hCropM hBC hBL hBR
    (lcGlueBaseMod_write10_meets hGB)
    (lcGlueBaseMod_unpackMap_meets hGB)
    (lcGlueBaseMod_nodeMask_meets hGB)
    (lcGlueBaseMod_readCells_meets hGB hBL)
    (lcGlueBaseMod_portCodes_meets hGB)
    (lcGlueBaseMod_cylChordTab_meets hGB)
    (lcGlueBaseMod_edgeCellTab_meets hGB)
    (lcGlueBaseMod_selectShrunk_meets hGB)
    (lcGlueBaseMod_flagLabels_meets hGB)
    (lcGlueBaseMod_setSlice_meets hGB)
    (fun hw2 => lcGlueBaseMod_orientAlign_meets hw2 hGB hBC)
    (lcGlueBaseMod_innerVertMask_meets hGB hBL)
    (lcGlueBaseMod_packCropTx_meets hGB)
    (lcGlueBaseMod_filterOuterCells_meets hGB hBL)
  have hStrip := lcRunStripMod_meets hStripM (lcStripSpec.2.2.2.2 w p _ hSC)
  have hRect := lcRunRectMod_meets hRectM hBL hStripRect
  have hRefine := lcRunRefineMod_meets (w := w) hRefM hBL
    (lcGlueBaseMod_bandRefineMap_meets hGB hBL hBR)
  have hRun := bandLetterCrossRun_meets_stages
    (get_proc hMain "bandLetterCrossRun")
    (get_proc hMain "lcRunMainStageAB")
    (get_proc hMain "lcRunMainStageBC")
    hCrop hStrip hRect hRefine hSphere hHost hOut
  exact lemma107CrossRun_meets_letterSpec letterCrossDet_certifies hRun

end MinorDecomp
