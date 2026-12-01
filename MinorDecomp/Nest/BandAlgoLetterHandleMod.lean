/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunMain
public import MinorDecomp.Nest.BandAlgoLetterHandleModCrop
public import MinorDecomp.Nest.BandAlgoLetterHandleModStrip
public import MinorDecomp.Nest.BandAlgoLetterHandleModRect
public import MinorDecomp.Nest.BandAlgoLetterHandleModRefine
public import MinorDecomp.Nest.BandAlgoLetterHandleModGlue
public import MinorDecomp.Nest.BandAlgoLetterChildEntryHandle
public import MinorDecomp.Nest.BandAlgoPasteMain
public import MinorDecomp.Nest.BandAlgoLetterBuildMain
import MinorDecomp.Nest.BandAlgoLetterChildEntryMeets
import MinorDecomp.Nest.BandAlgoLetterHandleRunOutFootprint
import MinorDecomp.Nest.BandAlgoLetterHandleRunHostMainFacts
import MinorDecomp.Wall.StripCutsContract
import MinorDecomp.Society.DiskAlgo
import MinorDecomp.Lean.TubrAlgoLeanContract

/-!
# Top-Level Handle Letter Module (`bandLetterHandleMod`)

Assembles the deterministic linkable `WordRAM.Module String` `bandLetterHandleMod` for the handle
case of Lemma 10.7 (`lem:band-step`, Section 10 of the paper):

- the top-level run (`lhRunMainMod`: `"lhRunMainStageAB"`, `"lhRunMainStageB"`,
  `"lhRunMainStageC"`, `"bandLetterHandleRun"`);
- the finished stage sub-modules (`lhRunCropMod`, `lhRunStripMod`, `lhRunRectMod`,
  `lhRunRefineMod`);
- the shared crosscap glue sub-modules (`lcGlueBaseMod`, `lcGlueChordsMod`, `lcGlueHostMod`,
  `lcGlueStripRectMod`) together with the handle-specific glue sub-module (`lhGlueMod`);
- the shared strip-rectangle module (`bandStripRectMod`);
- the child cylinder entry sub-module (`lhChildCylMod`: `"letterChildCylMapW"`,
  `"letterChildCylSphW"`, `"letterChildCylPack"`, `"letterChildCyl"`, `"letterChildCylHandle"`);
- the library modules (`bandCropMod`, `bandLayersMod`, `bandPasteMod`, `bandRectMod`,
  `bandLetterBuildMod`, `WordRAM.Std.arrayMod`);
- the Lemma 10.6 two-family strip module from `Wall.stripCutsContract_of_diskContract` applied to
  `diskContract_of_leanContract leanContract`, prefixed with `"sh:"`.

Proves `bandLetterHandleMod_names_nodup`, `bandLetterHandleMod_noRand`,
`bandLetterHandleMod_entry_mem`, `bandLetterHandleMod_childCyl_meets`, and
`bandLetterHandleMod_meets_of_callees`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. Sub-Modules and Top-Level Module Definition -/

@[expose] public section

/-- Top-level driver sub-module of the handle Lemma 10.7 program: `lhRunMainStageAB`,
`lhRunMainStageB`, `lhRunMainStageC`, and `bandLetterHandleRun`. -/
def lhRunMainMod : Module String :=
  ⟨[("lhRunMainStageAB", fun idx => lhRunMainStageAB (idx "lhRunCrop") (idx "lhRunStrip")),
    ("lhRunMainStageB", fun idx => lhRunMainStageB (idx "lhRunRect")),
    ("lhRunMainStageC", fun idx => lhRunMainStageC (idx "lhRunRefine")),
    ("bandLetterHandleRun", fun idx => bandLetterHandleRun
      (idx "lhRunMainStageAB") (idx "lhRunMainStageB") (idx "lhRunMainStageC")
      (idx "lhRunSphere") (idx "lhRunHost") (idx "lhRunOut"))]⟩

/-- Child cylinder entry sub-module for the handle Lemma 10.7 program: `letterChildCylMapW`,
`letterChildCylSphW`, `letterChildCylPack`, `letterChildCyl`, and `letterChildCylHandle`. -/
def lhChildCylMod : Module String :=
  ⟨[("letterChildCylMapW", fun idx => letterChildCylMapW (idx "copy")),
    ("letterChildCylSphW", fun idx => letterChildCylSphW
      (idx "letterChildCylMapW") (idx "lpPackSphereWords")),
    ("letterChildCylPack", fun idx => letterChildCylPack
      (idx "letterChildCylSphW") (idx "fill")),
    ("letterChildCyl", fun idx => letterChildCyl
      (idx "letterChildCylPack") (idx "l107ChildCylCore")),
    ("letterChildCylHandle", fun idx => letterChildCylHandle (idx "letterChildCyl"))]⟩

/-- Fixed sub-modules linked into `bandLetterHandleMod` before the prefixed Lemma 10.6 strip
module. -/
def lhFixedMods (stripEntry : String) : List (Module String) :=
  [lhRunMainMod,
   lhRunCropMod,
   lhRunStripMod stripEntry,
   lhRunRectMod,
   lhRunRefineMod,
   lhChildCylMod,
   lcGlueBaseMod,
   lcGlueChordsMod,
   lcGlueHostMod,
   lhGlueMod,
   arrayMod,
   lcGlueStripRectMod,
   bandStripRectMod,
   bandCropMod,
   bandLayersMod,
   bandPasteMod,
   bandRectMod,
   bandLetterBuildMod]

end

private theorem lhStripContract : Wall.StripCutsContract :=
  Wall.stripCutsContract_of_diskContract (diskContract_of_leanContract leanContract)

private noncomputable def lhStripFactor : ℕ → ℕ :=
  Classical.choose lhStripContract

/-- Lemma 10.6 two-family strip module extracted from `Wall.stripCutsContract_of_diskContract`
and `diskContract_of_leanContract leanContract`. -/
public noncomputable def lhStripMod : Module String :=
  Classical.choose (Classical.choose_spec lhStripContract)

private noncomputable def lhStripSingleEntry : String :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec lhStripContract))

/-- Two-family entry procedure name of `lhStripMod`. -/
public noncomputable def lhStripTwoEntry : String :=
  Classical.choose
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec lhStripContract)))

private theorem lhStripSpec :
    Computable lhStripFactor ∧ lhStripMod.NoRand ∧ lhStripMod.names.Nodup ∧
    lhStripSingleEntry ∈ lhStripMod.names ∧ lhStripTwoEntry ∈ lhStripMod.names ∧
    ∀ (w : ℕ) (prog : Program) (idx : String → ℕ), lhStripMod.Placed prog idx →
      Meets w prog (idx lhStripSingleEntry) (Wall.stripCutsSingleSpec w lhStripFactor) ∧
      Meets w prog (idx lhStripTwoEntry) (Wall.stripCutsTwoSpec w lhStripFactor) :=
  Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec lhStripContract)))

@[expose] public section

/-- **Top-level deterministic Word-RAM module for the handle case of Lemma 10.7**, linking the
handle run, finished Stages (a)–(c) and 2a, the shared and handle-specific glue sub-modules,
`bandStripRectMod`, the child cylinder entry, the shared library modules (`bandCropMod`,
`bandLayersMod`, `bandPasteMod`, `bandRectMod`, `bandLetterBuildMod`, `arrayMod`), and the
Lemma 10.6 two-family strip module under prefix `"sh:"`. -/
noncomputable def bandLetterHandleMod : Module String :=
  ⟨linkProcs (lhFixedMods ("sh:" ++ lhStripTwoEntry) ++ [renameModule ("sh:" ++ ·) lhStripMod])⟩

end

/-! ## 2. Name Distinctness, Determinism, and Placement -/

private def lhRunMainModNames : List String :=
  ["lhRunMainStageAB", "lhRunMainStageB", "lhRunMainStageC", "bandLetterHandleRun"]

private def lhChildCylModNames : List String :=
  ["letterChildCylMapW", "letterChildCylSphW", "letterChildCylPack", "letterChildCyl",
   "letterChildCylHandle"]

private def lhFixedNamesG1 : List String :=
  lhRunMainModNames ++ lhRunCropModNames ++ lhRunStripModNames ++
    lhRunRectModNames ++ lhRunRefineModNames ++ lhChildCylModNames

private def lhFixedNamesG2 : List String :=
  lcGlueBaseModNames

private def lhFixedNamesG3 : List String :=
  lcGlueChordsModNames

private def lhFixedNamesG4 : List String :=
  lcGlueHostModNames ++ lhGlueModNames ++ arrayMod.names

private def lhFixedNamesG5 : List String :=
  lcGlueStripRectModNames ++ bandStripRectMod.names

private def lhFixedNamesG6 : List String :=
  bandCropMod.names ++ bandLayersMod.names ++ bandPasteMod.names

private def lhFixedNamesG7 : List String :=
  bandRectMod.names ++ bandLetterBuildMod.names

private def lhFixedNameGroups : List (List String) :=
  [lhFixedNamesG1, lhFixedNamesG2, lhFixedNamesG3, lhFixedNamesG4,
   lhFixedNamesG5, lhFixedNamesG6, lhFixedNamesG7]

private theorem lhFixedNames_eq (s : String) :
    (linkProcs (lhFixedMods s)).map Prod.fst = lhFixedNameGroups.flatten := by
  simp only [lhFixedMods, lhFixedNameGroups, lhFixedNamesG1, lhFixedNamesG2, lhFixedNamesG3,
    lhFixedNamesG4, lhFixedNamesG5, lhFixedNamesG6, lhFixedNamesG7, linkProcs,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append,
    List.flatten_cons, List.flatten_nil, List.append_assoc]
  rfl

private theorem lh_nodup_flatten {gs : List (List String)}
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

private theorem lhFixed_nodup_each : ∀ g ∈ lhFixedNameGroups, g.Nodup := by
  intro g hg
  simp only [lhFixedNameGroups, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

set_option maxRecDepth 4096 in
private theorem lhFixed_disj_g1 :
    ∀ g ∈ [lhFixedNamesG2, lhFixedNamesG3, lhFixedNamesG4,
           lhFixedNamesG5, lhFixedNamesG6, lhFixedNamesG7],
      ∀ x ∈ lhFixedNamesG1, ∀ y ∈ g, x ≠ y := by
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

set_option maxRecDepth 4096 in
private theorem lhFixed_disj_g2 :
    ∀ g ∈ [lhFixedNamesG3, lhFixedNamesG4, lhFixedNamesG5, lhFixedNamesG6, lhFixedNamesG7],
      ∀ x ∈ lhFixedNamesG2, ∀ y ∈ g, x ≠ y := by
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> decide

set_option maxRecDepth 4096 in
private theorem lhFixed_disj_g3 :
    ∀ g ∈ [lhFixedNamesG4, lhFixedNamesG5, lhFixedNamesG6, lhFixedNamesG7],
      ∀ x ∈ lhFixedNamesG3, ∀ y ∈ g, x ≠ y := by
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> decide

set_option maxRecDepth 4096 in
private theorem lhFixed_disj_g4 :
    ∀ g ∈ [lhFixedNamesG5, lhFixedNamesG6, lhFixedNamesG7],
      ∀ x ∈ lhFixedNamesG4, ∀ y ∈ g, x ≠ y := by
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> decide

set_option maxRecDepth 4096 in
private theorem lhFixed_disj_g5 :
    ∀ g ∈ [lhFixedNamesG6, lhFixedNamesG7],
      ∀ x ∈ lhFixedNamesG5, ∀ y ∈ g, x ≠ y := by
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl <;> decide

set_option maxRecDepth 4096 in
private theorem lhFixed_disj_g6 :
    ∀ x ∈ lhFixedNamesG6, ∀ y ∈ lhFixedNamesG7, x ≠ y := by
  decide

private theorem lhFixed_no_sh_prefix :
    ∀ g ∈ lhFixedNameGroups, ∀ x ∈ g, x.toList.take 3 ≠ "sh:".toList := by
  intro g hg
  simp only [lhFixedNameGroups, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem lhFixed_nodup : lhFixedNameGroups.flatten.Nodup :=
  lh_nodup_flatten lhFixed_nodup_each (by
    simp only [lhFixedNameGroups, List.pairwise_cons, List.Pairwise.nil, and_true]
    refine ⟨lhFixed_disj_g1, lhFixed_disj_g2, lhFixed_disj_g3, lhFixed_disj_g4, lhFixed_disj_g5,
      ?_, by simp⟩
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    subst hg
    exact lhFixed_disj_g6)

private theorem lh_prefix_injective (pfx : String) : Function.Injective (pfx ++ ·) := by
  intro x y h
  have hl := congrArg String.toList h
  rw [String.toList_append, String.toList_append] at hl
  exact String.toList_inj.mp (List.append_cancel_left hl)

private theorem bandLetterHandleMod_names :
    bandLetterHandleMod.names =
      lhFixedNameGroups.flatten ++ (renameModule ("sh:" ++ ·) lhStripMod).names := by
  simp only [bandLetterHandleMod, Module.names, linkProcs, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.map_append]
  rw [← lhFixedNames_eq ("sh:" ++ lhStripTwoEntry)]
  rfl

public theorem bandLetterHandleMod_names_nodup : bandLetterHandleMod.names.Nodup := by
  rw [bandLetterHandleMod_names, List.nodup_append]
  refine ⟨lhFixed_nodup,
    renameModule_names_nodup (lh_prefix_injective "sh:") lhStripSpec.2.2.1, ?_⟩
  intro x hx y hy hxy
  obtain ⟨g, hg, hxg⟩ := List.mem_flatten.mp hx
  rw [renameModule_names, List.mem_map] at hy
  obtain ⟨s, -, rfl⟩ := hy
  have htake : ("sh:" ++ s).toList.take 3 = "sh:".toList := by
    rw [String.toList_append]
    exact List.take_left' (by decide)
  exact lhFixed_no_sh_prefix g hg x hxg (hxy.symm ▸ htake)

public theorem bandLetterHandleMod_entry_mem :
    "bandLetterHandleRun" ∈ bandLetterHandleMod.names := by
  rw [bandLetterHandleMod_names]
  exact List.mem_append_left _ (List.mem_flatten.mpr
    ⟨lhFixedNamesG1, by simp [lhFixedNameGroups], by decide⟩)

private theorem lhRunMainMod_noRand : lhRunMainMod.NoRand :=
  Module.noRand_of_check fun _ => rfl

private theorem lhChildCylMod_noRand : lhChildCylMod.NoRand :=
  Module.noRand_of_check fun _ => rfl

private theorem lh_arrayMod_noRand : arrayMod.NoRand :=
  Module.noRand_of_check fun _ => rfl

public theorem bandLetterHandleMod_noRand : bandLetterHandleMod.NoRand := by
  intro q hq idx
  simp only [bandLetterHandleMod, lhFixedMods, linkProcs, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.mem_append] at hq
  rcases hq with (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) | h
  · exact lhRunMainMod_noRand q h idx
  · exact lhRunCropMod_noRand q h idx
  · exact lhRunStripMod_noRand _ q h idx
  · exact lhRunRectMod_noRand q h idx
  · exact lhRunRefineMod_noRand q h idx
  · exact lhChildCylMod_noRand q h idx
  · exact lcGlueBaseMod_noRand q h idx
  · exact lcGlueChordsMod_noRand q h idx
  · exact lcGlueHostMod_noRand q h idx
  · exact lhGlueMod_noRand q h idx
  · exact lh_arrayMod_noRand q h idx
  · exact lcGlueStripRectMod_noRand q h idx
  · exact bandStripRectMod_noRand q h idx
  · exact bandCropMod_noRand q h idx
  · exact bandLayersMod_noRand q h idx
  · exact bandPasteMod_noRand q h idx
  · exact bandRectMod_noRand q h idx
  · exact bandLetterBuildMod_noRand q h idx
  · exact renameModule_noRand _ lhStripSpec.2.1 q h idx

/-- Any sub-module linked into `bandLetterHandleMod` is placed whenever `bandLetterHandleMod` is. -/
public theorem bandLetterHandleMod_sub_placed {p : Program} {idx : String → ℕ}
    (hpl : bandLetterHandleMod.Placed p idx) {m : Module String}
    (hm : m ∈ lhFixedMods ("sh:" ++ lhStripTwoEntry) ++ [renameModule ("sh:" ++ ·) lhStripMod]) :
    m.Placed p idx :=
  fun n b hq => hpl n b (List.mem_flatMap.mpr ⟨m, hm, hq⟩)

/-! ## 3. Verification of `letterChildCylHandle` and `bandLetterHandleRun` -/

/-- **Verification of `"letterChildCylHandle"` in `bandLetterHandleMod`:** given
`"l107ChildCylCore"` meeting `l107ChildCylCoreSpec w`, `"letterChildCylHandle"` meets
`lhRunChildCylSpec w` in linear time `letterChildCylHandleCost`. -/
public theorem bandLetterHandleMod_childCyl_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : bandLetterHandleMod.Placed p idx)
    (hCore : Meets w p (idx "l107ChildCylCore") (l107ChildCylCoreSpec w)) :
    Meets w p (idx "letterChildCylHandle")
      ((lhRunChildCylSpec w).withCost fun x _ => letterChildCylHandleCost x) := by
  have hCC := bandLetterHandleMod_sub_placed hpl (m := lhChildCylMod) (by simp [lhFixedMods])
  have hGB := bandLetterHandleMod_sub_placed hpl (m := lcGlueBaseMod) (by simp [lhFixedMods])
  have hBL := bandLetterHandleMod_sub_placed hpl (m := bandLayersMod) (by simp [lhFixedMods])
  have hArr := bandLetterHandleMod_sub_placed hpl (m := arrayMod) (by simp [lhFixedMods])
  have hCopy := copy_meets (w := w) (hArr.get (n := "copy") (by simp [arrayMod]; rfl))
  have hFill := fill_meets (w := w) (hArr.get (n := "fill") (by simp [arrayMod]; rfl))
  have hMapW := letterChildCylMapW_meets
    (hCC.get (n := "letterChildCylMapW") (by simp [lhChildCylMod]; rfl)) hCopy
  have hSphW := letterChildCylSphW_meets
    (hCC.get (n := "letterChildCylSphW") (by simp [lhChildCylMod]; rfl))
    hMapW (lcGlueBaseMod_packSphereWords_meets hGB hBL)
  have hPack := letterChildCylPack_meets
    (hCC.get (n := "letterChildCylPack") (by simp [lhChildCylMod]; rfl)) hSphW hFill
  have hChild := letterChildCyl_meets
    (hCC.get (n := "letterChildCyl") (by simp [lhChildCylMod]; rfl)) hPack hCore
  exact letterChildCylHandle_meets
    (hCC.get (n := "letterChildCylHandle") (by simp [lhChildCylMod]; rfl)) hChild

private theorem bandLetterHandleRunC_computable
    {C_strip : ℕ → ℕ} (hCstrip : Computable C_strip) :
    Computable (bandLetterHandleRunC C_strip) := by
  unfold bandLetterHandleRunC
  have hCsph := lhRunSphereCapC_computable hCstrip
  have hChost := lhRunHostCapC_computable hCstrip
  have h1 : Computable fun pn : ℕ × ℕ => 35000000 * C_strip pn.1 :=
    Primrec.nat_mul.to_comp.comp (Computable.const 35000000) (hCstrip.comp Computable.fst)
  have h2 : Computable fun pn : ℕ × ℕ => 35000000 * C_strip pn.1 + 435000000 :=
    Primrec.nat_add.to_comp.comp h1 (Computable.const 435000000)
  have h3 : Computable fun pn : ℕ × ℕ => 35000000 * C_strip pn.1 + 435000000 +
      lhRunSphereCapC C_strip pn :=
    Primrec.nat_add.to_comp.comp h2 hCsph
  have h4 : Computable fun pn : ℕ × ℕ =>
      35000000 * C_strip pn.1 + 435000000 + lhRunSphereCapC C_strip pn +
        lhRunHostCapC C_strip pn :=
    Primrec.nat_add.to_comp.comp h3 hChost
  exact Primrec.nat_add.to_comp.comp h4 (lhRunOutCapC_computable hCsph hChost)

/-- **Top-level verification of `bandLetterHandleMod` from the four external callees:** there is a
computable factor `cHandle` (independent of `w`, `p`, `idx`) such that in every placement of
`bandLetterHandleMod`, if the entries of Stages (d), (e), (f) (`"lhRunSphere"`, `"lhRunHost"`,
`"lhRunOut"`) and `"l107ChildCylCore"` meet their specifications, then `"bandLetterHandleRun"`
meets `lemma107LetterSpec w wallBandStepD cHandle .handle`. -/
public theorem bandLetterHandleMod_meets_of_callees :
    ∃ cHandle : ℕ × ℕ → ℕ, Computable cHandle ∧
      ∀ (w : ℕ) (p : Program) (idx : String → ℕ),
        bandLetterHandleMod.Placed p idx →
        Meets w p (idx "lhRunSphere") ((lhRunMainSphereSpec w).withCost fun x _ =>
          lhRunSphereCost x.1 x.2.1) →
        Meets w p (idx "lhRunHost") ((lhRunMainHostSpec w).withCost fun x _ =>
          lhRunHostCost x.1 x.2.1) →
        Meets w p (idx "lhRunOut") ((lhRunMainOutSpec w).withCost fun x _ =>
          lhRunOutCost x.1 x.2.1) →
        Meets w p (idx "l107ChildCylCore") (l107ChildCylCoreSpec w) →
        Meets w p (idx "bandLetterHandleRun")
          (lemma107LetterSpec w wallBandStepD cHandle .handle) := by
  refine ⟨bandLetterHandleRunC lhStripFactor,
    bandLetterHandleRunC_computable lhStripSpec.1, ?_⟩
  intro w p idx hpl hSphere hHost hOut hCore
  have _hChildCyl := bandLetterHandleMod_childCyl_meets hpl hCore
  have hMain := bandLetterHandleMod_sub_placed hpl (m := lhRunMainMod) (by simp [lhFixedMods])
  have hCropM := bandLetterHandleMod_sub_placed hpl (m := lhRunCropMod) (by simp [lhFixedMods])
  have hStripM := bandLetterHandleMod_sub_placed hpl
    (m := lhRunStripMod ("sh:" ++ lhStripTwoEntry)) (by simp [lhFixedMods])
  have hRectM := bandLetterHandleMod_sub_placed hpl (m := lhRunRectMod) (by simp [lhFixedMods])
  have hRefM := bandLetterHandleMod_sub_placed hpl (m := lhRunRefineMod) (by simp [lhFixedMods])
  have hGB := bandLetterHandleMod_sub_placed hpl (m := lcGlueBaseMod) (by simp [lhFixedMods])
  have hGC := bandLetterHandleMod_sub_placed hpl (m := lcGlueChordsMod) (by simp [lhFixedMods])
  have hGSR := bandLetterHandleMod_sub_placed hpl (m := lcGlueStripRectMod) (by simp [lhFixedMods])
  have hBSR := bandLetterHandleMod_sub_placed hpl (m := bandStripRectMod) (by simp [lhFixedMods])
  have hBC := bandLetterHandleMod_sub_placed hpl (m := bandCropMod) (by simp [lhFixedMods])
  have hBL := bandLetterHandleMod_sub_placed hpl (m := bandLayersMod) (by simp [lhFixedMods])
  have hBR := bandLetterHandleMod_sub_placed hpl (m := bandRectMod) (by simp [lhFixedMods])
  have hSH : lhStripMod.Placed p (idx ∘ ("sh:" ++ ·)) :=
    placed_of_renameModule (bandLetterHandleMod_sub_placed hpl
      (m := renameModule ("sh:" ++ ·) lhStripMod) (by simp [lhFixedMods]))
  have hCrop := lhRunCropMod_meets (w := w) hCropM hGB hBC hBL hBR
  have hStrip := lhRunStripMod_meets hStripM (lhStripSpec.2.2.2.2.2 w p _ hSH).2
  have hRect := lhRunRectMod_meets (w := w) hRectM hBSR hGSR hGB hGC hBC hBL hBR
  have hRefine := lhRunRefineMod_meets (w := w) hRefM hGB hBL hBR
  exact bandLetterHandleRun_meets_letterSpec
    (hMain.get (n := "bandLetterHandleRun") (by simp [lhRunMainMod]; rfl))
    (hMain.get (n := "lhRunMainStageAB") (by simp [lhRunMainMod]; rfl))
    (hMain.get (n := "lhRunMainStageB") (by simp [lhRunMainMod]; rfl))
    (hMain.get (n := "lhRunMainStageC") (by simp [lhRunMainMod]; rfl))
    hCrop hStrip hRect hRefine hSphere hHost hOut

end MinorDecomp
