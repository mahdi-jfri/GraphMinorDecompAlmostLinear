/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunMain
public import MinorDecomp.Nest.BandAlgoPlanarPictureModStrip
public import MinorDecomp.Nest.BandAlgoPlanarPictureModRect
public import MinorDecomp.Nest.BandAlgoPlanarPictureModRefBand
public import MinorDecomp.Nest.BandAlgoPlanarPictureModCycles
public import MinorDecomp.Nest.BandAlgoLetterCrossModGlueHost
import WordRAM.Std.Array

/-!
# Top-Level Planar Picture Module (`bandPlanarPictureMod`)

Assembles the deterministic linkable `WordRAM.Module String` `bandPlanarPictureMod` for the
planar case `AA^R` of Lemma 10.7 (`lem:band-step`, Section 10 of the paper):

- the top-level driver (`lpRunMainMod`: `"lpRunMainStageAS"`, `"lpRunMainStageB"`,
  `"lpRunMainStageC"`, `"lpRunMainStageD"`, `"bandPlanarPictureRun"`);
- the finished stage sub-modules (`lpRunStripMod`, `lpRunRectMod`, `lpRunRefBandMod`,
  `lpRunCyclesMod`);
- the planar and shared glue sub-modules (`lpGlueMod`, `lcGlueBaseMod`, `lcGlueChordsMod`,
  `lcGlueHostMod`, `lcGlueStripRectMod`);
- the shared library modules (`arrayMod`, `bandStripRectMod`, `bandCropMod`, `bandLayersMod`,
  `bandPasteMod`, `bandRectMod`, `bandLetterBuildMod`);
- the Lemma 10.6 single-family strip module `lpStripMod` from
  `Wall.stripCutsContract_of_diskContract (diskContract_of_leanContract leanContract)`, prefixed
  with `"sp:"`.

Proves `bandPlanarPictureMod_names_nodup`, `bandPlanarPictureMod_noRand`,
`bandPlanarPictureMod_entry_mem`, `bandPlanarPictureMod_notMem_crop`,
`bandPlanarPictureMod_notMem_spheresHost`, `bandPlanarPictureMod_notMem_pack`,
`bandPlanarPictureMod_sub_placed`, and `bandPlanarPictureMod_meets_of_callees` (with only Stages
(a), (e), and (f) — `"lpRunCrop"`, `"lpRunSpheresHost"`, `"lpRunPack"` — as external callees).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. Sub-Modules and Top-Level Module Definition -/

@[expose] public section

/-- Top-level driver sub-module of the planar Lemma 10.7 picture program: `lpRunMainStageAS`,
`lpRunMainStageB`, `lpRunMainStageC`, `lpRunMainStageD`, and `bandPlanarPictureRun`. -/
def lpRunMainMod : Module String :=
  ⟨[("lpRunMainStageAS", fun idx => lpRunMainStageAS (idx "lpRunCrop") (idx "lpRunStrip")),
    ("lpRunMainStageB", fun idx => lpRunMainStageB (idx "lpRunRect")),
    ("lpRunMainStageC", fun idx => lpRunMainStageC (idx "lpRunRefBand")),
    ("lpRunMainStageD", fun idx => lpRunMainStageD (idx "lpRunCycles")),
    ("bandPlanarPictureRun", fun idx => bandPlanarPictureRun
      (idx "lpRunMainStageAS") (idx "lpRunMainStageB") (idx "lpRunMainStageC")
      (idx "lpRunMainStageD") (idx "lpRunSpheresHost") (idx "lpRunPack"))]⟩

/-- Fixed sub-modules linked into `bandPlanarPictureMod` before the prefixed Lemma 10.6
single-family strip module. -/
def lpFixedMods (stripEntry : String) : List (Module String) :=
  [lpRunMainMod,
   lpRunStripMod stripEntry,
   lpRunRectMod,
   lpRunRefBandMod,
   lpRunCyclesMod,
   lpGlueMod,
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

/-- **Top-level deterministic Word-RAM module for the planar picture entry of Lemma 10.7**,
linking the planar picture driver, finished Stages 2a and (b)–(d), the planar and shared glue
sub-modules, the shared library modules (`arrayMod`, `bandStripRectMod`, `bandCropMod`,
`bandLayersMod`, `bandPasteMod`, `bandRectMod`, `bandLetterBuildMod`), and the Lemma 10.6
single-family strip module under prefix `"sp:"`. -/
noncomputable def bandPlanarPictureMod : Module String :=
  ⟨linkProcs (lpFixedMods ("sp:" ++ lpStripEntry) ++ [renameModule ("sp:" ++ ·) lpStripMod])⟩

end

/-! ## 2. Name Distinctness, Determinism, Exclusion of the Stage Names, and Placement -/

private def lpRunMainModNames : List String :=
  ["lpRunMainStageAS", "lpRunMainStageB", "lpRunMainStageC", "lpRunMainStageD",
   "bandPlanarPictureRun"]

private def lpFixedNamesG1 : List String :=
  lpRunMainModNames ++ lpRunStripModNames ++ lpRunRectModNames ++
    lpRunRefBandModNames ++ lpRunCyclesModNames ++ lpGlueModNames

private def lpFixedNamesG2 : List String :=
  lcGlueBaseModNames

private def lpFixedNamesG3 : List String :=
  lcGlueChordsModNames

private def lpFixedNamesG4 : List String :=
  lcGlueHostModNames ++ arrayMod.names

private def lpFixedNamesG5 : List String :=
  lcGlueStripRectModNames ++ bandStripRectMod.names

private def lpFixedNamesG6 : List String :=
  bandCropMod.names ++ bandLayersMod.names ++ bandPasteMod.names

private def lpFixedNamesG7 : List String :=
  bandRectMod.names ++ bandLetterBuildMod.names

private def lpFixedNameGroups : List (List String) :=
  [lpFixedNamesG1, lpFixedNamesG2, lpFixedNamesG3, lpFixedNamesG4, lpFixedNamesG5,
   lpFixedNamesG6, lpFixedNamesG7]

private theorem lpFixedNames_eq (s : String) :
    (linkProcs (lpFixedMods s)).map Prod.fst = lpFixedNameGroups.flatten := by
  simp only [lpFixedMods, lpFixedNameGroups, lpFixedNamesG1, lpFixedNamesG2, lpFixedNamesG3,
    lpFixedNamesG4, lpFixedNamesG5, lpFixedNamesG6, lpFixedNamesG7, linkProcs,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append,
    List.flatten_cons, List.flatten_nil, List.append_assoc]
  rfl

private theorem lp_nodup_flatten {gs : List (List String)}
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

private theorem lpFixed_nodup_each : ∀ g ∈ lpFixedNameGroups, g.Nodup := by
  intro g hg
  simp only [lpFixedNameGroups, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

set_option maxRecDepth 4096 in
private theorem lpFixed_disj_g1 :
    ∀ g ∈ [lpFixedNamesG2, lpFixedNamesG3, lpFixedNamesG4, lpFixedNamesG5,
           lpFixedNamesG6, lpFixedNamesG7],
      ∀ x ∈ lpFixedNamesG1, ∀ y ∈ g, x ≠ y := by
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

set_option maxRecDepth 4096 in
private theorem lpFixed_disj_g2 :
    ∀ g ∈ [lpFixedNamesG3, lpFixedNamesG4, lpFixedNamesG5, lpFixedNamesG6, lpFixedNamesG7],
      ∀ x ∈ lpFixedNamesG2, ∀ y ∈ g, x ≠ y := by
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> decide

set_option maxRecDepth 4096 in
private theorem lpFixed_disj_g3 :
    ∀ g ∈ [lpFixedNamesG4, lpFixedNamesG5, lpFixedNamesG6, lpFixedNamesG7],
      ∀ x ∈ lpFixedNamesG3, ∀ y ∈ g, x ≠ y := by
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> decide

set_option maxRecDepth 4096 in
private theorem lpFixed_disj_g4 :
    ∀ g ∈ [lpFixedNamesG5, lpFixedNamesG6, lpFixedNamesG7],
      ∀ x ∈ lpFixedNamesG4, ∀ y ∈ g, x ≠ y := by
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> decide

set_option maxRecDepth 4096 in
private theorem lpFixed_disj_g5 :
    ∀ g ∈ [lpFixedNamesG6, lpFixedNamesG7],
      ∀ x ∈ lpFixedNamesG5, ∀ y ∈ g, x ≠ y := by
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl <;> decide

set_option maxRecDepth 4096 in
private theorem lpFixed_disj_g6 :
    ∀ x ∈ lpFixedNamesG6, ∀ y ∈ lpFixedNamesG7, x ≠ y := by
  decide

private theorem lpFixed_no_sp_prefix :
    ∀ g ∈ lpFixedNameGroups, ∀ x ∈ g, x.toList.take 3 ≠ "sp:".toList := by
  intro g hg
  simp only [lpFixedNameGroups, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem lpFixed_nodup : lpFixedNameGroups.flatten.Nodup :=
  lp_nodup_flatten lpFixed_nodup_each (by
    simp only [lpFixedNameGroups, List.pairwise_cons, List.Pairwise.nil, and_true]
    refine ⟨lpFixed_disj_g1, lpFixed_disj_g2, lpFixed_disj_g3, lpFixed_disj_g4, lpFixed_disj_g5,
      ?_, by simp⟩
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    subst hg
    exact lpFixed_disj_g6)

private theorem lp_prefix_injective (pfx : String) : Function.Injective (pfx ++ ·) := by
  intro x y h
  have hl := congrArg String.toList h
  rw [String.toList_append, String.toList_append] at hl
  exact String.toList_inj.mp (List.append_cancel_left hl)

private theorem bandPlanarPictureMod_names :
    bandPlanarPictureMod.names =
      lpFixedNameGroups.flatten ++ (renameModule ("sp:" ++ ·) lpStripMod).names := by
  simp only [bandPlanarPictureMod, Module.names, linkProcs, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.map_append]
  rw [← lpFixedNames_eq ("sp:" ++ lpStripEntry)]
  rfl

public theorem bandPlanarPictureMod_names_nodup : bandPlanarPictureMod.names.Nodup := by
  rw [bandPlanarPictureMod_names, List.nodup_append]
  refine ⟨lpFixed_nodup,
    renameModule_names_nodup (lp_prefix_injective "sp:") lpStripMod_names_nodup, ?_⟩
  intro x hx y hy hxy
  obtain ⟨g, hg, hxg⟩ := List.mem_flatten.mp hx
  rw [renameModule_names, List.mem_map] at hy
  obtain ⟨s, -, rfl⟩ := hy
  have htake : ("sp:" ++ s).toList.take 3 = "sp:".toList := by
    rw [String.toList_append]
    exact List.take_left' (by decide)
  exact lpFixed_no_sp_prefix g hg x hxg (hxy.symm ▸ htake)

public theorem bandPlanarPictureMod_entry_mem :
    "bandPlanarPictureRun" ∈ bandPlanarPictureMod.names := by
  rw [bandPlanarPictureMod_names]
  exact List.mem_append_left _ (List.mem_flatten.mpr
    ⟨lpFixedNamesG1, by simp [lpFixedNameGroups], by decide⟩)

private theorem bandPlanarPictureMod_notMem_of {t : String}
    (hFix : ∀ g ∈ lpFixedNameGroups, t ∉ g)
    (hPfx : t.toList.take 3 ≠ "sp:".toList) :
    t ∉ bandPlanarPictureMod.names := by
  rw [bandPlanarPictureMod_names, List.mem_append]
  rintro (h | h)
  · obtain ⟨g, hg, ht⟩ := List.mem_flatten.mp h
    exact hFix g hg ht
  · rw [renameModule_names, List.mem_map] at h
    obtain ⟨s, -, hs⟩ := h
    have htake : ("sp:" ++ s).toList.take 3 = "sp:".toList := by
      rw [String.toList_append]
      exact List.take_left' (by decide)
    exact hPfx (hs ▸ htake)

public theorem bandPlanarPictureMod_notMem_crop :
    "lpRunCrop" ∉ bandPlanarPictureMod.names :=
  bandPlanarPictureMod_notMem_of
    (fun g hg => by
      simp only [lpFixedNameGroups, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    (by decide)

public theorem bandPlanarPictureMod_notMem_spheresHost :
    "lpRunSpheresHost" ∉ bandPlanarPictureMod.names :=
  bandPlanarPictureMod_notMem_of
    (fun g hg => by
      simp only [lpFixedNameGroups, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    (by decide)

public theorem bandPlanarPictureMod_notMem_pack :
    "lpRunPack" ∉ bandPlanarPictureMod.names :=
  bandPlanarPictureMod_notMem_of
    (fun g hg => by
      simp only [lpFixedNameGroups, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    (by decide)

private theorem lpRunMainMod_noRand : lpRunMainMod.NoRand :=
  Module.noRand_of_check fun _ => rfl

private theorem lpArrayMod_noRand : arrayMod.NoRand :=
  Module.noRand_of_check fun _ => rfl

public theorem bandPlanarPictureMod_noRand : bandPlanarPictureMod.NoRand := by
  intro q hq idx
  simp only [bandPlanarPictureMod, lpFixedMods, linkProcs, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.mem_append] at hq
  rcases hq with (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) | h
  · exact lpRunMainMod_noRand q h idx
  · exact lpRunStripMod_noRand _ q h idx
  · exact lpRunRectMod_noRand q h idx
  · exact lpRunRefBandMod_noRand q h idx
  · exact lpRunCyclesMod_noRand q h idx
  · exact lpGlueMod_noRand q h idx
  · exact lcGlueBaseMod_noRand q h idx
  · exact lcGlueChordsMod_noRand q h idx
  · exact lcGlueHostMod_noRand q h idx
  · exact lpArrayMod_noRand q h idx
  · exact lcGlueStripRectMod_noRand q h idx
  · exact bandStripRectMod_noRand q h idx
  · exact bandCropMod_noRand q h idx
  · exact bandLayersMod_noRand q h idx
  · exact bandPasteMod_noRand q h idx
  · exact bandRectMod_noRand q h idx
  · exact bandLetterBuildMod_noRand q h idx
  · exact renameModule_noRand _ lpStripMod_noRand q h idx

/-- Any sub-module linked into `bandPlanarPictureMod` is placed whenever
`bandPlanarPictureMod` is. -/
public theorem bandPlanarPictureMod_sub_placed {p : Program} {idx : String → ℕ}
    (hpl : bandPlanarPictureMod.Placed p idx) {m : Module String}
    (hm : m ∈ lpFixedMods ("sp:" ++ lpStripEntry) ++ [renameModule ("sp:" ++ ·) lpStripMod]) :
    m.Placed p idx :=
  fun n b hq => hpl n b (List.mem_flatMap.mpr ⟨m, hm, hq⟩)

/-! ## 3. Pointer-Preserving Stage (d) Verification and Top-Level Module Theorem -/

private theorem lpPic_cycleArcAvoiding_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw1 : 1 < 2 ^ w)
    (hGC : lcGlueChordsMod.Placed p idx)
    (hBC : bandCropMod.Placed p idx) :
    Meets w p (idx "lcCycleArcAvoidingProc")
      ((lcCycleArcAvoidingSpec w).withCost fun x _ => lcCycleArcAvoidingCost x.C.verts.length) :=
  lcCycleArcAvoiding_meets
    (hGC.get (n := "lcCycleArcAvoidingProc") (by simp [lcGlueChordsMod]; rfl))
    (cropFindIdx_meets hw1 (hBC.get (n := "bc.findIdx") (by simp [bandCropMod]; rfl)))
    (lcCopyModFwd_meets (w := w) (hGC.get (n := "lcCopyModFwd") (by simp [lcGlueChordsMod]; rfl)))
    (lcCopyModBwd_meets (w := w) (hGC.get (n := "lcCopyModBwd") (by simp [lcGlueChordsMod]; rfl)))
    (lcHasEither_meets (w := w) (hGC.get (n := "lcHasEither") (by simp [lcGlueChordsMod]; rfl)))

private theorem lpPic_cyclesMod_meets_keep {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : lpRunCyclesMod.Placed p idx)
    (hGP : lpGlueMod.Placed p idx)
    (hGB : lcGlueBaseMod.Placed p idx)
    (hGC : lcGlueChordsMod.Placed p idx)
    (hBC : bandCropMod.Placed p idx)
    (hBL : bandLayersMod.Placed p idx) :
    Meets w p (idx "lpRunCycles") ((lpRunCyclesKeepSpec w).withCost fun x _ =>
      lpRunCyclesCost x.1 x.2.1) := by
  by_cases hw1 : 1 < 2 ^ w
  · have hCopy := layerCopyOff_meets (w := w)
      (hBL.get (n := "bl.copyOff") (by simp [bandLayersMod]; rfl))
    have hLast := cropLastInMask_meets hw1
      (hBC.get (n := "bc.lastInMask") (by simp [bandCropMod]; rfl))
    have hSet := lcGlueBaseMod_setSlice_meets (w := w) hGB
    have hNode := lcGlueBaseMod_nodeMask_meets (w := w) hGB
    have hEC := lcGlueBaseMod_edgeCellTab_meets (w := w) hGB
    have hRev := lcGlueChordsMod_copyRevSlice_meets (w := w) hGC
    have hArc := lpPic_cycleArcAvoiding_meets hw1 hGC hBC
    have hMid := lpGlueMod_runMidPath_meets (w := w) hGP hGC
    have hOffs := lpGlueMod_runTxOffs_meets (w := w) hGP
    have hTrace := bandLayersMod_traceCycle_meets (w := w) hBL
    have hFetch := lpRunCyclesFetch_meets
      (hpl.get (n := "lpRunCyclesFetch") (by simp [lpRunCyclesMod]; rfl)) hCopy
    have hRing := lpRunCyclesRing_meets
      (hpl.get (n := "lpRunCyclesRing") (by simp [lpRunCyclesMod]; rfl)) hFetch hSet
    have hRay := lpRunCyclesRay_meets
      (hpl.get (n := "lpRunCyclesRay") (by simp [lpRunCyclesMod]; rfl)) hFetch hLast
    have hRail := lpRunCyclesRail_meets
      (hpl.get (n := "lpRunCyclesRail") (by simp [lpRunCyclesMod]; rfl)) hCopy
    have hRR := lpRunCyclesRailRays_meets
      (hpl.get (n := "lpRunCyclesRailRays") (by simp [lpRunCyclesMod]; rfl)) hRay hRail
    have hGather := lpRunCyclesGather_meets
      (hpl.get (n := "lpRunCyclesGather") (by simp [lpRunCyclesMod]; rfl)) hRing hRR
    have hSplice := lpRunCyclesSplice_meets
      (hpl.get (n := "lpRunCyclesSplice") (by simp [lpRunCyclesMod]; rfl)) hRev
    have hSide := lpRunCyclesSide_meets
      (hpl.get (n := "lpRunCyclesSide") (by simp [lpRunCyclesMod]; rfl))
      hArc hMid hSplice hTrace
    have hOpen := lpRunCyclesOpen_meets
      (hpl.get (n := "lpRunCyclesOpen") (by simp [lpRunCyclesMod]; rfl)) hSide
    have hPair := lpRunCyclesPair_meets
      (hpl.get (n := "lpRunCyclesPair") (by simp [lpRunCyclesMod]; rfl)) hOpen
    have hLevel := lpRunCyclesLevel_meets
      (hpl.get (n := "lpRunCyclesLevel") (by simp [lpRunCyclesMod]; rfl)) hGather hPair
    have hLoop := lpRunCyclesLoop_meets
      (hpl.get (n := "lpRunCyclesLoop") (by simp [lpRunCyclesMod]; rfl)) hLevel
    have hWD := lpRunCyclesWriteDesc_meets (w := w)
      (hpl.get (n := "lpRunCyclesWriteDesc") (by simp [lpRunCyclesMod]; rfl))
    have hRun := lpRunCyclesRun_meets
      (hpl.get (n := "lpRunCyclesRun") (by simp [lpRunCyclesMod]; rfl)) hLoop hWD
    have hPrep := lpRunCyclesPrep_meets
      (hpl.get (n := "lpRunCyclesPrep") (by simp [lpRunCyclesMod]; rfl)) hNode hEC hOffs
    exact lpRunCycles_meets_keep
      (hpl.get (n := "lpRunCycles") (by simp [lpRunCyclesMod]; rfl)) hPrep hRun
  · refine ⟨_, hpl.get (n := "lpRunCycles") (by simp [lpRunCyclesMod]; rfl), fun x args => ?_⟩
    rcases x with ⟨I, st, inPtr, ptCrop, ptRect, ptRef, surfCh⟩
    have hSp : 1 < lpRunCyclesSpace I st := by
      unfold lpRunCyclesSpace; wr_omega
    have hbot : ((lpRunCyclesKeepSpec w).withCost fun x _ =>
        lpRunCyclesCost x.1 x.2.1).pre (I, st, inPtr, ptCrop, ptRect, ptRef, surfCh) args ≤ ⊥ := by
      simp only [Spec.withCost, lpRunCyclesKeepSpec, Assn.iSup_mul]
      refine iSup_le fun _ => ?_
      simp only [mul_assoc]
      exact Assn.pure_mul_le.mpr fun ⟨_, _, _, _, _, _, _, hhp⟩ => (hw1 (by wr_omega)).elim
    refine Tri.mono_pre (Tri.pure_pre (P := fun _ => ⊤) fun (hf : False) => hf.elim) fun ρ => ?_
    calc ⌜ρ = argRegs args⌝ * ((lpRunCyclesKeepSpec w).withCost fun x _ =>
            lpRunCyclesCost x.1 x.2.1).pre (I, st, inPtr, ptCrop, ptRect, ptRef, surfCh) args
        ≤ ⌜ρ = argRegs args⌝ * ⊥ := Assn.mul_le_mul_of_le le_rfl hbot
      _ = ⊥ := Assn.mul_bot _
      _ ≤ ⌜False⌝ * ⊤ := bot_le

/-- **Top-level verification of `bandPlanarPictureMod` from the three external callees:** there is a
computable factor `cP` (independent of `w`, `p`, `idx`) such that in every placement of
`bandPlanarPictureMod`, if the entries of Stages (a), (e), and (f) (`"lpRunCrop"`,
`"lpRunSpheresHost"`, `"lpRunPack"`) meet their specifications, then `"bandPlanarPictureRun"`
meets `planarPictureSpec w wallBandStepD cP`. -/
public theorem bandPlanarPictureMod_meets_of_callees
    {C_crop C_sh : ℕ × ℕ → ℕ}
    (hCcrop : Computable C_crop) (hCsh : Computable C_sh) :
    ∃ cP : ℕ × ℕ → ℕ, Computable cP ∧
      ∀ (w : ℕ) (p : Program) (idx : String → ℕ),
        bandPlanarPictureMod.Placed p idx →
        Meets w p (idx "lpRunCrop")
          ((lpRunMainCropSpec w C_crop).withCost fun x _ => planarPictureCost C_crop x.1) →
        Meets w p (idx "lpRunSpheresHost")
          ((lpRunMainSpheresHostSpec w C_sh lpStripFactor).withCost fun x _ =>
            planarPictureCost C_sh x.1) →
        Meets w p (idx "lpRunPack")
          ((lpRunMainPackSpec w).withCost fun x _ => lpRunPackMainCost x.1 x.2.1) →
        Meets w p (idx "bandPlanarPictureRun")
          (planarPictureSpec w wallBandStepD cP) := by
  refine ⟨bandPlanarPictureRunC C_crop lpStripFactor C_sh,
    bandPlanarPictureRunC_computable hCcrop lpStripFactor_computable hCsh, ?_⟩
  intro w p idx hpl hCrop hSH hPack
  have hMain := bandPlanarPictureMod_sub_placed hpl (m := lpRunMainMod) (by simp [lpFixedMods])
  have hStripM := bandPlanarPictureMod_sub_placed hpl
    (m := lpRunStripMod ("sp:" ++ lpStripEntry)) (by simp [lpFixedMods])
  have hRectM := bandPlanarPictureMod_sub_placed hpl (m := lpRunRectMod) (by simp [lpFixedMods])
  have hRefM := bandPlanarPictureMod_sub_placed hpl (m := lpRunRefBandMod) (by simp [lpFixedMods])
  have hCycM := bandPlanarPictureMod_sub_placed hpl (m := lpRunCyclesMod) (by simp [lpFixedMods])
  have hGP := bandPlanarPictureMod_sub_placed hpl (m := lpGlueMod) (by simp [lpFixedMods])
  have hGB := bandPlanarPictureMod_sub_placed hpl (m := lcGlueBaseMod) (by simp [lpFixedMods])
  have hGC := bandPlanarPictureMod_sub_placed hpl (m := lcGlueChordsMod) (by simp [lpFixedMods])
  have hGSR := bandPlanarPictureMod_sub_placed hpl (m := lcGlueStripRectMod) (by simp [lpFixedMods])
  have hBSR := bandPlanarPictureMod_sub_placed hpl (m := bandStripRectMod) (by simp [lpFixedMods])
  have hBC := bandPlanarPictureMod_sub_placed hpl (m := bandCropMod) (by simp [lpFixedMods])
  have hBL := bandPlanarPictureMod_sub_placed hpl (m := bandLayersMod) (by simp [lpFixedMods])
  have hBR := bandPlanarPictureMod_sub_placed hpl (m := bandRectMod) (by simp [lpFixedMods])
  have hBP := bandPlanarPictureMod_sub_placed hpl (m := bandPasteMod) (by simp [lpFixedMods])
  have hLB := bandPlanarPictureMod_sub_placed hpl (m := bandLetterBuildMod) (by simp [lpFixedMods])
  have hSP : lpStripMod.Placed p (idx ∘ ("sp:" ++ ·)) :=
    placed_of_renameModule (bandPlanarPictureMod_sub_placed hpl
      (m := renameModule ("sp:" ++ ·) lpStripMod) (by simp [lpFixedMods]))
  have hStrip := lpRunStripMod_meets (w := w) hStripM (lpStripMod_meets (w := w) hSP)
  have hRect := lpRunRectMod_meets_placed (w := w) hRectM hBSR hGSR hGB hGC hBC hBL hBR
  have hRef := lpRunRefBandMod_meets (w := w) hRefM hGP hGB hGC hBC hBL hBR hBP hLB
  have hCyc := lpPic_cyclesMod_meets_keep (w := w) hCycM hGP hGB hGC hBC hBL
  exact bandPlanarPictureRun_meets_pictureSpec
    (hMain.get (n := "bandPlanarPictureRun") (by simp [lpRunMainMod]; rfl))
    (hMain.get (n := "lpRunMainStageAS") (by simp [lpRunMainMod]; rfl))
    (hMain.get (n := "lpRunMainStageB") (by simp [lpRunMainMod]; rfl))
    (hMain.get (n := "lpRunMainStageC") (by simp [lpRunMainMod]; rfl))
    (hMain.get (n := "lpRunMainStageD") (by simp [lpRunMainMod]; rfl))
    hCrop hStrip hRect hRef hCyc hSH hPack

end MinorDecomp
