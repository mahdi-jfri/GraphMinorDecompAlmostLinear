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
import MinorDecomp.Wram.LinkAuto
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastNames
import MinorDecomp.Wram.FastArithHook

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

private theorem lpFixed_no_sp_prefix :
    ∀ g ∈ lpFixedNameGroups, ∀ x ∈ g, x.toList.take 3 ≠ "sp:".toList := by
  have hall : ∀ x ∈ lpFixedNameGroups.flatten, x.toList.take 3 ≠ "sp:".toList := by
    fast_names_no_prefix
  intro g hg x hx
  exact hall x (List.mem_flatten.mpr ⟨g, hg, hx⟩)

private theorem lpFixed_nodup : lpFixedNameGroups.flatten.Nodup := by
  fast_names_nodup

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

private theorem lpFixed_avoids_ext_entries :
    ∀ x ∈ lpFixedNameGroups.flatten,
      x ≠ "lpRunCrop" ∧ x ≠ "lpRunSpheresHost" ∧ x ≠ "lpRunPack" := by
  fast_names_avoids

public theorem bandPlanarPictureMod_notMem_crop :
    "lpRunCrop" ∉ bandPlanarPictureMod.names :=
  bandPlanarPictureMod_notMem_of
    (fun g hg hmem => (lpFixed_avoids_ext_entries _ (List.mem_flatten.mpr ⟨g, hg, hmem⟩)).1 rfl)
    (by decide)

public theorem bandPlanarPictureMod_notMem_spheresHost :
    "lpRunSpheresHost" ∉ bandPlanarPictureMod.names :=
  bandPlanarPictureMod_notMem_of
    (fun g hg hmem => (lpFixed_avoids_ext_entries _ (List.mem_flatten.mpr ⟨g, hg, hmem⟩)).2.1 rfl)
    (by decide)

public theorem bandPlanarPictureMod_notMem_pack :
    "lpRunPack" ∉ bandPlanarPictureMod.names :=
  bandPlanarPictureMod_notMem_of
    (fun g hg hmem => (lpFixed_avoids_ext_entries _ (List.mem_flatten.mpr ⟨g, hg, hmem⟩)).2.2 rfl)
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
    (get_proc hGC "lcCycleArcAvoidingProc")
    (cropFindIdx_meets hw1 (get_proc hBC "bc.findIdx"))
    (lcCopyModFwd_meets (w := w) (get_proc hGC "lcCopyModFwd"))
    (lcCopyModBwd_meets (w := w) (get_proc hGC "lcCopyModBwd"))
    (lcHasEither_meets (w := w) (get_proc hGC "lcHasEither"))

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
      (get_proc hBL "bl.copyOff")
    have hLast := cropLastInMask_meets hw1
      (get_proc hBC "bc.lastInMask")
    have hSet := lcGlueBaseMod_setSlice_meets (w := w) hGB
    have hNode := lcGlueBaseMod_nodeMask_meets (w := w) hGB
    have hEC := lcGlueBaseMod_edgeCellTab_meets (w := w) hGB
    have hRev := lcGlueChordsMod_copyRevSlice_meets (w := w) hGC
    have hArc := lpPic_cycleArcAvoiding_meets hw1 hGC hBC
    have hMid := lpGlueMod_runMidPath_meets (w := w) hGP hGC
    have hOffs := lpGlueMod_runTxOffs_meets (w := w) hGP
    have hTrace := bandLayersMod_traceCycle_meets (w := w) hBL
    have hFetch := lpRunCyclesFetch_meets
      (get_proc hpl "lpRunCyclesFetch") hCopy
    have hRing := lpRunCyclesRing_meets
      (get_proc hpl "lpRunCyclesRing") hFetch hSet
    have hRay := lpRunCyclesRay_meets
      (get_proc hpl "lpRunCyclesRay") hFetch hLast
    have hRail := lpRunCyclesRail_meets
      (get_proc hpl "lpRunCyclesRail") hCopy
    have hRR := lpRunCyclesRailRays_meets
      (get_proc hpl "lpRunCyclesRailRays") hRay hRail
    have hGather := lpRunCyclesGather_meets
      (get_proc hpl "lpRunCyclesGather") hRing hRR
    have hSplice := lpRunCyclesSplice_meets
      (get_proc hpl "lpRunCyclesSplice") hRev
    have hSide := lpRunCyclesSide_meets
      (get_proc hpl "lpRunCyclesSide")
      hArc hMid hSplice hTrace
    have hOpen := lpRunCyclesOpen_meets
      (get_proc hpl "lpRunCyclesOpen") hSide
    have hPair := lpRunCyclesPair_meets
      (get_proc hpl "lpRunCyclesPair") hOpen
    have hLevel := lpRunCyclesLevel_meets
      (get_proc hpl "lpRunCyclesLevel") hGather hPair
    have hLoop := lpRunCyclesLoop_meets
      (get_proc hpl "lpRunCyclesLoop") hLevel
    have hWD := lpRunCyclesWriteDesc_meets (w := w)
      (get_proc hpl "lpRunCyclesWriteDesc")
    have hRun := lpRunCyclesRun_meets
      (get_proc hpl "lpRunCyclesRun") hLoop hWD
    have hPrep := lpRunCyclesPrep_meets
      (get_proc hpl "lpRunCyclesPrep") hNode hEC hOffs
    exact lpRunCycles_meets_keep
      (get_proc hpl "lpRunCycles") hPrep hRun
  · refine ⟨_, get_proc hpl "lpRunCycles", fun x args => ?_⟩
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
  have hMain := bandPlanarPictureMod_sub_placed hpl (m := lpRunMainMod) (by mem_step)
  have hStripM := bandPlanarPictureMod_sub_placed hpl
    (m := lpRunStripMod ("sp:" ++ lpStripEntry)) (by mem_step)
  have hRectM := bandPlanarPictureMod_sub_placed hpl (m := lpRunRectMod) (by mem_step)
  have hRefM := bandPlanarPictureMod_sub_placed hpl (m := lpRunRefBandMod) (by mem_step)
  have hCycM := bandPlanarPictureMod_sub_placed hpl (m := lpRunCyclesMod) (by mem_step)
  have hGP := bandPlanarPictureMod_sub_placed hpl (m := lpGlueMod) (by mem_step)
  have hGB := bandPlanarPictureMod_sub_placed hpl (m := lcGlueBaseMod) (by mem_step)
  have hGC := bandPlanarPictureMod_sub_placed hpl (m := lcGlueChordsMod) (by mem_step)
  have hGSR := bandPlanarPictureMod_sub_placed hpl (m := lcGlueStripRectMod) (by mem_step)
  have hBSR := bandPlanarPictureMod_sub_placed hpl (m := bandStripRectMod) (by mem_step)
  have hBC := bandPlanarPictureMod_sub_placed hpl (m := bandCropMod) (by mem_step)
  have hBL := bandPlanarPictureMod_sub_placed hpl (m := bandLayersMod) (by mem_step)
  have hBR := bandPlanarPictureMod_sub_placed hpl (m := bandRectMod) (by mem_step)
  have hBP := bandPlanarPictureMod_sub_placed hpl (m := bandPasteMod) (by mem_step)
  have hLB := bandPlanarPictureMod_sub_placed hpl (m := bandLetterBuildMod) (by mem_step)
  have hSP : lpStripMod.Placed p (idx ∘ ("sp:" ++ ·)) :=
    placed_of_renameModule (bandPlanarPictureMod_sub_placed hpl
      (m := renameModule ("sp:" ++ ·) lpStripMod) (by mem_step))
  have hStrip := lpRunStripMod_meets (w := w) hStripM (lpStripMod_meets (w := w) hSP)
  have hRect := lpRunRectMod_meets_placed (w := w) hRectM hBSR hGSR hGB hGC hBC hBL hBR
  have hRef := lpRunRefBandMod_meets (w := w) hRefM hGP hGB hGC hBC hBL hBR hBP hLB
  have hCyc := lpPic_cyclesMod_meets_keep (w := w) hCycM hGP hGB hGC hBC hBL
  exact bandPlanarPictureRun_meets_pictureSpec
    (get_proc hMain "bandPlanarPictureRun")
    (get_proc hMain "lpRunMainStageAS")
    (get_proc hMain "lpRunMainStageB")
    (get_proc hMain "lpRunMainStageC")
    (get_proc hMain "lpRunMainStageD")
    hCrop hStrip hRect hRef hCyc hSH hPack

end MinorDecomp
