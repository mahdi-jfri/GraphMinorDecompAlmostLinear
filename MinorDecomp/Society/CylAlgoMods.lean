module

public import MinorDecomp.Society.CylMain
public import MinorDecomp.Society.DiskAlgo
public import MinorDecomp.Society.CompactAlgo
import MinorDecomp.Planarity.Program
import MinorDecomp.TreeDecomp.CountSort
import MinorDecomp.Wram.Module
import MinorDecomp.Wram.LinkAuto
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 8.1 (`Cylinder`) — Submodules and per-submodule `Meets` assembly

This file packages the word-RAM subroutines of **Lemma 8.1 (`Cylinder`)**
into five clean linkable submodules (with `"cyl_"`-prefixed names), proves their determinism
(`NoRand`), and proves per-submodule `Placed → Meets` assembly lemmas:

- `cylDiskAuxMod`: the five disk-helper routines reused by Claim 8.A's exterior rendition
  (`emitRimAndSpokes`, `filterRotEdges`, `filterRotLists`, `buildNextPrevOrig`, `diskBuildExpAdj`).
- `cylBasicMod`: relabeling (`CylRelabel`), empty-vortex distinguishing (`CylDistinguish`), and
  lift-array builders (`CylLiftArrays`).
- `cylCompTorsoMod`: relabeled component replacement (`CylCompactLift`) and clique-torso builder
  (`CylTorsoBuild`).
- `cylExtMod`: Claim 8.A two-hub exterior rendition pipeline (`CylExtBuild`, `CylExtEmit`,
  `CylExtStage1`, `CylExtStage2`).
- `cylMainMod`: top-level `cylMain`, the five miss stages (`cylMainMissA1`..`cylMainMissC`),
  `cylMainHit`, `cylRelabelSoc`, `cylRunExtRend`, `cylRunLift`, and the threshold tester `cylFits`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Planarity

/-! ## Submodules for `Cylinder` (all local names prefixed with `"cyl_"`) -/

/-- Five auxiliary disk-pipeline procedures reused by Claim 8.A's exterior rendition builder. -/
def cylDiskAuxMod : Module String := ⟨[
  ("cyl_emitRimAndSpokes", fun _ => emitRimAndSpokes),
  ("cyl_filterRotEdges", fun _ => filterRotEdges),
  ("cyl_filterRotLists", fun _ => filterRotLists),
  ("cyl_buildNextPrevOrig", fun _ => buildNextPrevOrig),
  ("cyl_buildExpAdj", fun idx =>
    diskBuildExpAdj (idx "dk_emitExpansionPairs") (idx "adjBuild"))
]⟩

/-- Relabeling, empty-vortex distinguishing, and lift-array submodule. -/
def cylBasicMod : Module String := ⟨[
  ("cyl_buildVertPerm", fun _ => buildVertPerm),
  ("cyl_relabelArr", fun _ => relabelArr),
  ("cyl_relabelGraph", fun idx => relabelGraphWram (idx "cyl_relabelArr")),
  ("cyl_relabelLab", fun _ => relabelLab),
  ("cyl_relabelCells", fun idx => relabelCells (idx "cyl_relabelArr") (idx "copy")),
  ("cyl_relabelRendition", fun idx =>
    relabelRenditionWram (idx "copy") (idx "cyl_relabelLab") (idx "cyl_relabelCells")),
  ("cyl_write4", fun _ => cylWrite4),
  ("cyl_writeFooter7", fun _ => cylWriteFooter7),
  ("cyl_copy4", fun idx => cylCopy4 (idx "copy") (idx "cyl_write4")),
  ("cyl_distAddLoop", fun idx => cylDistAddLoop (idx "cyl_copy4") (idx "cyl_writeFooter7")),
  ("cyl_distinguish", fun idx => cylDistinguish (idx "copy") (idx "cyl_distAddLoop")),
  ("cyl_markPrefix", fun _ => cylMarkPrefix),
  ("cyl_fillVal", fun _ => cylFillVal),
  ("cyl_emitOwnerVG", fun _ => cylEmitOwnerVG),
  ("cyl_emitOwnerEG", fun _ => cylEmitOwnerEG),
  ("cyl_emitPortsList", fun _ => cylEmitPortsList)
]⟩

/-- Relabeled component replacement (`CylCompactLift`) and clique-torso (`CylTorsoBuild`) submodule.
-/
def cylCompTorsoMod : Module String := ⟨[
  ("cyl_write10", fun _ => cylWrite10),
  ("cyl_compactOneStep", fun idx => cylCompactOneStep (idx "cmp_oneComp") (idx "cyl_fillVal")),
  ("cyl_compactLoop", fun idx => cylCompactLoop (idx "cyl_compactOneStep")),
  ("cyl_compactPhase1", fun idx =>
    cylCompactPhase1 (idx "cyl_markPrefix") (idx "incBuild") (idx "inducedSubgraph")
      (idx "cmp_buildEmbR") (idx "compOff")),
  ("cyl_compactEmitLift", fun idx =>
    cylCompactEmitLift (idx "copy") (idx "cyl_emitPortsList") (idx "cyl_emitOwnerVG")
      (idx "cyl_emitOwnerEG") (idx "cyl_write10")),
  ("cyl_compactInit", fun idx => cylCompactInit (idx "cmp_bucket") (idx "cmp_initOut")),
  ("cyl_compactRunLoop", fun idx => cylCompactRunLoop (idx "cyl_compactLoop")),
  ("cyl_compactPhase2", fun idx =>
    cylCompactPhase2 (idx "cyl_compactInit") (idx "cyl_compactRunLoop")),
  ("cyl_compactPhase23", fun idx =>
    cylCompactPhase23 (idx "cyl_compactPhase2") (idx "cyl_compactEmitLift")),
  ("cyl_compactOnRelab", fun idx =>
    cylCompactOnRelab (idx "cyl_compactPhase1") (idx "cyl_compactPhase23")),
  ("cyl_torsoOneStep", fun idx =>
    cylTorsoOneStep (idx "cmp_emitSmallClique") (idx "cyl_fillVal")),
  ("cyl_torsoLoop", fun idx => cylTorsoLoop (idx "cyl_torsoOneStep")),
  ("cyl_torsoPhase2", fun idx =>
    cylTorsoPhase2 (idx "copy") (idx "cyl_torsoLoop") (idx "cyl_compactEmitLift")),
  ("cyl_torsoBuild", fun idx =>
    cylTorsoBuild (idx "cyl_compactPhase1") (idx "cyl_torsoPhase2")),
  ("cyl_emitPadSociety", fun idx => cylEmitPadSociety (idx "copy"))
]⟩

/-- Claim 8.A two-hub exterior rendition submodule (`CylExtBuild`, `CylExtEmit`, `CylExtStage1`,
`CylExtStage2`). -/
def cylExtMod : Module String := ⟨[
  ("cyl_filterLtAndMark", fun _ => cylFilterLtAndMark),
  ("cyl_buildExtMarks", fun _ => cylBuildExtMarks),
  ("cyl_emitExtEdges", fun _ => cylEmitExtEdges),
  ("cyl_emitExtRaw", fun idx =>
    cylEmitExtRaw (idx "cyl_emitExtEdges") (idx "cyl_emitRimAndSpokes")),
  ("cyl_planarityAndFilter", fun idx =>
    cylPlanarityAndFilter (idx "planarityEntry") (idx "cyl_filterRotEdges")
      (idx "cyl_filterRotLists") (idx "cyl_buildNextPrevOrig")),
  ("cyl_findOuterRim", fun idx => cylFindOuterRim (idx "dk_evenStep")),
  ("cyl_findRimDart", fun _ => cylFindRimDart),
  ("cyl_findInnerRim", fun idx =>
    cylFindInnerRim (idx "cyl_findRimDart") (idx "dk_evenStep")),
  ("cyl_buildExtNonLoops", fun _ => cylBuildExtNonLoops),
  ("cyl_extractC2Darts", fun _ => cylExtractC2Darts),
  ("cyl_extractLoopDarts", fun _ => cylExtractLoopDarts),
  ("cyl_computeFlag", fun _ => cylComputeFlag),
  ("cyl_emitMapAndFlags", fun idx =>
    cylEmitMapAndFlags (idx "dk_emitPosRotNodeMap") (idx "cyl_computeFlag")),
  ("cyl_expandRotCore", fun idx =>
    cylExpandRotCore (idx "dk_buildExpandedRot") (idx "cyl_buildNextPrevOrig")),
  ("cyl_expandRot", fun idx =>
    cylExpandRot (idx "cyl_buildExpAdj") (idx "cyl_expandRotCore")),
  ("cyl_expandAndMap", fun idx =>
    cylExpandAndMap (idx "cyl_expandRot") (idx "cyl_emitMapAndFlags")),
  ("cyl_emitDigonCells", fun _ => cylEmitDigonCells),
  ("cyl_emitLoopCells", fun _ => cylEmitLoopCells),
  ("cyl_emitVortexCell", fun idx => cylEmitVortexCell (idx "copy")),
  ("cyl_emitDigLoop", fun idx =>
    cylEmitDigLoop (idx "cyl_emitDigonCells") (idx "cyl_emitLoopCells")),
  ("cyl_emitAllCells", fun idx =>
    cylEmitAllCells (idx "cyl_emitVortexCell") (idx "cyl_emitDigLoop")),
  ("cyl_compactMarks", fun _ => cylCompactMarks),
  ("cyl_extPrep", fun idx =>
    cylExtPrep (idx "cyl_filterLtAndMark") (idx "cyl_buildExtMarks")
      (idx "cyl_compactMarks") (idx "cyl_emitExtRaw")),
  ("cyl_extShadow", fun idx => cylExtShadow (idx "incBuild") (idx "simpleShadow")),
  ("cyl_extPlanarCore", fun idx =>
    cylExtPlanarCore (idx "incBuild") (idx "cyl_planarityAndFilter")),
  ("cyl_extPlanarA", fun idx =>
    cylExtPlanarA (idx "cyl_extShadow") (idx "cyl_extPlanarCore")),
  ("cyl_markOuterFromPack", fun idx => cylMarkOuterFromPack (idx "dk_markOuterEven")),
  ("cyl_extPlanarB", fun idx =>
    cylExtPlanarB (idx "cyl_findOuterRim") (idx "cyl_markOuterFromPack")
      (idx "cyl_findInnerRim")),
  ("cyl_extPlanarAB", fun idx =>
    cylExtPlanarAB (idx "cyl_extPlanarA") (idx "cyl_extPlanarB")),
  ("cyl_readEhLen", fun _ => cylReadEhLen),
  ("cyl_extStage1A", fun idx =>
    cylExtStage1A (idx "cyl_readEhLen") (idx "cyl_extPrep")),
  ("cyl_extStage1BCall", fun idx => cylExtStage1BCall (idx "cyl_extPlanarAB")),
  ("cyl_extStage1B", fun idx => cylExtStage1B (idx "cyl_extStage1BCall")),
  ("cyl_extStage1", fun idx =>
    cylExtStage1 (idx "cyl_extStage1A") (idx "cyl_extStage1B")),
  ("cyl_extEmitRecs2", fun idx =>
    cylExtEmitRecs2 (idx "cyl_buildExtNonLoops") (idx "dk_emitDart2Recs")
      (idx "dk_emitEdge2Recs")),
  ("cyl_extRecs2", fun idx =>
    cylExtRecs2 (idx "cyl_extEmitRecs2") (idx "dk_sortRecs2")),
  ("cyl_extListsA", fun idx =>
    cylExtListsA (idx "cyl_extractC2Darts") (idx "dk_appendBufDarts")),
  ("cyl_extLists", fun idx =>
    cylExtLists (idx "cyl_extListsA") (idx "cyl_extractLoopDarts")
      (idx "dk_computeParEnter")),
  ("cyl_extStage2A", fun idx =>
    cylExtStage2A (idx "cyl_extRecs2") (idx "cyl_extLists")),
  ("cyl_extS2InitA", fun idx => cylExtS2InitA (idx "cyl_readEhLen")),
  ("cyl_extS2InitB", fun _ => cylExtS2InitB),
  ("cyl_extS2RunA", fun idx => cylExtS2RunA (idx "cyl_extStage2A")),
  ("cyl_extS2RunB", fun idx => cylExtS2RunB (idx "cyl_expandAndMap")),
  ("cyl_extS2RunC", fun idx => cylExtS2RunC (idx "cyl_emitAllCells")),
  ("cyl_extStage2", fun idx =>
    cylExtStage2 (idx "cyl_extS2InitA") (idx "cyl_extS2InitB") (idx "cyl_extS2RunA")
      (idx "cyl_extS2RunB") (idx "cyl_extS2RunC")),
  ("cyl_buildExtRend", fun idx =>
    cylBuildExteriorRendition (idx "cyl_readEhLen") (idx "cyl_extStage1") (idx "cyl_extStage2"))
]⟩

/-- Top-level stages, `cylFits`, and `cylMain` submodule. -/
def cylMainMod (diskName rimName leanFitsName rmFitsName rmBoundName rimFitsName : String) :
    Module String := ⟨[
  ("cyl_relabelSoc", fun idx =>
    cylRelabelSoc (idx "cyl_buildVertPerm") (idx "cyl_relabelGraph") (idx "cyl_relabelArr")),
  ("cyl_extLayout", fun _ => cylExtLayout),
  ("cyl_runExtRend", fun idx => cylRunExtRend (idx "cyl_extLayout") (idx "cyl_buildExtRend")),
  ("cyl_runLift", fun idx => cylRunLift (idx "lift_main") (idx "cyl_relabelRendition")),
  ("cyl_mainHit", fun idx => cylMainHit (idx "cyl_distinguish")),
  ("cyl_fitsRmLoop", fun idx => cylFitsRmLoop (idx rmFitsName)),
  ("cyl_fitsComputeM", fun idx => cylFitsComputeM (idx rmBoundName)),
  ("cyl_fitsTail", fun idx => cylFitsTail (idx "cyl_fitsComputeM") (idx rimFitsName)),
  ("cyl_fits", fun idx =>
    cylFits (idx leanFitsName) (idx "cyl_fitsRmLoop") (idx "cyl_fitsTail")),
  ("cyl_missA1", fun idx =>
    cylMainMissA1 (idx "lb_main") (idx "cyl_relabelSoc") (idx "cyl_fitsComputeM")),
  ("cyl_missA2b", fun idx => cylMainMissA2b (idx "cyl_emitPadSociety") (idx diskName)),
  ("cyl_missA2", fun idx => cylMainMissA2 (idx "cyl_compactOnRelab") (idx "cyl_missA2b")),
  ("cyl_missB1", fun idx =>
    cylMainMissB1 (idx "cyl_relabelSoc") (idx "cyl_torsoBuild") (idx "cyl_emitPadSociety")),
  ("cyl_missB2", fun idx => cylMainMissB2 (idx rimName) (idx "cyl_runExtRend")),
  ("cyl_missC1", fun idx => cylMainMissC1 (idx "cyl_runLift")),
  ("cyl_missC2", fun idx => cylMainMissC2 (idx "cyl_runLift")),
  ("cyl_missC", fun idx => cylMainMissC (idx "cyl_missC1") (idx "cyl_missC2")),
  ("cyl_main", fun idx =>
    cylMain (idx diskName) (idx "cyl_mainHit") (idx "cyl_missA1") (idx "cyl_missA2")
      (idx "cyl_missB1") (idx "cyl_missB2") (idx "cyl_missC"))
]⟩

/-! ## Determinism (`NoRand`) for each submodule -/

theorem cylDiskAuxMod_noRand : cylDiskAuxMod.NoRand := by unfold cylDiskAuxMod; wram_no_rand
theorem cylBasicMod_noRand : cylBasicMod.NoRand := by unfold cylBasicMod; wram_no_rand
theorem cylCompTorsoMod_noRand : cylCompTorsoMod.NoRand := by unfold cylCompTorsoMod; wram_no_rand
theorem cylExtMod_noRand : cylExtMod.NoRand := by unfold cylExtMod; wram_no_rand
theorem cylMainMod_noRand (a b c d e f : String) : (cylMainMod a b c d e f).NoRand := by
  unfold cylMainMod; wram_no_rand

/-! ## Per-submodule `Placed → Meets` lemmas -/

theorem cylBasicMod_placed_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hp : cylBasicMod.Placed p idx) (hcopy : Meets w p (idx "copy") ((copySpec w).withCost fun x _ => 17 * x.1.length + 10)) :
    Meets w p (idx "cyl_buildVertPerm") ((buildVertPermSpec w).withCost fun M _ => 130 * M.length + 80) ∧
    Meets w p (idx "cyl_relabelArr") ((relabelArrSpec w).withCost fun x _ => 40 * x.1.length + 30) ∧
    Meets w p (idx "cyl_relabelGraph") ((relabelGraphSpec w).withCost fun x _ => 110 * x.1.m + 100) ∧
    Meets w p (idx "cyl_relabelRendition") ((relabelRenditionSpec w).withCost fun x _ => 150 * x.1.encode.length + 280) ∧
    Meets w p (idx "cyl_distinguish") ((cylDistinguishSpec w).withCost fun x _ => 30 * x.2.encode.length + 700) ∧
    Meets w p (idx "cyl_markPrefix") ((cylMarkPrefixSpec w).withCost fun x _ => 45 * x.2 + 50) ∧
    Meets w p (idx "cyl_fillVal") ((cylFillValSpec w).withCost fun x _ => 25 * (x.2.2.1 - x.2.1) + 20) ∧
    Meets w p (idx "cyl_emitOwnerVG") ((cylEmitOwnerVGSpec w).withCost fun x _ => 45 * x.1.length + 25) ∧
    Meets w p (idx "cyl_emitOwnerEG") ((cylEmitOwnerEGSpec w).withCost fun x _ => 85 * x.1.m + 25) ∧
    Meets w p (idx "cyl_emitPortsList") ((cylEmitPortsListSpec w).withCost fun x _ => 100 * x.1 + 45 * start x.2 x.1 + 60) := by
  have hperm := buildVertPerm_meets (w := w) (get_proc hp "cyl_buildVertPerm")
  have hrelA := relabelArr_meets (w := w) (get_proc hp "cyl_relabelArr")
  have hrelG := relabelGraphWram_meets (get_proc hp "cyl_relabelGraph") hrelA
  have hrelL := relabelLab_meets (w := w) (get_proc hp "cyl_relabelLab")
  have hrelC := relabelCells_meets (get_proc hp "cyl_relabelCells") hrelA hcopy
  have hrelR := relabelRenditionWram_meets (get_proc hp "cyl_relabelRendition") hcopy hrelL hrelC
  have hw4 := cylWrite4_meets (w := w) (get_proc hp "cyl_write4")
  have hwf7 := cylWriteFooter7_meets (w := w) (get_proc hp "cyl_writeFooter7")
  have hcp4 := cylCopy4_meets (get_proc hp "cyl_copy4") hcopy hw4
  have haddL := cylDistAddLoop_meets (get_proc hp "cyl_distAddLoop") hcp4 hwf7
  have hdist := cylDistinguish_meets (get_proc hp "cyl_distinguish") hcopy haddL
  have hmk := cylMarkPrefix_meets (w := w) (get_proc hp "cyl_markPrefix")
  have hfv := cylFillVal_meets (w := w) (get_proc hp "cyl_fillVal")
  have hovg := cylEmitOwnerVG_meets (w := w) (get_proc hp "cyl_emitOwnerVG")
  have hoeg := cylEmitOwnerEG_meets (w := w) (get_proc hp "cyl_emitOwnerEG")
  have hpts := cylEmitPortsList_meets (w := w) (get_proc hp "cyl_emitPortsList")
  exact ⟨hperm, hrelA, hrelG, hrelR, hdist, hmk, hfv, hovg, hoeg, hpts⟩

theorem cylCompTorsoMod_placed_meets {w : ℕ} {m_rm : ℕ → ℕ} {T_rm : ℕ × ℕ → ℕ → ℕ}
    (hT_rm : AlmostLinear T_rm)
    {p : Program} {idx : String → ℕ}
    (hp : cylCompTorsoMod.Placed p idx)
    (hcopy : Meets w p (idx "copy") ((copySpec w).withCost fun x _ => 17 * x.1.length + 10))
    (hinc : Meets w p (idx "incBuild") ((Wram.incBuildSpec w).withCost fun x _ => Wram.incBuildCost x.1.n x.1.m))
    (hind : Meets w p (idx "inducedSubgraph") ((Wram.inducedSubgraphSpec w).withCost fun x _ => Wram.inducedSubgraphCost x.1.n x.1.m))
    (hoff : Meets w p (idx "compOff") ((Wram.compOffSpec w).withCost fun x _ => Wram.compOffCost x.1.n x.1.m))
    (hemb : Meets w p (idx "cmp_buildEmbR") ((buildEmbRSpec w).withCost fun x _ => 40 * x.1.length + 20))
    (hbkt : Meets w p (idx "cmp_bucket") (compactBucketSpec w))
    (hinitOut : ∀ M, Meets w p (idx "cmp_initOut") (compactInitOutSpec w M))
    (hone : ∀ k, Meets w p (idx "cmp_oneComp") (compactOneCompSpec w k m_rm T_rm))
    (hclq : Meets w p (idx "cmp_emitSmallClique") ((emitSmallCliqueSpec w).withCost fun x _ =>
      75 * (x.2.1 x.2.2.2.1).length * (x.2.1 x.2.2.2.1).length + 65 * (x.2.1 x.2.2.2.1).length + 35))
    (hmk : Meets w p (idx "cyl_markPrefix") ((cylMarkPrefixSpec w).withCost fun x _ => 45 * x.2 + 50))
    (hfv : Meets w p (idx "cyl_fillVal") ((cylFillValSpec w).withCost fun x _ => 25 * (x.2.2.1 - x.2.1) + 20))
    (hovg : Meets w p (idx "cyl_emitOwnerVG") ((cylEmitOwnerVGSpec w).withCost fun x _ => 45 * x.1.length + 25))
    (hoeg : Meets w p (idx "cyl_emitOwnerEG") ((cylEmitOwnerEGSpec w).withCost fun x _ => 85 * x.1.m + 25))
    (hpts : Meets w p (idx "cyl_emitPortsList") ((cylEmitPortsListSpec w).withCost fun x _ => 100 * x.1 + 45 * start x.2 x.1 + 60)) :
    Meets w p (idx "cyl_compactOnRelab") (cylCompactOnRelabSpec w m_rm T_rm) ∧
    Meets w p (idx "cyl_torsoBuild") (cylTorsoBuildSpec w) ∧
    Meets w p (idx "cyl_emitPadSociety") (cylEmitPadSocietySpec w) := by
  have hw10 := cylWrite10_meets (w := w) (get_proc hp "cyl_write10")
  have hph1 := cylCompactPhase1_meets (get_proc hp "cyl_compactPhase1") hmk hinc hind hemb hoff
  have hemitLift := cylCompactEmitLift_meets (get_proc hp "cyl_compactEmitLift") hcopy hpts hovg hoeg hw10
  have hph23 : ∀ k, Meets w p (idx "cyl_compactPhase23")
      (cylCompactPhase23Spec w k m_rm (compactOrderBound m_rm k) T_rm) := fun k => by
    have hstep := cylCompactOneStep_meets (get_proc hp "cyl_compactOneStep") (hone k) hfv
    have hloop := cylCompactLoop_meets (get_proc hp "cyl_compactLoop") hstep
    have hinit := cylCompactInit_meets (get_proc hp "cyl_compactInit") hbkt (hinitOut (compactOrderBound m_rm k))
    have hrunL := cylCompactRunLoop_meets (get_proc hp "cyl_compactRunLoop") hloop
    have hph2 := cylCompactPhase2_meets (get_proc hp "cyl_compactPhase2") hinit hrunL
    exact cylCompactPhase23_meets (get_proc hp "cyl_compactPhase23") hph2 hemitLift
  have hcompRel := cylCompactOnRelab_meets hT_rm (get_proc hp "cyl_compactOnRelab") hph1 hph23
  have htStep := cylTorsoOneStep_meets (get_proc hp "cyl_torsoOneStep") hclq
    (hfv.withCost_mono fun _ _ => by wr_omega)
  have htLoop := cylTorsoLoop_meets (get_proc hp "cyl_torsoLoop") htStep
  have htPh2 := cylTorsoPhase2_meets (get_proc hp "cyl_torsoPhase2") hcopy htLoop hemitLift
  have htorso := cylTorsoBuild_meets (get_proc hp "cyl_torsoBuild") hph1 htPh2
  have hemitPad := cylEmitPadSociety_meets (get_proc hp "cyl_emitPadSociety") hcopy
  exact ⟨hcompRel, htorso, hemitPad⟩

theorem cylExtMod_placed_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hp : cylExtMod.Placed p idx) (hAux : cylDiskAuxMod.Placed p idx)
    (hMap : diskMapMod.Placed p idx) (hRecs : diskRecsMod.Placed p idx)
    (hcopy : Meets w p (idx "copy") ((copySpec w).withCost fun x _ => 17 * x.1.length + 10))
    (hadj : Meets w p (idx "adjBuild") ((adjBuildSpec w).withCost fun x _ => adjBuildCost x.1 x.2.1.length))
    (hcs : Meets w p (idx "countSortRec") ((countSortRecSpec w).withCost fun x _ => countSortRecCost x.1 x.2.1 x.2.2.2.1.length))
    (hinc : Meets w p (idx "incBuild") ((Wram.incBuildSpec w).withCost fun x _ => Wram.incBuildCost x.1.n x.1.m))
    (hshad : Meets w p (idx "simpleShadow") ((Wram.simpleShadowSpec w).withCost fun x _ => Wram.simpleShadowCost x.1.n x.1.m))
    (hplan : Meets w p (idx "planarityEntry") ((planaritySpec w).withCost fun G _ => 7500 * (G.n + G.m + 1))) :
    Meets w p (idx "cyl_buildExtRend") ((cylBuildExteriorRenditionSpec w).withCost fun x _ =>
      let (T, Ω_T, _, _, A_pad) := x
      let capE := T.m + 2 * Ω_T.length + 2 * A_pad.rim.length
      13500 * T.n + 21800 * capE + 6300 * T.m +
        110 * (A_pad.rim.length + A_pad.insideVerts.length + A_pad.insideEdges.length) + 41000) := by
  -- Shared `diskMapMod`, `diskRecsMod`, `cylDiskAuxMod` witnesses
  have hstep := evenStep_meets (w := w) (get_proc hMap "dk_evenStep")
  have hmkOut := markOuterEven_meets (get_proc hMap "dk_markOuterEven") hstep
  have hparEnt := computeParEnter_meets (w := w) (get_proc hMap "dk_computeParEnter")
  have hexpP := emitExpansionPairs_meets (w := w) (get_proc hMap "dk_emitExpansionPairs")
  have hloopD := emitLoopDarts_meets (w := w) (get_proc hMap "dk_emitLoopDarts")
  have hcpAdj := copyAdjSlice_meets (w := w) (get_proc hMap "dk_copyAdjSlice")
  have hexpD := emitDartExpansion_meets (get_proc hMap "dk_emitDartExpansion") hcpAdj hloopD
  have hexpRot := buildExpandedRot_meets (get_proc hMap "dk_buildExpandedRot") hexpD
  have ht02 := emitPosRotT0T2_meets (w := w) (get_proc hMap "dk_emitPosRotT0T2")
  have ht1 := emitPosRotT1_meets (w := w) (get_proc hMap "dk_emitPosRotT1")
  have hlab := emitPosRotLab_meets (w := w) (get_proc hMap "dk_emitPosRotLab")
  have hemitMap := emitPosRotNodeMap_meets (get_proc hMap "dk_emitPosRotNodeMap") ht02 ht1 hlab
  have hd2 := emitDart2Recs_meets (w := w) (get_proc hRecs "dk_emitDart2Recs")
  have he2 := emitEdge2Recs_meets (w := w) (get_proc hRecs "dk_emitEdge2Recs")
  have hs2 := sortRecs2_meets (get_proc hRecs "dk_sortRecs2") hcs
  have hbuf := appendBufDarts_meets (w := w) (get_proc hRecs "dk_appendBufDarts")
  have hrimS := emitRimAndSpokes_meets (w := w) (get_proc hAux "cyl_emitRimAndSpokes")
  have hfe := filterRotEdges_meets (w := w) (get_proc hAux "cyl_filterRotEdges")
  have hfl := filterRotLists_meets (w := w) (get_proc hAux "cyl_filterRotLists")
  have hbld := buildNextPrevOrig_meets (w := w) (get_proc hAux "cyl_buildNextPrevOrig")
  have hexpAdj := diskBuildExpAdj_meets (get_proc hAux "cyl_buildExpAdj") hexpP hadj
  -- `CylExtBuild`
  have hfilt := cylFilterLtAndMark_meets (w := w) (get_proc hp "cyl_filterLtAndMark")
  have hmarks := cylBuildExtMarks_meets (w := w) (get_proc hp "cyl_buildExtMarks")
  have hextE := cylEmitExtEdges_meets (w := w) (get_proc hp "cyl_emitExtEdges")
  have hextR := cylEmitExtRaw_meets (get_proc hp "cyl_emitExtRaw") hextE hrimS
  have hpf := cylPlanarityAndFilter_meets (get_proc hp "cyl_planarityAndFilter") hplan hfe hfl hbld
  have houtR := cylFindOuterRim_meets (get_proc hp "cyl_findOuterRim") hstep
  have hdart := cylFindRimDart_meets (w := w) (get_proc hp "cyl_findRimDart")
  have hinR := cylFindInnerRim_meets (get_proc hp "cyl_findInnerRim") hdart hstep
  -- `CylExtEmit`
  have hnl := cylBuildExtNonLoops_meets (w := w) (get_proc hp "cyl_buildExtNonLoops")
  have hc2d := cylExtractC2Darts_meets (w := w) (get_proc hp "cyl_extractC2Darts")
  have hld := cylExtractLoopDarts_meets (w := w) (get_proc hp "cyl_extractLoopDarts")
  have hflg := cylComputeFlag_meets (w := w) (get_proc hp "cyl_computeFlag")
  have hmf := cylEmitMapAndFlags_meets (get_proc hp "cyl_emitMapAndFlags") hemitMap hflg
  have herC := cylExpandRotCore_meets (get_proc hp "cyl_expandRotCore") hexpRot hbld
  have her := cylExpandRot_meets (get_proc hp "cyl_expandRot") hexpAdj herC
  have heam := cylExpandAndMap_meets (get_proc hp "cyl_expandAndMap") her hmf
  have hdig := cylEmitDigonCells_meets (w := w) (get_proc hp "cyl_emitDigonCells")
  have hlc := cylEmitLoopCells_meets (w := w) (get_proc hp "cyl_emitLoopCells")
  have hvc := cylEmitVortexCell_meets (get_proc hp "cyl_emitVortexCell") hcopy
  have hdl := cylEmitDigLoop_meets (get_proc hp "cyl_emitDigLoop") hdig hlc
  have hac := cylEmitAllCells_meets (get_proc hp "cyl_emitAllCells") hvc hdl
  -- `CylExtStage1`
  have hcm := cylCompactMarks_meets (w := w) (get_proc hp "cyl_compactMarks")
  have hprep := cylExtPrep_meets (get_proc hp "cyl_extPrep") hfilt hmarks hcm hextR
  have hsh := cylExtShadow_meets (get_proc hp "cyl_extShadow") hinc hshad
  have hpc := cylExtPlanarCore_meets (get_proc hp "cyl_extPlanarCore") hinc hpf
  have hpa := cylExtPlanarA_meets (get_proc hp "cyl_extPlanarA") hsh hpc
  have hmp := cylMarkOuterFromPack_meets (get_proc hp "cyl_markOuterFromPack") hmkOut
  have hpb := cylExtPlanarB_meets (get_proc hp "cyl_extPlanarB") houtR hmp hinR
  have hpab := cylExtPlanarAB_meets (get_proc hp "cyl_extPlanarAB") hpa hpb
  have hreh := cylReadEhLen_meets (w := w) (get_proc hp "cyl_readEhLen")
  have hs1a := cylExtStage1A_meets (get_proc hp "cyl_extStage1A") hreh hprep
  have hs1bc := cylExtStage1BCall_meets (get_proc hp "cyl_extStage1BCall") hpab
  have hs1b := cylExtStage1B_meets (get_proc hp "cyl_extStage1B") hs1bc
  have hs1 := cylExtStage1_meets (get_proc hp "cyl_extStage1") hs1a hs1b
  -- `CylExtStage2`
  have her2 := cylExtEmitRecs2_meets (get_proc hp "cyl_extEmitRecs2") hnl hd2 he2
  have hr2 := cylExtRecs2_meets (get_proc hp "cyl_extRecs2") her2 hs2
  have hla := cylExtListsA_meets (get_proc hp "cyl_extListsA") hc2d hbuf
  have hl := cylExtLists_meets (get_proc hp "cyl_extLists") hla hld hparEnt
  have hs2a := cylExtStage2A_meets (get_proc hp "cyl_extStage2A") hr2 hl
  have hiA := cylExtS2InitA_meets (get_proc hp "cyl_extS2InitA") hreh
  have hiB := cylExtS2InitB_meets (w := w) (get_proc hp "cyl_extS2InitB")
  have hrA := cylExtS2RunA_meets (get_proc hp "cyl_extS2RunA") hs2a
  have hrB := cylExtS2RunB_meets (get_proc hp "cyl_extS2RunB") heam
  have hrC := cylExtS2RunC_meets (get_proc hp "cyl_extS2RunC") hac
  have hs2' := cylExtStage2_meets (get_proc hp "cyl_extStage2") hiA hiB hrA hrB hrC
  exact cylBuildExteriorRendition_meets (get_proc hp "cyl_buildExtRend") hreh hs1 hs2'

end MinorDecomp
