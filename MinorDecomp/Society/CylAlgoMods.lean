module

public import MinorDecomp.Society.CylMain
public import MinorDecomp.Society.DiskAlgo
public import MinorDecomp.Society.CompactAlgo
import MinorDecomp.Planarity.Program
import MinorDecomp.TreeDecomp.CountSort
import MinorDecomp.Wram.Module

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

/-! ## Cost monotonicity helper -/

theorem cyl_meets_cost_mono {α : Type*} {w : ℕ} {p : Program} {f : ℕ} {S : Spec α}
    {c₁ c₂ : α → List ℕ → ℕ} (hle : ∀ x args, c₁ x args ≤ c₂ x args)
    (h : Meets w p f (S.withCost c₁)) :
    Meets w p f (S.withCost c₂) := by
  refine h.conseq (fun x args => ?_) (fun _ _ _ => Assn.le_mul_gc _)
  dsimp only [Spec.withCost]
  have h1 : ($ (c₂ x args : ℤ) : Assn) =
      $ (c₁ x args : ℤ) * $ ((c₂ x args - c₁ x args : ℕ) : ℤ) := by
    rw [← Assn.credits_add]; congr 1
    have := hle x args; wr_omega
  have hgc : ($ ((c₂ x args - c₁ x args : ℕ) : ℤ) : Assn) ≤ Assn.gc :=
    fun _ _ ⟨_, hc⟩ => hc ▸ Int.natCast_nonneg _
  rw [h1, ← mul_assoc]
  exact Assn.mul_le_mul_of_le le_rfl hgc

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
  have hperm := buildVertPerm_meets (w := w)
    (hp.get (n := "cyl_buildVertPerm") (b := fun _ => buildVertPerm) (by simp [cylBasicMod]))
  have hrelA := relabelArr_meets (w := w)
    (hp.get (n := "cyl_relabelArr") (b := fun _ => relabelArr) (by simp [cylBasicMod]))
  have hrelG := relabelGraphWram_meets
    (hp.get (n := "cyl_relabelGraph") (b := fun idx => relabelGraphWram (idx "cyl_relabelArr"))
      (by simp [cylBasicMod])) hrelA
  have hrelL := relabelLab_meets (w := w)
    (hp.get (n := "cyl_relabelLab") (b := fun _ => relabelLab) (by simp [cylBasicMod]))
  have hrelC := relabelCells_meets
    (hp.get (n := "cyl_relabelCells") (b := fun idx => relabelCells (idx "cyl_relabelArr") (idx "copy"))
      (by simp [cylBasicMod])) hrelA hcopy
  have hrelR := relabelRenditionWram_meets
    (hp.get (n := "cyl_relabelRendition")
      (b := fun idx => relabelRenditionWram (idx "copy") (idx "cyl_relabelLab") (idx "cyl_relabelCells"))
      (by simp [cylBasicMod])) hcopy hrelL hrelC
  have hw4 := cylWrite4_meets (w := w)
    (hp.get (n := "cyl_write4") (b := fun _ => cylWrite4) (by simp [cylBasicMod]))
  have hwf7 := cylWriteFooter7_meets (w := w)
    (hp.get (n := "cyl_writeFooter7") (b := fun _ => cylWriteFooter7) (by simp [cylBasicMod]))
  have hcp4 := cylCopy4_meets
    (hp.get (n := "cyl_copy4") (b := fun idx => cylCopy4 (idx "copy") (idx "cyl_write4"))
      (by simp [cylBasicMod])) hcopy hw4
  have haddL := cylDistAddLoop_meets
    (hp.get (n := "cyl_distAddLoop") (b := fun idx => cylDistAddLoop (idx "cyl_copy4") (idx "cyl_writeFooter7"))
      (by simp [cylBasicMod])) hcp4 hwf7
  have hdist := cylDistinguish_meets
    (hp.get (n := "cyl_distinguish") (b := fun idx => cylDistinguish (idx "copy") (idx "cyl_distAddLoop"))
      (by simp [cylBasicMod])) hcopy haddL
  have hmk := cylMarkPrefix_meets (w := w)
    (hp.get (n := "cyl_markPrefix") (b := fun _ => cylMarkPrefix) (by simp [cylBasicMod]))
  have hfv := cylFillVal_meets (w := w)
    (hp.get (n := "cyl_fillVal") (b := fun _ => cylFillVal) (by simp [cylBasicMod]))
  have hovg := cylEmitOwnerVG_meets (w := w)
    (hp.get (n := "cyl_emitOwnerVG") (b := fun _ => cylEmitOwnerVG) (by simp [cylBasicMod]))
  have hoeg := cylEmitOwnerEG_meets (w := w)
    (hp.get (n := "cyl_emitOwnerEG") (b := fun _ => cylEmitOwnerEG) (by simp [cylBasicMod]))
  have hpts := cylEmitPortsList_meets (w := w)
    (hp.get (n := "cyl_emitPortsList") (b := fun _ => cylEmitPortsList) (by simp [cylBasicMod]))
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
  have hw10 := cylWrite10_meets (w := w)
    (hp.get (n := "cyl_write10") (b := fun _ => cylWrite10) (by simp [cylCompTorsoMod]))
  have hph1 := cylCompactPhase1_meets
    (hp.get (n := "cyl_compactPhase1")
      (b := fun idx => cylCompactPhase1 (idx "cyl_markPrefix") (idx "incBuild")
        (idx "inducedSubgraph") (idx "cmp_buildEmbR") (idx "compOff"))
      (by simp [cylCompTorsoMod])) hmk hinc hind hemb hoff
  have hemitLift := cylCompactEmitLift_meets
    (hp.get (n := "cyl_compactEmitLift")
      (b := fun idx => cylCompactEmitLift (idx "copy") (idx "cyl_emitPortsList")
        (idx "cyl_emitOwnerVG") (idx "cyl_emitOwnerEG") (idx "cyl_write10"))
      (by simp [cylCompTorsoMod])) hcopy hpts hovg hoeg hw10
  have hph23 : ∀ k, Meets w p (idx "cyl_compactPhase23")
      (cylCompactPhase23Spec w k m_rm (compactOrderBound m_rm k) T_rm) := fun k => by
    have hstep := cylCompactOneStep_meets
      (hp.get (n := "cyl_compactOneStep")
        (b := fun idx => cylCompactOneStep (idx "cmp_oneComp") (idx "cyl_fillVal"))
        (by simp [cylCompTorsoMod])) (hone k) hfv
    have hloop := cylCompactLoop_meets
      (hp.get (n := "cyl_compactLoop") (b := fun idx => cylCompactLoop (idx "cyl_compactOneStep"))
        (by simp [cylCompTorsoMod])) hstep
    have hinit := cylCompactInit_meets
      (hp.get (n := "cyl_compactInit")
        (b := fun idx => cylCompactInit (idx "cmp_bucket") (idx "cmp_initOut"))
        (by simp [cylCompTorsoMod])) hbkt (hinitOut (compactOrderBound m_rm k))
    have hrunL := cylCompactRunLoop_meets
      (hp.get (n := "cyl_compactRunLoop") (b := fun idx => cylCompactRunLoop (idx "cyl_compactLoop"))
        (by simp [cylCompTorsoMod])) hloop
    have hph2 := cylCompactPhase2_meets
      (hp.get (n := "cyl_compactPhase2")
        (b := fun idx => cylCompactPhase2 (idx "cyl_compactInit") (idx "cyl_compactRunLoop"))
        (by simp [cylCompTorsoMod])) hinit hrunL
    exact cylCompactPhase23_meets
      (hp.get (n := "cyl_compactPhase23")
        (b := fun idx => cylCompactPhase23 (idx "cyl_compactPhase2") (idx "cyl_compactEmitLift"))
        (by simp [cylCompTorsoMod])) hph2 hemitLift
  have hcompRel := cylCompactOnRelab_meets hT_rm
    (hp.get (n := "cyl_compactOnRelab")
      (b := fun idx => cylCompactOnRelab (idx "cyl_compactPhase1") (idx "cyl_compactPhase23"))
      (by simp [cylCompTorsoMod])) hph1 hph23
  have htStep := cylTorsoOneStep_meets
    (hp.get (n := "cyl_torsoOneStep")
      (b := fun idx => cylTorsoOneStep (idx "cmp_emitSmallClique") (idx "cyl_fillVal"))
      (by simp [cylCompTorsoMod])) hclq (cyl_meets_cost_mono (fun _ _ => by wr_omega) hfv)
  have htLoop := cylTorsoLoop_meets
    (hp.get (n := "cyl_torsoLoop") (b := fun idx => cylTorsoLoop (idx "cyl_torsoOneStep"))
      (by simp [cylCompTorsoMod])) htStep
  have htPh2 := cylTorsoPhase2_meets
    (hp.get (n := "cyl_torsoPhase2")
      (b := fun idx => cylTorsoPhase2 (idx "copy") (idx "cyl_torsoLoop") (idx "cyl_compactEmitLift"))
      (by simp [cylCompTorsoMod])) hcopy htLoop hemitLift
  have htorso := cylTorsoBuild_meets
    (hp.get (n := "cyl_torsoBuild")
      (b := fun idx => cylTorsoBuild (idx "cyl_compactPhase1") (idx "cyl_torsoPhase2"))
      (by simp [cylCompTorsoMod])) hph1 htPh2
  have hemitPad := cylEmitPadSociety_meets
    (hp.get (n := "cyl_emitPadSociety") (b := fun idx => cylEmitPadSociety (idx "copy"))
      (by simp [cylCompTorsoMod])) hcopy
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
  have hstep := evenStep_meets (w := w) (hMap.get (n := "dk_evenStep") (b := fun _ => evenStep) (by simp [diskMapMod]))
  have hmkOut := markOuterEven_meets (hMap.get (n := "dk_markOuterEven") (b := fun idx => markOuterEven (idx "dk_evenStep")) (by simp [diskMapMod])) hstep
  have hparEnt := computeParEnter_meets (w := w) (hMap.get (n := "dk_computeParEnter") (b := fun _ => computeParEnter) (by simp [diskMapMod]))
  have hexpP := emitExpansionPairs_meets (w := w) (hMap.get (n := "dk_emitExpansionPairs") (b := fun _ => emitExpansionPairs) (by simp [diskMapMod]))
  have hloopD := emitLoopDarts_meets (w := w) (hMap.get (n := "dk_emitLoopDarts") (b := fun _ => emitLoopDarts) (by simp [diskMapMod]))
  have hcpAdj := copyAdjSlice_meets (w := w) (hMap.get (n := "dk_copyAdjSlice") (b := fun _ => copyAdjSlice) (by simp [diskMapMod]))
  have hexpD := emitDartExpansion_meets (hMap.get (n := "dk_emitDartExpansion") (b := fun idx => emitDartExpansion (idx "dk_copyAdjSlice") (idx "dk_emitLoopDarts")) (by simp [diskMapMod])) hcpAdj hloopD
  have hexpRot := buildExpandedRot_meets (hMap.get (n := "dk_buildExpandedRot") (b := fun idx => buildExpandedRot (idx "dk_emitDartExpansion")) (by simp [diskMapMod])) hexpD
  have ht02 := emitPosRotT0T2_meets (w := w) (hMap.get (n := "dk_emitPosRotT0T2") (b := fun _ => emitPosRotT0T2) (by simp [diskMapMod]))
  have ht1 := emitPosRotT1_meets (w := w) (hMap.get (n := "dk_emitPosRotT1") (b := fun _ => emitPosRotT1) (by simp [diskMapMod]))
  have hlab := emitPosRotLab_meets (w := w) (hMap.get (n := "dk_emitPosRotLab") (b := fun _ => emitPosRotLab) (by simp [diskMapMod]))
  have hemitMap := emitPosRotNodeMap_meets (hMap.get (n := "dk_emitPosRotNodeMap") (b := fun idx => emitPosRotNodeMap (idx "dk_emitPosRotT0T2") (idx "dk_emitPosRotT1") (idx "dk_emitPosRotLab")) (by simp [diskMapMod])) ht02 ht1 hlab
  have hd2 := emitDart2Recs_meets (w := w) (hRecs.get (n := "dk_emitDart2Recs") (b := fun _ => emitDart2Recs) (by simp [diskRecsMod]))
  have he2 := emitEdge2Recs_meets (w := w) (hRecs.get (n := "dk_emitEdge2Recs") (b := fun _ => emitEdge2Recs) (by simp [diskRecsMod]))
  have hs2 := sortRecs2_meets (hRecs.get (n := "dk_sortRecs2") (b := fun idx => sortRecs2 (idx "countSortRec")) (by simp [diskRecsMod])) hcs
  have hbuf := appendBufDarts_meets (w := w) (hRecs.get (n := "dk_appendBufDarts") (b := fun _ => appendBufDarts) (by simp [diskRecsMod]))
  have hrimS := emitRimAndSpokes_meets (w := w) (hAux.get (n := "cyl_emitRimAndSpokes") (b := fun _ => emitRimAndSpokes) (by simp [cylDiskAuxMod]))
  have hfe := filterRotEdges_meets (w := w) (hAux.get (n := "cyl_filterRotEdges") (b := fun _ => filterRotEdges) (by simp [cylDiskAuxMod]))
  have hfl := filterRotLists_meets (w := w) (hAux.get (n := "cyl_filterRotLists") (b := fun _ => filterRotLists) (by simp [cylDiskAuxMod]))
  have hbld := buildNextPrevOrig_meets (w := w) (hAux.get (n := "cyl_buildNextPrevOrig") (b := fun _ => buildNextPrevOrig) (by simp [cylDiskAuxMod]))
  have hexpAdj := diskBuildExpAdj_meets (hAux.get (n := "cyl_buildExpAdj") (b := fun idx => diskBuildExpAdj (idx "dk_emitExpansionPairs") (idx "adjBuild")) (by simp [cylDiskAuxMod])) hexpP hadj
  -- `CylExtBuild`
  have hfilt := cylFilterLtAndMark_meets (w := w) (hp.get (n := "cyl_filterLtAndMark") (b := fun _ => cylFilterLtAndMark) (by simp [cylExtMod]))
  have hmarks := cylBuildExtMarks_meets (w := w) (hp.get (n := "cyl_buildExtMarks") (b := fun _ => cylBuildExtMarks) (by simp [cylExtMod]))
  have hextE := cylEmitExtEdges_meets (w := w) (hp.get (n := "cyl_emitExtEdges") (b := fun _ => cylEmitExtEdges) (by simp [cylExtMod]))
  have hextR := cylEmitExtRaw_meets (hp.get (n := "cyl_emitExtRaw") (b := fun idx => cylEmitExtRaw (idx "cyl_emitExtEdges") (idx "cyl_emitRimAndSpokes")) (by simp [cylExtMod])) hextE hrimS
  have hpf := cylPlanarityAndFilter_meets (hp.get (n := "cyl_planarityAndFilter") (b := fun idx => cylPlanarityAndFilter (idx "planarityEntry") (idx "cyl_filterRotEdges") (idx "cyl_filterRotLists") (idx "cyl_buildNextPrevOrig")) (by simp [cylExtMod])) hplan hfe hfl hbld
  have houtR := cylFindOuterRim_meets (hp.get (n := "cyl_findOuterRim") (b := fun idx => cylFindOuterRim (idx "dk_evenStep")) (by simp [cylExtMod])) hstep
  have hdart := cylFindRimDart_meets (w := w) (hp.get (n := "cyl_findRimDart") (b := fun _ => cylFindRimDart) (by simp [cylExtMod]))
  have hinR := cylFindInnerRim_meets (hp.get (n := "cyl_findInnerRim") (b := fun idx => cylFindInnerRim (idx "cyl_findRimDart") (idx "dk_evenStep")) (by simp [cylExtMod])) hdart hstep
  -- `CylExtEmit`
  have hnl := cylBuildExtNonLoops_meets (w := w) (hp.get (n := "cyl_buildExtNonLoops") (b := fun _ => cylBuildExtNonLoops) (by simp [cylExtMod]))
  have hc2d := cylExtractC2Darts_meets (w := w) (hp.get (n := "cyl_extractC2Darts") (b := fun _ => cylExtractC2Darts) (by simp [cylExtMod]))
  have hld := cylExtractLoopDarts_meets (w := w) (hp.get (n := "cyl_extractLoopDarts") (b := fun _ => cylExtractLoopDarts) (by simp [cylExtMod]))
  have hflg := cylComputeFlag_meets (w := w) (hp.get (n := "cyl_computeFlag") (b := fun _ => cylComputeFlag) (by simp [cylExtMod]))
  have hmf := cylEmitMapAndFlags_meets (hp.get (n := "cyl_emitMapAndFlags") (b := fun idx => cylEmitMapAndFlags (idx "dk_emitPosRotNodeMap") (idx "cyl_computeFlag")) (by simp [cylExtMod])) hemitMap hflg
  have herC := cylExpandRotCore_meets (hp.get (n := "cyl_expandRotCore") (b := fun idx => cylExpandRotCore (idx "dk_buildExpandedRot") (idx "cyl_buildNextPrevOrig")) (by simp [cylExtMod])) hexpRot hbld
  have her := cylExpandRot_meets (hp.get (n := "cyl_expandRot") (b := fun idx => cylExpandRot (idx "cyl_buildExpAdj") (idx "cyl_expandRotCore")) (by simp [cylExtMod])) hexpAdj herC
  have heam := cylExpandAndMap_meets (hp.get (n := "cyl_expandAndMap") (b := fun idx => cylExpandAndMap (idx "cyl_expandRot") (idx "cyl_emitMapAndFlags")) (by simp [cylExtMod])) her hmf
  have hdig := cylEmitDigonCells_meets (w := w) (hp.get (n := "cyl_emitDigonCells") (b := fun _ => cylEmitDigonCells) (by simp [cylExtMod]))
  have hlc := cylEmitLoopCells_meets (w := w) (hp.get (n := "cyl_emitLoopCells") (b := fun _ => cylEmitLoopCells) (by simp [cylExtMod]))
  have hvc := cylEmitVortexCell_meets (hp.get (n := "cyl_emitVortexCell") (b := fun idx => cylEmitVortexCell (idx "copy")) (by simp [cylExtMod])) hcopy
  have hdl := cylEmitDigLoop_meets (hp.get (n := "cyl_emitDigLoop") (b := fun idx => cylEmitDigLoop (idx "cyl_emitDigonCells") (idx "cyl_emitLoopCells")) (by simp [cylExtMod])) hdig hlc
  have hac := cylEmitAllCells_meets (hp.get (n := "cyl_emitAllCells") (b := fun idx => cylEmitAllCells (idx "cyl_emitVortexCell") (idx "cyl_emitDigLoop")) (by simp [cylExtMod])) hvc hdl
  -- `CylExtStage1`
  have hcm := cylCompactMarks_meets (w := w) (hp.get (n := "cyl_compactMarks") (b := fun _ => cylCompactMarks) (by simp [cylExtMod]))
  have hprep := cylExtPrep_meets (hp.get (n := "cyl_extPrep") (b := fun idx => cylExtPrep (idx "cyl_filterLtAndMark") (idx "cyl_buildExtMarks") (idx "cyl_compactMarks") (idx "cyl_emitExtRaw")) (by simp [cylExtMod])) hfilt hmarks hcm hextR
  have hsh := cylExtShadow_meets (hp.get (n := "cyl_extShadow") (b := fun idx => cylExtShadow (idx "incBuild") (idx "simpleShadow")) (by simp [cylExtMod])) hinc hshad
  have hpc := cylExtPlanarCore_meets (hp.get (n := "cyl_extPlanarCore") (b := fun idx => cylExtPlanarCore (idx "incBuild") (idx "cyl_planarityAndFilter")) (by simp [cylExtMod])) hinc hpf
  have hpa := cylExtPlanarA_meets (hp.get (n := "cyl_extPlanarA") (b := fun idx => cylExtPlanarA (idx "cyl_extShadow") (idx "cyl_extPlanarCore")) (by simp [cylExtMod])) hsh hpc
  have hmp := cylMarkOuterFromPack_meets (hp.get (n := "cyl_markOuterFromPack") (b := fun idx => cylMarkOuterFromPack (idx "dk_markOuterEven")) (by simp [cylExtMod])) hmkOut
  have hpb := cylExtPlanarB_meets (hp.get (n := "cyl_extPlanarB") (b := fun idx => cylExtPlanarB (idx "cyl_findOuterRim") (idx "cyl_markOuterFromPack") (idx "cyl_findInnerRim")) (by simp [cylExtMod])) houtR hmp hinR
  have hpab := cylExtPlanarAB_meets (hp.get (n := "cyl_extPlanarAB") (b := fun idx => cylExtPlanarAB (idx "cyl_extPlanarA") (idx "cyl_extPlanarB")) (by simp [cylExtMod])) hpa hpb
  have hreh := cylReadEhLen_meets (w := w) (hp.get (n := "cyl_readEhLen") (b := fun _ => cylReadEhLen) (by simp [cylExtMod]))
  have hs1a := cylExtStage1A_meets (hp.get (n := "cyl_extStage1A") (b := fun idx => cylExtStage1A (idx "cyl_readEhLen") (idx "cyl_extPrep")) (by simp [cylExtMod])) hreh hprep
  have hs1bc := cylExtStage1BCall_meets (hp.get (n := "cyl_extStage1BCall") (b := fun idx => cylExtStage1BCall (idx "cyl_extPlanarAB")) (by simp [cylExtMod])) hpab
  have hs1b := cylExtStage1B_meets (hp.get (n := "cyl_extStage1B") (b := fun idx => cylExtStage1B (idx "cyl_extStage1BCall")) (by simp [cylExtMod])) hs1bc
  have hs1 := cylExtStage1_meets (hp.get (n := "cyl_extStage1") (b := fun idx => cylExtStage1 (idx "cyl_extStage1A") (idx "cyl_extStage1B")) (by simp [cylExtMod])) hs1a hs1b
  -- `CylExtStage2`
  have her2 := cylExtEmitRecs2_meets (hp.get (n := "cyl_extEmitRecs2") (b := fun idx => cylExtEmitRecs2 (idx "cyl_buildExtNonLoops") (idx "dk_emitDart2Recs") (idx "dk_emitEdge2Recs")) (by simp [cylExtMod])) hnl hd2 he2
  have hr2 := cylExtRecs2_meets (hp.get (n := "cyl_extRecs2") (b := fun idx => cylExtRecs2 (idx "cyl_extEmitRecs2") (idx "dk_sortRecs2")) (by simp [cylExtMod])) her2 hs2
  have hla := cylExtListsA_meets (hp.get (n := "cyl_extListsA") (b := fun idx => cylExtListsA (idx "cyl_extractC2Darts") (idx "dk_appendBufDarts")) (by simp [cylExtMod])) hc2d hbuf
  have hl := cylExtLists_meets (hp.get (n := "cyl_extLists") (b := fun idx => cylExtLists (idx "cyl_extListsA") (idx "cyl_extractLoopDarts") (idx "dk_computeParEnter")) (by simp [cylExtMod])) hla hld hparEnt
  have hs2a := cylExtStage2A_meets (hp.get (n := "cyl_extStage2A") (b := fun idx => cylExtStage2A (idx "cyl_extRecs2") (idx "cyl_extLists")) (by simp [cylExtMod])) hr2 hl
  have hiA := cylExtS2InitA_meets (hp.get (n := "cyl_extS2InitA") (b := fun idx => cylExtS2InitA (idx "cyl_readEhLen")) (by simp [cylExtMod])) hreh
  have hiB := cylExtS2InitB_meets (w := w) (hp.get (n := "cyl_extS2InitB") (b := fun _ => cylExtS2InitB) (by simp [cylExtMod]))
  have hrA := cylExtS2RunA_meets (hp.get (n := "cyl_extS2RunA") (b := fun idx => cylExtS2RunA (idx "cyl_extStage2A")) (by simp [cylExtMod])) hs2a
  have hrB := cylExtS2RunB_meets (hp.get (n := "cyl_extS2RunB") (b := fun idx => cylExtS2RunB (idx "cyl_expandAndMap")) (by simp [cylExtMod])) heam
  have hrC := cylExtS2RunC_meets (hp.get (n := "cyl_extS2RunC") (b := fun idx => cylExtS2RunC (idx "cyl_emitAllCells")) (by simp [cylExtMod])) hac
  have hs2' := cylExtStage2_meets (hp.get (n := "cyl_extStage2") (b := fun idx => cylExtStage2 (idx "cyl_extS2InitA") (idx "cyl_extS2InitB") (idx "cyl_extS2RunA") (idx "cyl_extS2RunB") (idx "cyl_extS2RunC")) (by simp [cylExtMod])) hiA hiB hrA hrB hrC
  exact cylBuildExteriorRendition_meets
    (hp.get (n := "cyl_buildExtRend")
      (b := fun idx => cylBuildExteriorRendition (idx "cyl_readEhLen") (idx "cyl_extStage1") (idx "cyl_extStage2"))
      (by simp [cylExtMod])) hreh hs1 hs2'

end MinorDecomp
