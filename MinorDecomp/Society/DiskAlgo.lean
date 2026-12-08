module

public import MinorDecomp.Society.DiskMain
import MinorDecomp.Planarity.Program
import MinorDecomp.TreeDecomp.CountSort
import MinorDecomp.Wram.Module
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 8.3 (`Disk`) — Linkable deterministic word-RAM module (`DiskContract`)

This file assembles all verified word-RAM subroutines of **Lemma 8.3 (A vortex-free disk test)**
(`lem:r5s-rural`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition
in Almost-Linear Time* into one deterministic linkable `Module String` with entry points `"dk_main"`
(`diskSpec`) and `"dk_suppliedMain"` (`diskSuppliedSpec`), and proves:

* `diskContract_of_leanContract : LeanContract → DiskContract`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Planarity

namespace MinorDecomp

/-! ## Submodules for `Disk` (all procedure names prefixed with `"dk_"`) -/

/-- Small-society (`|Ω| ≤ 3`) emission submodule. -/
def diskSmallMod : Module String := ⟨[
  ("dk_emitRange", fun _ => emitRange),
  ("dk_markSitesList", fun _ => markSitesList),
  ("dk_write4", fun _ => write4),
  ("dk_write3", fun _ => write3),
  ("dk_emitSmallMapLe2", fun idx => emitSmallMapLe2 (idx "dk_write4") (idx "dk_write3")),
  ("dk_emitSmallMapEq3", fun idx => emitSmallMapEq3 (idx "dk_write4") (idx "dk_write3")),
  ("dk_emitSmallDiskTail", fun idx => emitSmallDiskTail (idx "copy") (idx "dk_emitRange")),
  ("dk_emitSmallDisk", fun idx =>
    emitSmallDisk (idx "dk_markSitesList") (idx "dk_emitSmallMapLe2")
      (idx "dk_emitSmallMapEq3") (idx "dk_emitSmallDiskTail"))
]⟩

/-- Combinatorial map & rotation-expansion submodule (`DiskAlgoParts3`). -/
def diskMapMod : Module String := ⟨[
  ("dk_evenStep", fun _ => evenStep),
  ("dk_emitSortedTri", fun _ => emitSortedTri),
  ("dk_findOuterRim", fun idx => findOuterRim (idx "dk_evenStep")),
  ("dk_markOuterEven", fun idx => markOuterEven (idx "dk_evenStep")),
  ("dk_collectTriFacesCore", fun idx =>
    collectTriFacesCore (idx "dk_markOuterEven") (idx "dk_evenStep") (idx "dk_emitSortedTri")),
  ("dk_collectTriFaces", fun idx => collectTriFaces (idx "dk_collectTriFacesCore")),
  ("dk_computeParEnter", fun _ => computeParEnter),
  ("dk_emitExpansionPairs", fun _ => emitExpansionPairs),
  ("dk_emitLoopDarts", fun _ => emitLoopDarts),
  ("dk_copyAdjSlice", fun _ => copyAdjSlice),
  ("dk_emitDartExpansion", fun idx =>
    emitDartExpansion (idx "dk_copyAdjSlice") (idx "dk_emitLoopDarts")),
  ("dk_buildExpandedRot", fun idx => buildExpandedRot (idx "dk_emitDartExpansion")),
  ("dk_emitPosRotT0T2", fun _ => emitPosRotT0T2),
  ("dk_emitPosRotT1", fun _ => emitPosRotT1),
  ("dk_emitPosRotLab", fun _ => emitPosRotLab),
  ("dk_emitPosRotNodeMap", fun idx =>
    emitPosRotNodeMap (idx "dk_emitPosRotT0T2") (idx "dk_emitPosRotT1") (idx "dk_emitPosRotLab"))
]⟩

/-- Record emission, radix sorting, and run-extraction submodule (`DiskAlgoParts4`). -/
def diskRecsMod : Module String := ⟨[
  ("dk_emitComp3Recs", fun idx => emitComp3Recs (idx "dk_emitSortedTri")),
  ("dk_emitDart2Recs", fun _ => emitDart2Recs),
  ("dk_emitComp2Recs", fun _ => emitComp2Recs),
  ("dk_emitEdge2Recs", fun _ => emitEdge2Recs),
  ("dk_emitComp0Recs", fun _ => emitComp0Recs),
  ("dk_emitComp1Recs", fun _ => emitComp1Recs),
  ("dk_emitLoop1Recs", fun _ => emitLoop1Recs),
  ("dk_sortRecs3", fun idx => sortRecs3 (idx "countSortRec")),
  ("dk_sortRecs2", fun idx => sortRecs2 (idx "countSortRec")),
  ("dk_findRunEnd3", fun _ => findRunEnd3),
  ("dk_findRunEnd2", fun _ => findRunEnd2),
  ("dk_findRunEnd10", fun _ => findRunEnd10),
  ("dk_extractC2Darts", fun idx => extractC2Darts (idx "dk_findRunEnd2")),
  ("dk_appendBufDarts", fun _ => appendBufDarts),
  ("dk_extractC10Loops", fun idx => extractC10Loops (idx "dk_findRunEnd10"))
]⟩

/-- Cell emission and planar rendition pipeline submodule (`DiskAlgoParts5`, `DiskAlgoPlan`, `DiskAlgoEmit`). -/
def diskEmitMod : Module String := ⟨[
  ("dk_emitRunAdj", fun idx => emitRunAdj (idx "dk_copyAdjSlice")),
  ("dk_emitRunOrigE", fun _ => emitRunOrigE),
  ("dk_emitOneCell3", fun idx => emitOneCell3 (idx "dk_evenStep") (idx "dk_emitRunAdj")),
  ("dk_emitOneCell2", fun idx => emitOneCell2 (idx "dk_emitRunAdj") (idx "dk_emitRunOrigE")),
  ("dk_emitOneCell10", fun idx => emitOneCell10 (idx "dk_emitRunAdj") (idx "dk_emitRunOrigE")),
  ("dk_emitCells3", fun idx => emitCells3 (idx "dk_findRunEnd3") (idx "dk_emitOneCell3")),
  ("dk_emitCells2", fun idx => emitCells2 (idx "dk_findRunEnd2") (idx "dk_emitOneCell2")),
  ("dk_emitCells10", fun idx => emitCells10 (idx "dk_findRunEnd10") (idx "dk_emitOneCell10")),
  ("dk_buildRecs3", fun idx =>
    diskBuildRecs3 (idx "dk_collectTriFaces") (idx "dk_emitComp3Recs") (idx "dk_sortRecs3")),
  ("dk_buildRecs2", fun idx =>
    diskBuildRecs2 (idx "dk_emitDart2Recs") (idx "dk_emitComp2Recs")
      (idx "dk_emitEdge2Recs") (idx "dk_sortRecs2")),
  ("dk_buildRecs10", fun idx =>
    diskBuildRecs10 (idx "dk_emitComp0Recs") (idx "dk_emitComp1Recs")
      (idx "dk_emitLoop1Recs") (idx "countSortRec")),
  ("dk_buildExpAdj", fun idx =>
    diskBuildExpAdj (idx "dk_emitExpansionPairs") (idx "adjBuild")),
  ("dk_expandAndMap", fun idx =>
    diskExpandAndMap (idx "dk_buildExpAdj") (idx "dk_buildExpandedRot")
      (idx "dk_buildNextPrevOrig") (idx "dk_emitPosRotNodeMap")),
  ("dk_emitAllCells", fun idx =>
    diskEmitAllCells (idx "dk_emitCells3") (idx "dk_emitCells2") (idx "dk_emitCells10")),
  ("dk_buildTables", fun idx =>
    diskBuildTables (idx "dk_buildRecs3") (idx "dk_buildRecs2") (idx "dk_buildRecs10")),
  ("dk_buildExpLists", fun idx =>
    diskBuildExpLists (idx "dk_extractC2Darts") (idx "dk_appendBufDarts")
      (idx "dk_extractC10Loops") (idx "dk_computeParEnter")),
  ("dk_planStage1", fun idx =>
    diskPlanStage1 (idx "dk_buildTables") (idx "dk_buildExpLists")),
  ("dk_planStage2", fun idx =>
    diskPlanStage2 (idx "dk_expandAndMap") (idx "dk_emitAllCells")),
  ("dk_planEmit", fun idx =>
    diskPlanEmit (idx "dk_planStage1") (idx "dk_planStage2"))
]⟩

/-- Core supplied-bag and top-level `Disk` entry submodule. -/
def diskCoreMod (lbEntry : String) : Module String := ⟨[
  ("dk_buildEmbR", fun _ => buildEmbR),
  ("dk_emitVertPairs", fun _ => emitVertPairs),
  ("dk_emitEdgePairs", fun _ => emitEdgePairs),
  ("dk_compactBucket", fun idx =>
    compactBucket (idx "dk_emitVertPairs") (idx "dk_emitEdgePairs") (idx "adjBuild")),
  ("dk_emitCompPortPairs", fun _ => emitCompPortPairs),
  ("dk_emitRimAndSpokes", fun _ => emitRimAndSpokes),
  ("dk_emitDiskTestRaw", fun idx =>
    emitDiskTestRaw (idx "copy") (idx "dk_emitCompPortPairs") (idx "dk_emitRimAndSpokes")),
  ("dk_filterRotEdges", fun _ => filterRotEdges),
  ("dk_filterRotLists", fun _ => filterRotLists),
  ("dk_buildNextPrevOrig", fun _ => buildNextPrevOrig),
  ("dk_planarityAndFilter", fun idx =>
    planarityAndFilter (idx "planarityEntry") (idx "dk_filterRotEdges")
      (idx "dk_filterRotLists") (idx "dk_buildNextPrevOrig")),
  ("dk_prepSub", fun idx =>
    diskPrepSub (idx "incBuild") (idx "inducedSubgraph") (idx "dk_buildEmbR")),
  ("dk_prepPieces", fun idx =>
    diskPrepPieces (idx "dk_prepSub") (idx "compOff") (idx "dk_compactBucket")),
  ("dk_prepTestGraph", fun idx =>
    diskPrepTestGraph (idx "dk_emitDiskTestRaw") (idx "incBuild") (idx "simpleShadow")),
  ("dk_suppliedPlanar", fun idx =>
    diskSuppliedPlanar (idx "dk_findOuterRim") (idx "dk_planEmit")),
  ("dk_suppliedPlanarWrap", fun idx =>
    diskSuppliedPlanarWrap (idx "dk_suppliedPlanar")),
  ("dk_suppliedPrep", fun idx =>
    diskSuppliedPrep (idx "dk_prepPieces") (idx "dk_prepTestGraph")),
  ("dk_suppliedMain", fun idx =>
    diskSuppliedMain (idx "dk_suppliedPrep") (idx "dk_planarityAndFilter")
      (idx "dk_suppliedPlanarWrap")),
  ("dk_main", fun idx =>
    diskMain (idx "dk_emitSmallDisk") (idx lbEntry) (idx "dk_suppliedMain"))
]⟩

/-! ## Determinism (`NoRand`) for each submodule -/

private theorem diskSmallMod_noRand : diskSmallMod.NoRand := by unfold diskSmallMod; wram_no_rand
private theorem diskMapMod_noRand : diskMapMod.NoRand := by unfold diskMapMod; wram_no_rand
private theorem diskRecsMod_noRand : diskRecsMod.NoRand := by unfold diskRecsMod; wram_no_rand
private theorem diskEmitMod_noRand : diskEmitMod.NoRand := by unfold diskEmitMod; wram_no_rand
private theorem diskCoreMod_noRand (lbEntry : String) : (diskCoreMod lbEntry).NoRand := by
  unfold diskCoreMod; wram_no_rand

private theorem planarityEntryMod_noRand : planarityEntryMod.NoRand := by
  unfold planarityEntryMod; wram_no_rand
private theorem arrayMod_noRand : arrayMod.NoRand := by unfold arrayMod; wram_no_rand
private theorem bucketMod_noRand : bucketMod.NoRand := by unfold bucketMod; wram_no_rand
private theorem dfsOrientMod_noRand : dfsOrientMod.NoRand := by unfold dfsOrientMod; wram_no_rand
private theorem lowptMod_noRand : lowptMod.NoRand := by unfold lowptMod; wram_no_rand
private theorem solverMod_noRand : solverMod.NoRand := by
  unfold solverMod solverStackMod; wram_no_rand
private theorem embedMod_noRand : embedMod.NoRand := by
  unfold embedMod embedTreeMod; wram_no_rand
private theorem adjMod_noRand' : adjMod.NoRand := by unfold adjMod; wram_no_rand
private theorem countSortMod_noRand : countSortMod.NoRand := by unfold countSortMod; wram_no_rand

/-! ## Per-submodule `Meets` assembly helpers -/

private theorem diskSmallMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hp : diskSmallMod.Placed p idx) (ha : arrayMod.Placed p idx) :
    Meets w p (idx "dk_emitSmallDisk")
      ((emitSmallDiskSpec w).withCost fun x _ => smallDiskBudget * (x.1.size + 1)) := by
  have hcopy := copy_meets (w := w) (arrayMod_get ha (n := "copy") (s := copy) (by first | mem_step | simp [arrayMod]))
  have hrng := emitRange_meets (w := w)
    (hp.get (n := "dk_emitRange") (b := fun _ => emitRange) (by first | mem_step | simp [diskSmallMod]))
  have hmk := markSitesList_meets (w := w)
    (hp.get (n := "dk_markSitesList") (b := fun _ => markSitesList) (by first | mem_step | simp [diskSmallMod]))
  have hw4 := write4_meets (w := w)
    (hp.get (n := "dk_write4") (b := fun _ => write4) (by first | mem_step | simp [diskSmallMod]))
  have hw3 := write3_meets (w := w)
    (hp.get (n := "dk_write3") (b := fun _ => write3) (by first | mem_step | simp [diskSmallMod]))
  have hm2 := emitSmallMapLe2_meets
    (hp.get (n := "dk_emitSmallMapLe2")
      (b := fun idx => emitSmallMapLe2 (idx "dk_write4") (idx "dk_write3")) (by first | mem_step | simp [diskSmallMod]))
    hw4 hw3
  have hm3 := emitSmallMapEq3_meets
    (hp.get (n := "dk_emitSmallMapEq3")
      (b := fun idx => emitSmallMapEq3 (idx "dk_write4") (idx "dk_write3")) (by first | mem_step | simp [diskSmallMod]))
    hw4 hw3
  have htl := emitSmallDiskTail_meets
    (hp.get (n := "dk_emitSmallDiskTail")
      (b := fun idx => emitSmallDiskTail (idx "copy") (idx "dk_emitRange")) (by first | mem_step | simp [diskSmallMod]))
    hcopy hrng
  exact emitSmallDisk_meets
    (hp.get (n := "dk_emitSmallDisk")
      (b := fun idx => emitSmallDisk (idx "dk_markSitesList") (idx "dk_emitSmallMapLe2")
        (idx "dk_emitSmallMapEq3") (idx "dk_emitSmallDiskTail")) (by first | mem_step | simp [diskSmallMod]))
    hmk hm2 hm3 htl

private theorem meets_cost_mono {α : Type*} {w : ℕ} {p : Program} {f : ℕ} {S : Spec α}
    {c₁ c₂ : α → List ℕ → ℕ} (hle : ∀ x args, c₁ x args ≤ c₂ x args)
    (h : Meets w p f (S.withCost c₁)) :
    Meets w p f (S.withCost c₂) := by
  refine h.conseq (fun x args => ?_) (fun _ _ _ => Assn.le_mul_gc _)
  dsimp only [Spec.withCost]
  have h1 : ($ (c₂ x args : ℤ) : Assn) = $ (c₁ x args : ℤ) * $ ((c₂ x args - c₁ x args : ℕ) : ℤ) := by
    rw [← Assn.credits_add]; congr 1
    have := hle x args; wr_omega
  have hgc : ($ ((c₂ x args - c₁ x args : ℕ) : ℤ) : Assn) ≤ Assn.gc :=
    fun _ _ ⟨_, hc⟩ => hc ▸ Int.natCast_nonneg _
  rw [h1, ← mul_assoc]
  exact Assn.mul_le_mul_of_le le_rfl hgc

private theorem diskPlanEmit_placed_meets {w : ℕ} {p : Program} {idx : String → ℕ} {lbEntry : String}
    (hw1 : 1 < 2 ^ w)
    (hMap : diskMapMod.Placed p idx) (hRecs : diskRecsMod.Placed p idx)
    (hEmit : diskEmitMod.Placed p idx) (hCore : (diskCoreMod lbEntry).Placed p idx)
    (hArr : arrayMod.Placed p idx) (hAdj : adjMod.Placed p idx) (hCs : countSortMod.Placed p idx) :
    Meets w p (idx "dk_findOuterRim") ((findOuterRimSpec w).withCost fun x _ =>
      120 * x.2.2.2.2.2.2.m + 95 * x.1.sites.length + 120) ∧
    Meets w p (idx "dk_planEmit") ((diskPlanEmitSpec w).withCost fun x _ =>
      135000 * (x.1.size + 1)) := by
  have hcopy := copy_meets (w := w) (arrayMod_get hArr (n := "copy") (s := copy) (by first | mem_step | simp [arrayMod]))
  have hfill := fill_meets (w := w) (arrayMod_get hArr (n := "fill") (s := fill) (by first | mem_step | simp [arrayMod]))
  have hpre := prefixSums_meets (w := w) (arrayMod_get hArr (n := "prefixSums") (s := prefixSums) (by first | mem_step | simp [arrayMod]))
  have hcsSlice := copySlice_meets (w := w) (arrayMod_get hArr (n := "copySlice") (s := copySlice) (by first | mem_step | simp [arrayMod]))
  have hadj := adjBuild_meets
    (hAdj.get (n := "adjBuild")
      (b := fun idx => adjBuild (idx "adjCount") (idx "prefixSums") (idx "adjFill")) (by first | mem_step | simp [adjMod]))
    (adjCount_meets hw1 (hAdj.get (n := "adjCount") (b := fun _ => adjCount) (by first | mem_step | simp [adjMod])))
    hpre
    (adjFill_meets hw1 (hAdj.get (n := "adjFill") (b := fun _ => adjFill) (by first | mem_step | simp [adjMod])))
  have hcs := countSortRec_meets
    (hCs.get (n := "countSortRec")
      (b := fun idx => countSortRec (idx "fill") (idx "csCount") (idx "prefixSums") (idx "csFill"))
      (by first | mem_step | simp [countSortMod]))
    hfill
    (csCount_meets (w := w) (hCs.get (n := "csCount") (b := fun _ => csCount) (by first | mem_step | simp [countSortMod])))
    hpre
    (csFill_meets (hCs.get (n := "csFill") (b := fun idx => csFill (idx "copySlice")) (by first | mem_step | simp [countSortMod])) hcsSlice)
  -- `diskMapMod`
  have hstep := evenStep_meets (w := w) (hMap.get (n := "dk_evenStep") (b := fun _ => evenStep) (by first | mem_step | simp [diskMapMod]))
  have hstri := emitSortedTri_meets (w := w) (hMap.get (n := "dk_emitSortedTri") (b := fun _ => emitSortedTri) (by first | mem_step | simp [diskMapMod]))
  have hrim := findOuterRim_meets
    (hMap.get (n := "dk_findOuterRim") (b := fun idx => findOuterRim (idx "dk_evenStep")) (by first | mem_step | simp [diskMapMod])) hstep
  have hmkOut := markOuterEven_meets
    (hMap.get (n := "dk_markOuterEven") (b := fun idx => markOuterEven (idx "dk_evenStep")) (by first | mem_step | simp [diskMapMod])) hstep
  have htriCore := collectTriFacesCore_meets
    (hMap.get (n := "dk_collectTriFacesCore")
      (b := fun idx => collectTriFacesCore (idx "dk_markOuterEven") (idx "dk_evenStep") (idx "dk_emitSortedTri"))
      (by first | mem_step | simp [diskMapMod])) hmkOut hstep hstri
  have htri := collectTriFaces_meets
    (hMap.get (n := "dk_collectTriFaces") (b := fun idx => collectTriFaces (idx "dk_collectTriFacesCore"))
      (by first | mem_step | simp [diskMapMod])) htriCore
  have hparEnt := computeParEnter_meets (w := w)
    (hMap.get (n := "dk_computeParEnter") (b := fun _ => computeParEnter) (by first | mem_step | simp [diskMapMod]))
  have hexpP := emitExpansionPairs_meets (w := w)
    (hMap.get (n := "dk_emitExpansionPairs") (b := fun _ => emitExpansionPairs) (by first | mem_step | simp [diskMapMod]))
  have hloopD := emitLoopDarts_meets (w := w)
    (hMap.get (n := "dk_emitLoopDarts") (b := fun _ => emitLoopDarts) (by first | mem_step | simp [diskMapMod]))
  have hcpAdj := copyAdjSlice_meets (w := w)
    (hMap.get (n := "dk_copyAdjSlice") (b := fun _ => copyAdjSlice) (by first | mem_step | simp [diskMapMod]))
  have hexpD := emitDartExpansion_meets
    (hMap.get (n := "dk_emitDartExpansion")
      (b := fun idx => emitDartExpansion (idx "dk_copyAdjSlice") (idx "dk_emitLoopDarts"))
      (by first | mem_step | simp [diskMapMod])) hcpAdj hloopD
  have hexpRot := buildExpandedRot_meets
    (hMap.get (n := "dk_buildExpandedRot") (b := fun idx => buildExpandedRot (idx "dk_emitDartExpansion"))
      (by first | mem_step | simp [diskMapMod])) hexpD
  have ht02 := emitPosRotT0T2_meets (w := w)
    (hMap.get (n := "dk_emitPosRotT0T2") (b := fun _ => emitPosRotT0T2) (by first | mem_step | simp [diskMapMod]))
  have ht1 := emitPosRotT1_meets (w := w)
    (hMap.get (n := "dk_emitPosRotT1") (b := fun _ => emitPosRotT1) (by first | mem_step | simp [diskMapMod]))
  have hlab := emitPosRotLab_meets (w := w)
    (hMap.get (n := "dk_emitPosRotLab") (b := fun _ => emitPosRotLab) (by first | mem_step | simp [diskMapMod]))
  have hemitMap := emitPosRotNodeMap_meets
    (hMap.get (n := "dk_emitPosRotNodeMap")
      (b := fun idx => emitPosRotNodeMap (idx "dk_emitPosRotT0T2") (idx "dk_emitPosRotT1") (idx "dk_emitPosRotLab"))
      (by first | mem_step | simp [diskMapMod])) ht02 ht1 hlab
  -- `diskRecsMod`
  have hc3 := emitComp3Recs_meets
    (hRecs.get (n := "dk_emitComp3Recs") (b := fun idx => emitComp3Recs (idx "dk_emitSortedTri")) (by first | mem_step | simp [diskRecsMod])) hstri
  have hd2 := emitDart2Recs_meets (w := w) (hRecs.get (n := "dk_emitDart2Recs") (b := fun _ => emitDart2Recs) (by first | mem_step | simp [diskRecsMod]))
  have hc2 := emitComp2Recs_meets (w := w) (hRecs.get (n := "dk_emitComp2Recs") (b := fun _ => emitComp2Recs) (by first | mem_step | simp [diskRecsMod]))
  have he2 := emitEdge2Recs_meets (w := w) (hRecs.get (n := "dk_emitEdge2Recs") (b := fun _ => emitEdge2Recs) (by first | mem_step | simp [diskRecsMod]))
  have hc0 := emitComp0Recs_meets (w := w) (hRecs.get (n := "dk_emitComp0Recs") (b := fun _ => emitComp0Recs) (by first | mem_step | simp [diskRecsMod]))
  have hc1 := emitComp1Recs_meets (w := w) (hRecs.get (n := "dk_emitComp1Recs") (b := fun _ => emitComp1Recs) (by first | mem_step | simp [diskRecsMod]))
  have hl1 := emitLoop1Recs_meets (w := w) (hRecs.get (n := "dk_emitLoop1Recs") (b := fun _ => emitLoop1Recs) (by first | mem_step | simp [diskRecsMod]))
  have hs3 := sortRecs3_meets
    (hRecs.get (n := "dk_sortRecs3") (b := fun idx => sortRecs3 (idx "countSortRec")) (by first | mem_step | simp [diskRecsMod])) hcs
  have hs2 := sortRecs2_meets
    (hRecs.get (n := "dk_sortRecs2") (b := fun idx => sortRecs2 (idx "countSortRec")) (by first | mem_step | simp [diskRecsMod])) hcs
  have hr3 := findRunEnd3_meets (w := w) (hRecs.get (n := "dk_findRunEnd3") (b := fun _ => findRunEnd3) (by first | mem_step | simp [diskRecsMod]))
  have hr2 := findRunEnd2_meets (w := w) (hRecs.get (n := "dk_findRunEnd2") (b := fun _ => findRunEnd2) (by first | mem_step | simp [diskRecsMod]))
  have hr10 := findRunEnd10_meets (w := w) (hRecs.get (n := "dk_findRunEnd10") (b := fun _ => findRunEnd10) (by first | mem_step | simp [diskRecsMod]))
  have hext2 := extractC2Darts_meets
    (hRecs.get (n := "dk_extractC2Darts") (b := fun idx => extractC2Darts (idx "dk_findRunEnd2")) (by first | mem_step | simp [diskRecsMod])) hr2
  have hbuf := appendBufDarts_meets (w := w) (hRecs.get (n := "dk_appendBufDarts") (b := fun _ => appendBufDarts) (by first | mem_step | simp [diskRecsMod]))
  have hext10 := extractC10Loops_meets
    (hRecs.get (n := "dk_extractC10Loops") (b := fun idx => extractC10Loops (idx "dk_findRunEnd10")) (by first | mem_step | simp [diskRecsMod])) hr10
  -- `diskEmitMod`
  have hradj := emitRunAdj_meets
    (hEmit.get (n := "dk_emitRunAdj") (b := fun idx => emitRunAdj (idx "dk_copyAdjSlice")) (by first | mem_step | simp [diskEmitMod])) hcpAdj
  have hroe := emitRunOrigE_meets (w := w) (hEmit.get (n := "dk_emitRunOrigE") (b := fun _ => emitRunOrigE) (by first | mem_step | simp [diskEmitMod]))
  have hone3 := emitOneCell3_meets
    (hEmit.get (n := "dk_emitOneCell3") (b := fun idx => emitOneCell3 (idx "dk_evenStep") (idx "dk_emitRunAdj"))
      (by first | mem_step | simp [diskEmitMod])) hstep hradj
  have hone2 := emitOneCell2_meets
    (hEmit.get (n := "dk_emitOneCell2") (b := fun idx => emitOneCell2 (idx "dk_emitRunAdj") (idx "dk_emitRunOrigE"))
      (by first | mem_step | simp [diskEmitMod])) hradj hroe
  have hone10 := emitOneCell10_meets
    (hEmit.get (n := "dk_emitOneCell10") (b := fun idx => emitOneCell10 (idx "dk_emitRunAdj") (idx "dk_emitRunOrigE"))
      (by first | mem_step | simp [diskEmitMod])) hradj hroe
  have hcells3 := emitCells3_meets
    (hEmit.get (n := "dk_emitCells3") (b := fun idx => emitCells3 (idx "dk_findRunEnd3") (idx "dk_emitOneCell3"))
      (by first | mem_step | simp [diskEmitMod])) hr3 hone3
  have hcells2 := emitCells2_meets
    (hEmit.get (n := "dk_emitCells2") (b := fun idx => emitCells2 (idx "dk_findRunEnd2") (idx "dk_emitOneCell2"))
      (by first | mem_step | simp [diskEmitMod])) hr2 hone2
  have hcells10 := emitCells10_meets
    (hEmit.get (n := "dk_emitCells10") (b := fun idx => emitCells10 (idx "dk_findRunEnd10") (idx "dk_emitOneCell10"))
      (by first | mem_step | simp [diskEmitMod])) hr10 hone10
  have hbr3 := diskBuildRecs3_meets
    (hEmit.get (n := "dk_buildRecs3")
      (b := fun idx => diskBuildRecs3 (idx "dk_collectTriFaces") (idx "dk_emitComp3Recs") (idx "dk_sortRecs3"))
      (by first | mem_step | simp [diskEmitMod])) htri hc3 hs3
  have hbr2 := diskBuildRecs2_meets
    (hEmit.get (n := "dk_buildRecs2")
      (b := fun idx => diskBuildRecs2 (idx "dk_emitDart2Recs") (idx "dk_emitComp2Recs")
        (idx "dk_emitEdge2Recs") (idx "dk_sortRecs2"))
      (by first | mem_step | simp [diskEmitMod])) hd2 hc2 he2 hs2
  have hbr10 := diskBuildRecs10_meets
    (hEmit.get (n := "dk_buildRecs10")
      (b := fun idx => diskBuildRecs10 (idx "dk_emitComp0Recs") (idx "dk_emitComp1Recs")
        (idx "dk_emitLoop1Recs") (idx "countSortRec"))
      (by first | mem_step | simp [diskEmitMod])) hc0 (meets_cost_mono (fun _ _ => by wr_omega) hc1) hl1 hcs
  have hexpAdj := diskBuildExpAdj_meets
    (hEmit.get (n := "dk_buildExpAdj")
      (b := fun idx => diskBuildExpAdj (idx "dk_emitExpansionPairs") (idx "adjBuild"))
      (by first | mem_step | simp [diskEmitMod])) hexpP hadj
  have hbld := buildNextPrevOrig_meets (w := w)
    (hCore.get (n := "dk_buildNextPrevOrig") (b := fun _ => buildNextPrevOrig) (by first | mem_step | simp [diskCoreMod]))
  have hexpMap := diskExpandAndMap_meets
    (hEmit.get (n := "dk_expandAndMap")
      (b := fun idx => diskExpandAndMap (idx "dk_buildExpAdj") (idx "dk_buildExpandedRot")
        (idx "dk_buildNextPrevOrig") (idx "dk_emitPosRotNodeMap"))
      (by first | mem_step | simp [diskEmitMod])) hexpAdj hexpRot hbld hemitMap
  have hallC := diskEmitAllCells_meets
    (hEmit.get (n := "dk_emitAllCells")
      (b := fun idx => diskEmitAllCells (idx "dk_emitCells3") (idx "dk_emitCells2") (idx "dk_emitCells10"))
      (by first | mem_step | simp [diskEmitMod])) hcells3 hcells2 hcells10
  have htab := diskBuildTables_meets
    (hEmit.get (n := "dk_buildTables")
      (b := fun idx => diskBuildTables (idx "dk_buildRecs3") (idx "dk_buildRecs2") (idx "dk_buildRecs10"))
      (by first | mem_step | simp [diskEmitMod])) hbr3 hbr2 hbr10
  have hlists := diskBuildExpLists_meets
    (hEmit.get (n := "dk_buildExpLists")
      (b := fun idx => diskBuildExpLists (idx "dk_extractC2Darts") (idx "dk_appendBufDarts")
        (idx "dk_extractC10Loops") (idx "dk_computeParEnter"))
      (by first | mem_step | simp [diskEmitMod])) hext2 hbuf hext10 hparEnt
  have hs1 := diskPlanStage1_meets
    (hEmit.get (n := "dk_planStage1")
      (b := fun idx => diskPlanStage1 (idx "dk_buildTables") (idx "dk_buildExpLists"))
      (by first | mem_step | simp [diskEmitMod])) htab hlists
  have hs2 := diskPlanStage2_meets
    (hEmit.get (n := "dk_planStage2")
      (b := fun idx => diskPlanStage2 (idx "dk_expandAndMap") (idx "dk_emitAllCells"))
      (by first | mem_step | simp [diskEmitMod])) hexpMap hallC
  have hemit := diskPlanEmit_meets
    (hEmit.get (n := "dk_planEmit")
      (b := fun idx => diskPlanEmit (idx "dk_planStage1") (idx "dk_planStage2"))
      (by first | mem_step | simp [diskEmitMod])) hs1 hs2
  exact ⟨hrim, hemit⟩

private lemma not_prefix3_of_mem' {l : List String} {p : List Char}
    (h : ∀ s ∈ l, s.toList.take 3 ≠ p) {a b : String} (ha : a ∈ l) (hb : b.toList.take 3 = p) :
    a ≠ b := fun hEq => h a ha (hEq ▸ hb)

/-! ## Main contract theorem: `LeanContract → DiskContract` -/

/-- **Lemma 8.3 (`Disk`, `lem:r5s-rural`), word-RAM contract**:
assuming `LeanContract`, there exists one deterministic linkable `Module String` providing both
`entry` (`diskSpec w C`) and `suppliedEntry` (`diskSuppliedSpec w C`) in linear time and space
`C * (S.size + 1)`. -/
theorem diskContract_of_leanContract (hLean : LeanContract) : DiskContract := by
  obtain ⟨tLb, _htLb, mLb, entryLb, hLbNoRand, hLbNodup, _, hLbMeets⟩ := lemma_8_2_a_algo hLean
  let C := diskBudget tLb
  let mLb' : Module String := renameModule (fun s => "lb_" ++ s) mLb
  let mCore : Module String := diskCoreMod ("lb_" ++ entryLb)
  let mBase : Module String := ⟨
    diskSmallMod.procs ++ diskMapMod.procs ++ diskRecsMod.procs ++ diskEmitMod.procs ++
    mCore.procs ++ planarityEntryMod.procs ++ arrayMod.procs ++ bucketMod.procs ++
    dfsOrientMod.procs ++ lowptMod.procs ++ solverMod.procs ++ embedMod.procs ++
    Wram.wramGraphMod.procs ++ adjMod.procs ++ countSortMod.procs⟩
  let mAll : Module String := ⟨mBase.procs ++ mLb'.procs⟩
  have hNoRand : mAll.NoRand := by
    intro q hq idx
    simp only [mAll, mBase, List.mem_append] at hq
    rcases hq with (((((((((((((((hq | hq) | hq) | hq) | hq) | hq) | hq) | hq) | hq) | hq) | hq) | hq) | hq) | hq) | hq) | hq)
    · exact diskSmallMod_noRand q hq idx
    · exact diskMapMod_noRand q hq idx
    · exact diskRecsMod_noRand q hq idx
    · exact diskEmitMod_noRand q hq idx
    · exact diskCoreMod_noRand _ q hq idx
    · exact planarityEntryMod_noRand q hq idx
    · exact arrayMod_noRand q hq idx
    · exact bucketMod_noRand q hq idx
    · exact dfsOrientMod_noRand q hq idx
    · exact lowptMod_noRand q hq idx
    · exact solverMod_noRand q hq idx
    · exact embedMod_noRand q hq idx
    · exact Wram.wramGraphMod_noRand q hq idx
    · exact adjMod_noRand' q hq idx
    · exact countSortMod_noRand q hq idx
    · exact renameModule_noRand _ hLbNoRand q hq idx
  have hBaseNd : mBase.names.Nodup := by
    apply nodup_of_check
    simp only [mBase, mCore, diskSmallMod, diskMapMod, diskRecsMod, diskEmitMod, diskCoreMod,
      planarityEntryMod, arrayMod, bucketMod, dfsOrientMod, lowptMod, solverMod, solverStackMod,
      embedMod, embedTreeMod, Wram.wramGraphMod, Wram.incMod, Wram.compMod, Wram.compOffMod,
      Wram.inducedMod, Wram.simpleShadowMod, adjMod, countSortMod, Module.names,
      List.map_cons, List.map_nil, List.cons_append, List.nil_append]
    decide
  have hBaseNoLb : ∀ s ∈ mBase.names, s.toList.take 3 ≠ ['l', 'b', '_'] := by
    have hall : mBase.names.all (fun s => decide (s.toList.take 3 ≠ ['l', 'b', '_'])) = true := by
      simp only [mBase, mCore, diskSmallMod, diskMapMod, diskRecsMod, diskEmitMod, diskCoreMod,
        planarityEntryMod, arrayMod, bucketMod, dfsOrientMod, lowptMod, solverMod, solverStackMod,
        embedMod, embedTreeMod, Wram.wramGraphMod, Wram.incMod, Wram.compMod, Wram.compOffMod,
        Wram.inducedMod, Wram.simpleShadowMod, adjMod, countSortMod, Module.names,
        List.map_cons, List.map_nil, List.cons_append, List.nil_append]
      decide
    intro s hs
    exact of_decide_eq_true (List.all_eq_true.mp hall s hs)
  have hNodup : mAll.names.Nodup := by
    have hLbNd : mLb'.names.Nodup :=
      renameModule_names_nodup (fun a b h => by simpa using h) hLbNodup
    have hnames : mAll.names = mBase.names ++ mLb'.names := by
      simp [mAll, Module.names, List.map_append]
    rw [hnames, List.nodup_append]
    refine ⟨hBaseNd, hLbNd, fun a ha b hb => ?_⟩
    rw [renameModule_names, List.mem_map] at hb
    obtain ⟨s, _, rfl⟩ := hb
    exact not_prefix3_of_mem' hBaseNoLb ha (by simp [String.toList_append])
  have hMemMain : "dk_main" ∈ mAll.names := by
    simp [mAll, mBase, mCore, diskCoreMod, Module.names]
  have hMemSup : "dk_suppliedMain" ∈ mAll.names := by
    simp [mAll, mBase, mCore, diskCoreMod, Module.names]
  refine ⟨C, mAll, "dk_main", "dk_suppliedMain", hNoRand, hNodup, hMemMain, hMemSup, ?_⟩
  intro w p idx hPlaced
  have hpSmall : diskSmallMod.Placed p idx := fun n b hq => hPlaced n b (by simp [mAll, mBase, hq])
  have hpMap : diskMapMod.Placed p idx := fun n b hq => hPlaced n b (by simp [mAll, mBase, hq])
  have hpRecs : diskRecsMod.Placed p idx := fun n b hq => hPlaced n b (by simp [mAll, mBase, hq])
  have hpEmit : diskEmitMod.Placed p idx := fun n b hq => hPlaced n b (by simp [mAll, mBase, hq])
  have hpCore : mCore.Placed p idx := fun n b hq => hPlaced n b (by simp [mAll, mBase, hq])
  by_cases hw1 : 1 < 2 ^ w
  · have hpPlEnt : planarityEntryMod.Placed p idx := fun n b hq => hPlaced n b (by simp [mAll, mBase, hq])
    have hpArr : arrayMod.Placed p idx := fun n b hq => hPlaced n b (by simp [mAll, mBase, hq])
    have hpBkt : bucketMod.Placed p idx := fun n b hq => hPlaced n b (by simp [mAll, mBase, hq])
    have hpDfs : dfsOrientMod.Placed p idx := fun n b hq => hPlaced n b (by simp [mAll, mBase, hq])
    have hpLp : lowptMod.Placed p idx := fun n b hq => hPlaced n b (by simp [mAll, mBase, hq])
    have hpSol : solverMod.Placed p idx := fun n b hq => hPlaced n b (by simp [mAll, mBase, hq])
    have hpEmb : embedMod.Placed p idx := fun n b hq => hPlaced n b (by simp [mAll, mBase, hq])
    have hpGraph : Wram.wramGraphMod.Placed p idx := fun n b hq => hPlaced n b (by simp [mAll, mBase, hq])
    have hpAdj : adjMod.Placed p idx := fun n b hq => hPlaced n b (by simp [mAll, mBase, hq])
    have hpCs : countSortMod.Placed p idx := fun n b hq => hPlaced n b (by simp [mAll, mBase, hq])
    have hpLb : mLb.Placed p (idx ∘ fun s => "lb_" ++ s) :=
      placed_of_renameModule (fun n b hq => hPlaced n b (by simp [mAll, mLb', hq]))
    -- Library procedures
    have hcopy := copy_meets (w := w) (arrayMod_get hpArr (n := "copy") (s := copy) (by first | mem_step | simp [arrayMod]))
    have hpre := prefixSums_meets (w := w) (arrayMod_get hpArr (n := "prefixSums") (s := prefixSums) (by first | mem_step | simp [arrayMod]))
    have hadj := adjBuild_meets
      (hpAdj.get (n := "adjBuild")
        (b := fun idx => adjBuild (idx "adjCount") (idx "prefixSums") (idx "adjFill")) (by first | mem_step | simp [adjMod]))
      (adjCount_meets hw1 (hpAdj.get (n := "adjCount") (b := fun _ => adjCount) (by first | mem_step | simp [adjMod])))
      hpre
      (adjFill_meets hw1 (hpAdj.get (n := "adjFill") (b := fun _ => adjFill) (by first | mem_step | simp [adjMod])))
    have hpInc := Wram.wramGraphMod_placed_inc hpGraph
    have hinc := Wram.incBuild_meets hw1
      (hpInc.get (n := "incBuild")
        (b := fun idx => Wram.incBuild (idx "incCount") (idx "prefixSums") (idx "incFill")) (by first | mem_step | simp [Wram.incMod]))
      (Wram.incCount_meets hw1 (hpInc.get (n := "incCount") (b := fun _ => Wram.incCount) (by first | mem_step | simp [Wram.incMod])))
      hpre
      (Wram.incFill_meets hw1 (hpInc.get (n := "incFill") (b := fun _ => Wram.incFill) (by first | mem_step | simp [Wram.incMod])))
    have hpOff := Wram.wramGraphMod_placed_compOff hpGraph
    have hoff := Wram.compOff_meets hw1
      (hpOff.get (n := "compOff") (b := fun idx => Wram.compOff (idx "compOffLoop")) (by first | mem_step | simp [Wram.compOffMod]))
      (Wram.compOffLoop_meets hw1
        (hpOff.get (n := "compOffLoop") (b := fun idx => Wram.compOffLoop (idx "compOffBfs")) (by first | mem_step | simp [Wram.compOffMod]))
        (Wram.compOffBfs_meets hw1
          (hpOff.get (n := "compOffBfs") (b := fun idx => Wram.compOffBfs (idx "compOffScan")) (by first | mem_step | simp [Wram.compOffMod]))
          (Wram.compOffScan_meets hw1
            (hpOff.get (n := "compOffScan") (b := fun _ => Wram.compOffScan) (by first | mem_step | simp [Wram.compOffMod])))))
    have hpInd := Wram.wramGraphMod_placed_induced hpGraph
    have hind := Wram.inducedSubgraph_meets hw1
      (hpInd.get (n := "inducedSubgraph") (b := fun _ => Wram.inducedSubgraph) (by first | mem_step | simp [Wram.inducedMod]))
    have hpSh := Wram.wramGraphMod_placed_simpleShadow hpGraph
    have hshad := Wram.simpleShadow_meets hw1
      (hpSh.get (n := "simpleShadow") (b := fun idx => Wram.simpleShadow (idx "shadowScan")) (by first | mem_step | simp [Wram.simpleShadowMod]))
      (Wram.shadowScan_meets hw1 (hpSh.get (n := "shadowScan") (b := fun _ => Wram.shadowScan) (by first | mem_step | simp [Wram.simpleShadowMod])))
    have hplan := planarity_meets_placed w hpPlEnt hpArr hpBkt hpDfs hpLp hpSol hpEmb
    -- `Disk` core procedures
    have hsmall := diskSmallMod_meets (w := w) hpSmall hpArr
    obtain ⟨hrim, hemit⟩ := diskPlanEmit_placed_meets hw1 hpMap hpRecs hpEmit hpCore hpArr hpAdj hpCs
    have hembR := buildEmbR_meets (w := w)
      (hpCore.get (n := "dk_buildEmbR") (b := fun _ => buildEmbR) (by first | mem_step | simp [mCore, diskCoreMod]))
    have hvp := emitVertPairs_meets (w := w)
      (hpCore.get (n := "dk_emitVertPairs") (b := fun _ => emitVertPairs) (by first | mem_step | simp [mCore, diskCoreMod]))
    have hep := emitEdgePairs_meets (w := w)
      (hpCore.get (n := "dk_emitEdgePairs") (b := fun _ => emitEdgePairs) (by first | mem_step | simp [mCore, diskCoreMod]))
    have hbkt := compactBucket_meets (w := w)
      (hpCore.get (n := "dk_compactBucket")
        (b := fun idx => compactBucket (idx "dk_emitVertPairs") (idx "dk_emitEdgePairs") (idx "adjBuild"))
        (by first | mem_step | simp [mCore, diskCoreMod])) hvp hep hadj
    have hcp := emitCompPortPairs_meets (w := w)
      (hpCore.get (n := "dk_emitCompPortPairs") (b := fun _ => emitCompPortPairs) (by first | mem_step | simp [mCore, diskCoreMod]))
    have hrm := emitRimAndSpokes_meets (w := w)
      (hpCore.get (n := "dk_emitRimAndSpokes") (b := fun _ => emitRimAndSpokes) (by first | mem_step | simp [mCore, diskCoreMod]))
    have hraw := emitDiskTestRaw_meets
      (hpCore.get (n := "dk_emitDiskTestRaw")
        (b := fun idx => emitDiskTestRaw (idx "copy") (idx "dk_emitCompPortPairs") (idx "dk_emitRimAndSpokes"))
        (by first | mem_step | simp [mCore, diskCoreMod])) hcopy hcp hrm
    have hfe := filterRotEdges_meets (w := w)
      (hpCore.get (n := "dk_filterRotEdges") (b := fun _ => filterRotEdges) (by first | mem_step | simp [mCore, diskCoreMod]))
    have hfl := filterRotLists_meets (w := w)
      (hpCore.get (n := "dk_filterRotLists") (b := fun _ => filterRotLists) (by first | mem_step | simp [mCore, diskCoreMod]))
    have hbld := buildNextPrevOrig_meets (w := w)
      (hpCore.get (n := "dk_buildNextPrevOrig") (b := fun _ => buildNextPrevOrig) (by first | mem_step | simp [mCore, diskCoreMod]))
    have hpf := planarityAndFilter_meets
      (hpCore.get (n := "dk_planarityAndFilter")
        (b := fun idx => planarityAndFilter (idx "planarityEntry") (idx "dk_filterRotEdges")
          (idx "dk_filterRotLists") (idx "dk_buildNextPrevOrig"))
        (by first | mem_step | simp [mCore, diskCoreMod])) hplan hfe hfl hbld
    have hsub := diskPrepSub_meets hw1
      (hpCore.get (n := "dk_prepSub")
        (b := fun idx => diskPrepSub (idx "incBuild") (idx "inducedSubgraph") (idx "dk_buildEmbR"))
        (by first | mem_step | simp [mCore, diskCoreMod])) hinc hind hembR
    have hpieces := diskPrepPieces_meets hw1
      (hpCore.get (n := "dk_prepPieces")
        (b := fun idx => diskPrepPieces (idx "dk_prepSub") (idx "compOff") (idx "dk_compactBucket"))
        (by first | mem_step | simp [mCore, diskCoreMod])) hsub hoff hbkt
    have htest := diskPrepTestGraph_meets hw1
      (hpCore.get (n := "dk_prepTestGraph")
        (b := fun idx => diskPrepTestGraph (idx "dk_emitDiskTestRaw") (idx "incBuild") (idx "simpleShadow"))
        (by first | mem_step | simp [mCore, diskCoreMod])) hraw hinc hshad
    have hplanar := diskSuppliedPlanar_meets
      (hpCore.get (n := "dk_suppliedPlanar")
        (b := fun idx => diskSuppliedPlanar (idx "dk_findOuterRim") (idx "dk_planEmit"))
        (by first | mem_step | simp [mCore, diskCoreMod])) hrim hemit
    have hwrap := diskSuppliedPlanarWrap_meets
      (hpCore.get (n := "dk_suppliedPlanarWrap")
        (b := fun idx => diskSuppliedPlanarWrap (idx "dk_suppliedPlanar"))
        (by first | mem_step | simp [mCore, diskCoreMod])) hplanar
    have hprep := diskSuppliedPrep_meets
      (hpCore.get (n := "dk_suppliedPrep")
        (b := fun idx => diskSuppliedPrep (idx "dk_prepPieces") (idx "dk_prepTestGraph"))
        (by first | mem_step | simp [mCore, diskCoreMod])) hpieces htest
    have hsup := diskSuppliedMain_meets
      (hpCore.get (n := "dk_suppliedMain")
        (b := fun idx => diskSuppliedMain (idx "dk_suppliedPrep") (idx "dk_planarityAndFilter")
          (idx "dk_suppliedPlanarWrap"))
        (by first | mem_step | simp [mCore, diskCoreMod])) hprep hpf hwrap
    have hlb := hLbMeets w p (idx ∘ fun s => "lb_" ++ s) hpLb
    have hmain := diskMain_meets
      (hpCore.get (n := "dk_main")
        (b := fun idx => diskMain (idx "dk_emitSmallDisk") (idx ("lb_" ++ entryLb)) (idx "dk_suppliedMain"))
        (by first | mem_step | simp [mCore, diskCoreMod])) hsmall hlb hsup
    have hC_ge : diskSuppliedBudget ≤ C := by
      dsimp only [C, diskBudget]; exact le_trans (by wr_omega) (le_max_right _ _)
    exact ⟨hmain, diskSuppliedSpec_mono hC_ge hsup⟩
  · -- Vacuous case `2 ^ w ≤ 1`: `hp + C * (S.size + 1) + r < 2 ^ w` is impossible since `C ≥ 250200`.
    have hC_ge : 250200 ≤ C := by
      dsimp only [C, diskBudget, diskSuppliedBudget]
      exact le_trans (by wr_omega) (le_max_right _ _)
    constructor
    · have hp_proc := hpCore.get (n := "dk_main")
        (b := fun idx => diskMain (idx "dk_emitSmallDisk") (idx ("lb_" ++ entryLb)) (idx "dk_suppliedMain"))
        (by first | mem_step | simp [mCore, diskCoreMod])
      sep_enter ⟨S, r⟩ with _ _ hhpFit
      have : 250200 ≤ C * (S.size + 1) := le_trans hC_ge (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
      wr_omega
    · have hp_proc := hpCore.get (n := "dk_suppliedMain")
        (b := fun idx => diskSuppliedMain (idx "dk_suppliedPrep") (idx "dk_planarityAndFilter")
          (idx "dk_suppliedPlanarWrap"))
        (by first | mem_step | simp [mCore, diskCoreMod])
      sep_enter ⟨S, B, M_B, r⟩ with _ _ _ _ _ _ _ hhpFit
      have : 250200 ≤ C * (S.size + 1) := le_trans hC_ge (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
      wr_omega

end MinorDecomp
