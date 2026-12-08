module

public import MinorDecomp.Dyn.WramRefineGraftModTopSpec
public import MinorDecomp.Dyn.WramRefineGraftPhase1
public import MinorDecomp.Dyn.WramRefineGraftPhase2
public import MinorDecomp.Dyn.WramRefineGraftPhase3
public import MinorDecomp.Dyn.WramRefine
public import MinorDecomp.Dyn.WramRefineExpand
public import MinorDecomp.Dyn.WramPrefixEngine

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastNames
import MinorDecomp.Wram.FastArithHook

/-!
# The module of the graft (`refineGraftMod`)

`refineGraftMod` lists the procedures of the graft, from `"refGraftComponents"` down to the
small helpers of the four phases, and `stClearMarks`. Each procedure names its callees by
string. The callees outside the module are:

* `arrayMod` (`"fill"`);
* `refineMod` (`"refAttachChild"`, `"ltBuildBalanced"`) and `refineExpandMod`
  (`"refFindSubsetLeaf"`, with `"refListMem"`);
* `prefixEngineMod` (`"tdComputeDepths"`, `"tdReattachApps"`, `"tdPlaceEdge"`);
* `"tdUpdateTopList"` (`prefixDriverMod`).

`refineGraftMod_meetsO` is the cost theorem of `"refGraftComponents"`: for the given constant
`Kx` of `"tdUpdateTopList"` and `"tdPlaceEdge"`, there is one constant `K` such that, for every
word size, program and placement of the modules, the graft meets `refGraftComponentsSpec` with
the cost `K * refGraftCost d`. The other callees outside the module come from their bodies.
The proof puts together the `_meets` theorems of the procedures, from the leaves up. Where a
composite takes a callee with the cost `K * f`, the explicit cost of the callee is bounded by
such a form (the lemmas `refGraftModCost_*`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std

section RefineGraftMod

/-- The procedures of the graft `refGraftComponents`. -/
def refineGraftMod : Module String :=
  ⟨[
    ("refGraftBfsPrefix", fun _ => refGraftBfsPrefix),
    ("refGraftAssignBagIds", fun _ => refGraftAssignBagIds),
    ("refGraftAssignIds", fun i => refGraftAssignIds (i "refGraftAssignBagIds")),
    ("refGraftCollectBagEdgeRow", fun _ => refGraftCollectBagEdgeRow),
    ("refGraftCollectBagEdges", fun i => refGraftCollectBagEdges (i "refGraftCollectBagEdgeRow")),
    ("refGraftCollectGEdges", fun i => refGraftCollectGEdges (i "refGraftCollectBagEdges")),
    ("refGraftEmitHxFromEdges", fun _ => refGraftEmitHxFromEdges),
    ("refGraftSortedInter", fun _ => refGraftSortedInter),
    ("refGraftEmitBlkAdh", fun _ => refGraftEmitBlkAdh),
    ("refGraftAddBlkEdges", fun i => refGraftAddBlkEdges (i "refGraftSortedInter")
      (i "refGraftEmitBlkAdh")),
    ("refGraftCsrCount", fun _ => refGraftCsrCount),
    ("refGraftCsrPrefix", fun _ => refGraftCsrPrefix),
    ("refGraftCsrScatter", fun _ => refGraftCsrScatter),
    ("refGraftBuildCSR", fun i => refGraftBuildCSR (i "fill") (i "refGraftCsrCount")
      (i "refGraftCsrPrefix") (i "refGraftCsrScatter")),
    ("refGraftRelaxAdj", fun _ => refGraftRelaxAdj),
    ("refGraftBfsOneComp", fun i => refGraftBfsOneComp (i "refGraftRelaxAdj")),
    ("refGraftBfsUnbPass", fun i => refGraftBfsUnbPass (i "refGraftBfsOneComp")),
    ("refGraftBfsBlkPass", fun _ => refGraftBfsBlkPass),
    ("refGraftBfsComps", fun i => refGraftBfsComps (i "fill") (i "refGraftBfsUnbPass")
      (i "refGraftBfsBlkPass")),
    ("refGraftPhase1", fun i => refGraftPhase1 (i "refGraftBfsPrefix") (i "refGraftAssignIds")
      (i "refGraftCollectGEdges") (i "refGraftEmitHxFromEdges") (i "refGraftAddBlkEdges")
        (i "refGraftBuildCSR") (i "refGraftBfsComps")),
    ("refGraftContains", fun _ => refGraftContains),
    ("refGraftInsertUnique", fun _ => refGraftInsertUnique),
    ("refGraftInsertSorted", fun i => refGraftInsertSorted (i "refGraftContains")
      (i "refGraftInsertUnique")),
    ("refGraftIfaceFromEdges", fun i => refGraftIfaceFromEdges (i "refGraftInsertSorted")),
    ("refGraftIfaceBlkRow", fun i => refGraftIfaceBlkRow (i "refGraftInsertSorted")),
    ("refGraftIfaceFromBlks", fun i => refGraftIfaceFromBlks (i "refGraftIfaceBlkRow")),
    ("refGraftComputeIfaces", fun i => refGraftComputeIfaces (i "fill")
      (i "refGraftIfaceFromEdges") (i "refGraftIfaceFromBlks")),
    ("refGraftCollectCompNodesBag", fun _ => refGraftCollectCompNodesBag),
    ("refGraftCollectCNPass", fun i => refGraftCollectCNPass (i "refGraftCollectCompNodesBag")),
    ("refGraftMergeIntoRow", fun i => refGraftMergeIntoRow (i "refGraftInsertSorted")),
    ("refGraftInterIntoRow", fun i => refGraftInterIntoRow (i "refGraftContains")
      (i "refGraftInsertSorted")),
    ("refGraftFilterCompIntoRow", fun i => refGraftFilterCompIntoRow (i "refGraftInsertSorted")),
    ("refGraftMarkCompNodes", fun _ => refGraftMarkCompNodes),
    ("refGraftUnmarkCompNodes", fun _ => refGraftUnmarkCompNodes),
    ("refGraftProcessChild", fun i => refGraftProcessChild (i "refAttachChild")
      (i "refGraftMergeIntoRow")),
    ("refGraftBuildNodeXBag", fun i => refGraftBuildNodeXBag (i "refGraftInterIntoRow")
      (i "refGraftProcessChild")),
    ("refGraftBuildNodeBag", fun i => refGraftBuildNodeBag (i "refGraftMergeIntoRow")
      (i "refGraftFilterCompIntoRow")),
    ("refGraftBuildOneCompNode", fun i => refGraftBuildOneCompNode (i "refGraftBuildNodeXBag")
      (i "refGraftBuildNodeBag")),
    ("refGraftBuildOneCompTree", fun i => refGraftBuildOneCompTree (i "refGraftBuildOneCompNode")),
    ("refGraftBuildUnbComp", fun i => refGraftBuildUnbComp (i "refGraftMarkCompNodes")
      (i "refGraftBuildOneCompTree") (i "refGraftUnmarkCompNodes")),
    ("refGraftBuildBlkComp", fun _ => refGraftBuildBlkComp),
    ("refGraftBuildOneComp", fun i => refGraftBuildOneComp (i "refGraftBuildUnbComp")
      (i "refGraftBuildBlkComp")),
    ("refGraftBuildCompTreesPass", fun i => refGraftBuildCompTreesPass (i "refGraftBuildOneComp")),
    ("refGraftPhase2", fun i => refGraftPhase2 (i "fill") (i "refGraftComputeIfaces")
      (i "refGraftCollectCNPass") (i "refGraftBuildCompTreesPass")),
    ("refGraftCopyDXMeta", fun _ => refGraftCopyDXMeta),
    ("refGraftDedupRight", fun _ => refGraftDedupRight),
    ("refGraftCopyRow", fun _ => refGraftCopyRow),
    ("refGraftCopyDXBags", fun i => refGraftCopyDXBags (i "refGraftCopyRow")),
    ("refGraftMarkBagTop", fun _ => refGraftMarkBagTop),
    ("refGraftBfsS", fun i => refGraftBfsS (i "refGraftMarkBagTop")),
    ("refGraftDeepestTopWram", fun _ => refGraftDeepestTopWram),
    ("refGraftFindOneLeaf", fun i => refGraftFindOneLeaf (i "refGraftDeepestTopWram")
      (i "refFindSubsetLeaf")),
    ("refGraftFindLeavesLoop", fun i => refGraftFindLeavesLoop (i "refGraftFindOneLeaf")),
    ("refGraftClearBagMapV", fun _ => refGraftClearBagMapV),
    ("refGraftClearMapVS", fun i => refGraftClearMapVS (i "refGraftClearBagMapV")),
    ("refGraftGroupByLeaf", fun _ => refGraftGroupByLeaf),
    ("refGraftBuildLogTbl", fun _ => refGraftBuildLogTbl),
    ("refGraftSumLeafWeightScaled", fun _ => refGraftSumLeafWeightScaled),
    ("refGraftZeroRange", fun _ => refGraftZeroRange),
    ("refGraftBucketCountScaled", fun _ => refGraftBucketCountScaled),
    ("refGraftBucketPrefix", fun _ => refGraftBucketPrefix),
    ("refGraftBucketScatterScaled", fun _ => refGraftBucketScatterScaled),
    ("refGraftBucketOneLeafScaled", fun i => refGraftBucketOneLeafScaled
      (i "refGraftSumLeafWeightScaled") (i "refGraftZeroRange") (i "refGraftBucketCountScaled")
        (i "refGraftBucketPrefix") (i "refGraftBucketScatterScaled")),
    ("refGraftBuildBucketTrees", fun i => refGraftBuildBucketTrees (i "ltBuildBalanced")),
    ("refGraftJoinSpineWram", fun _ => refGraftJoinSpineWram),
    ("refGraftFillBags", fun i => refGraftFillBags (i "refGraftCopyRow")),
    ("refGraftBuildOneLeafTreeU", fun i => refGraftBuildOneLeafTreeU
      (i "refGraftBucketOneLeafScaled") (i "refGraftBuildBucketTrees") (i "refGraftJoinSpineWram")
        (i "refGraftFillBags")),
    ("refGraftBuildWeightedTreesU", fun i => refGraftBuildWeightedTreesU
      (i "refGraftBuildOneLeafTreeU")),
    ("refGraftPhase3", fun i => refGraftPhase3 (i "fill") (i "refGraftCopyDXMeta")
      (i "refGraftDedupRight") (i "refGraftCopyDXBags") (i "refGraftBfsS")
        (i "refGraftFindLeavesLoop") (i "refGraftClearMapVS") (i "refGraftGroupByLeaf")
          (i "refGraftBuildLogTbl") (i "refGraftBuildWeightedTreesU")),
    ("refGraftPopFreeIds", fun _ => refGraftPopFreeIds),
    ("refGraftRemapPtrArr", fun _ => refGraftRemapPtrArr),
    ("refGraftFillAppNewPar", fun _ => refGraftFillAppNewPar),
    ("refGraftInstallGeomPrep", fun i => refGraftInstallGeomPrep (i "refGraftPopFreeIds")
      (i "refGraftRemapPtrArr") (i "refGraftFillAppNewPar")),
    ("refGraftInstallNodesZero", fun i => refGraftInstallNodesZero (i "refGraftCopyRow")
      (i "refGraftZeroRange")),
    ("refGraftRetireExp", fun _ => refGraftRetireExp),
    ("refGraftInstallGeomApply", fun i => refGraftInstallGeomApply (i "refGraftInstallNodesZero")
      (i "tdReattachApps") (i "refGraftRetireExp")),
    ("refGraftInstallGeom", fun i => refGraftInstallGeom (i "refGraftInstallGeomPrep")
      (i "refGraftInstallGeomApply")),
    ("refGraftBfsOrder", fun _ => refGraftBfsOrder),
    ("refGraftReverseArr", fun _ => refGraftReverseArr),
    ("refGraftUpdateHeights", fun _ => refGraftUpdateHeights),
    ("refGraftPlaceEdges", fun i => refGraftPlaceEdges (i "tdPlaceEdge")),
    ("refGraftInstallAux", fun i => refGraftInstallAux (i "refGraftBfsOrder")
      (i "refGraftReverseArr") (i "tdComputeDepths") (i "refGraftUpdateHeights")
        (i "tdUpdateTopList") (i "refGraftPlaceEdges")),
    ("stClearMarks", fun _ => stClearMarks),
    ("refGraftStage1", fun i => refGraftStage1 (i "refGraftPhase1")),
    ("refGraftStage2", fun i => refGraftStage2 (i "refGraftPhase2")),
    ("refGraftStage3", fun i => refGraftStage3 (i "fill") (i "refGraftPhase3")),
    ("refGraftStage4a", fun i => refGraftStage4a (i "refGraftInstallGeom")),
    ("refGraftStage4b", fun i => refGraftStage4b (i "refGraftInstallAux") (i "stClearMarks")),
    ("refGraftComponents", fun i => refGraftComponents (i "refGraftStage1") (i "refGraftStage2")
      (i "refGraftStage3") (i "refGraftStage4a") (i "refGraftStage4b"))
  ]⟩

theorem refineGraftMod_noRand : refineGraftMod.NoRand := by
  unfold refineGraftMod
  wram_no_rand

theorem refineGraftMod_names_nodup : refineGraftMod.names.Nodup := by
  fast_names_nodup

/-! ## The bounds of the costs of the callees -/

/-- A cost with `B + 1` per item. -/
lemma refGraftModCost_lin (K c e B : ℕ) (hc : c ≤ K) (h30 : 30 ≤ K) :
    e * (K * B + c) + 30 ≤ K * (e * (B + 1) + 1) := by
  have h := Nat.mul_le_mul_left e hc
  ring_nf at h ⊢
  wr_omega

/-- The cost of the placement of the edges. -/
lemma refGraftModCost_place (Kx e B : ℕ) :
    e * (Kx * (B + 1) + 55) + 30 ≤ (Kx + 85) * (e * (B + 1) + 1) := by
  ring_nf
  wr_omega

/-- The cost of the auxiliary arrays. -/
lemma refGraftModCost_aux (Kx a b : ℕ) :
    (Kx + 420) * (a + 1) + (Kx + 85) * (b + 1) + 250 ≤ (2 * Kx + 755) * (a + b + 1) := by
  ring_nf
  wr_omega

/-- A cost with `B² + 1` per item. -/
lemma refGraftModCost_sq (e B : ℕ) :
    e * (B * (75 * B + 95) + 90) + 60 ≤ 260 * (e * (B * B + 1) + 1) := by
  have h := Nat.mul_le_mul_left e (show B ≤ B * B + 1 by wr_nlinarith)
  ring_nf at h ⊢
  wr_omega

/-- The cost of the interfaces. -/
lemma refGraftModCost_ifaces (nc nE nBlk B : ℕ) :
    24 * (nc + 1) + nE * (110 * B + 250) + nBlk * (110 * (B * B) + 200 * B + 110) + 120 ≤
      310 * (nc + nE * (B + 1) + nBlk * (B * B + 1) + 1) := by
  have h := Nat.mul_le_mul_left nBlk (show B ≤ B * B + 1 by wr_nlinarith)
  ring_nf at h ⊢
  wr_omega

/-- The cost of the trees of the components. -/
lemma refGraftModCost_trees (t nc B : ℕ) :
    t * (595 * (B * B) + 1220 * B + 965) + 320 * nc + 30 ≤
      2200 * (t * (B * B + 1) + nc + 1) := by
  have h := Nat.mul_le_mul_left t (show B ≤ B * B + 1 by wr_nlinarith)
  ring_nf at h ⊢
  wr_omega

/-- The cost of the search for the target leaves. -/
lemma refGraftModCost_leaves (nc B : ℕ) :
    nc * (B * (65 * (B + 1) + 155) + 200) + 30 ≤ 450 * (nc * (B * B + 1) + 1) := by
  have h := Nat.mul_le_mul_left nc (show B ≤ B * B + 1 by wr_nlinarith)
  ring_nf at h ⊢
  wr_omega

/-! ## The cost of the graft -/

set_option maxHeartbeats 2000000 in
/-- **The cost of `"refGraftComponents"`, with one constant first.** For the given constant
`Kx` of `"tdUpdateTopList"` and `"tdPlaceEdge"`, there is a constant `K` such that, for every
word size, program and placement of `refineGraftMod`, `arrayMod`, `refineMod`,
`refineExpandMod` and `prefixEngineMod`, the procedure `"refGraftComponents"` meets
`refGraftComponentsSpec` with the cost `K * refGraftCost d`. -/
theorem refineGraftMod_meetsO (Kx : ℕ) :
    ∃ K, ∀ {ws : ℕ} {prog : Program} {idx : String → ℕ},
      refineGraftMod.Placed prog idx → arrayMod.Placed prog idx → refineMod.Placed prog idx →
      refineExpandMod.Placed prog idx → prefixEngineMod.Placed prog idx →
      Meets ws prog (idx "tdUpdateTopList") ((tdUpdateTopListSpec ws).withCost fun d _ =>
        Kx * (d.nodes.length * (d.B * d.B + 1) + 1)) →
      Meets ws prog (idx "tdPlaceEdge") ((tdPlaceEdgeSpec ws).withCost fun d _ =>
        Kx * (d.B + 1)) →
      Meets ws prog (idx "refGraftComponents") ((refGraftComponentsSpec ws).withCost fun d _ =>
        K * refGraftCost d) := by
  refine ⟨8 * Kx + 70000, fun {ws prog idx} hdm ha hr hx he htop hplaceE => ?_⟩
  -- the callees outside the module
  have hfill : Meets ws prog (idx "fill") ((fillSpec ws).withCost fun x _ =>
      24 * (x.1.length + 1)) :=
    (WordRAM.Std.fill_meets (w := ws) (ha "fill" (fun _ => WordRAM.Std.fill)
      (by first | mem_step | simp [arrayMod]))).withCost_mono fun x _ => by wr_omega
  have hatt := refAttachChild_meets (ws := ws)
    (hr "refAttachChild" (fun _ => refAttachChild) (by first | mem_step | simp [refineMod]))
  have hlt := ltBuildBalanced_meets (ws := ws)
    (hr "ltBuildBalanced" (fun _ => ltBuildBalanced) (by first | mem_step | simp [refineMod]))
  have hmem : Meets ws prog (idx "refListMem") ((refListMemSpec ws).withCost
      fun (xs, _) _ => 65 * (xs.length + 1)) :=
    (refListMem_meets (ws := ws) (hx "refListMem" (fun _ => refListMem)
      (by first | mem_step | simp [refineExpandMod]))).withCost_mono fun x _ => by
        rcases x with ⟨xs, _⟩; dsimp only; wr_omega
  have hfsl := refFindSubsetLeaf_meets (Kmem := 65)
    (hx "refFindSubsetLeaf" (fun i => refFindSubsetLeaf (i "refListMem"))
      (by first | mem_step | simp [refineExpandMod])) hmem
  have hdep0 := tdComputeDepths_meets (ws := ws)
    (he "tdComputeDepths" (fun _ => tdComputeDepths) (by first | mem_step | simp [prefixEngineMod]))
  have kDepths : Meets ws prog (idx "tdComputeDepths") ((tdComputeDepthsSpec ws).withCost
      fun (_, order, _, _) _ => 80 * order.length + 30) :=
    hdep0.withCost_mono fun x _ => by rcases x with ⟨_, order, _, _⟩; dsimp only; wr_omega
  have hreatt := tdReattachApps_meets (ws := ws)
    (he "tdReattachApps" (fun _ => tdReattachApps) (by first | mem_step | simp [prefixEngineMod]))
  -- the procedures of the module, from the leaves up
  have h_refGraftBfsPrefix := refGraftBfsPrefix_meets (ws := ws)
    (hdm "refGraftBfsPrefix" (fun _ => refGraftBfsPrefix) (by first | mem_step | simp [refineGraftMod]))
  have h_refGraftAssignBagIds := refGraftAssignBagIds_meets (ws := ws)
    (hdm "refGraftAssignBagIds" (fun _ => refGraftAssignBagIds) (by first | mem_step | simp [refineGraftMod]))
  have h_refGraftAssignIds := refGraftAssignIds_meets (ws := ws)
    (hdm "refGraftAssignIds" (fun i => refGraftAssignIds (i "refGraftAssignBagIds"))
      (by first | mem_step | simp [refineGraftMod]))
    h_refGraftAssignBagIds
  have kAssign : Meets ws prog (idx "refGraftAssignIds")
    ((refGraftAssignIdsSpec ws).withCost fun d _ =>
      75 * (d.expOrd.length * (d.B + 1) + 1)) :=
    h_refGraftAssignIds.withCost_mono
      fun d _ => refGraftModCost_lin 75 75 d.expOrd.length d.B (by decide) (by decide)
  have h_refGraftCollectBagEdgeRow := refGraftCollectBagEdgeRow_meets (ws := ws)
    (hdm "refGraftCollectBagEdgeRow" (fun _ => refGraftCollectBagEdgeRow)
      (by first | mem_step | simp [refineGraftMod]))
  have h_refGraftCollectBagEdges := refGraftCollectBagEdges_meets (ws := ws)
    (hdm "refGraftCollectBagEdges" (fun i => refGraftCollectBagEdges
      (i "refGraftCollectBagEdgeRow")) (by first | mem_step | simp [refineGraftMod]))
    h_refGraftCollectBagEdgeRow
  have h_refGraftCollectGEdges := refGraftCollectGEdges_meets (ws := ws)
    (hdm "refGraftCollectGEdges" (fun i => refGraftCollectGEdges (i "refGraftCollectBagEdges"))
      (by first | mem_step | simp [refineGraftMod]))
    h_refGraftCollectBagEdges
  have kCollect : Meets ws prog (idx "refGraftCollectGEdges")
    ((refGraftCollectGEdgesSpec ws).withCost fun d _ =>
      260 * (d.expOrd.length * (d.B * d.B + 1) + 1)) :=
    h_refGraftCollectGEdges.withCost_mono
      fun d _ => refGraftModCost_sq (d.expOrd.length) d.B
  have h_refGraftEmitHxFromEdges := refGraftEmitHxFromEdges_meets (ws := ws)
    (hdm "refGraftEmitHxFromEdges" (fun _ => refGraftEmitHxFromEdges) (by first | mem_step | simp [refineGraftMod]))
  have kEmit : Meets ws prog (idx "refGraftEmitHxFromEdges")
    ((refGraftEmitHxFromEdgesSpec ws).withCost fun d _ =>
      115 * (d.nEdges + 1)) :=
    h_refGraftEmitHxFromEdges.withCost_mono
      fun d _ => by wr_omega
  have h_refGraftSortedInter := refGraftSortedInter_meets (ws := ws)
    (hdm "refGraftSortedInter" (fun _ => refGraftSortedInter) (by first | mem_step | simp [refineGraftMod]))
  have h_refGraftEmitBlkAdh := refGraftEmitBlkAdh_meets (ws := ws)
    (hdm "refGraftEmitBlkAdh" (fun _ => refGraftEmitBlkAdh) (by first | mem_step | simp [refineGraftMod]))
  have h_refGraftAddBlkEdges := refGraftAddBlkEdges_meets (ws := ws)
    (hdm "refGraftAddBlkEdges" (fun i => refGraftAddBlkEdges (i "refGraftSortedInter")
      (i "refGraftEmitBlkAdh")) (by first | mem_step | simp [refineGraftMod]))
    h_refGraftSortedInter h_refGraftEmitBlkAdh
  have kAddBlk : Meets ws prog (idx "refGraftAddBlkEdges")
    ((refGraftAddBlkEdgesSpec ws).withCost fun d _ =>
      280 * (d.blkL.length * (d.B + 1) + 1)) :=
    h_refGraftAddBlkEdges.withCost_mono
      fun d _ => refGraftModCost_lin 280 150 d.blkL.length d.B (by decide) (by decide)
  have h_refGraftCsrCount := refGraftCsrCount_meets (ws := ws)
    (hdm "refGraftCsrCount" (fun _ => refGraftCsrCount) (by first | mem_step | simp [refineGraftMod]))
  have h_refGraftCsrPrefix := refGraftCsrPrefix_meets (ws := ws)
    (hdm "refGraftCsrPrefix" (fun _ => refGraftCsrPrefix) (by first | mem_step | simp [refineGraftMod]))
  have h_refGraftCsrScatter := refGraftCsrScatter_meets (ws := ws)
    (hdm "refGraftCsrScatter" (fun _ => refGraftCsrScatter) (by first | mem_step | simp [refineGraftMod]))
  have h_refGraftBuildCSR := refGraftBuildCSR_meets (ws := ws)
    (hdm "refGraftBuildCSR" (fun i => refGraftBuildCSR (i "fill") (i "refGraftCsrCount")
      (i "refGraftCsrPrefix") (i "refGraftCsrScatter")) (by first | mem_step | simp [refineGraftMod]))
    hfill h_refGraftCsrCount h_refGraftCsrPrefix h_refGraftCsrScatter
  have kCsr : Meets ws prog (idx "refGraftBuildCSR") ((refGraftBuildCSRSpec ws).withCost fun d _ =>
      224 * (d.N_H + d.M_H + 1)) :=
    h_refGraftBuildCSR.withCost_mono
      fun d _ => by wr_omega
  have h_refGraftRelaxAdj := refGraftRelaxAdj_meets (ws := ws)
    (hdm "refGraftRelaxAdj" (fun _ => refGraftRelaxAdj) (by first | mem_step | simp [refineGraftMod]))
  have h_refGraftBfsOneComp := refGraftBfsOneComp_meets (ws := ws)
    (hdm "refGraftBfsOneComp" (fun i => refGraftBfsOneComp (i "refGraftRelaxAdj"))
      (by first | mem_step | simp [refineGraftMod]))
    h_refGraftRelaxAdj
  have h_refGraftBfsUnbPass := refGraftBfsUnbPass_meets (ws := ws)
    (hdm "refGraftBfsUnbPass" (fun i => refGraftBfsUnbPass (i "refGraftBfsOneComp"))
      (by first | mem_step | simp [refineGraftMod]))
    h_refGraftBfsOneComp
  have h_refGraftBfsBlkPass := refGraftBfsBlkPass_meets (ws := ws)
    (hdm "refGraftBfsBlkPass" (fun _ => refGraftBfsBlkPass) (by first | mem_step | simp [refineGraftMod]))
  have h_refGraftBfsComps := refGraftBfsComps_meets (ws := ws)
    (hdm "refGraftBfsComps" (fun i => refGraftBfsComps (i "fill") (i "refGraftBfsUnbPass")
      (i "refGraftBfsBlkPass")) (by first | mem_step | simp [refineGraftMod]))
    hfill h_refGraftBfsUnbPass h_refGraftBfsBlkPass
  have kComps : Meets ws prog (idx "refGraftBfsComps")
    ((refGraftBfsCompsSpec ws).withCost fun d _ =>
      264 * (d.numV + d.nBlk + d.headL.getD (d.numV + d.nBlk) 0 + 1)) :=
    h_refGraftBfsComps.withCost_mono
      fun d _ => by dsimp only; wr_omega
  have h_refGraftPhase1 := refGraftPhase1_meets (ws := ws)
    (hdm "refGraftPhase1" (fun i => refGraftPhase1 (i "refGraftBfsPrefix") (i "refGraftAssignIds")
      (i "refGraftCollectGEdges") (i "refGraftEmitHxFromEdges") (i "refGraftAddBlkEdges")
        (i "refGraftBuildCSR") (i "refGraftBfsComps")) (by first | mem_step | simp [refineGraftMod]))
    h_refGraftBfsPrefix kAssign kCollect kEmit kAddBlk kCsr kComps
  have h_refGraftContains := refGraftContains_meets (ws := ws)
    (hdm "refGraftContains" (fun _ => refGraftContains) (by first | mem_step | simp [refineGraftMod]))
  have h_refGraftInsertUnique := refGraftInsertUnique_meets (ws := ws)
    (hdm "refGraftInsertUnique" (fun _ => refGraftInsertUnique) (by first | mem_step | simp [refineGraftMod]))
  have h_refGraftInsertSorted := refGraftInsertSorted_meets (ws := ws)
    (hdm "refGraftInsertSorted" (fun i => refGraftInsertSorted (i "refGraftContains")
      (i "refGraftInsertUnique")) (by first | mem_step | simp [refineGraftMod]))
    h_refGraftContains h_refGraftInsertUnique
  have h_refGraftIfaceFromEdges := refGraftIfaceFromEdges_meets (ws := ws)
    (hdm "refGraftIfaceFromEdges" (fun i => refGraftIfaceFromEdges (i "refGraftInsertSorted"))
      (by first | mem_step | simp [refineGraftMod]))
    h_refGraftInsertSorted
  have h_refGraftIfaceBlkRow := refGraftIfaceBlkRow_meets (ws := ws)
    (hdm "refGraftIfaceBlkRow" (fun i => refGraftIfaceBlkRow (i "refGraftInsertSorted"))
      (by first | mem_step | simp [refineGraftMod]))
    h_refGraftInsertSorted
  have h_refGraftIfaceFromBlks := refGraftIfaceFromBlks_meets (ws := ws)
    (hdm "refGraftIfaceFromBlks" (fun i => refGraftIfaceFromBlks (i "refGraftIfaceBlkRow"))
      (by first | mem_step | simp [refineGraftMod]))
    h_refGraftIfaceBlkRow
  have h_refGraftComputeIfaces := refGraftComputeIfaces_meets (ws := ws)
    (hdm "refGraftComputeIfaces" (fun i => refGraftComputeIfaces (i "fill")
      (i "refGraftIfaceFromEdges") (i "refGraftIfaceFromBlks")) (by first | mem_step | simp [refineGraftMod]))
    hfill h_refGraftIfaceFromEdges h_refGraftIfaceFromBlks
  have kIfaces : Meets ws prog (idx "refGraftComputeIfaces")
    ((refGraftComputeIfacesSpec ws).withCost fun d _ =>
      310 * (d.numComps + d.nEdges * (d.B + 1) + d.nBlk * (d.B * d.B + 1) + 1)) :=
    h_refGraftComputeIfaces.withCost_mono
      fun d _ => refGraftModCost_ifaces d.numComps d.nEdges d.nBlk d.B
  have h_refGraftCollectCompNodesBag := refGraftCollectCompNodesBag_meets (ws := ws)
    (hdm "refGraftCollectCompNodesBag" (fun _ => refGraftCollectCompNodesBag)
      (by first | mem_step | simp [refineGraftMod]))
  have h_refGraftCollectCNPass := refGraftCollectCNPass_meets (ws := ws)
    (hdm "refGraftCollectCNPass" (fun i => refGraftCollectCNPass
      (i "refGraftCollectCompNodesBag")) (by first | mem_step | simp [refineGraftMod]))
    h_refGraftCollectCompNodesBag
  have kCollectCN : Meets ws prog (idx "refGraftCollectCNPass")
    ((refGraftCollectCNPassSpec ws).withCost fun d _ =>
      115 * (d.nExp * (d.B + 1) + 1)) :=
    h_refGraftCollectCNPass.withCost_mono
      fun d _ => refGraftModCost_lin 115 90 d.nExp d.B (by decide) (by decide)
  have h_refGraftMergeIntoRow := refGraftMergeIntoRow_meets (ws := ws)
    (hdm "refGraftMergeIntoRow" (fun i => refGraftMergeIntoRow (i "refGraftInsertSorted"))
      (by first | mem_step | simp [refineGraftMod]))
    h_refGraftInsertSorted
  have h_refGraftInterIntoRow := refGraftInterIntoRow_meets (ws := ws)
    (hdm "refGraftInterIntoRow" (fun i => refGraftInterIntoRow (i "refGraftContains")
      (i "refGraftInsertSorted")) (by first | mem_step | simp [refineGraftMod]))
    h_refGraftContains h_refGraftInsertSorted
  have h_refGraftFilterCompIntoRow := refGraftFilterCompIntoRow_meets (ws := ws)
    (hdm "refGraftFilterCompIntoRow" (fun i => refGraftFilterCompIntoRow
      (i "refGraftInsertSorted")) (by first | mem_step | simp [refineGraftMod]))
    h_refGraftInsertSorted
  have h_refGraftMarkCompNodes := refGraftMarkCompNodes_meets (ws := ws)
    (hdm "refGraftMarkCompNodes" (fun _ => refGraftMarkCompNodes) (by first | mem_step | simp [refineGraftMod]))
  have h_refGraftUnmarkCompNodes := refGraftUnmarkCompNodes_meets (ws := ws)
    (hdm "refGraftUnmarkCompNodes" (fun _ => refGraftUnmarkCompNodes) (by first | mem_step | simp [refineGraftMod]))
  have h_refGraftProcessChild := refGraftProcessChild_meets (ws := ws)
    (hdm "refGraftProcessChild" (fun i => refGraftProcessChild (i "refAttachChild")
      (i "refGraftMergeIntoRow")) (by first | mem_step | simp [refineGraftMod]))
    hatt h_refGraftMergeIntoRow
  have h_refGraftBuildNodeXBag := refGraftBuildNodeXBag_meets (ws := ws)
    (hdm "refGraftBuildNodeXBag" (fun i => refGraftBuildNodeXBag (i "refGraftInterIntoRow")
      (i "refGraftProcessChild")) (by first | mem_step | simp [refineGraftMod]))
    h_refGraftInterIntoRow h_refGraftProcessChild
  have h_refGraftBuildNodeBag := refGraftBuildNodeBag_meets (ws := ws)
    (hdm "refGraftBuildNodeBag" (fun i => refGraftBuildNodeBag (i "refGraftMergeIntoRow")
      (i "refGraftFilterCompIntoRow")) (by first | mem_step | simp [refineGraftMod]))
    h_refGraftMergeIntoRow h_refGraftFilterCompIntoRow
  have h_refGraftBuildOneCompNode := refGraftBuildOneCompNode_meets (ws := ws)
    (hdm "refGraftBuildOneCompNode" (fun i => refGraftBuildOneCompNode (i "refGraftBuildNodeXBag")
      (i "refGraftBuildNodeBag")) (by first | mem_step | simp [refineGraftMod]))
    h_refGraftBuildNodeXBag h_refGraftBuildNodeBag
  have h_refGraftBuildOneCompTree := refGraftBuildOneCompTree_meets (ws := ws)
    (hdm "refGraftBuildOneCompTree" (fun i => refGraftBuildOneCompTree
      (i "refGraftBuildOneCompNode")) (by first | mem_step | simp [refineGraftMod]))
    h_refGraftBuildOneCompNode
  have h_refGraftBuildUnbComp := refGraftBuildUnbComp_meets (ws := ws)
    (hdm "refGraftBuildUnbComp" (fun i => refGraftBuildUnbComp (i "refGraftMarkCompNodes")
      (i "refGraftBuildOneCompTree") (i "refGraftUnmarkCompNodes")) (by first | mem_step | simp [refineGraftMod]))
    h_refGraftMarkCompNodes h_refGraftBuildOneCompTree h_refGraftUnmarkCompNodes
  have h_refGraftBuildBlkComp := refGraftBuildBlkComp_meets (ws := ws)
    (hdm "refGraftBuildBlkComp" (fun _ => refGraftBuildBlkComp) (by first | mem_step | simp [refineGraftMod]))
  have h_refGraftBuildOneComp := refGraftBuildOneComp_meets (ws := ws)
    (hdm "refGraftBuildOneComp" (fun i => refGraftBuildOneComp (i "refGraftBuildUnbComp")
      (i "refGraftBuildBlkComp")) (by first | mem_step | simp [refineGraftMod]))
    h_refGraftBuildUnbComp h_refGraftBuildBlkComp
  have h_refGraftBuildCompTreesPass := refGraftBuildCompTreesPass_meets (ws := ws)
    (hdm "refGraftBuildCompTreesPass" (fun i => refGraftBuildCompTreesPass
      (i "refGraftBuildOneComp")) (by first | mem_step | simp [refineGraftMod]))
    h_refGraftBuildOneComp
  have kTrees : Meets ws prog (idx "refGraftBuildCompTreesPass")
    ((refGraftBuildCompTreesPassSpec ws).withCost fun d _ =>
      2200 * (d.totalCompNodes * (d.ctx.B * d.ctx.B + 1) + d.numComps + 1)) :=
    h_refGraftBuildCompTreesPass.withCost_mono
      fun d _ => refGraftModCost_trees d.totalCompNodes d.numComps d.ctx.B
  have h_refGraftPhase2 := refGraftPhase2_meets (ws := ws)
    (hdm "refGraftPhase2" (fun i => refGraftPhase2 (i "fill") (i "refGraftComputeIfaces")
      (i "refGraftCollectCNPass") (i "refGraftBuildCompTreesPass")) (by first | mem_step | simp [refineGraftMod]))
    hfill kIfaces kCollectCN kTrees
  have h_refGraftCopyDXMeta := refGraftCopyDXMeta_meets (ws := ws)
    (hdm "refGraftCopyDXMeta" (fun _ => refGraftCopyDXMeta) (by first | mem_step | simp [refineGraftMod]))
  have h_refGraftDedupRight := refGraftDedupRight_meets (ws := ws)
    (hdm "refGraftDedupRight" (fun _ => refGraftDedupRight) (by first | mem_step | simp [refineGraftMod]))
  have h_refGraftCopyRow := refGraftCopyRow_meets (ws := ws)
    (hdm "refGraftCopyRow" (fun _ => refGraftCopyRow) (by first | mem_step | simp [refineGraftMod]))
  have h_refGraftCopyDXBags := refGraftCopyDXBags_meets (ws := ws)
    (hdm "refGraftCopyDXBags" (fun i => refGraftCopyDXBags (i "refGraftCopyRow"))
      (by first | mem_step | simp [refineGraftMod]))
    h_refGraftCopyRow
  have h_refGraftMarkBagTop := refGraftMarkBagTop_meets (ws := ws)
    (hdm "refGraftMarkBagTop" (fun _ => refGraftMarkBagTop) (by first | mem_step | simp [refineGraftMod]))
  have h_refGraftBfsS := refGraftBfsS_meets (ws := ws)
    (hdm "refGraftBfsS" (fun i => refGraftBfsS (i "refGraftMarkBagTop")) (by first | mem_step | simp [refineGraftMod]))
    h_refGraftMarkBagTop
  have h_refGraftDeepestTopWram := refGraftDeepestTop_meets (ws := ws)
    (hdm "refGraftDeepestTopWram" (fun _ => refGraftDeepestTopWram) (by first | mem_step | simp [refineGraftMod]))
  have h_refGraftFindOneLeaf := refGraftFindOneLeaf_meets (ws := ws)
    (hdm "refGraftFindOneLeaf" (fun i => refGraftFindOneLeaf (i "refGraftDeepestTopWram")
      (i "refFindSubsetLeaf")) (by first | mem_step | simp [refineGraftMod]))
    h_refGraftDeepestTopWram hfsl
  have h_refGraftFindLeavesLoop := refGraftFindLeavesLoop_meets (ws := ws)
    (hdm "refGraftFindLeavesLoop" (fun i => refGraftFindLeavesLoop (i "refGraftFindOneLeaf"))
      (by first | mem_step | simp [refineGraftMod]))
    h_refGraftFindOneLeaf
  have kLeaves : Meets ws prog (idx "refGraftFindLeavesLoop")
    ((refGraftFindLeavesLoopSpec ws).withCost fun d _ =>
      450 * (d.numComps * (d.B * d.B + 1) + 1)) :=
    h_refGraftFindLeavesLoop.withCost_mono
      fun d _ => refGraftModCost_leaves d.numComps d.B
  have h_refGraftClearBagMapV := refGraftClearBagMapV_meets (ws := ws)
    (hdm "refGraftClearBagMapV" (fun _ => refGraftClearBagMapV) (by first | mem_step | simp [refineGraftMod]))
  have h_refGraftClearMapVS := refGraftClearMapVS_meets (ws := ws)
    (hdm "refGraftClearMapVS" (fun i => refGraftClearMapVS (i "refGraftClearBagMapV"))
      (by first | mem_step | simp [refineGraftMod]))
    h_refGraftClearBagMapV
  have h_refGraftGroupByLeaf := refGraftGroupByLeaf_meets (ws := ws)
    (hdm "refGraftGroupByLeaf" (fun _ => refGraftGroupByLeaf) (by first | mem_step | simp [refineGraftMod]))
  have h_refGraftBuildLogTbl := refGraftBuildLogTbl_meets (ws := ws)
    (hdm "refGraftBuildLogTbl" (fun _ => refGraftBuildLogTbl) (by first | mem_step | simp [refineGraftMod]))
  have h_refGraftSumLeafWeightScaled := refGraftSumLeafWeightScaled_meets (ws := ws)
    (hdm "refGraftSumLeafWeightScaled" (fun _ => refGraftSumLeafWeightScaled)
      (by first | mem_step | simp [refineGraftMod]))
  have h_refGraftZeroRange := refGraftZeroRange_meets (ws := ws)
    (hdm "refGraftZeroRange" (fun _ => refGraftZeroRange) (by first | mem_step | simp [refineGraftMod]))
  have h_refGraftBucketCountScaled := refGraftBucketCountScaled_meets (ws := ws)
    (hdm "refGraftBucketCountScaled" (fun _ => refGraftBucketCountScaled)
      (by first | mem_step | simp [refineGraftMod]))
  have h_refGraftBucketPrefix := refGraftBucketPrefix_meets (ws := ws)
    (hdm "refGraftBucketPrefix" (fun _ => refGraftBucketPrefix) (by first | mem_step | simp [refineGraftMod]))
  have h_refGraftBucketScatterScaled := refGraftBucketScatterScaled_meets (ws := ws)
    (hdm "refGraftBucketScatterScaled" (fun _ => refGraftBucketScatterScaled)
      (by first | mem_step | simp [refineGraftMod]))
  have h_refGraftBucketOneLeafScaled := refGraftBucketOneLeafScaled_meets (ws := ws)
    (hdm "refGraftBucketOneLeafScaled" (fun i => refGraftBucketOneLeafScaled
      (i "refGraftSumLeafWeightScaled") (i "refGraftZeroRange") (i "refGraftBucketCountScaled")
        (i "refGraftBucketPrefix") (i "refGraftBucketScatterScaled")) (by first | mem_step | simp [refineGraftMod]))
    h_refGraftSumLeafWeightScaled h_refGraftZeroRange h_refGraftBucketCountScaled
    h_refGraftBucketPrefix h_refGraftBucketScatterScaled
  have h_refGraftBuildBucketTrees := refGraftBuildBucketTrees_meets (ws := ws)
    (hdm "refGraftBuildBucketTrees" (fun i => refGraftBuildBucketTrees (i "ltBuildBalanced"))
      (by first | mem_step | simp [refineGraftMod]))
    hlt
  have h_refGraftJoinSpineWram := refGraftJoinSpineWram_meets (ws := ws)
    (hdm "refGraftJoinSpineWram" (fun _ => refGraftJoinSpineWram) (by first | mem_step | simp [refineGraftMod]))
  have h_refGraftFillBags := refGraftFillBags_meets (ws := ws)
    (hdm "refGraftFillBags" (fun i => refGraftFillBags (i "refGraftCopyRow"))
      (by first | mem_step | simp [refineGraftMod]))
    h_refGraftCopyRow
  have h_refGraftBuildOneLeafTreeU := refGraftBuildOneLeafTreeU_meets (ws := ws)
    (hdm "refGraftBuildOneLeafTreeU" (fun i => refGraftBuildOneLeafTreeU
      (i "refGraftBucketOneLeafScaled") (i "refGraftBuildBucketTrees") (i "refGraftJoinSpineWram")
        (i "refGraftFillBags")) (by first | mem_step | simp [refineGraftMod]))
    h_refGraftBucketOneLeafScaled h_refGraftBuildBucketTrees h_refGraftJoinSpineWram
    h_refGraftFillBags
  have h_refGraftBuildWeightedTreesU := refGraftBuildWeightedTreesU_meets (ws := ws)
    (hdm "refGraftBuildWeightedTreesU" (fun i => refGraftBuildWeightedTreesU
      (i "refGraftBuildOneLeafTreeU")) (by first | mem_step | simp [refineGraftMod]))
    h_refGraftBuildOneLeafTreeU
  have h_refGraftPhase3 := refGraftPhase3_meets (ws := ws)
    (hdm "refGraftPhase3" (fun i => refGraftPhase3 (i "fill") (i "refGraftCopyDXMeta")
      (i "refGraftDedupRight") (i "refGraftCopyDXBags") (i "refGraftBfsS")
        (i "refGraftFindLeavesLoop") (i "refGraftClearMapVS") (i "refGraftGroupByLeaf")
          (i "refGraftBuildLogTbl") (i "refGraftBuildWeightedTreesU")) (by first | mem_step | simp [refineGraftMod]))
    hfill h_refGraftCopyDXMeta h_refGraftDedupRight h_refGraftCopyDXBags h_refGraftBfsS kLeaves
    h_refGraftClearMapVS h_refGraftGroupByLeaf h_refGraftBuildLogTbl
    h_refGraftBuildWeightedTreesU
  have h_refGraftPopFreeIds := refGraftPopFreeIds_meets (ws := ws)
    (hdm "refGraftPopFreeIds" (fun _ => refGraftPopFreeIds) (by first | mem_step | simp [refineGraftMod]))
  have h_refGraftRemapPtrArr := refGraftRemapPtrArr_meets (ws := ws)
    (hdm "refGraftRemapPtrArr" (fun _ => refGraftRemapPtrArr) (by first | mem_step | simp [refineGraftMod]))
  have h_refGraftFillAppNewPar := refGraftFillAppNewPar_meets (ws := ws)
    (hdm "refGraftFillAppNewPar" (fun _ => refGraftFillAppNewPar) (by first | mem_step | simp [refineGraftMod]))
  have h_refGraftInstallGeomPrep := refGraftInstallGeomPrep_meets (ws := ws)
    (hdm "refGraftInstallGeomPrep" (fun i => refGraftInstallGeomPrep (i "refGraftPopFreeIds")
      (i "refGraftRemapPtrArr") (i "refGraftFillAppNewPar")) (by first | mem_step | simp [refineGraftMod]))
    h_refGraftPopFreeIds h_refGraftRemapPtrArr h_refGraftFillAppNewPar
  have h_refGraftInstallNodesZero := refGraftInstallNodesZero_meets (ws := ws)
    (hdm "refGraftInstallNodesZero" (fun i => refGraftInstallNodesZero (i "refGraftCopyRow")
      (i "refGraftZeroRange")) (by first | mem_step | simp [refineGraftMod]))
    h_refGraftCopyRow h_refGraftZeroRange
  have h_refGraftRetireExp := refGraftRetireExp_meets (ws := ws)
    (hdm "refGraftRetireExp" (fun _ => refGraftRetireExp) (by first | mem_step | simp [refineGraftMod]))
  have h_refGraftInstallGeomApply := refGraftInstallGeomApply_meets (ws := ws)
    (hdm "refGraftInstallGeomApply" (fun i => refGraftInstallGeomApply
      (i "refGraftInstallNodesZero") (i "tdReattachApps") (i "refGraftRetireExp"))
        (by first | mem_step | simp [refineGraftMod]))
    h_refGraftInstallNodesZero hreatt h_refGraftRetireExp
  have h_refGraftInstallGeom := refGraftInstallGeom_meets (ws := ws)
    (hdm "refGraftInstallGeom" (fun i => refGraftInstallGeom (i "refGraftInstallGeomPrep")
      (i "refGraftInstallGeomApply")) (by first | mem_step | simp [refineGraftMod]))
    h_refGraftInstallGeomPrep h_refGraftInstallGeomApply
  have kGeom : Meets ws prog (idx "refGraftInstallGeom")
    ((refGraftInstallGeomSpec ws).withCost fun d _ =>
      850 * (d.kNew * (d.B * d.B + 1) + d.nBlk + d.nTot + 1)) :=
    h_refGraftInstallGeom.withCost_mono
      fun d _ => by wr_omega
  have h_refGraftBfsOrder := refGraftBfsOrder_meets (ws := ws)
    (hdm "refGraftBfsOrder" (fun _ => refGraftBfsOrder) (by first | mem_step | simp [refineGraftMod]))
  have kBfsOrder : Meets ws prog (idx "refGraftBfsOrder")
    ((refGraftBfsOrderSpec ws).withCost fun d _ =>
      135 * d.kNew + 40) :=
    h_refGraftBfsOrder.withCost_mono
      fun d _ => by wr_omega
  have h_refGraftReverseArr := refGraftReverseArr_meets (ws := ws)
    (hdm "refGraftReverseArr" (fun _ => refGraftReverseArr) (by first | mem_step | simp [refineGraftMod]))
  have h_refGraftUpdateHeights := refGraftUpdateHeights_meets (ws := ws)
    (hdm "refGraftUpdateHeights" (fun _ => refGraftUpdateHeights) (by first | mem_step | simp [refineGraftMod]))
  have h_refGraftPlaceEdges := refGraftPlaceEdges_meets (ws := ws) (Tplace := fun B => Kx * (B + 1))
    (hdm "refGraftPlaceEdges" (fun i => refGraftPlaceEdges (i "tdPlaceEdge"))
      (by first | mem_step | simp [refineGraftMod]))
    hplaceE
  have kPlace : Meets ws prog (idx "refGraftPlaceEdges")
    ((refGraftPlaceEdgesSpec ws).withCost fun d _ =>
      (Kx + 85) * (d.nEdges * (d.B + 1) + 1)) :=
    h_refGraftPlaceEdges.withCost_mono
      fun d _ => refGraftModCost_place Kx d.nEdges d.B
  have h_refGraftInstallAux := refGraftInstallAux_meets (ws := ws)
    (hdm "refGraftInstallAux" (fun i => refGraftInstallAux (i "refGraftBfsOrder")
      (i "refGraftReverseArr") (i "tdComputeDepths") (i "refGraftUpdateHeights")
        (i "tdUpdateTopList") (i "refGraftPlaceEdges")) (by first | mem_step | simp [refineGraftMod]))
    kBfsOrder h_refGraftReverseArr kDepths h_refGraftUpdateHeights htop kPlace
  have kAux : Meets ws prog (idx "refGraftInstallAux")
    ((refGraftInstallAuxSpec ws).withCost fun d _ =>
      (2 * Kx + 755) * (d.kNew * (d.B * d.B + 1) + d.nEdges * (d.B + 1) + 1)) :=
    h_refGraftInstallAux.withCost_mono
      fun d _ => refGraftModCost_aux Kx _ _
  have h_refGraftStage1 := refGraftStage1_meets (ws := ws)
    (hdm "refGraftStage1" (fun i => refGraftStage1 (i "refGraftPhase1")) (by first | mem_step | simp [refineGraftMod]))
    h_refGraftPhase1
  have h_refGraftStage2 := refGraftStage2_meets (ws := ws)
    (hdm "refGraftStage2" (fun i => refGraftStage2 (i "refGraftPhase2")) (by first | mem_step | simp [refineGraftMod]))
    h_refGraftPhase2
  have h_refGraftStage3 := refGraftStage3_meets (ws := ws)
    (hdm "refGraftStage3" (fun i => refGraftStage3 (i "fill") (i "refGraftPhase3"))
      (by first | mem_step | simp [refineGraftMod]))
    hfill h_refGraftPhase3
  have h_refGraftStage4a := refGraftStage4a_meets (ws := ws)
    (hdm "refGraftStage4a" (fun i => refGraftStage4a (i "refGraftInstallGeom"))
      (by first | mem_step | simp [refineGraftMod]))
    kGeom
  have h_refGraftStage4b := refGraftStage4b_meets (ws := ws)
    (hdm "refGraftStage4b" (fun i => refGraftStage4b (i "refGraftInstallAux") (i "stClearMarks"))
      (by first | mem_step | simp [refineGraftMod]))
    kAux (hdm "stClearMarks" (fun _ => stClearMarks) (by first | mem_step | simp [refineGraftMod]))
  have h_refGraftComponents := refGraftComponents_meets
    (hdm "refGraftComponents" (fun i => refGraftComponents (i "refGraftStage1")
      (i "refGraftStage2") (i "refGraftStage3") (i "refGraftStage4a") (i "refGraftStage4b"))
        (by first | mem_step | simp [refineGraftMod]))
    h_refGraftStage1 h_refGraftStage2 h_refGraftStage3 h_refGraftStage4a h_refGraftStage4b
  exact h_refGraftComponents.withCost_mono fun d _ => Nat.mul_le_mul_right _ (by wr_omega)

end RefineGraftMod

end MinorDecomp.Dyn
