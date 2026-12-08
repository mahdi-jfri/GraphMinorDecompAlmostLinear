module

public import MinorDecomp.Society.CylAlgoMods
import MinorDecomp.Planarity.Program
import all MinorDecomp.Society.LiftAlgo
import MinorDecomp.Society.LiftAlgoDrivers
import MinorDecomp.Society.LiftAlgoPhase4
import MinorDecomp.TreeDecomp.CountSort
import MinorDecomp.Wram.Module
import MinorDecomp.Wram.LinkAuto
import MinorDecomp.Wram.StdLink
import MinorDecomp.Wram.FastNames
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 8.1 (`Cylinder`) — Complete linkable deterministic module and `CylinderContract`

This file links all verified word-RAM subroutines of **Lemma 8.1 (`Cylinder`)**
(`lem:promised-cylinder`) of M. Hajiaghayi and M. JafariRaviz, *Graph
Minor Decomposition in Almost-Linear Time* (version of November 27, 2026) together with `Disk`
(Lemma 8.3, `diskContract_of_leanContract`), `LinkedBag` (Lemma 8.2), `Compact` (Lemma 8.4),
`Lift` (Lemma 8.7), `Planarity`, and the external contracts into **one** deterministic linkable
`Module String` with entry points `"cyl_main"` (`cylinderSpec`) and `"cyl_fits"`
(`thresholdFitsSpec`), proving:

* `cylinderContract_of_contracts : LeanContract → RootedMinorContract → FindRimContract → CylinderContract`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Planarity

/-! ## Placed-module helpers for `LinkedBag`, `Lift`, and `Compact` subroutines -/

private theorem linkedBagHelperMod_placed_meets {w C' : ℕ} {C : ℕ → ℕ}
    {p : Program} {idx : String → ℕ} {leanName : String}
    (hpHelp : (linkedBagHelperMod leanName).Placed p idx)
    (hcopy : Meets w p (idx "copy") ((copySpec w).withCost fun x _ => 17 * x.1.length + 10))
    (hlean : Meets w p (idx leanName) (leanSpec w C C')) :
    Meets w p (idx "lb_main") (linkedBagSpec w (linkedBagTimeConst C C')) := by
  have h_clqIn := emitCliqueInner_meets (w := w) (get_proc hpHelp "lb_emitCliqueInner")
  have h_clq := emitCliqueEdges_meets (w := w) (get_proc hpHelp "lb_emitCliqueEdges") h_clqIn
  have h_joinIn := emitJoinInner_meets (w := w) (get_proc hpHelp "lb_emitJoinInner")
  have h_join := emitJoinEdges_meets (w := w) (get_proc hpHelp "lb_emitJoinEdges") h_joinIn
  have h_emit := emitAugGraph_meets (w := w) (get_proc hpHelp "lb_emitAugGraph") hcopy h_clq h_join
  have h_scan := scanOneBag_meets (w := w) (get_proc hpHelp "lb_scanOneBag")
  have h_find := findCliqueBag_meets (w := w) (get_proc hpHelp "lb_findCliqueBag") h_scan
  have h_ext := extractBagMarks_meets (w := w) (get_proc hpHelp "lb_extractBagMarks")
  exact linkedBagMain_meets (get_proc hpHelp "lb_main") h_emit hlean h_find h_ext

private theorem lift_markList_meets_30' {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some lift_markList) :
    Meets w prog f ((lift_markListSpec w).withCost fun x _ => 30 * x.1.length + 25) := by
  sep_enter ⟨xs, A, val⟩ with hbound hfitL hfitA hval hw1
  have hlen_enc : (encList xs).length = xs.length + 1 := by simp [encList]
  sep_step
  have hlen0 : (encList xs)[0]'(by wr_omega) = xs.length := rfl
  rw [hlen0] at hlen; subst hlen
  sep_for fun i => ⟨[pList, arr, val, xs.length, i, 0], i ≤ xs.length,
      18 * (xs.length - i) + 5,
      [Assn.list pList (encList xs), Assn.list arr (markListFun (xs.take i) val A)]⟩
  · have hget : (encList xs)[i + 1]'(by wr_omega) = xs[i]'hhi := by simp [encList]
    have hx_lt : xs[i]'hhi < (markListFun (xs.take i) val A).length := by
      rw [markListFun_length]; exact hbound _ (List.getElem_mem hhi)
    sep_step; rw [hget] at hx; subst hx; rw [markListFun_take_succ hhi]; sep_run
  · rw [List.take_length]; sep_run

private def cylLiftMod (diskName : String) : Module String := ⟨[
  ("lift_skipCell", fun _ => lift_skipCell),
  ("lift_skipCells", fun idx => lift_skipCells (idx "lift_skipCell")),
  ("lift_markList", fun _ => lift_markList),
  ("lift_markExtByOwner", fun _ => lift_markExtByOwner),
  ("lift_scanOnePorts", fun _ => lift_scanOnePorts),
  ("lift_markExtByPorts", fun idx => lift_markExtByPorts (idx "lift_scanOnePorts")),
  ("lift_emitKeepJ", fun _ => lift_emitKeepJ),
  ("lift_emitExtG", fun _ => lift_emitExtG),
  ("lift_emitListRim", fun _ => lift_emitListRim),
  ("lift_emitCapRings", fun _ => lift_emitCapRings),
  ("lift_bfsPush", fun _ => lift_bfsPush),
  ("lift_bfsMap3", fun idx => lift_bfsMap3 (idx "lift_bfsPush")),
  ("lift_markRemPriv", fun _ => lift_markRemPriv),
  ("lift_markRemPorts", fun idx => lift_markRemPorts (idx "lift_markList")),
  ("lift_markOneCellRem", fun idx => lift_markOneCellRem (idx "lift_markList")),
  ("lift_markCellsRem", fun idx => lift_markCellsRem (idx "lift_markOneCellRem")),
  ("lift_markOuterRim", fun _ => lift_markOuterRim),
  ("lift_markNotSurv", fun _ => lift_markNotSurv),
  ("lift_markFlagVerts", fun _ => lift_markFlagVerts),
  ("lift_buildCompE", fun _ => lift_buildCompE),
  ("lift_computeT1Comp", fun _ => lift_computeT1Comp),
  ("lift_findLabFlag", fun _ => lift_findLabFlag),
  ("lift_markOnWAndRep", fun _ => lift_markOnWAndRep),
  ("lift_findStartOnOmega", fun _ => lift_findStartOnOmega),
  ("lift_bfs3ScanVert", fun _ => lift_bfs3ScanVert),
  ("lift_bfs3Start", fun idx => lift_bfs3Start (idx "lift_bfs3ScanVert")),
  ("lift_rotToReachIn", fun _ => lift_rotToReachIn),
  ("lift_stackLoopErase", fun _ => lift_stackLoopErase),
  ("lift_buildCdT1AndOnCD", fun _ => lift_buildCdT1AndOnCD),
  ("lift_buildKeptFlags", fun _ => lift_buildKeptFlags),
  ("lift_emitOutMap", fun _ => lift_emitOutMap),
  ("lift_emitOneOrdCell", fun _ => lift_emitOneOrdCell),
  ("lift_emitOrdCells", fun idx => lift_emitOrdCells (idx "lift_emitOneOrdCell")),
  ("lift_emitVortexCell", fun _ => lift_emitVortexCell),
  ("lift_fillOne", fun _ => lift_fillOne),
  ("lift_phase1a", fun idx => lift_phase1a
    (idx "lift_skipCells") (idx "lift_fillOne") (idx "lift_markList")
    (idx "lift_markExtByOwner") (idx "lift_markExtByPorts")),
  ("lift_phase1b", fun idx => lift_phase1b
    (idx "lift_emitKeepJ") (idx "lift_emitExtG") (idx "lift_emitListRim")
    (idx "lift_emitCapRings") (idx "copy")),
  ("lift_phase2a", fun idx => lift_phase2a
    (idx "lift_markRemPriv") (idx "lift_markRemPorts") (idx "copy")
    (idx "lift_markList") (idx "lift_markCellsRem")),
  ("lift_phase2b", fun idx => lift_phase2b
    (idx "lift_markOuterRim") (idx "lift_markNotSurv") (idx "lift_bfsMap3")
    (idx "lift_markFlagVerts") (idx "lift_buildCompE") (idx "lift_computeT1Comp")),
  ("lift_phase3", fun idx => lift_phase3
    (idx "lift_findLabFlag") (idx "lift_bfsMap3") (idx "lift_markOnWAndRep")
    (idx "lift_findStartOnOmega") (idx "lift_bfs3Start") (idx "lift_rotToReachIn")
    (idx "lift_stackLoopErase")),
  ("lift_phase4a", fun idx => lift_phase4a
    (idx "lift_buildCdT1AndOnCD") (idx "lift_bfsMap3") (idx "lift_buildKeptFlags")),
  ("lift_phase4b1", fun idx => lift_phase4b1 (idx "lift_emitOutMap")),
  ("lift_phase4b2", fun idx => lift_phase4b2
    (idx "lift_emitOrdCells") (idx "lift_emitVortexCell")),
  ("lift_phase4", fun idx => lift_phase4
    (idx "lift_phase4a") (idx "lift_phase4b1") (idx "lift_phase4b2")),
  ("lift_run_phase1_disk", fun idx => lift_run_phase1_disk
    (idx "lift_phase1a") (idx "lift_phase1b") (idx diskName)),
  ("lift_run_phase23", fun idx => lift_run_phase23
    (idx "lift_phase2a") (idx "lift_phase2b") (idx "lift_phase3")),
  ("lift_run_phase4_wrap", fun idx => lift_run_phase4_wrap (idx "lift_phase4")),
  ("lift_run_post_disk", fun idx => lift_run_post_disk
    (idx "lift_run_phase23") (idx "lift_run_phase4_wrap")),
  ("lift_main", fun idx => lift_main
    (idx "lift_run_phase1_disk") (idx "lift_run_post_disk"))
]⟩

private theorem cylLiftMod_noRand (diskName : String) : (cylLiftMod diskName).NoRand := by
  unfold cylLiftMod; wram_no_rand

private theorem liftHelperMod_placed_meets {w C_disk : ℕ}
    {p : Program} {idx : String → ℕ} {diskName : String}
    (hpHelp : (cylLiftMod diskName).Placed p idx)
    (hcopy : Meets w p (idx "copy") ((copySpec w).withCost fun x _ => 17 * x.1.length + 10))
    (hdisk : Meets w p (idx diskName) (diskSpec w C_disk)) :
    Meets w p (idx "lift_main") (liftSpec w (fun s N => liftTimeConst C_disk s * (N + 1))) := by
  have h_skipCell := lift_skipCell_meets (w := w) (get_proc hpHelp "lift_skipCell")
  have h_skipCells := lift_skipCells_meets (w := w) (get_proc hpHelp "lift_skipCells") h_skipCell
  have h_markList := lift_markList_meets (w := w) (get_proc hpHelp "lift_markList")
  have h_markList30 := lift_markList_meets_30' (w := w) (get_proc hpHelp "lift_markList")
  have h_markExtO := lift_markExtByOwner_meets (w := w) (get_proc hpHelp "lift_markExtByOwner")
  have h_scanOne := lift_scanOnePorts_meets (w := w) (get_proc hpHelp "lift_scanOnePorts")
  have h_markExtP := lift_markExtByPorts_meets (w := w) (get_proc hpHelp "lift_markExtByPorts") h_scanOne
  have h_emitKeepJ := lift_emitKeepJ_meets (w := w) (get_proc hpHelp "lift_emitKeepJ")
  have h_emitExtG := lift_emitExtG_meets (w := w) (get_proc hpHelp "lift_emitExtG")
  have h_emitRim := lift_emitListRim_meets (w := w) (get_proc hpHelp "lift_emitListRim")
  have h_emitRings := lift_emitCapRings_meets (w := w) (get_proc hpHelp "lift_emitCapRings")
  have h_bfsPush := lift_bfsPush_meets (w := w) (get_proc hpHelp "lift_bfsPush")
  have h_bfsMap3 := lift_bfsMap3_meets (w := w) (get_proc hpHelp "lift_bfsMap3") h_bfsPush
  have h_markRemPriv := lift_markRemPriv_meets (w := w) (get_proc hpHelp "lift_markRemPriv")
  have h_markRemPorts := lift_markRemPorts_meets (w := w) (get_proc hpHelp "lift_markRemPorts") h_markList30
  have h_markOneCell := lift_markOneCellRem_meets (w := w) (get_proc hpHelp "lift_markOneCellRem") h_markList30
  have h_markCellsRem := lift_markCellsRem_meets (w := w) (get_proc hpHelp "lift_markCellsRem") h_markOneCell
  have h_markOuter := lift_markOuterRim_meets (w := w) (get_proc hpHelp "lift_markOuterRim")
  have h_markNotSurv := lift_markNotSurv_meets (w := w) (get_proc hpHelp "lift_markNotSurv")
  have h_markFV := lift_markFlagVerts_meets (w := w) (get_proc hpHelp "lift_markFlagVerts")
  have h_buildCE := lift_buildCompE_meets (w := w) (get_proc hpHelp "lift_buildCompE")
  have h_compT1 := lift_computeT1Comp_meets (w := w) (get_proc hpHelp "lift_computeT1Comp")
  have h_findLab := lift_findLabFlag_meets (w := w) (get_proc hpHelp "lift_findLabFlag")
  have h_markOnW := lift_markOnWAndRep_meets (w := w) (get_proc hpHelp "lift_markOnWAndRep")
  have h_findStartΩ := lift_findStartOnOmega_meets (w := w) (get_proc hpHelp "lift_findStartOnOmega")
  have h_bfs3Scan := lift_bfs3ScanVert_meets (w := w) (get_proc hpHelp "lift_bfs3ScanVert")
  have h_bfs3Start := lift_bfs3Start_meets (w := w) (get_proc hpHelp "lift_bfs3Start") h_bfs3Scan
  have h_rotToReach := lift_rotToReachIn_meets (w := w) (get_proc hpHelp "lift_rotToReachIn")
  have h_stackErase := lift_stackLoopErase_meets (w := w) (get_proc hpHelp "lift_stackLoopErase")
  have h_buildCd := lift_buildCdT1AndOnCD_meets (w := w) (get_proc hpHelp "lift_buildCdT1AndOnCD")
  have h_buildKept := lift_buildKeptFlags_meets (w := w) (get_proc hpHelp "lift_buildKeptFlags")
  have h_emitMap := lift_emitOutMap_meets (w := w) (get_proc hpHelp "lift_emitOutMap")
  have h_emitOneOrd := lift_emitOneOrdCell_meets (w := w) (get_proc hpHelp "lift_emitOneOrdCell")
  have h_emitOrd := lift_emitOrdCells_meets (w := w) (get_proc hpHelp "lift_emitOrdCells") h_emitOneOrd
  have h_emitVortex := lift_emitVortexCell_meets (w := w) (get_proc hpHelp "lift_emitVortexCell")
  have h_fillOne := lift_fillOne_meets (w := w) (get_proc hpHelp "lift_fillOne")
  have h_p1a := lift_phase1a_meets (w := w) (get_proc hpHelp "lift_phase1a")
    h_skipCells h_fillOne h_markList h_markExtO h_markExtP
  have h_p1b := lift_phase1b_meets (w := w) (get_proc hpHelp "lift_phase1b")
    h_emitKeepJ h_emitExtG h_emitRim h_emitRings hcopy
  have h_p2a := lift_phase2a_meets (w := w) (get_proc hpHelp "lift_phase2a")
    h_markRemPriv h_markRemPorts hcopy h_markList h_markCellsRem
  have h_p2b := lift_phase2b_meets (w := w) (get_proc hpHelp "lift_phase2b")
    h_markOuter h_markNotSurv h_bfsMap3 h_markFV h_buildCE h_compT1
  have h_p3 := lift_phase3_meets (w := w) (get_proc hpHelp "lift_phase3")
    h_findLab h_bfsMap3 h_markOnW h_findStartΩ h_bfs3Start h_rotToReach h_stackErase
  have h_p4a := lift_phase4a_meets (w := w) (get_proc hpHelp "lift_phase4a")
    h_buildCd h_bfsMap3 h_buildKept
  have h_p4b1 := lift_phase4b1_meets (w := w) (get_proc hpHelp "lift_phase4b1") h_emitMap
  have h_p4b2 := lift_phase4b2_meets (w := w) (get_proc hpHelp "lift_phase4b2") h_emitOrd h_emitVortex
  have h_p4 := lift_phase4_meets (w := w) (get_proc hpHelp "lift_phase4") h_p4a h_p4b1 h_p4b2
  have h_run1 := lift_run_phase1_disk_meets (w := w) (get_proc hpHelp "lift_run_phase1_disk") h_p1a h_p1b hdisk
  have h_run23 := lift_run_phase23_meets (w := w) (get_proc hpHelp "lift_run_phase23") h_p2a h_p2b h_p3
  have h_p4w := lift_run_phase4_wrap_meets (w := w) (get_proc hpHelp "lift_run_phase4_wrap") h_p4
  have h_post := lift_run_post_disk_meets (w := w) (get_proc hpHelp "lift_run_post_disk") h_run23 h_p4w
  exact lift_main_meets (get_proc hpHelp "lift_main") h_run1 h_post

private theorem compactHelpers_placed_meets {w : ℕ} {m_rm : ℕ → ℕ} {T_rm : ℕ × ℕ → ℕ → ℕ}
    {p : Program} {idx : String → ℕ} {rmName boundName : String}
    (hpCmp : (compactHelperMod "lb_main" rmName boundName).Placed p idx)
    (hcopy : Meets w p (idx "copy") ((copySpec w).withCost fun x _ => 17 * x.1.length + 10))
    (hadj : Meets w p (idx "adjBuild") ((adjBuildSpec w).withCost fun x _ => adjBuildCost x.1 x.2.1.length))
    (hinc : Meets w p (idx "incBuild") ((Wram.incBuildSpec w).withCost fun x _ => Wram.incBuildCost x.1.n x.1.m))
    (hcomp : Meets w p (idx "components") ((Wram.componentsSpec w).withCost fun x _ => Wram.componentsCost x.1.n x.1.m))
    (hind : Meets w p (idx "inducedSubgraph") ((Wram.inducedSubgraphSpec w).withCost fun x _ => Wram.inducedSubgraphCost x.1.n x.1.m))
    (hrm : Meets w p (idx rmName) (rootedGraphSpec w m_rm T_rm)) :
    Meets w p (idx "cmp_buildEmbR") ((buildEmbRSpec w).withCost fun x _ => 40 * x.1.length + 20) ∧
    Meets w p (idx "cmp_bucket") (compactBucketSpec w) ∧
    (∀ M, Meets w p (idx "cmp_initOut") (compactInitOutSpec w M)) ∧
    (∀ k, Meets w p (idx "cmp_oneComp") (compactOneCompSpec w k m_rm T_rm)) ∧
    Meets w p (idx "cmp_emitSmallClique") ((emitSmallCliqueSpec w).withCost fun x _ =>
      75 * (x.2.1 x.2.2.2.1).length * (x.2.1 x.2.2.2.1).length + 65 * (x.2.1 x.2.2.2.1).length + 35) := by
  have hemb := buildEmbR_meets (w := w) (get_proc hpCmp "cmp_buildEmbR")
  have hvp := emitVertPairs_meets (w := w) (get_proc hpCmp "cmp_emitVertPairs")
  have hep := emitEdgePairs_meets (w := w) (get_proc hpCmp "cmp_emitEdgePairs")
  have hwlid := writeLocalIds_meets (w := w) (get_proc hpCmp "cmp_writeLocalIds")
  have hepc := emitPieceGraph_meets (w := w) (get_proc hpCmp "cmp_emitPieceGraph")
  have hdup := isDupProt_meets (w := w) (get_proc hpCmp "cmp_isDupProt")
  have hbx := buildProtectedX_meets (w := w) (get_proc hpCmp "cmp_buildProtectedX") hdup
  have hmark := markPortReach_meets (w := w) (get_proc hpCmp "cmp_markPortReach")
  have hrow := emitSmallCliqueRow_meets (w := w) (get_proc hpCmp "cmp_emitSmallCliqueRow")
  have hclq := emitSmallClique_meets (w := w) (get_proc hpCmp "cmp_emitSmallClique") hrow
  have herep := emitReplacement_meets (w := w) (get_proc hpCmp "cmp_emitReplacement")
  have hbuildPcX := buildPieceAndX_meets (w := w) (get_proc hpCmp "cmp_buildPcX") hwlid hepc hbx
  have hbkt := compactBucket_meets (w := w) (get_proc hpCmp "cmp_bucket") hvp hep hadj
  have hinitOut : ∀ M, Meets w p (idx "cmp_initOut") (compactInitOutSpec w M) := fun M =>
    compactInitOut_meets (w := w) (M := M) (get_proc hpCmp "cmp_initOut") hcopy
  have hone : ∀ k, Meets w p (idx "cmp_oneComp") (compactOneCompSpec w k m_rm T_rm) := fun k => by
    have htrim := trimAndEmit_meets (w := w) (M := compactOrderBound m_rm k)
      (get_proc hpCmp "cmp_trimAndEmit") hinc hcomp hmark hind herep
    have hlarge := compactLargeComp_meets (w := w) (k := k) (m := m_rm) (T_rm := T_rm)
      (get_proc hpCmp "cmp_largeComp") hbuildPcX hrm htrim
    exact compactOneComp_meets (w := w) (k := k) (m := m_rm) (T_rm := T_rm)
      (get_proc hpCmp "cmp_oneComp") hlarge hclq
  exact ⟨hemb, hbkt, hinitOut, hone, hclq⟩

/-! ## `NoRand` helpers for standard and disk/planarity submodules -/

private theorem cyl_diskMapMod_noRand : diskMapMod.NoRand := by unfold diskMapMod; wram_no_rand
private theorem cyl_diskRecsMod_noRand : diskRecsMod.NoRand := by unfold diskRecsMod; wram_no_rand
private theorem cyl_planarityEntryMod_noRand : planarityEntryMod.NoRand := by unfold planarityEntryMod; wram_no_rand
private theorem cyl_arrayMod_noRand : arrayMod.NoRand := by unfold arrayMod; wram_no_rand
private theorem cyl_bucketMod_noRand : bucketMod.NoRand := by unfold bucketMod; wram_no_rand
private theorem cyl_dfsOrientMod_noRand : dfsOrientMod.NoRand := by unfold dfsOrientMod; wram_no_rand
private theorem cyl_lowptMod_noRand : lowptMod.NoRand := by unfold lowptMod; wram_no_rand
private theorem cyl_solverMod_noRand : solverMod.NoRand := by unfold solverMod solverStackMod; wram_no_rand
private theorem cyl_embedMod_noRand : embedMod.NoRand := by unfold embedMod embedTreeMod; wram_no_rand
private theorem cyl_countSortMod_noRand : countSortMod.NoRand := by unfold countSortMod; wram_no_rand

/-! ## Static base module `Nodup` and prefix-disjointness -/

private def cylBaseModList (leanName diskName rmName boundName rimName leanFitsName rmFitsName rimFitsName : String) :
    List (Module String) :=
  [cylDiskAuxMod, cylBasicMod, cylCompTorsoMod, cylExtMod,
   cylMainMod diskName rimName leanFitsName rmFitsName boundName rimFitsName,
   diskMapMod, diskRecsMod,
   linkedBagHelperMod leanName,
   cylLiftMod diskName,
   compactHelperMod "lb_main" rmName boundName,
   planarityEntryMod, arrayMod, bucketMod,
   dfsOrientMod, lowptMod, solverMod, embedMod,
   Wram.wramGraphMod, adjMod, countSortMod]

private def cylBaseMod (leanName diskName rmName boundName rimName leanFitsName rmFitsName rimFitsName : String) :
    Module String :=
  Wram.concatMods (cylBaseModList leanName diskName rmName boundName rimName leanFitsName rmFitsName rimFitsName)

private lemma cylMainMod_names (a b c d e f : String) :
    (cylMainMod a b c d e f).names =
      ["cyl_relabelSoc", "cyl_extLayout", "cyl_runExtRend", "cyl_runLift", "cyl_mainHit",
       "cyl_fitsRmLoop", "cyl_fitsComputeM", "cyl_fitsTail", "cyl_fits",
       "cyl_missA1", "cyl_missA2b", "cyl_missA2", "cyl_missB1", "cyl_missB2",
       "cyl_missC1", "cyl_missC2", "cyl_missC", "cyl_main"] := rfl

private lemma linkedBagHelperMod_names (a : String) :
    (linkedBagHelperMod a).names =
      ["lb_emitCliqueInner", "lb_emitCliqueEdges", "lb_emitJoinInner", "lb_emitJoinEdges",
       "lb_emitAugGraph", "lb_scanOneBag", "lb_findCliqueBag", "lb_extractBagMarks",
       "lb_main"] := rfl

private lemma cylLiftMod_names (a : String) :
    (cylLiftMod a).names =
      ["lift_skipCell", "lift_skipCells", "lift_markList", "lift_markExtByOwner",
       "lift_scanOnePorts", "lift_markExtByPorts", "lift_emitKeepJ", "lift_emitExtG",
       "lift_emitListRim", "lift_emitCapRings", "lift_bfsPush", "lift_bfsMap3",
       "lift_markRemPriv", "lift_markRemPorts", "lift_markOneCellRem", "lift_markCellsRem",
       "lift_markOuterRim", "lift_markNotSurv", "lift_markFlagVerts", "lift_buildCompE",
       "lift_computeT1Comp", "lift_findLabFlag", "lift_markOnWAndRep", "lift_findStartOnOmega",
       "lift_bfs3ScanVert", "lift_bfs3Start", "lift_rotToReachIn", "lift_stackLoopErase",
       "lift_buildCdT1AndOnCD", "lift_buildKeptFlags", "lift_emitOutMap", "lift_emitOneOrdCell",
       "lift_emitOrdCells", "lift_emitVortexCell", "lift_fillOne", "lift_phase1a",
       "lift_phase1b", "lift_phase2a", "lift_phase2b", "lift_phase3", "lift_phase4a",
       "lift_phase4b1", "lift_phase4b2", "lift_phase4",
       "lift_run_phase1_disk", "lift_run_phase23", "lift_run_phase4_wrap",
       "lift_run_post_disk", "lift_main"] := rfl

private lemma compactHelperMod_names (a b c : String) :
    (compactHelperMod a b c).names =
      ["cmp_buildEmbR", "cmp_emitVertPairs", "cmp_emitEdgePairs", "cmp_writeLocalIds",
       "cmp_emitPieceGraph", "cmp_isDupProt", "cmp_buildProtectedX", "cmp_markPortReach",
       "cmp_emitSmallCliqueRow", "cmp_emitSmallClique", "cmp_emitReplacement",
       "cmp_trimAndEmit", "cmp_buildPcX", "cmp_largeComp", "cmp_oneComp", "cmp_loop",
       "cmp_bucket", "cmp_initOut", "cmp_finishOut", "cmp_phase1", "cmp_phase2",
       "cmp_runPhases", "cmp_boundSq", "cmp_main"] := rfl

private def cylBaseNamesConst : List String :=
  (cylBaseModList "" "" "" "" "" "" "" "").flatMap Module.names

private lemma cylBaseMod_names_eq (a b c d e f g h : String) :
    (cylBaseMod a b c d e f g h).names = cylBaseNamesConst := by
  rw [cylBaseMod, Wram.concatMods_names]
  simp only [cylBaseNamesConst, cylBaseModList, List.flatMap_cons, List.flatMap_nil]
  rw [cylMainMod_names, ← cylMainMod_names "" "" "" "" "" "",
      linkedBagHelperMod_names, ← linkedBagHelperMod_names "",
      cylLiftMod_names, ← cylLiftMod_names "",
      compactHelperMod_names, ← compactHelperMod_names "lb_main" "" ""]

private theorem cylBaseMod_nodup (a b c d e f g h : String) :
    (cylBaseMod a b c d e f g h).names.Nodup := by
  rw [cylBaseMod_names_eq]
  fast_names_nodup

private theorem cylBaseNamesConst_no_ext_prefix :
    ∀ s ∈ cylBaseNamesConst,
      (∀ t, s ≠ "ln_" ++ t) ∧ (∀ t, s ≠ "dkm_" ++ t) ∧
      (∀ t, s ≠ "rm_" ++ t) ∧ (∀ t, s ≠ "rim_" ++ t) := by
  fast_names_avoids

private theorem cylBaseMod_noRand (a b c d e f g h : String) :
    (cylBaseMod a b c d e f g h).NoRand := by
  refine Wram.concatMods_noRand fun m hm => ?_
  simp only [cylBaseModList, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cylDiskAuxMod_noRand
  · exact cylBasicMod_noRand
  · exact cylCompTorsoMod_noRand
  · exact cylExtMod_noRand
  · exact cylMainMod_noRand _ _ _ _ _ _
  · exact cyl_diskMapMod_noRand
  · exact cyl_diskRecsMod_noRand
  · exact linkedBagHelperMod_noRand _
  · exact cylLiftMod_noRand _
  · exact compactHelperMod_noRand _ _ _
  · exact cyl_planarityEntryMod_noRand
  · exact cyl_arrayMod_noRand
  · exact cyl_bucketMod_noRand
  · exact cyl_dfsOrientMod_noRand
  · exact cyl_lowptMod_noRand
  · exact cyl_solverMod_noRand
  · exact cyl_embedMod_noRand
  · exact Wram.wramGraphMod_noRand
  · exact adjMod_noRand
  · exact cyl_countSortMod_noRand

/-! ## Main contract theorem: `cylinderContract_of_contracts` -/

public section

/-- **Lemma 8.1 (`Cylinder`, `lem:promised-cylinder`), word-RAM contract**:
assuming `LeanContract` (Claim 5.A), `RootedMinorContract` (Lemma 14.1), and `FindRimContract`
(Theorem 9.1), there exists one deterministic linkable `Module String` (independent of `u`)
providing entry `"cyl_main"` meeting `cylinderSpec w T` and threshold tester `"cyl_fits"` meeting
`thresholdFitsSpec w θ dFits T_f`, with `AlmostLinear T`, `Computable θ`, `AlmostLinear T_f`, and
fixed polynomial degree `d` such that `4 ≤ u → θ u ≤ N → T u N ≤ (N + 2) ^ d`. -/
theorem cylinderContract_of_contracts
    (hLean : LeanContract) (hRm : RootedMinorContract) (hRim : FindRimContract) :
    CylinderContract := by
  have hDisk : DiskContract := diskContract_of_leanContract hLean
  obtain ⟨C_lean, C'_lean, θ_lean, d_lean, dFits_lean, dT_lean, T_fl,
    hC_lean, hθ_lean, hT_fl, hT_fl_poly, hLeanB, mLean, entryLean, fitsLean,
    hLeanNoRand, hLeanNodup, _, _, hLeanMeets⟩ := hLean
  obtain ⟨C_disk, mDisk, entryDisk, _, hDiskNoRand, hDiskNodup, _, _, hDiskMeets⟩ := hDisk
  obtain ⟨T_rm, m_rm, T_m, θ_rm, dSpace_rm, dFits_rm, dT_rm, T_frm,
    hT_rm, hm_rm, hT_m, hθ_rm, hT_frm, hT_frm_poly, hRmB, mRm, _, _, entryRm, entryBound, fitsRm,
    hRmNoRand, hRmNodup, _, _, _, _, _, hRmMeets⟩ := hRm
  obtain ⟨T_rim, θ_rim, e_rim, dFits_rim, dT_rim, T_frim,
    hT_rim, hθ_rim, hT_frim, hT_frim_poly, hRimB, mRim, entryRim, fitsRim,
    hRimNoRand, hRimNodup, _, _, hRimMeets⟩ := hRim
  let mLean' : Module String := renameModule (fun s => "ln_" ++ s) mLean
  let mDisk' : Module String := renameModule (fun s => "dkm_" ++ s) mDisk
  let mRm' : Module String := renameModule (fun s => "rm_" ++ s) mRm
  let mRim' : Module String := renameModule (fun s => "rim_" ++ s) mRim
  let mBase : Module String :=
    cylBaseMod ("ln_" ++ entryLean) ("dkm_" ++ entryDisk) ("rm_" ++ entryRm)
      ("rm_" ++ entryBound) ("rim_" ++ entryRim) ("ln_" ++ fitsLean)
      ("rm_" ++ fitsRm) ("rim_" ++ fitsRim)
  let mAll : Module String := Wram.concatMods [mBase, mLean', mDisk', mRm', mRim']
  have hNoRand : mAll.NoRand := by
    refine Wram.concatMods_noRand fun m hm => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · exact cylBaseMod_noRand _ _ _ _ _ _ _ _
    · exact renameModule_noRand _ hLeanNoRand
    · exact renameModule_noRand _ hDiskNoRand
    · exact renameModule_noRand _ hRmNoRand
    · exact renameModule_noRand _ hRimNoRand
  have hNodup : mAll.names.Nodup := by
    have hnames : mAll.names =
        mBase.names ++
        ([("ln_", mLean.names), ("dkm_", mDisk.names), ("rm_", mRm.names), ("rim_", mRim.names)].flatMap
          fun pl => pl.2.map (pl.1 ++ ·)) := by
      simp only [mAll, Wram.concatMods_names, mLean', mDisk', mRm', mRim', renameModule_names,
        List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [hnames]
    have hpinj : ∀ p : String, Function.Injective (p ++ ·) := fun p a b hab => by
      have := congrArg String.toList hab
      simp only [String.toList_append, List.append_cancel_left_eq] at this
      exact String.toList_inj.mp this
    have htail :
        ([("ln_", mLean.names), ("dkm_", mDisk.names), ("rm_", mRm.names), ("rim_", mRim.names)].flatMap
          fun pl => pl.2.map (pl.1 ++ ·)).Nodup := by
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nodup_append]
      refine ⟨hLeanNodup.map (hpinj "ln_"),
        ⟨hDiskNodup.map (hpinj "dkm_"),
          ⟨hRmNodup.map (hpinj "rm_"), hRimNodup.map (hpinj "rim_"), ?_⟩, ?_⟩, ?_⟩
      · intro x hx y hy hxy
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
        have := congrArg (fun s : String => s.toList.take 2) hxy
        simp [String.toList_append] at this
      · intro x hx y hy hxy
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
        rcases List.mem_append.mp hy with hy | hy <;>
        · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
          have := congrArg (fun s : String => s.toList.head?) hxy
          simp [String.toList_append] at this
      · intro x hx y hy hxy
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
        rcases List.mem_append.mp hy with hy | hy
        · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
          have := congrArg (fun s : String => s.toList.head?) hxy
          simp [String.toList_append] at this
        · rcases List.mem_append.mp hy with hy | hy <;>
          · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
            have := congrArg (fun s : String => s.toList.head?) hxy
            simp [String.toList_append] at this
    rw [List.nodup_append]
    refine ⟨cylBaseMod_nodup _ _ _ _ _ _ _ _, htail, ?_⟩
    intro x hx y hy
    rw [cylBaseMod_names_eq] at hx
    have hno := cylBaseNamesConst_no_ext_prefix x hx
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append, List.mem_map] at hy
    rcases hy with ⟨a, _, rfl⟩ | ⟨a, _, rfl⟩ | ⟨a, _, rfl⟩ | ⟨a, _, rfl⟩
    · exact hno.1 a
    · exact hno.2.1 a
    · exact hno.2.2.1 a
    · exact hno.2.2.2 a
  have hMemMain : "cyl_main" ∈ mAll.names :=
    Wram.mem_concatMods_names_at 0 rfl
      (Wram.mem_concatMods_names_at 4 rfl (by rw [cylMainMod_names]; simp))
  have hMemFits : "cyl_fits" ∈ mAll.names :=
    Wram.mem_concatMods_names_at 0 rfl
      (Wram.mem_concatMods_names_at 4 rfl (by rw [cylMainMod_names]; simp))
  refine ⟨cylBudget C_lean C'_lean C_disk m_rm T_m T_rm T_rim,
    cylThreshold θ_lean θ_rm m_rm θ_rim,
    cylPolyDeg d_lean dSpace_rm e_rim C_disk,
    cylFitsDeg dFits_lean dFits_rm dFits_rim dSpace_rm,
    cylFitsTimeDeg dT_lean dT_rm dT_rim dSpace_rm,
    cylFitsCost θ_rm T_m T_fl T_frm T_frim m_rm,
    almostLinear_cylBudget hC_lean hm_rm hT_m hT_rm hT_rim,
    computable_cylThreshold hθ_lean hθ_rm hm_rm hθ_rim,
    almostLinear_cylFitsCost hT_m hm_rm hT_fl hT_frm hT_frim,
    cylFitsCost_le_fitsSpace (fun a d N h => (hRmB a d N h).2) hT_fl_poly hT_frm_poly hT_frim_poly,
    fun u N hu hθ => cylBudget_poly_bound hLeanB hRmB hRimB hu hθ,
    mAll, "cyl_main", "cyl_fits", hNoRand, hNodup, hMemMain, hMemFits, ?_⟩
  intro w p idx hPlaced
  have hpBase : mBase.Placed p idx := Wram.placed_concatMods_at hPlaced 0 rfl
  have hpMain : (cylMainMod ("dkm_" ++ entryDisk) ("rim_" ++ entryRim)
      ("ln_" ++ fitsLean) ("rm_" ++ fitsRm) ("rm_" ++ entryBound) ("rim_" ++ fitsRim)).Placed p idx :=
    Wram.placed_concatMods_at hpBase 4 rfl
  by_cases hw1 : 1 < 2 ^ w
  · -- Submodule placements (`O(1)`-node indexed extractions)
    have hpAux : cylDiskAuxMod.Placed p idx := Wram.placed_concatMods_at hpBase 0 rfl
    have hpBas : cylBasicMod.Placed p idx := Wram.placed_concatMods_at hpBase 1 rfl
    have hpCT : cylCompTorsoMod.Placed p idx := Wram.placed_concatMods_at hpBase 2 rfl
    have hpExt : cylExtMod.Placed p idx := Wram.placed_concatMods_at hpBase 3 rfl
    have hpMap : diskMapMod.Placed p idx := Wram.placed_concatMods_at hpBase 5 rfl
    have hpRecs : diskRecsMod.Placed p idx := Wram.placed_concatMods_at hpBase 6 rfl
    have hpLb : (linkedBagHelperMod ("ln_" ++ entryLean)).Placed p idx := Wram.placed_concatMods_at hpBase 7 rfl
    have hpLift : (cylLiftMod ("dkm_" ++ entryDisk)).Placed p idx := Wram.placed_concatMods_at hpBase 8 rfl
    have hpCmp : (compactHelperMod "lb_main" ("rm_" ++ entryRm) ("rm_" ++ entryBound)).Placed p idx :=
      Wram.placed_concatMods_at hpBase 9 rfl
    have hpPlEnt : planarityEntryMod.Placed p idx := Wram.placed_concatMods_at hpBase 10 rfl
    have hpArr : arrayMod.Placed p idx := Wram.placed_concatMods_at hpBase 11 rfl
    have hpBkt : bucketMod.Placed p idx := Wram.placed_concatMods_at hpBase 12 rfl
    have hpDfs : dfsOrientMod.Placed p idx := Wram.placed_concatMods_at hpBase 13 rfl
    have hpLp : lowptMod.Placed p idx := Wram.placed_concatMods_at hpBase 14 rfl
    have hpSol : solverMod.Placed p idx := Wram.placed_concatMods_at hpBase 15 rfl
    have hpEmb : embedMod.Placed p idx := Wram.placed_concatMods_at hpBase 16 rfl
    have hpGraph : Wram.wramGraphMod.Placed p idx := Wram.placed_concatMods_at hpBase 17 rfl
    have hpAdj : adjMod.Placed p idx := Wram.placed_concatMods_at hpBase 18 rfl
    have hpCs : countSortMod.Placed p idx := Wram.placed_concatMods_at hpBase 19 rfl
    have hpLean : mLean.Placed p (idx ∘ fun s => "ln_" ++ s) :=
      placed_of_renameModule (Wram.placed_concatMods_at hPlaced 1 rfl)
    have hpDisk : mDisk.Placed p (idx ∘ fun s => "dkm_" ++ s) :=
      placed_of_renameModule (Wram.placed_concatMods_at hPlaced 2 rfl)
    have hpRm : mRm.Placed p (idx ∘ fun s => "rm_" ++ s) :=
      placed_of_renameModule (Wram.placed_concatMods_at hPlaced 3 rfl)
    have hpRim : mRim.Placed p (idx ∘ fun s => "rim_" ++ s) :=
      placed_of_renameModule (Wram.placed_concatMods_at hPlaced 4 rfl)
    -- External contract specs
    obtain ⟨h_lean, h_leanF⟩ := hLeanMeets w p (idx ∘ fun s => "ln_" ++ s) hpLean
    have h_disk := (hDiskMeets w p (idx ∘ fun s => "dkm_" ++ s) hpDisk).1
    have h_rmAll := hRmMeets w p (idx ∘ fun s => "rm_" ++ s) hpRm
    have h_rmGraph := h_rmAll.2.2.1
    have h_rmBound := h_rmAll.2.2.2.1
    have h_rmFits := h_rmAll.2.2.2.2
    obtain ⟨h_rim, h_rimF⟩ := hRimMeets w p (idx ∘ fun s => "rim_" ++ s) hpRim
    -- Standard and `Wram` library specs (pre-wired via `StdLink`)
    have hcopy := Wram.arrayMod_copy_meets (w := w) hpArr
    have hfill := Wram.arrayMod_fill_meets (w := w) hpArr
    have hpre := Wram.arrayMod_prefixSums_meets (w := w) hpArr
    have hcsSlice := Wram.arrayMod_copySlice_meets (w := w) hpArr
    have hadj := Wram.adjMod_adjBuild_meets hw1 hpArr hpAdj
    have hcs := countSortRec_meets (get_proc hpCs "countSortRec") hfill
      (csCount_meets (w := w) (get_proc hpCs "csCount")) hpre
      (csFill_meets (get_proc hpCs "csFill") hcsSlice)
    have hinc := Wram.wramGraphMod_incBuild_meets hw1 hpArr hpGraph
    have hcomp := Wram.wramGraphMod_components_meets hw1 hpGraph
    have hoff := Wram.wramGraphMod_compOff_meets hw1 hpGraph
    have hind := Wram.wramGraphMod_inducedSubgraph_meets hw1 hpGraph
    have hshad := Wram.wramGraphMod_simpleShadow_meets hw1 hpGraph
    have hplan := planarity_meets_placed w hpPlEnt hpArr hpBkt hpDfs hpLp hpSol hpEmb
    -- Assemble all submodules
    have hlb := linkedBagHelperMod_placed_meets hpLb hcopy h_lean
    have hlift := liftHelperMod_placed_meets hpLift hcopy h_disk
    obtain ⟨hemb, hbkt, hinitOut, hone, hclq⟩ :=
      compactHelpers_placed_meets hpCmp hcopy hadj hinc hcomp hind h_rmGraph
    obtain ⟨hperm, hrelA, hrelG, hrelR, hdist, hmk, hfv, hovg, hoeg, hpts⟩ :=
      cylBasicMod_placed_meets hpBas hcopy
    obtain ⟨hcompRel, htorso, hemitPad⟩ :=
      cylCompTorsoMod_placed_meets hT_rm hpCT hcopy hinc hind hoff hemb hbkt hinitOut hone hclq
        hmk hfv hovg hoeg hpts
    have hextRend := cylExtMod_placed_meets hpExt hpAux hpMap hpRecs hcopy hadj hcs hinc hshad hplan
    -- Assemble `cylMainMod`
    have hrelSoc := cylRelabelSoc_meets (get_proc hpMain "cyl_relabelSoc") hperm hrelG hrelA
    have hlay := cylExtLayout_meets (w := w) (get_proc hpMain "cyl_extLayout")
    have hrunExt := cylRunExtRend_meets (get_proc hpMain "cyl_runExtRend") hlay hextRend
    have hrunLift := cylRunLift_meets (get_proc hpMain "cyl_runLift") hlift hrelR
    have hhit := cylMainHit_meets (get_proc hpMain "cyl_mainHit") hdist
    have hrmLoop := cylFitsRmLoop_meets (get_proc hpMain "cyl_fitsRmLoop") h_rmFits
    have hcompM := cylFitsComputeM_meets (get_proc hpMain "cyl_fitsComputeM") h_rmBound
    have htail := cylFitsTail_meets (get_proc hpMain "cyl_fitsTail") hcompM h_rimF
    have hfits := cylFits_meets (fun a d N h => (hRmB a d N h).2)
      (get_proc hpMain "cyl_fits") h_leanF hrmLoop htail
    have hA1 := cylMainMissA1_meets (get_proc hpMain "cyl_missA1") hlb hrelSoc hcompM
    have hA2b := cylMainMissA2b_meets (get_proc hpMain "cyl_missA2b") hemitPad h_disk
    have hA2 := cylMainMissA2_meets (get_proc hpMain "cyl_missA2") hcompRel hA2b
    have hB1 := cylMainMissB1_meets (get_proc hpMain "cyl_missB1") hrelSoc htorso hemitPad
    have hB2 := cylMainMissB2_meets (m_rm := m_rm) (get_proc hpMain "cyl_missB2") h_rim hrunExt
    have hC1 := cylMainMissC1_meets (get_proc hpMain "cyl_missC1") hrunLift
    have hC2 := cylMainMissC2_meets (m_rm := m_rm) (get_proc hpMain "cyl_missC2") hrunLift
    have hC := cylMainMissC_meets (get_proc hpMain "cyl_missC") hC1 hC2
    have hmain := cylMain_meets (get_proc hpMain "cyl_main") h_disk hhit hA1 hA2 hB1 hB2 hC
    exact ⟨hmain, hfits⟩
  · -- Vacuous case `2 ^ w ≤ 1`: both budgets exceed `1`, so `hp + budget + r < 2 ^ w` is impossible.
    constructor
    · have hp_proc := get_proc hpMain "cyl_main"
      sep_enter ⟨u, S, r⟩ with hu _ _ _ hhFit
      have hge := (cyl_miss_budget_bounds (C_lean := C_lean) (C'_lean := C'_lean) (C_disk := C_disk)
        (m_rm := m_rm) (T_m := T_m) (T_rm := T_rm) (T_rim := T_rim) (N := S.size) hu).2.2.2.2.2.2
      wr_omega
    · have hp_proc := get_proc hpMain "cyl_fits"
      sep_enter ⟨u, N, r⟩ with hfit
      have hge : 2 ≤ fitsSpace (cylFitsDeg dFits_lean dFits_rm dFits_rim dSpace_rm) u N := by
        unfold fitsSpace
        exact le_trans (by wr_omega) (Nat.le_self_pow (by wr_omega) (u + N + 2))
      wr_omega

end

end MinorDecomp
