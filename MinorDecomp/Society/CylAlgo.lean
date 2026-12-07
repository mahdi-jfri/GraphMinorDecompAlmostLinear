module

public import MinorDecomp.Society.CylAlgoMods
import MinorDecomp.Planarity.Program
import all MinorDecomp.Society.LiftAlgo
import MinorDecomp.Society.LiftAlgoDrivers
import MinorDecomp.Society.LiftAlgoPhase4
import MinorDecomp.TreeDecomp.CountSort
import MinorDecomp.Wram.Module
import WordRAM.Sep.Tactic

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
  have h_clqIn := emitCliqueInner_meets (w := w)
    (hpHelp.get (n := "lb_emitCliqueInner") (b := fun _ => emitCliqueInner) (by simp [linkedBagHelperMod]))
  have h_clq := emitCliqueEdges_meets (w := w)
    (hpHelp.get (n := "lb_emitCliqueEdges") (b := fun idx => emitCliqueEdges (idx "lb_emitCliqueInner"))
      (by simp [linkedBagHelperMod])) h_clqIn
  have h_joinIn := emitJoinInner_meets (w := w)
    (hpHelp.get (n := "lb_emitJoinInner") (b := fun _ => emitJoinInner) (by simp [linkedBagHelperMod]))
  have h_join := emitJoinEdges_meets (w := w)
    (hpHelp.get (n := "lb_emitJoinEdges") (b := fun idx => emitJoinEdges (idx "lb_emitJoinInner"))
      (by simp [linkedBagHelperMod])) h_joinIn
  have h_emit := emitAugGraph_meets (w := w)
    (hpHelp.get (n := "lb_emitAugGraph")
      (b := fun idx => emitAugGraph (idx "copy") (idx "lb_emitCliqueEdges") (idx "lb_emitJoinEdges"))
      (by simp [linkedBagHelperMod])) hcopy h_clq h_join
  have h_scan := scanOneBag_meets (w := w)
    (hpHelp.get (n := "lb_scanOneBag") (b := fun _ => scanOneBag) (by simp [linkedBagHelperMod]))
  have h_find := findCliqueBag_meets (w := w)
    (hpHelp.get (n := "lb_findCliqueBag") (b := fun idx => findCliqueBag (idx "lb_scanOneBag"))
      (by simp [linkedBagHelperMod])) h_scan
  have h_ext := extractBagMarks_meets (w := w)
    (hpHelp.get (n := "lb_extractBagMarks") (b := fun _ => extractBagMarks) (by simp [linkedBagHelperMod]))
  exact linkedBagMain_meets
    (hpHelp.get (n := "lb_main")
      (b := fun idx => linkedBagMain (idx "lb_emitAugGraph") (idx leanName)
        (idx "lb_findCliqueBag") (idx "lb_extractBagMarks"))
      (by simp [linkedBagHelperMod])) h_emit hlean h_find h_ext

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
  have h_skipCell := lift_skipCell_meets (w := w)
    (hpHelp.get (n := "lift_skipCell") (b := fun _ => lift_skipCell) (by simp [cylLiftMod]))
  have h_skipCells := lift_skipCells_meets (w := w)
    (hpHelp.get (n := "lift_skipCells") (b := fun idx => lift_skipCells (idx "lift_skipCell"))
      (by simp [cylLiftMod])) h_skipCell
  have h_markList := lift_markList_meets (w := w)
    (hpHelp.get (n := "lift_markList") (b := fun _ => lift_markList) (by simp [cylLiftMod]))
  have h_markList30 := lift_markList_meets_30' (w := w)
    (hpHelp.get (n := "lift_markList") (b := fun _ => lift_markList) (by simp [cylLiftMod]))
  have h_markExtO := lift_markExtByOwner_meets (w := w)
    (hpHelp.get (n := "lift_markExtByOwner") (b := fun _ => lift_markExtByOwner) (by simp [cylLiftMod]))
  have h_scanOne := lift_scanOnePorts_meets (w := w)
    (hpHelp.get (n := "lift_scanOnePorts") (b := fun _ => lift_scanOnePorts) (by simp [cylLiftMod]))
  have h_markExtP := lift_markExtByPorts_meets (w := w)
    (hpHelp.get (n := "lift_markExtByPorts") (b := fun idx => lift_markExtByPorts (idx "lift_scanOnePorts"))
      (by simp [cylLiftMod])) h_scanOne
  have h_emitKeepJ := lift_emitKeepJ_meets (w := w)
    (hpHelp.get (n := "lift_emitKeepJ") (b := fun _ => lift_emitKeepJ) (by simp [cylLiftMod]))
  have h_emitExtG := lift_emitExtG_meets (w := w)
    (hpHelp.get (n := "lift_emitExtG") (b := fun _ => lift_emitExtG) (by simp [cylLiftMod]))
  have h_emitRim := lift_emitListRim_meets (w := w)
    (hpHelp.get (n := "lift_emitListRim") (b := fun _ => lift_emitListRim) (by simp [cylLiftMod]))
  have h_emitRings := lift_emitCapRings_meets (w := w)
    (hpHelp.get (n := "lift_emitCapRings") (b := fun _ => lift_emitCapRings) (by simp [cylLiftMod]))
  have h_bfsPush := lift_bfsPush_meets (w := w)
    (hpHelp.get (n := "lift_bfsPush") (b := fun _ => lift_bfsPush) (by simp [cylLiftMod]))
  have h_bfsMap3 := lift_bfsMap3_meets (w := w)
    (hpHelp.get (n := "lift_bfsMap3") (b := fun idx => lift_bfsMap3 (idx "lift_bfsPush"))
      (by simp [cylLiftMod])) h_bfsPush
  have h_markRemPriv := lift_markRemPriv_meets (w := w)
    (hpHelp.get (n := "lift_markRemPriv") (b := fun _ => lift_markRemPriv) (by simp [cylLiftMod]))
  have h_markRemPorts := lift_markRemPorts_meets (w := w)
    (hpHelp.get (n := "lift_markRemPorts") (b := fun idx => lift_markRemPorts (idx "lift_markList"))
      (by simp [cylLiftMod])) h_markList30
  have h_markOneCell := lift_markOneCellRem_meets (w := w)
    (hpHelp.get (n := "lift_markOneCellRem") (b := fun idx => lift_markOneCellRem (idx "lift_markList"))
      (by simp [cylLiftMod])) h_markList30
  have h_markCellsRem := lift_markCellsRem_meets (w := w)
    (hpHelp.get (n := "lift_markCellsRem") (b := fun idx => lift_markCellsRem (idx "lift_markOneCellRem"))
      (by simp [cylLiftMod])) h_markOneCell
  have h_markOuter := lift_markOuterRim_meets (w := w)
    (hpHelp.get (n := "lift_markOuterRim") (b := fun _ => lift_markOuterRim) (by simp [cylLiftMod]))
  have h_markNotSurv := lift_markNotSurv_meets (w := w)
    (hpHelp.get (n := "lift_markNotSurv") (b := fun _ => lift_markNotSurv) (by simp [cylLiftMod]))
  have h_markFV := lift_markFlagVerts_meets (w := w)
    (hpHelp.get (n := "lift_markFlagVerts") (b := fun _ => lift_markFlagVerts) (by simp [cylLiftMod]))
  have h_buildCE := lift_buildCompE_meets (w := w)
    (hpHelp.get (n := "lift_buildCompE") (b := fun _ => lift_buildCompE) (by simp [cylLiftMod]))
  have h_compT1 := lift_computeT1Comp_meets (w := w)
    (hpHelp.get (n := "lift_computeT1Comp") (b := fun _ => lift_computeT1Comp) (by simp [cylLiftMod]))
  have h_findLab := lift_findLabFlag_meets (w := w)
    (hpHelp.get (n := "lift_findLabFlag") (b := fun _ => lift_findLabFlag) (by simp [cylLiftMod]))
  have h_markOnW := lift_markOnWAndRep_meets (w := w)
    (hpHelp.get (n := "lift_markOnWAndRep") (b := fun _ => lift_markOnWAndRep) (by simp [cylLiftMod]))
  have h_findStartΩ := lift_findStartOnOmega_meets (w := w)
    (hpHelp.get (n := "lift_findStartOnOmega") (b := fun _ => lift_findStartOnOmega) (by simp [cylLiftMod]))
  have h_bfs3Scan := lift_bfs3ScanVert_meets (w := w)
    (hpHelp.get (n := "lift_bfs3ScanVert") (b := fun _ => lift_bfs3ScanVert) (by simp [cylLiftMod]))
  have h_bfs3Start := lift_bfs3Start_meets (w := w)
    (hpHelp.get (n := "lift_bfs3Start") (b := fun idx => lift_bfs3Start (idx "lift_bfs3ScanVert"))
      (by simp [cylLiftMod])) h_bfs3Scan
  have h_rotToReach := lift_rotToReachIn_meets (w := w)
    (hpHelp.get (n := "lift_rotToReachIn") (b := fun _ => lift_rotToReachIn) (by simp [cylLiftMod]))
  have h_stackErase := lift_stackLoopErase_meets (w := w)
    (hpHelp.get (n := "lift_stackLoopErase") (b := fun _ => lift_stackLoopErase) (by simp [cylLiftMod]))
  have h_buildCd := lift_buildCdT1AndOnCD_meets (w := w)
    (hpHelp.get (n := "lift_buildCdT1AndOnCD") (b := fun _ => lift_buildCdT1AndOnCD) (by simp [cylLiftMod]))
  have h_buildKept := lift_buildKeptFlags_meets (w := w)
    (hpHelp.get (n := "lift_buildKeptFlags") (b := fun _ => lift_buildKeptFlags) (by simp [cylLiftMod]))
  have h_emitMap := lift_emitOutMap_meets (w := w)
    (hpHelp.get (n := "lift_emitOutMap") (b := fun _ => lift_emitOutMap) (by simp [cylLiftMod]))
  have h_emitOneOrd := lift_emitOneOrdCell_meets (w := w)
    (hpHelp.get (n := "lift_emitOneOrdCell") (b := fun _ => lift_emitOneOrdCell) (by simp [cylLiftMod]))
  have h_emitOrd := lift_emitOrdCells_meets (w := w)
    (hpHelp.get (n := "lift_emitOrdCells") (b := fun idx => lift_emitOrdCells (idx "lift_emitOneOrdCell"))
      (by simp [cylLiftMod])) h_emitOneOrd
  have h_emitVortex := lift_emitVortexCell_meets (w := w)
    (hpHelp.get (n := "lift_emitVortexCell") (b := fun _ => lift_emitVortexCell) (by simp [cylLiftMod]))
  have h_fillOne := lift_fillOne_meets (w := w)
    (hpHelp.get (n := "lift_fillOne") (b := fun _ => lift_fillOne) (by simp [cylLiftMod]))
  have h_p1a := lift_phase1a_meets (w := w)
    (hpHelp.get (n := "lift_phase1a")
      (b := fun idx => lift_phase1a (idx "lift_skipCells") (idx "lift_fillOne")
        (idx "lift_markList") (idx "lift_markExtByOwner") (idx "lift_markExtByPorts"))
      (by simp [cylLiftMod])) h_skipCells h_fillOne h_markList h_markExtO h_markExtP
  have h_p1b := lift_phase1b_meets (w := w)
    (hpHelp.get (n := "lift_phase1b")
      (b := fun idx => lift_phase1b (idx "lift_emitKeepJ") (idx "lift_emitExtG")
        (idx "lift_emitListRim") (idx "lift_emitCapRings") (idx "copy"))
      (by simp [cylLiftMod])) h_emitKeepJ h_emitExtG h_emitRim h_emitRings hcopy
  have h_p2a := lift_phase2a_meets (w := w)
    (hpHelp.get (n := "lift_phase2a")
      (b := fun idx => lift_phase2a (idx "lift_markRemPriv") (idx "lift_markRemPorts")
        (idx "copy") (idx "lift_markList") (idx "lift_markCellsRem"))
      (by simp [cylLiftMod])) h_markRemPriv h_markRemPorts hcopy h_markList h_markCellsRem
  have h_p2b := lift_phase2b_meets (w := w)
    (hpHelp.get (n := "lift_phase2b")
      (b := fun idx => lift_phase2b (idx "lift_markOuterRim") (idx "lift_markNotSurv")
        (idx "lift_bfsMap3") (idx "lift_markFlagVerts") (idx "lift_buildCompE") (idx "lift_computeT1Comp"))
      (by simp [cylLiftMod])) h_markOuter h_markNotSurv h_bfsMap3 h_markFV h_buildCE h_compT1
  have h_p3 := lift_phase3_meets (w := w)
    (hpHelp.get (n := "lift_phase3")
      (b := fun idx => lift_phase3 (idx "lift_findLabFlag") (idx "lift_bfsMap3")
        (idx "lift_markOnWAndRep") (idx "lift_findStartOnOmega") (idx "lift_bfs3Start")
        (idx "lift_rotToReachIn") (idx "lift_stackLoopErase"))
      (by simp [cylLiftMod]))
    h_findLab h_bfsMap3 h_markOnW h_findStartΩ h_bfs3Start h_rotToReach h_stackErase
  have h_p4a := lift_phase4a_meets (w := w)
    (hpHelp.get (n := "lift_phase4a")
      (b := fun idx => lift_phase4a (idx "lift_buildCdT1AndOnCD") (idx "lift_bfsMap3")
        (idx "lift_buildKeptFlags"))
      (by simp [cylLiftMod])) h_buildCd h_bfsMap3 h_buildKept
  have h_p4b1 := lift_phase4b1_meets (w := w)
    (hpHelp.get (n := "lift_phase4b1")
      (b := fun idx => lift_phase4b1 (idx "lift_emitOutMap")) (by simp [cylLiftMod])) h_emitMap
  have h_p4b2 := lift_phase4b2_meets (w := w)
    (hpHelp.get (n := "lift_phase4b2")
      (b := fun idx => lift_phase4b2 (idx "lift_emitOrdCells") (idx "lift_emitVortexCell"))
      (by simp [cylLiftMod])) h_emitOrd h_emitVortex
  have h_p4 := lift_phase4_meets (w := w)
    (hpHelp.get (n := "lift_phase4")
      (b := fun idx => lift_phase4 (idx "lift_phase4a") (idx "lift_phase4b1") (idx "lift_phase4b2"))
      (by simp [cylLiftMod])) h_p4a h_p4b1 h_p4b2
  have h_run1 := lift_run_phase1_disk_meets (w := w)
    (hpHelp.get (n := "lift_run_phase1_disk")
      (b := fun idx => lift_run_phase1_disk (idx "lift_phase1a") (idx "lift_phase1b") (idx diskName))
      (by simp [cylLiftMod])) h_p1a h_p1b hdisk
  have h_run23 := lift_run_phase23_meets (w := w)
    (hpHelp.get (n := "lift_run_phase23")
      (b := fun idx => lift_run_phase23 (idx "lift_phase2a") (idx "lift_phase2b") (idx "lift_phase3"))
      (by simp [cylLiftMod])) h_p2a h_p2b h_p3
  have h_p4w := lift_run_phase4_wrap_meets (w := w)
    (hpHelp.get (n := "lift_run_phase4_wrap")
      (b := fun idx => lift_run_phase4_wrap (idx "lift_phase4")) (by simp [cylLiftMod])) h_p4
  have h_post := lift_run_post_disk_meets (w := w)
    (hpHelp.get (n := "lift_run_post_disk")
      (b := fun idx => lift_run_post_disk (idx "lift_run_phase23") (idx "lift_run_phase4_wrap"))
      (by simp [cylLiftMod])) h_run23 h_p4w
  exact lift_main_meets
    (hpHelp.get (n := "lift_main")
      (b := fun idx => lift_main (idx "lift_run_phase1_disk") (idx "lift_run_post_disk"))
      (by simp [cylLiftMod])) h_run1 h_post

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
  have hemb := buildEmbR_meets (w := w)
    (hpCmp.get (n := "cmp_buildEmbR") (b := fun _ => buildEmbR) (by simp [compactHelperMod]))
  have hvp := emitVertPairs_meets (w := w)
    (hpCmp.get (n := "cmp_emitVertPairs") (b := fun _ => emitVertPairs) (by simp [compactHelperMod]))
  have hep := emitEdgePairs_meets (w := w)
    (hpCmp.get (n := "cmp_emitEdgePairs") (b := fun _ => emitEdgePairs) (by simp [compactHelperMod]))
  have hwlid := writeLocalIds_meets (w := w)
    (hpCmp.get (n := "cmp_writeLocalIds") (b := fun _ => writeLocalIds) (by simp [compactHelperMod]))
  have hepc := emitPieceGraph_meets (w := w)
    (hpCmp.get (n := "cmp_emitPieceGraph") (b := fun _ => emitPieceGraph) (by simp [compactHelperMod]))
  have hdup := isDupProt_meets (w := w)
    (hpCmp.get (n := "cmp_isDupProt") (b := fun _ => isDupProt) (by simp [compactHelperMod]))
  have hbx := buildProtectedX_meets (w := w)
    (hpCmp.get (n := "cmp_buildProtectedX") (b := fun idx => buildProtectedX (idx "cmp_isDupProt"))
      (by simp [compactHelperMod])) hdup
  have hmark := markPortReach_meets (w := w)
    (hpCmp.get (n := "cmp_markPortReach") (b := fun _ => markPortReach) (by simp [compactHelperMod]))
  have hrow := emitSmallCliqueRow_meets (w := w)
    (hpCmp.get (n := "cmp_emitSmallCliqueRow") (b := fun _ => emitSmallCliqueRow)
      (by simp [compactHelperMod]))
  have hclq := emitSmallClique_meets (w := w)
    (hpCmp.get (n := "cmp_emitSmallClique") (b := fun idx => emitSmallClique (idx "cmp_emitSmallCliqueRow"))
      (by simp [compactHelperMod])) hrow
  have herep := emitReplacement_meets (w := w)
    (hpCmp.get (n := "cmp_emitReplacement") (b := fun _ => emitReplacement) (by simp [compactHelperMod]))
  have hbuildPcX := buildPieceAndX_meets (w := w)
    (hpCmp.get (n := "cmp_buildPcX")
      (b := fun idx => buildPieceAndX (idx "cmp_writeLocalIds") (idx "cmp_emitPieceGraph")
        (idx "cmp_buildProtectedX"))
      (by simp [compactHelperMod])) hwlid hepc hbx
  have hbkt := compactBucket_meets (w := w)
    (hpCmp.get (n := "cmp_bucket")
      (b := fun idx => compactBucket (idx "cmp_emitVertPairs") (idx "cmp_emitEdgePairs") (idx "adjBuild"))
      (by simp [compactHelperMod])) hvp hep hadj
  have hinitOut : ∀ M, Meets w p (idx "cmp_initOut") (compactInitOutSpec w M) := fun M =>
    compactInitOut_meets (w := w) (M := M)
      (hpCmp.get (n := "cmp_initOut") (b := fun idx => compactInitOut (idx "copy"))
        (by simp [compactHelperMod])) hcopy
  have hone : ∀ k, Meets w p (idx "cmp_oneComp") (compactOneCompSpec w k m_rm T_rm) := fun k => by
    have htrim := trimAndEmit_meets (w := w) (M := compactOrderBound m_rm k)
      (hpCmp.get (n := "cmp_trimAndEmit")
        (b := fun idx => trimAndEmit (idx "incBuild") (idx "components") (idx "cmp_markPortReach")
          (idx "inducedSubgraph") (idx "cmp_emitReplacement"))
        (by simp [compactHelperMod])) hinc hcomp hmark hind herep
    have hlarge := compactLargeComp_meets (w := w) (k := k) (m := m_rm) (T_rm := T_rm)
      (hpCmp.get (n := "cmp_largeComp")
        (b := fun idx => compactLargeComp (idx "cmp_buildPcX") (idx rmName) (idx "cmp_trimAndEmit"))
        (by simp [compactHelperMod])) hbuildPcX hrm htrim
    exact compactOneComp_meets (w := w) (k := k) (m := m_rm) (T_rm := T_rm)
      (hpCmp.get (n := "cmp_oneComp")
        (b := fun idx => compactOneComp (idx "cmp_largeComp") (idx "cmp_emitSmallClique"))
        (by simp [compactHelperMod])) hlarge hclq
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

private def cylBaseMod (leanName diskName rmName boundName rimName leanFitsName rmFitsName rimFitsName : String) :
    Module String := ⟨
  cylDiskAuxMod.procs ++ cylBasicMod.procs ++ cylCompTorsoMod.procs ++ cylExtMod.procs ++
  (cylMainMod diskName rimName leanFitsName rmFitsName boundName rimFitsName).procs ++
  diskMapMod.procs ++ diskRecsMod.procs ++
  (linkedBagHelperMod leanName).procs ++
  (cylLiftMod diskName).procs ++
  (compactHelperMod "lb_main" rmName boundName).procs ++
  planarityEntryMod.procs ++ arrayMod.procs ++ bucketMod.procs ++
  dfsOrientMod.procs ++ lowptMod.procs ++ solverMod.procs ++ embedMod.procs ++
  Wram.wramGraphMod.procs ++ adjMod.procs ++ countSortMod.procs⟩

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
  cylDiskAuxMod.names ++ cylBasicMod.names ++ cylCompTorsoMod.names ++ cylExtMod.names ++
  (cylMainMod "" "" "" "" "" "").names ++
  diskMapMod.names ++ diskRecsMod.names ++
  (linkedBagHelperMod "").names ++ (cylLiftMod "").names ++ (compactHelperMod "" "" "").names ++
  planarityEntryMod.names ++ arrayMod.names ++ bucketMod.names ++
  dfsOrientMod.names ++ lowptMod.names ++ solverMod.names ++ embedMod.names ++
  Wram.wramGraphMod.names ++ adjMod.names ++ countSortMod.names

private lemma cylBaseMod_names_eq (a b c d e f g h : String) :
    (cylBaseMod a b c d e f g h).names = cylBaseNamesConst := by
  unfold cylBaseMod cylBaseNamesConst
  simp only [Module.names, List.map_append]
  simp only [show (cylMainMod b e f g d h).procs.map Prod.fst = (cylMainMod "" "" "" "" "" "").procs.map Prod.fst from
      (cylMainMod_names b e f g d h).trans (cylMainMod_names "" "" "" "" "" "").symm,
    show (linkedBagHelperMod a).procs.map Prod.fst = (linkedBagHelperMod "").procs.map Prod.fst from
      (linkedBagHelperMod_names a).trans (linkedBagHelperMod_names "").symm,
    show (cylLiftMod b).procs.map Prod.fst = (cylLiftMod "").procs.map Prod.fst from
      (cylLiftMod_names b).trans (cylLiftMod_names "").symm,
    show (compactHelperMod "lb_main" c d).procs.map Prod.fst = (compactHelperMod "" "" "").procs.map Prod.fst from
      (compactHelperMod_names "lb_main" c d).trans (compactHelperMod_names "" "" "").symm]

private theorem cylBaseMod_nodup (a b c d e f g h : String) :
    (cylBaseMod a b c d e f g h).names.Nodup := by
  rw [cylBaseMod_names_eq]
  exact nodup_of_check (by decide +kernel)

private theorem cylBaseMod_no_ext_prefix (a b c d e f g h : String) :
    ∀ s ∈ (cylBaseMod a b c d e f g h).names,
      s.toList.take 3 ≠ ['l', 'n', '_'] ∧
      s.toList.take 4 ≠ ['d', 'k', 'm', '_'] ∧
      s.toList.take 3 ≠ ['r', 'm', '_'] ∧
      s.toList.take 4 ≠ ['r', 'i', 'm', '_'] := by
  rw [cylBaseMod_names_eq]
  have hall : cylBaseNamesConst.all (fun s =>
      decide (s.toList.take 3 ≠ ['l', 'n', '_'] ∧
        s.toList.take 4 ≠ ['d', 'k', 'm', '_'] ∧
        s.toList.take 3 ≠ ['r', 'm', '_'] ∧
        s.toList.take 4 ≠ ['r', 'i', 'm', '_'])) = true := by decide +kernel
  intro s hs
  exact of_decide_eq_true (List.all_eq_true.mp hall s hs)

private theorem cylBaseMod_noRand (a b c d e f g h : String) :
    (cylBaseMod a b c d e f g h).NoRand := by
  intro q hq idx
  simp only [cylBaseMod, List.mem_append] at hq
  rcases hq with (((((((((((((((((((hq | hq) | hq) | hq) | hq) | hq) | hq) | hq) | hq) | hq) |
      hq) | hq) | hq) | hq) | hq) | hq) | hq) | hq) | hq) | hq)
  · exact cylDiskAuxMod_noRand q hq idx
  · exact cylBasicMod_noRand q hq idx
  · exact cylCompTorsoMod_noRand q hq idx
  · exact cylExtMod_noRand q hq idx
  · exact cylMainMod_noRand _ _ _ _ _ _ q hq idx
  · exact cyl_diskMapMod_noRand q hq idx
  · exact cyl_diskRecsMod_noRand q hq idx
  · exact linkedBagHelperMod_noRand _ q hq idx
  · exact cylLiftMod_noRand _ q hq idx
  · exact compactHelperMod_noRand _ _ _ q hq idx
  · exact cyl_planarityEntryMod_noRand q hq idx
  · exact cyl_arrayMod_noRand q hq idx
  · exact cyl_bucketMod_noRand q hq idx
  · exact cyl_dfsOrientMod_noRand q hq idx
  · exact cyl_lowptMod_noRand q hq idx
  · exact cyl_solverMod_noRand q hq idx
  · exact cyl_embedMod_noRand q hq idx
  · exact Wram.wramGraphMod_noRand q hq idx
  · exact adjMod_noRand q hq idx
  · exact cyl_countSortMod_noRand q hq idx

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
  let mAll : Module String :=
    ⟨mBase.procs ++ mLean'.procs ++ mDisk'.procs ++ mRm'.procs ++ mRim'.procs⟩
  have hNoRand : mAll.NoRand := by
    intro q hq idx
    simp only [mAll, List.mem_append] at hq
    rcases hq with (((hq | hq) | hq) | hq) | hq
    · exact cylBaseMod_noRand _ _ _ _ _ _ _ _ q hq idx
    · exact renameModule_noRand _ hLeanNoRand q hq idx
    · exact renameModule_noRand _ hDiskNoRand q hq idx
    · exact renameModule_noRand _ hRmNoRand q hq idx
    · exact renameModule_noRand _ hRimNoRand q hq idx
  have hNodup : mAll.names.Nodup := by
    have hBaseNd : mBase.names.Nodup := cylBaseMod_nodup _ _ _ _ _ _ _ _
    have hBaseNo := cylBaseMod_no_ext_prefix ("ln_" ++ entryLean) ("dkm_" ++ entryDisk)
      ("rm_" ++ entryRm) ("rm_" ++ entryBound) ("rim_" ++ entryRim)
      ("ln_" ++ fitsLean) ("rm_" ++ fitsRm) ("rim_" ++ fitsRim)
    have hLnNd : mLean'.names.Nodup :=
      renameModule_names_nodup (fun _ _ h => by simpa using h) hLeanNodup
    have hDkNd : mDisk'.names.Nodup :=
      renameModule_names_nodup (fun _ _ h => by simpa using h) hDiskNodup
    have hRmNd : mRm'.names.Nodup :=
      renameModule_names_nodup (fun _ _ h => by simpa using h) hRmNodup
    have hRimNd : mRim'.names.Nodup :=
      renameModule_names_nodup (fun _ _ h => by simpa using h) hRimNodup
    have hnames : mAll.names =
        mBase.names ++ (mLean'.names ++ (mDisk'.names ++ (mRm'.names ++ mRim'.names))) := by
      simp [mAll, Module.names, List.map_append, List.append_assoc]
    rw [hnames, List.nodup_append, List.nodup_append, List.nodup_append, List.nodup_append]
    refine ⟨hBaseNd, ⟨hLnNd, ⟨hDkNd, ⟨hRmNd, hRimNd, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · intro a ha b hb hEq
      dsimp only [mRm', mRim'] at ha hb
      rw [renameModule_names, List.mem_map] at ha hb
      obtain ⟨sa, _, rfl⟩ := ha; obtain ⟨sb, _, rfl⟩ := hb
      have := congrArg (fun x => x.toList.take 3) hEq; simp [String.toList_append] at this
    · intro a ha b hb hEq
      dsimp only [mDisk', mRm', mRim'] at ha hb
      rw [renameModule_names, List.mem_map] at ha
      obtain ⟨sa, _, rfl⟩ := ha
      simp only [List.mem_append, renameModule_names, List.mem_map] at hb
      rcases hb with ⟨sb, _, rfl⟩ | ⟨sb, _, rfl⟩
      · have := congrArg (fun x => x.toList.take 3) hEq; simp [String.toList_append] at this
      · have := congrArg (fun x => x.toList.take 3) hEq; simp [String.toList_append] at this
    · intro a ha b hb hEq
      dsimp only [mLean', mDisk', mRm', mRim'] at ha hb
      rw [renameModule_names, List.mem_map] at ha
      obtain ⟨sa, _, rfl⟩ := ha
      simp only [List.mem_append, renameModule_names, List.mem_map] at hb
      rcases hb with ⟨sb, _, rfl⟩ | ⟨sb, _, rfl⟩ | ⟨sb, _, rfl⟩
      · have := congrArg (fun x => x.toList.take 3) hEq; simp [String.toList_append] at this
      · have := congrArg (fun x => x.toList.take 3) hEq; simp [String.toList_append] at this
      · have := congrArg (fun x => x.toList.take 3) hEq; simp [String.toList_append] at this
    · intro a ha b hb
      have hpa := hBaseNo a ha
      dsimp only [mLean', mDisk', mRm', mRim'] at hb
      simp only [List.mem_append, renameModule_names, List.mem_map] at hb
      rcases hb with ⟨sb, _, rfl⟩ | ⟨sb, _, rfl⟩ | ⟨sb, _, rfl⟩ | ⟨sb, _, rfl⟩
      · exact fun hEq => hpa.1 (hEq ▸ by simp [String.toList_append])
      · exact fun hEq => hpa.2.1 (hEq ▸ by simp [String.toList_append])
      · exact fun hEq => hpa.2.2.1 (hEq ▸ by simp [String.toList_append])
      · exact fun hEq => hpa.2.2.2 (hEq ▸ by simp [String.toList_append])
  have hMemMain : "cyl_main" ∈ mAll.names := by
    simp [mAll, mBase, cylBaseMod, cylMainMod, Module.names]
  have hMemFits : "cyl_fits" ∈ mAll.names := by
    simp [mAll, mBase, cylBaseMod, cylMainMod, Module.names]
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
  have hpMain : (cylMainMod ("dkm_" ++ entryDisk) ("rim_" ++ entryRim)
      ("ln_" ++ fitsLean) ("rm_" ++ fitsRm) ("rm_" ++ entryBound) ("rim_" ++ fitsRim)).Placed p idx :=
    fun n b hq => hPlaced n b (by simp [mAll, mBase, cylBaseMod, hq])
  by_cases hw1 : 1 < 2 ^ w
  · -- Submodule placements
    have hpAux : cylDiskAuxMod.Placed p idx := fun n b hq => hPlaced n b (by simp [mAll, mBase, cylBaseMod, hq])
    have hpBas : cylBasicMod.Placed p idx := fun n b hq => hPlaced n b (by simp [mAll, mBase, cylBaseMod, hq])
    have hpCT : cylCompTorsoMod.Placed p idx := fun n b hq => hPlaced n b (by simp [mAll, mBase, cylBaseMod, hq])
    have hpExt : cylExtMod.Placed p idx := fun n b hq => hPlaced n b (by simp [mAll, mBase, cylBaseMod, hq])
    have hpMap : diskMapMod.Placed p idx := fun n b hq => hPlaced n b (by simp [mAll, mBase, cylBaseMod, hq])
    have hpRecs : diskRecsMod.Placed p idx := fun n b hq => hPlaced n b (by simp [mAll, mBase, cylBaseMod, hq])
    have hpLb : (linkedBagHelperMod ("ln_" ++ entryLean)).Placed p idx :=
      fun n b hq => hPlaced n b (by simp [mAll, mBase, cylBaseMod, hq])
    have hpLift : (cylLiftMod ("dkm_" ++ entryDisk)).Placed p idx :=
      fun n b hq => hPlaced n b (by simp [mAll, mBase, cylBaseMod, hq])
    have hpCmp : (compactHelperMod "lb_main" ("rm_" ++ entryRm) ("rm_" ++ entryBound)).Placed p idx :=
      fun n b hq => hPlaced n b (by simp [mAll, mBase, cylBaseMod, hq])
    have hpPlEnt : planarityEntryMod.Placed p idx := fun n b hq => hPlaced n b (by simp [mAll, mBase, cylBaseMod, hq])
    have hpArr : arrayMod.Placed p idx := fun n b hq => hPlaced n b (by simp [mAll, mBase, cylBaseMod, hq])
    have hpBkt : bucketMod.Placed p idx := fun n b hq => hPlaced n b (by simp [mAll, mBase, cylBaseMod, hq])
    have hpDfs : dfsOrientMod.Placed p idx := fun n b hq => hPlaced n b (by simp [mAll, mBase, cylBaseMod, hq])
    have hpLp : lowptMod.Placed p idx := fun n b hq => hPlaced n b (by simp [mAll, mBase, cylBaseMod, hq])
    have hpSol : solverMod.Placed p idx := fun n b hq => hPlaced n b (by simp [mAll, mBase, cylBaseMod, hq])
    have hpEmb : embedMod.Placed p idx := fun n b hq => hPlaced n b (by simp [mAll, mBase, cylBaseMod, hq])
    have hpGraph : Wram.wramGraphMod.Placed p idx := fun n b hq => hPlaced n b (by simp [mAll, mBase, cylBaseMod, hq])
    have hpAdj : adjMod.Placed p idx := fun n b hq => hPlaced n b (by simp [mAll, mBase, cylBaseMod, hq])
    have hpCs : countSortMod.Placed p idx := fun n b hq => hPlaced n b (by simp [mAll, mBase, cylBaseMod, hq])
    have hpLean : mLean.Placed p (idx ∘ fun s => "ln_" ++ s) :=
      placed_of_renameModule (fun n b hq => hPlaced n b (by simp [mAll, mLean', hq]))
    have hpDisk : mDisk.Placed p (idx ∘ fun s => "dkm_" ++ s) :=
      placed_of_renameModule (fun n b hq => hPlaced n b (by simp [mAll, mDisk', hq]))
    have hpRm : mRm.Placed p (idx ∘ fun s => "rm_" ++ s) :=
      placed_of_renameModule (fun n b hq => hPlaced n b (by simp [mAll, mRm', hq]))
    have hpRim : mRim.Placed p (idx ∘ fun s => "rim_" ++ s) :=
      placed_of_renameModule (fun n b hq => hPlaced n b (by simp [mAll, mRim', hq]))
    -- External contract specs
    obtain ⟨h_lean, h_leanF⟩ := hLeanMeets w p (idx ∘ fun s => "ln_" ++ s) hpLean
    have h_disk := (hDiskMeets w p (idx ∘ fun s => "dkm_" ++ s) hpDisk).1
    have h_rmAll := hRmMeets w p (idx ∘ fun s => "rm_" ++ s) hpRm
    have h_rmGraph := h_rmAll.2.2.1
    have h_rmBound := h_rmAll.2.2.2.1
    have h_rmFits := h_rmAll.2.2.2.2
    obtain ⟨h_rim, h_rimF⟩ := hRimMeets w p (idx ∘ fun s => "rim_" ++ s) hpRim
    -- Standard library specs
    have hcopy := copy_meets (w := w) (arrayMod_get hpArr (n := "copy") (s := copy) (by simp [arrayMod]))
    have hfill := fill_meets (w := w) (arrayMod_get hpArr (n := "fill") (s := fill) (by simp [arrayMod]))
    have hpre := prefixSums_meets (w := w) (arrayMod_get hpArr (n := "prefixSums") (s := prefixSums) (by simp [arrayMod]))
    have hcsSlice := copySlice_meets (w := w) (arrayMod_get hpArr (n := "copySlice") (s := copySlice) (by simp [arrayMod]))
    have hadj := adjBuild_meets
      (hpAdj.get (n := "adjBuild") (b := fun idx => adjBuild (idx "adjCount") (idx "prefixSums") (idx "adjFill")) (by simp [adjMod]))
      (adjCount_meets hw1 (hpAdj.get (n := "adjCount") (b := fun _ => adjCount) (by simp [adjMod])))
      hpre
      (adjFill_meets hw1 (hpAdj.get (n := "adjFill") (b := fun _ => adjFill) (by simp [adjMod])))
    have hcs := countSortRec_meets
      (hpCs.get (n := "countSortRec") (b := fun idx => countSortRec (idx "fill") (idx "csCount") (idx "prefixSums") (idx "csFill")) (by simp [countSortMod]))
      hfill
      (csCount_meets (w := w) (hpCs.get (n := "csCount") (b := fun _ => csCount) (by simp [countSortMod])))
      hpre
      (csFill_meets (hpCs.get (n := "csFill") (b := fun idx => csFill (idx "copySlice")) (by simp [countSortMod])) hcsSlice)
    have hpInc := Wram.wramGraphMod_placed_inc hpGraph
    have hinc := Wram.incBuild_meets hw1
      (hpInc.get (n := "incBuild") (b := fun idx => Wram.incBuild (idx "incCount") (idx "prefixSums") (idx "incFill")) (by simp [Wram.incMod]))
      (Wram.incCount_meets hw1 (hpInc.get (n := "incCount") (b := fun _ => Wram.incCount) (by simp [Wram.incMod])))
      hpre
      (Wram.incFill_meets hw1 (hpInc.get (n := "incFill") (b := fun _ => Wram.incFill) (by simp [Wram.incMod])))
    have hpComp := Wram.wramGraphMod_placed_comp hpGraph
    have hcomp := Wram.components_meets hw1
      (hpComp.get (n := "components") (b := fun idx => Wram.components (idx "compScan")) (by simp [Wram.compMod]))
      (Wram.compScan_meets (hpComp.get (n := "compScan") (b := fun _ => Wram.compScan) (by simp [Wram.compMod])))
    have hpOff := Wram.wramGraphMod_placed_compOff hpGraph
    have hoff := Wram.compOff_meets hw1
      (hpOff.get (n := "compOff") (b := fun idx => Wram.compOff (idx "compOffLoop")) (by simp [Wram.compOffMod]))
      (Wram.compOffLoop_meets hw1
        (hpOff.get (n := "compOffLoop") (b := fun idx => Wram.compOffLoop (idx "compOffBfs")) (by simp [Wram.compOffMod]))
        (Wram.compOffBfs_meets hw1
          (hpOff.get (n := "compOffBfs") (b := fun idx => Wram.compOffBfs (idx "compOffScan")) (by simp [Wram.compOffMod]))
          (Wram.compOffScan_meets hw1
            (hpOff.get (n := "compOffScan") (b := fun _ => Wram.compOffScan) (by simp [Wram.compOffMod])))))
    have hpInd := Wram.wramGraphMod_placed_induced hpGraph
    have hind := Wram.inducedSubgraph_meets hw1
      (hpInd.get (n := "inducedSubgraph") (b := fun _ => Wram.inducedSubgraph) (by simp [Wram.inducedMod]))
    have hpSh := Wram.wramGraphMod_placed_simpleShadow hpGraph
    have hshad := Wram.simpleShadow_meets hw1
      (hpSh.get (n := "simpleShadow") (b := fun idx => Wram.simpleShadow (idx "shadowScan")) (by simp [Wram.simpleShadowMod]))
      (Wram.shadowScan_meets hw1 (hpSh.get (n := "shadowScan") (b := fun _ => Wram.shadowScan) (by simp [Wram.simpleShadowMod])))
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
    have hrelSoc := cylRelabelSoc_meets
      (hpMain.get (n := "cyl_relabelSoc")
        (b := fun idx => cylRelabelSoc (idx "cyl_buildVertPerm") (idx "cyl_relabelGraph") (idx "cyl_relabelArr"))
        (by simp [cylMainMod])) hperm hrelG hrelA
    have hlay := cylExtLayout_meets (w := w)
      (hpMain.get (n := "cyl_extLayout") (b := fun _ => cylExtLayout) (by simp [cylMainMod]))
    have hrunExt := cylRunExtRend_meets
      (hpMain.get (n := "cyl_runExtRend")
        (b := fun idx => cylRunExtRend (idx "cyl_extLayout") (idx "cyl_buildExtRend"))
        (by simp [cylMainMod])) hlay hextRend
    have hrunLift := cylRunLift_meets
      (hpMain.get (n := "cyl_runLift")
        (b := fun idx => cylRunLift (idx "lift_main") (idx "cyl_relabelRendition"))
        (by simp [cylMainMod])) hlift hrelR
    have hhit := cylMainHit_meets
      (hpMain.get (n := "cyl_mainHit") (b := fun idx => cylMainHit (idx "cyl_distinguish"))
        (by simp [cylMainMod])) hdist
    have hrmLoop := cylFitsRmLoop_meets
      (hpMain.get (n := "cyl_fitsRmLoop") (b := fun idx => cylFitsRmLoop (idx ("rm_" ++ fitsRm)))
        (by simp [cylMainMod])) h_rmFits
    have hcompM := cylFitsComputeM_meets
      (hpMain.get (n := "cyl_fitsComputeM") (b := fun idx => cylFitsComputeM (idx ("rm_" ++ entryBound)))
        (by simp [cylMainMod])) h_rmBound
    have htail := cylFitsTail_meets
      (hpMain.get (n := "cyl_fitsTail")
        (b := fun idx => cylFitsTail (idx "cyl_fitsComputeM") (idx ("rim_" ++ fitsRim)))
        (by simp [cylMainMod])) hcompM h_rimF
    have hfits := cylFits_meets (fun a d N h => (hRmB a d N h).2)
      (hpMain.get (n := "cyl_fits")
        (b := fun idx => cylFits (idx ("ln_" ++ fitsLean)) (idx "cyl_fitsRmLoop") (idx "cyl_fitsTail"))
        (by simp [cylMainMod])) h_leanF hrmLoop htail
    have hA1 := cylMainMissA1_meets
      (hpMain.get (n := "cyl_missA1")
        (b := fun idx => cylMainMissA1 (idx "lb_main") (idx "cyl_relabelSoc") (idx "cyl_fitsComputeM"))
        (by simp [cylMainMod])) hlb hrelSoc hcompM
    have hA2b := cylMainMissA2b_meets
      (hpMain.get (n := "cyl_missA2b")
        (b := fun idx => cylMainMissA2b (idx "cyl_emitPadSociety") (idx ("dkm_" ++ entryDisk)))
        (by simp [cylMainMod])) hemitPad h_disk
    have hA2 := cylMainMissA2_meets
      (hpMain.get (n := "cyl_missA2")
        (b := fun idx => cylMainMissA2 (idx "cyl_compactOnRelab") (idx "cyl_missA2b"))
        (by simp [cylMainMod])) hcompRel hA2b
    have hB1 := cylMainMissB1_meets
      (hpMain.get (n := "cyl_missB1")
        (b := fun idx => cylMainMissB1 (idx "cyl_relabelSoc") (idx "cyl_torsoBuild") (idx "cyl_emitPadSociety"))
        (by simp [cylMainMod])) hrelSoc htorso hemitPad
    have hB2 := cylMainMissB2_meets (m_rm := m_rm)
      (hpMain.get (n := "cyl_missB2")
        (b := fun idx => cylMainMissB2 (idx ("rim_" ++ entryRim)) (idx "cyl_runExtRend"))
        (by simp [cylMainMod])) h_rim hrunExt
    have hC1 := cylMainMissC1_meets
      (hpMain.get (n := "cyl_missC1") (b := fun idx => cylMainMissC1 (idx "cyl_runLift"))
        (by simp [cylMainMod])) hrunLift
    have hC2 := cylMainMissC2_meets (m_rm := m_rm)
      (hpMain.get (n := "cyl_missC2") (b := fun idx => cylMainMissC2 (idx "cyl_runLift"))
        (by simp [cylMainMod])) hrunLift
    have hC := cylMainMissC_meets
      (hpMain.get (n := "cyl_missC")
        (b := fun idx => cylMainMissC (idx "cyl_missC1") (idx "cyl_missC2"))
        (by simp [cylMainMod])) hC1 hC2
    have hmain := cylMain_meets
      (hpMain.get (n := "cyl_main")
        (b := fun idx => cylMain (idx ("dkm_" ++ entryDisk)) (idx "cyl_mainHit") (idx "cyl_missA1")
          (idx "cyl_missA2") (idx "cyl_missB1") (idx "cyl_missB2") (idx "cyl_missC"))
        (by simp [cylMainMod])) h_disk hhit hA1 hA2 hB1 hB2 hC
    exact ⟨hmain, hfits⟩
  · -- Vacuous case `2 ^ w ≤ 1`: both budgets exceed `1`, so `hp + budget + r < 2 ^ w` is impossible.
    constructor
    · have hp_proc := hpMain.get (n := "cyl_main")
        (b := fun idx => cylMain (idx ("dkm_" ++ entryDisk)) (idx "cyl_mainHit") (idx "cyl_missA1")
          (idx "cyl_missA2") (idx "cyl_missB1") (idx "cyl_missB2") (idx "cyl_missC"))
        (by simp [cylMainMod])
      sep_enter ⟨u, S, r⟩ with hu _ _ _ hhFit
      have hge := (cyl_miss_budget_bounds (C_lean := C_lean) (C'_lean := C'_lean) (C_disk := C_disk)
        (m_rm := m_rm) (T_m := T_m) (T_rm := T_rm) (T_rim := T_rim) (N := S.size) hu).2.2.2.2.2.2
      wr_omega
    · have hp_proc := hpMain.get (n := "cyl_fits")
        (b := fun idx => cylFits (idx ("ln_" ++ fitsLean)) (idx "cyl_fitsRmLoop") (idx "cyl_fitsTail"))
        (by simp [cylMainMod])
      sep_enter ⟨u, N, r⟩ with hfit
      have hge : 2 ≤ fitsSpace (cylFitsDeg dFits_lean dFits_rm dFits_rim dSpace_rm) u N := by
        unfold fitsSpace
        exact le_trans (by wr_omega) (Nat.le_self_pow (by wr_omega) (u + N + 2))
      wr_omega

end

end MinorDecomp
