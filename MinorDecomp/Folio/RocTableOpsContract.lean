module

public import MinorDecomp.Folio.RocTableOps

import MinorDecomp.Folio.RocTableOpsRealize
import MinorDecomp.Folio.RocTableOpsLiftMain
import MinorDecomp.Folio.FewerNamesQueryAlgo
import MinorDecomp.Folio.LiftLocalMainAlgo
import MinorDecomp.Folio.RootedMinorRealizeAlgo
import MinorDecomp.Folio.GenericFolioTables
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastNames
import MinorDecomp.Wram.LinkAuto
import MinorDecomp.Wram.StdLink
import MinorDecomp.Wram.FastArithHook

/-!
# Linked deterministic Word-RAM module contract for Section 14 table operations (`TableOpsContract`)

This file links Entry 1 (`rocTableToGraphMod`, `MinorDecomp/Folio/RocTableOpsRealize.lean`) and
Entry 2 (`rocLiftBagStepMod`, `MinorDecomp/Folio/RocTableOpsLiftMain.lean`) together with their
shared deterministic helper modules into a single parameter-free deterministic `Module String`
(`rocTableOpsMod`), proving `tableOpsContract : TableOpsContract`.
-/

public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 1: Unified Deterministic Module `rocTableOpsMod` -/

/-- Minimal single-procedure module exposing `rm_findRealizingGraphBump` (calling `rm_tryOrderN`). -/
private def rocFindBumpMod : Module String := ⟨[
  ("rm_findRealizingGraphBump", fun idx => findRealizingGraphBumpProg (idx "rm_tryOrderN"))
]⟩

private theorem rocFindBumpMod_noRand : rocFindBumpMod.NoRand := by
  unfold rocFindBumpMod; wram_no_rand

private def rocTableOpsMods : List (Module String) := [
  WordRAM.Std.arrayMod,
  WordRAM.Std.adjMod,
  gfTablesMod,
  fewerNamesBaseMod,
  rowIsoMod,
  rowModelMod,
  realizeMod,
  tableQueryMod,
  liftLocalDecompMod,
  rocFindBumpMod,
  rocTableToGraphMod,
  rocLiftBagStepMod
]

/-- Single deterministic parameter-free `Module String` implementing both `tableToGraph`
(`"rocTableToGraph"`) and `liftBagStep` (`"rocLiftBagStep"`). -/
private def rocTableOpsMod : Module String :=
  ⟨linkProcs rocTableOpsMods⟩

private theorem rocTableOpsMod_noRand : rocTableOpsMod.NoRand := by
  intro q hq idx
  simp only [rocTableOpsMod, rocTableOpsMods, linkProcs, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.mem_append] at hq
  rcases hq with hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq
  · exact (by unfold WordRAM.Std.arrayMod; wram_no_rand : WordRAM.Std.arrayMod.NoRand) q hq idx
  · exact (by unfold WordRAM.Std.adjMod; wram_no_rand : WordRAM.Std.adjMod.NoRand) q hq idx
  · exact gfTablesMod_noRand q hq idx
  · exact fewerNamesBaseMod_noRand q hq idx
  · exact rowIsoMod_noRand q hq idx
  · exact rowModelMod_noRand q hq idx
  · exact realizeMod_noRand q hq idx
  · exact tableQueryMod_noRand q hq idx
  · exact liftLocalDecompMod_noRand q hq idx
  · exact rocFindBumpMod_noRand q hq idx
  · exact rocTableToGraphMod_noRand q hq idx
  · exact rocLiftBagStepMod_noRand q hq idx

private def rocTableOpsNameList : List String :=
  rocTableOpsMods.flatMap Module.names

private theorem rocTableOpsMod_names_eq :
    rocTableOpsMod.names = rocTableOpsNameList := by
  simp only [rocTableOpsMod, rocTableOpsNameList, rocTableOpsMods, linkProcs, Module.names,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append]

private theorem rocTableOpsMod_names_nodup : rocTableOpsMod.names.Nodup := by
  rw [rocTableOpsMod_names_eq]
  fast_names_nodup

private theorem rocTableToGraph_mem_names : "rocTableToGraph" ∈ rocTableOpsMod.names := by
  rw [rocTableOpsMod_names_eq]; fast_names_mem

private theorem rocLiftBagStep_mem_names : "rocLiftBagStep" ∈ rocTableOpsMod.names := by
  rw [rocTableOpsMod_names_eq]; fast_names_mem

/-! ## Section 2: `w = 0` Vacuity and Placement Verification -/

private lemma placed_of_mem {m : Module String} {prog : Program} {idx : String → ℕ}
    (hP : rocTableOpsMod.Placed prog idx) (hm : m ∈ rocTableOpsMods) :
    m.Placed prog idx :=
  fun n b hq => hP n b (List.mem_flatMap.mpr ⟨m, hm, hq⟩)

private theorem tableOps_vacuous_of_le_one {w : ℕ} {prog : Program} {f1 f2 : ℕ} {b1 b2 : Stmt}
    (hp1 : prog.procs[f1]? = some b1) (hp2 : prog.procs[f2]? = some b2)
    (hw : ¬ (1 < 2 ^ w)) :
    Meets w prog f1 (tableToGraphSpec w (fun p => folioPreserverBound p.1 p.2) rocTableToGraphConst) ∧
    Meets w prog f2 (liftBagStepSpec w rocLiftBagConst) := by
  constructor
  · refine ⟨b1, hp1, fun inp args => ?_⟩
    have hbot : (tableToGraphSpec w (fun p => folioPreserverBound p.1 p.2) rocTableToGraphConst).pre inp args ≤ ⊥ := by
      simp only [tableToGraphSpec, mul_assoc]
      exact Assn.pure_mul_le.mpr fun hcond => by
        exfalso
        have hC : 300 ≤ rocTableToGraphConst (inp.S.length, inp.d') := by
          unfold rocTableToGraphConst; dsimp only
          exact le_trans (by decide : 300 ≤ 1000) (Nat.le_add_left _ _)
        have hbud : 300 ≤ rocTableToGraphConst (inp.S.length, inp.d') *
            ((encodeConcreteRows inp.rows).length + inp.S.length * inp.S.length + 1) := by
          calc 300 ≤ rocTableToGraphConst (inp.S.length, inp.d') * 1 := by wr_omega
            _ ≤ _ := Nat.mul_le_mul_left _ (by wr_omega)
        have hhp := hcond.2.2.2.2.2.2
        wr_omega
    intro ρ _ c _ s hc _
    have hbot' : ⌜ρ.regs = argRegs args⌝ *
        (tableToGraphSpec w (fun p => folioPreserverBound p.1 p.2) rocTableToGraphConst).pre inp args ≤ ⊥ := by
      calc _ ≤ ⌜ρ.regs = argRegs args⌝ * ⊥ := by gcongr
        _ = ⊥ := Assn.mul_bot _
    exact False.elim (hbot' c s hc)
  · refine ⟨b2, hp2, fun inp args => ?_⟩
    have hbot : (liftBagStepSpec w rocLiftBagConst).pre inp args ≤ ⊥ := by
      simp only [liftBagStepSpec, mul_assoc]
      exact Assn.pure_mul_le.mpr fun hcond => by
        exfalso
        exact hw hcond.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2
    intro ρ _ c _ s hc _
    have hbot' : ⌜ρ.regs = argRegs args⌝ * (liftBagStepSpec w rocLiftBagConst).pre inp args ≤ ⊥ := by
      calc _ ≤ ⌜ρ.regs = argRegs args⌝ * ⊥ := by gcongr
        _ = ⊥ := Assn.mul_bot _
    exact False.elim (hbot' c s hc)

private lemma meets_withCost_mono {w : ℕ} {p : Program} {f : ℕ} {α : Type} {S : Spec α}
    {c₁ c₂ : α → List ℕ → ℕ}
    (hle : ∀ x args, c₁ x args ≤ c₂ x args)
    (hm : Meets w p f (S.withCost c₁)) :
    Meets w p f (S.withCost c₂) := by
  obtain ⟨body, hbody, htri⟩ := hm
  refine ⟨body, hbody, fun x args => ?_⟩
  refine WordRAM.Tri.post_gc
    ((((htri x args).frame (R := $ ((c₂ x args : ℤ) - (c₁ x args : ℤ)))).mono_pre fun ρ => ?_).mono_post
      (Q' := fun o _ => (S.withCost c₂).post x args o.value * Assn.gc) fun o _ => ?_)
  · dsimp only [Spec.withCost]
    have hcr : $ ((c₂ x args : ℕ) : ℤ) =
        $ ((c₁ x args : ℕ) : ℤ) * $ ((c₂ x args : ℤ) - (c₁ x args : ℤ)) := by
      rw [← Assn.credits_add]; congr 1; ring
    rw [hcr]; exact le_of_eq (by ac_rfl)
  · exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (by
      have := hle x args; wr_omega))

private lemma list_map_len_sum_le_start {f : ℕ → List ℕ} {l : List ℕ} {n : ℕ}
    (hnd : l.Nodup) (hlt : ∀ i ∈ l, i < n) :
    (l.map fun i => (f i).length).sum ≤ start f n := by
  have hst : ∀ m, start f m = ∑ i ∈ Finset.range m, (f i).length := by
    intro m; induction m with
    | zero => simp [start]
    | succ m ih => rw [start_succ, ih, Finset.sum_range_succ]
  rw [hst n, ← List.sum_toFinset _ hnd]
  exact Finset.sum_le_sum_of_subset (fun i hi => Finset.mem_range.mpr (hlt i (List.mem_toFinset.mp hi)))

private lemma rocEmitAllChildTasks_weaken_cost {w : ℕ} {prog : Program} {f : ℕ}
    (hm : Meets w prog f ((rocEmitAllChildTasksSpec w).withCost fun x _ =>
      rocEmitAllChildTasksCost x.eMax x.usedList.length
        (x.usedList.map fun i => (x.trFn i).length).sum
        (x.usedList.map fun i => (x.jnFn i).length).sum)) :
    Meets w prog f ((rocEmitAllChildTasksSpec w).withCost fun x _ =>
      rocEmitAllChildTasksCost x.eMax x.usedList.length
        (start x.trFn x.V.chSeps.length) (start x.jnFn x.V.chSeps.length)) := by
  obtain ⟨body, hbody, htri⟩ := hm
  refine ⟨body, hbody, fun x args => ?_⟩
  let c₁ := rocEmitAllChildTasksCost x.eMax x.usedList.length
    (x.usedList.map fun i => (x.trFn i).length).sum
    (x.usedList.map fun i => (x.jnFn i).length).sum
  let c₂ := rocEmitAllChildTasksCost x.eMax x.usedList.length
    (start x.trFn x.V.chSeps.length) (start x.jnFn x.V.chSeps.length)
  by_cases hle : c₁ ≤ c₂
  · refine WordRAM.Tri.post_gc
      ((((htri x args).frame (R := $ ((c₂ : ℤ) - (c₁ : ℤ)))).mono_pre fun ρ => ?_).mono_post
        (Q' := fun o _ => ((rocEmitAllChildTasksSpec w).withCost fun x _ =>
          rocEmitAllChildTasksCost x.eMax x.usedList.length
            (start x.trFn x.V.chSeps.length) (start x.jnFn x.V.chSeps.length)).post x args o.value * Assn.gc)
        fun o _ => ?_)
    · dsimp only [Spec.withCost]
      have hcr : $ ((c₂ : ℕ) : ℤ) = $ ((c₁ : ℕ) : ℤ) * $ ((c₂ : ℤ) - (c₁ : ℤ)) := by
        rw [← Assn.credits_add]; congr 1; ring
      change ⌜ρ = argRegs args⌝ * ((rocEmitAllChildTasksSpec w).pre x args * $ ((c₂ : ℕ) : ℤ)) ≤ _
      rw [hcr]; exact le_of_eq (by ac_rfl)
    · exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (by wr_omega))
  · -- Contradict `¬ (c₁ ≤ c₂)` using `RocBagScannedData` inside `pre`
    intro ρ _ c _ s hc _
    exfalso
    have hpre_bot : (rocEmitAllChildTasksSpec w).pre x args ≤ ⊥ := by
      simp only [rocEmitAllChildTasksSpec, mul_assoc]
      refine Assn.pure_mul_le.mpr fun hcond => ?_
      exfalso
      have hSc := hcond.2.2.2.2.2.2.1
      have htr := list_map_len_sum_le_start (f := x.trFn) hSc.used_nd hSc.used_lt
      have hjn := list_map_len_sum_le_start (f := x.jnFn) hSc.used_nd hSc.used_lt
      apply hle
      dsimp only [c₁, c₂]
      unfold rocEmitAllChildTasksCost
      have h1 := Nat.mul_le_mul_right rocChildPerTrCost htr
      have h2 := Nat.mul_le_mul_right (rocChildPerJnCost x.eMax) hjn
      wr_omega
    have hbot : ⌜ρ.regs = argRegs args⌝ *
        ((rocEmitAllChildTasksSpec w).withCost fun x _ =>
          rocEmitAllChildTasksCost x.eMax x.usedList.length
            (start x.trFn x.V.chSeps.length) (start x.jnFn x.V.chSeps.length)).pre x args ≤ ⊥ := by
      dsimp only [Spec.withCost]
      calc _ ≤ ⌜ρ.regs = argRegs args⌝ * (⊥ * $ ((c₂ : ℕ) : ℤ)) := by gcongr
        _ = ⊥ := by rw [Assn.bot_mul, Assn.mul_bot]
    exact hbot c s hc

set_option maxHeartbeats 1200000 in
private theorem rocTableOpsMod_meets {w : ℕ} {prog : Program} {idx : String → ℕ}
    (hP : rocTableOpsMod.Placed prog idx) :
    Meets w prog (idx "rocTableToGraph")
      (tableToGraphSpec w (fun p => folioPreserverBound p.1 p.2) rocTableToGraphConst) ∧
    Meets w prog (idx "rocLiftBagStep") (liftBagStepSpec w rocLiftBagConst) := by
  have hP_tg : rocTableToGraphMod.Placed prog idx := placed_of_mem hP (List.mem_of_getElem? (i := 10) rfl)
  have hP_lb : rocLiftBagStepMod.Placed prog idx := placed_of_mem hP (List.mem_of_getElem? (i := 11) rfl)
  by_cases hw1 : 1 < 2 ^ w
  · have hP_arr : WordRAM.Std.arrayMod.Placed prog idx := placed_of_mem hP (List.mem_of_getElem? (i := 0) rfl)
    have hP_adj : WordRAM.Std.adjMod.Placed prog idx := placed_of_mem hP (List.mem_of_getElem? (i := 1) rfl)
    have hP_tbl : gfTablesMod.Placed prog idx := placed_of_mem hP (List.mem_of_getElem? (i := 2) rfl)
    have hP_fn : fewerNamesBaseMod.Placed prog idx := placed_of_mem hP (List.mem_of_getElem? (i := 3) rfl)
    have hP_iso : rowIsoMod.Placed prog idx := placed_of_mem hP (List.mem_of_getElem? (i := 4) rfl)
    have hP_rm : rowModelMod.Placed prog idx := placed_of_mem hP (List.mem_of_getElem? (i := 5) rfl)
    have hP_rl : realizeMod.Placed prog idx := placed_of_mem hP (List.mem_of_getElem? (i := 6) rfl)
    have hP_tq : tableQueryMod.Placed prog idx := placed_of_mem hP (List.mem_of_getElem? (i := 7) rfl)
    have hP_ld : liftLocalDecompMod.Placed prog idx := placed_of_mem hP (List.mem_of_getElem? (i := 8) rfl)
    have hP_fb : rocFindBumpMod.Placed prog idx := placed_of_mem hP (List.mem_of_getElem? (i := 9) rfl)
    -- Standard array & adjacency primitives
    have hfill := Wram.arrayMod_fill_meets (w := w) hP_arr
    have hcopy := Wram.arrayMod_copy_meets (w := w) hP_arr
    have hcopy18 : Meets w prog (idx "copy") ((copySpec w).withCost fun x _ => 18 * x.1.length + 12) :=
      meets_withCost_mono (fun x _ => by wr_omega) hcopy
    have hcopySlice := Wram.arrayMod_copySlice_meets (w := w) hP_arr
    have hcopySlice25 : Meets w prog (idx "copySlice") ((copySliceSpec w).withCost fun x _ => 25 * x.2.2.2.2 + 20) :=
      meets_withCost_mono (fun x _ => by wr_omega) hcopySlice
    have hadj := Wram.adjMod_adjBuild_meets hw1 hP_arr hP_adj
    -- gfTablesMod
    have hodom := gfOdomNext_meets (w := w) (get_proc hP_tbl "gfOdomNext")
    have hfillPairs := gfFillPairs_meets (w := w) (get_proc hP_tbl "gfFillPairs")
    have hbuildC := gfBuildConstBuf_meets (w := w) (get_proc hP_tbl "gfBuildConstBuf")
    have hemitE := gfEmitEdgeSubsets_meets (w := w) (get_proc hP_tbl "gfEmitEdgeSubsets") hcopySlice25 hfill hodom
    have hgenRowStep := gfGenRowTableStep_meets (w := w) (get_proc hP_tbl "gfGenRowTableStep") hodom hbuildC hemitE
    have hgenRowRN := gfGenRowTableRN_meets (w := w) (get_proc hP_tbl "gfGenRowTableRN") hfill hfillPairs hgenRowStep
    have hgenRowTbl := gfGenRowTable_meets (w := w) (get_proc hP_tbl "gfGenRowTable") hgenRowRN
    -- fewerNamesBaseMod
    have hskipEnc := rmSkipEncLists_meets (w := w) (get_proc hP_fn "rm_skipEncLists")
    have hidxEnc := indexEncLists_meets (w := w) (get_proc hP_fn "rm_indexEncLists")
    have hemitPerm := emitPermEncLists_meets (get_proc hP_fn "rm_emitPermEncLists") hcopy18
    have hfindEdge := findMatchingEdge_meets (w := w) (get_proc hP_fn "rm_findMatchingEdge")
    have hpull := pullbackWitness_meets (get_proc hP_fn "rm_pullbackWitness") hidxEnc hemitPerm hfindEdge
    -- rowIsoMod
    have hfillAdj := fillAdjMat_meets (get_proc hP_iso "rm_fillAdjMat") hfill
    have hfillLbl := fillLabelOfName_meets (get_proc hP_iso "rm_fillLabelOfName") hfill
    have hisoPerm := isRowIsoPerm_meets (w := w) (get_proc hP_iso "rm_isRowIsoPerm")
    have hrowIso := rowIsoCheck_meets (get_proc hP_iso "rm_rowIsoCheck") hfill hfillAdj hfillLbl hisoPerm hodom
    -- rowModelMod
    have hbrConn := branchConn_meets (get_proc hP_rm "rm_branchConn") hfill hcopy18
      (reachStep_meets (w := w) (get_proc hP_rm "rm_reachStep"))
    have hassM := assignIsModel_meets (get_proc hP_rm "rm_assignIsModel") hbrConn
      (hasEdgeBetween_meets (w := w) (get_proc hP_rm "rm_hasEdgeBetween"))
    have hrowHas := rowHasModel_meets (get_proc hP_rm "rm_rowHasModel") hfill hfillLbl hassM hodom
    -- realizeMod + rocFindBumpMod
    have hspecToRow := specToRow_meets (get_proc hP_rl "rm_specToRow") hcopy18
    have hfillBits := fillGraphFromBits_meets (get_proc hP_rl "rm_fillGraphFromBits") hfill
    have hemitBits := emitGraphFromBits_meets (w := w) (get_proc hP_rl "rm_emitGraphFromBits")
    have hscanTbl := scanRowTable_meets (get_proc hP_rl "rm_scanRowTable") hspecToRow hrowHas
    have hchkMat := checkGraphMatches_meets (get_proc hP_rl "rm_checkGraphMatches") hscanTbl
    have htryOrd := tryOrderN_meets (get_proc hP_rl "rm_tryOrderN")
      hfill hfillPairs hodom hfillBits hchkMat hemitBits
    have hfindBump := findRealizingGraphBump_meets (get_proc hP_fb "rm_findRealizingGraphBump") htryOrd
    -- tableQueryMod
    have hskipSrc := skipSrcEntry_meets (get_proc hP_tq "rm_skipSrcEntry") hskipEnc
    have hscanSrc := scanRowInSrc_meets (get_proc hP_tq "rm_scanRowInSrc") hrowIso hskipSrc
    have htblHit := tableLookupHit_meets (get_proc hP_tq "rm_tableLookupHit") hskipEnc hpull
    have htblLu := tableLookup_meets (get_proc hP_tq "rm_tableLookup") hrowIso htblHit hskipSrc
    have hextVec := extractFolioVec_meets (get_proc hP_tq "rm_extractFolioVec") hspecToRow hscanSrc
    -- liftLocalDecompMod
    have hextLocal := extractLocalRowDecomp_meets (get_proc hP_ld "rm_extractLocalRow")
      (extractLocalRowPhase1_meets (get_proc hP_ld "rm_extractLocalRowP1")
        (buildTrMat_meets (get_proc hP_ld "rm_buildTrMat") hfill)
        (findLocalParts_meets (get_proc hP_ld "rm_findLocalParts") hfill
          (bfsMarkPart_meets (get_proc hP_ld "rm_bfsMarkPart")
            (bfsScanRow_meets (w := w) (get_proc hP_ld "rm_bfsScanRow"))))
        (collectPadPorts_meets (w := w) (get_proc hP_ld "rm_collectPadPorts")))
      (extractLocalRowPhase2_meets (get_proc hP_ld "rm_extractLocalRowP2")
        (emitLocalEdges_meets (get_proc hP_ld "rm_emitLocalEdges") hfill)
        (emitLocalLabels_meets (get_proc hP_ld "rm_emitLocalLabels")
          (emitOnePartLabel_meets (w := w) (get_proc hP_ld "rm_emitOnePartLabel"))))
    -- Entry 1: rocTableToGraph
    have htg := rocTableToGraph_meets (get_proc hP_tg "rocTableToGraph") hgenRowTbl hextVec hfindBump
    -- Entry 2: rocLiftBagStep helpers and top-level driver
    have hmark := markUsed_meets (w := w) (get_proc hP_lb "roc_markUsed")
    have hpush := pushPair_meets (w := w) (get_proc hP_lb "roc_pushPair")
    have hfillBr := fillBrOfLoc_meets (w := w) (get_proc hP_lb "roc_fillBrOfLoc")
    have hexTr := extractLocalEdgePairs_meets (w := w) (get_proc hP_lb "roc_extractLocalEdgePairs")
    have hexJn := extractLocalJoinPairs_meets (w := w) (get_proc hP_lb "roc_extractLocalJoinPairs")
    have hcsr := buildCSRFromBlock_meets (get_proc hP_lb "roc_buildCSRFromBlock") hfill hadj
    have hmeas := rocMeasureFolioTbl_meets (get_proc hP_lb "roc_measureFolioTbl") hskipSrc
    have hvOwn := rocBuildVOwner_meets (get_proc hP_lb "roc_buildVOwner") hfill
    have hcopyEnds := rocCopyGraphEnds_meets (w := w) (get_proc hP_lb "roc_copyGraphEnds")
    have heMeta := rocBuildEdgeMeta_meets (get_proc hP_lb "roc_buildEdgeMeta") hfill hcopyEnds
    have hscanBr := rocScanAllBranches_meets (get_proc hP_lb "roc_scanAllBranches")
      (rocScanOneBranch_meets (get_proc hP_lb "roc_scanOneBranch") hmark hpush)
    have hscanTr := rocScanAllTrees_meets (get_proc hP_lb "roc_scanAllTrees")
      (rocScanOneTree_meets (get_proc hP_lb "roc_scanOneTree") hmark hpush)
    have hscanJn := rocScanJoins_meets (get_proc hP_lb "roc_scanJoins") hmark hpush
    have hemitBr := rocEmitChildBrIds_meets (w := w) (get_proc hP_lb "roc_emitChildBrIds")
    have hfindJn := rocFindOneJnId_meets (w := w) (get_proc hP_lb "roc_findOneJnId")
    have hemitJn := rocEmitChildJnIds_meets (get_proc hP_lb "roc_emitChildJnIds") hfindJn
    have hemitReq := rocEmitChildReq_meets (get_proc hP_lb "roc_emitChildReq")
      hextLocal hskipEnc hemitBr hemitJn
    have hemitOne := rocEmitOneChildTask_meets (get_proc hP_lb "roc_emitOneChildTask")
      hfillBr hexTr hexJn hemitReq
    have hemitAll := rocEmitAllChildTasks_weaken_cost
      (rocEmitAllChildTasks_meets (get_proc hP_lb "roc_emitAllChildTasks") hemitOne)
    have hp1 := rocLiftBagPhase1_meets (get_proc hP_lb "roc_liftBagPhase1")
      hfill hvOwn heMeta hscanBr hscanTr hscanJn hcsr
    have hp2 := rocLiftBagPhase2Wrap_meets (get_proc hP_lb "roc_liftBagPhase2Wrap") hemitAll
    have hlb := rocLiftBagStep_meets (get_proc hP_lb "rocLiftBagStep")
      (get_proc hP_lb "roc_liftBagCore") hskipEnc hmeas htblLu hp1 hp2
    exact ⟨htg, hlb⟩
  · exact tableOps_vacuous_of_le_one
      (get_proc hP_tg "rocTableToGraph") (get_proc hP_lb "rocLiftBagStep") hw1

/-! ## Section 3: Unconditional Proof of `TableOpsContract` -/

/-- Unconditional proof of `TableOpsContract` (`MinorDecomp/Folio/RocTableOps.lean`):
one deterministic parameter-free Word-RAM module `rocTableOpsMod` implementing both
`tableToGraph` (bounded realizing graph) and `liftBagStep`
(one-bag exchange restriction, Lemma 14.2) with computable
order bound `folioPreserverBound` and computable parameter factors `rocTableToGraphConst`
and `rocLiftBagConst`. -/
theorem tableOpsContract : TableOpsContract :=
  ⟨fun p => folioPreserverBound p.1 p.2,
   rocTableToGraphConst,
   rocLiftBagConst,
   computable_folioPreserverBound,
   computable_rocTableToGraphConst,
   computable_rocLiftBagConst,
   rocTableOpsMod,
   "rocTableToGraph",
   "rocLiftBagStep",
   rocTableOpsMod_noRand,
   rocTableOpsMod_names_nodup,
   rocTableToGraph_mem_names,
   rocLiftBagStep_mem_names,
   fun _ _ _ hP => rocTableOpsMod_meets hP⟩

end MinorDecomp
