module

public import MinorDecomp.Folio.RocTableOps

import MinorDecomp.Folio.RocTableOpsRealize
import MinorDecomp.Folio.RocTableOpsLiftMain
import MinorDecomp.Folio.FewerNamesQueryAlgo
import MinorDecomp.Folio.LiftLocalMainAlgo
import MinorDecomp.Folio.RootedMinorRealizeAlgo
import MinorDecomp.Folio.GenericFolioTables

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

private def noDupStrB : List String → Bool
  | [] => true
  | a :: t => !t.elem a && noDupStrB t

private lemma nodup_of_noDupStrB : ∀ l : List String, noDupStrB l = true → l.Nodup
  | [], _ => List.nodup_nil
  | a :: t, h => by
    simp only [noDupStrB, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact List.nodup_cons.mpr ⟨by simpa only [List.elem_eq_mem, decide_eq_false_iff_not] using h.1,
      nodup_of_noDupStrB t h.2⟩

private theorem rocTableOpsMod_names_nodup : rocTableOpsMod.names.Nodup := by
  rw [rocTableOpsMod_names_eq]
  exact nodup_of_noDupStrB rocTableOpsNameList (by decide +kernel)

private theorem rocTableToGraph_mem_names : "rocTableToGraph" ∈ rocTableOpsMod.names := by
  rw [rocTableOpsMod_names_eq]; decide +kernel

private theorem rocLiftBagStep_mem_names : "rocLiftBagStep" ∈ rocTableOpsMod.names := by
  rw [rocTableOpsMod_names_eq]; decide +kernel

/-! ## Section 2: `w = 0` Vacuity and Placement Verification -/

private lemma placed_of_mem {m : Module String} {prog : Program} {idx : String → ℕ}
    (hP : rocTableOpsMod.Placed prog idx) (hm : m ∈ rocTableOpsMods) :
    m.Placed prog idx :=
  fun n b hq => hP n b (List.mem_flatMap.mpr ⟨m, hm, hq⟩)

private lemma arrayMod_get {prog : Program} {idx : String → ℕ}
    (hP : WordRAM.Std.arrayMod.Placed prog idx) {n : String} {b : (String → ℕ) → Stmt}
    (h : (n, b) ∈ WordRAM.Std.arrayMod.procs) :
    prog.procs[idx n]? = some (b idx) :=
  hP.get h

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
  have hP_tg : rocTableToGraphMod.Placed prog idx := placed_of_mem hP (by simp [rocTableOpsMods])
  have hP_lb : rocLiftBagStepMod.Placed prog idx := placed_of_mem hP (by simp [rocTableOpsMods])
  by_cases hw1 : 1 < 2 ^ w
  · have hP_arr : WordRAM.Std.arrayMod.Placed prog idx := placed_of_mem hP (by simp [rocTableOpsMods])
    have hP_adj : WordRAM.Std.adjMod.Placed prog idx := placed_of_mem hP (by simp [rocTableOpsMods])
    have hP_tbl : gfTablesMod.Placed prog idx := placed_of_mem hP (by simp [rocTableOpsMods])
    have hP_fn : fewerNamesBaseMod.Placed prog idx := placed_of_mem hP (by simp [rocTableOpsMods])
    have hP_iso : rowIsoMod.Placed prog idx := placed_of_mem hP (by simp [rocTableOpsMods])
    have hP_rm : rowModelMod.Placed prog idx := placed_of_mem hP (by simp [rocTableOpsMods])
    have hP_rl : realizeMod.Placed prog idx := placed_of_mem hP (by simp [rocTableOpsMods])
    have hP_tq : tableQueryMod.Placed prog idx := placed_of_mem hP (by simp [rocTableOpsMods])
    have hP_ld : liftLocalDecompMod.Placed prog idx := placed_of_mem hP (by simp [rocTableOpsMods])
    have hP_fb : rocFindBumpMod.Placed prog idx := placed_of_mem hP (by simp [rocTableOpsMods])
    -- Standard array & adjacency primitives
    have hfill := fill_meets (w := w) (arrayMod_get hP_arr (n := "fill") (b := fun _ => fill) (by simp [WordRAM.Std.arrayMod]))
    have hcopy := copy_meets (w := w) (arrayMod_get hP_arr (n := "copy") (b := fun _ => copy) (by simp [WordRAM.Std.arrayMod]))
    have hcopy18 : Meets w prog (idx "copy") ((copySpec w).withCost fun x _ => 18 * x.1.length + 12) :=
      meets_withCost_mono (fun x _ => by wr_omega) hcopy
    have hcopySlice := copySlice_meets (w := w) (arrayMod_get hP_arr (n := "copySlice") (b := fun _ => copySlice) (by simp [WordRAM.Std.arrayMod]))
    have hcopySlice25 : Meets w prog (idx "copySlice") ((copySliceSpec w).withCost fun x _ => 25 * x.2.2.2.2 + 20) :=
      meets_withCost_mono (fun x _ => by wr_omega) hcopySlice
    have hpre := prefixSums_meets (w := w) (arrayMod_get hP_arr (n := "prefixSums") (b := fun _ => prefixSums) (by simp [WordRAM.Std.arrayMod]))
    have hadj := adjBuild_meets
      (hP_adj.get (n := "adjBuild") (b := fun idx => adjBuild (idx "adjCount") (idx "prefixSums") (idx "adjFill")) (by simp [WordRAM.Std.adjMod]))
      (adjCount_meets hw1 (hP_adj.get (n := "adjCount") (b := fun _ => adjCount) (by simp [WordRAM.Std.adjMod])))
      hpre
      (adjFill_meets hw1 (hP_adj.get (n := "adjFill") (b := fun _ => adjFill) (by simp [WordRAM.Std.adjMod])))
    -- gfTablesMod
    have hodom := gfOdomNext_meets (w := w) (hP_tbl.get (n := "gfOdomNext") (b := fun _ => gfOdomNext) (by simp [gfTablesMod]))
    have hfillPairs := gfFillPairs_meets (w := w) (hP_tbl.get (n := "gfFillPairs") (b := fun _ => gfFillPairs) (by simp [gfTablesMod]))
    have hbuildC := gfBuildConstBuf_meets (w := w) (hP_tbl.get (n := "gfBuildConstBuf") (b := fun _ => gfBuildConstBuf) (by simp [gfTablesMod]))
    have hemitE := gfEmitEdgeSubsets_meets (w := w)
      (hP_tbl.get (n := "gfEmitEdgeSubsets")
        (b := fun idx => gfEmitEdgeSubsets (idx "copySlice") (idx "fill") (idx "gfOdomNext")) (by simp [gfTablesMod]))
      hcopySlice25 hfill hodom
    have hgenRowStep := gfGenRowTableStep_meets (w := w)
      (hP_tbl.get (n := "gfGenRowTableStep")
        (b := fun idx => gfGenRowTableStep (idx "gfOdomNext") (idx "gfBuildConstBuf") (idx "gfEmitEdgeSubsets"))
        (by simp [gfTablesMod]))
      hodom hbuildC hemitE
    have hgenRowRN := gfGenRowTableRN_meets (w := w)
      (hP_tbl.get (n := "gfGenRowTableRN")
        (b := fun idx => gfGenRowTableRN (idx "fill") (idx "gfFillPairs") (idx "gfGenRowTableStep"))
        (by simp [gfTablesMod]))
      hfill hfillPairs hgenRowStep
    have hgenRowTbl := gfGenRowTable_meets (w := w)
      (hP_tbl.get (n := "gfGenRowTable") (b := fun idx => gfGenRowTable (idx "gfGenRowTableRN")) (by simp [gfTablesMod]))
      hgenRowRN
    -- fewerNamesBaseMod
    have hskipEnc := rmSkipEncLists_meets (w := w)
      (hP_fn.get (n := "rm_skipEncLists") (b := fun _ => skipEncListsProg) (by simp [fewerNamesBaseMod]))
    have hidxEnc := indexEncLists_meets (w := w)
      (hP_fn.get (n := "rm_indexEncLists") (b := fun _ => indexEncListsProg) (by simp [fewerNamesBaseMod]))
    have hemitPerm := emitPermEncLists_meets
      (hP_fn.get (n := "rm_emitPermEncLists") (b := fun idx => emitPermEncListsProg (idx "copy")) (by simp [fewerNamesBaseMod]))
      hcopy18
    have hfindEdge := findMatchingEdge_meets (w := w)
      (hP_fn.get (n := "rm_findMatchingEdge") (b := fun _ => findMatchingEdgeProg) (by simp [fewerNamesBaseMod]))
    have hpull := pullbackWitness_meets
      (hP_fn.get (n := "rm_pullbackWitness")
        (b := fun idx => pullbackWitnessProg (idx "rm_indexEncLists") (idx "rm_emitPermEncLists") (idx "rm_findMatchingEdge"))
        (by simp [fewerNamesBaseMod]))
      hidxEnc hemitPerm hfindEdge
    -- rowIsoMod
    have hfillAdj := fillAdjMat_meets
      (hP_iso.get (n := "rm_fillAdjMat") (b := fun idx => fillAdjMatProg (idx "fill")) (by simp [rowIsoMod]))
      hfill
    have hfillLbl := fillLabelOfName_meets
      (hP_iso.get (n := "rm_fillLabelOfName") (b := fun idx => fillLabelOfNameProg (idx "fill")) (by simp [rowIsoMod]))
      hfill
    have hisoPerm := isRowIsoPerm_meets (w := w)
      (hP_iso.get (n := "rm_isRowIsoPerm") (b := fun _ => isRowIsoPermProg) (by simp [rowIsoMod]))
    have hrowIso := rowIsoCheck_meets
      (hP_iso.get (n := "rm_rowIsoCheck")
        (b := fun idx => rowIsoCheckProg (idx "fill") (idx "rm_fillAdjMat") (idx "rm_fillLabelOfName")
          (idx "rm_isRowIsoPerm") (idx "gfOdomNext")) (by simp [rowIsoMod]))
      hfill hfillAdj hfillLbl hisoPerm hodom
    -- rowModelMod
    have hbrConn := branchConn_meets
      (hP_rm.get (n := "rm_branchConn")
        (b := fun idx => branchConnProg (idx "fill") (idx "copy") (idx "rm_reachStep")) (by simp [rowModelMod]))
      hfill hcopy18
      (reachStep_meets (w := w) (hP_rm.get (n := "rm_reachStep") (b := fun _ => reachStepProg) (by simp [rowModelMod])))
    have hassM := assignIsModel_meets
      (hP_rm.get (n := "rm_assignIsModel")
        (b := fun idx => assignIsModelProg (idx "rm_branchConn") (idx "rm_hasEdgeBetween")) (by simp [rowModelMod]))
      hbrConn
      (hasEdgeBetween_meets (w := w) (hP_rm.get (n := "rm_hasEdgeBetween") (b := fun _ => hasEdgeBetweenProg) (by simp [rowModelMod])))
    have hrowHas := rowHasModel_meets
      (hP_rm.get (n := "rm_rowHasModel")
        (b := fun idx => rowHasModelProg (idx "fill") (idx "rm_fillLabelOfName") (idx "rm_assignIsModel") (idx "gfOdomNext"))
        (by simp [rowModelMod]))
      hfill hfillLbl hassM hodom
    -- realizeMod + rocFindBumpMod
    have hspecToRow := specToRow_meets
      (hP_rl.get (n := "rm_specToRow") (b := fun idx => specToConcreteRowProg (idx "copy")) (by simp [realizeMod]))
      hcopy18
    have hfillBits := fillGraphFromBits_meets
      (hP_rl.get (n := "rm_fillGraphFromBits") (b := fun idx => fillGraphFromBitsProg (idx "fill")) (by simp [realizeMod]))
      hfill
    have hemitBits := emitGraphFromBits_meets (w := w)
      (hP_rl.get (n := "rm_emitGraphFromBits") (b := fun _ => emitGraphFromBitsProg) (by simp [realizeMod]))
    have hscanTbl := scanRowTable_meets
      (hP_rl.get (n := "rm_scanRowTable")
        (b := fun idx => scanRowTableProg (idx "rm_specToRow") (idx "rm_rowHasModel")) (by simp [realizeMod]))
      hspecToRow hrowHas
    have hchkMat := checkGraphMatches_meets
      (hP_rl.get (n := "rm_checkGraphMatches")
        (b := fun idx => checkGraphMatchesProg (idx "rm_scanRowTable")) (by simp [realizeMod]))
      hscanTbl
    have htryOrd := tryOrderN_meets
      (hP_rl.get (n := "rm_tryOrderN")
        (b := fun idx => tryOrderNProg (idx "fill") (idx "gfFillPairs") (idx "gfOdomNext")
          (idx "rm_fillGraphFromBits") (idx "rm_checkGraphMatches") (idx "rm_emitGraphFromBits")) (by simp [realizeMod]))
      hfill hfillPairs hodom hfillBits hchkMat hemitBits
    have hfindBump := findRealizingGraphBump_meets
      (hP_fb.get (n := "rm_findRealizingGraphBump")
        (b := fun idx => findRealizingGraphBumpProg (idx "rm_tryOrderN")) (by simp [rocFindBumpMod]))
      htryOrd
    -- tableQueryMod
    have hskipSrc := skipSrcEntry_meets
      (hP_tq.get (n := "rm_skipSrcEntry") (b := fun idx => skipSrcEntryProg (idx "rm_skipEncLists")) (by simp [tableQueryMod]))
      hskipEnc
    have hscanSrc := scanRowInSrc_meets
      (hP_tq.get (n := "rm_scanRowInSrc")
        (b := fun idx => scanRowInSrcProg (idx "rm_rowIsoCheck") (idx "rm_skipSrcEntry")) (by simp [tableQueryMod]))
      hrowIso hskipSrc
    have htblHit := tableLookupHit_meets
      (hP_tq.get (n := "rm_tableLookupHit")
        (b := fun idx => tableLookupHitProg (idx "rm_skipEncLists") (idx "rm_pullbackWitness")) (by simp [tableQueryMod]))
      hskipEnc hpull
    have htblLu := tableLookup_meets
      (hP_tq.get (n := "rm_tableLookup")
        (b := fun idx => tableLookupProg (idx "rm_rowIsoCheck") (idx "rm_tableLookupHit") (idx "rm_skipSrcEntry"))
        (by simp [tableQueryMod]))
      hrowIso htblHit hskipSrc
    have hextVec := extractFolioVec_meets
      (hP_tq.get (n := "rm_extractFolioVec")
        (b := fun idx => extractFolioVecProg (idx "rm_specToRow") (idx "rm_scanRowInSrc")) (by simp [tableQueryMod]))
      hspecToRow hscanSrc
    -- liftLocalDecompMod
    have hextLocal := extractLocalRowDecomp_meets
      (hP_ld.get (n := "rm_extractLocalRow")
        (b := fun idx => extractLocalRowDecompProg (idx "rm_extractLocalRowP1") (idx "rm_extractLocalRowP2"))
        (by simp [liftLocalDecompMod]))
      (extractLocalRowPhase1_meets
        (hP_ld.get (n := "rm_extractLocalRowP1")
          (b := fun idx => extractLocalRowPhase1Prog (idx "rm_buildTrMat") (idx "rm_findLocalParts") (idx "rm_collectPadPorts"))
          (by simp [liftLocalDecompMod]))
        (buildTrMat_meets
          (hP_ld.get (n := "rm_buildTrMat") (b := fun idx => buildTrMatProg (idx "fill")) (by simp [liftLocalDecompMod]))
          hfill)
        (findLocalParts_meets
          (hP_ld.get (n := "rm_findLocalParts")
            (b := fun idx => findLocalPartsProg (idx "fill") (idx "rm_bfsMarkPart")) (by simp [liftLocalDecompMod]))
          hfill
          (bfsMarkPart_meets
            (hP_ld.get (n := "rm_bfsMarkPart") (b := fun idx => bfsMarkPartProg (idx "rm_bfsScanRow")) (by simp [liftLocalDecompMod]))
            (bfsScanRow_meets (w := w) (hP_ld.get (n := "rm_bfsScanRow") (b := fun _ => bfsScanRowProg) (by simp [liftLocalDecompMod])))))
        (collectPadPorts_meets (w := w) (hP_ld.get (n := "rm_collectPadPorts") (b := fun _ => collectPadPortsProg) (by simp [liftLocalDecompMod]))))
      (extractLocalRowPhase2_meets
        (hP_ld.get (n := "rm_extractLocalRowP2")
          (b := fun idx => extractLocalRowPhase2Prog (idx "rm_emitLocalEdges") (idx "rm_emitLocalLabels"))
          (by simp [liftLocalDecompMod]))
        (emitLocalEdges_meets
          (hP_ld.get (n := "rm_emitLocalEdges") (b := fun idx => emitLocalEdgesProg (idx "fill")) (by simp [liftLocalDecompMod]))
          hfill)
        (emitLocalLabels_meets
          (hP_ld.get (n := "rm_emitLocalLabels") (b := fun idx => emitLocalLabelsProg (idx "rm_emitOnePartLabel")) (by simp [liftLocalDecompMod]))
          (emitOnePartLabel_meets (w := w) (hP_ld.get (n := "rm_emitOnePartLabel") (b := fun _ => emitOnePartLabelProg) (by simp [liftLocalDecompMod])))))
    -- Entry 1: rocTableToGraph
    have htg := rocTableToGraph_meets
      (hP_tg.get (n := "rocTableToGraph")
        (b := fun idx => rocTableToGraphProg (idx "gfGenRowTable") (idx "rm_extractFolioVec") (idx "rm_findRealizingGraphBump"))
        (by simp [rocTableToGraphMod]))
      hgenRowTbl hextVec hfindBump
    -- Entry 2: rocLiftBagStep helpers and top-level driver
    have hmark := markUsed_meets (w := w)
      (hP_lb.get (n := "roc_markUsed") (b := fun _ => markUsedProg) (by simp [rocLiftBagStepMod]))
    have hpush := pushPair_meets (w := w)
      (hP_lb.get (n := "roc_pushPair") (b := fun _ => pushPairProg) (by simp [rocLiftBagStepMod]))
    have hfillBr := fillBrOfLoc_meets (w := w)
      (hP_lb.get (n := "roc_fillBrOfLoc") (b := fun _ => fillBrOfLocProg) (by simp [rocLiftBagStepMod]))
    have hexTr := extractLocalEdgePairs_meets (w := w)
      (hP_lb.get (n := "roc_extractLocalEdgePairs") (b := fun _ => extractLocalEdgePairsProg) (by simp [rocLiftBagStepMod]))
    have hexJn := extractLocalJoinPairs_meets (w := w)
      (hP_lb.get (n := "roc_extractLocalJoinPairs") (b := fun _ => extractLocalJoinPairsProg) (by simp [rocLiftBagStepMod]))
    have hcsr := buildCSRFromBlock_meets
      (hP_lb.get (n := "roc_buildCSRFromBlock")
        (b := fun idx => buildCSRFromBlockProg (idx "fill") (idx "adjBuild")) (by simp [rocLiftBagStepMod]))
      hfill hadj
    have hmeas := rocMeasureFolioTbl_meets
      (hP_lb.get (n := "roc_measureFolioTbl")
        (b := fun idx => rocMeasureFolioTblProg (idx "rm_skipSrcEntry")) (by simp [rocLiftBagStepMod]))
      hskipSrc
    have hvOwn := rocBuildVOwner_meets
      (hP_lb.get (n := "roc_buildVOwner")
        (b := fun idx => rocBuildVOwnerProg (idx "fill")) (by simp [rocLiftBagStepMod]))
      hfill
    have hcopyEnds := rocCopyGraphEnds_meets (w := w)
      (hP_lb.get (n := "roc_copyGraphEnds") (b := fun _ => rocCopyGraphEndsProg) (by simp [rocLiftBagStepMod]))
    have heMeta := rocBuildEdgeMeta_meets
      (hP_lb.get (n := "roc_buildEdgeMeta")
        (b := fun idx => rocBuildEdgeMetaProg (idx "fill") (idx "roc_copyGraphEnds")) (by simp [rocLiftBagStepMod]))
      hfill hcopyEnds
    have hscanBr := rocScanAllBranches_meets
      (hP_lb.get (n := "roc_scanAllBranches")
        (b := fun idx => rocScanAllBranchesProg (idx "roc_scanOneBranch")) (by simp [rocLiftBagStepMod]))
      (rocScanOneBranch_meets
        (hP_lb.get (n := "roc_scanOneBranch")
          (b := fun idx => rocScanOneBranchProg (idx "roc_markUsed") (idx "roc_pushPair")) (by simp [rocLiftBagStepMod]))
        hmark hpush)
    have hscanTr := rocScanAllTrees_meets
      (hP_lb.get (n := "roc_scanAllTrees")
        (b := fun idx => rocScanAllTreesProg (idx "roc_scanOneTree")) (by simp [rocLiftBagStepMod]))
      (rocScanOneTree_meets
        (hP_lb.get (n := "roc_scanOneTree")
          (b := fun idx => rocScanOneTreeProg (idx "roc_markUsed") (idx "roc_pushPair")) (by simp [rocLiftBagStepMod]))
        hmark hpush)
    have hscanJn := rocScanJoins_meets
      (hP_lb.get (n := "roc_scanJoins")
        (b := fun idx => rocScanJoinsProg (idx "roc_markUsed") (idx "roc_pushPair")) (by simp [rocLiftBagStepMod]))
      hmark hpush
    have hemitBr := rocEmitChildBrIds_meets (w := w)
      (hP_lb.get (n := "roc_emitChildBrIds") (b := fun _ => rocEmitChildBrIdsProg) (by simp [rocLiftBagStepMod]))
    have hfindJn := rocFindOneJnId_meets (w := w)
      (hP_lb.get (n := "roc_findOneJnId") (b := fun _ => rocFindOneJnIdProg) (by simp [rocLiftBagStepMod]))
    have hemitJn := rocEmitChildJnIds_meets
      (hP_lb.get (n := "roc_emitChildJnIds")
        (b := fun idx => rocEmitChildJnIdsProg (idx "roc_findOneJnId")) (by simp [rocLiftBagStepMod]))
      hfindJn
    have hemitReq := rocEmitChildReq_meets
      (hP_lb.get (n := "roc_emitChildReq")
        (b := fun idx => rocEmitChildReqProg (idx "rm_extractLocalRow")
          (idx "rm_skipEncLists") (idx "roc_emitChildBrIds") (idx "roc_emitChildJnIds")) (by simp [rocLiftBagStepMod]))
      hextLocal hskipEnc hemitBr hemitJn
    have hemitOne := rocEmitOneChildTask_meets
      (hP_lb.get (n := "roc_emitOneChildTask")
        (b := fun idx => rocEmitOneChildTaskProg (idx "roc_fillBrOfLoc")
          (idx "roc_extractLocalEdgePairs") (idx "roc_extractLocalJoinPairs") (idx "roc_emitChildReq"))
        (by simp [rocLiftBagStepMod]))
      hfillBr hexTr hexJn hemitReq
    have hemitAll := rocEmitAllChildTasks_weaken_cost (rocEmitAllChildTasks_meets
      (hP_lb.get (n := "roc_emitAllChildTasks")
        (b := fun idx => rocEmitAllChildTasksProg (idx "roc_emitOneChildTask"))
        (by unfold rocLiftBagStepMod; repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
      hemitOne)
    have hp1 := rocLiftBagPhase1_meets
      (hP_lb.get (n := "roc_liftBagPhase1")
        (b := fun idx => rocLiftBagPhase1Prog (idx "fill")
          (idx "roc_buildVOwner") (idx "roc_buildEdgeMeta") (idx "roc_scanAllBranches")
          (idx "roc_scanAllTrees") (idx "roc_scanJoins") (idx "roc_buildCSRFromBlock"))
        (by unfold rocLiftBagStepMod; repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
      hfill hvOwn heMeta hscanBr hscanTr hscanJn hcsr
    have hp2 := rocLiftBagPhase2Wrap_meets
      (hP_lb.get (n := "roc_liftBagPhase2Wrap")
        (b := fun idx => rocLiftBagPhase2WrapProg (idx "roc_emitAllChildTasks"))
        (by unfold rocLiftBagStepMod; repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
      hemitAll
    have hlb := rocLiftBagStep_meets
      (hP_lb.get (n := "rocLiftBagStep")
        (b := fun idx => rocLiftBagStepProg (idx "roc_liftBagCore"))
        (by unfold rocLiftBagStepMod; repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
      (hP_lb.get (n := "roc_liftBagCore")
        (b := fun idx => rocLiftBagCoreProg (idx "rm_skipEncLists")
          (idx "roc_measureFolioTbl") (idx "rm_tableLookup")
          (idx "roc_liftBagPhase1") (idx "roc_liftBagPhase2Wrap"))
        (by unfold rocLiftBagStepMod; repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
      hskipEnc hmeas htblLu hp1 hp2
    exact ⟨htg, hlb⟩
  · exact tableOps_vacuous_of_le_one
      (hP_tg.get (n := "rocTableToGraph")
        (b := fun idx => rocTableToGraphProg (idx "gfGenRowTable") (idx "rm_extractFolioVec") (idx "rm_findRealizingGraphBump"))
        (by simp [rocTableToGraphMod]))
      (hP_lb.get (n := "rocLiftBagStep")
        (b := fun idx => rocLiftBagStepProg (idx "roc_liftBagCore"))
        (by unfold rocLiftBagStepMod; repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
      hw1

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
