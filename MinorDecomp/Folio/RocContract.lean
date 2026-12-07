module

public import MinorDecomp.Folio.RowsOrCliqueDefs
public import MinorDecomp.Folio.RocTableOps
public import MinorDecomp.Lean.Contract
public import MinorDecomp.Mso.Contract
public import MinorDecomp.Dyn.Contract

import MinorDecomp.Folio.RocMainModel
import MinorDecomp.Folio.RocTableOpsContract
import MinorDecomp.Lean.TubrAlgoLeanContract
import MinorDecomp.Mso.Runtime
import MinorDecomp.Folio.FolioApexModule
import MinorDecomp.Drivers.WidthModule

/-!
# Linked deterministic Word-RAM module contract for the rows-or-clique step of Lemma 14.1
(`RocContract`)

This file assembles the complete deterministic parameter-free Word-RAM module for **the
rows-or-clique step of Lemma 14.1** (Section 14) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026), proving `RowsOrCliqueContract`
(`MinorDecomp/Folio/RowsOrCliqueDefs.lean`) with both model-mode and value-mode entries and the
3-parameter threshold tester:

* **`rowsOrCliqueContract_of_contracts`:** constructs `RowsOrCliqueContract` from the exact
  subroutine contracts called by the algorithm:
  - `LeanContract` (`m`-lean tree decomposition of `G + K_X`),
  - `FolioApexContract` (the apex-or-folio step of Lemma 14.1 on `(J, Y, d', q)`),
  - `Mso.BagQueryContract` (`BagQuery` on `S`),
  - `TableOpsContract` (`tableToGraph` and `liftBagStep` of Section 14),
  together with the unconditional `apexGrid_contract` (`[KPS, Lemma 5.7]`), bag-ownership
  primitives (`bagOwnersSub1Mod`), and universal `Nat.Partrec.Code` evaluators/threshold tester
  (`MinorDecomp/Wram/PartrecEval.lean`).
* **`rowsOrCliqueContract_of_dyn`:** corollary discharging `LeanContract`, `FolioApexContract`,
  `Mso.BagQueryContract`, and `TableOpsContract` using `leanContract`,
  `folioApexContract_of_contracts`, `widthTestContract_of_leanContract`,
  `Mso.bagQueryContract_holds`, and `tableOpsContract`, so that its only hypothesis is
  `Dyn.DynMSO2Contract`.
-/

public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 1: Exact-cost wrappers for `rocStore5` / `rocStore7` and `w = 0` vacuity -/

private theorem rocStore5_meets_45 {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some rocStore5) :
    Meets w p f ((rocStore5Spec w).withCost fun _ _ => 45) := by
  sep_enter ⟨ptr, a0, a1, a2, a3, a4, xs⟩ with hlen hpW hw5
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨_, _⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_nil, List.length_cons] at hlen <;> try wr_omega
  have hsp : Assn.list ptr [x0, x1, x2, x3, x4] =
      (ptr ↦ x0) * (ptr + 1 ↦ x1) * (ptr + 2 ↦ x2) * (ptr + 3 ↦ x3) * (ptr + 4 ↦ x4) := by
    simp only [Assn.list_cons, Assn.list_nil, mul_one, mul_assoc]
  sep_apply hsp
  sep_run
  have hsp' : Assn.list ptr [a0, a1, a2, a3, a4] =
      (ptr ↦ a0) * (ptr + 1 ↦ a1) * (ptr + 2 ↦ a2) * (ptr + 3 ↦ a3) * (ptr + 4 ↦ a4) := by
    simp only [Assn.list_cons, Assn.list_nil, mul_one, mul_assoc]
  rw [hsp']; sep_entail

private theorem rocStore7_meets_60 {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some rocStore7) :
    Meets w p f ((rocStore7Spec w).withCost fun _ _ => 60) := by
  sep_enter ⟨ptr, a0, a1, a2, a3, a4, a5, a6, xs⟩ with hlen hpW hw7
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_nil, List.length_cons] at hlen <;> try wr_omega
  have hsp : Assn.list ptr [x0, x1, x2, x3, x4, x5, x6] =
      (ptr ↦ x0) * (ptr + 1 ↦ x1) * (ptr + 2 ↦ x2) * (ptr + 3 ↦ x3) *
      (ptr + 4 ↦ x4) * (ptr + 5 ↦ x5) * (ptr + 6 ↦ x6) := by
    simp only [Assn.list_cons, Assn.list_nil, mul_one, mul_assoc]
  sep_apply hsp
  sep_run
  have hsp' : Assn.list ptr [a0, a1, a2, a3, a4, a5, a6] =
      (ptr ↦ a0) * (ptr + 1 ↦ a1) * (ptr + 2 ↦ a2) * (ptr + 3 ↦ a3) *
      (ptr + 4 ↦ a4) * (ptr + 5 ↦ a5) * (ptr + 6 ↦ a6) := by
    simp only [Assn.list_cons, Assn.list_nil, mul_one, mul_assoc]
  rw [hsp']; sep_entail

private theorem rocSpec_vacuous_of_le_one {w : ℕ} {p : Program} {f : ℕ} {body : Stmt}
    {T : ℕ × ℕ × ℕ → ℕ → ℕ}
    (hp : p.procs[f]? = some body)
    (hw : ¬ (1 < 2 ^ w))
    (hT : ∀ q N, 1 ≤ T q N) :
    Meets w p f (rowsOrCliqueSpec w T) ∧ Meets w p f (rowsOrCliqueValSpec w T) := by
  constructor
  · refine ⟨body, hp, fun ⟨G, X, d, h, r⟩ args => ?_⟩
    have hbot : (rowsOrCliqueSpec w T).pre (G, X, d, h, r) args ≤ ⊥ := by
      simp only [rowsOrCliqueSpec]
      refine iSup_le fun g => iSup_le fun xPtr => iSup_le fun hp0 => ?_
      simp only [mul_assoc]
      exact Assn.pure_mul_le.mpr fun hcond => by
        exfalso; have h1 := hT (h, X.length, d) G.size; have := hcond.2.2.2.2.2.2.2; wr_omega
    intro ρ _ c _ s hc _
    have hbot' : ⌜ρ.regs = argRegs args⌝ * (rowsOrCliqueSpec w T).pre (G, X, d, h, r) args ≤ ⊥ := by
      calc _ ≤ ⌜ρ.regs = argRegs args⌝ * ⊥ := by gcongr
        _ = ⊥ := Assn.mul_bot _
    exact False.elim (hbot' c s hc)
  · refine ⟨body, hp, fun ⟨G, X, d, h, r⟩ args => ?_⟩
    have hbot : (rowsOrCliqueValSpec w T).pre (G, X, d, h, r) args ≤ ⊥ := by
      simp only [rowsOrCliqueValSpec]
      refine iSup_le fun g => iSup_le fun xPtr => iSup_le fun hp0 => ?_
      simp only [mul_assoc]
      exact Assn.pure_mul_le.mpr fun hcond => by
        exfalso; have h1 := hT (h, X.length, d) G.size; have := hcond.2.2.2.2.2.2.2; wr_omega
    intro ρ _ c _ s hc _
    have hbot' : ⌜ρ.regs = argRegs args⌝ * (rowsOrCliqueValSpec w T).pre (G, X, d, h, r) args ≤ ⊥ := by
      calc _ ≤ ⌜ρ.regs = argRegs args⌝ * ⊥ := by gcongr
        _ = ⊥ := Assn.mul_bot _
    exact False.elim (hbot' c s hc)

/-! ## Section 2: Unified base module and namespace-prefix `Nodup` helper -/

private def rocBaseMod (leanEntry evalM evalT evalEMax agOrder procBag tableToGraph liftBag : String) :
    Module String := ⟨
  rocMainTopMod.procs ++
  (rocEarlyCliqueMod "rocPassVal" "rocPassModel").procs ++
  rocEarlyScanMod.procs ++
  rocRootTraceTopMod.procs ++
  rocRootTraceRowMod.procs ++
  (rocRootTraceDfsMod liftBag).procs ++
  rocRootTraceHelpersMod.procs ++
  rocPostorderPassTopMod.procs ++
  rocPostorderAlgoTopMod.procs ++
  (rocPostorderBagTopMod evalM evalT evalEMax agOrder procBag tableToGraph).procs ++
  rocBagAssembleMod.procs ++
  rocBagHelpersMod.procs ++
  (rocPrepTreeTopMod leanEntry).procs ++
  rocPrepMod.procs ++
  rocRowPrepMod.procs ++
  bagOwnersSub1Mod.procs ++
  countSortMod.procs ++
  WordRAM.Std.bfsMod.procs ++
  WordRAM.Std.adjMod.procs ++
  Wram.incMod.procs ++
  Wram.inducedMod.procs ++
  WordRAM.Std.arrayMod.procs
⟩

private theorem rocBaseMod_noRand (leanEntry evalM evalT evalEMax agOrder procBag tableToGraph liftBag : String) :
    (rocBaseMod leanEntry evalM evalT evalEMax agOrder procBag tableToGraph liftBag).NoRand := by
  intro q hq idx
  simp only [rocBaseMod, List.mem_append] at hq
  rcases hq with (((((((((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
  · exact rocMainTopMod_noRand q h idx
  · exact rocEarlyCliqueMod_noRand _ _ q h idx
  · exact rocEarlyScanMod_noRand q h idx
  · exact rocRootTraceTopMod_noRand q h idx
  · exact rocRootTraceRowMod_noRand q h idx
  · exact rocRootTraceDfsMod_noRand _ q h idx
  · exact rocRootTraceHelpersMod_noRand q h idx
  · exact rocPostorderPassTopMod_noRand q h idx
  · exact rocPostorderAlgoTopMod_noRand q h idx
  · exact rocPostorderBagTopMod_noRand _ _ _ _ _ _ q h idx
  · exact rocBagAssembleMod_noRand q h idx
  · exact rocBagHelpersMod_noRand q h idx
  · exact rocPrepTreeTopMod_noRand _ q h idx
  · exact rocPrepMod_noRand q h idx
  · exact rocRowPrepMod_noRand q h idx
  · exact (by unfold bagOwnersSub1Mod; wram_no_rand : bagOwnersSub1Mod.NoRand) q h idx
  · exact (by unfold countSortMod; wram_no_rand : countSortMod.NoRand) q h idx
  · exact (by unfold WordRAM.Std.bfsMod; wram_no_rand : WordRAM.Std.bfsMod.NoRand) q h idx
  · exact (by unfold WordRAM.Std.adjMod; wram_no_rand : WordRAM.Std.adjMod.NoRand) q h idx
  · exact Wram.incMod_noRand q h idx
  · exact Wram.inducedMod_noRand q h idx
  · exact (by unfold WordRAM.Std.arrayMod; wram_no_rand : WordRAM.Std.arrayMod.NoRand) q h idx

private def rocBaseNames : List String :=
  ["rocMainModel",
   "rocDecideKhPrefix", "rocRunFinalPass", "rocRecoverFinal", "rocRecoverEarlyClique",
   "rocBuildPrefixGraph", "rocHasKhRow", "rocSkipEncLists", "rocFillKhSlots",
   "rocEmitKhEdges", "rocWriteKhModel", "rocSkipEntry", "rocTryWriteKhEntry", "rocExtractKhModel",
   "rocInitWriteTrCtx", "rocInitWriteRtCtx", "rocInitTraceCtxTail", "rocInitTraceCtx",
   "rocTraceRootTable", "rocPassModel",
   "rocPrepRowArrays", "rocBfsAndEmitWit", "rocTraceKeptRow", "rocTraceOneRootEntry",
   "rocTraceStepLift", "rocTraceStepApplyPush", "rocTraceStep", "rocTraceOneRow",
   "rocSkipRootWitness", "rocCountKeptRootRows",
   "rocSkipLiftReq", "rocApplyLiftCtx", "rocPushLiftChildren", "rocBuildRootReq",
   "rocEmitEncLists", "rocEmitOrigWitness",
   "rocPostorderCore", "rocPassVal",
   "rocPostInitDesc", "rocPostRunAB", "rocPostRunC", "rocPostChildRunAB",
   "rocPostPrepAB", "rocPostActiveBag", "rocPostorderStep", "rocPostorderLoop",
   "rocStore6", "rocMax2", "rocComputeParams1", "rocComputeParams2", "rocComputeParams",
   "rocSumChildSepLens", "rocBagAllocCh", "rocBagAssemblePrep", "rocBagAssembleStage",
   "rocBagProcessUpdate", "rocBagProcessCall", "rocBagProcessStage",
   "rocBagSendUpMode1", "rocBagSendUpMode0", "rocBagSendUpStage",
   "rocPosInit", "rocPosReset", "rocMapViaPos", "rocEmitCtxEdges", "rocEmitOneChild",
   "rocEmitAllChildren", "rocCopyChildSeps", "rocComputeChBases", "rocAssembleBag",
   "rocBuildNamedAdj", "rocCopyOneRowSkipWit", "rocStripWitnesses",
   "rocScanLabelsDetail", "rocFilterOneValRow", "rocFilterValRows",
   "rocStore4", "rocStore5", "rocStore7", "rocInitHdr16", "rocClqEdgeWords",
   "rocPrepRunLean", "rocPrepUnpackOnly", "rocPrepRootHdr", "rocPrepUnpackRoot",
   "rocPrepStage1", "rocRootTree", "rocPrepPostCh", "rocPrepSep", "rocPrepOe",
   "rocPrepSepOe", "rocPrepCsrs", "rocPrepStage2Hdr", "rocPrepStage3Wrap",
   "rocPrepStage23", "rocPrepTree",
   "rocEmitCliqueFrom", "rocAddClique", "rocDedupBag", "rocUnpackDedupTD",
   "rocCountMarked", "rocFindRootBag", "rocBuildPostorder", "rocBuildChildren",
   "rocFilterAdh", "rocBuildSeps", "rocBuildOwnedEdges",
   "rocMarkVal", "rocMapCopy", "rocBuildNewId", "rocBuildVLabel",
   "rocUnpackMappedTD", "rocParseVLists", "gfBranchBfsOne", "rocRunBranchBfs", "rocEmitWitness",
   "doubleEdges", "findParents", "findHighestBag", "findHighest", "locateClique",
   "csCount", "csFill", "countSortRec",
   "bfsScan", "bfs",
   "adjCount", "adjFill", "adjBuild",
   "incCount", "incFill", "incBuild",
   "inducedSubgraph", "growEdgeKeep", "growSubgraph",
   "copy", "copyDown", "fill", "equal", "reverse", "sum", "argmax", "prefixSums", "copySlice"]

private theorem rocBaseMod_names_eq (leanEntry evalM evalT evalEMax agOrder procBag tableToGraph liftBag : String) :
    (rocBaseMod leanEntry evalM evalT evalEMax agOrder procBag tableToGraph liftBag).names =
      rocBaseNames := by
  simp only [rocBaseMod, Module.names,
    rocMainTopMod, rocEarlyCliqueMod, rocEarlyScanMod, rocRootTraceTopMod, rocRootTraceRowMod,
    rocRootTraceDfsMod, rocRootTraceHelpersMod, rocPostorderPassTopMod, rocPostorderAlgoTopMod,
    rocPostorderBagTopMod, rocBagAssembleMod, rocBagHelpersMod, rocPrepTreeTopMod, rocPrepMod,
    rocRowPrepMod, bagOwnersSub1Mod, countSortMod, WordRAM.Std.bfsMod, WordRAM.Std.adjMod,
    Wram.incMod, Wram.inducedMod, WordRAM.Std.arrayMod,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append, rocBaseNames]

private theorem rocBaseNames_nodup : rocBaseNames.Nodup :=
  nodup_of_check (by decide +kernel)

private theorem rocBaseNames_noDotPrefix :
    ∀ s ∈ rocBaseNames, s.toList.getD 2 'x' ≠ '.' := by
  decide +kernel

private lemma rocPref_inj (p : String) : Function.Injective (p ++ ·) := fun a b h => by
  have := congrArg String.toList h
  simp only [String.toList_append, List.append_cancel_left_eq] at this
  exact String.ext this

private lemma rocPref3_take (p s : String) (hp : p.toList.length = 3) :
    (p ++ s).toList.take 3 = p.toList := by
  rw [String.toList_append, List.take_append_of_le_length (by wr_omega), List.take_of_length_le (by wr_omega)]

private lemma rocRename_nodup_cons {p : String} {m : Module String} {rest : List String}
    (hp3 : p.toList.length = 3)
    (hm : m.names.Nodup)
    (hrest : rest.Nodup)
    (hdisj : ∀ s ∈ rest, s.toList.take 3 ≠ p.toList) :
    ((renameModule (p ++ ·) m).names ++ rest).Nodup := by
  rw [List.nodup_append]
  refine ⟨renameModule_names_nodup (rocPref_inj p) hm, hrest, ?_⟩
  intro x hx y hy hEq
  subst hEq
  rw [renameModule_names, List.mem_map] at hx
  obtain ⟨a, _, rfl⟩ := hx
  exact hdisj _ hy (rocPref3_take p a hp3)

private lemma rocBaseNames_not_take3 {p : String} (hp3 : p.toList.length = 3)
    (hdot : p.toList.getD 2 'x' = '.') :
    ∀ s ∈ rocBaseNames, s.toList.take 3 ≠ p.toList := by
  intro s hs hEq
  have h1 : (s.toList.take 3).getD 2 'x' = p.toList.getD 2 'x' := congrArg (fun L => L.getD 2 'x') hEq
  rw [hdot] at h1
  have hlen : 2 < (s.toList.take 3).length := by rw [hEq, hp3]; decide
  rw [List.getD_eq_getElem _ _ hlen, List.getElem_take] at h1
  have hslen : 2 < s.toList.length := by
    rw [List.length_take] at hlen; wr_omega
  have h2 := rocBaseNames_noDotPrefix s hs
  rw [List.getD_eq_getElem _ _ hslen] at h2
  exact h2 h1

/-! ## Section 3: Modular `Meets` wiring per subsystem (for `1 < 2 ^ w`) -/

private theorem rocPrepTree_of_placed {w : ℕ} {prog : Program} {idx : String → ℕ}
    {leanEntry : String} {C_lean : ℕ → ℕ} {C'_lean : ℕ}
    (hw1 : 1 < 2 ^ w)
    (harr : WordRAM.Std.arrayMod.Placed prog idx)
    (hadjM : WordRAM.Std.adjMod.Placed prog idx)
    (hbfsM : WordRAM.Std.bfsMod.Placed prog idx)
    (hcsM : countSortMod.Placed prog idx)
    (hboM : bagOwnersSub1Mod.Placed prog idx)
    (hprepM : rocPrepMod.Placed prog idx)
    (hptM : (rocPrepTreeTopMod leanEntry).Placed prog idx)
    (hlean : Meets w prog (idx leanEntry) (leanSpec w C_lean C'_lean)) :
    Meets w prog (idx "rocPrepTree") (rocPrepTreeSpec w C_lean C'_lean) ∧
    Meets w prog (idx "rocStore5") ((rocStore5Spec w).withCost fun _ _ => 45) ∧
    Meets w prog (idx "rocStore7") ((rocStore7Spec w).withCost fun _ _ => 60) := by
  have hfill14 : Meets w prog (idx "fill") ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10) :=
    fill_meets (w := w) (arrayMod_get harr (n := "fill") (s := fill) (by simp [arrayMod]))
  have hpre := prefixSums_meets (w := w) (arrayMod_get harr (n := "prefixSums") (s := prefixSums) (by simp [arrayMod]))
  have hcs := copySlice_meets (w := w) (arrayMod_get harr (n := "copySlice") (s := copySlice) (by simp [arrayMod]))
  have hadj := adjBuild_meets (w := w)
    (hadjM.get (n := "adjBuild") (b := fun i => adjBuild (i "adjCount") (i "prefixSums") (i "adjFill")) (by simp [adjMod]))
    (adjCount_meets hw1 (hadjM.get (n := "adjCount") (b := fun _ => adjCount) (by simp [adjMod])))
    hpre
    (adjFill_meets hw1 (hadjM.get (n := "adjFill") (b := fun _ => adjFill) (by simp [adjMod])))
  have hbfs := bfs_meets (w := w)
    (hbfsM.get (n := "bfs") (b := fun i => bfs (i "bfsScan")) (by simp [bfsMod]))
    (bfsScan_meets (w := w) (hbfsM.get (n := "bfsScan") (b := fun _ => bfsScan) (by simp [bfsMod])))
  have hsort := countSortRec_meets (w := w)
    (hcsM.get (n := "countSortRec") (b := fun i => countSortRec (i "fill") (i "csCount") (i "prefixSums") (i "csFill")) (by simp [countSortMod]))
    hfill14
    (csCount_meets (w := w) (hcsM.get (n := "csCount") (b := fun _ => csCount) (by simp [countSortMod])))
    hpre
    (csFill_meets (w := w) (hcsM.get (n := "csFill") (b := fun i => csFill (i "copySlice")) (by simp [countSortMod])) hcs)
  have hdbl := doubleEdges_meets (w := w) (hboM.get (n := "doubleEdges") (b := fun _ => doubleEdges) (by simp [bagOwnersSub1Mod]))
  have hpar := findParents_meets (w := w) (hboM.get (n := "findParents") (b := fun _ => findParents) (by simp [bagOwnersSub1Mod]))
  have hhigh := findHighest_meets (w := w)
    (hboM.get (n := "findHighest") (b := fun i => findHighest (i "findHighestBag")) (by simp [bagOwnersSub1Mod]))
    (findHighestBag_meets (w := w) (hboM.get (n := "findHighestBag") (b := fun _ => findHighestBag) (by simp [bagOwnersSub1Mod])))
  have hemitClq := rocEmitCliqueFrom_meets (w := w)
    (hprepM.get (n := "rocEmitCliqueFrom") (b := fun _ => rocEmitCliqueFrom) (by simp [rocPrepMod]))
  have haddClq := rocAddClique_meets (w := w)
    (hprepM.get (n := "rocAddClique") (b := fun i => rocAddClique (i "copySlice") (i "rocEmitCliqueFrom")) (by simp [rocPrepMod]))
    hcs hemitClq
  have hdedup := rocDedupBag_meets (w := w)
    (hprepM.get (n := "rocDedupBag") (b := fun _ => rocDedupBag) (by simp [rocPrepMod]))
  have hunpack := rocUnpackDedupTD_meets (w := w)
    (hprepM.get (n := "rocUnpackDedupTD") (b := fun i => rocUnpackDedupTD (i "fill") (i "rocDedupBag") (i "copySlice")) (by simp [rocPrepMod]))
    hfill14 hdedup hcs
  have hcntM := rocCountMarked_meets (w := w)
    (hprepM.get (n := "rocCountMarked") (b := fun _ => rocCountMarked) (by simp [rocPrepMod]))
  have hfindR := rocFindRootBag_meets (w := w)
    (hprepM.get (n := "rocFindRootBag") (b := fun i => rocFindRootBag (i "fill") (i "rocCountMarked")) (by simp [rocPrepMod]))
    hfill14 hcntM
  have hpost := rocBuildPostorder_meets (w := w)
    (hprepM.get (n := "rocBuildPostorder") (b := fun i => rocBuildPostorder (i "countSortRec")) (by simp [rocPrepMod]))
    hsort
  have hch := rocBuildChildren_meets (w := w)
    (hprepM.get (n := "rocBuildChildren") (b := fun i => rocBuildChildren (i "adjBuild")) (by simp [rocPrepMod]))
    hadj
  have hfiltA := rocFilterAdh_meets (w := w)
    (hprepM.get (n := "rocFilterAdh") (b := fun _ => rocFilterAdh) (by simp [rocPrepMod]))
  have hseps := rocBuildSeps_meets (w := w)
    (hprepM.get (n := "rocBuildSeps") (b := fun i => rocBuildSeps (i "copySlice") (i "rocFilterAdh")) (by simp [rocPrepMod]))
    hcs hfiltA
  have hoe := rocBuildOwnedEdges_meets (w := w)
    (hprepM.get (n := "rocBuildOwnedEdges") (b := fun i => rocBuildOwnedEdges (i "adjBuild")) (by simp [rocPrepMod]))
    hadj
  have hst4 := rocStore4_meets (w := w)
    (hptM.get (n := "rocStore4") (b := fun _ => rocStore4) (by simp [rocPrepTreeTopMod]))
  have hst5_50 := rocStore5_meets (w := w)
    (hptM.get (n := "rocStore5") (b := fun _ => rocStore5) (by simp [rocPrepTreeTopMod]))
  have hst5_45 := rocStore5_meets_45 (w := w)
    (hptM.get (n := "rocStore5") (b := fun _ => rocStore5) (by simp [rocPrepTreeTopMod]))
  have hst7_65 := rocStore7_meets (w := w)
    (hptM.get (n := "rocStore7") (b := fun _ => rocStore7) (by simp [rocPrepTreeTopMod]))
  have hst7_60 := rocStore7_meets_60 (w := w)
    (hptM.get (n := "rocStore7") (b := fun _ => rocStore7) (by simp [rocPrepTreeTopMod]))
  have hinit16 := rocInitHdr16_meets (w := w)
    (hptM.get (n := "rocInitHdr16") (b := fun i => rocInitHdr16 (i "rocStore5") (i "rocStore7") (i "rocStore4")) (by simp [rocPrepTreeTopMod]))
    hst5_50 hst7_65 hst4
  have hclqW := rocClqEdgeWords_meets (w := w)
    (hptM.get (n := "rocClqEdgeWords") (b := fun _ => rocClqEdgeWords) (by simp [rocPrepTreeTopMod]))
  have hrunL := rocPrepRunLean_meets (w := w)
    (hptM.get (n := "rocPrepRunLean") (b := fun i => rocPrepRunLean (i "rocClqEdgeWords") (i "rocAddClique") (i leanEntry)) (by simp [rocPrepTreeTopMod]))
    hclqW haddClq hlean
  have hunpOnly := rocPrepUnpackOnly_meets (w := w)
    (hptM.get (n := "rocPrepUnpackOnly") (b := fun i => rocPrepUnpackOnly (i "rocUnpackDedupTD")) (by simp [rocPrepTreeTopMod]))
    hunpack
  have hrootHdr := rocPrepRootHdr_meets (w := w)
    (hptM.get (n := "rocPrepRootHdr") (b := fun i => rocPrepRootHdr (i "rocFindRootBag") (i "rocInitHdr16")) (by simp [rocPrepTreeTopMod]))
    hfindR hinit16
  have hunpRoot := rocPrepUnpackRoot_meets (w := w)
    (hptM.get (n := "rocPrepUnpackRoot") (b := fun i => rocPrepUnpackRoot (i "rocPrepUnpackOnly") (i "rocPrepRootHdr")) (by simp [rocPrepTreeTopMod]))
    hunpOnly hrootHdr
  have hs1 := rocPrepStage1_meets (w := w)
    (hptM.get (n := "rocPrepStage1") (b := fun i => rocPrepStage1 (i "rocPrepRunLean") (i "rocPrepUnpackRoot")) (by simp [rocPrepTreeTopMod]))
    hrunL hunpRoot
  have hrootT := rocRootTree_meets (w := w)
    (hptM.get (n := "rocRootTree") (b := fun i => rocRootTree (i "doubleEdges") (i "adjBuild") (i "bfs") (i "fill") (i "findParents") (i "findHighest")) (by simp [rocPrepTreeTopMod]))
    hdbl hadj hbfs hfill14 hpar hhigh
  have hpostCh := rocPrepPostCh_meets (w := w)
    (hptM.get (n := "rocPrepPostCh") (b := fun i => rocPrepPostCh (i "rocBuildPostorder") (i "rocBuildChildren")) (by simp [rocPrepTreeTopMod]))
    hpost hch
  have hsepP := rocPrepSep_meets (w := w)
    (hptM.get (n := "rocPrepSep") (b := fun i => rocPrepSep (i "rocBuildSeps")) (by simp [rocPrepTreeTopMod]))
    hseps
  have hoeP := rocPrepOe_meets (w := w)
    (hptM.get (n := "rocPrepOe") (b := fun i => rocPrepOe (i "rocBuildOwnedEdges") (i "rocStore7")) (by simp [rocPrepTreeTopMod]))
    hoe hst7_65
  have hsepOe := rocPrepSepOe_meets (w := w)
    (hptM.get (n := "rocPrepSepOe") (b := fun i => rocPrepSepOe (i "rocPrepSep") (i "rocPrepOe")) (by simp [rocPrepTreeTopMod]))
    hsepP hoeP
  have hcsrs := rocPrepCsrs_meets (w := w)
    (hptM.get (n := "rocPrepCsrs") (b := fun i => rocPrepCsrs (i "rocPrepPostCh") (i "rocPrepSepOe")) (by simp [rocPrepTreeTopMod]))
    hpostCh hsepOe
  have hs2h := rocPrepStage2Hdr_meets (w := w)
    (hptM.get (n := "rocPrepStage2Hdr") (b := fun i => rocPrepStage2Hdr (i "rocRootTree")) (by simp [rocPrepTreeTopMod]))
    hrootT
  have hs3w := rocPrepStage3Wrap_meets (w := w)
    (hptM.get (n := "rocPrepStage3Wrap") (b := fun i => rocPrepStage3Wrap (i "rocPrepCsrs")) (by simp [rocPrepTreeTopMod]))
    hcsrs
  have hs23 := rocPrepStage23_meets (w := w)
    (hptM.get (n := "rocPrepStage23") (b := fun i => rocPrepStage23 (i "rocPrepStage2Hdr") (i "rocPrepStage3Wrap")) (by simp [rocPrepTreeTopMod]))
    hs2h hs3w
  have hpt := rocPrepTree_meets (w := w)
    (hptM.get (n := "rocPrepTree") (b := fun i => rocPrepTree (i "rocPrepStage1") (i "rocPrepStage23")) (by simp [rocPrepTreeTopMod]))
    hs1 hs23
  exact ⟨hpt, hst5_45, hst7_60⟩

private theorem rocPostorder_of_placed {w : ℕ} {prog : Program} {idx : String → ℕ}
    {evalM evalT evalEMax agOrder procBag tableToGraph : String}
    {C_lean : ℕ → ℕ} {C'_lean : ℕ} {eBound C_tg : ℕ × ℕ → ℕ}
    {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ}
    {T_m : ℕ × ℕ → ℕ} {T_t : ℕ → ℕ} {T_e T_q : ℕ × ℕ → ℕ}
    (harr : WordRAM.Std.arrayMod.Placed prog idx)
    (hbhM : rocBagHelpersMod.Placed prog idx)
    (hbaM : rocBagAssembleMod.Placed prog idx)
    (hpbM : (rocPostorderBagTopMod evalM evalT evalEMax agOrder procBag tableToGraph).Placed prog idx)
    (hpaM : rocPostorderAlgoTopMod.Placed prog idx)
    (hppM : rocPostorderPassTopMod.Placed prog idx)
    (hskipLists : Meets w prog (idx "rocSkipEncLists") (rocSkipEncListsSpec w))
    (hst5_45 : Meets w prog (idx "rocStore5") ((rocStore5Spec w).withCost fun _ _ => 45))
    (hst7_60 : Meets w prog (idx "rocStore7") ((rocStore7Spec w).withCost fun _ _ => 60))
    (hprep : Meets w prog (idx "rocPrepTree") (rocPrepTreeSpec w C_lean C'_lean))
    (heM : Meets w prog (idx evalM) (partrecEval2Spec w (fun x => rowsOrCliqueM x.1 x.2) T_m))
    (heT : Meets w prog (idx evalT) (partrecEval1Spec w rowsOrCliqueT T_t))
    (heE : Meets w prog (idx evalEMax) (partrecEval2Spec w (fun x => rocEMaxOf eBound x.1 x.2) T_e))
    (hagO : Meets w prog (idx agOrder) (apexGridOrderSpec w T_q))
    (hprocB : Meets w prog (idx procBag) (rocProcessBagSpec w T_bag))
    (htg : Meets w prog (idx tableToGraph) (tableToGraphSpec w eBound C_tg)) :
    Meets w prog (idx "rocPostorderCore")
      (rocPostorderCoreSpec w C_lean C'_lean eBound C_tg T_bag T_m T_t T_e T_q) ∧
    Meets w prog (idx "rocPassVal")
      (rowsOrCliqueValSpec w (rocPassValBud C_lean C'_lean eBound C_tg T_bag T_m T_t T_e T_q)) ∧
    Meets w prog (idx "rocScanLabelsDetail") (rocScanLabelsDetailSpec w) := by
  have hcopy := copy_meets (w := w) (arrayMod_get harr (n := "copy") (s := copy) (by simp [arrayMod]))
  have hcs := copySlice_meets (w := w) (arrayMod_get harr (n := "copySlice") (s := copySlice) (by simp [arrayMod]))
  have hfill20 : Meets w prog (idx "fill") ((fillSpec w).withCost fun x _ => 20 * x.1.length + 20) :=
    (fill_meets (w := w) (arrayMod_get harr (n := "fill") (s := fill) (by simp [arrayMod]))).withCost_mono
      (fun _ _ => by wr_omega)
  have hnadj := rocBuildNamedAdj_meets (w := w)
    (hbhM.get (n := "rocBuildNamedAdj") (b := fun i => rocBuildNamedAdj (i "fill")) (by simp [rocBagHelpersMod]))
    hfill20
  have hcpOne := rocCopyOneRowSkipWit_meets (w := w)
    (hbhM.get (n := "rocCopyOneRowSkipWit") (b := fun i => rocCopyOneRowSkipWit (i "copy") (i "rocSkipEncLists")) (by simp [rocBagHelpersMod]))
    hcopy hskipLists
  have hstrip := rocStripWitnesses_meets (w := w)
    (hbhM.get (n := "rocStripWitnesses") (b := fun i => rocStripWitnesses (i "rocCopyOneRowSkipWit")) (by simp [rocBagHelpersMod]))
    hcpOne
  have hscan := rocScanLabelsDetail_meets (w := w)
    (hbhM.get (n := "rocScanLabelsDetail") (b := fun _ => rocScanLabelsDetail) (by simp [rocBagHelpersMod]))
  have hfiltOne := rocFilterOneValRow_meets (w := w)
    (hbhM.get (n := "rocFilterOneValRow") (b := fun i => rocFilterOneValRow (i "rocScanLabelsDetail") (i "copy")) (by simp [rocBagHelpersMod]))
    hscan hcopy
  have hfilt := rocFilterValRows_meets (w := w)
    (hbhM.get (n := "rocFilterValRows") (b := fun i => rocFilterValRows (i "rocFilterOneValRow")) (by simp [rocBagHelpersMod]))
    hfiltOne
  have hposI := rocPosInit_meets (w := w)
    (hbaM.get (n := "rocPosInit") (b := fun _ => rocPosInit) (by simp [rocBagAssembleMod]))
  have hposR := rocPosReset_meets (w := w)
    (hbaM.get (n := "rocPosReset") (b := fun _ => rocPosReset) (by simp [rocBagAssembleMod]))
  have hmapP := rocMapViaPos_meets (w := w)
    (hbaM.get (n := "rocMapViaPos") (b := fun _ => rocMapViaPos) (by simp [rocBagAssembleMod]))
  have hmapIn := rocMapViaPos_meets_inPlace (w := w)
    (hbaM.get (n := "rocMapViaPos") (b := fun _ => rocMapViaPos) (by simp [rocBagAssembleMod]))
  have hctxE := rocEmitCtxEdges_meets (w := w)
    (hbaM.get (n := "rocEmitCtxEdges") (b := fun _ => rocEmitCtxEdges) (by simp [rocBagAssembleMod]))
  have hemOne := rocEmitOneChild_meets (w := w)
    (hbaM.get (n := "rocEmitOneChild") (b := fun _ => rocEmitOneChild) (by simp [rocBagAssembleMod]))
  have hemAll := rocEmitAllChildren_meets (w := w)
    (hbaM.get (n := "rocEmitAllChildren") (b := fun i => rocEmitAllChildren (i "rocEmitOneChild")) (by simp [rocBagAssembleMod]))
    hemOne
  have hcpCh := rocCopyChildSeps_meets (w := w)
    (hbaM.get (n := "rocCopyChildSeps") (b := fun i => rocCopyChildSeps (i "copySlice")) (by simp [rocBagAssembleMod]))
    hcs
  have hchB := rocComputeChBases_meets (w := w)
    (hbaM.get (n := "rocComputeChBases") (b := fun _ => rocComputeChBases) (by simp [rocBagAssembleMod]))
  have hasm := rocAssembleBag_meets (w := w)
    (hbaM.get (n := "rocAssembleBag") (b := fun i => rocAssembleBag (i "rocPosInit") (i "rocMapViaPos") (i "rocEmitCtxEdges") (i "rocEmitAllChildren") (i "rocPosReset")) (by simp [rocBagAssembleMod]))
    hposI hmapP hmapIn hctxE hemAll hposR
  have hst6 := rocStore6_meets (w := w)
    (hpbM.get (n := "rocStore6") (b := fun _ => rocStore6) (by simp [rocPostorderBagTopMod]))
  have hmax2 := rocMax2_meets (w := w)
    (hpbM.get (n := "rocMax2") (b := fun _ => rocMax2) (by simp [rocPostorderBagTopMod]))
  have hcp1 := rocComputeParams1_meets (w := w)
    (hpbM.get (n := "rocComputeParams1") (b := fun i => rocComputeParams1 (i evalM) (i evalT) (i evalEMax)) (by simp [rocPostorderBagTopMod]))
    heM heT heE
  have hcp2 := rocComputeParams2_meets (w := w)
    (hpbM.get (n := "rocComputeParams2") (b := fun i => rocComputeParams2 (i "rocMax2") (i agOrder)) (by simp [rocPostorderBagTopMod]))
    hmax2 hagO
  have hcp := rocComputeParams_meets (w := w)
    (hpbM.get (n := "rocComputeParams") (b := fun i => rocComputeParams (i "rocMax2") (i "rocComputeParams1") (i "rocComputeParams2") (i "rocStore5")) (by simp [rocPostorderBagTopMod]))
    hmax2 hcp1 hcp2 hst5_45
  have hsumCh := rocSumChildSepLens_meets (w := w)
    (hpbM.get (n := "rocSumChildSepLens") (b := fun _ => rocSumChildSepLens) (by simp [rocPostorderBagTopMod]))
  have hallCh := rocBagAllocCh_meets (w := w)
    (hpbM.get (n := "rocBagAllocCh") (b := fun i => rocBagAllocCh (i "rocSumChildSepLens") (i "rocCopyChildSeps") (i "rocComputeChBases")) (by simp [rocPostorderBagTopMod]))
    hsumCh hcpCh hchB
  have hasmP := rocBagAssemblePrep_meets (w := w)
    (hpbM.get (n := "rocBagAssemblePrep") (b := fun i => rocBagAssemblePrep (i "rocBagAllocCh") (i "rocStore7")) (by simp [rocPostorderBagTopMod]))
    hallCh hst7_60
  have hasmS := rocBagAssembleStage_meets (w := w)
    (hpbM.get (n := "rocBagAssembleStage") (b := fun i => rocBagAssembleStage (i "rocBagAssemblePrep") (i "rocAssembleBag")) (by simp [rocPostorderBagTopMod]))
    hasmP hasm
  have hupd := rocBagProcessUpdate_meets (w := w)
    (hpbM.get (n := "rocBagProcessUpdate") (b := fun _ => rocBagProcessUpdate) (by simp [rocPostorderBagTopMod]))
  have hcall := rocBagProcessCall_meets (w := w)
    (hpbM.get (n := "rocBagProcessCall") (b := fun i => rocBagProcessCall (i procBag)) (by simp [rocPostorderBagTopMod]))
    hprocB
  have hprocS := rocBagProcessStage_meets (w := w)
    (hpbM.get (n := "rocBagProcessStage") (b := fun i => rocBagProcessStage (i "rocBagProcessCall") (i "rocBagProcessUpdate")) (by simp [rocPostorderBagTopMod]))
    hcall hupd
  have hsu1 := rocBagSendUpMode1_meets (w := w)
    (hpbM.get (n := "rocBagSendUpMode1") (b := fun i => rocBagSendUpMode1 (i "rocStripWitnesses") (i tableToGraph)) (by simp [rocPostorderBagTopMod]))
    hstrip htg
  have hsu0 := rocBagSendUpMode0_meets (w := w)
    (hpbM.get (n := "rocBagSendUpMode0") (b := fun i => rocBagSendUpMode0 (i tableToGraph)) (by simp [rocPostorderBagTopMod]))
    htg
  have hsuS := rocBagSendUpStage_meets (w := w)
    (hpbM.get (n := "rocBagSendUpStage") (b := fun i => rocBagSendUpStage (i "rocBuildNamedAdj") (i "rocBagSendUpMode1") (i "rocBagSendUpMode0")) (by simp [rocPostorderBagTopMod]))
    hnadj hsu1 hsu0
  have hloop := rocPostorderAlgoTopMod_meets (w := w) (C_lean := C_lean) (C'_lean := C'_lean)
    hpaM hcopy hst6 hasmS hprocS hsuS
  have hcore := rocPostorderCore_meets (w := w)
    (hppM.get (n := "rocPostorderCore") (b := fun i => rocPostorderCore (i "rocComputeParams") (i "rocPrepTree") (i "rocPostorderLoop")) (by simp [rocPostorderPassTopMod]))
    hcp hprep hloop
  have hval := rocPassVal_meets (w := w)
    (hppM.get (n := "rocPassVal") (b := fun i => rocPassVal (i "rocPostorderCore") (i "rocFilterValRows")) (by simp [rocPostorderPassTopMod]))
    hcore hfilt
  exact ⟨hcore, hval, hscan⟩

private theorem rocPassModel_of_placed {w : ℕ} {prog : Program} {idx : String → ℕ}
    {liftBag : String}
    {C_lean : ℕ → ℕ} {C'_lean : ℕ} {eBound C_tg : ℕ × ℕ → ℕ}
    {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ}
    {T_m : ℕ × ℕ → ℕ} {T_t : ℕ → ℕ} {T_e T_q : ℕ × ℕ → ℕ}
    {C_lift : ℕ × ℕ × ℕ → ℕ}
    (hw1 : 1 < 2 ^ w)
    (harr : WordRAM.Std.arrayMod.Placed prog idx)
    (hincM : Wram.incMod.Placed prog idx)
    (hrpM : rocRowPrepMod.Placed prog idx)
    (hrthM : rocRootTraceHelpersMod.Placed prog idx)
    (hrtdM : (rocRootTraceDfsMod liftBag).Placed prog idx)
    (hrtrM : rocRootTraceRowMod.Placed prog idx)
    (hrttM : rocRootTraceTopMod.Placed prog idx)
    (hskipLists : Meets w prog (idx "rocSkipEncLists") (rocSkipEncListsSpec w))
    (hscan : Meets w prog (idx "rocScanLabelsDetail") (rocScanLabelsDetailSpec w))
    (hcore : Meets w prog (idx "rocPostorderCore")
      (rocPostorderCoreSpec w C_lean C'_lean eBound C_tg T_bag T_m T_t T_e T_q))
    (hlift : Meets w prog (idx liftBag) (liftBagStepSpec w C_lift)) :
    Meets w prog (idx "rocPassModel")
      (rocPassModelSpec w
        (rocPassModelBud C_lean C'_lean eBound C_tg T_bag T_m T_t T_e T_q C_lift)) := by
  have hcopy := copy_meets (w := w) (arrayMod_get harr (n := "copy") (s := copy) (by simp [arrayMod]))
  have hfill14 := fill_meets (w := w) (arrayMod_get harr (n := "fill") (s := fill) (by simp [arrayMod]))
  have hpre := prefixSums_meets (w := w) (arrayMod_get harr (n := "prefixSums") (s := prefixSums) (by simp [arrayMod]))
  have hinc := Wram.incBuild_meets hw1
    (hincM.get (n := "incBuild") (b := fun i => Wram.incBuild (i "incCount") (i "prefixSums") (i "incFill")) (by simp [Wram.incMod]))
    (Wram.incCount_meets hw1 (hincM.get (n := "incCount") (b := fun _ => Wram.incCount) (by simp [Wram.incMod])))
    hpre
    (Wram.incFill_meets hw1 (hincM.get (n := "incFill") (b := fun _ => Wram.incFill) (by simp [Wram.incMod])))
  have hbrBfs := rocRunBranchBfs_meets (w := w)
    (hrpM.get (n := "rocRunBranchBfs") (b := fun i => rocRunBranchBfs (i "gfBranchBfsOne")) (by simp [rocRowPrepMod]))
    (gfBranchBfsOne_meets (w := w) (hrpM.get (n := "gfBranchBfsOne") (b := fun _ => gfBranchBfsOne) (by simp [rocRowPrepMod])))
  have hskipReq := rocSkipLiftReq_meets (w := w)
    (hrthM.get (n := "rocSkipLiftReq") (b := fun i => rocSkipLiftReq (i "rocSkipEncLists")) (by simp [rocRootTraceHelpersMod]))
    hskipLists
  have happCtx := rocApplyLiftCtx_meets (w := w)
    (hrthM.get (n := "rocApplyLiftCtx") (b := fun _ => rocApplyLiftCtx) (by simp [rocRootTraceHelpersMod]))
  have hpushCh := rocPushLiftChildren_meets (w := w)
    (hrthM.get (n := "rocPushLiftChildren") (b := fun i => rocPushLiftChildren (i "rocSkipLiftReq")) (by simp [rocRootTraceHelpersMod]))
    hskipReq
  have hbuildReq := rocBuildRootReq_meets (w := w)
    (hrthM.get (n := "rocBuildRootReq") (b := fun i => rocBuildRootReq (i "copy")) (by simp [rocRootTraceHelpersMod]))
    hcopy
  have hemEnc := rocEmitEncLists_meets (w := w)
    (hrthM.get (n := "rocEmitEncLists") (b := fun i => rocEmitEncLists (i "copy")) (by simp [rocRootTraceHelpersMod]))
    hcopy
  have hemWit := rocEmitOrigWitness_meets (w := w)
    (hrthM.get (n := "rocEmitOrigWitness") (b := fun i => rocEmitOrigWitness (i "rocEmitEncLists") (i "copy")) (by simp [rocRootTraceHelpersMod]))
    hemEnc hcopy
  have hstLift := rocTraceStepLift_meets (w := w)
    (hrtdM.get (n := "rocTraceStepLift") (b := fun i => rocTraceStepLift (i liftBag)) (by simp [rocRootTraceDfsMod]))
    hlift
  have hstApp := rocTraceStepApplyPush_meets (w := w)
    (hrtdM.get (n := "rocTraceStepApplyPush") (b := fun i => rocTraceStepApplyPush (i "rocApplyLiftCtx") (i "rocPushLiftChildren")) (by simp [rocRootTraceDfsMod]))
    happCtx hpushCh
  have hst := rocTraceStep_meets (w := w) (C_lean := C_lean) (C'_lean := C'_lean)
    (eBound := eBound) (C_tg := C_tg) (T_bag := T_bag)
    (hrtdM.get (n := "rocTraceStep") (b := fun i => rocTraceStep (i "rocTraceStepLift") (i "rocTraceStepApplyPush")) (by simp [rocRootTraceDfsMod]))
    hstLift hstApp
  have htrRow := rocTraceOneRow_meets (w := w)
    (hrtdM.get (n := "rocTraceOneRow") (b := fun i => rocTraceOneRow (i "rocTraceStep")) (by simp [rocRootTraceDfsMod]))
    hst
  have hskipW := rocSkipRootWitness_meets (w := w)
    (hrtdM.get (n := "rocSkipRootWitness") (b := fun i => rocSkipRootWitness (i "rocSkipEncLists")) (by simp [rocRootTraceDfsMod]))
    hskipLists
  have hcntKept := rocCountKeptRootRows_meets (w := w)
    (hrtdM.get (n := "rocCountKeptRootRows") (b := fun i => rocCountKeptRootRows (i "rocScanLabelsDetail") (i "rocSkipRootWitness")) (by simp [rocRootTraceDfsMod]))
    hscan hskipW
  have hprepArr := rocPrepRowArrays_meets (w := w)
    (hrtrM.get (n := "rocPrepRowArrays") (b := fun i => rocPrepRowArrays (i "fill")) (by simp [rocRootTraceRowMod]))
    hfill14
  have hbfsEmit := rocBfsAndEmitWit_meets (w := w)
    (hrtrM.get (n := "rocBfsAndEmitWit") (b := fun i => rocBfsAndEmitWit (i "rocRunBranchBfs") (i "rocEmitOrigWitness")) (by simp [rocRootTraceRowMod]))
    hbrBfs hemWit
  have hkeptRow := rocTraceKeptRow_meets (w := w)
    (hrtrM.get (n := "rocTraceKeptRow") (b := fun i => rocTraceKeptRow (i "copy") (i "rocBuildRootReq") (i "rocPrepRowArrays") (i "rocTraceOneRow") (i "rocBfsAndEmitWit")) (by simp [rocRootTraceRowMod]))
    hcopy hbuildReq hprepArr htrRow hbfsEmit
  have honeEnt := rocTraceOneRootEntry_meets (w := w)
    (hrtrM.get (n := "rocTraceOneRootEntry") (b := fun i => rocTraceOneRootEntry (i "rocScanLabelsDetail") (i "rocSkipRootWitness") (i "rocTraceKeptRow")) (by simp [rocRootTraceRowMod]))
    hscan hskipW hkeptRow
  have hwTr := rocInitWriteTrCtx_meets (w := w)
    (hrttM.get (n := "rocInitWriteTrCtx") (b := fun _ => rocInitWriteTrCtx) (by simp [rocRootTraceTopMod]))
  have hwRt := rocInitWriteRtCtx_meets (w := w)
    (hrttM.get (n := "rocInitWriteRtCtx") (b := fun _ => rocInitWriteRtCtx) (by simp [rocRootTraceTopMod]))
  have htail := rocInitTraceCtxTail_meets (w := w)
    (hrttM.get (n := "rocInitTraceCtxTail") (b := fun i => rocInitTraceCtxTail (i "rocCountKeptRootRows") (i "rocInitWriteTrCtx") (i "rocInitWriteRtCtx")) (by simp [rocRootTraceTopMod]))
    hcntKept hwTr hwRt
  have hinit := rocInitTraceCtx_meets (w := w) (C_lean := C_lean) (C'_lean := C'_lean)
    (eBound := eBound) (C_tg := C_tg) (T_bag := T_bag) (C_lift := C_lift)
    (hrttM.get (n := "rocInitTraceCtx") (b := fun i => rocInitTraceCtx (i "incBuild") (i "rocInitTraceCtxTail")) (by simp [rocRootTraceTopMod]))
    hinc htail
  have htbl := rocTraceRootTable_meets (w := w)
    (hrttM.get (n := "rocTraceRootTable") (b := fun i => rocTraceRootTable (i "rocInitTraceCtx") (i "rocTraceOneRootEntry")) (by simp [rocRootTraceTopMod]))
    hinit honeEnt
  exact rocPassModel_meets (w := w)
    (hrttM.get (n := "rocPassModel") (b := fun i => rocPassModel (i "rocPostorderCore") (i "rocTraceRootTable")) (by simp [rocRootTraceTopMod]))
    hcore htbl

private theorem rocEarlyClique_of_placed {w : ℕ} {prog : Program} {idx : String → ℕ}
    {T_p : ℕ × ℕ × ℕ → ℕ → ℕ}
    (hT_mono : ∀ q N₁ N₂, N₁ ≤ N₂ → T_p q N₁ ≤ T_p q N₂)
    (harr : WordRAM.Std.arrayMod.Placed prog idx)
    (hindM : Wram.inducedMod.Placed prog idx)
    (hesM : rocEarlyScanMod.Placed prog idx)
    (hecM : (rocEarlyCliqueMod "rocPassVal" "rocPassModel").Placed prog idx)
    (hval : Meets w prog (idx "rocPassVal") (rowsOrCliqueValSpec w T_p))
    (hmod : Meets w prog (idx "rocPassModel") (rocPassModelSpec w T_p)) :
    Meets w prog (idx "rocRecoverEarlyClique") (rocRecoverEarlyCliqueSpec w T_p) := by
  have hcopy := copy_meets (w := w) (arrayMod_get harr (n := "copy") (s := copy) (by simp [arrayMod]))
  have hfill20 : Meets w prog (idx "fill") ((fillSpec w).withCost fun x _ => 20 * x.1.length + 20) :=
    (fill_meets (w := w) (arrayMod_get harr (n := "fill") (s := fill) (by simp [arrayMod]))).withCost_mono
      (fun _ _ => by wr_omega)
  have hind : 1 < 2 ^ w → Meets w prog (idx "inducedSubgraph")
      ((Wram.inducedSubgraphSpec w).withCost fun x _ => Wram.inducedSubgraphCost x.1.n x.1.m) :=
    fun hw1 => Wram.inducedSubgraph_meets hw1
      (hindM.get (n := "inducedSubgraph") (b := fun _ => Wram.inducedSubgraph) (by simp [Wram.inducedMod]))
  have hpref := rocBuildPrefixGraph_meets (w := w)
    (hesM.get (n := "rocBuildPrefixGraph") (b := fun i => rocBuildPrefixGraph (i "fill") (i "inducedSubgraph")) (by simp [rocEarlyScanMod]))
    hfill20 hind
  have hhas := rocHasKhRow_meets (w := w)
    (hesM.get (n := "rocHasKhRow") (b := fun _ => rocHasKhRow) (by simp [rocEarlyScanMod]))
  have hskipL := rocSkipEncLists_meets (w := w)
    (hesM.get (n := "rocSkipEncLists") (b := fun _ => rocSkipEncLists) (by simp [rocEarlyScanMod]))
  have hfillS := rocFillKhSlots_meets (w := w)
    (hesM.get (n := "rocFillKhSlots") (b := fun _ => rocFillKhSlots) (by simp [rocEarlyScanMod]))
  have hemE := rocEmitKhEdges_meets (w := w)
    (hesM.get (n := "rocEmitKhEdges") (b := fun _ => rocEmitKhEdges) (by simp [rocEarlyScanMod]))
  have hwrKh := rocWriteKhModel_meets (w := w)
    (hesM.get (n := "rocWriteKhModel") (b := fun i => rocWriteKhModel (i "copy") (i "rocFillKhSlots") (i "rocEmitKhEdges")) (by simp [rocEarlyScanMod]))
    hcopy hfillS hemE
  have hskipE := rocSkipEntry_meets (w := w)
    (hesM.get (n := "rocSkipEntry") (b := fun i => rocSkipEntry (i "rocSkipEncLists")) (by simp [rocEarlyScanMod]))
    hskipL
  have htryW := rocTryWriteKhEntry_meets (w := w)
    (hesM.get (n := "rocTryWriteKhEntry") (b := fun i => rocTryWriteKhEntry (i "rocSkipEncLists") (i "rocWriteKhModel")) (by simp [rocEarlyScanMod]))
    hskipL hwrKh
  have hext := rocExtractKhModel_meets (w := w)
    (hesM.get (n := "rocExtractKhModel") (b := fun i => rocExtractKhModel (i "rocSkipEntry") (i "rocTryWriteKhEntry")) (by simp [rocEarlyScanMod]))
    hskipE htryW
  have hdec := rocDecideKhPrefix_meets (w := w) hT_mono
    (hecM.get (n := "rocDecideKhPrefix") (b := fun i => rocDecideKhPrefix (i "rocBuildPrefixGraph") (i "rocPassVal") (i "rocHasKhRow")) (by simp [rocEarlyCliqueMod]))
    hpref hval hhas
  have hrunF := rocRunFinalPass_meets (w := w) hT_mono
    (hecM.get (n := "rocRunFinalPass") (b := fun i => rocRunFinalPass (i "rocBuildPrefixGraph") (i "rocPassModel")) (by simp [rocEarlyCliqueMod]))
    hpref hmod
  have hrecF := rocRecoverFinal_meets (w := w)
    (hecM.get (n := "rocRecoverFinal") (b := fun i => rocRecoverFinal (i "rocRunFinalPass") (i "rocExtractKhModel")) (by simp [rocEarlyCliqueMod]))
    hrunF hext
  exact rocRecoverEarlyClique_meets (w := w)
    (hecM.get (n := "rocRecoverEarlyClique") (b := fun i => rocRecoverEarlyClique (i "rocDecideKhPrefix") (i "rocRecoverFinal")) (by simp [rocEarlyCliqueMod]))
    hdec hrecF

/-! ## Section 4: `rowsOrCliqueContract_of_contracts` and `rowsOrCliqueContract_of_dyn` -/

/-- **The Word-RAM module contract of the rows-or-clique step of Lemma 14.1:**
from the exact subroutine contracts called by the algorithm (`LeanContract`, `FolioApexContract`,
`Mso.BagQueryContract`, and `TableOpsContract`), together with the unconditional
`apexGrid_contract`, builds one deterministic parameter-free `Module String` providing:
1. `modelEntry` (`"rocMainModel"`) meeting `rowsOrCliqueSpec w T`,
2. `valEntry` (`"rocPassVal"`) meeting `rowsOrCliqueValSpec w T`,
3. `fitsEntry` (`"ft." ++ fitsEntry`) meeting `thresholdFitsSpec3 w θ 2 T_f`,
for an `AlmostLinear` budget `T` with computable threshold `θ` (`T (h, a, d) N ≤ (N + 2) ^ 3`
for `θ (h, a, d) ≤ N`). -/
theorem rowsOrCliqueContract_of_contracts
    (hLean : LeanContract)
    (hFA : FolioApexContract)
    (hBQ : Mso.BagQueryContract)
    (hTO : TableOpsContract) :
    RowsOrCliqueContract := by
  obtain ⟨C_lean, C'_lean, _, _, _, _, _, hC_lean, _, _, _, _,
    leanMod, leanEntry, _, hleanNR, hleanND, _, _, hleanMeets⟩ := hLean
  obtain ⟨T_bag, hTbag, pbMod, pbEntry, hpbNR, hpbND, _, hpbMeets⟩ :=
    rocProcessBag_of_contracts hFA hBQ
  obtain ⟨eBound, C_tg, C_lift, heB, hCtg, hClift,
    toMod, tgEntry, liftEntry, htoNR, htoND, _, _, htoMeets⟩ := hTO
  obtain ⟨_, T_q, _, hTq, agMod, _, agOrder, hagNR, hagND, _, _, hagMeets⟩ := apexGrid_contract
  obtain ⟨T_m, emMod, emEntry, hTm, hemNR, hemND, _, hemMeets⟩ :=
    partrecEval2_of_computable computable_rowsOrCliqueM
  obtain ⟨T_t, etMod, etEntry, hTt, hetNR, hetND, _, hetMeets⟩ :=
    partrecEval1_of_computable computable_rowsOrCliqueT
  obtain ⟨T_e, eeMod, eeEntry, hTe, heeNR, heeND, _, heeMeets⟩ :=
    partrecEval2_of_computable (computable_rocEMaxOf heB)
  let T_val := rocPassValBud C_lean C'_lean eBound C_tg T_bag T_m T_t T_e T_q
  let T_mod := rocPassModelBud C_lean C'_lean eBound C_tg T_bag T_m T_t T_e T_q C_lift
  let T_p := rocMonoEnvelope (fun q N => T_val q N + T_mod q N)
  let T := rocMainModelBud T_p
  have hTval_al : AlmostLinear T_val :=
    almostLinear_rocPassValBud hC_lean heB hCtg hTbag hTm hTt hTe hTq
  have hTmod_al : AlmostLinear T_mod :=
    almostLinear_rocPassModelBud hC_lean heB hCtg hTbag hTm hTt hTe hTq hClift
  have hTp_al : AlmostLinear T_p :=
    almostLinear_rocMonoEnvelope (AlmostLinear.add hTval_al hTmod_al)
  have hT_al : AlmostLinear T := almostLinear_rocMainModelBud hTp_al
  obtain ⟨θ₀, hθ₀_comp, hθ₀_bnd⟩ := almostLinear_exists_threshold3 hT_al
  obtain ⟨θ, T_f, ftMod, ftEntry, hθ_comp, hTf_al, hθ_ge, hftNR, hftND, hftMem, hftMeets⟩ :=
    partrecFits3_of_computable hθ₀_comp
  let baseM := rocBaseMod ("ln." ++ leanEntry) ("em." ++ emEntry) ("et." ++ etEntry)
    ("ee." ++ eeEntry) ("ag." ++ agOrder) ("pb." ++ pbEntry) ("to." ++ tgEntry) ("to." ++ liftEntry)
  let mod : Module String := ⟨
    (renameModule ("ln." ++ ·) leanMod).procs ++
    (renameModule ("pb." ++ ·) pbMod).procs ++
    (renameModule ("to." ++ ·) toMod).procs ++
    (renameModule ("ag." ++ ·) agMod).procs ++
    (renameModule ("em." ++ ·) emMod).procs ++
    (renameModule ("et." ++ ·) etMod).procs ++
    (renameModule ("ee." ++ ·) eeMod).procs ++
    (renameModule ("ft." ++ ·) ftMod).procs ++
    baseM.procs⟩
  have hmodNR : mod.NoRand := by
    intro q hq idx
    simp only [mod, List.mem_append] at hq
    rcases hq with (((((((h | h) | h) | h) | h) | h) | h) | h) | h
    · exact renameModule_noRand ("ln." ++ ·) hleanNR q h idx
    · exact renameModule_noRand ("pb." ++ ·) hpbNR q h idx
    · exact renameModule_noRand ("to." ++ ·) htoNR q h idx
    · exact renameModule_noRand ("ag." ++ ·) hagNR q h idx
    · exact renameModule_noRand ("em." ++ ·) hemNR q h idx
    · exact renameModule_noRand ("et." ++ ·) hetNR q h idx
    · exact renameModule_noRand ("ee." ++ ·) heeNR q h idx
    · exact renameModule_noRand ("ft." ++ ·) hftNR q h idx
    · exact rocBaseMod_noRand _ _ _ _ _ _ _ _ q h idx
  have hmodND : mod.names.Nodup := by
    have hnames : mod.names =
        (renameModule ("ln." ++ ·) leanMod).names ++
        ((renameModule ("pb." ++ ·) pbMod).names ++
        ((renameModule ("to." ++ ·) toMod).names ++
        ((renameModule ("ag." ++ ·) agMod).names ++
        ((renameModule ("em." ++ ·) emMod).names ++
        ((renameModule ("et." ++ ·) etMod).names ++
        ((renameModule ("ee." ++ ·) eeMod).names ++
        ((renameModule ("ft." ++ ·) ftMod).names ++ rocBaseNames))))))) := by
      have hb : baseM.names = rocBaseNames := rocBaseMod_names_eq _ _ _ _ _ _ _ _
      rw [← hb]
      simp [mod, Module.names, List.append_assoc]
    rw [hnames]
    have hdisj_p : ∀ {p₁ p₂ : String} (hp₁ : p₁.toList.length = 3) (hp₂ : p₂.toList.length = 3),
        p₁ ≠ p₂ → ∀ (m : Module String), ∀ s ∈ (renameModule (p₂ ++ ·) m).names,
          s.toList.take 3 ≠ p₁.toList := by
      intro p₁ p₂ hp₁ hp₂ hne m s hs hEq
      rw [renameModule_names, List.mem_map] at hs
      obtain ⟨a, _, rfl⟩ := hs
      rw [rocPref3_take p₂ a hp₂] at hEq
      exact hne (String.ext hEq.symm)
    refine rocRename_nodup_cons rfl hleanND
      (rocRename_nodup_cons rfl hpbND
      (rocRename_nodup_cons rfl htoND
      (rocRename_nodup_cons rfl hagND
      (rocRename_nodup_cons rfl hemND
      (rocRename_nodup_cons rfl hetND
      (rocRename_nodup_cons rfl heeND
      (rocRename_nodup_cons rfl hftND rocBaseNames_nodup
        (rocBaseNames_not_take3 rfl rfl))
      (by intro s hs; simp only [List.mem_append] at hs; rcases hs with h | h
          · exact hdisj_p rfl rfl (by decide) ftMod s h
          · exact rocBaseNames_not_take3 rfl rfl s h))
      (by intro s hs; simp only [List.mem_append] at hs; rcases hs with h | h | h
          · exact hdisj_p rfl rfl (by decide) eeMod s h
          · exact hdisj_p rfl rfl (by decide) ftMod s h
          · exact rocBaseNames_not_take3 rfl rfl s h))
      (by intro s hs; simp only [List.mem_append] at hs; rcases hs with h | h | h | h
          · exact hdisj_p rfl rfl (by decide) etMod s h
          · exact hdisj_p rfl rfl (by decide) eeMod s h
          · exact hdisj_p rfl rfl (by decide) ftMod s h
          · exact rocBaseNames_not_take3 rfl rfl s h))
      (by intro s hs; simp only [List.mem_append] at hs; rcases hs with h | h | h | h | h
          · exact hdisj_p rfl rfl (by decide) emMod s h
          · exact hdisj_p rfl rfl (by decide) etMod s h
          · exact hdisj_p rfl rfl (by decide) eeMod s h
          · exact hdisj_p rfl rfl (by decide) ftMod s h
          · exact rocBaseNames_not_take3 rfl rfl s h))
      (by intro s hs; simp only [List.mem_append] at hs; rcases hs with h | h | h | h | h | h
          · exact hdisj_p rfl rfl (by decide) agMod s h
          · exact hdisj_p rfl rfl (by decide) emMod s h
          · exact hdisj_p rfl rfl (by decide) etMod s h
          · exact hdisj_p rfl rfl (by decide) eeMod s h
          · exact hdisj_p rfl rfl (by decide) ftMod s h
          · exact rocBaseNames_not_take3 rfl rfl s h))
      (by intro s hs; simp only [List.mem_append] at hs; rcases hs with h | h | h | h | h | h | h
          · exact hdisj_p rfl rfl (by decide) toMod s h
          · exact hdisj_p rfl rfl (by decide) agMod s h
          · exact hdisj_p rfl rfl (by decide) emMod s h
          · exact hdisj_p rfl rfl (by decide) etMod s h
          · exact hdisj_p rfl rfl (by decide) eeMod s h
          · exact hdisj_p rfl rfl (by decide) ftMod s h
          · exact rocBaseNames_not_take3 rfl rfl s h))
      (by intro s hs; simp only [List.mem_append] at hs; rcases hs with h | h | h | h | h | h | h | h
          · exact hdisj_p rfl rfl (by decide) pbMod s h
          · exact hdisj_p rfl rfl (by decide) toMod s h
          · exact hdisj_p rfl rfl (by decide) agMod s h
          · exact hdisj_p rfl rfl (by decide) emMod s h
          · exact hdisj_p rfl rfl (by decide) etMod s h
          · exact hdisj_p rfl rfl (by decide) eeMod s h
          · exact hdisj_p rfl rfl (by decide) ftMod s h
          · exact rocBaseNames_not_take3 rfl rfl s h)
  refine ⟨T, θ, 3, 2, T_f, hT_al, hθ_comp, hTf_al,
    fun h a d N hN => hθ₀_bnd h a d N (le_trans (hθ_ge h a d) hN),
    mod, "rocMainModel", "rocPassVal", "ft." ++ ftEntry, hmodNR, hmodND, ?_, ?_, ?_, ?_⟩
  · simp [mod, baseM, rocBaseMod, rocMainTopMod, Module.names]
  · simp [mod, baseM, rocBaseMod, rocPostorderPassTopMod, Module.names]
  · have hmem : "ft." ++ ftEntry ∈ (renameModule ("ft." ++ ·) ftMod).names := by
      rw [renameModule_names]; exact List.mem_map_of_mem hftMem
    have hnames_ft : (renameModule ("ft." ++ ·) ftMod).names =
        (renameModule ("ft." ++ ·) ftMod).procs.map Prod.fst := rfl
    simp only [mod, Module.names, List.map_append, List.mem_append]
    left; right; exact hnames_ft ▸ hmem
  · intro w prog idx hpl
    have hpl_ft : ftMod.Placed prog (idx ∘ ("ft." ++ ·)) :=
      placed_of_renameModule (fun n b h => hpl n b (by simp [mod, h]))
    have hfits := hftMeets w prog (idx ∘ ("ft." ++ ·)) hpl_ft
    have hpl_base : baseM.Placed prog idx := fun n b h => hpl n b (by simp [mod, h])
    have hpl_main : rocMainTopMod.Placed prog idx := fun n b h => hpl_base n b (by simp [baseM, rocBaseMod, h])
    have hpl_pp : rocPostorderPassTopMod.Placed prog idx := fun n b h => hpl_base n b (by simp [baseM, rocBaseMod, h])
    by_cases hw1 : 1 < 2 ^ w
    · have hpl_ln : leanMod.Placed prog (idx ∘ ("ln." ++ ·)) :=
        placed_of_renameModule (fun n b h => hpl n b (by simp [mod, h]))
      have hpl_pb : pbMod.Placed prog (idx ∘ ("pb." ++ ·)) :=
        placed_of_renameModule (fun n b h => hpl n b (by simp [mod, h]))
      have hpl_to : toMod.Placed prog (idx ∘ ("to." ++ ·)) :=
        placed_of_renameModule (fun n b h => hpl n b (by simp [mod, h]))
      have hpl_ag : agMod.Placed prog (idx ∘ ("ag." ++ ·)) :=
        placed_of_renameModule (fun n b h => hpl n b (by simp [mod, h]))
      have hpl_em : emMod.Placed prog (idx ∘ ("em." ++ ·)) :=
        placed_of_renameModule (fun n b h => hpl n b (by simp [mod, h]))
      have hpl_et : etMod.Placed prog (idx ∘ ("et." ++ ·)) :=
        placed_of_renameModule (fun n b h => hpl n b (by simp [mod, h]))
      have hpl_ee : eeMod.Placed prog (idx ∘ ("ee." ++ ·)) :=
        placed_of_renameModule (fun n b h => hpl n b (by simp [mod, h]))
      have hpl_ec : (rocEarlyCliqueMod "rocPassVal" "rocPassModel").Placed prog idx :=
        fun n b h => hpl_base n b (by simp [baseM, rocBaseMod, h])
      have hpl_es : rocEarlyScanMod.Placed prog idx :=
        fun n b h => hpl_base n b (by simp [baseM, rocBaseMod, h])
      have hpl_rtt : rocRootTraceTopMod.Placed prog idx :=
        fun n b h => hpl_base n b (by simp [baseM, rocBaseMod, h])
      have hpl_rtr : rocRootTraceRowMod.Placed prog idx :=
        fun n b h => hpl_base n b (by simp [baseM, rocBaseMod, h])
      have hpl_rtd : (rocRootTraceDfsMod ("to." ++ liftEntry)).Placed prog idx :=
        fun n b h => hpl_base n b (by simp [baseM, rocBaseMod, h])
      have hpl_rth : rocRootTraceHelpersMod.Placed prog idx :=
        fun n b h => hpl_base n b (by simp [baseM, rocBaseMod, h])
      have hpl_pa : rocPostorderAlgoTopMod.Placed prog idx :=
        fun n b h => hpl_base n b (by simp [baseM, rocBaseMod, h])
      have hpl_pbt : (rocPostorderBagTopMod ("em." ++ emEntry) ("et." ++ etEntry)
          ("ee." ++ eeEntry) ("ag." ++ agOrder) ("pb." ++ pbEntry) ("to." ++ tgEntry)).Placed prog idx :=
        fun n b h => hpl_base n b (by simp [baseM, rocBaseMod, h])
      have hpl_ba : rocBagAssembleMod.Placed prog idx :=
        fun n b h => hpl_base n b (by simp [baseM, rocBaseMod, h])
      have hpl_bh : rocBagHelpersMod.Placed prog idx :=
        fun n b h => hpl_base n b (by simp [baseM, rocBaseMod, h])
      have hpl_pt : (rocPrepTreeTopMod ("ln." ++ leanEntry)).Placed prog idx :=
        fun n b h => hpl_base n b (by simp [baseM, rocBaseMod, h])
      have hpl_pr : rocPrepMod.Placed prog idx :=
        fun n b h => hpl_base n b (by simp [baseM, rocBaseMod, h])
      have hpl_rp : rocRowPrepMod.Placed prog idx :=
        fun n b h => hpl_base n b (by simp [baseM, rocBaseMod, h])
      have hpl_bo : bagOwnersSub1Mod.Placed prog idx :=
        fun n b h => hpl_base n b (by simp [baseM, rocBaseMod, h])
      have hpl_cs : countSortMod.Placed prog idx :=
        fun n b h => hpl_base n b (by simp [baseM, rocBaseMod, h])
      have hpl_bfs : WordRAM.Std.bfsMod.Placed prog idx :=
        fun n b h => hpl_base n b (by simp [baseM, rocBaseMod, h])
      have hpl_adj : WordRAM.Std.adjMod.Placed prog idx :=
        fun n b h => hpl_base n b (by simp [baseM, rocBaseMod, h])
      have hpl_inc : Wram.incMod.Placed prog idx :=
        fun n b h => hpl_base n b (by simp [baseM, rocBaseMod, h])
      have hpl_ind : Wram.inducedMod.Placed prog idx :=
        fun n b h => hpl_base n b (by simp [baseM, rocBaseMod, h])
      have hpl_arr : WordRAM.Std.arrayMod.Placed prog idx :=
        fun n b h => hpl_base n b (by simp [baseM, rocBaseMod, h])
      have hskipL := rocSkipEncLists_meets (w := w)
        (hpl_es.get (n := "rocSkipEncLists") (b := fun _ => rocSkipEncLists) (by simp [rocEarlyScanMod]))
      have ⟨hprep, hst5_45, hst7_60⟩ := rocPrepTree_of_placed hw1
        hpl_arr hpl_adj hpl_bfs hpl_cs hpl_bo hpl_pr hpl_pt
        (hleanMeets w prog (idx ∘ ("ln." ++ ·)) hpl_ln).1
      have hto_pair := htoMeets w prog (idx ∘ ("to." ++ ·)) hpl_to
      have ⟨hcore, hval0, hscan⟩ := rocPostorder_of_placed
        hpl_arr hpl_bh hpl_ba hpl_pbt hpl_pa hpl_pp hskipL hst5_45 hst7_60 hprep
        (hemMeets w prog (idx ∘ ("em." ++ ·)) hpl_em)
        (hetMeets w prog (idx ∘ ("et." ++ ·)) hpl_et)
        (heeMeets w prog (idx ∘ ("ee." ++ ·)) hpl_ee)
        (hagMeets w prog (idx ∘ ("ag." ++ ·)) hpl_ag).2
        (hpbMeets w prog (idx ∘ ("pb." ++ ·)) hpl_pb)
        hto_pair.1
      have hmod0 := rocPassModel_of_placed hw1 hpl_arr hpl_inc hpl_rp hpl_rth hpl_rtd hpl_rtr hpl_rtt
        hskipL hscan hcore hto_pair.2
      have hval_Tp : Meets w prog (idx "rocPassVal") (rowsOrCliqueValSpec w T_p) :=
        rowsOrCliqueValSpec_mono
          (fun q N => le_trans (Nat.le_add_right (T_val q N) (T_mod q N))
            (le_rocMonoEnvelope (fun q N => T_val q N + T_mod q N) q N)) hval0
      have hmod_Tp : Meets w prog (idx "rocPassModel") (rocPassModelSpec w T_p) :=
        rocPassModelSpec_mono
          (fun q N => le_trans (Nat.le_add_left (T_mod q N) (T_val q N))
            (le_rocMonoEnvelope (fun q N => T_val q N + T_mod q N) q N)) hmod0
      have hrec := rocEarlyClique_of_placed (fun q _ _ h => rocMonoEnvelope_mono _ q h)
        hpl_arr hpl_ind hpl_es hpl_ec hval_Tp hmod_Tp
      have hmain := rocMainModel_meets (w := w)
        (hpl_main.get (n := "rocMainModel")
          (b := fun i => rocMainModel (i "rocPassModel") (i "rocRecoverEarlyClique"))
          (by simp [rocMainTopMod]))
        hmod_Tp hrec
      have hval_T : Meets w prog (idx "rocPassVal") (rowsOrCliqueValSpec w T) :=
        rowsOrCliqueValSpec_mono (fun q N => by unfold T rocMainModelBud; wr_omega) hval_Tp
      exact ⟨hmain, hval_T, hfits⟩
    · have hTge1 : ∀ q N, 1 ≤ T q N := fun q N => by unfold T rocMainModelBud; wr_omega
      have h1 := (rocSpec_vacuous_of_le_one
        (hpl_main.get (n := "rocMainModel")
          (b := fun i => rocMainModel (i "rocPassModel") (i "rocRecoverEarlyClique"))
          (by simp [rocMainTopMod])) hw1 hTge1).1
      have h2 := (rocSpec_vacuous_of_le_one
        (hpl_pp.get (n := "rocPassVal")
          (b := fun i => rocPassVal (i "rocPostorderCore") (i "rocFilterValRows"))
          (by simp [rocPostorderPassTopMod])) hw1 hTge1).2
      exact ⟨h1, h2, hfits⟩

/-- Corollary discharging `LeanContract`, `FolioApexContract`, `Mso.BagQueryContract`, and
`TableOpsContract` via the proved contracts (`leanContract`, `folioApexContract_of_contracts`,
`widthTestContract_of_leanContract`, `Mso.bagQueryContract_holds`, and `tableOpsContract`).
Its only hypothesis is `Dyn.DynMSO2Contract`. -/
theorem rowsOrCliqueContract_of_dyn
    (hDyn : Dyn.DynMSO2Contract) :
    RowsOrCliqueContract :=
  rowsOrCliqueContract_of_contracts leanContract
    (folioApexContract_of_contracts hDyn (widthTestContract_of_leanContract leanContract)
      Mso.bagQueryContract_holds)
    Mso.bagQueryContract_holds tableOpsContract

end MinorDecomp
