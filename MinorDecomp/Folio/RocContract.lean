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
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastNames
import MinorDecomp.Wram.LinkAuto
import MinorDecomp.Wram.StdLink
import MinorDecomp.Wram.FastArithHook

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

private def rocBaseModList (leanEntry evalM evalT evalEMax agOrder procBag tableToGraph liftBag : String) :
    List (Module String) :=
  [rocMainTopMod,
   rocEarlyCliqueMod "rocPassVal" "rocPassModel",
   rocEarlyScanMod,
   rocRootTraceTopMod,
   rocRootTraceRowMod,
   rocRootTraceDfsMod liftBag,
   rocRootTraceHelpersMod,
   rocPostorderPassTopMod,
   rocPostorderAlgoTopMod,
   rocPostorderBagTopMod evalM evalT evalEMax agOrder procBag tableToGraph,
   rocBagAssembleMod,
   rocBagHelpersMod,
   rocPrepTreeTopMod leanEntry,
   rocPrepMod,
   rocRowPrepMod,
   bagOwnersSub1Mod,
   countSortMod,
   WordRAM.Std.bfsMod,
   WordRAM.Std.adjMod,
   Wram.incMod,
   Wram.inducedMod,
   WordRAM.Std.arrayMod]

private def rocBaseMod (leanEntry evalM evalT evalEMax agOrder procBag tableToGraph liftBag : String) :
    Module String :=
  Wram.concatMods (rocBaseModList leanEntry evalM evalT evalEMax agOrder procBag tableToGraph liftBag)

private theorem rocBaseMod_noRand (leanEntry evalM evalT evalEMax agOrder procBag tableToGraph liftBag : String) :
    (rocBaseMod leanEntry evalM evalT evalEMax agOrder procBag tableToGraph liftBag).NoRand := by
  refine Wram.concatMods_noRand fun m hm => ?_
  simp only [rocBaseModList, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rocMainTopMod_noRand
  · exact rocEarlyCliqueMod_noRand _ _
  · exact rocEarlyScanMod_noRand
  · exact rocRootTraceTopMod_noRand
  · exact rocRootTraceRowMod_noRand
  · exact rocRootTraceDfsMod_noRand _
  · exact rocRootTraceHelpersMod_noRand
  · exact rocPostorderPassTopMod_noRand
  · exact rocPostorderAlgoTopMod_noRand
  · exact rocPostorderBagTopMod_noRand _ _ _ _ _ _
  · exact rocBagAssembleMod_noRand
  · exact rocBagHelpersMod_noRand
  · exact rocPrepTreeTopMod_noRand _
  · exact rocPrepMod_noRand
  · exact rocRowPrepMod_noRand
  · unfold bagOwnersSub1Mod; wram_no_rand
  · unfold countSortMod; wram_no_rand
  · unfold WordRAM.Std.bfsMod; wram_no_rand
  · unfold WordRAM.Std.adjMod; wram_no_rand
  · exact Wram.incMod_noRand
  · exact Wram.inducedMod_noRand
  · unfold WordRAM.Std.arrayMod; wram_no_rand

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
  rw [rocBaseMod, Wram.concatMods_names]
  simp only [rocBaseModList, List.flatMap_cons, List.flatMap_nil, Module.names,
    rocMainTopMod, rocEarlyCliqueMod, rocEarlyScanMod, rocRootTraceTopMod, rocRootTraceRowMod,
    rocRootTraceDfsMod, rocRootTraceHelpersMod, rocPostorderPassTopMod, rocPostorderAlgoTopMod,
    rocPostorderBagTopMod, rocBagAssembleMod, rocBagHelpersMod, rocPrepTreeTopMod, rocPrepMod,
    rocRowPrepMod, bagOwnersSub1Mod, countSortMod, WordRAM.Std.bfsMod, WordRAM.Std.adjMod,
    Wram.incMod, Wram.inducedMod, WordRAM.Std.arrayMod,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append, rocBaseNames]

private theorem rocBaseNames_nodup : rocBaseNames.Nodup := by
  fast_names_nodup

private theorem rocBaseNames_noDotPrefix :
    ∀ s ∈ rocBaseNames, s.toList.getD 2 'x' ≠ '.' := by
  fast_names_getD_ne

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
  have hfill14 := Wram.arrayMod_fill_meets (w := w) harr
  have hpre := Wram.arrayMod_prefixSums_meets (w := w) harr
  have hcs := Wram.arrayMod_copySlice_meets (w := w) harr
  have hadj := Wram.adjMod_adjBuild_meets hw1 harr hadjM
  have hbfs := Wram.bfsMod_bfs_meets (w := w) hbfsM
  have hsort := countSortRec_meets (w := w) (get_proc hcsM "countSortRec") hfill14
    (csCount_meets (w := w) (get_proc hcsM "csCount")) hpre
    (csFill_meets (w := w) (get_proc hcsM "csFill") hcs)
  have hdbl := doubleEdges_meets (w := w) (get_proc hboM "doubleEdges")
  have hpar := findParents_meets (w := w) (get_proc hboM "findParents")
  have hhigh := findHighest_meets (w := w) (get_proc hboM "findHighest")
    (findHighestBag_meets (w := w) (get_proc hboM "findHighestBag"))
  have hemitClq := rocEmitCliqueFrom_meets (w := w) (get_proc hprepM "rocEmitCliqueFrom")
  have haddClq := rocAddClique_meets (w := w) (get_proc hprepM "rocAddClique") hcs hemitClq
  have hdedup := rocDedupBag_meets (w := w) (get_proc hprepM "rocDedupBag")
  have hunpack := rocUnpackDedupTD_meets (w := w) (get_proc hprepM "rocUnpackDedupTD") hfill14 hdedup hcs
  have hcntM := rocCountMarked_meets (w := w) (get_proc hprepM "rocCountMarked")
  have hfindR := rocFindRootBag_meets (w := w) (get_proc hprepM "rocFindRootBag") hfill14 hcntM
  have hpost := rocBuildPostorder_meets (w := w) (get_proc hprepM "rocBuildPostorder") hsort
  have hch := rocBuildChildren_meets (w := w) (get_proc hprepM "rocBuildChildren") hadj
  have hfiltA := rocFilterAdh_meets (w := w) (get_proc hprepM "rocFilterAdh")
  have hseps := rocBuildSeps_meets (w := w) (get_proc hprepM "rocBuildSeps") hcs hfiltA
  have hoe := rocBuildOwnedEdges_meets (w := w) (get_proc hprepM "rocBuildOwnedEdges") hadj
  have hst4 := rocStore4_meets (w := w) (get_proc hptM "rocStore4")
  have hst5_50 := rocStore5_meets (w := w) (get_proc hptM "rocStore5")
  have hst5_45 := rocStore5_meets_45 (w := w) (get_proc hptM "rocStore5")
  have hst7_65 := rocStore7_meets (w := w) (get_proc hptM "rocStore7")
  have hst7_60 := rocStore7_meets_60 (w := w) (get_proc hptM "rocStore7")
  have hinit16 := rocInitHdr16_meets (w := w) (get_proc hptM "rocInitHdr16") hst5_50 hst7_65 hst4
  have hclqW := rocClqEdgeWords_meets (w := w) (get_proc hptM "rocClqEdgeWords")
  have hrunL := rocPrepRunLean_meets (w := w) (get_proc hptM "rocPrepRunLean") hclqW haddClq hlean
  have hunpOnly := rocPrepUnpackOnly_meets (w := w) (get_proc hptM "rocPrepUnpackOnly") hunpack
  have hrootHdr := rocPrepRootHdr_meets (w := w) (get_proc hptM "rocPrepRootHdr") hfindR hinit16
  have hunpRoot := rocPrepUnpackRoot_meets (w := w) (get_proc hptM "rocPrepUnpackRoot") hunpOnly hrootHdr
  have hs1 := rocPrepStage1_meets (w := w) (get_proc hptM "rocPrepStage1") hrunL hunpRoot
  have hrootT := rocRootTree_meets (w := w) (get_proc hptM "rocRootTree") hdbl hadj hbfs hfill14 hpar hhigh
  have hpostCh := rocPrepPostCh_meets (w := w) (get_proc hptM "rocPrepPostCh") hpost hch
  have hsepP := rocPrepSep_meets (w := w) (get_proc hptM "rocPrepSep") hseps
  have hoeP := rocPrepOe_meets (w := w) (get_proc hptM "rocPrepOe") hoe hst7_65
  have hsepOe := rocPrepSepOe_meets (w := w) (get_proc hptM "rocPrepSepOe") hsepP hoeP
  have hcsrs := rocPrepCsrs_meets (w := w) (get_proc hptM "rocPrepCsrs") hpostCh hsepOe
  have hs2h := rocPrepStage2Hdr_meets (w := w) (get_proc hptM "rocPrepStage2Hdr") hrootT
  have hs3w := rocPrepStage3Wrap_meets (w := w) (get_proc hptM "rocPrepStage3Wrap") hcsrs
  have hs23 := rocPrepStage23_meets (w := w) (get_proc hptM "rocPrepStage23") hs2h hs3w
  have hpt := rocPrepTree_meets (w := w) (get_proc hptM "rocPrepTree") hs1 hs23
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
  have hcopy := Wram.arrayMod_copy_meets (w := w) harr
  have hcs := Wram.arrayMod_copySlice_meets (w := w) harr
  have hfill20 : Meets w prog (idx "fill") ((fillSpec w).withCost fun x _ => 20 * x.1.length + 20) :=
    (Wram.arrayMod_fill_meets (w := w) harr).withCost_mono (fun _ _ => by wr_omega)
  have hnadj := rocBuildNamedAdj_meets (w := w) (get_proc hbhM "rocBuildNamedAdj") hfill20
  have hcpOne := rocCopyOneRowSkipWit_meets (w := w) (get_proc hbhM "rocCopyOneRowSkipWit") hcopy hskipLists
  have hstrip := rocStripWitnesses_meets (w := w) (get_proc hbhM "rocStripWitnesses") hcpOne
  have hscan := rocScanLabelsDetail_meets (w := w) (get_proc hbhM "rocScanLabelsDetail")
  have hfiltOne := rocFilterOneValRow_meets (w := w) (get_proc hbhM "rocFilterOneValRow") hscan hcopy
  have hfilt := rocFilterValRows_meets (w := w) (get_proc hbhM "rocFilterValRows") hfiltOne
  have hposI := rocPosInit_meets (w := w) (get_proc hbaM "rocPosInit")
  have hposR := rocPosReset_meets (w := w) (get_proc hbaM "rocPosReset")
  have hmapP := rocMapViaPos_meets (w := w) (get_proc hbaM "rocMapViaPos")
  have hmapIn := rocMapViaPos_meets_inPlace (w := w) (get_proc hbaM "rocMapViaPos")
  have hctxE := rocEmitCtxEdges_meets (w := w) (get_proc hbaM "rocEmitCtxEdges")
  have hemOne := rocEmitOneChild_meets (w := w) (get_proc hbaM "rocEmitOneChild")
  have hemAll := rocEmitAllChildren_meets (w := w) (get_proc hbaM "rocEmitAllChildren") hemOne
  have hcpCh := rocCopyChildSeps_meets (w := w) (get_proc hbaM "rocCopyChildSeps") hcs
  have hchB := rocComputeChBases_meets (w := w) (get_proc hbaM "rocComputeChBases")
  have hasm := rocAssembleBag_meets (w := w) (get_proc hbaM "rocAssembleBag") hposI hmapP hmapIn hctxE hemAll hposR
  have hst6 := rocStore6_meets (w := w) (get_proc hpbM "rocStore6")
  have hmax2 := rocMax2_meets (w := w) (get_proc hpbM "rocMax2")
  have hcp1 := rocComputeParams1_meets (w := w) (get_proc hpbM "rocComputeParams1") heM heT heE
  have hcp2 := rocComputeParams2_meets (w := w) (get_proc hpbM "rocComputeParams2") hmax2 hagO
  have hcp := rocComputeParams_meets (w := w) (get_proc hpbM "rocComputeParams") hmax2 hcp1 hcp2 hst5_45
  have hsumCh := rocSumChildSepLens_meets (w := w) (get_proc hpbM "rocSumChildSepLens")
  have hallCh := rocBagAllocCh_meets (w := w) (get_proc hpbM "rocBagAllocCh") hsumCh hcpCh hchB
  have hasmP := rocBagAssemblePrep_meets (w := w) (get_proc hpbM "rocBagAssemblePrep") hallCh hst7_60
  have hasmS := rocBagAssembleStage_meets (w := w) (get_proc hpbM "rocBagAssembleStage") hasmP hasm
  have hupd := rocBagProcessUpdate_meets (w := w) (get_proc hpbM "rocBagProcessUpdate")
  have hcall := rocBagProcessCall_meets (w := w) (get_proc hpbM "rocBagProcessCall") hprocB
  have hprocS := rocBagProcessStage_meets (w := w) (get_proc hpbM "rocBagProcessStage") hcall hupd
  have hsu1 := rocBagSendUpMode1_meets (w := w) (get_proc hpbM "rocBagSendUpMode1") hstrip htg
  have hsu0 := rocBagSendUpMode0_meets (w := w) (get_proc hpbM "rocBagSendUpMode0") htg
  have hsuS := rocBagSendUpStage_meets (w := w) (get_proc hpbM "rocBagSendUpStage") hnadj hsu1 hsu0
  have hloop := rocPostorderAlgoTopMod_meets (w := w) (C_lean := C_lean) (C'_lean := C'_lean)
    hpaM hcopy hst6 hasmS hprocS hsuS
  have hcore := rocPostorderCore_meets (w := w) (get_proc hppM "rocPostorderCore") hcp hprep hloop
  have hval := rocPassVal_meets (w := w) (get_proc hppM "rocPassVal") hcore hfilt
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
  have hcopy := Wram.arrayMod_copy_meets (w := w) harr
  have hfill14 := Wram.arrayMod_fill_meets (w := w) harr
  have hinc := Wram.incMod_incBuild_meets hw1 harr hincM
  have hbrBfs := rocRunBranchBfs_meets (w := w) (get_proc hrpM "rocRunBranchBfs")
    (gfBranchBfsOne_meets (w := w) (get_proc hrpM "gfBranchBfsOne"))
  have hskipReq := rocSkipLiftReq_meets (w := w) (get_proc hrthM "rocSkipLiftReq") hskipLists
  have happCtx := rocApplyLiftCtx_meets (w := w) (get_proc hrthM "rocApplyLiftCtx")
  have hpushCh := rocPushLiftChildren_meets (w := w) (get_proc hrthM "rocPushLiftChildren") hskipReq
  have hbuildReq := rocBuildRootReq_meets (w := w) (get_proc hrthM "rocBuildRootReq") hcopy
  have hemEnc := rocEmitEncLists_meets (w := w) (get_proc hrthM "rocEmitEncLists") hcopy
  have hemWit := rocEmitOrigWitness_meets (w := w) (get_proc hrthM "rocEmitOrigWitness") hemEnc hcopy
  have hstLift := rocTraceStepLift_meets (w := w) (get_proc hrtdM "rocTraceStepLift") hlift
  have hstApp := rocTraceStepApplyPush_meets (w := w) (get_proc hrtdM "rocTraceStepApplyPush") happCtx hpushCh
  have hst := rocTraceStep_meets (w := w) (C_lean := C_lean) (C'_lean := C'_lean)
    (eBound := eBound) (C_tg := C_tg) (T_bag := T_bag) (get_proc hrtdM "rocTraceStep") hstLift hstApp
  have htrRow := rocTraceOneRow_meets (w := w) (get_proc hrtdM "rocTraceOneRow") hst
  have hskipW := rocSkipRootWitness_meets (w := w) (get_proc hrtdM "rocSkipRootWitness") hskipLists
  have hcntKept := rocCountKeptRootRows_meets (w := w) (get_proc hrtdM "rocCountKeptRootRows") hscan hskipW
  have hprepArr := rocPrepRowArrays_meets (w := w) (get_proc hrtrM "rocPrepRowArrays") hfill14
  have hbfsEmit := rocBfsAndEmitWit_meets (w := w) (get_proc hrtrM "rocBfsAndEmitWit") hbrBfs hemWit
  have hkeptRow := rocTraceKeptRow_meets (w := w) (get_proc hrtrM "rocTraceKeptRow")
    hcopy hbuildReq hprepArr htrRow hbfsEmit
  have honeEnt := rocTraceOneRootEntry_meets (w := w) (get_proc hrtrM "rocTraceOneRootEntry")
    hscan hskipW hkeptRow
  have hwTr := rocInitWriteTrCtx_meets (w := w) (get_proc hrttM "rocInitWriteTrCtx")
  have hwRt := rocInitWriteRtCtx_meets (w := w) (get_proc hrttM "rocInitWriteRtCtx")
  have htail := rocInitTraceCtxTail_meets (w := w) (get_proc hrttM "rocInitTraceCtxTail") hcntKept hwTr hwRt
  have hinit := rocInitTraceCtx_meets (w := w) (C_lean := C_lean) (C'_lean := C'_lean)
    (eBound := eBound) (C_tg := C_tg) (T_bag := T_bag) (C_lift := C_lift)
    (get_proc hrttM "rocInitTraceCtx") hinc htail
  have htbl := rocTraceRootTable_meets (w := w) (get_proc hrttM "rocTraceRootTable") hinit honeEnt
  exact rocPassModel_meets (w := w) (get_proc hrttM "rocPassModel") hcore htbl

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
  have hcopy := Wram.arrayMod_copy_meets (w := w) harr
  have hfill20 : Meets w prog (idx "fill") ((fillSpec w).withCost fun x _ => 20 * x.1.length + 20) :=
    (Wram.arrayMod_fill_meets (w := w) harr).withCost_mono (fun _ _ => by wr_omega)
  have hind : 1 < 2 ^ w → Meets w prog (idx "inducedSubgraph")
      ((Wram.inducedSubgraphSpec w).withCost fun x _ => Wram.inducedSubgraphCost x.1.n x.1.m) :=
    fun hw1 => Wram.inducedMod_inducedSubgraph_meets hw1 hindM
  have hpref := rocBuildPrefixGraph_meets (w := w) (get_proc hesM "rocBuildPrefixGraph") hfill20 hind
  have hhas := rocHasKhRow_meets (w := w) (get_proc hesM "rocHasKhRow")
  have hskipL := rocSkipEncLists_meets (w := w) (get_proc hesM "rocSkipEncLists")
  have hfillS := rocFillKhSlots_meets (w := w) (get_proc hesM "rocFillKhSlots")
  have hemE := rocEmitKhEdges_meets (w := w) (get_proc hesM "rocEmitKhEdges")
  have hwrKh := rocWriteKhModel_meets (w := w) (get_proc hesM "rocWriteKhModel") hcopy hfillS hemE
  have hskipE := rocSkipEntry_meets (w := w) (get_proc hesM "rocSkipEntry") hskipL
  have htryW := rocTryWriteKhEntry_meets (w := w) (get_proc hesM "rocTryWriteKhEntry") hskipL hwrKh
  have hext := rocExtractKhModel_meets (w := w) (get_proc hesM "rocExtractKhModel") hskipE htryW
  have hdec := rocDecideKhPrefix_meets (w := w) hT_mono (get_proc hecM "rocDecideKhPrefix") hpref hval hhas
  have hrunF := rocRunFinalPass_meets (w := w) hT_mono (get_proc hecM "rocRunFinalPass") hpref hmod
  have hrecF := rocRecoverFinal_meets (w := w) (get_proc hecM "rocRecoverFinal") hrunF hext
  exact rocRecoverEarlyClique_meets (w := w) (get_proc hecM "rocRecoverEarlyClique") hdec hrecF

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
  let modList : List (Module String) :=
    [renameModule ("ln." ++ ·) leanMod,
     renameModule ("pb." ++ ·) pbMod,
     renameModule ("to." ++ ·) toMod,
     renameModule ("ag." ++ ·) agMod,
     renameModule ("em." ++ ·) emMod,
     renameModule ("et." ++ ·) etMod,
     renameModule ("ee." ++ ·) eeMod,
     renameModule ("ft." ++ ·) ftMod,
     baseM]
  let mod : Module String := Wram.concatMods modList
  have hmodNR : mod.NoRand := by
    refine Wram.concatMods_noRand fun m hm => ?_
    simp only [modList, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact renameModule_noRand ("ln." ++ ·) hleanNR
    · exact renameModule_noRand ("pb." ++ ·) hpbNR
    · exact renameModule_noRand ("to." ++ ·) htoNR
    · exact renameModule_noRand ("ag." ++ ·) hagNR
    · exact renameModule_noRand ("em." ++ ·) hemNR
    · exact renameModule_noRand ("et." ++ ·) hetNR
    · exact renameModule_noRand ("ee." ++ ·) heeNR
    · exact renameModule_noRand ("ft." ++ ·) hftNR
    · exact rocBaseMod_noRand _ _ _ _ _ _ _ _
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
      rw [show mod.names = modList.flatMap Module.names from Wram.concatMods_names modList]
      simp only [modList, List.flatMap_cons, List.flatMap_nil, List.append_nil, hb]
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
  · exact Wram.mem_concatMods_names_at 8 rfl
      (Wram.mem_concatMods_names_at 0 rfl (by simp [rocMainTopMod, Module.names]))
  · exact Wram.mem_concatMods_names_at 8 rfl
      (Wram.mem_concatMods_names_at 7 rfl (by simp [rocPostorderPassTopMod, Module.names]))
  · exact Wram.mem_concatMods_names_at 7 rfl
      (by rw [renameModule_names]; exact List.mem_map_of_mem hftMem)
  · intro w prog idx hpl
    have hpl_ft : ftMod.Placed prog (idx ∘ ("ft." ++ ·)) :=
      placed_of_renameModule (Wram.placed_concatMods_at hpl 7 rfl)
    have hfits := hftMeets w prog (idx ∘ ("ft." ++ ·)) hpl_ft
    have hpl_base : baseM.Placed prog idx := Wram.placed_concatMods_at hpl 8 rfl
    have hpl_main : rocMainTopMod.Placed prog idx := Wram.placed_concatMods_at hpl_base 0 rfl
    have hpl_pp : rocPostorderPassTopMod.Placed prog idx := Wram.placed_concatMods_at hpl_base 7 rfl
    by_cases hw1 : 1 < 2 ^ w
    · have hpl_ln : leanMod.Placed prog (idx ∘ ("ln." ++ ·)) :=
        placed_of_renameModule (Wram.placed_concatMods_at hpl 0 rfl)
      have hpl_pb : pbMod.Placed prog (idx ∘ ("pb." ++ ·)) :=
        placed_of_renameModule (Wram.placed_concatMods_at hpl 1 rfl)
      have hpl_to : toMod.Placed prog (idx ∘ ("to." ++ ·)) :=
        placed_of_renameModule (Wram.placed_concatMods_at hpl 2 rfl)
      have hpl_ag : agMod.Placed prog (idx ∘ ("ag." ++ ·)) :=
        placed_of_renameModule (Wram.placed_concatMods_at hpl 3 rfl)
      have hpl_em : emMod.Placed prog (idx ∘ ("em." ++ ·)) :=
        placed_of_renameModule (Wram.placed_concatMods_at hpl 4 rfl)
      have hpl_et : etMod.Placed prog (idx ∘ ("et." ++ ·)) :=
        placed_of_renameModule (Wram.placed_concatMods_at hpl 5 rfl)
      have hpl_ee : eeMod.Placed prog (idx ∘ ("ee." ++ ·)) :=
        placed_of_renameModule (Wram.placed_concatMods_at hpl 6 rfl)
      have hpl_ec : (rocEarlyCliqueMod "rocPassVal" "rocPassModel").Placed prog idx :=
        Wram.placed_concatMods_at hpl_base 1 rfl
      have hpl_es : rocEarlyScanMod.Placed prog idx := Wram.placed_concatMods_at hpl_base 2 rfl
      have hpl_rtt : rocRootTraceTopMod.Placed prog idx := Wram.placed_concatMods_at hpl_base 3 rfl
      have hpl_rtr : rocRootTraceRowMod.Placed prog idx := Wram.placed_concatMods_at hpl_base 4 rfl
      have hpl_rtd : (rocRootTraceDfsMod ("to." ++ liftEntry)).Placed prog idx :=
        Wram.placed_concatMods_at hpl_base 5 rfl
      have hpl_rth : rocRootTraceHelpersMod.Placed prog idx := Wram.placed_concatMods_at hpl_base 6 rfl
      have hpl_pa : rocPostorderAlgoTopMod.Placed prog idx := Wram.placed_concatMods_at hpl_base 8 rfl
      have hpl_pbt : (rocPostorderBagTopMod ("em." ++ emEntry) ("et." ++ etEntry)
          ("ee." ++ eeEntry) ("ag." ++ agOrder) ("pb." ++ pbEntry) ("to." ++ tgEntry)).Placed prog idx :=
        Wram.placed_concatMods_at hpl_base 9 rfl
      have hpl_ba : rocBagAssembleMod.Placed prog idx := Wram.placed_concatMods_at hpl_base 10 rfl
      have hpl_bh : rocBagHelpersMod.Placed prog idx := Wram.placed_concatMods_at hpl_base 11 rfl
      have hpl_pt : (rocPrepTreeTopMod ("ln." ++ leanEntry)).Placed prog idx :=
        Wram.placed_concatMods_at hpl_base 12 rfl
      have hpl_pr : rocPrepMod.Placed prog idx := Wram.placed_concatMods_at hpl_base 13 rfl
      have hpl_rp : rocRowPrepMod.Placed prog idx := Wram.placed_concatMods_at hpl_base 14 rfl
      have hpl_bo : bagOwnersSub1Mod.Placed prog idx := Wram.placed_concatMods_at hpl_base 15 rfl
      have hpl_cs : countSortMod.Placed prog idx := Wram.placed_concatMods_at hpl_base 16 rfl
      have hpl_bfs : WordRAM.Std.bfsMod.Placed prog idx := Wram.placed_concatMods_at hpl_base 17 rfl
      have hpl_adj : WordRAM.Std.adjMod.Placed prog idx := Wram.placed_concatMods_at hpl_base 18 rfl
      have hpl_inc : Wram.incMod.Placed prog idx := Wram.placed_concatMods_at hpl_base 19 rfl
      have hpl_ind : Wram.inducedMod.Placed prog idx := Wram.placed_concatMods_at hpl_base 20 rfl
      have hpl_arr : WordRAM.Std.arrayMod.Placed prog idx := Wram.placed_concatMods_at hpl_base 21 rfl
      have hskipL := rocSkipEncLists_meets (w := w) (get_proc hpl_es "rocSkipEncLists")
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
      have hmain := rocMainModel_meets (w := w) (get_proc hpl_main "rocMainModel") hmod_Tp hrec
      have hval_T : Meets w prog (idx "rocPassVal") (rowsOrCliqueValSpec w T) :=
        rowsOrCliqueValSpec_mono (fun q N => by unfold T rocMainModelBud; wr_omega) hval_Tp
      exact ⟨hmain, hval_T, hfits⟩
    · have hTge1 : ∀ q N, 1 ≤ T q N := fun q N => by unfold T rocMainModelBud; wr_omega
      have h1 := (rocSpec_vacuous_of_le_one (get_proc hpl_main "rocMainModel") hw1 hTge1).1
      have h2 := (rocSpec_vacuous_of_le_one (get_proc hpl_pp "rocPassVal") hw1 hTge1).2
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
