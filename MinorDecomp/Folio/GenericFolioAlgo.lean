module

public import MinorDecomp.Folio.GenericFolioEntry

/-!
# Deterministic linear-time Word-RAM algorithm for `[KPS, Lemma 8.1]`

This file completes the formalization of `[KPS, Lemma 8.1]` (`arXiv:2404.03958v1`, pp. 71–72;
used in Lemma 14.1 of M. Hajiaghayi and M. JafariRaviz, *Graph
Minor Decomposition in Almost-Linear Time* (version of November 27, 2026)) as a single
parameter-free deterministic linkable `Module String` (`genericFolioMod`, independent of `k` and
`δ`) that accepts `(k, δ)` at run time and meets `genericFolioSpec`.
-/

namespace MinorDecomp

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 4: One deterministic parameter-free module (`genericFolioMod`) and contract -/

/-- Parameter-free row-emission and phase-driver module for `[KPS, Lemma 8.1]`. -/
def gfAlgoMod : Module String :=
  ⟨[("gfEmitRowVerts", fun idx => gfEmitRowVerts (idx "copySlice")),
    ("gfEmitRowTrees", fun idx => gfEmitRowTrees (idx "copySlice")),
    ("gfEmitRowJEdges", fun _ => gfEmitRowJEdges),
    ("gfEmitOneRow", fun idx => gfEmitOneRow (idx "gfEmitRowVerts") (idx "gfEmitRowTrees") (idx "gfEmitRowJEdges")),
    ("gfEmitAllRows", fun idx => gfEmitAllRows (idx "gfEmitOneRow")),
    ("gfRunFind", fun idx => gfRunFind (idx "gfGenSubTable") (idx "fill")
      (idx "gfMarkX") (idx "gfCollectAvail") (idx "gfFindWitness")),
    ("gfPrepPhase2", fun idx => gfPrepPhase2 (idx "gfGenRowTable") (idx "incBuild")),
    ("gfRunBuild", fun idx => gfRunBuild (idx "gfBranchForest") (idx "gfAssembleClique")),
    ("gfRunEmit", fun idx => gfRunEmit (idx "gfEmitAllRows")),
    ("gfRunBuildEmit", fun idx => gfRunBuildEmit (idx "gfRunBuild") (idx "gfRunEmit"))]⟩

/-- Parameter-free entry-point module for `[KPS, Lemma 8.1]`. -/
def gfMainMod : Module String :=
  ⟨[("genericFolio", fun idx => gfEntry (idx "gfRunFind") (idx "gfPrepPhase2") (idx "gfRunBuildEmit"))]⟩

/-- Complete list of sub-modules forming `genericFolioMod` (independent of `k` and `δ`). -/
def genericFolioMods : List (Module String) :=
  [gfMainMod, gfAlgoMod, gfTablesMod, gfBuildMod, gfFindMod,
   Flow.flowMod, Wram.incMod, arrayMod, stackMod]

/-- One self-contained deterministic linkable `Module String` for `[KPS, Lemma 8.1]`,
independent of parameters `k` and `δ`. Exports `"genericFolio"`. -/
def genericFolioMod : Module String :=
  ⟨linkProcs genericFolioMods⟩

theorem genericFolioMod_names_nodup : genericFolioMod.names.Nodup := by
  have h : genericFolioMod.names =
      ["genericFolio",
       "gfEmitRowVerts", "gfEmitRowTrees", "gfEmitRowJEdges",
       "gfEmitOneRow", "gfEmitAllRows", "gfRunFind", "gfPrepPhase2", "gfRunBuild", "gfRunEmit", "gfRunBuildEmit",
       "gfNextComb", "gfGenSubTable", "gfOdomNext", "gfFillPairs",
       "gfBuildConstBuf", "gfEmitEdgeSubsets", "gfGenRowTableStep", "gfGenRowTableRN", "gfGenRowTable",
       "gfBranchBfsOne", "gfBuildBrId", "gfBranchForest", "gfFillJoinMat",
       "gfCopyTwo", "gfAssembleMatchedHdr", "gfAssembleMatchedCopy", "gfAssembleMatchedStep", "gfAssembleMatched", "gfAssembleUnmatched", "gfAssembleClique",
       "gfMarkX", "gfCollectAvail", "gfBuildContracted", "gfTryExit", "gfFindWitness",
       "flowBfsScanOut", "flowBfsRound", "flowAugRemove", "flowAugAdd",
       "flowWriteOnePath", "flowWritePaths", "flowWriteSep", "disjointPaths",
       "incCount", "incFill", "incBuild",
       "copy", "copyDown", "fill", "equal", "reverse", "sum", "argmax", "prefixSums", "copySlice",
       "stackNew", "stackPush", "stackPop", "stackSize",
       "queueNew", "enqueue", "dequeue", "queueSize"] := rfl
  rw [h]
  exact nodup_of_check (by decide)

theorem genericFolioMod_noRand : genericFolioMod.NoRand := by
  have hMain : gfMainMod.NoRand := by unfold gfMainMod; wram_no_rand
  have hAlgo : gfAlgoMod.NoRand := by unfold gfAlgoMod; wram_no_rand
  have hTables : gfTablesMod.NoRand := gfTablesMod_noRand
  have hBuild : gfBuildMod.NoRand := gfBuildMod_noRand
  have hFind : gfFindMod.NoRand := gfFindMod_noRand
  have hFlow : Flow.flowMod.NoRand := Flow.flowMod_noRand
  have hInc : Wram.incMod.NoRand := Wram.incMod_noRand
  have hArr : arrayMod.NoRand := by unfold arrayMod; wram_no_rand
  have hStk : stackMod.NoRand := by unfold stackMod; wram_no_rand
  intro q hq idx
  simp only [genericFolioMod, genericFolioMods, linkProcs, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.mem_append] at hq
  rcases hq with hq | hq | hq | hq | hq | hq | hq | hq | hq
  · exact hMain q hq idx
  · exact hAlgo q hq idx
  · exact hTables q hq idx
  · exact hBuild q hq idx
  · exact hFind q hq idx
  · exact hFlow q hq idx
  · exact hInc q hq idx
  · exact hArr q hq idx
  · exact hStk q hq idx

private lemma placed_of_mem_genericFolioMods {m : Module String} {prog : Program} {idx : String → ℕ}
    (hP : genericFolioMod.Placed prog idx) (hm : m ∈ genericFolioMods) : m.Placed prog idx :=
  fun n b hq => hP n b (List.mem_flatMap.mpr ⟨m, hm, hq⟩)

/-- **Module placement theorem for `"genericFolio"` (`[KPS, Lemma 8.1]`):** in any program placing
`genericFolioMod` and at any word size `w`, `"genericFolio"` takes `(k, δ)` at run time together
with a valid graph `G`, vertex list `X` of size `k`, and a well-linked `K_h`-minor model `M`
(`3k + δ ≤ h`), and deterministically writes explicit flat-encoded `RowTreeModel`s (with original
spanning branch trees and joining edges) for all canonical rows on `X` of detail at most `δ`, in
time and space `genericFolioBudConst k δ * (G.size + 1)`. -/
theorem genericFolioMod_meets {w : ℕ} {prog : Program} {idx : String → ℕ}
    (hP : genericFolioMod.Placed prog idx) :
    Meets w prog (idx "genericFolio") (genericFolioSpec w fun x => genericFolioBudConst x.1 x.2) := by
  have hP_main : gfMainMod.Placed prog idx :=
    placed_of_mem_genericFolioMods hP (by simp [genericFolioMods])
  have hP_algo : gfAlgoMod.Placed prog idx :=
    placed_of_mem_genericFolioMods hP (by simp [genericFolioMods])
  have hP_tables : gfTablesMod.Placed prog idx :=
    placed_of_mem_genericFolioMods hP (by simp [genericFolioMods])
  have hP_build : gfBuildMod.Placed prog idx :=
    placed_of_mem_genericFolioMods hP (by simp [genericFolioMods])
  have hP_find : gfFindMod.Placed prog idx :=
    placed_of_mem_genericFolioMods hP (by simp [genericFolioMods])
  have hP_flow : Flow.flowMod.Placed prog idx :=
    placed_of_mem_genericFolioMods hP (by simp [genericFolioMods])
  have hP_inc : Wram.incMod.Placed prog idx :=
    placed_of_mem_genericFolioMods hP (by simp [genericFolioMods])
  have hP_arr : arrayMod.Placed prog idx :=
    placed_of_mem_genericFolioMods hP (by simp [genericFolioMods])
  have hP_stk : stackMod.Placed prog idx :=
    placed_of_mem_genericFolioMods hP (by simp [genericFolioMods])
  have hEntry := hP_main.get (n := "genericFolio")
    (b := fun idx => gfEntry (idx "gfRunFind") (idx "gfPrepPhase2") (idx "gfRunBuildEmit")) (by simp [gfMainMod])
  by_cases hw14 : 14 < 2 ^ w
  · have hw1 : 1 < 2 ^ w := by wr_omega
    -- Standard library + incidence + flow
    have hfill := fill_meets (w := w) (arrayMod_get hP_arr (n := "fill") (by simp [arrayMod]))
    have hcopy := copySlice_meets (w := w) (arrayMod_get hP_arr (n := "copySlice") (by simp [arrayMod]))
    have hpre := prefixSums_meets (w := w) (arrayMod_get hP_arr (n := "prefixSums") (by simp [arrayMod]))
    have hincCnt := Wram.incCount_meets hw1 (hP_inc.get (n := "incCount") (b := fun _ => Wram.incCount) (by simp [Wram.incMod]))
    have hincFill := Wram.incFill_meets hw1 (hP_inc.get (n := "incFill") (b := fun _ => Wram.incFill) (by simp [Wram.incMod]))
    have hinc := Wram.incBuild_meets hw1
      (hP_inc.get (n := "incBuild") (b := fun idx => Wram.incBuild (idx "incCount") (idx "prefixSums") (idx "incFill")) (by simp [Wram.incMod]))
      hincCnt hpre hincFill
    -- Runtime table generators
    have hcopy25 : Meets w prog (idx "copySlice") ((copySliceSpec w).withCost fun x _ => 25 * x.2.2.2.2 + 20) :=
      hcopy.withCost_mono fun x _ => by wr_omega
    have hnextC := gfNextComb_meets (w := w)
      (hP_tables.get (n := "gfNextComb") (b := fun _ => gfNextComb) (by simp [gfTablesMod]))
    have hgenSub := gfGenSubTable_meets (w := w)
      (hP_tables.get (n := "gfGenSubTable") (b := fun idx => gfGenSubTable (idx "copySlice") (idx "gfNextComb")) (by simp [gfTablesMod]))
      hcopy25 hnextC
    have hodom := gfOdomNext_meets (w := w)
      (hP_tables.get (n := "gfOdomNext") (b := fun _ => gfOdomNext) (by simp [gfTablesMod]))
    have hfillP := gfFillPairs_meets (w := w)
      (hP_tables.get (n := "gfFillPairs") (b := fun _ => gfFillPairs) (by simp [gfTablesMod]))
    have hbuildC := gfBuildConstBuf_meets (w := w)
      (hP_tables.get (n := "gfBuildConstBuf") (b := fun _ => gfBuildConstBuf) (by simp [gfTablesMod]))
    have hemitE := gfEmitEdgeSubsets_meets (w := w)
      (hP_tables.get (n := "gfEmitEdgeSubsets") (b := fun idx => gfEmitEdgeSubsets (idx "copySlice") (idx "fill") (idx "gfOdomNext")) (by simp [gfTablesMod]))
      hcopy25 hfill hodom
    have hgenRowStep := gfGenRowTableStep_meets (w := w)
      (hP_tables.get (n := "gfGenRowTableStep") (b := fun idx => gfGenRowTableStep (idx "gfOdomNext")
        (idx "gfBuildConstBuf") (idx "gfEmitEdgeSubsets")) (by simp [gfTablesMod]))
      hodom hbuildC hemitE
    have hgenRowRN := gfGenRowTableRN_meets (w := w)
      (hP_tables.get (n := "gfGenRowTableRN") (b := fun idx => gfGenRowTableRN (idx "fill")
        (idx "gfFillPairs") (idx "gfGenRowTableStep")) (by simp [gfTablesMod]))
      hfill hfillP hgenRowStep
    have hgenRow := gfGenRowTable_meets (w := w)
      (hP_tables.get (n := "gfGenRowTable") (b := fun idx => gfGenRowTable (idx "gfGenRowTableRN")) (by simp [gfTablesMod]))
      hgenRowRN
    -- Phase 1 procedures
    have hmarkX := gfMarkX_meets hw1 (hP_find.get (n := "gfMarkX") (b := fun _ => gfMarkX) (by simp [gfFindMod]))
    have havail := gfCollectAvail_meets hw1 (hP_find.get (n := "gfCollectAvail") (b := fun _ => gfCollectAvail) (by simp [gfFindMod]))
    have hbc := gfBuildContracted_meets hw1
      (hP_find.get (n := "gfBuildContracted") (b := fun idx => gfBuildContracted (idx "fill")) (by simp [gfFindMod]))
      hfill
    have hqnew := queueNew_meets (w := w) (hP_stk.get (n := "queueNew") (b := fun _ => queueNew) (by simp [stackMod]))
    have henq := enqueue_meets (w := w) (hP_stk.get (n := "enqueue") (b := fun _ => enqueue) (by simp [stackMod]))
    have hdeq := dequeue_meets (w := w) (hP_stk.get (n := "dequeue") (b := fun _ => dequeue) (by simp [stackMod]))
    have hqsz := queueSize_meets (w := w) (hP_stk.get (n := "queueSize") (b := fun _ => queueSize) (by simp [stackMod]))
    have hscan := Flow.flowBfsScanOut_meets (w := w)
      (hP_flow.get (n := "flowBfsScanOut") (b := fun idx => Flow.flowBfsScanOut (idx "enqueue")) (by simp [Flow.flowMod])) henq
    have hbfsR := Flow.flowBfsRound_meets (w := w)
      (hP_flow.get (n := "flowBfsRound") (b := fun idx => Flow.flowBfsRound (idx "fill") (idx "enqueue") (idx "dequeue") (idx "queueSize") (idx "flowBfsScanOut")) (by simp [Flow.flowMod]))
      hfill henq hdeq hqsz hscan
    have hrem := Flow.flowAugRemove_meets (w := w) (hP_flow.get (n := "flowAugRemove") (b := fun _ => Flow.flowAugRemove) (by simp [Flow.flowMod]))
    have hadd := Flow.flowAugAdd_meets (w := w) (hP_flow.get (n := "flowAugAdd") (b := fun _ => Flow.flowAugAdd) (by simp [Flow.flowMod]))
    have hwo := Flow.flowWriteOnePath_meets (w := w) (hP_flow.get (n := "flowWriteOnePath") (b := fun _ => Flow.flowWriteOnePath) (by simp [Flow.flowMod]))
    have hwP := Flow.flowWritePaths_meets (w := w)
      (hP_flow.get (n := "flowWritePaths") (b := fun idx => Flow.flowWritePaths (idx "flowWriteOnePath")) (by simp [Flow.flowMod])) hwo
    have hwS := Flow.flowWriteSep_meets (w := w) (hP_flow.get (n := "flowWriteSep") (b := fun _ => Flow.flowWriteSep) (by simp [Flow.flowMod]))
    have hdp_exact := Flow.disjointPaths_meets
      (hP_flow.get (n := "disjointPaths") (b := fun idx => Flow.disjointPaths (idx "fill") (idx "queueNew") (idx "flowBfsRound") (idx "flowAugRemove") (idx "flowAugAdd") (idx "flowWritePaths") (idx "flowWriteSep")) (by simp [Flow.flowMod]))
      hfill hqnew hbfsR hrem hadd hwP hwS
    have htry := gfTryExit_meets
      (hP_find.get (n := "gfTryExit") (b := fun idx => gfTryExit (idx "gfBuildContracted") (idx "incBuild") (idx "disjointPaths")) (by simp [gfFindMod]))
      hbc hinc hdp_exact
    have hfind := gfFindWitness_meets hw14
      (hP_find.get (n := "gfFindWitness") (b := fun idx => gfFindWitness (idx "gfTryExit")) (by simp [gfFindMod]))
      htry
    -- Phase 2 procedures
    have hbfs1 := gfBranchBfsOne_meets (w := w) (hP_build.get (n := "gfBranchBfsOne") (b := fun _ => gfBranchBfsOne) (by simp [gfBuildMod]))
    have hbrId := gfBuildBrId_meets (w := w)
      (hP_build.get (n := "gfBuildBrId") (b := fun idx => gfBuildBrId (idx "fill")) (by simp [gfBuildMod])) hfill
    have hforest := gfBranchForest_meets (w := w)
      (hP_build.get (n := "gfBranchForest") (b := fun idx => gfBranchForest (idx "fill") (idx "gfBuildBrId") (idx "gfBranchBfsOne")) (by simp [gfBuildMod]))
      hfill hbrId hbfs1
    have hjm := gfFillJoinMat_meets (w := w) (hP_build.get (n := "gfFillJoinMat") (b := fun _ => gfFillJoinMat) (by simp [gfBuildMod]))
    have hcopy2 := gfCopyTwo_meets (w := w)
      (hP_build.get (n := "gfCopyTwo") (b := fun idx => gfCopyTwo (idx "copySlice")) (by simp [gfBuildMod]))
      hcopy
    have hhdr := gfAssembleMatchedHdr_meets (w := w)
      (hP_build.get (n := "gfAssembleMatchedHdr") (b := fun _ => gfAssembleMatchedHdr) (by simp [gfBuildMod]))
    have hcopyM := gfAssembleMatchedCopy_meets (w := w)
      (hP_build.get (n := "gfAssembleMatchedCopy") (b := fun idx => gfAssembleMatchedCopy (idx "gfCopyTwo")) (by simp [gfBuildMod]))
      hcopy2
    have hstep := gfAssembleMatchedStep_meets (w := w)
      (hP_build.get (n := "gfAssembleMatchedStep") (b := fun idx => gfAssembleMatchedStep (idx "gfAssembleMatchedHdr") (idx "gfAssembleMatchedCopy")) (by simp [gfBuildMod]))
      hhdr hcopyM
    have ham := gfAssembleMatched_meets (w := w)
      (hP_build.get (n := "gfAssembleMatched") (b := fun idx => gfAssembleMatched (idx "fill") (idx "gfAssembleMatchedStep")) (by simp [gfBuildMod]))
      hfill hstep
    have hau := gfAssembleUnmatched_meets (w := w)
      (hP_build.get (n := "gfAssembleUnmatched") (b := fun idx => gfAssembleUnmatched (idx "copySlice")) (by simp [gfBuildMod]))
      hcopy
    have hassm := gfAssembleClique_meets (w := w)
      (hP_build.get (n := "gfAssembleClique") (b := fun idx => gfAssembleClique (idx "gfAssembleMatched") (idx "gfAssembleUnmatched") (idx "gfFillJoinMat")) (by simp [gfBuildMod]))
      ham hau hjm
    -- Phase 3 & driver procedures (quantified over all `(k, δ)`)
    have hrunFind : ∀ k δ, Meets w prog (idx "gfRunFind")
        ((gfRunFindSpec w k δ).withCost fun x _ => gfRunFindCost k δ x.1.n x.1.m) := fun k δ =>
      gfRunFind_meets (k := k) (δ := δ)
        (hP_algo.get (n := "gfRunFind") (b := fun idx => gfRunFind (idx "gfGenSubTable") (idx "fill")
          (idx "gfMarkX") (idx "gfCollectAvail") (idx "gfFindWitness")) (by simp [gfAlgoMod]))
        hgenSub hfill hmarkX havail hfind
    have hprepP2 : ∀ k δ, Meets w prog (idx "gfPrepPhase2")
        ((gfPrepPhase2Spec w k δ).withCost fun x _ => gfPrepPhase2Cost k δ x.1.n x.1.m) := fun k δ =>
      gfPrepPhase2_meets (k := k) (δ := δ)
        (hP_algo.get (n := "gfPrepPhase2") (b := fun idx => gfPrepPhase2 (idx "gfGenRowTable") (idx "incBuild")) (by simp [gfAlgoMod]))
        hgenRow hinc
    have hrunBE : ∀ k δ, Meets w prog (idx "gfRunBuildEmit")
        ((gfRunBuildEmitSpec w k δ).withCost fun x _ => gfRunBuildEmitCost k δ x.1.n x.1.m x.2.2.1) := fun k δ =>
      have heV := gfEmitRowVerts_meets (w := w) (k := k) (δ := δ)
        (hP_algo.get (n := "gfEmitRowVerts") (b := fun idx => gfEmitRowVerts (idx "copySlice")) (by simp [gfAlgoMod])) hcopy
      have heT := gfEmitRowTrees_meets (w := w) (k := k) (δ := δ)
        (hP_algo.get (n := "gfEmitRowTrees") (b := fun idx => gfEmitRowTrees (idx "copySlice")) (by simp [gfAlgoMod])) hcopy
      have heJ := gfEmitRowJEdges_meets (w := w) (k := k) (δ := δ)
        (hP_algo.get (n := "gfEmitRowJEdges") (b := fun _ => gfEmitRowJEdges) (by simp [gfAlgoMod]))
      have heOne := gfEmitOneRow_meets (w := w) (k := k) (δ := δ)
        (hP_algo.get (n := "gfEmitOneRow") (b := fun idx => gfEmitOneRow (idx "gfEmitRowVerts") (idx "gfEmitRowTrees") (idx "gfEmitRowJEdges")) (by simp [gfAlgoMod]))
        heV heT heJ
      have heAll := gfEmitAllRows_meets (w := w) (k := k) (δ := δ)
        (hP_algo.get (n := "gfEmitAllRows") (b := fun idx => gfEmitAllRows (idx "gfEmitOneRow")) (by simp [gfAlgoMod]))
        heOne
      have hrunB := gfRunBuild_meets (k := k) (δ := δ)
        (hP_algo.get (n := "gfRunBuild") (b := fun idx => gfRunBuild (idx "gfBranchForest") (idx "gfAssembleClique")) (by simp [gfAlgoMod]))
        hforest hassm
      have hrunE := gfRunEmit_meets (k := k) (δ := δ)
        (hP_algo.get (n := "gfRunEmit") (b := fun idx => gfRunEmit (idx "gfEmitAllRows")) (by simp [gfAlgoMod]))
        heAll
      gfRunBuildEmit_meets (k := k) (δ := δ)
        (hP_algo.get (n := "gfRunBuildEmit") (b := fun idx => gfRunBuildEmit (idx "gfRunBuild") (idx "gfRunEmit")) (by simp [gfAlgoMod]))
        hrunB hrunE
    exact gfEntry_meets hEntry hrunFind hprepP2 hrunBE
  · sep_enter inp with _ _ _ _ _ _ _ _ _ _ _ _ hhpFit
    have hbud : 5000 ≤ genericFolioBudConst inp.k inp.δ * (inp.G.size + 1) := by
      have h1 : 5000 ≤ genericFolioBudConst inp.k inp.δ := (genericFolioBudConst_bounds inp.k inp.δ).1
      exact le_trans h1 (Nat.le_mul_of_pos_right _ (by wr_omega))
    wr_omega

end

end MinorDecomp
