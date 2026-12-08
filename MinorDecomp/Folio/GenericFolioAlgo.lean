module

public import MinorDecomp.Folio.GenericFolioEntry
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastNames
import MinorDecomp.Wram.LinkAuto
import MinorDecomp.Wram.StdLink
import MinorDecomp.Wram.FastArithHook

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
  fast_names_nodup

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
    placed_of_mem_genericFolioMods hP (List.mem_of_getElem? (i := 0) rfl)
  have hP_algo : gfAlgoMod.Placed prog idx :=
    placed_of_mem_genericFolioMods hP (List.mem_of_getElem? (i := 1) rfl)
  have hP_tables : gfTablesMod.Placed prog idx :=
    placed_of_mem_genericFolioMods hP (List.mem_of_getElem? (i := 2) rfl)
  have hP_build : gfBuildMod.Placed prog idx :=
    placed_of_mem_genericFolioMods hP (List.mem_of_getElem? (i := 3) rfl)
  have hP_find : gfFindMod.Placed prog idx :=
    placed_of_mem_genericFolioMods hP (List.mem_of_getElem? (i := 4) rfl)
  have hP_flow : Flow.flowMod.Placed prog idx :=
    placed_of_mem_genericFolioMods hP (List.mem_of_getElem? (i := 5) rfl)
  have hP_inc : Wram.incMod.Placed prog idx :=
    placed_of_mem_genericFolioMods hP (List.mem_of_getElem? (i := 6) rfl)
  have hP_arr : arrayMod.Placed prog idx :=
    placed_of_mem_genericFolioMods hP (List.mem_of_getElem? (i := 7) rfl)
  have hP_stk : stackMod.Placed prog idx :=
    placed_of_mem_genericFolioMods hP (List.mem_of_getElem? (i := 8) rfl)
  have hEntry := get_proc hP_main "genericFolio"
  by_cases hw14 : 14 < 2 ^ w
  · have hw1 : 1 < 2 ^ w := by wr_omega
    -- Standard library + incidence + flow
    have hfill := Wram.arrayMod_fill_meets (w := w) hP_arr
    have hcopy := Wram.arrayMod_copySlice_meets (w := w) hP_arr
    have hinc := Wram.incMod_incBuild_meets hw1 hP_arr hP_inc
    -- Runtime table generators
    have hcopy25 : Meets w prog (idx "copySlice") ((copySliceSpec w).withCost fun x _ => 25 * x.2.2.2.2 + 20) :=
      hcopy.withCost_mono fun x _ => by wr_omega
    have hnextC := gfNextComb_meets (w := w) (get_proc hP_tables "gfNextComb")
    have hgenSub := gfGenSubTable_meets (w := w) (get_proc hP_tables "gfGenSubTable") hcopy25 hnextC
    have hodom := gfOdomNext_meets (w := w) (get_proc hP_tables "gfOdomNext")
    have hfillP := gfFillPairs_meets (w := w) (get_proc hP_tables "gfFillPairs")
    have hbuildC := gfBuildConstBuf_meets (w := w) (get_proc hP_tables "gfBuildConstBuf")
    have hemitE := gfEmitEdgeSubsets_meets (w := w) (get_proc hP_tables "gfEmitEdgeSubsets") hcopy25 hfill hodom
    have hgenRowStep := gfGenRowTableStep_meets (w := w) (get_proc hP_tables "gfGenRowTableStep") hodom hbuildC hemitE
    have hgenRowRN := gfGenRowTableRN_meets (w := w) (get_proc hP_tables "gfGenRowTableRN") hfill hfillP hgenRowStep
    have hgenRow := gfGenRowTable_meets (w := w) (get_proc hP_tables "gfGenRowTable") hgenRowRN
    -- Phase 1 procedures
    have hmarkX := gfMarkX_meets hw1 (get_proc hP_find "gfMarkX")
    have havail := gfCollectAvail_meets hw1 (get_proc hP_find "gfCollectAvail")
    have hbc := gfBuildContracted_meets hw1 (get_proc hP_find "gfBuildContracted") hfill
    have hdp_exact := Flow.flowMod_meets (w := w) hP_arr hP_stk hP_flow
    have htry := gfTryExit_meets (get_proc hP_find "gfTryExit") hbc hinc hdp_exact
    have hfind := gfFindWitness_meets hw14 (get_proc hP_find "gfFindWitness") htry
    -- Phase 2 procedures
    have hbfs1 := gfBranchBfsOne_meets (w := w) (get_proc hP_build "gfBranchBfsOne")
    have hbrId := gfBuildBrId_meets (w := w) (get_proc hP_build "gfBuildBrId") hfill
    have hforest := gfBranchForest_meets (w := w) (get_proc hP_build "gfBranchForest") hfill hbrId hbfs1
    have hjm := gfFillJoinMat_meets (w := w) (get_proc hP_build "gfFillJoinMat")
    have hcopy2 := gfCopyTwo_meets (w := w) (get_proc hP_build "gfCopyTwo") hcopy
    have hhdr := gfAssembleMatchedHdr_meets (w := w) (get_proc hP_build "gfAssembleMatchedHdr")
    have hcopyM := gfAssembleMatchedCopy_meets (w := w) (get_proc hP_build "gfAssembleMatchedCopy") hcopy2
    have hstep := gfAssembleMatchedStep_meets (w := w) (get_proc hP_build "gfAssembleMatchedStep") hhdr hcopyM
    have ham := gfAssembleMatched_meets (w := w) (get_proc hP_build "gfAssembleMatched") hfill hstep
    have hau := gfAssembleUnmatched_meets (w := w) (get_proc hP_build "gfAssembleUnmatched") hcopy
    have hassm := gfAssembleClique_meets (w := w) (get_proc hP_build "gfAssembleClique") ham hau hjm
    -- Phase 3 & driver procedures (quantified over all `(k, δ)`)
    have hrunFind : ∀ k δ, Meets w prog (idx "gfRunFind")
        ((gfRunFindSpec w k δ).withCost fun x _ => gfRunFindCost k δ x.1.n x.1.m) := fun k δ =>
      gfRunFind_meets (k := k) (δ := δ) (get_proc hP_algo "gfRunFind") hgenSub hfill hmarkX havail hfind
    have hprepP2 : ∀ k δ, Meets w prog (idx "gfPrepPhase2")
        ((gfPrepPhase2Spec w k δ).withCost fun x _ => gfPrepPhase2Cost k δ x.1.n x.1.m) := fun k δ =>
      gfPrepPhase2_meets (k := k) (δ := δ) (get_proc hP_algo "gfPrepPhase2") hgenRow hinc
    have hrunBE : ∀ k δ, Meets w prog (idx "gfRunBuildEmit")
        ((gfRunBuildEmitSpec w k δ).withCost fun x _ => gfRunBuildEmitCost k δ x.1.n x.1.m x.2.2.1) := fun k δ =>
      have heV := gfEmitRowVerts_meets (w := w) (k := k) (δ := δ) (get_proc hP_algo "gfEmitRowVerts") hcopy
      have heT := gfEmitRowTrees_meets (w := w) (k := k) (δ := δ) (get_proc hP_algo "gfEmitRowTrees") hcopy
      have heJ := gfEmitRowJEdges_meets (w := w) (k := k) (δ := δ) (get_proc hP_algo "gfEmitRowJEdges")
      have heOne := gfEmitOneRow_meets (w := w) (k := k) (δ := δ) (get_proc hP_algo "gfEmitOneRow") heV heT heJ
      have heAll := gfEmitAllRows_meets (w := w) (k := k) (δ := δ) (get_proc hP_algo "gfEmitAllRows") heOne
      have hrunB := gfRunBuild_meets (k := k) (δ := δ) (get_proc hP_algo "gfRunBuild") hforest hassm
      have hrunE := gfRunEmit_meets (k := k) (δ := δ) (get_proc hP_algo "gfRunEmit") heAll
      gfRunBuildEmit_meets (k := k) (δ := δ) (get_proc hP_algo "gfRunBuildEmit") hrunB hrunE
    exact gfEntry_meets hEntry hrunFind hprepP2 hrunBE
  · sep_enter inp with _ _ _ _ _ _ _ _ _ _ _ _ hhpFit
    have hbud : 5000 ≤ genericFolioBudConst inp.k inp.δ * (inp.G.size + 1) := by
      have h1 : 5000 ≤ genericFolioBudConst inp.k inp.δ := (genericFolioBudConst_bounds inp.k inp.δ).1
      exact le_trans h1 (Nat.le_mul_of_pos_right _ (by wr_omega))
    wr_omega

end

end MinorDecomp
