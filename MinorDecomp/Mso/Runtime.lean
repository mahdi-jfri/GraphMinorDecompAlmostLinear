module

public import MinorDecomp.Mso.RuntimeEntry
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastNames
import MinorDecomp.Wram.FastArithHook

/-!
# Runtime-parameterized `BagQuery` module (`bagQueryRuntimeMod`, `bagQueryContract_holds`)

This file proves `BagQueryContract` (`MinorDecomp/Mso/Contract.lean`), assembling a single
deterministic, parameter-free Word-RAM module `bagQueryRuntimeMod : Module String` that works for
every treewidth bound `k : ℕ` and every MSO₂ query `φ : Formula lv le 0 0 nV nE` passed encoded in
memory as `φ.encode` (Section 2, "Module contracts"; Section 11 of M. Hajiaghayi and M. JafariRaviz,
*Graph Minor Decomposition in Almost-Linear Time* (version of November 27, 2026)).

At run time, `"bagQueryRuntime"` compiles `φ.encode` into an RPN stream (`formulaToRpn`), evaluates
the RPN stream into exact bottom-up tree-automaton transition and acceptance tables (`evalRpnWram`),
encodes `(L, D)` as a binary tree (`buildTree`), and runs dynamic programming, witness recovery,
and witness decoding (`bagQueryExecAuto`), while `"bagQueryFits"` tests the elementary-tower
threshold `bagQueryTheta (k, code) ≤ N`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp.Mso

/-! ## Single parameter-free module `bagQueryRuntimeMod` and `BagQueryContract` -/

/-- The complete parameter-free deterministic Word-RAM module implementing `BagQueryContract`,
exporting both `"bagQueryRuntime"` and `"bagQueryFits"`. -/
def bagQueryRuntimeMod : Module String :=
  ⟨bagQueryStdMod.procs ++
    bagQueryRootMod.procs ++
    bagQueryColorMod.procs ++
    bagQueryBuildMod.procs ++
    bagQueryAutoExecMod.procs ++
    bagQueryFitsMod.procs ++
    rpnCompileMod.procs ++
    dtaCompileMod.procs ++
    [("bagQueryCompileDta", fun idx =>
       bagQueryCompileDta (idx "pow3Proc") (idx "formulaToRpn") (idx "evalRpnWram")),
     ("bagQueryExecCompiled", fun idx =>
       bagQueryExecCompiled (idx "bagQueryExecAuto")),
     ("bagQueryRuntime", fun idx =>
       bagQueryRuntime (idx "pow3Proc") (idx "bagQueryCompileDta")
         (idx "buildTree") (idx "bagQueryExecCompiled"))]⟩

theorem bagQueryRuntimeMod_noRand : bagQueryRuntimeMod.NoRand := by
  have hBase : (⟨bagQueryStdMod.procs ++ bagQueryRootMod.procs ++ bagQueryColorMod.procs ++
      bagQueryBuildMod.procs ++ bagQueryAutoExecMod.procs⟩ : Module String).NoRand := by
    unfold bagQueryStdMod bagQueryRootMod bagQueryColorMod bagQueryBuildMod bagQueryAutoExecMod
    wram_no_rand
  have hNew : (⟨[("bagQueryCompileDta", fun idx =>
        bagQueryCompileDta (idx "pow3Proc") (idx "formulaToRpn") (idx "evalRpnWram")),
      ("bagQueryExecCompiled", fun idx =>
        bagQueryExecCompiled (idx "bagQueryExecAuto")),
      ("bagQueryRuntime", fun idx =>
        bagQueryRuntime (idx "pow3Proc") (idx "bagQueryCompileDta")
          (idx "buildTree") (idx "bagQueryExecCompiled"))]⟩ : Module String).NoRand := by
    wram_no_rand
  intro e he idx
  simp only [bagQueryRuntimeMod, List.mem_append] at he
  rcases he with (((((((h | h) | h) | h) | h) | h) | h) | h) | h
  · exact hBase e (by simp [h]) idx
  · exact hBase e (by simp [h]) idx
  · exact hBase e (by simp [h]) idx
  · exact hBase e (by simp [h]) idx
  · exact hBase e (by simp [h]) idx
  · exact bagQueryFitsMod_noRand e h idx
  · exact rpnCompileMod_noRand e h idx
  · exact dtaCompileMod_noRand e h idx
  · exact hNew e h idx

theorem bagQueryRuntimeMod_nodup : bagQueryRuntimeMod.names.Nodup := by
  fast_names_nodup

private theorem bagQueryPipeline_placed_meets {w lv le nV nE : ℕ}
    (φ : Formula lv le 0 0 nV nE) (hw : 4 < 2 ^ w)
    {p : Program} {idx : String → ℕ}
    (hP : bagQueryRuntimeMod.Placed p idx) :
    (∀ k : ℕ, Meets w p (idx "buildTree")
      ((buildTreeSpec w lv le k).withCost fun x _ => buildTreeCost k x.1 x.2)) ∧
    (∀ k : ℕ, Meets w p (idx "bagQueryExecAuto")
      ((bagQueryExecAutoSpec w φ k).withCost fun x _ =>
        bagQueryExecAutoCost φ k x.nT x.L.graph.n x.L.graph.m)) := by
  have hw2 : 2 < 2 ^ w := by wr_omega
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hStd : bagQueryStdMod.Placed p idx :=
    placed_sub hP fun q hq => by simp [bagQueryRuntimeMod, hq]
  have hRoot : bagQueryRootMod.Placed p idx :=
    placed_sub hP fun q hq => by simp [bagQueryRuntimeMod, hq]
  have hCol : bagQueryColorMod.Placed p idx :=
    placed_sub hP fun q hq => by simp [bagQueryRuntimeMod, hq]
  have hBld : bagQueryBuildMod.Placed p idx :=
    placed_sub hP fun q hq => by simp [bagQueryRuntimeMod, hq]
  have hExec : bagQueryAutoExecMod.Placed p idx :=
    placed_sub hP fun q hq => by simp [bagQueryRuntimeMod, hq]
  have hPre := prefixSums_meets (w := w)
    (hStd.get (n := "prefixSums") (b := fun _ => prefixSums) (by first | mem_step | simp [bagQueryStdMod]))
  have hAdjCnt := adjCount_meets hw1
    (hStd.get (n := "adjCount") (b := fun _ => adjCount) (by first | mem_step | simp [bagQueryStdMod]))
  have hAdjFill := adjFill_meets hw1
    (hStd.get (n := "adjFill") (b := fun _ => adjFill) (by first | mem_step | simp [bagQueryStdMod]))
  have hAdjBld := adjBuild_meets
    (hStd.get (n := "adjBuild")
      (b := fun idx => adjBuild (idx "adjCount") (idx "prefixSums") (idx "adjFill"))
      (by first | mem_step | simp [bagQueryStdMod]))
    hAdjCnt hPre hAdjFill
  have hBfsScan := bfsScan_meets (w := w)
    (hStd.get (n := "bfsScan") (b := fun _ => bfsScan) (by first | mem_step | simp [bagQueryStdMod]))
  have hBfs := bfs_meets (w := w)
    (hStd.get (n := "bfs") (b := fun idx => bfs (idx "bfsScan")) (by first | mem_step | simp [bagQueryStdMod]))
    hBfsScan
  have hDbl := doubleEdges_meets hw
    (hRoot.get (n := "doubleEdges") (b := fun _ => doubleEdges) (by first | mem_step | simp [bagQueryRootMod]))
  have hPar := computeParents_meets hw2
    (hRoot.get (n := "computeParents") (b := fun _ => computeParents) (by first | mem_step | simp [bagQueryRootMod]))
  have hPairs := makeDepthPairs_meets hw2
    (hRoot.get (n := "makeDepthPairs") (b := fun _ => makeDepthPairs) (by first | mem_step | simp [bagQueryRootMod]))
  have hRootT := rootTree_meets hw
    (hRoot.get (n := "rootTree")
      (b := fun idx => rootTree (idx "doubleEdges") (idx "adjBuild") (idx "bfs")
        (idx "computeParents") (idx "makeDepthPairs"))
      (by first | mem_step | simp [bagQueryRootMod]))
    hDbl hAdjBld hBfs hPar hPairs
  have hFill := fillConst_meets hw2
    (hCol.get (n := "fillConst") (b := fun _ => fillConst) (by first | mem_step | simp [bagQueryColorMod]))
  have hFindFree := findFreeColor_meets hw2
    (hCol.get (n := "findFreeColor") (b := fun _ => findFreeColor) (by first | mem_step | simp [bagQueryColorMod]))
  have hPack := packBagCode_meets hw2
    (hCol.get (n := "packBagCode") (b := fun _ => packBagCode) (by first | mem_step | simp [bagQueryColorMod]))
  have hMark := markInherited_meets hw2
    (hCol.get (n := "markInherited") (b := fun _ => markInherited) (by first | mem_step | simp [bagQueryColorMod]))
  have hFix := fixSentinel_meets hw2
    (hBld.get (n := "fixSentinel") (b := fun _ => fixSentinel) (by first | mem_step | simp [bagQueryBuildMod]))
  have hEmit := emitTreeEdges_meets hw2
    (hBld.get (n := "emitTreeEdges") (b := fun _ => emitTreeEdges) (by first | mem_step | simp [bagQueryBuildMod]))
  have hOrd := orderBinaryTree_meets hw
    (hBld.get (n := "orderBinaryTree")
      (b := fun idx => orderBinaryTree (idx "emitTreeEdges") (idx "adjBuild") (idx "bfs") (idx "makeDepthPairs"))
      (by first | mem_step | simp [bagQueryBuildMod]))
    hEmit hAdjBld hBfs hPairs
  have hDec1 := decodeOneSet_meets hw2
    (hExec.get (n := "decodeOneSet") (b := fun _ => decodeOneSet) (by first | mem_step | simp [bagQueryAutoExecMod]))
  have hDec := decodeSets_meets (nV := nV) (nE := nE) hw2
    (hExec.get (n := "decodeSets") (b := fun idx => decodeSets (idx "decodeOneSet")) (by first | mem_step | simp [bagQueryAutoExecMod]))
    hDec1
  refine ⟨fun k => ?_, fun k => ?_⟩
  · have hAssign := assignBorn_meets (lv := lv) (baseVert := 3 ^ (k + 1) + 1) hw2
      (hCol.get (n := "assignBorn") (b := fun idx => assignBorn (idx "findFreeColor")) (by first | mem_step | simp [bagQueryColorMod]))
      hFindFree
    have hColor := colorAllBags_meets (lv := lv) (le := le) (k := k) hw2
      (hCol.get (n := "colorAllBags")
        (b := fun idx => colorAllBags (idx "fillConst") (idx "markInherited") (idx "assignBorn") (idx "packBagCode"))
        (by first | mem_step | simp [bagQueryColorMod]))
      hFill hMark hAssign hPack
    have hAttach := attachEdges_meets (kPlus1 := k + 1) (le := le)
      (baseEdge := 3 ^ (k + 1) + 1 + (k + 1) * lv) hw2
      (hBld.get (n := "attachEdges") (b := fun _ => attachEdges) (by first | mem_step | simp [bagQueryBuildMod]))
    have hComb := buildCombs_meets (glueCode := 3 ^ (k + 1)) hw2
      (hBld.get (n := "buildCombs") (b := fun _ => buildCombs) (by first | mem_step | simp [bagQueryBuildMod]))
    have h1A := buildTreeStage1A_meets hw
      (hBld.get (n := "buildTreeStage1A")
        (b := fun idx => buildTreeStage1A (idx "rootTree") (idx "fillConst") (idx "colorAllBags"))
        (by first | mem_step | simp [bagQueryBuildMod]))
      hRootT hFill hColor
    have h1B := buildTreeStage1B_meets hw
      (hBld.get (n := "buildTreeStage1B")
        (b := fun idx => buildTreeStage1B (idx "attachEdges") (idx "buildCombs"))
        (by first | mem_step | simp [bagQueryBuildMod]))
      hAttach hComb
    have h1 := buildTreeStage1_meets hw
      (hBld.get (n := "buildTreeStage1")
        (b := fun idx => buildTreeStage1 (idx "buildTreeStage1A") (idx "buildTreeStage1B"))
        (by first | mem_step | simp [bagQueryBuildMod]))
      h1A h1B
    exact buildTree_meets hw
      (hBld.get (n := "buildTree")
        (b := fun idx => buildTree (idx "buildTreeStage1") (idx "fixSentinel") (idx "orderBinaryTree"))
        (by first | mem_step | simp [bagQueryBuildMod]))
      h1 hFix hOrd
  · let A := queryDTA k φ
    let Q := A.numStates
    let total := 2 ^ (nV + nE) * Q * Q
    have hDpNode := dpNode_meets (total := total) (Q := Q) hw2
      (hExec.get (n := "dpNode") (b := fun _ => dpNode) (by first | mem_step | simp [bagQueryAutoExecMod]))
    have hDp := dpBottomUp_meets (A := A) hw2
      (hExec.get (n := "dpBottomUp") (b := fun idx => dpBottomUp (idx "dpNode")) (by first | mem_step | simp [bagQueryAutoExecMod]))
      hDpNode
    have hFind := findAccept_meets (Q := Q) hw2
      (hExec.get (n := "findAccept") (b := fun _ => findAccept) (by first | mem_step | simp [bagQueryAutoExecMod]))
    have hRecNode := recoverNode_meets (total := total) (Q := Q) hw2
      (hExec.get (n := "recoverNode") (b := fun _ => recoverNode) (by first | mem_step | simp [bagQueryAutoExecMod]))
    have hRec := recoverTopDown_meets (A := A) hw2
      (hExec.get (n := "recoverTopDown") (b := fun idx => recoverTopDown (idx "recoverNode")) (by first | mem_step | simp [bagQueryAutoExecMod]))
      hRecNode
    exact bagQueryExecAuto_meets φ
      (hExec.get (n := "bagQueryExecAuto")
        (b := fun idx => bagQueryExecAuto (idx "dpBottomUp") (idx "findAccept")
          (idx "recoverTopDown") (idx "decodeSets"))
        (by first | mem_step | simp [bagQueryAutoExecMod]))
      hDp hFind hRec hDec

/-- **Main theorem (`BagQueryContract`)** (Section 2, "Module contracts"; Section 11,
"Reading a witness on bounded-width graphs").

There is a single deterministic, parameter-free Word-RAM module `bagQueryRuntimeMod` whose entry
point `"bagQueryRuntime"` solves `BagQuery` for every width bound `k` and encoded MSO₂ query
`φ.encode` in linear time and scratch space `bagQueryTheta (k, φ.encode) * bagQueryInputSize L D`,
and whose threshold tester `"bagQueryFits"` checks `bagQueryTheta (k, code) ≤ N` in space
`fitsSpace2 5 k code.length N` and `AlmostLinear` time `bagQueryFitsTime`. -/
theorem bagQueryContract_holds : BagQueryContract := by
  refine ⟨bagQueryTheta, bagQueryTheta, 2, 5, 14, bagQueryFitsTime,
    computable_bagQueryTheta, computable_bagQueryTheta, almostLinear_bagQueryFitsTime,
    bagQueryFitsTime_le_fitsSpace2,
    bagQueryTheta_contract_bound,
    bagQueryRuntimeMod, "bagQueryRuntime", "bagQueryFits",
    bagQueryRuntimeMod_noRand, bagQueryRuntimeMod_nodup,
    by simp [bagQueryRuntimeMod, Module.names],
    by simp [bagQueryRuntimeMod, Module.names, bagQueryFitsMod], ?_⟩
  intro w p idx hP
  have hFitsP : bagQueryFitsMod.Placed p idx :=
    placed_sub hP fun q hq => by simp [bagQueryRuntimeMod, hq]
  have hRpnP : rpnCompileMod.Placed p idx :=
    placed_sub hP fun q hq => by simp [bagQueryRuntimeMod, hq]
  have hDtaP : dtaCompileMod.Placed p idx :=
    placed_sub hP fun q hq => by simp [bagQueryRuntimeMod, hq]
  refine ⟨fun lv le nV nE φ => ?_, bagQueryFits_placed_meets hFitsP⟩
  by_cases hw4 : 4 < 2 ^ w
  · have hRpn := rpnCompileMod_placed_meets (w := w) hRpnP
    obtain ⟨hPow3, hEval⟩ := dtaCompileMod_placed_meets (w := w) hDtaP
    have hComp := bagQueryCompileDta_meets
      (hP.get (n := "bagQueryCompileDta")
        (b := fun idx => bagQueryCompileDta (idx "pow3Proc") (idx "formulaToRpn") (idx "evalRpnWram"))
        (by first | mem_step | simp [bagQueryRuntimeMod]))
      hPow3 hRpn hEval
    obtain ⟨hBuild, hExec⟩ := bagQueryPipeline_placed_meets φ hw4 hP
    have hExecComp : ∀ k : ℕ, Meets w p (idx "bagQueryExecCompiled") (bagQueryExecCompiledSpec w φ k) :=
      fun k => bagQueryExecCompiled_meets φ k
        (hP.get (n := "bagQueryExecCompiled")
          (b := fun idx => bagQueryExecCompiled (idx "bagQueryExecAuto"))
          (by first | mem_step | simp [bagQueryRuntimeMod]))
        (hExec k)
    exact bagQueryRuntime_meets φ
      (hP.get (n := "bagQueryRuntime")
        (b := fun idx => bagQueryRuntime (idx "pow3Proc") (idx "bagQueryCompileDta")
          (idx "buildTree") (idx "bagQueryExecCompiled"))
        (by first | mem_step | simp [bagQueryRuntimeMod]))
      hPow3 hComp hBuild hExecComp
  · -- Word size `2 ^ w ≤ 4`: the precondition `hp + budget + r < 2 ^ w` is impossible since `budget > 1000000`.
    have hp_entry := hP.get (n := "bagQueryRuntime")
      (b := fun idx => bagQueryRuntime (idx "pow3Proc") (idx "bagQueryCompileDta")
        (idx "buildTree") (idx "bagQueryExecCompiled"))
      (by first | mem_step | simp [bagQueryRuntimeMod])
    sep_enter ⟨k, L, D, r⟩ with hL hD hW hphi_w he_w hvl_w hel_w hbo_w hbe_w hte_w hout_w hhp_w
    have h1m := bagQueryTheta_ge_million k φ
    have hS := bagQueryInputSize_pos L D
    have hmul : bagQueryTheta (k, φ.encode) ≤ bagQueryTheta (k, φ.encode) * bagQueryInputSize L D :=
      Nat.le_mul_of_pos_right _ hS
    exfalso; wr_omega

end MinorDecomp.Mso
