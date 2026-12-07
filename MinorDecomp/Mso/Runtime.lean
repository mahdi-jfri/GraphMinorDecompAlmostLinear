module

public import MinorDecomp.Mso.RuntimeEntry
import WordRAM.Sep.Tactic
import WordRAM.Syntax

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
  have h : bagQueryRuntimeMod.names =
      ["prefixSums", "adjCount", "adjFill", "adjBuild", "bfsScan", "bfs",
       "doubleEdges", "computeParents", "makeDepthPairs", "rootTree",
       "fillConst", "findFreeColor", "packBagCode", "markInherited", "assignBorn", "colorAllBags",
       "attachEdges", "buildCombs", "fixSentinel", "emitTreeEdges",
       "orderBinaryTree", "buildTreeStage1A", "buildTreeStage1B", "buildTreeStage1", "buildTree",
       "dpNode", "dpBottomUp", "findAccept", "recoverNode", "recoverTopDown",
       "decodeOneSet", "decodeSets", "bagQueryExecAuto",
       "cappedAdd", "cappedPow2", "readGetD", "bagQueryFits",
       "emitInstr", "emitNeg2", "emitCloseOr", "emitCloseAll",
       "emitOwnerBagHead", "emitOwnerBagTail", "emitOwnerBag",
       "emitBagAliveHead", "emitBagAliveMid", "emitBagAlive",
       "emitIncDisjHead", "emitIncDisjTail", "emitIncDisj", "emitInc",
       "parseAtom", "parseComp", "execCloseTask", "formulaBodyToRpn", "emitBigAndLab", "formulaToRpn",
       "pow2Proc", "pow3Proc", "evalPredWram", "fillPredArr",
       "dtaBotWram", "dtaSubWram", "dtaLabPredWram", "dtaIsSingletonWram",
       "childStepWram", "dtaChildRelWram",
       "dtaNegWram", "andStepWram", "dtaAndWram", "projMaskWram", "projAccWram", "dtaProjectWram",
       "allocAtomDtaWram", "evalRpnPushWram",
       "evalNegWram", "evalAndWram", "evalProjWram", "evalRpnCombWram", "evalRpnWram",
       "bagQueryCompileDta", "bagQueryExecCompiled", "bagQueryRuntime"] := rfl
  rw [h]
  exact nodup_of_check (by decide)

private theorem placed_sub {m₁ m₂ : Module String} {p : Program} {idx : String → ℕ}
    (hP : m₂.Placed p idx) (hsub : ∀ q ∈ m₁.procs, q ∈ m₂.procs) : m₁.Placed p idx :=
  fun n b hq => hP n b (hsub (n, b) hq)

private theorem rpnCompileMod_placed_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hP : rpnCompileMod.Placed p idx) :
    Meets w p (idx "formulaToRpn") (formulaToRpnSpec w) := by
  have hM : rpnMacrosMod.Placed p idx :=
    placed_sub hP fun q hq => by simp [rpnCompileMod, hq]
  have hEmit := emitInstr_meets (w := w)
    (hM.get (n := "emitInstr") (b := fun _ => emitInstr) (by simp [rpnMacrosMod]))
  have hNeg2 := emitNeg2_meets (w := w)
    (hM.get (n := "emitNeg2") (b := fun idx => emitNeg2 (idx "emitInstr")) (by simp [rpnMacrosMod]))
    hEmit
  have hCloseOr := emitCloseOr_meets (w := w)
    (hM.get (n := "emitCloseOr") (b := fun idx => emitCloseOr (idx "emitInstr")) (by simp [rpnMacrosMod]))
    hEmit
  have hCloseAll := emitCloseAll_meets (w := w)
    (hM.get (n := "emitCloseAll") (b := fun idx => emitCloseAll (idx "emitInstr")) (by simp [rpnMacrosMod]))
    hEmit
  have hOBH := emitOwnerBagHead_meets (w := w)
    (hM.get (n := "emitOwnerBagHead") (b := fun idx => emitOwnerBagHead (idx "emitInstr") (idx "emitNeg2")) (by simp [rpnMacrosMod]))
    hEmit hNeg2
  have hOBT := emitOwnerBagTail_meets (w := w)
    (hM.get (n := "emitOwnerBagTail") (b := fun idx => emitOwnerBagTail (idx "emitInstr") (idx "emitNeg2") (idx "emitCloseOr") (idx "emitCloseAll")) (by simp [rpnMacrosMod]))
    hEmit hNeg2 hCloseOr hCloseAll
  have hOB := emitOwnerBag_meets (w := w)
    (hM.get (n := "emitOwnerBag") (b := fun idx => emitOwnerBag (idx "emitOwnerBagHead") (idx "emitOwnerBagTail")) (by simp [rpnMacrosMod]))
    hOBH hOBT
  have hBAH := emitBagAliveHead_meets (w := w)
    (hM.get (n := "emitBagAliveHead") (b := fun idx => emitBagAliveHead (idx "emitInstr") (idx "emitNeg2") (idx "emitCloseOr")) (by simp [rpnMacrosMod]))
    hEmit hNeg2 hCloseOr
  have hBAM := emitBagAliveMid_meets (w := w)
    (hM.get (n := "emitBagAliveMid") (b := fun idx => emitBagAliveMid (idx "emitInstr") (idx "emitNeg2") (idx "emitCloseOr")) (by simp [rpnMacrosMod]))
    hEmit hNeg2 hCloseOr
  have hBA := emitBagAlive_meets (w := w)
    (hM.get (n := "emitBagAlive") (b := fun idx => emitBagAlive (idx "emitBagAliveHead") (idx "emitBagAliveMid") (idx "emitOwnerBagTail")) (by simp [rpnMacrosMod]))
    hBAH hBAM hOBT
  have hIDH := emitIncDisjHead_meets (w := w)
    (hM.get (n := "emitIncDisjHead") (b := fun idx => emitIncDisjHead (idx "emitInstr") (idx "emitOwnerBag") (idx "emitBagAlive")) (by simp [rpnMacrosMod]))
    hEmit hOB hBA
  have hIDT := emitIncDisjTail_meets (w := w)
    (hM.get (n := "emitIncDisjTail") (b := fun idx => emitIncDisjTail (idx "emitInstr") (idx "emitCloseOr")) (by simp [rpnMacrosMod]))
    hEmit hCloseOr
  have hID := emitIncDisj_meets (w := w)
    (hM.get (n := "emitIncDisj") (b := fun idx => emitIncDisj (idx "emitIncDisjHead") (idx "emitIncDisjTail")) (by simp [rpnMacrosMod]))
    hIDH hIDT
  have hInc := emitInc_meets (w := w)
    (hM.get (n := "emitInc") (b := fun idx => emitInc (idx "emitInstr") (idx "emitCloseOr") (idx "emitIncDisj")) (by simp [rpnMacrosMod]))
    hEmit hCloseOr hID
  have hAtom := parseAtom_meets (w := w)
    (hP.get (n := "parseAtom") (b := fun idx => parseAtom (idx "emitInstr") (idx "emitInc")) (by simp [rpnCompileMod]))
    hEmit hInc
  have hComp := parseComp_meets (w := w)
    (hP.get (n := "parseComp") (b := fun idx => parseComp (idx "emitInstr")) (by simp [rpnCompileMod]))
    hEmit
  have hClose := execCloseTask_meets (w := w)
    (hP.get (n := "execCloseTask") (b := fun idx => execCloseTask (idx "emitInstr")) (by simp [rpnCompileMod]))
    hEmit
  have hBody := formulaBodyToRpn_meets (w := w)
    (hP.get (n := "formulaBodyToRpn") (b := fun idx => formulaBodyToRpn (idx "parseAtom") (idx "parseComp") (idx "execCloseTask")) (by simp [rpnCompileMod]))
    hAtom hComp hClose
  have hBig := emitBigAndLab_meets (w := w)
    (hP.get (n := "emitBigAndLab") (b := fun idx => emitBigAndLab (idx "emitInstr")) (by simp [rpnCompileMod]))
    hEmit
  exact formulaToRpn_meets
    (hP.get (n := "formulaToRpn") (b := fun idx => formulaToRpn (idx "emitInstr") (idx "emitBigAndLab") (idx "formulaBodyToRpn")) (by simp [rpnCompileMod]))
    hEmit hBig hBody

private theorem dtaCompileMod_placed_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hP : dtaCompileMod.Placed p idx) :
    Meets w p (idx "pow3Proc") (pow3Spec w) ∧
    Meets w p (idx "evalRpnWram") (evalRpnSpec w) := by
  have hC : dtaCombMod.Placed p idx :=
    placed_sub hP fun q hq => by simp [dtaCompileMod, hq]
  have hA : dtaAtomicMod.Placed p idx :=
    placed_sub hC fun q hq => by simp [dtaCombMod, hq]
  have hPow2 := pow2Proc_meets (w := w)
    (hA.get (n := "pow2Proc") (b := fun _ => pow2Proc) (by simp [dtaAtomicMod]))
  have hPow3 := pow3Proc_meets (w := w)
    (hA.get (n := "pow3Proc") (b := fun _ => pow3Proc) (by simp [dtaAtomicMod]))
  have hEvalPred := evalPredWram_meets (w := w)
    (hA.get (n := "evalPredWram") (b := fun _ => evalPredWram) (by simp [dtaAtomicMod]))
  have hFill := fillPredArr_meets (w := w)
    (hA.get (n := "fillPredArr") (b := fun idx => fillPredArr (idx "pow3Proc") (idx "evalPredWram")) (by simp [dtaAtomicMod]))
    hPow3 hEvalPred
  have hBot := dtaBotWram_meets (w := w)
    (hA.get (n := "dtaBotWram") (b := fun _ => dtaBotWram) (by simp [dtaAtomicMod]))
  have hSub := dtaSubWram_meets (w := w)
    (hA.get (n := "dtaSubWram") (b := fun _ => dtaSubWram) (by simp [dtaAtomicMod]))
  have hLab := dtaLabPredWram_meets (w := w)
    (hA.get (n := "dtaLabPredWram") (b := fun _ => dtaLabPredWram) (by simp [dtaAtomicMod]))
  have hSing := dtaIsSingletonWram_meets (w := w)
    (hA.get (n := "dtaIsSingletonWram") (b := fun _ => dtaIsSingletonWram) (by simp [dtaAtomicMod]))
  have hChStep := childStepWram_meets (w := w)
    (hA.get (n := "childStepWram") (b := fun _ => childStepWram) (by simp [dtaAtomicMod]))
  have hChild := dtaChildRelWram_meets (w := w)
    (hA.get (n := "dtaChildRelWram") (b := fun idx => dtaChildRelWram (idx "childStepWram")) (by simp [dtaAtomicMod]))
    hChStep
  have hNeg := dtaNegWram_meets (w := w)
    (hC.get (n := "dtaNegWram") (b := fun _ => dtaNegWram) (by simp [dtaCombMod]))
  have hAndStep := andStepWram_meets (w := w)
    (hC.get (n := "andStepWram") (b := fun _ => andStepWram) (by simp [dtaCombMod]))
  have hAnd := dtaAndWram_meets (w := w)
    (hC.get (n := "dtaAndWram") (b := fun idx => dtaAndWram (idx "andStepWram")) (by simp [dtaCombMod]))
    hAndStep
  have hProjMask := projMaskWram_meets (w := w)
    (hC.get (n := "projMaskWram") (b := fun _ => projMaskWram) (by simp [dtaCombMod]))
  have hProjAcc := projAccWram_meets (w := w)
    (hC.get (n := "projAccWram") (b := fun _ => projAccWram) (by simp [dtaCombMod]))
  have hProj := dtaProjectWram_meets (w := w)
    (hC.get (n := "dtaProjectWram") (b := fun idx => dtaProjectWram (idx "projMaskWram") (idx "projAccWram")) (by simp [dtaCombMod]))
    hProjMask hProjAcc
  have hAlloc := allocAtomDtaWram_meets (w := w)
    (hP.get (n := "allocAtomDtaWram") (b := fun idx =>
      allocAtomDtaWram (idx "dtaBotWram") (idx "dtaSubWram")
        (idx "dtaIsSingletonWram") (idx "dtaChildRelWram")
        (idx "fillPredArr") (idx "dtaLabPredWram")) (by simp [dtaCompileMod]))
    hBot hSub hSing hChild hFill hLab
  have hPush := evalRpnPushWram_meets (w := w)
    (hP.get (n := "evalRpnPushWram") (b := fun idx => evalRpnPushWram (idx "pow2Proc") (idx "allocAtomDtaWram")) (by simp [dtaCompileMod]))
    hPow2 hAlloc
  have hENeg := evalNegWram_meets (w := w)
    (hP.get (n := "evalNegWram") (b := fun idx => evalNegWram (idx "dtaNegWram")) (by simp [dtaCompileMod]))
    hNeg
  have hEAnd := evalAndWram_meets (w := w)
    (hP.get (n := "evalAndWram") (b := fun idx => evalAndWram (idx "dtaAndWram")) (by simp [dtaCompileMod]))
    hAnd
  have hEProj := evalProjWram_meets (w := w)
    (hP.get (n := "evalProjWram") (b := fun idx => evalProjWram (idx "pow2Proc") (idx "dtaProjectWram")) (by simp [dtaCompileMod]))
    hPow2 hProj
  have hComb := evalRpnCombWram_meets (w := w)
    (hP.get (n := "evalRpnCombWram") (b := fun idx => evalRpnCombWram (idx "evalNegWram") (idx "evalAndWram") (idx "evalProjWram")) (by simp [dtaCompileMod]))
    hENeg hEAnd hEProj
  have hEval := evalRpnWram_meets (w := w)
    (hP.get (n := "evalRpnWram") (b := fun idx => evalRpnWram (idx "evalRpnPushWram") (idx "evalRpnCombWram")) (by simp [dtaCompileMod]))
    hPush hComb
  exact ⟨hPow3, hEval⟩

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
    (hStd.get (n := "prefixSums") (b := fun _ => prefixSums) (by simp [bagQueryStdMod]))
  have hAdjCnt := adjCount_meets hw1
    (hStd.get (n := "adjCount") (b := fun _ => adjCount) (by simp [bagQueryStdMod]))
  have hAdjFill := adjFill_meets hw1
    (hStd.get (n := "adjFill") (b := fun _ => adjFill) (by simp [bagQueryStdMod]))
  have hAdjBld := adjBuild_meets
    (hStd.get (n := "adjBuild")
      (b := fun idx => adjBuild (idx "adjCount") (idx "prefixSums") (idx "adjFill"))
      (by simp [bagQueryStdMod]))
    hAdjCnt hPre hAdjFill
  have hBfsScan := bfsScan_meets (w := w)
    (hStd.get (n := "bfsScan") (b := fun _ => bfsScan) (by simp [bagQueryStdMod]))
  have hBfs := bfs_meets (w := w)
    (hStd.get (n := "bfs") (b := fun idx => bfs (idx "bfsScan")) (by simp [bagQueryStdMod]))
    hBfsScan
  have hDbl := doubleEdges_meets hw
    (hRoot.get (n := "doubleEdges") (b := fun _ => doubleEdges) (by simp [bagQueryRootMod]))
  have hPar := computeParents_meets hw2
    (hRoot.get (n := "computeParents") (b := fun _ => computeParents) (by simp [bagQueryRootMod]))
  have hPairs := makeDepthPairs_meets hw2
    (hRoot.get (n := "makeDepthPairs") (b := fun _ => makeDepthPairs) (by simp [bagQueryRootMod]))
  have hRootT := rootTree_meets hw
    (hRoot.get (n := "rootTree")
      (b := fun idx => rootTree (idx "doubleEdges") (idx "adjBuild") (idx "bfs")
        (idx "computeParents") (idx "makeDepthPairs"))
      (by simp [bagQueryRootMod]))
    hDbl hAdjBld hBfs hPar hPairs
  have hFill := fillConst_meets hw2
    (hCol.get (n := "fillConst") (b := fun _ => fillConst) (by simp [bagQueryColorMod]))
  have hFindFree := findFreeColor_meets hw2
    (hCol.get (n := "findFreeColor") (b := fun _ => findFreeColor) (by simp [bagQueryColorMod]))
  have hPack := packBagCode_meets hw2
    (hCol.get (n := "packBagCode") (b := fun _ => packBagCode) (by simp [bagQueryColorMod]))
  have hMark := markInherited_meets hw2
    (hCol.get (n := "markInherited") (b := fun _ => markInherited) (by simp [bagQueryColorMod]))
  have hFix := fixSentinel_meets hw2
    (hBld.get (n := "fixSentinel") (b := fun _ => fixSentinel) (by simp [bagQueryBuildMod]))
  have hEmit := emitTreeEdges_meets hw2
    (hBld.get (n := "emitTreeEdges") (b := fun _ => emitTreeEdges) (by simp [bagQueryBuildMod]))
  have hOrd := orderBinaryTree_meets hw
    (hBld.get (n := "orderBinaryTree")
      (b := fun idx => orderBinaryTree (idx "emitTreeEdges") (idx "adjBuild") (idx "bfs") (idx "makeDepthPairs"))
      (by simp [bagQueryBuildMod]))
    hEmit hAdjBld hBfs hPairs
  have hDec1 := decodeOneSet_meets hw2
    (hExec.get (n := "decodeOneSet") (b := fun _ => decodeOneSet) (by simp [bagQueryAutoExecMod]))
  have hDec := decodeSets_meets (nV := nV) (nE := nE) hw2
    (hExec.get (n := "decodeSets") (b := fun idx => decodeSets (idx "decodeOneSet")) (by simp [bagQueryAutoExecMod]))
    hDec1
  refine ⟨fun k => ?_, fun k => ?_⟩
  · have hAssign := assignBorn_meets (lv := lv) (baseVert := 3 ^ (k + 1) + 1) hw2
      (hCol.get (n := "assignBorn") (b := fun idx => assignBorn (idx "findFreeColor")) (by simp [bagQueryColorMod]))
      hFindFree
    have hColor := colorAllBags_meets (lv := lv) (le := le) (k := k) hw2
      (hCol.get (n := "colorAllBags")
        (b := fun idx => colorAllBags (idx "fillConst") (idx "markInherited") (idx "assignBorn") (idx "packBagCode"))
        (by simp [bagQueryColorMod]))
      hFill hMark hAssign hPack
    have hAttach := attachEdges_meets (kPlus1 := k + 1) (le := le)
      (baseEdge := 3 ^ (k + 1) + 1 + (k + 1) * lv) hw2
      (hBld.get (n := "attachEdges") (b := fun _ => attachEdges) (by simp [bagQueryBuildMod]))
    have hComb := buildCombs_meets (glueCode := 3 ^ (k + 1)) hw2
      (hBld.get (n := "buildCombs") (b := fun _ => buildCombs) (by simp [bagQueryBuildMod]))
    have h1A := buildTreeStage1A_meets hw
      (hBld.get (n := "buildTreeStage1A")
        (b := fun idx => buildTreeStage1A (idx "rootTree") (idx "fillConst") (idx "colorAllBags"))
        (by simp [bagQueryBuildMod]))
      hRootT hFill hColor
    have h1B := buildTreeStage1B_meets hw
      (hBld.get (n := "buildTreeStage1B")
        (b := fun idx => buildTreeStage1B (idx "attachEdges") (idx "buildCombs"))
        (by simp [bagQueryBuildMod]))
      hAttach hComb
    have h1 := buildTreeStage1_meets hw
      (hBld.get (n := "buildTreeStage1")
        (b := fun idx => buildTreeStage1 (idx "buildTreeStage1A") (idx "buildTreeStage1B"))
        (by simp [bagQueryBuildMod]))
      h1A h1B
    exact buildTree_meets hw
      (hBld.get (n := "buildTree")
        (b := fun idx => buildTree (idx "buildTreeStage1") (idx "fixSentinel") (idx "orderBinaryTree"))
        (by simp [bagQueryBuildMod]))
      h1 hFix hOrd
  · let A := queryDTA k φ
    let Q := A.numStates
    let total := 2 ^ (nV + nE) * Q * Q
    have hDpNode := dpNode_meets (total := total) (Q := Q) hw2
      (hExec.get (n := "dpNode") (b := fun _ => dpNode) (by simp [bagQueryAutoExecMod]))
    have hDp := dpBottomUp_meets (A := A) hw2
      (hExec.get (n := "dpBottomUp") (b := fun idx => dpBottomUp (idx "dpNode")) (by simp [bagQueryAutoExecMod]))
      hDpNode
    have hFind := findAccept_meets (Q := Q) hw2
      (hExec.get (n := "findAccept") (b := fun _ => findAccept) (by simp [bagQueryAutoExecMod]))
    have hRecNode := recoverNode_meets (total := total) (Q := Q) hw2
      (hExec.get (n := "recoverNode") (b := fun _ => recoverNode) (by simp [bagQueryAutoExecMod]))
    have hRec := recoverTopDown_meets (A := A) hw2
      (hExec.get (n := "recoverTopDown") (b := fun idx => recoverTopDown (idx "recoverNode")) (by simp [bagQueryAutoExecMod]))
      hRecNode
    exact bagQueryExecAuto_meets φ
      (hExec.get (n := "bagQueryExecAuto")
        (b := fun idx => bagQueryExecAuto (idx "dpBottomUp") (idx "findAccept")
          (idx "recoverTopDown") (idx "decodeSets"))
        (by simp [bagQueryAutoExecMod]))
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
        (by simp [bagQueryRuntimeMod]))
      hPow3 hRpn hEval
    obtain ⟨hBuild, hExec⟩ := bagQueryPipeline_placed_meets φ hw4 hP
    have hExecComp : ∀ k : ℕ, Meets w p (idx "bagQueryExecCompiled") (bagQueryExecCompiledSpec w φ k) :=
      fun k => bagQueryExecCompiled_meets φ k
        (hP.get (n := "bagQueryExecCompiled")
          (b := fun idx => bagQueryExecCompiled (idx "bagQueryExecAuto"))
          (by simp [bagQueryRuntimeMod]))
        (hExec k)
    exact bagQueryRuntime_meets φ
      (hP.get (n := "bagQueryRuntime")
        (b := fun idx => bagQueryRuntime (idx "pow3Proc") (idx "bagQueryCompileDta")
          (idx "buildTree") (idx "bagQueryExecCompiled"))
        (by simp [bagQueryRuntimeMod]))
      hPow3 hComp hBuild hExecComp
  · -- Word size `2 ^ w ≤ 4`: the precondition `hp + budget + r < 2 ^ w` is impossible since `budget > 1000000`.
    have hp_entry := hP.get (n := "bagQueryRuntime")
      (b := fun idx => bagQueryRuntime (idx "pow3Proc") (idx "bagQueryCompileDta")
        (idx "buildTree") (idx "bagQueryExecCompiled"))
      (by simp [bagQueryRuntimeMod])
    sep_enter ⟨k, L, D, r⟩ with hL hD hW hphi_w he_w hvl_w hel_w hbo_w hbe_w hte_w hout_w hhp_w
    have h1m := bagQueryTheta_ge_million k φ
    have hS := bagQueryInputSize_pos L D
    have hmul : bagQueryTheta (k, φ.encode) ≤ bagQueryTheta (k, φ.encode) * bagQueryInputSize L D :=
      Nat.le_mul_of_pos_right _ hS
    exfalso; wr_omega

end MinorDecomp.Mso
