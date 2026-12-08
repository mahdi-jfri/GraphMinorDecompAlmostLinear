module

public import MinorDecomp.Folio.RocTableOpsLiftPhase1
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Phase 2 Wrapper for `liftBagStep` (`RocTableOpsLiftPhase2`)

Implements and verifies `rocLiftBagPhase2WrapProg` (Lemma 14.2): unpacks the
Phase 1 scratch assertion `rocPhase1ScratchAssn`, writes the child-task count into `tasksHdr`,
invokes `rocEmitAllChildTasksProg`, and collapses the entire Phase 1 scratch region back into
a single `Assn.block scrBase (rocPhase1ScrSize jN jM deg)`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 2b: `rocLiftBagPhase2WrapProg` (Phase 2 Wrapper & Scratch Collapse) -/

wram_def rocLiftBagPhase2WrapProg (emitAllP : ℕ)
    (eMax, rN, numBr, deg, jN, jM, scOffPtr, scValPtr, basePtr, chGPtrArr,
     brIdsData, jnIdsData, scrBase, p2Scr, trLocPtr, jnLocPtr, tasksHdr) {
  eLocUPtr := scrBase + jN + jM
  eLocVPtr := eLocUPtr + jM
  gBrOfPtr := eLocVPtr + jM
  usedListPtr := gBrOfPtr + jN + deg
  trOffPtr := usedListPtr + deg + jM + jM + jM + jM
  trValPtr := trOffPtr + deg + 1
  jnOffPtr := trValPtr + jM
  jnValPtr := jnOffPtr + deg + 1
  usedCntCell := jnValPtr + jM
  usedCnt := mem[usedCntCell]
  wJnPtr := mem[usedCntCell + 1]
  mem[tasksHdr] := usedCnt
  outEnd := emitAllP(usedCnt, usedListPtr, eMax, rN, numBr,
    scOffPtr, scValPtr, basePtr, chGPtrArr,
    trOffPtr, trValPtr, jnOffPtr, jnValPtr,
    gBrOfPtr, wJnPtr, eLocUPtr, eLocVPtr, brIdsData, jnIdsData,
    p2Scr, trLocPtr, jnLocPtr, tasksHdr + 1)
  return outEnd
}

structure RocLiftBagPhase2WrapInput where
  G : Graph
  d' : ℕ
  eMax : ℕ
  V : BagAssemblyView G d' eMax
  req : LiftReq
  numBr : ℕ
  numJn : ℕ
  W_J : RowWitness
  gBrOf : List ℕ
  usedList : List ℕ
  trFn : ℕ → List ℕ
  jnFn : ℕ → List ℕ
  ctxV : List (ℕ × ℕ)
  ctxE : List (ℕ × ℕ)
  ctxJ : List (ℕ × ℕ)
  scOffPtr : ℕ
  scValPtr : ℕ
  basePtr : ℕ
  chGPtrArr : ℕ
  chGPtrs : List ℕ
  brIdsData : ℕ
  jnIdsData : ℕ
  wJBuf : ℕ
  scrBase : ℕ
  p2Scr : ℕ
  trLocPtr : ℕ
  jnLocPtr : ℕ
  tasksHdr : ℕ
  tasksRemCap : ℕ

def rocLiftBagPhase2WrapCost (eMax usedLen trSum jnSum : ℕ) : ℕ :=
  rocEmitAllChildTasksCost eMax usedLen trSum jnSum + 150

def rocLiftBagPhase2WrapSpec (w : ℕ) : Spec RocLiftBagPhase2WrapInput where
  pre := fun x args =>
    let V := x.V
    let deg := V.chSeps.length
    let jN := V.J.n
    let jM := V.J.m
    let scF : ℕ → List ℕ := fun i => (V.chSeps.getD i []).map V.B.idxOf
    let wJnPtr := x.wJBuf + (encLists x.W_J.branches).length + (encLists x.W_J.branchTrees).length
    ⌜args = [x.eMax, x.req.row.graph.n, x.numBr, deg, jN, jM,
        x.scOffPtr, x.scValPtr, x.basePtr, x.chGPtrArr,
        x.brIdsData, x.jnIdsData, x.scrBase, x.p2Scr, x.trLocPtr, x.jnLocPtr, x.tasksHdr] ∧
      x.chGPtrs.length = V.chGraphs.length ∧
      x.req.row.IsValid V.S.length ∧
      x.req.brIds.length = x.req.row.graph.n ∧
      x.req.jnIds.length = x.req.row.graph.m ∧
      x.W_J.IsValid V.J (V.S.map V.B.idxOf) x.req.row ∧
      RocBagScannedData V x.req x.numBr x.numJn x.W_J x.gBrOf x.usedList x.trFn x.jnFn x.ctxV x.ctxE x.ctxJ ∧
      x.usedList.length ≤ deg ∧
      start x.trFn deg ≤ jM ∧
      start x.jnFn deg ≤ jM ∧
      1 + x.usedList.length * rocOneTaskCap x.eMax ≤ x.tasksRemCap ∧
      x.scOffPtr + (deg + 1) < 2 ^ w ∧
      x.scValPtr + start scF deg < 2 ^ w ∧
      x.basePtr + V.chBases.length < 2 ^ w ∧
      x.chGPtrArr + x.chGPtrs.length < 2 ^ w ∧
      (∀ j < V.chGraphs.length, x.chGPtrs.getD j 0 + (V.chGraphs.getD j ⟨0, []⟩).encode.length < 2 ^ w) ∧
      x.brIdsData + x.req.brIds.length < 2 ^ w ∧
      x.jnIdsData + x.req.jnIds.length < 2 ^ w ∧
      x.wJBuf + x.W_J.encode.length < 2 ^ w ∧
      x.scrBase + rocPhase1ScrSize jN jM deg < 2 ^ w ∧
      x.p2Scr + rocPhase2ScrSize x.eMax < 2 ^ w ∧
      x.trLocPtr + 2 * jM < 2 ^ w ∧
      x.jnLocPtr + 2 * jM < 2 ^ w ∧
      x.tasksHdr + x.tasksRemCap < 2 ^ w ∧
      x.eMax * x.eMax + 4 < 2 ^ w ∧ x.req.row.graph.n + 2 < 2 ^ w ∧
      jN + 2 < 2 ^ w ∧ 2 * jM + 4 < 2 ^ w ∧
      2 * (x.eMax * x.eMax) + 4 < 2 ^ w ∧ 2 * x.eMax + 4 < 2 ^ w ∧
      deg + 2 < 2 ^ w ∧ x.numBr < 2 ^ w⌝ *
    Assn.adj x.scOffPtr x.scValPtr deg scF *
    Assn.list x.basePtr V.chBases *
    Assn.list x.chGPtrArr x.chGPtrs *
    ((List.range V.chGraphs.length).map fun j =>
      Assn.list (x.chGPtrs.getD j 0) (V.chGraphs.getD j ⟨0, []⟩).encode).prod *
    Assn.list x.brIdsData x.req.brIds *
    Assn.list x.jnIdsData x.req.jnIds *
    Assn.list x.wJBuf x.W_J.encode *
    rocPhase1ScratchAssn V x.scrBase x.gBrOf x.usedList x.trFn x.jnFn wJnPtr *
    Assn.block x.p2Scr (rocPhase2ScrSize x.eMax) *
    Assn.block x.trLocPtr (2 * jM) *
    Assn.block x.jnLocPtr (2 * jM) *
    Assn.block x.tasksHdr x.tasksRemCap
  post := fun x args outEnd => ⨆ (tasks : List (ℕ × LiftReq)),
    let V := x.V
    let deg := V.chSeps.length
    let jN := V.J.n
    let jM := V.J.m
    let scF : ℕ → List ℕ := fun i => (V.chSeps.getD i []).map V.B.idxOf
    let encTasks := tasks.flatMap fun p => p.1 :: p.2.encode
    ⌜args = [x.eMax, x.req.row.graph.n, x.numBr, deg, jN, jM,
        x.scOffPtr, x.scValPtr, x.basePtr, x.chGPtrArr,
        x.brIdsData, x.jnIdsData, x.scrBase, x.p2Scr, x.trLocPtr, x.jnLocPtr, x.tasksHdr] ∧
      1 + encTasks.length ≤ x.tasksRemCap ∧
      outEnd = x.tasksHdr + 1 + encTasks.length ∧
      tasks.map Prod.fst = x.usedList ∧
      ∀ p ∈ tasks, Nonempty (RocBagChildTaskSpec V x.req x.numBr x.numJn x.W_J x.gBrOf x.trFn x.jnFn p.1 p.2)⌝ *
    Assn.adj x.scOffPtr x.scValPtr deg scF *
    Assn.list x.basePtr V.chBases *
    Assn.list x.chGPtrArr x.chGPtrs *
    ((List.range V.chGraphs.length).map fun j =>
      Assn.list (x.chGPtrs.getD j 0) (V.chGraphs.getD j ⟨0, []⟩).encode).prod *
    Assn.list x.brIdsData x.req.brIds *
    Assn.list x.jnIdsData x.req.jnIds *
    Assn.list x.wJBuf x.W_J.encode *
    Assn.block x.scrBase (rocPhase1ScrSize jN jM deg) *
    Assn.block x.p2Scr (rocPhase2ScrSize x.eMax) *
    Assn.block x.trLocPtr (2 * jM) *
    Assn.block x.jnLocPtr (2 * jM) *
    (x.tasksHdr ↦ tasks.length) *
    Assn.list (x.tasksHdr + 1) encTasks *
    Assn.block (x.tasksHdr + 1 + encTasks.length) (x.tasksRemCap - (1 + encTasks.length))

set_option maxHeartbeats 1600000 in
theorem rocLiftBagPhase2Wrap_meets {w : ℕ} {prog : Program} {f emitAllP : ℕ}
    (hp : prog.procs[f]? = some (rocLiftBagPhase2WrapProg emitAllP))
    (hemit : Meets w prog emitAllP ((rocEmitAllChildTasksSpec w).withCost fun x _ =>
      rocEmitAllChildTasksCost x.eMax x.usedList.length
        (start x.trFn x.V.chSeps.length) (start x.jnFn x.V.chSeps.length))) :
    Meets w prog f ((rocLiftBagPhase2WrapSpec w).withCost fun x _ =>
      rocLiftBagPhase2WrapCost x.eMax x.usedList.length
        (start x.trFn x.V.chSeps.length) (start x.jnFn x.V.chSeps.length)) := by
  sep_enter x with hchPtrLen hR hbrLen hjnLen hWJ hScan hused_le hstTr_le hstJn_le hremCap
    hscOffW hscValW hbaseW hchAW hchGW hbiW hjiW hwjW hscrW hp2W htrLocW hjnLocW hthW
    heMaxSqW hrNW hjNW h2jMW h2eMaxSqW h2eMaxW hdegW hnbW
  wr_set V := x.V
  wr_set deg := V.chSeps.length
  wr_set jN := V.J.n
  wr_set jM := V.J.m
  have hdeg_eq : V.chSeps.length = deg := rfl
  have hjN_eq : V.J.n = jN := rfl
  have hjM_eq : V.J.m = jM := rfl
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hscrW' : x.scrBase + (2 * jN + 9 * jM + 4 * deg + 5) < 2 ^ w := hscrW
  have hp1_unp : rocPhase1ScratchAssn V x.scrBase x.gBrOf x.usedList x.trFn x.jnFn
      (x.wJBuf + (encLists x.W_J.branches).length + (encLists x.W_J.branchTrees).length) =
      Assn.block x.scrBase (jN + jM) *
      Assn.list (x.scrBase + jN + jM) (rocBagELocUList V) *
      Assn.list (x.scrBase + jN + 2 * jM) (rocBagELocVList V) *
      Assn.list (x.scrBase + jN + 3 * jM) x.gBrOf *
      Assn.block (x.scrBase + 2 * jN + 3 * jM) deg *
      Assn.list (x.scrBase + 2 * jN + 3 * jM + deg) x.usedList *
      Assn.block (x.scrBase + 2 * jN + 3 * jM + deg + x.usedList.length) (deg - x.usedList.length + 4 * jM) *
      Assn.adj (x.scrBase + 2 * jN + 7 * jM + 2 * deg) (x.scrBase + 2 * jN + 7 * jM + 3 * deg + 1) deg x.trFn *
      Assn.block (x.scrBase + 2 * jN + 7 * jM + 3 * deg + 1 + start x.trFn deg) (jM - start x.trFn deg) *
      Assn.adj (x.scrBase + 2 * jN + 8 * jM + 3 * deg + 1) (x.scrBase + 2 * jN + 8 * jM + 4 * deg + 2) deg x.jnFn *
      Assn.block (x.scrBase + 2 * jN + 8 * jM + 4 * deg + 2 + start x.jnFn deg) (jM - start x.jnFn deg) *
      (x.scrBase + 2 * jN + 9 * jM + 4 * deg + 2 ↦ x.usedList.length) *
      (x.scrBase + 2 * jN + 9 * jM + 4 * deg + 3 ↦
        x.wJBuf + (encLists x.W_J.branches).length + (encLists x.W_J.branchTrees).length) *
      Assn.block (x.scrBase + 2 * jN + 9 * jM + 4 * deg + 4) 1 := rfl
  sep_apply hp1_unp
  have hwj_sp : Assn.list x.wJBuf x.W_J.encode =
      Assn.list x.wJBuf (encLists x.W_J.branches ++ encLists x.W_J.branchTrees) *
      Assn.list (x.wJBuf + (encLists x.W_J.branches).length + (encLists x.W_J.branchTrees).length)
        (encList x.W_J.joinEdges) := by
    show Assn.list x.wJBuf ((encLists x.W_J.branches ++ encLists x.W_J.branchTrees) ++ encList x.W_J.joinEdges) = _
    rw [Assn.list_append, List.length_append, Nat.add_assoc]
  sep_apply hwj_sp
  sep_apply (show Assn.block x.tasksHdr x.tasksRemCap =
      Assn.block x.tasksHdr 1 *
      Assn.block (x.tasksHdr + 1) (x.usedList.length * rocOneTaskCap x.eMax) *
      Assn.block (x.tasksHdr + 1 + x.usedList.length * rocOneTaskCap x.eMax)
        (x.tasksRemCap - 1 - x.usedList.length * rocOneTaskCap x.eMax) by
    repeat rw [roc_block_add_eq (by wr_omega)]
    congr 1; wr_omega)
  sep_step -- eLocUPtr
  sep_step -- eLocVPtr
  sep_step -- gBrOfPtr
  sep_step -- usedListPtr
  sep_step -- trOffPtr
  sep_step -- trValPtr
  sep_step -- jnOffPtr
  sep_step -- jnValPtr
  sep_step -- usedCntCell
  have heLU_eq : eLocUPtr = x.scrBase + jN + jM := by wr_omega
  have hgBr_eq : gBrOfPtr = x.scrBase + jN + 3 * jM := by wr_omega
  have hul_eq : usedListPtr = x.scrBase + 2 * jN + 3 * jM + deg := by wr_omega
  have htrO_eq : trOffPtr = x.scrBase + 2 * jN + 7 * jM + 2 * deg := by wr_omega
  have htrV_eq : trValPtr = x.scrBase + 2 * jN + 7 * jM + 3 * deg + 1 := by wr_omega
  have hjnV_eq : jnValPtr = x.scrBase + 2 * jN + 8 * jM + 4 * deg + 2 := by wr_omega
  subst heLU_eq hgBr_eq hul_eq htrO_eq htrV_eq hjnV_eq
  sep_step -- usedCnt := mem[usedCntCell]
  have husedCnt_v : usedCnt = x.usedList.length := ‹usedCnt = _›
  subst husedCnt_v
  sep_step -- wJnPtr := mem[usedCntCell + 1]
  have hwJnP_v : wJnPtr = x.wJBuf + (encLists x.W_J.branches).length + (encLists x.W_J.branchTrees).length := ‹wJnPtr = _›
  subst hwJnP_v
  refine roc_se_unpack_block1 (a := x.tasksHdr)
    (by repeat first | exact RocHasBlock1.head _ | apply RocHasBlock1.tail) fun vT => ?_
  sep_step -- mem[tasksHdr] := usedCnt
  let emAllIn : RocEmitAllChildTasksInput :=
    { G := x.G, d' := x.d', eMax := x.eMax, V := V, req := x.req,
      numBr := x.numBr, numJn := x.numJn, W_J := x.W_J,
      gBrOf := x.gBrOf, usedList := x.usedList, trFn := x.trFn, jnFn := x.jnFn,
      ctxV := x.ctxV, ctxE := x.ctxE, ctxJ := x.ctxJ,
      usedListPtr := x.scrBase + 2 * jN + 3 * jM + deg,
      scOffPtr := x.scOffPtr, scValPtr := x.scValPtr, basePtr := x.basePtr,
      chGPtrArr := x.chGPtrArr, chGPtrs := x.chGPtrs,
      trOffPtr := x.scrBase + 2 * jN + 7 * jM + 2 * deg,
      trValPtr := x.scrBase + 2 * jN + 7 * jM + 3 * deg + 1,
      jnOffPtr := x.scrBase + 2 * jN + 8 * jM + 3 * deg + 1,
      jnValPtr := x.scrBase + 2 * jN + 8 * jM + 4 * deg + 2,
      gBrOfPtr := x.scrBase + jN + 3 * jM,
      wJnPtr := x.wJBuf + (encLists x.W_J.branches).length + (encLists x.W_J.branchTrees).length,
      eLocUPtr := x.scrBase + jN + jM, eLocVPtr := x.scrBase + jN + 2 * jM,
      brIdsData := x.brIdsData, jnIdsData := x.jnIdsData,
      p2Scr := x.p2Scr, trLocPtr := x.trLocPtr, jnLocPtr := x.jnLocPtr,
      tasksOut := x.tasksHdr + 1 }
  sep_step from emAllIn -- outEnd := emitAllP(...)
  wr_set encTasks := tasks.flatMap fun p => p.1 :: p.2.encode
  have hencTasks_le : encTasks.length ≤
      x.usedList.length * rocOneTaskCap x.eMax := by
    simpa only [encTasks, emAllIn] using
      ‹(tasks.flatMap fun p => p.1 :: p.2.encode).length ≤ emAllIn.usedList.length * rocOneTaskCap emAllIn.eMax›
  have htasks_fst : tasks.map Prod.fst = x.usedList := ‹_›
  have htasks_len : tasks.length = x.usedList.length := by rw [← List.length_map Prod.fst, htasks_fst]
  sep_apply hwj_sp.symm
  sep_apply (show (x.tasksHdr ↦ x.usedList.length) = (x.tasksHdr ↦ tasks.length) by rw [htasks_len])
  sep_apply (show Assn.block (x.tasksHdr + 1 + encTasks.length)
        (x.usedList.length * rocOneTaskCap x.eMax - encTasks.length) *
      Assn.block (x.tasksHdr + 1 + x.usedList.length * rocOneTaskCap x.eMax)
        (x.tasksRemCap - 1 - x.usedList.length * rocOneTaskCap x.eMax) =
      Assn.block (x.tasksHdr + 1 + encTasks.length) (x.tasksRemCap - (1 + encTasks.length)) by
    rw [roc_block_add_eq (by wr_omega)]; congr 1; wr_omega)
  have hp1_col :
      Assn.block x.scrBase (jN + jM) *
      Assn.list (x.scrBase + jN + jM) (rocBagELocUList V) *
      Assn.list (x.scrBase + jN + 2 * jM) (rocBagELocVList V) *
      Assn.list (x.scrBase + jN + 3 * jM) x.gBrOf *
      Assn.block (x.scrBase + 2 * jN + 3 * jM) deg *
      Assn.list (x.scrBase + 2 * jN + 3 * jM + deg) x.usedList *
      Assn.block (x.scrBase + 2 * jN + 3 * jM + deg + x.usedList.length) (deg - x.usedList.length + 4 * jM) *
      Assn.adj (x.scrBase + 2 * jN + 7 * jM + 2 * deg) (x.scrBase + 2 * jN + 7 * jM + 3 * deg + 1) deg x.trFn *
      Assn.block (x.scrBase + 2 * jN + 7 * jM + 3 * deg + 1 + start x.trFn deg) (jM - start x.trFn deg) *
      Assn.adj (x.scrBase + 2 * jN + 8 * jM + 3 * deg + 1) (x.scrBase + 2 * jN + 8 * jM + 4 * deg + 2) deg x.jnFn *
      Assn.block (x.scrBase + 2 * jN + 8 * jM + 4 * deg + 2 + start x.jnFn deg) (jM - start x.jnFn deg) *
      (x.scrBase + 2 * jN + 9 * jM + 4 * deg + 2 ↦ x.usedList.length) *
      (x.scrBase + 2 * jN + 9 * jM + 4 * deg + 2 + 1 ↦
        x.wJBuf + (encLists x.W_J.branches).length + (encLists x.W_J.branchTrees).length) *
      Assn.block (x.scrBase + 2 * jN + 9 * jM + 4 * deg + 4) 1 ≤
      Assn.block x.scrBase (rocPhase1ScrSize jN jM deg) := by
    have htr_adj := roc_adj_le_block (x.scrBase + 2 * jN + 7 * jM + 2 * deg) deg x.trFn
    have hjn_adj := roc_adj_le_block (x.scrBase + 2 * jN + 8 * jM + 3 * deg + 1) deg x.jnFn
    rw [show x.scrBase + 2 * jN + 7 * jM + 2 * deg + deg + 1 = x.scrBase + 2 * jN + 7 * jM + 3 * deg + 1 by wr_omega] at htr_adj
    rw [show x.scrBase + 2 * jN + 8 * jM + 3 * deg + 1 + deg + 1 = x.scrBase + 2 * jN + 8 * jM + 4 * deg + 2 by wr_omega] at hjn_adj
    calc _ ≤
        Assn.block x.scrBase (jN + jM) *
        Assn.block (x.scrBase + jN + jM) jM *
        Assn.block (x.scrBase + jN + 2 * jM) jM *
        Assn.block (x.scrBase + jN + 3 * jM) jN *
        Assn.block (x.scrBase + 2 * jN + 3 * jM) deg *
        Assn.block (x.scrBase + 2 * jN + 3 * jM + deg) x.usedList.length *
        Assn.block (x.scrBase + 2 * jN + 3 * jM + deg + x.usedList.length) (deg - x.usedList.length + 4 * jM) *
        Assn.block (x.scrBase + 2 * jN + 7 * jM + 2 * deg) (deg + 1 + start x.trFn deg) *
        Assn.block (x.scrBase + 2 * jN + 7 * jM + 3 * deg + 1 + start x.trFn deg) (jM - start x.trFn deg) *
        Assn.block (x.scrBase + 2 * jN + 8 * jM + 3 * deg + 1) (deg + 1 + start x.jnFn deg) *
        Assn.block (x.scrBase + 2 * jN + 8 * jM + 4 * deg + 2 + start x.jnFn deg) (jM - start x.jnFn deg) *
        Assn.block (x.scrBase + 2 * jN + 9 * jM + 4 * deg + 2) 1 *
        Assn.block (x.scrBase + 2 * jN + 9 * jM + 4 * deg + 2 + 1) 1 *
        Assn.block (x.scrBase + 2 * jN + 9 * jM + 4 * deg + 4) 1 := by
          repeat apply Assn.mul_le_mul_of_le
          · exact le_rfl
          · exact Assn.list_le_block (rocBagELocUList_length V)
          · exact Assn.list_le_block (rocBagELocVList_length V)
          · exact Assn.list_le_block hScan.gBrOf_len
          · exact le_rfl
          · exact Assn.list_le_block rfl
          · exact le_rfl
          · exact htr_adj
          · exact le_rfl
          · exact hjn_adj
          · exact le_rfl
          · exact roc_pts_le_block _ _
          · exact roc_pts_le_block _ _
          · exact le_rfl
      _ = Assn.block x.scrBase (rocPhase1ScrSize jN jM deg) := by
          unfold rocPhase1ScrSize
          repeat rw [roc_block_add_eq (by wr_omega)]
          congr 1; wr_omega
  sep_apply hp1_col
  sep_step -- return outEnd
  all_goals
    try dsimp only [emAllIn]
    try dsimp only [encTasks]
    try rw [hdeg_eq]
    try rw [hjN_eq]
    try rw [hjM_eq]
    try wr_omega
    try exact hR
    try exact hWJ
    try exact hScan
    try exact ‹∀ p ∈ tasks, _›
    try (have := rowWitness_encode_len_split x.W_J; wr_omega)
    try (have : (tasks.flatMap fun p => p.1 :: p.2.encode).length ≤
          x.usedList.length * rocOneTaskCap x.eMax := hencTasks_le; wr_omega)
    try (unfold rocLiftBagPhase2WrapCost; push_cast; wr_omega)


end MinorDecomp
