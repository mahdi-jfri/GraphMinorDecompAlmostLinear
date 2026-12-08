module

public import MinorDecomp.Folio.RocTableOpsLiftCost
public import MinorDecomp.Folio.LiftAlgoPhase1
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Phase 1 Driver for `liftBagStep` (`RocTableOpsLiftPhase1`)

Implements and verifies `rocLiftBagPhase1Prog` (Lemma 14.2): builds the vertex
owner and edge metadata arrays (`rocBuildVOwnerProg`, `rocBuildEdgeMetaProg`), initializes
`gBrOf` and `usedMark`, scans branches, branch trees, and join edges (`rocScanAllBranchesProg`,
`rocScanAllTreesProg`, `rocScanJoinsProg`) while streaming `ctxV`, `ctxE`, `ctxJ` directly into
`outPtr`, builds the per-child tree-edge and join-edge CSRs via `buildCSRFromBlockProg`, and
packages the live Phase 1 scratch into `rocPhase1ScratchAssn`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 2: `rocLiftBagPhase1Prog` (Metadata + Witness Scans + CSRs + Context Emission) -/

wram_def rocLiftBagPhase1Prog
    (fillP buildVOwnP buildEMetaP scanBrP scanTrP scanJnP buildCSRP : ℕ)
    (bLen, bPtr, oeLen, oePtr, deg, scOffPtr, basePtr, chGPtrArr,
     jN, jM, rN, numBr, numJn, brIdsData, jnIdsData, wJBuf, scrBase, outPtr) {
  vOwnerPtr := scrBase
  eSupPtr := vOwnerPtr + jN
  eLocUPtr := eSupPtr + jM
  eLocVPtr := eLocUPtr + jM
  gBrOfPtr := eLocVPtr + jM
  usedMarkPtr := gBrOfPtr + jN
  usedListPtr := usedMarkPtr + deg
  trPairsPtr := usedListPtr + deg
  jnPairsPtr := trPairsPtr + jM + jM
  trCSRPtr := jnPairsPtr + jM + jM
  jnCSRPtr := trCSRPtr + deg + 1 + jM
  usedCntCell := jnCSRPtr + deg + 1 + jM
  trCntCell := usedCntCell + 1
  jnCntCell := trCntCell + 1
  x := buildVOwnP(bLen, deg, scOffPtr, basePtr, chGPtrArr, vOwnerPtr)
  x := buildEMetaP(oeLen, deg, chGPtrArr, eSupPtr, eLocUPtr, eLocVPtr)
  x := fillP(gBrOfPtr, jN, rN)
  x := fillP(usedMarkPtr, deg, 0)
  mem[usedCntCell] := 0
  mem[trCntCell] := 0
  mem[jnCntCell] := 0
  mem[outPtr] := 0
  wTrPtr := scanBrP(wJBuf, bLen, bPtr, vOwnerPtr, brIdsData, numBr, gBrOfPtr,
    usedMarkPtr, usedListPtr, usedCntCell, outPtr + 1, outPtr)
  ctxVLen := mem[outPtr]
  pE := outPtr + 1 + ctxVLen + ctxVLen
  mem[pE] := 0
  wJnPtr := scanTrP(wTrPtr, brIdsData, numBr, oePtr, eSupPtr,
    usedMarkPtr, usedListPtr, usedCntCell, pE + 1, pE, trPairsPtr, trCntCell)
  ctxELen := mem[pE]
  pJ := pE + 1 + ctxELen + ctxELen
  mem[pJ] := 0
  x := scanJnP(wJnPtr, jnIdsData, numJn, oePtr, eSupPtr,
    usedMarkPtr, usedListPtr, usedCntCell, pJ + 1, pJ, jnPairsPtr, jnCntCell)
  ctxJLen := mem[pJ]
  tasksHdr := pJ + 1 + ctxJLen + ctxJLen
  trLen := mem[trCntCell]
  jnLen := mem[jnCntCell]
  x := buildCSRP(trPairsPtr, deg, trLen, trCSRPtr)
  x := buildCSRP(jnPairsPtr, deg, jnLen, jnCSRPtr)
  mem[trCntCell] := wJnPtr
  return tasksHdr
}

structure RocLiftBagPhase1Input where
  G : Graph
  d' : ℕ
  eMax : ℕ
  V : BagAssemblyView G d' eMax
  req : LiftReq
  numBr : ℕ
  numJn : ℕ
  W_J : RowWitness
  bPtr : ℕ
  oePtr : ℕ
  scOffPtr : ℕ
  scValPtr : ℕ
  basePtr : ℕ
  chGPtrArr : ℕ
  chGPtrs : List ℕ
  brIdsData : ℕ
  jnIdsData : ℕ
  wJBuf : ℕ
  scrBase : ℕ
  outPtr : ℕ
  outCap : ℕ

def rocLiftBagPhase1Cost (jN jM deg wLen : ℕ) : ℕ :=
  28 * jN + 298 * jM + 354 * deg + 245 * wLen + 1400

/-- Packaged Phase 1 scratch state passed from `rocLiftBagPhase1Prog` to `rocLiftBagPhase2WrapProg`
and collapsed back to `Assn.block scrBase (rocPhase1ScrSize jN jM deg)` after Phase 2. -/
def rocPhase1ScratchAssn {G : Graph} {d' eMax : ℕ} (V : BagAssemblyView G d' eMax)
    (scrBase : ℕ) (gBrOf usedList : List ℕ) (trFn jnFn : ℕ → List ℕ) (wJnPtr : ℕ) : Assn :=
  let deg := V.chSeps.length
  let jN := V.J.n
  let jM := V.J.m
  Assn.block scrBase (jN + jM) *
  Assn.list (scrBase + jN + jM) (rocBagELocUList V) *
  Assn.list (scrBase + jN + 2 * jM) (rocBagELocVList V) *
  Assn.list (scrBase + jN + 3 * jM) gBrOf *
  Assn.block (scrBase + 2 * jN + 3 * jM) deg *
  Assn.list (scrBase + 2 * jN + 3 * jM + deg) usedList *
  Assn.block (scrBase + 2 * jN + 3 * jM + deg + usedList.length) (deg - usedList.length + 4 * jM) *
  Assn.adj (scrBase + 2 * jN + 7 * jM + 2 * deg) (scrBase + 2 * jN + 7 * jM + 3 * deg + 1) deg trFn *
  Assn.block (scrBase + 2 * jN + 7 * jM + 3 * deg + 1 + start trFn deg) (jM - start trFn deg) *
  Assn.adj (scrBase + 2 * jN + 8 * jM + 3 * deg + 1) (scrBase + 2 * jN + 8 * jM + 4 * deg + 2) deg jnFn *
  Assn.block (scrBase + 2 * jN + 8 * jM + 4 * deg + 2 + start jnFn deg) (jM - start jnFn deg) *
  (scrBase + 2 * jN + 9 * jM + 4 * deg + 2 ↦ usedList.length) *
  (scrBase + 2 * jN + 9 * jM + 4 * deg + 3 ↦ wJnPtr) *
  Assn.block (scrBase + 2 * jN + 9 * jM + 4 * deg + 4) 1

def rocLiftBagPhase1Spec (w : ℕ) : Spec RocLiftBagPhase1Input where
  pre := fun x args =>
    let V := x.V
    let deg := V.chSeps.length
    let jN := V.J.n
    let jM := V.J.m
    let scF : ℕ → List ℕ := fun i => (V.chSeps.getD i []).map V.B.idxOf
    ⌜args = [V.B.length, x.bPtr, V.ownedE.length, x.oePtr, deg, x.scOffPtr, x.basePtr, x.chGPtrArr,
        jN, jM, x.req.row.graph.n, x.numBr, x.numJn, x.brIdsData, x.jnIdsData, x.wJBuf, x.scrBase, x.outPtr] ∧
      x.chGPtrs.length = V.chGraphs.length ∧
      x.req.row.IsValid V.S.length ∧
      x.req.brIds.length = x.req.row.graph.n ∧
      x.req.jnIds.length = x.req.row.graph.m ∧
      x.W_J.IsValid V.J (V.S.map V.B.idxOf) x.req.row ∧
      (∀ v ∈ V.B, v < 2 ^ w) ∧
      (∀ e ∈ V.ownedE, e < 2 ^ w) ∧
      (∀ g ∈ x.req.brIds, g < 2 ^ w) ∧
      (∀ g ∈ x.req.jnIds, g < 2 ^ w) ∧
      (1 + 2 * V.B.length) + (1 + 2 * V.ownedE.length) + (1 + 2 * V.ownedE.length) ≤ x.outCap ∧
      x.bPtr + V.B.length < 2 ^ w ∧
      x.oePtr + V.ownedE.length < 2 ^ w ∧
      x.scOffPtr + (deg + 1) < 2 ^ w ∧
      x.basePtr + V.chBases.length < 2 ^ w ∧
      x.chGPtrArr + x.chGPtrs.length < 2 ^ w ∧
      (∀ i < V.chGraphs.length, x.chGPtrs.getD i 0 + (V.chGraphs.getD i ⟨0, []⟩).encode.length < 2 ^ w) ∧
      x.brIdsData + x.req.brIds.length < 2 ^ w ∧
      x.jnIdsData + x.req.jnIds.length < 2 ^ w ∧
      x.wJBuf + x.W_J.encode.length < 2 ^ w ∧
      x.scrBase + rocPhase1ScrSize jN jM deg < 2 ^ w ∧
      x.outPtr + x.outCap < 2 ^ w ∧
      jN + 2 < 2 ^ w ∧ 2 * jM + 4 < 2 ^ w ∧ deg + 1 + jM + 2 < 2 ^ w ∧
      x.req.row.graph.n + 2 < 2 ^ w ∧ x.req.row.graph.m + 2 < 2 ^ w ∧
      x.W_J.encode.length + 2 < 2 ^ w ∧ x.numBr < 2 ^ w ∧ x.numJn < 2 ^ w⌝ *
    Assn.list x.bPtr V.B *
    Assn.list x.oePtr V.ownedE *
    Assn.adj x.scOffPtr x.scValPtr deg scF *
    Assn.list x.basePtr V.chBases *
    Assn.list x.chGPtrArr x.chGPtrs *
    ((List.range V.chGraphs.length).map fun i =>
      Assn.list (x.chGPtrs.getD i 0) (V.chGraphs.getD i ⟨0, []⟩).encode).prod *
    Assn.list x.brIdsData x.req.brIds *
    Assn.list x.jnIdsData x.req.jnIds *
    Assn.list x.wJBuf x.W_J.encode *
    Assn.free x.scrBase (rocPhase1ScrSize jN jM deg) *
    Assn.free x.outPtr x.outCap
  post := fun x args tasksHdr =>
    ⨆ (gBrOf : List ℕ) (usedList : List ℕ) (trFn : ℕ → List ℕ) (jnFn : ℕ → List ℕ)
      (ctxV : List (ℕ × ℕ)) (ctxE : List (ℕ × ℕ)) (ctxJ : List (ℕ × ℕ)),
    let V := x.V
    let deg := V.chSeps.length
    let jN := V.J.n
    let jM := V.J.m
    let scF : ℕ → List ℕ := fun i => (V.chSeps.getD i []).map V.B.idxOf
    let ctxEnc := rocEncPairs ctxV ++ rocEncPairs ctxE ++ rocEncPairs ctxJ
    let wJnPtr := x.wJBuf + (encLists x.W_J.branches).length + (encLists x.W_J.branchTrees).length
    ⌜args = [V.B.length, x.bPtr, V.ownedE.length, x.oePtr, deg, x.scOffPtr, x.basePtr, x.chGPtrArr,
        jN, jM, x.req.row.graph.n, x.numBr, x.numJn, x.brIdsData, x.jnIdsData, x.wJBuf, x.scrBase, x.outPtr] ∧
      RocBagScannedData V x.req x.numBr x.numJn x.W_J gBrOf usedList trFn jnFn ctxV ctxE ctxJ ∧
      usedList.length ≤ deg ∧
      start trFn deg ≤ jM ∧
      start jnFn deg ≤ jM ∧
      ctxEnc.length ≤ (1 + 2 * V.B.length) + (1 + 2 * V.ownedE.length) + (1 + 2 * V.ownedE.length) ∧
      tasksHdr = x.outPtr + ctxEnc.length⌝ *
    Assn.list x.bPtr V.B *
    Assn.list x.oePtr V.ownedE *
    Assn.adj x.scOffPtr x.scValPtr deg scF *
    Assn.list x.basePtr V.chBases *
    Assn.list x.chGPtrArr x.chGPtrs *
    ((List.range V.chGraphs.length).map fun i =>
      Assn.list (x.chGPtrs.getD i 0) (V.chGraphs.getD i ⟨0, []⟩).encode).prod *
    Assn.list x.brIdsData x.req.brIds *
    Assn.list x.jnIdsData x.req.jnIds *
    Assn.list x.wJBuf x.W_J.encode *
    rocPhase1ScratchAssn V x.scrBase gBrOf usedList trFn jnFn wJnPtr *
    -- Contiguous context output + remaining output block
    Assn.list x.outPtr ctxEnc *
    Assn.block (x.outPtr + ctxEnc.length) (x.outCap - ctxEnc.length)


private lemma free_split_p1 (scrBase jN jM deg : ℕ) :
    Assn.free scrBase (rocPhase1ScrSize jN jM deg) ≤
      Assn.block scrBase jN *
      Assn.block (scrBase + jN) jM *
      Assn.block (scrBase + jN + jM) jM *
      Assn.block (scrBase + jN + 2 * jM) jM *
      Assn.list (scrBase + jN + 3 * jM) (List.replicate jN 0) *
      Assn.list (scrBase + 2 * jN + 3 * jM) (List.replicate deg 0) *
      Assn.block (scrBase + 2 * jN + 3 * jM + deg) deg *
      Assn.block (scrBase + 2 * jN + 3 * jM + 2 * deg) (2 * jM) *
      Assn.block (scrBase + 2 * jN + 5 * jM + 2 * deg) (2 * jM) *
      Assn.block (scrBase + 2 * jN + 7 * jM + 2 * deg) (deg + 1 + jM) *
      Assn.block (scrBase + 2 * jN + 8 * jM + 3 * deg + 1) (deg + 1 + jM) *
      (scrBase + 2 * jN + 9 * jM + 4 * deg + 2 ↦ 0) *
      (scrBase + 2 * jN + 9 * jM + 4 * deg + 3 ↦ 0) *
      (scrBase + 2 * jN + 9 * jM + 4 * deg + 4 ↦ 0) := by
  generalize hcsr : deg + 1 + jM = csrSz
  have hlen : rocPhase1ScrSize jN jM deg =
      jN + (jM + (jM + (jM + (jN + (deg + (deg + (2 * jM + (2 * jM +
        (csrSz + (csrSz + (1 + (1 + 1)))))))))))) := by
    unfold rocPhase1ScrSize; wr_omega
  rw [hlen]
  rw [roc_free_split_eq (b := scrBase + jN) (by wr_omega),
      roc_free_split_eq (b := scrBase + jN + jM) (by wr_omega),
      roc_free_split_eq (b := scrBase + jN + 2 * jM) (by wr_omega),
      roc_free_split_eq (b := scrBase + jN + 3 * jM) (by wr_omega),
      roc_free_split_eq (b := scrBase + 2 * jN + 3 * jM) (by wr_omega),
      roc_free_split_eq (b := scrBase + 2 * jN + 3 * jM + deg) (by wr_omega),
      roc_free_split_eq (b := scrBase + 2 * jN + 3 * jM + 2 * deg) (by wr_omega),
      roc_free_split_eq (b := scrBase + 2 * jN + 5 * jM + 2 * deg) (by wr_omega),
      roc_free_split_eq (b := scrBase + 2 * jN + 7 * jM + 2 * deg) (by wr_omega),
      roc_free_split_eq (b := scrBase + 2 * jN + 8 * jM + 3 * deg + 1) (by wr_omega),
      roc_free_split_eq (b := scrBase + 2 * jN + 9 * jM + 4 * deg + 2) (by wr_omega),
      roc_free_split_eq (b := scrBase + 2 * jN + 9 * jM + 4 * deg + 3) (by wr_omega),
      roc_free_split_eq (b := scrBase + 2 * jN + 9 * jM + 4 * deg + 4) (by wr_omega)]
  have h1 : ∀ a n, Assn.free a n ≤ Assn.block a n := fun a n => Assn.list_le_block List.length_replicate
  have h1c : ∀ a, Assn.free a 1 = (a ↦ 0) := fun a => by simp [Assn.free, Assn.list]
  have hfree_eq : ∀ a n, Assn.free a n = Assn.list a (List.replicate n 0) := fun _ _ => rfl
  simp only [h1c, ← mul_assoc]
  exact Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
    (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
    (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
    (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
    (Assn.mul_le_mul_of_le (h1 _ _) (h1 _ _)) (h1 _ _)) (h1 _ _))
    (le_of_eq (hfree_eq _ _))) (le_of_eq (hfree_eq _ _)))
    (h1 _ _)) (h1 _ _)) (h1 _ _)) (h1 _ _)) (h1 _ _)) le_rfl) le_rfl) le_rfl

set_option maxHeartbeats 4000000 in
theorem rocLiftBagPhase1_meets {w : ℕ} {prog : Program}
    {f fillP buildVOwnP buildEMetaP scanBrP scanTrP scanJnP buildCSRP : ℕ}
    (hp : prog.procs[f]? = some (rocLiftBagPhase1Prog fillP buildVOwnP buildEMetaP
      scanBrP scanTrP scanJnP buildCSRP))
    (hfill : Meets w prog fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10))
    (hvo : Meets w prog buildVOwnP ((rocBuildVOwnerSpec w).withCost fun x _ =>
      rocBuildVOwnerCost x.V.J.n x.V.chSeps.length))
    (hem : Meets w prog buildEMetaP ((rocBuildEdgeMetaSpec w).withCost fun x _ =>
      rocBuildEdgeMetaCost x.V.J.m x.V.chSeps.length))
    (hbr : Meets w prog scanBrP ((rocScanAllBranchesSpec w).withCost fun x _ =>
      rocScanAllBranchesCost x.branches))
    (htr : Meets w prog scanTrP ((rocScanAllTreesSpec w).withCost fun x _ =>
      rocScanAllTreesCost x.trees))
    (hjn : Meets w prog scanJnP ((rocScanJoinsSpec w).withCost fun x _ =>
      rocScanJoinsCost x.je.length))
    (hcsr : Meets w prog buildCSRP ((buildCSRFromBlockSpec w).withCost fun x _ =>
      buildCSRFromBlockCost x.1 x.2.1.length)) :
    Meets w prog f ((rocLiftBagPhase1Spec w).withCost fun x _ =>
      rocLiftBagPhase1Cost x.V.J.n x.V.J.m x.V.chSeps.length x.W_J.encode.length) := by
  sep_enter x with hchPtrLen hR hbrLen hjnLen hWJ hBW hOEW hbrIdsW hjnIdsW houtCap
    hbW hoeW hscW hbaseW hchAW hchGW hbiW hjiW hwjW hscrW houtW hjNW h2jMW hdegMW hrNW hrMW hwjLW hnbW hnjW
  wr_set V := x.V
  wr_set deg := V.chSeps.length
  wr_set jN := V.J.n
  wr_set jM := V.J.m
  wr_set rN := x.req.row.graph.n
  wr_set rM := x.req.row.graph.m
  have hdeg_eq : V.chSeps.length = deg := rfl
  have hjN_eq : V.J.n = jN := rfl
  have hjM_eq : V.J.m = jM := rfl
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hbLen_le : V.B.length ≤ jN := V.hJ_n
  have hoeLen_le : V.ownedE.length ≤ jM := by
    rw [show jM = V.J.m from rfl, rocBag_J_m_eq V]; unfold rocBagChEdgeOff; wr_omega
  -- Pure Phase 1 bridge gives all capacity bounds, CSR bounds, and `RocBagScannedData`
  have hp1 := rocBag_phase1_scannedData V (numBr := x.numBr) (numJn := x.numJn) hR hbrLen hjnLen hWJ
  dsimp only at hp1
  obtain ⟨hcapV, hcapE, hcapTr, hcapJ, hcapJn, htrPairs_len, htrPairs_lt, hjnPairs_len, hjnPairs_lt, hScan⟩ := hp1
  wr_set vOwner := rocBagVOwnerList V
  wr_set eSup := rocBagESupList V
  wr_set resV := rocScanAllVertsFold x.numBr V.B.length x.req.brIds V.B vOwner x.W_J.branches x.W_J.branches.length
    (List.replicate jN rN, List.replicate deg 0, [], [])
  wr_set resT := rocScanAllTreesFold x.numBr x.req.brIds V.ownedE eSup x.W_J.branchTrees x.W_J.branchTrees.length
    (resV.2.1, resV.2.2.1, [], [])
  wr_set resJ := rocScanJoinsFold x.numJn x.req.jnIds V.ownedE eSup x.W_J.joinEdges x.W_J.joinEdges.length
    (resT.1, resT.2.1, [], [])
  -- Basic length and property helpers
  have hWJ_brLen : x.W_J.branches.length = rN := hWJ.1
  have hWJ_trLen : x.W_J.branchTrees.length = rN := hWJ.2.1
  have hWJ_jeLen : x.W_J.joinEdges.length = rM := hWJ.2.2.1
  have hwj_split : Assn.list x.wJBuf x.W_J.encode =
      Assn.list x.wJBuf (encLists x.W_J.branches) *
      Assn.list (x.wJBuf + (encLists x.W_J.branches).length) (encLists x.W_J.branchTrees) *
      Assn.list (x.wJBuf + (encLists x.W_J.branches).length + (encLists x.W_J.branchTrees).length)
        (encList x.W_J.joinEdges) := by
    show Assn.list x.wJBuf (encLists x.W_J.branches ++ encLists x.W_J.branchTrees ++ encList x.W_J.joinEdges) = _
    rw [Assn.list_append, Assn.list_append, List.length_append, Nat.add_assoc]
  have hwj_len_eq := rowWitness_encode_len_split x.W_J
  have hvOwn_len : vOwner.length = jN := rocBagVOwnerList_length V
  have heSup_len : eSup.length = jM := rocBagESupList_length V
  have hvOwn_priv : ∀ v < jN, V.B.length ≤ v → 0 < vOwner.getD v 0 ∧ vOwner.getD v 0 - 1 < deg := by
    intro v hv hge
    rw [rocBagVOwnerList_getD V hv]
    obtain ⟨i, hi_cg, h1, h2⟩ := rocBag_exists_priv_interval V hge hv
    have hvo_i := (rocBagVOwner_priv V hi_cg h1 h2).1
    have := V.hchLen; wr_omega
  have heSup_0 : ∀ eid < jM, eSup.getD eid 0 = 0 → eid < V.ownedE.length := by
    intro eid heid h0
    rw [rocBagESupList_getD V heid] at h0
    exact (rocBagESup_eq_zero_iff V heid).mp h0
  have heSup_ne : ∀ eid < jM, eSup.getD eid 0 ≠ 0 → eSup.getD eid 0 - 1 < deg := by
    intro eid heid hne
    rw [rocBagESupList_getD V heid] at hne ⊢
    by_cases hoe : eid < V.ownedE.length
    · exact absurd (rocBagESup_ctx V hoe) hne
    · obtain ⟨i, hi_cg, h1, h2⟩ := rocBag_exists_edge_interval V (by wr_omega) heid
      have hs := (rocBagESup_piece V hi_cg h1 h2).1
      have := V.hchLen; wr_omega
  have hbr_lt : ∀ u < x.W_J.branches.length, ∀ v ∈ x.W_J.branches.getD u [], v < jN :=
    fun u hu v hv => (hWJ.2.2.2.1 u (by wr_omega)).2.1 v (List.mem_toFinset.mpr hv)
  have hbr_disj : ∀ u₁ < x.W_J.branches.length, ∀ u₂ < x.W_J.branches.length, u₁ ≠ u₂ →
      Disjoint (x.W_J.branches.getD u₁ []).toFinset (x.W_J.branches.getD u₂ []).toFinset :=
    fun u₁ hu₁ u₂ hu₂ hne => hWJ.2.2.2.2.1 u₁ (by wr_omega) u₂ (by wr_omega) hne
  have htr_lt : ∀ u < x.W_J.branchTrees.length, ∀ eid ∈ x.W_J.branchTrees.getD u [], eid < jM :=
    fun u hu eid heid => ((hWJ.2.2.2.1 u (by wr_omega)).2.2.2.2.1 eid heid).1
  have hje_lt : ∀ e < x.W_J.joinEdges.length, x.W_J.joinEdges.getD e 0 < jM :=
    fun e he => (hWJ.2.2.2.2.2 ⟨e, by wr_omega⟩).1
  -- Fold preservation for `UsedStateValid` across the 3 scans
  have hvPres := rocScanAllVertsFold_preserves (numBr := x.numBr) (bLen := V.B.length)
    (brIds := x.req.brIds) (bArr := V.B) hvOwn_priv hbr_lt hbr_disj
    (List.length_replicate (n := jN) (a := rN)) (usedStateValid_nil deg) x.W_J.branches.length le_rfl (ctxV := [])
  have htPres := rocScanAllTreesFold_preserves (numBr := x.numBr) (brIds := x.req.brIds)
    (oeArr := V.ownedE) heSup_ne htr_lt hvPres.2.1 x.W_J.branchTrees.length le_rfl (ctxE := []) (trPairs := [])
  have hctxV_le : resV.2.2.2.length ≤ V.B.length := hScan.ctxV_len
  have hctxE_le : resT.2.2.1.length ≤ V.ownedE.length := hScan.ctxE_len
  have hctxJ_le : resJ.2.2.1.length ≤ V.ownedE.length := hScan.ctxJ_len
  have hrocV : (rocEncPairs resV.2.2.2).length = 1 + 2 * resV.2.2.2.length := rocEncPairs_length _
  have hrocE : (rocEncPairs resT.2.2.1).length = 1 + 2 * resT.2.2.1.length := rocEncPairs_length _
  have hrocJ : (rocEncPairs resJ.2.2.1).length = 1 + 2 * resJ.2.2.1.length := rocEncPairs_length _
  have hscrW' : x.scrBase + (2 * jN + 9 * jM + 4 * deg + 5) < 2 ^ w := hscrW
  -- Step 0: split scratch and output buffer
  sep_apply (free_split_p1 x.scrBase jN jM deg)
  sep_apply (show Assn.free x.outPtr x.outCap ≤
      (x.outPtr ↦ 0) * Assn.block (x.outPtr + 1) (2 * V.B.length) *
      Assn.block (x.outPtr + 1 + 2 * V.B.length) (x.outCap - (1 + 2 * V.B.length)) by
    conv_lhs => rw [show x.outCap = 1 + (2 * V.B.length + (x.outCap - (1 + 2 * V.B.length))) by wr_omega]
    rw [roc_free_split_eq (b := x.outPtr + 1) rfl, roc_free_split_eq (b := x.outPtr + 1 + 2 * V.B.length) rfl]
    have h1c : Assn.free x.outPtr 1 = (x.outPtr ↦ 0) := by simp [Assn.free, Assn.list]
    rw [h1c, ← mul_assoc]
    exact Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl (Assn.list_le_block List.length_replicate))
      (Assn.list_le_block List.length_replicate))
  sep_apply hwj_split
  -- Pointer arithmetic
  sep_step -- vOwnerPtr := scrBase
  sep_step -- eSupPtr := vOwnerPtr + jN
  sep_step -- eLocUPtr := eSupPtr + jM
  sep_step -- eLocVPtr := eLocUPtr + jM
  sep_step -- gBrOfPtr := eLocVPtr + jM
  sep_step -- usedMarkPtr := gBrOfPtr + jN
  sep_step -- usedListPtr := usedMarkPtr + deg
  sep_step -- trPairsPtr := usedListPtr + deg
  sep_step -- jnPairsPtr := trPairsPtr + jM + jM
  sep_step -- trCSRPtr := jnPairsPtr + jM + jM
  sep_step -- jnCSRPtr := trCSRPtr + deg + 1 + jM
  sep_step -- usedCntCell := jnCSRPtr + deg + 1 + jM
  sep_step -- trCntCell := usedCntCell + 1
  sep_step -- jnCntCell := trCntCell + 1
  have heSup_eq : eSupPtr = x.scrBase + jN := by wr_omega
  have heLocV_eq : eLocVPtr = x.scrBase + jN + 2 * jM := by wr_omega
  have hum_eq : usedMarkPtr = x.scrBase + 2 * jN + 3 * jM := by wr_omega
  have htrP_eq : trPairsPtr = x.scrBase + 2 * jN + 3 * jM + 2 * deg := by wr_omega
  have hjnP_eq : jnPairsPtr = x.scrBase + 2 * jN + 5 * jM + 2 * deg := by wr_omega
  have htrC_eq : trCSRPtr = x.scrBase + 2 * jN + 7 * jM + 2 * deg := by wr_omega
  have hjnC_eq : jnCSRPtr = x.scrBase + 2 * jN + 8 * jM + 3 * deg + 1 := by wr_omega
  have huC_eq : usedCntCell = x.scrBase + 2 * jN + 9 * jM + 4 * deg + 2 := by wr_omega
  have hjC_eq : jnCntCell = x.scrBase + 2 * jN + 9 * jM + 4 * deg + 4 := by wr_omega
  subst heSup_eq heLocV_eq hum_eq htrP_eq hjnP_eq htrC_eq hjnC_eq huC_eq hjC_eq
  -- 1. Build vOwner
  let voIn : RocBuildVOwnerInput :=
    { G := x.G, d' := x.d', eMax := x.eMax, V := V,
      scOffPtr := x.scOffPtr, scValPtr := x.scValPtr, basePtr := x.basePtr,
      chGPtrArr := x.chGPtrArr, chGPtrs := x.chGPtrs, vOwnerPtr := x.scrBase }
  sep_step from voIn
  -- 2. Build edge metadata
  let emIn : RocBuildEdgeMetaInput :=
    { G := x.G, d' := x.d', eMax := x.eMax, V := V,
      chGPtrArr := x.chGPtrArr, chGPtrs := x.chGPtrs,
      eSupPtr := x.scrBase + jN, eLocUPtr := x.scrBase + jN + jM, eLocVPtr := x.scrBase + jN + 2 * jM }
  sep_step from emIn
  -- 3. Fill gBrOf and usedMark
  sep_step from (List.replicate jN 0, rN)
  sep_apply (show Assn.list (x.scrBase + jN + 3 * jM) (List.replicate (List.replicate jN 0).length rN) =
      Assn.list (x.scrBase + jN + 3 * jM) (List.replicate jN rN) by simp)
  sep_step from (List.replicate deg 0, 0)
  sep_apply (show Assn.list (x.scrBase + 2 * jN + 3 * jM) (List.replicate (List.replicate deg 0).length 0) =
      Assn.list (x.scrBase + 2 * jN + 3 * jM) (List.replicate deg 0) by simp)
  -- 4. Initialize counters and ctxV header
  sep_step -- mem[usedCntCell] := 0
  sep_step -- mem[trCntCell] := 0
  sep_step -- mem[jnCntCell] := 0
  sep_step -- mem[outPtr] := 0
  -- 5. Scan branches -> ctxV
  have husedList_nil : Assn.block (x.scrBase + 2 * jN + 3 * jM + deg) deg =
      Assn.list (x.scrBase + 2 * jN + 3 * jM + deg) ([] : List ℕ) *
      Assn.block (x.scrBase + 2 * jN + 3 * jM + deg + ([] : List ℕ).length) (deg - ([] : List ℕ).length) := by
    simp [Assn.list]
  have hctxV_nil : Assn.block (x.outPtr + 1) (2 * V.B.length) =
      Assn.list (x.outPtr + 1) (edgeCells ([] : List (ℕ × ℕ))) *
      Assn.block (x.outPtr + 1 + 2 * ([] : List (ℕ × ℕ)).length) (2 * V.B.length - 2 * ([] : List (ℕ × ℕ)).length) := by
    simp [edgeCells]
  sep_apply husedList_nil
  sep_apply hctxV_nil
  sep_apply (show (x.scrBase + 2 * jN + 9 * jM + 4 * deg + 2 ↦ 0) =
      (x.scrBase + 2 * jN + 9 * jM + 4 * deg + 2 ↦ ([] : List ℕ).length) from rfl)
  sep_apply (show (x.outPtr ↦ 0) = (x.outPtr ↦ ([] : List (ℕ × ℕ)).length) from rfl)
  let sbIn : RocScanAllBranchesInput :=
    { jn := jN, deg := deg, vCap := V.B.length, numBr := x.numBr,
      brIds := x.req.brIds, bArr := V.B, vOwner := vOwner, branches := x.W_J.branches,
      gBrOf := List.replicate jN rN, uMark := List.replicate deg 0, uList := [], ctxV := [],
      bAllPtr := x.wJBuf, bArrPtr := x.bPtr, vOwnerPtr := x.scrBase, brIdsData := x.brIdsData,
      gBrOfPtr := x.scrBase + jN + 3 * jM, usedMarkPtr := x.scrBase + 2 * jN + 3 * jM,
      usedListPtr := x.scrBase + 2 * jN + 3 * jM + deg,
      cntCell := x.scrBase + 2 * jN + 9 * jM + 4 * deg + 2,
      ctxVPairsPtr := x.outPtr + 1, ctxVLenCell := x.outPtr }
  sep_step from sbIn -- wTrPtr := scanBrP(...)
  have hwTr_eq : wTrPtr = x.wJBuf + (encLists x.W_J.branches).length := ‹wTrPtr = _›
  subst hwTr_eq
  sep_step -- ctxVLen := mem[outPtr]
  have hctxVLen_eq : ctxVLen = resV.2.2.2.length := ‹ctxVLen = _›
  subst hctxVLen_eq
  sep_step -- pE := outPtr + 1 + ctxVLen + ctxVLen
  have hpE_eq : pE = x.outPtr + (rocEncPairs resV.2.2.2).length := by
    rw [rocEncPairs_length]; wr_omega
  subst hpE_eq
  -- Merge ctxV list and split outPtr tail for ctxE
  sep_apply (assn_list_rocEncPairs x.outPtr resV.2.2.2)
  sep_apply (show Assn.block (x.outPtr + 1 + 2 * resV.2.2.2.length) (2 * V.B.length - 2 * resV.2.2.2.length) *
      Assn.block (x.outPtr + 1 + 2 * V.B.length) (x.outCap - (1 + 2 * V.B.length)) =
      Assn.block (x.outPtr + (rocEncPairs resV.2.2.2).length) 1 *
      Assn.block (x.outPtr + (rocEncPairs resV.2.2.2).length + 1) (2 * V.ownedE.length) *
      Assn.block (x.outPtr + (rocEncPairs resV.2.2.2).length + 1 + 2 * V.ownedE.length)
        (x.outCap - (rocEncPairs resV.2.2.2).length - (1 + 2 * V.ownedE.length)) by
    have hr := rocEncPairs_length resV.2.2.2
    rw [roc_block_add_eq (by wr_omega), roc_block_add_eq (by wr_omega), roc_block_add_eq (by wr_omega)]
    congr 1 <;> wr_omega)
  refine roc_se_unpack_block1 (a := x.outPtr + (rocEncPairs resV.2.2.2).length)
    (by repeat first | exact RocHasBlock1.head _ | apply RocHasBlock1.tail) fun vE => ?_
  sep_step -- mem[pE] := 0
  -- 6. Scan trees -> ctxE, trPairs
  have hctxE_nil : Assn.block (x.outPtr + (rocEncPairs resV.2.2.2).length + 1) (2 * V.ownedE.length) =
      Assn.list (x.outPtr + (rocEncPairs resV.2.2.2).length + 1) (edgeCells ([] : List (ℕ × ℕ))) *
      Assn.block (x.outPtr + (rocEncPairs resV.2.2.2).length + 1 + 2 * ([] : List (ℕ × ℕ)).length)
        (2 * V.ownedE.length - 2 * ([] : List (ℕ × ℕ)).length) := by simp [edgeCells]
  have htrP_nil : Assn.block (x.scrBase + 2 * jN + 3 * jM + 2 * deg) (2 * jM) =
      Assn.list (x.scrBase + 2 * jN + 3 * jM + 2 * deg) (edgeCells ([] : List (ℕ × ℕ))) *
      Assn.block (x.scrBase + 2 * jN + 3 * jM + 2 * deg + 2 * ([] : List (ℕ × ℕ)).length)
        (2 * jM - 2 * ([] : List (ℕ × ℕ)).length) := by simp [edgeCells]
  sep_apply hctxE_nil
  sep_apply htrP_nil
  sep_apply (show (x.outPtr + (rocEncPairs resV.2.2.2).length ↦ 0) =
      (x.outPtr + (rocEncPairs resV.2.2.2).length ↦ ([] : List (ℕ × ℕ)).length) from rfl)
  sep_apply (show (x.scrBase + 2 * jN + 9 * jM + 4 * deg + 3 ↦ 0) =
      (x.scrBase + 2 * jN + 9 * jM + 4 * deg + 3 ↦ ([] : List (ℕ × ℕ)).length) from rfl)
  let stIn : RocScanAllTreesInput :=
    { deg := deg, jm := jM, eCap := V.ownedE.length, trCap := jM, numBr := x.numBr,
      brIds := x.req.brIds, oeArr := V.ownedE, eSup := eSup, trees := x.W_J.branchTrees,
      uMark := resV.2.1, uList := resV.2.2.1, ctxE := [], trPairs := [],
      tAllPtr := x.wJBuf + (encLists x.W_J.branches).length,
      brIdsData := x.brIdsData, oeArrPtr := x.oePtr, eSupPtr := x.scrBase + jN,
      usedMarkPtr := x.scrBase + 2 * jN + 3 * jM,
      usedListPtr := x.scrBase + 2 * jN + 3 * jM + deg,
      cntCell := x.scrBase + 2 * jN + 9 * jM + 4 * deg + 2,
      ctxEPairsPtr := x.outPtr + (rocEncPairs resV.2.2.2).length + 1,
      ctxELenCell := x.outPtr + (rocEncPairs resV.2.2.2).length,
      trPairsPtr := x.scrBase + 2 * jN + 3 * jM + 2 * deg,
      trLenCell := x.scrBase + 2 * jN + 9 * jM + 4 * deg + 3 }
  sep_step from stIn -- wJnPtr := scanTrP(...)
  have hwJn_eq : wJnPtr = x.wJBuf + (encLists x.W_J.branches).length + (encLists x.W_J.branchTrees).length := ‹wJnPtr = _›
  subst hwJn_eq
  sep_step -- ctxELen := mem[pE]
  have hctxELen_eq : ctxELen = resT.2.2.1.length := ‹ctxELen = _›
  subst hctxELen_eq
  sep_step -- pJ := pE + 1 + ctxELen + ctxELen
  have hpJ_eq : pJ = x.outPtr + (rocEncPairs resV.2.2.2).length + (rocEncPairs resT.2.2.1).length := by
    rw [rocEncPairs_length resT.2.2.1]; wr_omega
  subst hpJ_eq
  -- Merge ctxE list and split tail for ctxJ
  sep_apply (assn_list_rocEncPairs (x.outPtr + (rocEncPairs resV.2.2.2).length) resT.2.2.1)
  sep_apply (show Assn.list x.outPtr (rocEncPairs resV.2.2.2) *
      Assn.list (x.outPtr + (rocEncPairs resV.2.2.2).length) (rocEncPairs resT.2.2.1) =
      Assn.list x.outPtr (rocEncPairs resV.2.2.2 ++ rocEncPairs resT.2.2.1) by
    rw [Assn.list_append])
  sep_apply (show Assn.block (x.outPtr + (rocEncPairs resV.2.2.2).length + 1 + 2 * resT.2.2.1.length)
        (2 * V.ownedE.length - 2 * resT.2.2.1.length) *
      Assn.block (x.outPtr + (rocEncPairs resV.2.2.2).length + 1 + 2 * V.ownedE.length)
        (x.outCap - (rocEncPairs resV.2.2.2).length - (1 + 2 * V.ownedE.length)) =
      Assn.block (x.outPtr + (rocEncPairs resV.2.2.2).length + (rocEncPairs resT.2.2.1).length) 1 *
      Assn.block (x.outPtr + (rocEncPairs resV.2.2.2).length + (rocEncPairs resT.2.2.1).length + 1) (2 * V.ownedE.length) *
      Assn.block (x.outPtr + (rocEncPairs resV.2.2.2).length + (rocEncPairs resT.2.2.1).length + 1 + 2 * V.ownedE.length)
        (x.outCap - (rocEncPairs resV.2.2.2).length - (rocEncPairs resT.2.2.1).length - (1 + 2 * V.ownedE.length)) by
    have hrV := rocEncPairs_length resV.2.2.2
    have hrE := rocEncPairs_length resT.2.2.1
    rw [roc_block_add_eq (by wr_omega), roc_block_add_eq (by wr_omega), roc_block_add_eq (by wr_omega)]
    congr 1 <;> wr_omega)
  refine roc_se_unpack_block1 (a := x.outPtr + (rocEncPairs resV.2.2.2).length + (rocEncPairs resT.2.2.1).length)
    (by repeat first | exact RocHasBlock1.head _ | apply RocHasBlock1.tail) fun vJ => ?_
  sep_step -- mem[pJ] := 0
  -- 7. Scan join edges -> ctxJ, jnPairs
  have hctxJ_nil : Assn.block (x.outPtr + (rocEncPairs resV.2.2.2).length + (rocEncPairs resT.2.2.1).length + 1) (2 * V.ownedE.length) =
      Assn.list (x.outPtr + (rocEncPairs resV.2.2.2).length + (rocEncPairs resT.2.2.1).length + 1) (edgeCells ([] : List (ℕ × ℕ))) *
      Assn.block (x.outPtr + (rocEncPairs resV.2.2.2).length + (rocEncPairs resT.2.2.1).length + 1 + 2 * ([] : List (ℕ × ℕ)).length)
        (2 * V.ownedE.length - 2 * ([] : List (ℕ × ℕ)).length) := by simp [edgeCells]
  have hjnP_nil : Assn.block (x.scrBase + 2 * jN + 5 * jM + 2 * deg) (2 * jM) =
      Assn.list (x.scrBase + 2 * jN + 5 * jM + 2 * deg) (edgeCells ([] : List (ℕ × ℕ))) *
      Assn.block (x.scrBase + 2 * jN + 5 * jM + 2 * deg + 2 * ([] : List (ℕ × ℕ)).length)
        (2 * jM - 2 * ([] : List (ℕ × ℕ)).length) := by simp [edgeCells]
  sep_apply hctxJ_nil
  sep_apply hjnP_nil
  sep_apply (show (x.outPtr + (rocEncPairs resV.2.2.2).length + (rocEncPairs resT.2.2.1).length ↦ 0) =
      (x.outPtr + (rocEncPairs resV.2.2.2).length + (rocEncPairs resT.2.2.1).length ↦ ([] : List (ℕ × ℕ)).length) from rfl)
  sep_apply (show (x.scrBase + 2 * jN + 9 * jM + 4 * deg + 4 ↦ 0) =
      (x.scrBase + 2 * jN + 9 * jM + 4 * deg + 4 ↦ ([] : List (ℕ × ℕ)).length) from rfl)
  let sjIn : RocScanJoinsInput :=
    { deg := deg, jm := jM, jCap := V.ownedE.length, jnCap := jM, numJn := x.numJn,
      jnIds := x.req.jnIds, oeArr := V.ownedE, eSup := eSup, je := x.W_J.joinEdges,
      uMark := resT.1, uList := resT.2.1, ctxJ := [], jnPairs := [],
      jPtr := x.wJBuf + (encLists x.W_J.branches).length + (encLists x.W_J.branchTrees).length,
      jnIdsData := x.jnIdsData, oeArrPtr := x.oePtr, eSupPtr := x.scrBase + jN,
      usedMarkPtr := x.scrBase + 2 * jN + 3 * jM,
      usedListPtr := x.scrBase + 2 * jN + 3 * jM + deg,
      cntCell := x.scrBase + 2 * jN + 9 * jM + 4 * deg + 2,
      ctxJPairsPtr := x.outPtr + (rocEncPairs resV.2.2.2).length + (rocEncPairs resT.2.2.1).length + 1,
      ctxJLenCell := x.outPtr + (rocEncPairs resV.2.2.2).length + (rocEncPairs resT.2.2.1).length,
      jnPairsPtr := x.scrBase + 2 * jN + 5 * jM + 2 * deg,
      jnLenCell := x.scrBase + 2 * jN + 9 * jM + 4 * deg + 4 }
  sep_step from sjIn -- x := scanJnP(...)
  sep_step -- ctxJLen := mem[pJ]
  have hctxJLen_eq : ctxJLen = resJ.2.2.1.length := ‹ctxJLen = _›
  subst hctxJLen_eq
  sep_step -- tasksHdr := pJ + 1 + ctxJLen + ctxJLen
  sep_step -- trLen := mem[trCntCell]
  have htrLen_eq : trLen = resT.2.2.2.length := ‹trLen = _›
  subst htrLen_eq
  sep_step -- jnLen := mem[jnCntCell]
  have hjnLen_eq : jnLen = resJ.2.2.2.length := ‹jnLen = _›
  subst hjnLen_eq
  -- 8. Build CSRs for trPairs and jnPairs
  sep_step from (deg, resT.2.2.2, jM) -- buildCSRP(trPairsPtr, ...)
  sep_step from (deg, resJ.2.2.2, jM) -- buildCSRP(jnPairsPtr, ...)
  -- 9. Save wJnPtr into trCntCell and return tasksHdr
  sep_step -- mem[trCntCell] := wJnPtr
  -- Reassemble postcondition heap
  have hstart_tr : start (adjOf resT.2.2.2) deg = resT.2.2.2.length := WordRAM.Std.start_adjOf_eq htrPairs_lt
  have hstart_jn : start (adjOf resJ.2.2.2) deg = resJ.2.2.2.length := WordRAM.Std.start_adjOf_eq hjnPairs_lt
  have hused_le : resJ.2.1.length ≤ deg := usedList_length_le_deg hScan.used_nd hScan.used_lt
  wr_set ctxEnc := rocEncPairs resV.2.2.2 ++ rocEncPairs resT.2.2.1 ++ rocEncPairs resJ.2.2.1
  have hctxEnc_len : ctxEnc.length = (rocEncPairs resV.2.2.2).length + (rocEncPairs resT.2.2.1).length +
      (rocEncPairs resJ.2.2.1).length := by
    simp only [ctxEnc, List.length_append]
  have hctxEnc_le : ctxEnc.length ≤ (1 + 2 * V.B.length) + (1 + 2 * V.ownedE.length) + (1 + 2 * V.ownedE.length) := by
    wr_omega
  sep_apply hwj_split.symm
  sep_apply (assn_list_rocEncPairs (x.outPtr + (rocEncPairs resV.2.2.2).length + (rocEncPairs resT.2.2.1).length) resJ.2.2.1)
  sep_apply (show Assn.list x.outPtr (rocEncPairs resV.2.2.2 ++ rocEncPairs resT.2.2.1) *
      Assn.list (x.outPtr + (rocEncPairs resV.2.2.2).length + (rocEncPairs resT.2.2.1).length) (rocEncPairs resJ.2.2.1) =
      Assn.list x.outPtr ctxEnc by
    conv_rhs =>
      rw [show ctxEnc = (rocEncPairs resV.2.2.2 ++ rocEncPairs resT.2.2.1) ++ rocEncPairs resJ.2.2.1 from rfl,
        Assn.list_append, List.length_append, ← Nat.add_assoc])
  sep_apply (show Assn.block (x.outPtr + (rocEncPairs resV.2.2.2).length + (rocEncPairs resT.2.2.1).length + 1 + 2 * resJ.2.2.1.length)
        (2 * V.ownedE.length - 2 * resJ.2.2.1.length) *
      Assn.block (x.outPtr + (rocEncPairs resV.2.2.2).length + (rocEncPairs resT.2.2.1).length + 1 + 2 * V.ownedE.length)
        (x.outCap - (rocEncPairs resV.2.2.2).length - (rocEncPairs resT.2.2.1).length - (1 + 2 * V.ownedE.length)) =
      Assn.block (x.outPtr + ctxEnc.length) (x.outCap - ctxEnc.length) by
    rw [roc_block_add_eq (by wr_omega)]
    congr 1 <;> wr_omega)
  -- Collapse dead scratch into blocks
  sep_apply (show Assn.list x.scrBase vOwner * Assn.list (x.scrBase + jN) eSup ≤ Assn.block x.scrBase (jN + jM) by
    calc _ ≤ Assn.block x.scrBase jN * Assn.block (x.scrBase + jN) jM :=
          Assn.mul_le_mul_of_le (Assn.list_le_block hvOwn_len) (Assn.list_le_block heSup_len)
      _ = _ := roc_block_add_eq rfl)
  sep_apply (show Assn.list (x.scrBase + 2 * jN + 3 * jM) resJ.1 ≤ Assn.block (x.scrBase + 2 * jN + 3 * jM) deg by
    have huPres := rocScanJoinsFold_preserves (numJn := x.numJn) (jnIds := x.req.jnIds) (oeArr := V.ownedE)
      heSup_ne hje_lt htPres.1 x.W_J.joinEdges.length le_rfl (ctxJ := []) (jnPairs := [])
    exact Assn.list_le_block huPres.1.1)
  sep_apply (show Assn.block (x.scrBase + 2 * jN + 3 * jM + deg + resJ.2.1.length) (deg - resJ.2.1.length) *
      Assn.list (x.scrBase + 2 * jN + 3 * jM + 2 * deg) (edgeCells resT.2.2.2) *
      Assn.block (x.scrBase + 2 * jN + 3 * jM + 2 * deg + 2 * resT.2.2.2.length) (2 * jM - 2 * resT.2.2.2.length) *
      Assn.list (x.scrBase + 2 * jN + 5 * jM + 2 * deg) (edgeCells resJ.2.2.2) *
      Assn.block (x.scrBase + 2 * jN + 5 * jM + 2 * deg + 2 * resJ.2.2.2.length) (2 * jM - 2 * resJ.2.2.2.length) ≤
      Assn.block (x.scrBase + 2 * jN + 3 * jM + deg + resJ.2.1.length) (deg - resJ.2.1.length + 4 * jM) by
    calc _ ≤ Assn.block (x.scrBase + 2 * jN + 3 * jM + deg + resJ.2.1.length) (deg - resJ.2.1.length) *
          Assn.block (x.scrBase + 2 * jN + 3 * jM + 2 * deg) (2 * resT.2.2.2.length) *
          Assn.block (x.scrBase + 2 * jN + 3 * jM + 2 * deg + 2 * resT.2.2.2.length) (2 * jM - 2 * resT.2.2.2.length) *
          Assn.block (x.scrBase + 2 * jN + 5 * jM + 2 * deg) (2 * resJ.2.2.2.length) *
          Assn.block (x.scrBase + 2 * jN + 5 * jM + 2 * deg + 2 * resJ.2.2.2.length) (2 * jM - 2 * resJ.2.2.2.length) :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl
          (Assn.list_le_block (by rw [length_edgeCells]; wr_omega))) le_rfl)
          (Assn.list_le_block (by rw [length_edgeCells]; wr_omega))) le_rfl
      _ = _ := by
        repeat rw [roc_block_add_eq (by wr_omega)]
        congr 1; wr_omega)
  sep_apply (show (x.scrBase + 2 * jN + 9 * jM + 4 * deg + 4 ↦ resJ.2.2.2.length) ≤
      Assn.block (x.scrBase + 2 * jN + 9 * jM + 4 * deg + 4) 1 from roc_pts_le_block _ _)
  sep_apply (show Assn.adj (x.scrBase + 2 * jN + 7 * jM + 2 * deg)
        (x.scrBase + 2 * jN + 7 * jM + 2 * deg + deg + 1) deg (adjOf resT.2.2.2) =
      Assn.adj (x.scrBase + 2 * jN + 7 * jM + 2 * deg)
        (x.scrBase + 2 * jN + 7 * jM + 3 * deg + 1) deg (adjOf resT.2.2.2) by
    congr 1; wr_omega)
  sep_apply (show Assn.block (x.scrBase + 2 * jN + 7 * jM + 2 * deg + deg + 1 + resT.2.2.2.length) (jM - resT.2.2.2.length) =
      Assn.block (x.scrBase + 2 * jN + 7 * jM + 3 * deg + 1 + start (adjOf resT.2.2.2) deg) (jM - start (adjOf resT.2.2.2) deg) by
    rw [hstart_tr]; congr 1; wr_omega)
  sep_apply (show Assn.adj (x.scrBase + 2 * jN + 8 * jM + 3 * deg + 1)
        (x.scrBase + 2 * jN + 8 * jM + 3 * deg + 1 + deg + 1) deg (adjOf resJ.2.2.2) =
      Assn.adj (x.scrBase + 2 * jN + 8 * jM + 3 * deg + 1)
        (x.scrBase + 2 * jN + 8 * jM + 4 * deg + 2) deg (adjOf resJ.2.2.2) by
    congr 1; wr_omega)
  sep_apply (show Assn.block (x.scrBase + 2 * jN + 8 * jM + 3 * deg + 1 + deg + 1 + resJ.2.2.2.length) (jM - resJ.2.2.2.length) =
      Assn.block (x.scrBase + 2 * jN + 8 * jM + 4 * deg + 2 + start (adjOf resJ.2.2.2) deg) (jM - start (adjOf resJ.2.2.2) deg) by
    rw [hstart_jn]; congr 1; wr_omega)
  have hp1_pack :
      Assn.block x.scrBase (jN + jM) *
      Assn.list (x.scrBase + jN + jM) (rocBagELocUList V) *
      Assn.list (x.scrBase + jN + 2 * jM) (rocBagELocVList V) *
      Assn.list (x.scrBase + jN + 3 * jM) resV.1 *
      Assn.block (x.scrBase + 2 * jN + 3 * jM) deg *
      Assn.list (x.scrBase + 2 * jN + 3 * jM + deg) resJ.2.1 *
      Assn.block (x.scrBase + 2 * jN + 3 * jM + deg + resJ.2.1.length) (deg - resJ.2.1.length + 4 * jM) *
      Assn.adj (x.scrBase + 2 * jN + 7 * jM + 2 * deg) (x.scrBase + 2 * jN + 7 * jM + 3 * deg + 1) deg (adjOf resT.2.2.2) *
      Assn.block (x.scrBase + 2 * jN + 7 * jM + 3 * deg + 1 + start (adjOf resT.2.2.2) deg) (jM - start (adjOf resT.2.2.2) deg) *
      Assn.adj (x.scrBase + 2 * jN + 8 * jM + 3 * deg + 1) (x.scrBase + 2 * jN + 8 * jM + 4 * deg + 2) deg (adjOf resJ.2.2.2) *
      Assn.block (x.scrBase + 2 * jN + 8 * jM + 4 * deg + 2 + start (adjOf resJ.2.2.2) deg) (jM - start (adjOf resJ.2.2.2) deg) *
      (x.scrBase + 2 * jN + 9 * jM + 4 * deg + 2 ↦ resJ.2.1.length) *
      (x.scrBase + 2 * jN + 9 * jM + 4 * deg + 3 ↦
        x.wJBuf + (encLists x.W_J.branches).length + (encLists x.W_J.branchTrees).length) *
      Assn.block (x.scrBase + 2 * jN + 9 * jM + 4 * deg + 4) 1 =
      rocPhase1ScratchAssn V x.scrBase resV.1 resJ.2.1 (adjOf resT.2.2.2) (adjOf resJ.2.2.2)
        (x.wJBuf + (encLists x.W_J.branches).length + (encLists x.W_J.branchTrees).length) := rfl
  sep_apply hp1_pack
  have hp1_cost_ok :
      rocBuildVOwnerCost jN deg + rocBuildEdgeMetaCost jM deg +
      (14 * jN + 10) + (14 * deg + 10) +
      rocScanAllBranchesCost x.W_J.branches +
      rocScanAllTreesCost x.W_J.branchTrees +
      rocScanJoinsCost x.W_J.joinEdges.length +
      buildCSRFromBlockCost deg resT.2.2.2.length +
      buildCSRFromBlockCost deg resJ.2.2.2.length + 500 ≤
      rocLiftBagPhase1Cost jN jM deg x.W_J.encode.length := by
    unfold rocLiftBagPhase1Cost rocBuildVOwnerCost rocBuildEdgeMetaCost
      rocScanAllBranchesCost rocScanAllTreesCost rocScanJoinsCost
      buildCSRFromBlockCost adjBuildCost markUsedCost pushPairCost
    have hmax : max 50 60 = 60 := by decide
    rw [hmax]
    have hje_enc : (encList x.W_J.joinEdges).length = 1 + x.W_J.joinEdges.length := by simp [encList]; wr_omega
    wr_omega
  sep_step -- return tasksHdr
  all_goals
    try dsimp only [voIn]
    try dsimp only [emIn]
    try dsimp only [sbIn]
    try dsimp only [stIn]
    try dsimp only [sjIn]
    try dsimp only [rocPhase1ScrSize]
    try wr_omega
    try exact List.length_replicate
    try exact hScan
    try exact hvOwn_priv
    try exact hbr_lt
    try exact hbr_disj
    try exact heSup_0
    try exact heSup_ne
    try exact htr_lt
    try exact hje_lt
    try exact hvPres.2.1
    try exact htPres.1
    try exact htrPairs_lt
    try exact hjnPairs_lt
    try exact usedStateValid_nil deg
    try (simp only [List.length_nil, List.length_replicate, List.length_append, Nat.zero_add]; wr_omega)
    try (rw [hstart_tr]; wr_omega)
    try (rw [hstart_jn]; wr_omega)
    try (have : (encList x.W_J.joinEdges).length = 1 + x.W_J.joinEdges.length := by simp [encList]; wr_omega
         wr_omega)
    try (simp only [List.length_replicate, hdeg_eq, hjN_eq, hjM_eq]; push_cast; wr_omega)

end MinorDecomp
