module

public import MinorDecomp.Dyn.WramRefineDriverDfsBridge

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# The blockage search stage of `refRefine`

Step 2 of `refRefine` runs the blockage search from the appendices of the prefix `W`.
The graft then needs the explored nodes and the blockages, with their numbers
`nExp` and `nBlk`.

The search loop `refLazyProfileDFS` returns `nExp`, but its specification gives back the three
result words `pRes` as a block, so the number `nBlk` of blockages is lost. This file has a copy of
its loop, `refDfsLoop`, that writes the first state into `pRes` and keeps `pRes = [top, nExp, nBlk]`
as an invariant, so the post gives `pRes = [0, nExp, nBlk]`. It calls the search step
`refLazyDfsStep` unchanged.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD
open scoped Classical

universe u

section RefDfsLoop

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- The loop of the blockage search, as `refLazyProfileDFS`, with `pRes` set to the first
state at the start. -/
wram_def refDfsLoop (stepP : ℕ)
    (pCfg, pStack, top0, pExp, nExp0, pBlk, nBlk0, pRes, pScr) {
  mem[pRes] := top0
  mem[pRes + 1] := nExp0
  mem[pRes + 2] := nBlk0
  top := top0
  nExp := nExp0
  nBlk := nBlk0
  while 0 < top {
    _r := stepP(pCfg, pStack, top, pExp, nExp, pBlk, nBlk, pRes, pScr)
    top := mem[pRes]
    nExp := mem[pRes + 1]
    nBlk := mem[pRes + 2]
  }
  return nExp
}

/-- Specification of `refDfsLoop`: as `refLazyProfileDFSSpec`, but the post keeps the result
words `pRes = [0, nExp, nBlk]` of the last state. -/
def refDfsLoopSpec (ws : ℕ) : Spec (RefLazyDFSIn V) where
  pre := (refLazyProfileDFSSpec (V := V) ws).pre
  post := fun d args nExpOut =>
    ⨆ (pCfg : ℕ) (pStack : ℕ) (pExp : ℕ) (pBlk : ℕ) (pRes : ℕ) (pScr : ℕ)
      (stF : RefLazyDfsState),
      ⌜args = [pCfg, pStack, d.st0.dfs.top, pExp, d.st0.dfs.nExp, pBlk, d.st0.dfs.nBlk, pRes,
          pScr] ∧
        stF.dfs.top = 0 ∧ nExpOut = stF.dfs.nExp ∧ (∃ rem, d.Inv stF rem)⌝ *
      RefDfsROHeap pCfg d.addrs d.ro *
      Assn.list d.addrs.pProfFlat stF.profFlat *
      Assn.list pStack stF.dfs.stack * Assn.list pExp stF.dfs.explored *
      Assn.list pBlk stF.dfs.blocks * Assn.list pRes [0, stF.dfs.nExp, stF.dfs.nBlk] *
      Assn.block pScr (2 * d.ro.B)

set_option maxHeartbeats 1000000 in
theorem refDfsLoop_meets {ws : ℕ} {prog : Program} {f stepP : ℕ} {Kstep : ℕ}
    (hf : prog.procs[f]? = some (refDfsLoop stepP))
    (hstep : Meets ws prog stepP ((refLazyDfsStepSpec (V := V) ws).withCost fun d _ =>
      Kstep * refComputeProfCost d.ro.c d.ro.ell)) :
    Meets ws prog f ((refDfsLoopSpec (V := V) ws).withCost fun d _ =>
      d.maxSteps * (Kstep * refComputeProfCost d.ro.c d.ro.ell + 50) + 60) := by
  sep_enter d with h1_ws hpRes_ws hinv0 hnext
  sep_apply (block_three_split_dfs pRes)
  sep_words
  wr_set stepC := Kstep * refComputeProfCost d.ro.c d.ro.ell + 50 with hsc_def
  have hpRes_1 : pRes + 1 < 2 ^ ws := by wr_omega
  have hpRes_2 : pRes + 2 < 2 ^ ws := by wr_omega
  sep_step -- mem[pRes] := top0
  sep_step -- mem[pRes + 1] := nExp0
  sep_step -- mem[pRes + 2] := nBlk0
  sep_step -- top := top0
  sep_step -- nExp := nExp0
  sep_step -- nBlk := nBlk0
  sep_while (fun s : RefLazyDfsState × ℕ × ℕ =>
    (⟨[pCfg, pStack, d.st0.dfs.top, pExp, d.st0.dfs.nExp, pBlk, d.st0.dfs.nBlk, pRes, pScr,
        s.1.dfs.top, s.1.dfs.nExp, s.1.dfs.nBlk, s.2.2],
      d.Inv s.1 s.2.1,
      s.2.1 * stepC + 12,
      [RefDfsROHeap pCfg d.addrs d.ro, Assn.list d.addrs.pProfFlat s.1.profFlat,
       Assn.list pStack s.1.dfs.stack, Assn.list pExp s.1.dfs.explored,
       Assn.list pBlk s.1.dfs.blocks,
       Assn.list pRes [s.1.dfs.top, s.1.dfs.nExp, s.1.dfs.nBlk],
       Assn.block pScr (2 * d.ro.B)]⟩ : SInv))
    (fun s => s.2.1)
    from (d.st0, d.maxSteps, 0) with ⟨st, rem, r0⟩
  · obtain ⟨hrem_pos, x, y, hspre, hinv'⟩ := hnext st rem hcond hinv
    have hrem_split : (rem : ℤ) * (stepC : ℤ) =
        ((rem - 1 : ℕ) : ℤ) * (stepC : ℤ) + (stepC : ℤ) := by
      have h1 : rem = (rem - 1) + 1 := by wr_omega
      calc (rem : ℤ) * (stepC : ℤ) = (((rem - 1) + 1 : ℕ) : ℤ) * (stepC : ℤ) := by rw [← h1]
        _ = ((rem - 1 : ℕ) : ℤ) * (stepC : ℤ) + (stepC : ℤ) := by push_cast; ring
    sep_apply (Assn.list_le_block (a := pRes) (l := [st.dfs.top, st.dfs.nExp, st.dfs.nBlk])
      (n := 3) rfl)
    sep_step from (⟨d.G, d.VG, d.X, d.AT, d.hAT, d.Tpref, d.hpref, d.repMap, d.nid, d.qsOf,
      d.ro, d.addrs, st, x, y⟩ : RefLazyDfsStepIn V)
    wr_set st' := refLazyDfsStepModel d.X d.AT d.hAT d.nid d.ro x y st
    sep_step; (try subst top_1); (try subst top)
    sep_step; (try subst nExp_1); (try subst nExp)
    sep_step; (try subst nBlk)
    refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ (st', rem - 1, _r)) le_rfl)
    have hcr : ((rem - 1 : ℕ) : ℤ) * (stepC : ℤ) + 12 ≤
        (rem : ℤ) * (stepC : ℤ) + 12 - 4 - ((Kstep * refComputeProfCost d.ro.c d.ro.ell : ℕ) : ℤ) -
          26 := by
      rw [hrem_split, hsc_def]; push_cast; wr_omega
    have hlt : rem - 1 < rem := by wr_omega
    have h1 : ($ ((rem : ℤ) * (stepC : ℤ) + 12 - 4 -
          ((Kstep * refComputeProfCost d.ro.c d.ro.ell : ℕ) : ℤ) - 26) : Assn) ≤
        ($ (((rem - 1 : ℕ) : ℤ) * (stepC : ℤ) + 12) : Assn) * Assn.gc := by
      rw [show ((rem : ℤ) * (stepC : ℤ) + 12 - 4 -
            ((Kstep * refComputeProfCost d.ro.c d.ro.ell : ℕ) : ℤ) - 26) =
          (((rem - 1 : ℕ) : ℤ) * (stepC : ℤ) + 12) +
            (((rem : ℤ) * (stepC : ℤ) + 12 - 4 -
              ((Kstep * refComputeProfCost d.ro.c d.ro.ell : ℕ) : ℤ) - 26) -
              (((rem - 1 : ℕ) : ℤ) * (stepC : ℤ) + 12)) by ring]
      rw [Assn.credits_add]
      exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (by wr_omega))
    calc _ ≤ ($ (((rem - 1 : ℕ) : ℤ) * (stepC : ℤ) + 12) * Assn.gc) * _ :=
          Assn.mul_le_mul_of_le h1 le_rfl
      _ = (⌜rem - 1 < rem⌝ * (⌜argRegs [pCfg, pStack, d.st0.dfs.top, pExp, d.st0.dfs.nExp, pBlk,
            d.st0.dfs.nBlk, pRes, pScr, st'.dfs.top, st'.dfs.nExp, st'.dfs.nBlk, _r] =
            argRegs [pCfg, pStack, d.st0.dfs.top, pExp, d.st0.dfs.nExp, pBlk, d.st0.dfs.nBlk,
            pRes, pScr, st'.dfs.top, st'.dfs.nExp, st'.dfs.nBlk, _r] ∧ d.Inv st' (rem - 1)⌝ *
            $ (((rem - 1 : ℕ) : ℤ) * (stepC : ℤ) + 12) * _)) * Assn.gc := by
          simp only [hlt, hinv', true_and, Assn.pure_true, one_mul]; ac_rfl
  · have htop0 : st.dfs.top = 0 := by wr_omega
    have hex_rem : ∃ r, d.Inv st r := ⟨rem, hinv⟩
    rw [htop0]
    sep_step -- return nExp

/-- `refDfsLoop` meets `refDfsLoopSpec` with cost `O(maxSteps * refComputeProfCost c ell + 1)`,
the cost of the search loop, with one constant for every type of nodes, word size and program, for a
step with the given constant `Kst`. -/
theorem refDfsLoop_meetsO (Kst : ℕ) :
    ∃ K, ∀ {ws : ℕ} {prog : Program} {f stepP : ℕ},
      prog.procs[f]? = some (refDfsLoop stepP) →
      (∀ (V : Type u) [Fintype V] [DecidableEq V],
        Meets ws prog stepP ((refLazyDfsStepSpec (V := V) ws).withCost
          fun d _ => Kst * refComputeProfCost d.ro.c d.ro.ell)) →
      ∀ (V : Type u) [Fintype V] [DecidableEq V],
        Meets ws prog f ((refDfsLoopSpec (V := V) ws).withCost fun d _ =>
          K * (d.maxSteps * refComputeProfCost d.ro.c d.ro.ell + 1)) := by
  refine ⟨Kst + 110, fun hf hstep V _ _ =>
    (refDfsLoop_meets hf (hstep V)).withCost_mono fun d _ => ?_⟩
  have hpos : 1 ≤ refComputeProfCost d.ro.c d.ro.ell := by
    unfold refComputeProfCost; dsimp only; wr_omega
  have h1 : d.maxSteps * (Kst * refComputeProfCost d.ro.c d.ro.ell + 50) ≤
      (Kst + 50) * (d.maxSteps * refComputeProfCost d.ro.c d.ro.ell) := by
    have : d.maxSteps * (Kst * refComputeProfCost d.ro.c d.ro.ell + 50) ≤
        d.maxSteps * ((Kst + 50) * refComputeProfCost d.ro.c d.ro.ell) :=
      Nat.mul_le_mul_left d.maxSteps (by wr_nlinarith)
    have h2 : d.maxSteps * ((Kst + 50) * refComputeProfCost d.ro.c d.ro.ell) =
        (Kst + 50) * (d.maxSteps * refComputeProfCost d.ro.c d.ro.ell) := by ring
    wr_omega
  wr_nlinarith

end RefDfsLoop

/-! ## The stage -/

section RefDfsStage

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The blockage search stage. Writes the 16-word configuration of the search at `pCfg`, puts the
appendices `App(W)` (the first `nApp` words of the order at `pOrder`) on the stack, and runs
`refDfsLoop` from them with nothing explored. Returns the number of explored nodes. -/
wram_def refDfsStage (copyP loopP : ℕ)
    (c, ell, cap, B, scl, pPar, pLeft, pRight, pBagLen, pBag, pEdges, pClState, pInX, pProf,
     pOrder, nApp, pCfg, pStack, pExp, pBlk, pRes, pScr) {
  mv := c + ell + 1
  e := 2 + mv + mv * mv
  mem[pCfg] := c
  mem[pCfg + 1] := ell
  mem[pCfg + 2] := cap
  mem[pCfg + 3] := B
  mem[pCfg + 4] := scl
  mem[pCfg + 5] := e
  mem[pCfg + 6] := mv
  mem[pCfg + 7] := pPar
  mem[pCfg + 8] := pLeft
  mem[pCfg + 9] := pRight
  mem[pCfg + 10] := pBagLen
  mem[pCfg + 11] := pBag
  mem[pCfg + 12] := pEdges
  mem[pCfg + 13] := pClState
  mem[pCfg + 14] := pInX
  mem[pCfg + 15] := pProf
  _a := copyP(pOrder, pStack, nApp)
  nExp := loopP(pCfg, pStack, nApp, pExp, 0, pBlk, 0, pRes, pScr)
  return nExp
}

/-- The input of the blockage search stage: the data of the search, the list `A` of the
appendices of the prefix `Tpref`, the rest `rest` of the order list after them, and the profile
array `prof0` on entry. -/
structure RefDfsStageIn (V : Type*) [Fintype V] [DecidableEq V] where
  G : SimpleGraph ℕ
  VG : Finset ℕ
  X : Finset ℕ
  AT : AnnotatedTD V
  hAT : AT.IsAnnotatedTD G VG
  Tpref : Finset V
  hpref : AT.tree.IsPrefix Tpref
  repMap : V → ClosureState
  nid : V → ℕ
  qsOf : V → List (ℕ × FinGraph)
  ro : RefDfsROData
  addrs : RefDfsAddrs
  A : List V
  rest : List ℕ
  prof0 : List ℕ

/-- The state `st` at the end of the search: the explored nodes `EV` are the reached nodes
(`refDfsReach`), the blockages found `BV` are the blockages, the arrays list them by their
names, and the profile rows of the prefix and of the explored nodes are valid. -/
def RefDfsDone (G : SimpleGraph ℕ) (VG X : Finset ℕ) (AT : AnnotatedTD V) (Tpref : Finset V)
    (nid : V → ℕ) (ro : RefDfsROData) (st : RefLazyDfsState) : Prop :=
  ∃ EV BV : List V, EV.Nodup ∧ BV.Nodup ∧
    (∀ y, y ∈ EV ↔ y ∈ refDfsReach G VG X AT Tpref) ∧
    (∀ y, y ∈ BV ↔ y ∈ blockages G VG AT.toRootedTD Tpref X) ∧
    st.dfs.nExp = EV.length ∧ st.dfs.nBlk = BV.length ∧
    st.dfs.explored.take EV.length = EV.map nid ∧ st.dfs.blocks.take BV.length = BV.map nid ∧
    st.dfs.stack.length = ro.cap ∧ st.dfs.explored.length = ro.cap ∧
    st.dfs.blocks.length = ro.cap ∧ st.profFlat.length = ro.cap * (ro.B * ro.B) ∧
    ∀ x, x ∈ Tpref ∨ x ∈ EV → ProfRowValid G VG X AT ro.B st.profFlat nid x

/-- The read-only arrays of the search, without the configuration. -/
def refDfsROArrays (a : RefDfsAddrs) (ro : RefDfsROData) : Assn :=
  Assn.list a.pPar ro.parList * Assn.list a.pLeft ro.leftList *
    Assn.list a.pRight ro.rightList * Assn.list a.pBagLen ro.blList *
    Assn.list a.pBag ro.bagFlat * Assn.list a.pEdges ro.edgesFlat *
    Assn.list a.pClState ro.clStateFlat * Assn.list a.pInX ro.inX

/-- Specification of `refDfsStage`. -/
def refDfsStageSpec (ws : ℕ) : Spec (RefDfsStageIn V) where
  pre := fun d args =>
    ⨆ (pOrder : ℕ) (pCfg : ℕ) (pStack : ℕ) (pExp : ℕ) (pBlk : ℕ) (pRes : ℕ) (pScr : ℕ),
      ⌜args = [d.ro.c, d.ro.ell, d.ro.cap, d.ro.B, d.ro.S_cl, d.addrs.pPar, d.addrs.pLeft,
          d.addrs.pRight, d.addrs.pBagLen, d.addrs.pBag, d.addrs.pEdges, d.addrs.pClState,
          d.addrs.pInX, d.addrs.pProfFlat, pOrder, d.A.length, pCfg, pStack, pExp, pBlk, pRes,
          pScr] ∧
        RefDfsROValid ws d.G d.VG d.X d.AT d.hAT d.Tpref d.repMap d.nid d.qsOf d.ro ∧
        d.Tpref.Nonempty ∧ d.A.Nodup ∧ (∀ a, a ∈ d.A ↔ a ∈ d.AT.tree.appendices d.Tpref) ∧
        d.prof0.length = d.ro.cap * (d.ro.B * d.ro.B) ∧
        (∀ x ∈ d.Tpref, ProfRowValid d.G d.VG d.X d.AT d.ro.B d.prof0 d.nid x) ∧
        pCfg + 16 < 2 ^ ws ∧ pRes + 3 < 2 ^ ws⌝ *
      refDfsROArrays d.addrs d.ro * Assn.block pCfg 16 *
      Assn.list d.addrs.pProfFlat d.prof0 * Assn.list pOrder (d.A.map d.nid ++ d.rest) *
      Assn.block pStack d.ro.cap * Assn.block pExp d.ro.cap * Assn.block pBlk d.ro.cap *
      Assn.block pRes 3 * Assn.block pScr (2 * d.ro.B)
  post := fun d args r =>
    ⨆ (pOrder : ℕ) (pCfg : ℕ) (pStack : ℕ) (pExp : ℕ) (pBlk : ℕ) (pRes : ℕ) (pScr : ℕ)
      (stF : RefLazyDfsState),
      ⌜args = [d.ro.c, d.ro.ell, d.ro.cap, d.ro.B, d.ro.S_cl, d.addrs.pPar, d.addrs.pLeft,
          d.addrs.pRight, d.addrs.pBagLen, d.addrs.pBag, d.addrs.pEdges, d.addrs.pClState,
          d.addrs.pInX, d.addrs.pProfFlat, pOrder, d.A.length, pCfg, pStack, pExp, pBlk, pRes,
          pScr] ∧ r = stF.dfs.nExp ∧ stF.dfs.top = 0 ∧
        RefDfsDone d.G d.VG d.X d.AT d.Tpref d.nid d.ro stF⌝ *
      refDfsROArrays d.addrs d.ro * Assn.list pCfg (refDfsCfgList d.ro d.addrs) *
      Assn.list d.addrs.pProfFlat stF.profFlat * Assn.list pOrder (d.A.map d.nid ++ d.rest) *
      Assn.list pStack stF.dfs.stack * Assn.list pExp stF.dfs.explored *
      Assn.list pBlk stF.dfs.blocks * Assn.list pRes [0, stF.dfs.nExp, stF.dfs.nBlk] *
      Assn.block pScr (2 * d.ro.B)

/-- A block of 16 cells is 16 cells with any contents. -/
lemma refBlock16 (p : ℕ) :
    Assn.block p 16 =
      (⨆ v, p ↦ v) * (⨆ v, p + 1 ↦ v) * (⨆ v, p + 2 ↦ v) * (⨆ v, p + 3 ↦ v) *
      (⨆ v, p + 4 ↦ v) * (⨆ v, p + 5 ↦ v) * (⨆ v, p + 6 ↦ v) * (⨆ v, p + 7 ↦ v) *
      (⨆ v, p + 8 ↦ v) * (⨆ v, p + 9 ↦ v) * (⨆ v, p + 10 ↦ v) * (⨆ v, p + 11 ↦ v) *
      (⨆ v, p + 12 ↦ v) * (⨆ v, p + 13 ↦ v) * (⨆ v, p + 14 ↦ v) * (⨆ v, p + 15 ↦ v) := by
  have h16 : (16 : ℕ) = ((((((((((((((1 + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) +
      1) + 1) + 1) + 1) + 1) + 1 := rfl
  conv_lhs => rw [h16]
  simp only [Assn.block_add, block_one_lb]

/-- The 16 cells of the configuration of the search, in the order of `refDfsCfgList`, form its list.
-/
lemma refDfsCells16 (p : ℕ) (ro : RefDfsROData) (a : RefDfsAddrs) :
    (p ↦ ro.c) * (p + 1 ↦ ro.ell) * (p + 2 ↦ ro.cap) * (p + 3 ↦ ro.B) * (p + 4 ↦ ro.S_cl) *
      (p + 5 ↦ 2 + (ro.c + ro.ell + 1) + (ro.c + ro.ell + 1) * (ro.c + ro.ell + 1)) *
      (p + 6 ↦ ro.c + ro.ell + 1) * (p + 7 ↦ a.pPar) * (p + 8 ↦ a.pLeft) *
      (p + 9 ↦ a.pRight) * (p + 10 ↦ a.pBagLen) * (p + 11 ↦ a.pBag) * (p + 12 ↦ a.pEdges) *
      (p + 13 ↦ a.pClState) * (p + 14 ↦ a.pInX) * (p + 15 ↦ a.pProfFlat) =
    Assn.list p (refDfsCfgList ro a) := by
  simp [refDfsCfgList, Assn.list, mul_assoc, RefDfsROData.E_cl, RefDfsROData.M_cl, clEntryWords,
    clMaxVerts]

/-- A block is a list of its length with any contents. -/
lemma refBlock_eq_iSup (p n : ℕ) :
    Assn.block p n = ⨆ l : List ℕ, ⌜l.length = n⌝ * Assn.list p l := rfl

set_option maxHeartbeats 1000000 in
theorem refDfsStage_meets {ws : ℕ} {prog : Program} {f copyP loopP : ℕ} {Kcopy Kloop : ℕ}
    (hf : prog.procs[f]? = some (refDfsStage copyP loopP))
    (hcopy : Meets ws prog copyP ((copySpec ws).withCost fun x _ => Kcopy * (x.1.length + 1)))
    (hloop : Meets ws prog loopP ((refDfsLoopSpec (V := V) ws).withCost fun d _ =>
      Kloop * (d.maxSteps * refComputeProfCost d.ro.c d.ro.ell + 1))) :
    Meets ws prog f ((refDfsStageSpec (V := V) ws).withCost fun d _ =>
      Kloop * ((refDfsReach d.G d.VG d.X d.AT d.Tpref).card *
        refComputeProfCost d.ro.c d.ro.ell + 1) + Kcopy * (d.A.length + 1) + 200) := by
  sep_enter d with hRO hne hAnd hAmem hplen hprof hpC hpR
  unfold refDfsROArrays
  sep_words
  have hRO' := hRO
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hinj, hnidlt, -⟩ := hRO'
  have hcap1 : 1 ≤ d.ro.cap := by
    obtain ⟨v, -⟩ := hne
    have := hnidlt v
    wr_omega
  have hAlen : d.A.length ≤ d.ro.cap := by
    have hnd : (d.A.map d.nid).Nodup := hAnd.map hinj
    have hsub : (d.A.map d.nid).toFinset ⊆ Finset.range d.ro.cap := by
      intro x hx
      simp only [List.mem_toFinset, List.mem_map] at hx
      obtain ⟨a, -, rfl⟩ := hx
      exact Finset.mem_range.mpr (hnidlt a)
    have := Finset.card_le_card hsub
    rwa [List.toFinset_card_of_nodup hnd, List.length_map, Finset.card_range] at this
  have hEle : 2 + (d.ro.c + d.ro.ell + 1) + (d.ro.c + d.ro.ell + 1) * (d.ro.c + d.ro.ell + 1) <
      2 ^ ws := by
    have h1 : clEntryWords d.ro.c d.ro.ell ≤ clStateRowWords d.ro.c d.ro.ell := by
      unfold clStateRowWords
      have := Nat.le_mul_of_pos_left (clEntryWords d.ro.c d.ro.ell)
        (clMaxStates_pos d.ro.c d.ro.ell)
      wr_omega
    have h2 : clEntryWords d.ro.c d.ro.ell =
        2 + (d.ro.c + d.ro.ell + 1) + (d.ro.c + d.ro.ell + 1) * (d.ro.c + d.ro.ell + 1) := rfl
    have h3 : d.ro.S_cl = clStateRowWords d.ro.c d.ro.ell := rfl
    wr_omega
  sep_apply refBlock16 pCfg
  sep_step -- mv
  subst hmv
  sep_step -- e
  subst he
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_apply (refDfsCells16 pCfg d.ro d.addrs)
  -- The stack: the appendices first, with `copy`.
  sep_apply (show Assn.block pStack d.ro.cap = Assn.block pStack d.A.length *
      Assn.block (pStack + d.A.length) (d.ro.cap - d.A.length) by
    rw [← Assn.block_add, Nat.add_sub_cancel' hAlen])
  sep_apply (refBlock_eq_iSup pStack d.A.length)
  sep_apply (Assn.list_append pOrder (d.A.map d.nid) d.rest)
  have hml : (d.A.map d.nid).length = d.A.length := List.length_map _
  rw [hml]
  sep_step from ((d.A.map d.nid, l) : List ℕ × List ℕ)
  clear h_3
  sep_apply (refBlock_eq_iSup (pStack + d.A.length) (d.ro.cap - d.A.length))
  rename' l_1 => l2, h_1 => hl2
  sep_apply (refBlock_eq_iSup pExp d.ro.cap)
  rename' l_1 => le, h_1 => hle
  sep_apply (refBlock_eq_iSup pBlk d.ro.cap)
  rename' l_1 => lb, h_1 => hlb
  sep_apply (show Assn.list pOrder (d.A.map d.nid) * Assn.list (pOrder + d.A.length) d.rest =
      Assn.list pOrder (d.A.map d.nid ++ d.rest) by rw [Assn.list_append, hml])
  sep_apply (show Assn.list pStack (d.A.map d.nid) * Assn.list (pStack + d.A.length) l2 =
      Assn.list pStack (d.A.map d.nid ++ l2) by rw [Assn.list_append, hml])
  sep_apply (show Assn.list pCfg (refDfsCfgList d.ro d.addrs) *
      Assn.list d.addrs.pPar d.ro.parList * Assn.list d.addrs.pLeft d.ro.leftList *
      Assn.list d.addrs.pRight d.ro.rightList * Assn.list d.addrs.pBagLen d.ro.blList *
      Assn.list d.addrs.pBag d.ro.bagFlat * Assn.list d.addrs.pEdges d.ro.edgesFlat *
      Assn.list d.addrs.pClState d.ro.clStateFlat * Assn.list d.addrs.pInX d.ro.inX =
      RefDfsROHeap pCfg d.addrs d.ro by rw [RefDfsROHeap_def])
  have hslen : (d.A.map d.nid ++ l2).length = d.ro.cap := by
    rw [List.length_append, hml, hl2]; wr_omega
  have hinit := refDfsInv_init (G := d.G) (VG := d.VG) (X := d.X) (AT := d.AT) d.hpref hne
    (nid := d.nid) (ro := d.ro) hAnd hAmem (stack := d.A.map d.nid ++ l2)
    (by rw [List.take_left' hml]) hslen hle hlb hplen hprof
  have hstep : ∀ (st : RefLazyDfsState) (rem : ℕ), 0 < st.dfs.top →
      RefDfsInv d.G d.VG d.X d.AT d.Tpref d.nid d.ro st rem →
      0 < rem ∧ ∃ x y : V,
        RefLazyDfsStepPre ws ⟨d.G, d.VG, d.X, d.AT, d.hAT, d.Tpref, d.hpref, d.repMap, d.nid,
          d.qsOf, d.ro, d.addrs, st, x, y⟩ ∧
        RefDfsInv d.G d.VG d.X d.AT d.Tpref d.nid d.ro
          (refLazyDfsStepModel d.X d.AT d.hAT d.nid d.ro x y st) (rem - 1) :=
    fun st rem htop hinv => refDfsInv_step hne d.addrs hRO htop hinv
  sep_step from (⟨d.G, d.VG, d.X, d.AT, d.hAT, d.Tpref, d.hpref, d.repMap, d.nid, d.qsOf, d.ro,
    d.addrs, (refDfsReach d.G d.VG d.X d.AT d.Tpref).card,
    ⟨⟨d.A.map d.nid ++ l2, d.A.length, le, 0, lb, 0⟩, d.prof0⟩,
    RefDfsInv d.G d.VG d.X d.AT d.Tpref d.nid d.ro⟩ : RefLazyDFSIn V)
  rename' h_1 => htopF, h_3 => hinvF
  subst hnExp
  have hdone : RefDfsDone d.G d.VG d.X d.AT d.Tpref d.nid d.ro stF := by
    obtain ⟨rem, hinv⟩ := hinvF
    exact refDfsInv_final hinv htopF
  sep_apply (show RefDfsROHeap pCfg d.addrs d.ro =
      Assn.list pCfg (refDfsCfgList d.ro d.addrs) * refDfsROArrays d.addrs d.ro by
    rw [RefDfsROHeap_def, refDfsROArrays]; ac_rfl)
  sep_step

/-- The cost of the blockage search stage up to a constant: the reached nodes and the
appendices. -/
noncomputable def refDfsStageCost (d : RefDfsStageIn V) : ℕ :=
  (refDfsReach d.G d.VG d.X d.AT d.Tpref).card * refComputeProfCost d.ro.c d.ro.ell +
    d.A.length + 1

/-- `refDfsStage` meets `refDfsStageSpec` with cost `O(refDfsStageCost)`, with one constant for
every type of nodes, word size and program, for callees with the given constants `Kc` and
`Kl`. -/
theorem refDfsStage_meetsO (Kc Kl : ℕ) :
    ∃ K, ∀ {ws : ℕ} {prog : Program} {f copyP loopP : ℕ},
      prog.procs[f]? = some (refDfsStage copyP loopP) →
      Meets ws prog copyP ((copySpec ws).withCost fun x _ => Kc * (x.1.length + 1)) →
      (∀ (V : Type u) [Fintype V] [DecidableEq V],
        Meets ws prog loopP ((refDfsLoopSpec (V := V) ws).withCost fun d _ =>
          Kl * (d.maxSteps * refComputeProfCost d.ro.c d.ro.ell + 1))) →
      ∀ (V : Type u) [Fintype V] [DecidableEq V],
        Meets ws prog f ((refDfsStageSpec (V := V) ws).withCost fun d _ =>
          K * refDfsStageCost d) := by
  refine ⟨Kl + Kc + 200, fun hf hcopy hloop V _ _ =>
    (refDfsStage_meets hf hcopy (hloop V)).withCost_mono fun d _ => ?_⟩
  unfold refDfsStageCost
  wr_set R := (refDfsReach d.G d.VG d.X d.AT d.Tpref).card * refComputeProfCost d.ro.c d.ro.ell
  have h1 : Kl * (R + 1) ≤ Kl * (R + d.A.length + 1) := Nat.mul_le_mul_left _ (by wr_omega)
  have h2 : Kc * (d.A.length + 1) ≤ Kc * (R + d.A.length + 1) := Nat.mul_le_mul_left _ (by wr_omega)
  have h3 : 200 ≤ 200 * (R + d.A.length + 1) := by wr_omega
  have h4 : (Kl + Kc + 200) * (R + d.A.length + 1) =
      Kl * (R + d.A.length + 1) + Kc * (R + d.A.length + 1) + 200 * (R + d.A.length + 1) := by
    ring
  wr_omega

end RefDfsStage

end MinorDecomp.Dyn
