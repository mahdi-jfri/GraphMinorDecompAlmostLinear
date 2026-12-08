module

public import MinorDecomp.Drivers.SplitWallExtractProcOne
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Full branch-processing loop (`SplitWallExtractProcAll`)

Implements and verifies `weProcessAllBranches`, which iterates `weProcessOneBranch` over all
`2 * Q * Q` wall branches `u = 0 .. 2 * Q * Q - 1`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

/-- Process all `2 * Q * Q` wall branches `u = 0 .. 2 * Q * Q - 1`. -/
wram_def weProcessAllBranches (oneP : ℕ)
    (nWall, jPtr, bPtrs, tPtrs, incCntP, incEP, incSdP, incCP, medP,
     a1OffP, a1LenP, a2OffP, a2LenP, poolP, locIdP, gLocP, bfsBase, curP) {
  for u in 0 .. nWall {
    bPtr := mem[bPtrs + u]
    tPtr := mem[tPtrs + u]
    tmp := oneP(u, jPtr, bPtr, tPtr, incCntP, incEP, incSdP, incCP, medP,
                a1OffP, a1LenP, a2OffP, a2LenP, poolP, locIdP, gLocP, bfsBase, curP)
    bPtr := 0; tPtr := 0; tmp := 0
  }
  return 0
}

/-- Input bundle for `weProcessAllBranches`. -/
structure WeProcessAllInput where
  J : Graph
  Z : List ℕ
  R : ConcreteRow
  W_row : RowWitness
  Q : ℕ
  st : WeIncState
  joinIds : List ℕ
  c1Of : ℕ → ℕ
  c2Of : ℕ → ℕ
  meds : List ℕ
  arms : WeArmTables
  bStart : ℕ
  tStart : ℕ
  incTank0 : ℕ

/-- Specification of `weProcessAllBranches`. -/
def weProcessAllBranchesSpec (w : ℕ) : Spec WeProcessAllInput where
  pre := fun s args =>
    ⨆ (jPtr : ℕ) (bPtrs : ℕ) (tPtrs : ℕ)
      (incCntP : ℕ) (incEP : ℕ) (incSdP : ℕ) (incCP : ℕ) (medP : ℕ)
      (a1OffP : ℕ) (a1LenP : ℕ) (a2OffP : ℕ) (a2LenP : ℕ) (poolP : ℕ)
      (locIdP : ℕ) (gLocP : ℕ) (bfsBase : ℕ) (curP : ℕ),
      ⌜args = [2 * s.Q * s.Q, jPtr, bPtrs, tPtrs, incCntP, incEP, incSdP, incCP, medP,
          a1OffP, a1LenP, a2OffP, a2LenP, poolP, locIdP, gLocP, bfsBase, curP] ∧
        s.J.IsSimple ∧ 2 ≤ s.Q ∧ s.R.graph = grid (2 * s.Q) (2 * s.Q) ∧
        s.W_row.IsValid s.J s.Z s.R ∧
        WallEdgeRecInv s.J s.W_row s.Q (elemWallEdgePairs s.Q).length s.st s.joinIds s.c1Of s.c2Of ∧
        s.meds.length = 2 * s.Q * s.Q ∧
        s.arms.a1Off.length = 3 * s.Q * s.Q ∧ s.arms.a1Len.length = 3 * s.Q * s.Q ∧
        s.arms.a2Off.length = 3 * s.Q * s.Q ∧ s.arms.a2Len.length = 3 * s.Q * s.Q ∧
        s.arms.pool.length = 6 * s.J.n ∧
        jPtr + s.J.encode.length < 2 ^ w ∧
        gLocP + (2 + 2 * s.J.n) < 2 ^ w ∧
        bfsBase + 8 * s.J.n < 2 ^ w ∧
        s.incTank0 + (5 * s.J.n + 2 * s.Q * s.Q) < 2 ^ w ∧
        6 * s.J.n < 2 ^ w ∧ 8 * s.Q * s.Q < 2 ^ w ∧ s.J.n + 1 < 2 ^ w⌝ *
      Assn.list jPtr s.J.encode *
      Assn.list s.bStart (encLists s.W_row.branches) *
      Assn.list s.tStart (encLists s.W_row.branchTrees) *
      Assn.list bPtrs ((List.range s.W_row.branches.length).map (encListsOff s.bStart s.W_row.branches)) *
      Assn.list tPtrs ((List.range s.W_row.branchTrees.length).map (encListsOff s.tStart s.W_row.branchTrees)) *
      Assn.list incCntP s.st.incCnt *
      Assn.list incEP s.st.incE *
      Assn.list incSdP s.st.incSide *
      Assn.list incCP s.st.incC *
      Assn.list medP s.meds *
      Assn.list a1OffP s.arms.a1Off *
      Assn.list a1LenP s.arms.a1Len *
      Assn.list a2OffP s.arms.a2Off *
      Assn.list a2LenP s.arms.a2Len *
      Assn.list poolP s.arms.pool *
      Assn.list locIdP (List.replicate s.J.n 0) *
      Assn.block gLocP (2 + 2 * s.J.n) *
      Assn.block bfsBase (8 * s.J.n) *
      (curP ↦ 0) * (curP + 1 ↦ s.incTank0) *
      Assn.tank s.incTank0 (5 * s.J.n + 2 * s.Q * s.Q)
  post := fun s args ret =>
    ⨆ (jPtr : ℕ) (bPtrs : ℕ) (tPtrs : ℕ)
      (incCntP : ℕ) (incEP : ℕ) (incSdP : ℕ) (incCP : ℕ) (medP : ℕ)
      (a1OffP : ℕ) (a1LenP : ℕ) (a2OffP : ℕ) (a2LenP : ℕ) (poolP : ℕ)
      (locIdP : ℕ) (gLocP : ℕ) (bfsBase : ℕ) (curP : ℕ)
      (meds' : List ℕ) (a1Off' : List ℕ) (a1Len' : List ℕ) (a2Off' : List ℕ) (a2Len' : List ℕ)
      (pool' : List ℕ) (poolPos' : ℕ),
      let arms' : WeArmTables := ⟨a1Off', a1Len', a2Off', a2Len', pool'⟩
      ⌜args = [2 * s.Q * s.Q, jPtr, bPtrs, tPtrs, incCntP, incEP, incSdP, incCP, medP,
          a1OffP, a1LenP, a2OffP, a2LenP, poolP, locIdP, gLocP, bfsBase, curP] ∧
        ret = 0 ∧
        meds'.length = 2 * s.Q * s.Q ∧
        a1Off'.length = 3 * s.Q * s.Q ∧ a1Len'.length = 3 * s.Q * s.Q ∧
        a2Off'.length = 3 * s.Q * s.Q ∧ a2Len'.length = 3 * s.Q * s.Q ∧
        pool'.length = 6 * s.J.n ∧ poolPos' ≤ 6 * s.J.n ∧
        ∀ u < 2 * s.Q * s.Q,
          BranchSlotOk s.J s.W_row s.Q u s.st s.c1Of s.c2Of (meds'.getD u 0) arms' poolPos'⌝ *
      Assn.list jPtr s.J.encode *
      Assn.list s.bStart (encLists s.W_row.branches) *
      Assn.list s.tStart (encLists s.W_row.branchTrees) *
      Assn.list bPtrs ((List.range s.W_row.branches.length).map (encListsOff s.bStart s.W_row.branches)) *
      Assn.list tPtrs ((List.range s.W_row.branchTrees.length).map (encListsOff s.tStart s.W_row.branchTrees)) *
      Assn.list incCntP s.st.incCnt *
      Assn.list incEP s.st.incE *
      Assn.list incSdP s.st.incSide *
      Assn.list incCP s.st.incC *
      Assn.list medP meds' *
      Assn.list a1OffP a1Off' *
      Assn.list a1LenP a1Len' *
      Assn.list a2OffP a2Off' *
      Assn.list a2LenP a2Len' *
      Assn.list poolP pool' *
      Assn.list locIdP (List.replicate s.J.n 0) *
      Assn.block gLocP (2 + 2 * s.J.n) *
      Assn.block bfsBase (8 * s.J.n) *
      Assn.block curP 2 *
      Assn.block s.incTank0 (5 * s.J.n + 2 * s.Q * s.Q)

private abbrev weProcAllNames : List String :=
  ["nWall", "jPtr", "bPtrs", "tPtrs", "incCntP", "incEP", "incSdP", "incCP", "medP",
   "a1OffP", "a1LenP", "a2OffP", "a2LenP", "poolP", "locIdP", "gLocP", "bfsBase", "curP",
   "u", "bPtr", "tPtr", "tmp"]

private lemma pa_se_of_prod_eq {w : ℕ} {p : Program} {names : List String} {l : List ℕ}
    {c : ℤ} {Hs₁ Hs₂ : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : Hs₁.prod = Hs₂.prod) (hse : SE w p names l c Hs₂ s Q) :
    SE w p names l c Hs₁ s Q := by
  unfold SE at *; rwa [h]

private lemma pa_prod_19 {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 A17 A18 A19 : Assn} :
    [A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12, A13, A14, A15, A16, A17, A18, A19].prod =
    A1 * A2 * A3 * A4 * A5 * A6 * A7 * A8 * A9 * A10 * A11 * A12 * A13 * A14 * A15 * A16 * A17 * A18 * A19 := by
  simp only [List.prod_cons, List.prod_nil, mul_one, mul_assoc]

private lemma pa_prod_20 {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 A17 A18 A19 A20 : Assn} :
    [A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12, A13, A14, A15, A16, A17, A18, A19, A20].prod =
    A1 * A2 * A3 * A4 * A5 * A6 * A7 * A8 * A9 * A10 * A11 * A12 * A13 * A14 * A15 * A16 * A17 * A18 * A19 * A20 := by
  simp only [List.prod_cons, List.prod_nil, mul_one, mul_assoc]

private lemma pa_pure_19 {P : Prop} {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 A17 A18 A19 : Assn} :
    ⌜P⌝ * A1 * A2 * A3 * A4 * A5 * A6 * A7 * A8 * A9 * A10 * A11 * A12 * A13 * A14 * A15 * A16 * A17 * A18 * A19 =
    ⌜P⌝ * (A1 * A2 * A3 * A4 * A5 * A6 * A7 * A8 * A9 * A10 * A11 * A12 * A13 * A14 * A15 * A16 * A17 * A18 * A19) := by
  simp only [mul_assoc]

private lemma pa_pure_20 {P : Prop} {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 A17 A18 A19 A20 : Assn} :
    ⌜P⌝ * A1 * A2 * A3 * A4 * A5 * A6 * A7 * A8 * A9 * A10 * A11 * A12 * A13 * A14 * A15 * A16 * A17 * A18 * A19 * A20 =
    ⌜P⌝ * (A1 * A2 * A3 * A4 * A5 * A6 * A7 * A8 * A9 * A10 * A11 * A12 * A13 * A14 * A15 * A16 * A17 * A18 * A19 * A20) := by
  simp only [mul_assoc]

private lemma pa_chunk_call {A1 A2 A3 A4 A5 A6 A7 A8 A9 : List Assn} :
    (A1 ++ A2 ++ A3 ++ A4 ++ A5 ++ A6 ++ A7 ++ A8 ++ A9).prod =
    ((A2 ++ A4 ++ A6 ++ A8).prod :: (A1 ++ A3 ++ A5 ++ A7 ++ A9)).prod := by
  simp only [List.prod_cons, List.prod_append]; ac_rfl

/-- Framed direct `SE.call_seq` helper for `oneP` inside `weProcessAllBranches`. -/
private lemma weProcAll_one_call {w : ℕ} {p : Program} {oneP Kinc : ℕ}
    (hone : Meets w p oneP ((weProcessOneBranchSpec w).withCost fun s _ =>
      (2 * Kinc + 1500) * ((s.W_row.branches.getD s.u []).length + 1) + 1350))
    {oneIn : WeProcessBranchInput}
    {nWall jPtr bPtr tPtr bPtrs tPtrs incCntP incEP incSdP incCP medP
     a1OffP a1LenP a2OffP a2LenP poolP locIdP gLocP bfsBase curP : ℕ}
    {budget : ℤ} {F : Assn} {rest : Stmt} {Q : Outcome → Regs → Assn}
    (hJ : oneIn.J.IsSimple) (hQ : 2 ≤ oneIn.Q) (hRg : oneIn.R.graph = grid (2 * oneIn.Q) (2 * oneIn.Q))
    (hW : oneIn.W_row.IsValid oneIn.J oneIn.Z oneIn.R) (hu : oneIn.u < 2 * oneIn.Q * oneIn.Q)
    (hinv : WallEdgeRecInv oneIn.J oneIn.W_row oneIn.Q (elemWallEdgePairs oneIn.Q).length
      oneIn.st oneIn.joinIds oneIn.c1Of oneIn.c2Of)
    (hmedL : oneIn.meds.length = 2 * oneIn.Q * oneIn.Q)
    (ha1O : oneIn.arms.a1Off.length = 3 * oneIn.Q * oneIn.Q)
    (ha1L : oneIn.arms.a1Len.length = 3 * oneIn.Q * oneIn.Q)
    (ha2O : oneIn.arms.a2Off.length = 3 * oneIn.Q * oneIn.Q)
    (ha2L : oneIn.arms.a2Len.length = 3 * oneIn.Q * oneIn.Q)
    (hpoolB : oneIn.poolPos + 6 * (oneIn.W_row.branches.getD oneIn.u []).length ≤ oneIn.arms.pool.length)
    (hneed : (oneIn.W_row.branches.getD oneIn.u []).length + 1 +
      ((oneIn.W_row.branchTrees.getD oneIn.u []).length + (oneIn.W_row.branchTrees.getD oneIn.u []).length) +
      ((oneIn.W_row.branchTrees.getD oneIn.u []).length + (oneIn.W_row.branchTrees.getD oneIn.u []).length) ≤
      oneIn.incRem)
    (hjFit : jPtr + oneIn.J.encode.length < 2 ^ w)
    (hgFit : gLocP + (2 + 2 * oneIn.J.n) < 2 ^ w)
    (hbfsFit : bfsBase + 8 * oneIn.J.n < 2 ^ w)
    (hincFit : oneIn.incH + oneIn.incRem < 2 ^ w)
    (hpoolF : oneIn.arms.pool.length < 2 ^ w)
    (h8Q : 8 * oneIn.Q * oneIn.Q < 2 ^ w)
    (hnFit : oneIn.J.n + 1 < 2 ^ w)
    (hcont : ∀ (med poolPos' used : ℕ) (a1Off' a1Len' a2Off' a2Len' pool' : List ℕ),
      let B := oneIn.W_row.branches.getD oneIn.u []
      let T := oneIn.W_row.branchTrees.getD oneIn.u []
      let need := B.length + 1 + (T.length + T.length) + (T.length + T.length)
      used ≤ need →
      oneIn.poolPos ≤ poolPos' → poolPos' ≤ oneIn.poolPos + 6 * B.length →
      a1Off'.length = 3 * oneIn.Q * oneIn.Q → a1Len'.length = 3 * oneIn.Q * oneIn.Q →
      a2Off'.length = 3 * oneIn.Q * oneIn.Q → a2Len'.length = 3 * oneIn.Q * oneIn.Q →
      pool'.length = oneIn.arms.pool.length → pool'.take oneIn.poolPos = oneIn.arms.pool.take oneIn.poolPos →
      (∀ eIdx < (elemWallEdgePairs oneIn.Q).length, ((elemWallEdgePairs oneIn.Q).getD eIdx (0, 0)).1 ≠ oneIn.u →
        a1Off'.getD eIdx 0 = oneIn.arms.a1Off.getD eIdx 0 ∧ a1Len'.getD eIdx 0 = oneIn.arms.a1Len.getD eIdx 0) →
      (∀ eIdx < (elemWallEdgePairs oneIn.Q).length, ((elemWallEdgePairs oneIn.Q).getD eIdx (0, 0)).2 ≠ oneIn.u →
        a2Off'.getD eIdx 0 = oneIn.arms.a2Off.getD eIdx 0 ∧ a2Len'.getD eIdx 0 = oneIn.arms.a2Len.getD eIdx 0) →
      BranchSlotOk oneIn.J oneIn.W_row oneIn.Q oneIn.u oneIn.st oneIn.c1Of oneIn.c2Of med
        ⟨a1Off', a1Len', a2Off', a2Len', pool'⟩ poolPos' →
      SE w p weProcAllNames
        [nWall, jPtr, bPtrs, tPtrs, incCntP, incEP, incSdP, incCP, medP,
         a1OffP, a1LenP, a2OffP, a2LenP, poolP, locIdP, gLocP, bfsBase, curP,
         oneIn.u, bPtr, tPtr, 0]
        (budget - ↑((2 * Kinc + 1500) * (B.length + 1) + 1350) - 20)
        [F, Assn.list jPtr oneIn.J.encode, Assn.list bPtr (encList B), Assn.list tPtr (encList T),
         Assn.list incCntP oneIn.st.incCnt, Assn.list incEP oneIn.st.incE,
         Assn.list incSdP oneIn.st.incSide, Assn.list incCP oneIn.st.incC,
         Assn.list medP (oneIn.meds.set oneIn.u med),
         Assn.list a1OffP a1Off', Assn.list a1LenP a1Len',
         Assn.list a2OffP a2Off', Assn.list a2LenP a2Len', Assn.list poolP pool',
         Assn.list locIdP (List.replicate oneIn.J.n 0),
         Assn.block gLocP (2 + 2 * oneIn.J.n), Assn.block bfsBase (8 * oneIn.J.n),
         curP ↦ poolPos', curP + 1 ↦ oneIn.incH + used,
         Assn.block oneIn.incH used, Assn.tank (oneIn.incH + used) (oneIn.incRem - used)]
        rest Q) :
    let B := oneIn.W_row.branches.getD oneIn.u []
    let T := oneIn.W_row.branchTrees.getD oneIn.u []
    SE w p weProcAllNames
      [nWall, jPtr, bPtrs, tPtrs, incCntP, incEP, incSdP, incCP, medP,
       a1OffP, a1LenP, a2OffP, a2LenP, poolP, locIdP, gLocP, bfsBase, curP,
       oneIn.u, bPtr, tPtr, 0]
      budget
      [F, Assn.list jPtr oneIn.J.encode, Assn.list bPtr (encList B), Assn.list tPtr (encList T),
       Assn.list incCntP oneIn.st.incCnt, Assn.list incEP oneIn.st.incE,
       Assn.list incSdP oneIn.st.incSide, Assn.list incCP oneIn.st.incC,
       Assn.list medP oneIn.meds, Assn.list a1OffP oneIn.arms.a1Off, Assn.list a1LenP oneIn.arms.a1Len,
       Assn.list a2OffP oneIn.arms.a2Off, Assn.list a2LenP oneIn.arms.a2Len, Assn.list poolP oneIn.arms.pool,
       Assn.list locIdP (List.replicate oneIn.J.n 0),
       Assn.block gLocP (2 + 2 * oneIn.J.n), Assn.block bfsBase (8 * oneIn.J.n),
       curP ↦ oneIn.poolPos, curP + 1 ↦ oneIn.incH, Assn.tank oneIn.incH oneIn.incRem]
      (Stmt.call 21 oneP
         [Expr.reg 18, Expr.reg 1, Expr.reg 19, Expr.reg 20, Expr.reg 4, Expr.reg 5, Expr.reg 6,
          Expr.reg 7, Expr.reg 8, Expr.reg 9, Expr.reg 10, Expr.reg 11, Expr.reg 12, Expr.reg 13,
          Expr.reg 14, Expr.reg 15, Expr.reg 16, Expr.reg 17] ;; rest) Q := by
  intro B T
  wr_set cost : ℤ := ↑((2 * Kinc + 1500) * (B.length + 1) + 1350)
  refine SE.call_seq hone oneIn
    (vs := [oneIn.u, jPtr, bPtr, tPtr, incCntP, incEP, incSdP, incCP, medP,
            a1OffP, a1LenP, a2OffP, a2LenP, poolP, locIdP, gLocP, bfsBase, curP])
    (c₁ := budget - cost) (Hs₁ := [F]) (n := 20) ?_ ?_ (by simp) (by rfl) ?_
  · exact EvalsArgs.cons (EvalsTo.reg 18) (EvalsArgs.cons (EvalsTo.reg 1) (EvalsArgs.cons (EvalsTo.reg 19)
      (EvalsArgs.cons (EvalsTo.reg 20) (EvalsArgs.cons (EvalsTo.reg 4) (EvalsArgs.cons (EvalsTo.reg 5)
      (EvalsArgs.cons (EvalsTo.reg 6) (EvalsArgs.cons (EvalsTo.reg 7) (EvalsArgs.cons (EvalsTo.reg 8)
      (EvalsArgs.cons (EvalsTo.reg 9) (EvalsArgs.cons (EvalsTo.reg 10) (EvalsArgs.cons (EvalsTo.reg 11)
      (EvalsArgs.cons (EvalsTo.reg 12) (EvalsArgs.cons (EvalsTo.reg 13) (EvalsArgs.cons (EvalsTo.reg 14)
      (EvalsArgs.cons (EvalsTo.reg 15) (EvalsArgs.cons (EvalsTo.reg 16) (EvalsArgs.cons (EvalsTo.reg 17)
      EvalsArgs.nil)))))))))))))))))
  · intro h c hpre
    rw [List.prod_cons, pa_prod_19] at hpre
    have hsplit : ($ budget * (F * (Assn.list jPtr oneIn.J.encode * Assn.list bPtr (encList B) *
        Assn.list tPtr (encList T) * Assn.list incCntP oneIn.st.incCnt * Assn.list incEP oneIn.st.incE *
        Assn.list incSdP oneIn.st.incSide * Assn.list incCP oneIn.st.incC * Assn.list medP oneIn.meds *
        Assn.list a1OffP oneIn.arms.a1Off * Assn.list a1LenP oneIn.arms.a1Len *
        Assn.list a2OffP oneIn.arms.a2Off * Assn.list a2LenP oneIn.arms.a2Len *
        Assn.list poolP oneIn.arms.pool * Assn.list locIdP (List.replicate oneIn.J.n 0) *
        Assn.block gLocP (2 + 2 * oneIn.J.n) * Assn.block bfsBase (8 * oneIn.J.n) *
        (curP ↦ oneIn.poolPos) * (curP + 1 ↦ oneIn.incH) * Assn.tank oneIn.incH oneIn.incRem))) =
        ((Assn.list jPtr oneIn.J.encode * Assn.list bPtr (encList B) *
        Assn.list tPtr (encList T) * Assn.list incCntP oneIn.st.incCnt * Assn.list incEP oneIn.st.incE *
        Assn.list incSdP oneIn.st.incSide * Assn.list incCP oneIn.st.incC * Assn.list medP oneIn.meds *
        Assn.list a1OffP oneIn.arms.a1Off * Assn.list a1LenP oneIn.arms.a1Len *
        Assn.list a2OffP oneIn.arms.a2Off * Assn.list a2LenP oneIn.arms.a2Len *
        Assn.list poolP oneIn.arms.pool * Assn.list locIdP (List.replicate oneIn.J.n 0) *
        Assn.block gLocP (2 + 2 * oneIn.J.n) * Assn.block bfsBase (8 * oneIn.J.n) *
        (curP ↦ oneIn.poolPos) * (curP + 1 ↦ oneIn.incH) * Assn.tank oneIn.incH oneIn.incRem *
        $ cost) * ($ (budget - cost) * [F].prod)) := by
      simp only [List.prod_cons, List.prod_nil, mul_one]
      have hcr : $ budget = $ cost * $ (budget - cost) := by
        rw [← Assn.credits_add]; congr 1; ring
      rw [hcr]; ac_rfl
    rw [hsplit] at hpre
    refine Assn.mul_le_mul_of_le ?_ le_rfl h c hpre
    intro h1 c1 h1ok
    refine Assn.mul_le_mul_of_le ?_ le_rfl h1 c1 h1ok
    intro h2 c2 h2ok
    simp only [weProcessOneBranchSpec, Assn.iSup_apply]
    refine ⟨jPtr, bPtr, tPtr, incCntP, incEP, incSdP, incCP, medP,
      a1OffP, a1LenP, a2OffP, a2LenP, poolP, locIdP, gLocP, bfsBase, curP, ?_⟩
    rw [pa_pure_19]
    exact Assn.pure_mul_apply.mpr
      ⟨⟨rfl, hJ, hQ, hRg, hW, hu, hinv, hmedL, ha1O, ha1L, ha2O, ha2L, hpoolB, hneed,
        hjFit, hgFit, hbfsFit, hincFit, hpoolF, h8Q, hnFit⟩, h2ok⟩
  · intro retv st ω h₀ hf c₀ hpre hd hin hok hw
    obtain ⟨hreg, hH⟩ := Assn.pure_credits_apply.mp hpre
    simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one] at hH
    obtain ⟨hF, hP, cF, cP, hdFP, rfl, hcEq, hFok, hPok⟩ := hH
    simp only [Spec.withCost, weProcessOneBranchSpec, Assn.iSup_apply] at hPok
    obtain ⟨jP', bP', tP', iCntP', iEP', iSP', iCP', mP', a1OP', a1LP', a2OP', a2LP', plP',
      lP', gP', bfP', crP', med, a1Off', a1Len', a2Off', a2Len', pool', poolPos', used, hPok⟩ := hPok
    rw [pa_pure_20] at hPok
    obtain ⟨⟨hargs_eq, hret0, hused, hpGe, hpLe, ha1O', ha1L', ha2O', ha2L', hpL', hpTake',
      hna1, hna2, hslot⟩, hPat⟩ := Assn.pure_mul_apply.mp hPok
    simp only [List.cons.injEq, and_true] at hargs_eq
    rcases hargs_eq with ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    subst hret0
    refine hcont med poolPos' used a1Off' a1Len' a2Off' a2Len' pool'
      hused hpGe hpLe ha1O' ha1L' ha2O' ha2L' hpL' hpTake' hna1 hna2 hslot
      st ω (hF.union hP) hf c₀ ?_ hd hin hok hw
    refine Assn.pure_credits_apply.mpr ⟨hreg, ?_⟩
    rw [List.prod_cons, pa_prod_20]
    exact ⟨hF, hP, cF, cP, hdFP, rfl, hcEq, hFok, hPat⟩

/-- Exit helper after the `for u in 0 .. nWall` loop in `weProcessAllBranches_meets`. -/
private lemma weProcAll_exit {w : ℕ} {p : Program} {Kinc : ℕ} {s : WeProcessAllInput}
    {jPtr bPtrs tPtrs incCntP incEP incSdP incCP medP
     a1OffP a1LenP a2OffP a2LenP poolP locIdP gLocP bfsBase curP pPos1 incU1 : ℕ}
    {meds1 a1O1 a1L1 a2O1 a2L1 pool1 : List ℕ} {budget : ℤ}
    (hQ : 2 ≤ s.Q) (hmedL1 : meds1.length = 2 * s.Q * s.Q)
    (ha1O1 : a1O1.length = 3 * s.Q * s.Q) (ha1L1 : a1L1.length = 3 * s.Q * s.Q)
    (ha2O1 : a2O1.length = 3 * s.Q * s.Q) (ha2L1 : a2L1.length = 3 * s.Q * s.Q)
    (hpL1 : pool1.length = 6 * s.J.n) (hpPos : pPos1 ≤ 6 * s.J.n)
    (hincU_le : incU1 ≤ 5 * s.J.n + 2 * s.Q * s.Q)
    (hprev_ok : ∀ x < 2 * s.Q * s.Q,
      BranchSlotOk s.J s.W_row s.Q x s.st s.c1Of s.c2Of (meds1.getD x 0)
        ⟨a1O1, a1L1, a2O1, a2L1, pool1⟩ pPos1)
    (h8Q : 8 * s.Q * s.Q < 2 ^ w) (hbud : (10 : ℤ) ≤ budget) :
    let nWall := 2 * s.Q * s.Q
    let incCap := 5 * s.J.n + 2 * s.Q * s.Q
    SE w p weProcAllNames
      [nWall, jPtr, bPtrs, tPtrs, incCntP, incEP, incSdP, incCP, medP,
       a1OffP, a1LenP, a2OffP, a2LenP, poolP, locIdP, gLocP, bfsBase, curP, nWall, 0, 0, 0]
      budget
      [Assn.list jPtr s.J.encode,
       Assn.list s.bStart (encLists s.W_row.branches),
       Assn.list s.tStart (encLists s.W_row.branchTrees),
       Assn.list bPtrs ((List.range s.W_row.branches.length).map (encListsOff s.bStart s.W_row.branches)),
       Assn.list tPtrs ((List.range s.W_row.branchTrees.length).map (encListsOff s.tStart s.W_row.branchTrees)),
       Assn.list incCntP s.st.incCnt, Assn.list incEP s.st.incE,
       Assn.list incSdP s.st.incSide, Assn.list incCP s.st.incC,
       Assn.list medP meds1, Assn.list a1OffP a1O1, Assn.list a1LenP a1L1,
       Assn.list a2OffP a2O1, Assn.list a2LenP a2L1, Assn.list poolP pool1,
       Assn.list locIdP (List.replicate s.J.n 0),
       Assn.block gLocP (2 + 2 * s.J.n), Assn.block bfsBase (8 * s.J.n),
       curP ↦ pPos1, curP + 1 ↦ s.incTank0 + incU1,
       Assn.block s.incTank0 incU1, Assn.tank (s.incTank0 + incU1) (incCap - incU1)]
      (Stmt.ret (Expr.const 0))
      (fun o _ =>
        ((weProcessAllBranchesSpec w).withCost fun s _ =>
          (2 * Kinc + 1500) * s.J.n + (4 * Kinc + 6000) * (s.Q * s.Q) + 120).post s
          [nWall, jPtr, bPtrs, tPtrs, incCntP, incEP, incSdP, incCP, medP,
           a1OffP, a1LenP, a2OffP, a2LenP, poolP, locIdP, gLocP, bfsBase, curP] o.value) := by
  intro nWall incCap
  have hw1 : 1 < 2 ^ w := by wr_nlinarith only [hQ, h8Q]
  dsimp only [weProcAllNames]
  have hcur_blk : (curP ↦ pPos1) * (curP + 1 ↦ s.incTank0 + incU1) ≤ Assn.block curP 2 := by
    have h1 : (curP ↦ pPos1) ≤ Assn.block curP 1 := by
      rw [← Assn.list_singleton]; exact Assn.list_le_block rfl
    have h2 : (curP + 1 ↦ s.incTank0 + incU1) ≤ Assn.block (curP + 1) 1 := by
      rw [← Assn.list_singleton]; exact Assn.list_le_block rfl
    exact (Assn.mul_le_mul_of_le h1 h2).trans (we_merge2 rfl rfl)
  sep_apply hcur_blk
  have htank_blk : Assn.tank (s.incTank0 + incU1) (incCap - incU1) ≤
      Assn.block (s.incTank0 + incU1) (incCap - incU1) * $ ((incCap - incU1 : ℕ) : ℤ) := by
    rw [Assn.tank]; exact Assn.mul_le_mul_of_le (we_free_le_block _ _) le_rfl
  sep_apply htank_blk
  sep_apply we_merge2 (a := s.incTank0) (b := s.incTank0 + incU1) (k1 := incU1)
    (k2 := incCap - incU1) (k3 := incCap) rfl (by wr_omega)
  sep_step -- ret 0
  refine le_trans ?_ (Assn.mul_le_mul_of_le
    (Assn.le_iSup_of jPtr (Assn.le_iSup_of bPtrs
    (Assn.le_iSup_of tPtrs (Assn.le_iSup_of incCntP (Assn.le_iSup_of incEP (Assn.le_iSup_of incSdP
    (Assn.le_iSup_of incCP (Assn.le_iSup_of medP (Assn.le_iSup_of a1OffP (Assn.le_iSup_of a1LenP
    (Assn.le_iSup_of a2OffP (Assn.le_iSup_of a2LenP (Assn.le_iSup_of poolP (Assn.le_iSup_of locIdP
    (Assn.le_iSup_of gLocP (Assn.le_iSup_of bfsBase (Assn.le_iSup_of curP
    (Assn.le_iSup_of meds1 (Assn.le_iSup_of a1O1 (Assn.le_iSup_of a1L1 (Assn.le_iSup_of a2O1
    (Assn.le_iSup_of a2L1 (Assn.le_iSup_of pool1 (Assn.le_iSup_of pPos1 le_rfl)))))))))))))))))))))))) le_rfl)
  sep_entail

private lemma pa_unchunk {F1 F2 F3 F4 U : List Assn} :
    ((F1 ++ F2 ++ F3 ++ F4).prod :: U).prod =
    (F1 ++ F2 ++ F3 ++ F4 ++ U).prod := by
  simp only [List.prod_cons, List.prod_append, mul_assoc]

/-- Loop-body tail (`bPtr := 0; tPtr := 0; tmp := 0` and invariant re-establishment). -/
private lemma weProcAll_step_fin {w : ℕ} {p : Program} {Kinc : ℕ} {s : WeProcessAllInput}
    {jPtr bStart tStart bPtrs tPtrs incCntP incEP incSdP incCP medP
     a1OffP a1LenP a2OffP a2LenP poolP locIdP gLocP bfsBase curP incTank0
     u bPtr tPtr pPos1 incU1 med poolPos' used : ℕ}
    {meds1 a1O1 a1L1 a2O1 a2L1 pool1 a1Off' a1Len' a2Off' a2Len' pool' : List ℕ}
    {remB prefB prefT : ℕ → ℕ} {budget : ℤ} {Rret : ℕ → Regs → Assn}
    (hQ : 2 ≤ s.Q) (h8Q : 8 * s.Q * s.Q < 2 ^ w)
    (hu : u < 2 * s.Q * s.Q) (hu_B : u < s.W_row.branches.length) (hu_T : u < s.W_row.branchTrees.length)
    (hmedL1 : meds1.length = 2 * s.Q * s.Q)
    (hpPos_bd : pPos1 ≤ 6 * prefB u) (hincU_bd : incU1 ≤ prefB u + u + 4 * prefT u)
    (hprefB_succ : prefB (u + 1) = prefB u + (s.W_row.branches.getD u []).length)
    (hprefT_succ : prefT (u + 1) = prefT u + (s.W_row.branchTrees.getD u []).length)
    (hprev_ok : ∀ x < u, BranchSlotOk s.J s.W_row s.Q x s.st s.c1Of s.c2Of (meds1.getD x 0)
      ⟨a1O1, a1L1, a2O1, a2L1, pool1⟩ pPos1)
    (hused : used ≤ (s.W_row.branches.getD u []).length + 1 +
      ((s.W_row.branchTrees.getD u []).length + (s.W_row.branchTrees.getD u []).length) +
      ((s.W_row.branchTrees.getD u []).length + (s.W_row.branchTrees.getD u []).length))
    (hpGe : pPos1 ≤ poolPos') (hpLe : poolPos' ≤ pPos1 + 6 * (s.W_row.branches.getD u []).length)
    (ha1O' : a1Off'.length = 3 * s.Q * s.Q) (ha1L' : a1Len'.length = 3 * s.Q * s.Q)
    (ha2O' : a2Off'.length = 3 * s.Q * s.Q) (ha2L' : a2Len'.length = 3 * s.Q * s.Q)
    (hpL' : pool'.length = 6 * s.J.n) (hpTake' : pool'.take pPos1 = pool1.take pPos1)
    (hna1 : ∀ eIdx < (elemWallEdgePairs s.Q).length, ((elemWallEdgePairs s.Q).getD eIdx (0, 0)).1 ≠ u →
      a1Off'.getD eIdx 0 = a1O1.getD eIdx 0 ∧ a1Len'.getD eIdx 0 = a1L1.getD eIdx 0)
    (hna2 : ∀ eIdx < (elemWallEdgePairs s.Q).length, ((elemWallEdgePairs s.Q).getD eIdx (0, 0)).2 ≠ u →
      a2Off'.getD eIdx 0 = a2O1.getD eIdx 0 ∧ a2Len'.getD eIdx 0 = a2L1.getD eIdx 0)
    (hslot : BranchSlotOk s.J s.W_row s.Q u s.st s.c1Of s.c2Of med
      ⟨a1Off', a1Len', a2Off', a2Len', pool'⟩ poolPos')
    (hbud : ((2 * ↑Kinc + 1500) * ↑(remB (u + 1)) +
        (2 * ↑Kinc + 2950) * (↑(2 * s.Q * s.Q) - ↑(u + 1)) + 30) + 10 ≤ budget) :
    let nWall := 2 * s.Q * s.Q
    let incCap := 5 * s.J.n + 2 * s.Q * s.Q
    let B := s.W_row.branches[u]'hu_B
    let T := s.W_row.branchTrees[u]'hu_T
    SE w p weProcAllNames
      [nWall, jPtr, bPtrs, tPtrs, incCntP, incEP, incSdP, incCP, medP,
       a1OffP, a1LenP, a2OffP, a2LenP, poolP, locIdP, gLocP, bfsBase, curP, u, bPtr, tPtr, 0]
      budget
      [bStart ↦ s.W_row.branches.length,
       Assn.list (bStart + 1) (List.flatMap encList (s.W_row.branches.take u)),
       Assn.list (encListsOff bStart s.W_row.branches u + (encList B).length)
         (List.flatMap encList (s.W_row.branches.drop (u + 1))),
       tStart ↦ s.W_row.branchTrees.length,
       Assn.list (tStart + 1) (List.flatMap encList (s.W_row.branchTrees.take u)),
       Assn.list (encListsOff tStart s.W_row.branchTrees u + (encList T).length)
         (List.flatMap encList (s.W_row.branchTrees.drop (u + 1))),
       Assn.list bPtrs ((List.range s.W_row.branches.length).map (encListsOff bStart s.W_row.branches)),
       Assn.list tPtrs ((List.range s.W_row.branchTrees.length).map (encListsOff tStart s.W_row.branchTrees)),
       Assn.block incTank0 incU1,
       Assn.list jPtr s.J.encode,
       Assn.list (encListsOff bStart s.W_row.branches u) (encList B),
       Assn.list (encListsOff tStart s.W_row.branchTrees u) (encList T),
       Assn.list incCntP s.st.incCnt, Assn.list incEP s.st.incE,
       Assn.list incSdP s.st.incSide, Assn.list incCP s.st.incC,
       Assn.list medP (meds1.set u med),
       Assn.list a1OffP a1Off', Assn.list a1LenP a1Len',
       Assn.list a2OffP a2Off', Assn.list a2LenP a2Len', Assn.list poolP pool',
       Assn.list locIdP (List.replicate s.J.n 0),
       Assn.block gLocP (2 + 2 * s.J.n), Assn.block bfsBase (8 * s.J.n),
       curP ↦ poolPos', curP + 1 ↦ incTank0 + incU1 + used,
       Assn.block (incTank0 + incU1) used, Assn.tank (incTank0 + incU1 + used) (incCap - incU1 - used)]
      (Stmt.assign 19 (Expr.const 0) ;; Stmt.assign 20 (Expr.const 0) ;; Stmt.assign 21 (Expr.const 0))
      (outcomePost
        (fun ρ => ⨆ (st' : List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ),
          (SInv.setReg
            { regs := [nWall, jPtr, bPtrs, tPtrs, incCntP, incEP, incSdP, incCP, medP,
                a1OffP, a1LenP, a2OffP, a2LenP, poolP, locIdP, gLocP, bfsBase, curP, u + 1, 0, 0, 0]
              fact :=
                u + 1 ≤ nWall ∧ st'.1.length = nWall ∧
                st'.2.1.length = 3 * s.Q * s.Q ∧ st'.2.2.1.length = 3 * s.Q * s.Q ∧
                st'.2.2.2.1.length = 3 * s.Q * s.Q ∧ st'.2.2.2.2.1.length = 3 * s.Q * s.Q ∧
                st'.2.2.2.2.2.1.length = 6 * s.J.n ∧
                st'.2.2.2.2.2.2.1 ≤ 6 * prefB (u + 1) ∧
                st'.2.2.2.2.2.2.2 ≤ prefB (u + 1) + (u + 1) + 4 * prefT (u + 1) ∧
                (∀ x < u + 1, BranchSlotOk s.J s.W_row s.Q x s.st s.c1Of s.c2Of (st'.1.getD x 0)
                  ⟨st'.2.1, st'.2.2.1, st'.2.2.2.1, st'.2.2.2.2.1, st'.2.2.2.2.2.1⟩ st'.2.2.2.2.2.2.1)
              credits := (2 * ↑Kinc + 1500) * ↑(remB (u + 1)) +
                (2 * ↑Kinc + 2950) * (↑nWall - ↑(u + 1)) + 30
              own :=
                [Assn.list jPtr s.J.encode,
                 Assn.list bStart (encLists s.W_row.branches),
                 Assn.list tStart (encLists s.W_row.branchTrees),
                 Assn.list bPtrs ((List.range s.W_row.branches.length).map (encListsOff bStart s.W_row.branches)),
                 Assn.list tPtrs ((List.range s.W_row.branchTrees.length).map (encListsOff tStart s.W_row.branchTrees)),
                 Assn.list incCntP s.st.incCnt, Assn.list incEP s.st.incE,
                 Assn.list incSdP s.st.incSide, Assn.list incCP s.st.incC,
                 Assn.list medP st'.1,
                 Assn.list a1OffP st'.2.1, Assn.list a1LenP st'.2.2.1,
                 Assn.list a2OffP st'.2.2.2.1, Assn.list a2LenP st'.2.2.2.2.1,
                 Assn.list poolP st'.2.2.2.2.2.1,
                 Assn.list locIdP (List.replicate s.J.n 0),
                 Assn.block gLocP (2 + 2 * s.J.n),
                 Assn.block bfsBase (8 * s.J.n),
                 (curP ↦ st'.2.2.2.2.2.2.1), (curP + 1 ↦ incTank0 + st'.2.2.2.2.2.2.2),
                 Assn.block incTank0 st'.2.2.2.2.2.2.2,
                 Assn.tank (incTank0 + st'.2.2.2.2.2.2.2) (incCap - st'.2.2.2.2.2.2.2)] }
            18 u).assn ρ)
        Rret) := by
  intro nWall incCap B T
  have hw1 : 1 < 2 ^ w := by wr_nlinarith only [hQ, h8Q]
  dsimp only [weProcAllNames]
  sep_apply (we_encLists_focus bStart s.W_row.branches hu_B).symm
  sep_apply (we_encLists_focus tStart s.W_row.branchTrees hu_T).symm
  sep_apply we_merge2 (a := incTank0) (b := incTank0 + incU1) (k1 := incU1) (k2 := used)
    (k3 := incU1 + used) rfl rfl
  have hadd_inc : incTank0 + incU1 + used = incTank0 + (incU1 + used) := by wr_omega
  have hsub_inc : incCap - incU1 - used = incCap - (incU1 + used) := by wr_omega
  rw [hadd_inc, hsub_inc]
  sep_run
  · wr_linarith
  · intro x hx
    by_cases hxu : x = u
    · subst hxu
      rw [we_getD_lt (by simp [hmedL1]; exact hu), List.getElem_set_self]
      exact hslot
    · have hxl : x < u := by wr_omega
      rw [we_getD_lt (by simp [hmedL1]; wr_omega), List.getElem_set_ne (Ne.symm hxu),
          ← we_getD_lt (by wr_omega : x < meds1.length)]
      exact branchSlotOk_mono (hprev_ok x hxl) hpGe hpTake'
        (fun eIdx heIdx h1 => hna1 eIdx heIdx (by wr_omega))
        (fun eIdx heIdx _ h2 => hna2 eIdx heIdx (by wr_omega))

private lemma weProcAll_entry_cred {Kinc Q Jn rem0 : ℕ} (hQ : 2 ≤ Q) (hrem0 : rem0 ≤ Jn) :
    ((2 * ↑Kinc + 1500) * ↑rem0 + (2 * ↑Kinc + 2950) * (↑(2 * Q * Q) - (↑(0 : ℕ) : ℤ)) + 30) +
      ↑((2 * Q * Q - 0) * 9 + 8) + 20 ≤
      (↑((2 * Kinc + 1500) * Jn + (4 * Kinc + 6000) * (Q * Q) + 120) : ℤ) := by
  have h1 : (2 * Kinc + 1500) * rem0 ≤ (2 * Kinc + 1500) * Jn := Nat.mul_le_mul_left _ hrem0
  have h2 : (2 * Kinc + 2950) * (2 * Q * Q) = (4 * Kinc + 5900) * (Q * Q) := by ring
  have h3 : 400 ≤ 100 * (Q * Q) := by wr_nlinarith only [hQ]
  have h4 : (4 * Kinc + 6000) * (Q * Q) = (4 * Kinc + 5900) * (Q * Q) + 100 * (Q * Q) := by ring
  have h5 : 2 * Q * Q = 2 * (Q * Q) := by ring
  have hnat : ((2 * Kinc + 1500) * rem0 + (2 * Kinc + 2950) * (2 * Q * Q) + 30) +
      ((2 * Q * Q) * 9 + 8) + 20 ≤
      (2 * Kinc + 1500) * Jn + (4 * Kinc + 6000) * (Q * Q) + 120 := by wr_omega
  have hZ := Int.ofNat_le.mpr hnat
  simp only [Nat.sub_zero, Int.ofNat_zero, sub_zero] at hZ ⊢
  push_cast at hZ ⊢
  wr_linarith

private lemma weProcAll_step_cred {Kinc nWall u bLen remU remNext : ℕ}
    (hu : u < nWall) (hrem : remU = bLen + remNext) :
    ((2 * ↑Kinc + 1500) * ↑remNext + (2 * ↑Kinc + 2950) * (↑nWall - (↑u + 1 : ℤ)) + 30) +
    ↑((2 * Kinc + 1500) * (bLen + 1) + 1350) + 100 ≤
    (2 * ↑Kinc + 1500) * ↑remU + (2 * ↑Kinc + 2950) * (↑nWall - (↑u : ℤ)) + 30 := by
  have h1 : (2 * Kinc + 1500) * remU = (2 * Kinc + 1500) * bLen + (2 * Kinc + 1500) * remNext := by
    rw [hrem, Nat.mul_add]
  have h2 : (2 * Kinc + 1500) * (bLen + 1) = (2 * Kinc + 1500) * bLen + (2 * Kinc + 1500) := by
    rw [Nat.mul_add, Nat.mul_one]
  have h3 : (2 * Kinc + 2950) * (nWall - u) = (2 * Kinc + 2950) * (nWall - (u + 1)) + (2 * Kinc + 2950) := by
    rw [show nWall - u = (nWall - (u + 1)) + 1 by wr_omega, Nat.mul_add, Nat.mul_one]
  have hnat : ((2 * Kinc + 1500) * remNext + (2 * Kinc + 2950) * (nWall - (u + 1)) + 30) +
      ((2 * Kinc + 1500) * (bLen + 1) + 1350) + 100 ≤
      (2 * Kinc + 1500) * remU + (2 * Kinc + 2950) * (nWall - u) + 30 := by wr_omega
  have hZ := Int.ofNat_le.mpr hnat
  have hsub1 : ((nWall - (u + 1) : ℕ) : ℤ) = (nWall : ℤ) - ((u : ℤ) + 1) := by wr_omega
  have hsub0 : ((nWall - u : ℕ) : ℤ) = (nWall : ℤ) - (u : ℤ) := by wr_omega
  push_cast [hsub1, hsub0] at hZ ⊢
  wr_linarith

theorem weProcessAllBranches_meets {w : ℕ} {p : Program} {f oneP Kinc : ℕ}
    (hp : p.procs[f]? = some (weProcessAllBranches oneP))
    (hone : Meets w p oneP ((weProcessOneBranchSpec w).withCost fun s _ =>
      (2 * Kinc + 1500) * ((s.W_row.branches.getD s.u []).length + 1) + 1350)) :
    Meets w p f ((weProcessAllBranchesSpec w).withCost fun s _ =>
      (2 * Kinc + 1500) * s.J.n + (4 * Kinc + 6000) * (s.Q * s.Q) + 120) := by
  sep_enter s with hJ hQ hRg hW hrecInv hmedL ha1O ha1L ha2O ha2L hpoolL
    hjFit hgFit hbfsFit hincFit h6nF h8Q hnFit
  wr_set bStart := s.bStart
  wr_set tStart := s.tStart
  wr_set incTank0 := s.incTank0
  have hw1 : 1 < 2 ^ w := by wr_nlinarith
  wr_set nWall := 2 * s.Q * s.Q
  wr_set incCap := 5 * s.J.n + 2 * s.Q * s.Q
  have hRn : s.R.graph.n = (2 * s.Q) * (2 * s.Q) := by rw [hRg]; rfl
  have hnWall_le : nWall ≤ s.R.graph.n := by rw [hRn]; dsimp [nWall]; wr_nlinarith
  have hbLen : s.W_row.branches.length = s.R.graph.n := hW.1
  have htLen : s.W_row.branchTrees.length = s.R.graph.n := hW.2.1
  have hsumB_tot : ∑ x ∈ Finset.range nWall, (s.W_row.branches.getD x []).length ≤ s.J.n :=
    rowWitness_sum_branches_le hW hnWall_le
  have hsumT_tot : ∑ x ∈ Finset.range nWall, (s.W_row.branchTrees.getD x []).length ≤ s.J.n :=
    rowWitness_sum_trees_le hJ hW hnWall_le
  let remB (u : ℕ) : ℕ := ∑ x ∈ Finset.range (nWall - u), (s.W_row.branches.getD (u + x) []).length
  let prefB (u : ℕ) : ℕ := ∑ x ∈ Finset.range u, (s.W_row.branches.getD x []).length
  let prefT (u : ℕ) : ℕ := ∑ x ∈ Finset.range u, (s.W_row.branchTrees.getD x []).length
  have hpref_rem : ∀ u ≤ nWall, prefB u + remB u = prefB nWall := by
    intro u hu
    dsimp only [prefB, remB]
    have hsplit : nWall = u + (nWall - u) := by wr_omega
    conv_rhs => rw [hsplit, Finset.sum_range_add]
  have hremB_step : ∀ u < nWall,
      remB u = (s.W_row.branches.getD u []).length + remB (u + 1) := by
    intro u hu
    have h1 := hpref_rem u (Nat.le_of_lt hu)
    have h2 := hpref_rem (u + 1) hu
    have h3 : prefB (u + 1) = prefB u + (s.W_row.branches.getD u []).length := by
      dsimp only [prefB]; rw [Finset.sum_range_succ]
    wr_omega
  have h0_blk : (1 : Assn) = Assn.block incTank0 0 := (Assn.block_zero incTank0).symm
  have h0_cur : (curP + 1 ↦ incTank0) = (curP + 1 ↦ incTank0 + 0) := rfl
  have h0_tk : Assn.tank incTank0 incCap = Assn.tank (incTank0 + 0) (incCap - 0) := rfl
  sep_apply h0_cur
  sep_apply h0_tk
  sep_for (fun u (st : List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ) =>
      let meds := st.1
      let a1O := st.2.1; let a1L := st.2.2.1
      let a2O := st.2.2.2.1; let a2L := st.2.2.2.2.1; let pool := st.2.2.2.2.2.1
      let poolPos := st.2.2.2.2.2.2.1; let incUsed := st.2.2.2.2.2.2.2
      ⟨[nWall, jPtr, bPtrs, tPtrs, incCntP, incEP, incSdP, incCP, medP,
        a1OffP, a1LenP, a2OffP, a2LenP, poolP, locIdP, gLocP, bfsBase, curP, u, 0, 0, 0],
        u ≤ nWall ∧ meds.length = nWall ∧
        a1O.length = 3 * s.Q * s.Q ∧ a1L.length = 3 * s.Q * s.Q ∧
        a2O.length = 3 * s.Q * s.Q ∧ a2L.length = 3 * s.Q * s.Q ∧
        pool.length = 6 * s.J.n ∧
        poolPos ≤ 6 * prefB u ∧
        incUsed ≤ prefB u + u + 4 * prefT u ∧
        (∀ x < u, BranchSlotOk s.J s.W_row s.Q x s.st s.c1Of s.c2Of (meds.getD x 0)
          ⟨a1O, a1L, a2O, a2L, pool⟩ poolPos),
        (2 * Kinc + 1500) * remB u + (2 * Kinc + 2950) * (nWall - u) + 30,
        [Assn.list jPtr s.J.encode,
         Assn.list bStart (encLists s.W_row.branches),
         Assn.list tStart (encLists s.W_row.branchTrees),
         Assn.list bPtrs ((List.range s.W_row.branches.length).map (encListsOff bStart s.W_row.branches)),
         Assn.list tPtrs ((List.range s.W_row.branchTrees.length).map (encListsOff tStart s.W_row.branchTrees)),
         Assn.list incCntP s.st.incCnt, Assn.list incEP s.st.incE,
         Assn.list incSdP s.st.incSide, Assn.list incCP s.st.incC,
         Assn.list medP meds,
         Assn.list a1OffP a1O, Assn.list a1LenP a1L,
         Assn.list a2OffP a2O, Assn.list a2LenP a2L,
         Assn.list poolP pool,
         Assn.list locIdP (List.replicate s.J.n 0),
         Assn.block gLocP (2 + 2 * s.J.n),
         Assn.block bfsBase (8 * s.J.n),
         (curP ↦ poolPos), (curP + 1 ↦ incTank0 + incUsed),
         Assn.block incTank0 incUsed,
         Assn.tank (incTank0 + incUsed) (incCap - incUsed)]⟩)
    with ⟨meds1, a1O1, a1L1, a2O1, a2L1, pool1, pPos1, incU1⟩
  · have hmedL1 := hinv_1; have ha1O1 := hinv_2; have ha1L1 := hinv_3
    have ha2O1 := hinv_4; have ha2L1 := hinv_5; have hpL1 := hinv_6
    have hpPos_bd := hinv_7; have hincU_bd := hinv_8; have hprev_ok := hinv_9
    wr_set arms1 : WeArmTables := ⟨a1O1, a1L1, a2O1, a2L1, pool1⟩
    have hu_B : u < s.W_row.branches.length := by wr_omega
    have hu_T : u < s.W_row.branchTrees.length := by wr_omega
    have hprefB_succ : prefB (u + 1) = prefB u + (s.W_row.branches.getD u []).length := by
      dsimp only [prefB]; rw [Finset.sum_range_succ]
    have hprefT_succ : prefT (u + 1) = prefT u + (s.W_row.branchTrees.getD u []).length := by
      dsimp only [prefT]; rw [Finset.sum_range_succ]
    have hprefB_le : prefB (u + 1) ≤ s.J.n := rowWitness_sum_branches_le hW (by wr_omega)
    have hprefT_le : prefT (u + 1) ≤ s.J.n := rowWitness_sum_trees_le hJ hW (by wr_omega)
    have hincU_le_cap : incU1 ≤ incCap := by dsimp [incCap, nWall] at *; wr_omega
    have hneed_le : (s.W_row.branches.getD u []).length + 1 +
        ((s.W_row.branchTrees.getD u []).length + (s.W_row.branchTrees.getD u []).length) +
        ((s.W_row.branchTrees.getD u []).length + (s.W_row.branchTrees.getD u []).length) ≤
        incCap - incU1 := by dsimp [incCap, nWall] at *; wr_omega
    sep_step with hbP_s; simp only [List.getElem_map, List.getElem_range] at hbP_s; subst hbP_s
    sep_step with htP_s; simp only [List.getElem_map, List.getElem_range] at htP_s; subst htP_s
    sep_apply we_encLists_focus bStart s.W_row.branches hu_B
    sep_apply we_encLists_focus tStart s.W_row.branchTrees hu_T
    have hBu_eq : s.W_row.branches[u]'hu_B = s.W_row.branches.getD u [] := (we_getD_lt hu_B).symm
    have hTu_eq : s.W_row.branchTrees[u]'hu_T = s.W_row.branchTrees.getD u [] := (we_getD_lt hu_T).symm
    rw [hBu_eq, hTu_eq]
    wr_set oneIn : WeProcessBranchInput :=
      ⟨s.J, s.Z, s.R, s.W_row, s.Q, u, s.st, s.joinIds, s.c1Of, s.c2Of,
       meds1, arms1, pPos1, incTank0 + incU1, incCap - incU1⟩
    have hone_incF : oneIn.incH + oneIn.incRem < 2 ^ w := by dsimp [oneIn]; wr_omega
    have hone_poolF : oneIn.arms.pool.length < 2 ^ w := by dsimp [oneIn, arms1]; wr_omega
    have hone_poolB : oneIn.poolPos + 6 * (oneIn.W_row.branches.getD oneIn.u []).length ≤ oneIn.arms.pool.length := by
      dsimp [oneIn, arms1]; wr_omega
    refine pa_se_of_prod_eq
      (pa_chunk_call
        (A1 := [Assn.list jPtr s.J.encode])
        (A2 := [bStart ↦ s.W_row.branches.length,
                Assn.list (bStart + 1) (List.flatMap encList (s.W_row.branches.take u))])
        (A3 := [Assn.list (encListsOff bStart s.W_row.branches u) (encList (s.W_row.branches.getD u []))])
        (A4 := [Assn.list (encListsOff bStart s.W_row.branches u + (encList (s.W_row.branches.getD u [])).length)
                  (List.flatMap encList (s.W_row.branches.drop (u + 1))),
                tStart ↦ s.W_row.branchTrees.length,
                Assn.list (tStart + 1) (List.flatMap encList (s.W_row.branchTrees.take u))])
        (A5 := [Assn.list (encListsOff tStart s.W_row.branchTrees u) (encList (s.W_row.branchTrees.getD u []))])
        (A6 := [Assn.list (encListsOff tStart s.W_row.branchTrees u + (encList (s.W_row.branchTrees.getD u [])).length)
                  (List.flatMap encList (s.W_row.branchTrees.drop (u + 1))),
                Assn.list bPtrs ((List.range s.W_row.branches.length).map (encListsOff bStart s.W_row.branches)),
                Assn.list tPtrs ((List.range s.W_row.branchTrees.length).map (encListsOff tStart s.W_row.branchTrees))])
        (A7 := [Assn.list incCntP s.st.incCnt, Assn.list incEP s.st.incE,
                Assn.list incSdP s.st.incSide, Assn.list incCP s.st.incC,
                Assn.list medP meds1, Assn.list a1OffP a1O1, Assn.list a1LenP a1L1,
                Assn.list a2OffP a2O1, Assn.list a2LenP a2L1, Assn.list poolP pool1,
                Assn.list locIdP (List.replicate s.J.n 0),
                Assn.block gLocP (2 + 2 * s.J.n), Assn.block bfsBase (8 * s.J.n),
                curP ↦ pPos1, curP + 1 ↦ incTank0 + incU1])
        (A8 := [Assn.block incTank0 incU1])
        (A9 := [Assn.tank (incTank0 + incU1) (incCap - incU1)])) ?_
    refine weProcAll_one_call hone (oneIn := oneIn) hJ hQ hRg hW hhi hrecInv hmedL1 ha1O1 ha1L1 ha2O1 ha2L1
      hone_poolB hneed_le hjFit hgFit hbfsFit hone_incF hone_poolF h8Q hnFit
      fun med poolPos' used a1Off' a1Len' a2Off' a2Len' pool' hused hpGe hpLe
        ha1O' ha1L' ha2O' ha2L' hpL' hpTake' hna1 hna2 hslot => ?_
    dsimp only [oneIn, arms1] at hused hpGe hpLe ha1O' ha1L' ha2O' ha2L' hpL' hpTake' hna1 hna2 hslot ⊢
    refine pa_se_of_prod_eq pa_unchunk ?_
    rw [← hBu_eq, ← hTu_eq]
    have hZ := weProcAll_step_cred (Kinc := Kinc) hhi (hremB_step u hhi)
    refine weProcAll_step_fin hQ h8Q hhi hu_B hu_T hmedL1 hpPos_bd hincU_bd hprefB_succ hprefT_succ
      hprev_ok hused hpGe hpLe ha1O' ha1L' ha2O' ha2L' (hpL'.trans hpL1) hpTake' hna1 hna2 hslot ?_
    rw [hBu_eq]; dsimp only [nWall] at hZ ⊢; push_cast at hZ ⊢; wr_linarith
  · exact weProcAll_exit hQ hinv_1 hinv_2 hinv_3 hinv_4 hinv_5 hinv_6
      (by dsimp only [prefB] at hinv_7; wr_omega)
      (by dsimp only [incCap, prefB, prefT] at hinv_8 ⊢; wr_omega)
      hinv_9 h8Q (by
        have hnn : (0 : ℤ) ≤ (2 * ↑Kinc + 1500) * ↑(remB nWall) := by positivity
        rw [sub_self, mul_zero]; wr_linarith)
  · rw [Assn.block_zero, one_mul]
    refine Assn.credits_le_gc ?_
    have hrem0 : remB 0 ≤ s.J.n := by
      have h := hpref_rem 0 (Nat.zero_le nWall)
      dsimp only [prefB] at h; simp at h; rw [h]; exact hsumB_tot
    have hZ := weProcAll_entry_cred (Kinc := Kinc) hQ hrem0
    dsimp only [nWall] at hZ ⊢
    simp only [Nat.sub_zero, Int.ofNat_zero, sub_zero] at hZ ⊢
    push_cast at hZ ⊢
    wr_linarith only [hZ]

end MinorDecomp
