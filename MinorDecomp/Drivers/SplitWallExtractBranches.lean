module

public import MinorDecomp.Drivers.SplitWallExtractDeg3Math
public import WordRAM.Std.Array
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Degree-3 wall branch extraction (`weBranchDeg3`)

Word-RAM procedure `weBranchDeg3` and its correctness proof `weBranchDeg3_meets`, computing
the median vertex `m` of a degree-3 branch `u` on its BFS tree and storing all three
internally vertex-disjoint arms into the arm pool.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

/-- Handle a branch `u` of degree `3` after BFS from `r0 = locId[c0]`. -/
wram_def weBranchDeg3 (fillP traceMarkP traceToMarkP traceVertP storeP : ℕ)
    (u, bPtr, locIdP, distP, parVP, parEP, markP, vBufP, eBufP,
     incEP, incSdP, incCP, medP, a1OffP, a1LenP, a2OffP, a2LenP, poolP, poolPos) {
  bLen := mem[bPtr]
  tmp := fillP(markP, bLen, 0)
  s := u + u + u
  c0 := mem[incCP + s]
  c1 := mem[incCP + s + 1]
  c2 := mem[incCP + s + 2]
  r0 := mem[locIdP + c0]
  r1 := mem[locIdP + c1]
  r2 := mem[locIdP + c2]
  tmp := traceMarkP(r1, r0, parVP, markP)
  m := traceToMarkP(r2, bPtr, parVP, parEP, markP, vBufP, eBufP)
  d2 := mem[distP + r2]
  dm := mem[distP + m]
  vLen := d2 - dm + 1
  med := mem[bPtr + 1 + m]
  mem[medP + u] := med
  ek := mem[incEP + s + 2]
  sdk := mem[incSdP + s + 2]
  poolPos := storeP(ek, sdk, vBufP, eBufP, vLen, 1, poolP, poolPos, a1OffP, a1LenP, a2OffP, a2LenP)
  vLen := traceVertP(r1, m, bPtr, parVP, parEP, vBufP, eBufP)
  ek := mem[incEP + s + 1]
  sdk := mem[incSdP + s + 1]
  poolPos := storeP(ek, sdk, vBufP, eBufP, vLen, 1, poolP, poolPos, a1OffP, a1LenP, a2OffP, a2LenP)
  vLen := traceVertP(m, r0, bPtr, parVP, parEP, vBufP, eBufP)
  ek := mem[incEP + s]
  sdk := mem[incSdP + s]
  poolPos := storeP(ek, sdk, vBufP, eBufP, vLen, 0, poolP, poolPos, a1OffP, a1LenP, a2OffP, a2LenP)
  return poolPos
}

abbrev weDeg3PostCore (s : WeBranchDegInput) (med : ℕ)
    (a1O a1L a2O a2L pool : List ℕ) (poolPos' : ℕ) : Prop :=
  poolPos' ≤ s.poolPos + 6 * (s.W_row.branches.getD s.u []).length ∧
  a1O.length = 3 * s.Q * s.Q ∧ a1L.length = 3 * s.Q * s.Q ∧
  a2O.length = 3 * s.Q * s.Q ∧ a2L.length = 3 * s.Q * s.Q ∧
  pool.length = s.arms.pool.length ∧
  pool.take s.poolPos = s.arms.pool.take s.poolPos ∧
  (∀ eIdx < (elemWallEdgePairs s.Q).length,
    ((elemWallEdgePairs s.Q).getD eIdx (0, 0)).1 ≠ s.u →
    a1O.getD eIdx 0 = s.arms.a1Off.getD eIdx 0 ∧ a1L.getD eIdx 0 = s.arms.a1Len.getD eIdx 0) ∧
  (∀ eIdx < (elemWallEdgePairs s.Q).length,
    ((elemWallEdgePairs s.Q).getD eIdx (0, 0)).2 ≠ s.u →
    a2O.getD eIdx 0 = s.arms.a2Off.getD eIdx 0 ∧ a2L.getD eIdx 0 = s.arms.a2Len.getD eIdx 0) ∧
  BranchSlotOk s.J s.W_row s.Q s.u s.st s.c1Of s.c2Of med ⟨a1O, a1L, a2O, a2L, pool⟩ poolPos'

/-- Specification of `weBranchDeg3`. -/
def weBranchDeg3Spec (w : ℕ) : Spec WeBranchDegInput where
  pre := fun s args =>
    ⨆ (bPtr : ℕ) (locIdP : ℕ) (distP : ℕ) (parVP : ℕ) (parEP : ℕ) (markP : ℕ) (vBufP : ℕ) (eBufP : ℕ)
      (incEP : ℕ) (incSdP : ℕ) (incCP : ℕ) (medP : ℕ)
      (a1OffP : ℕ) (a1LenP : ℕ) (a2OffP : ℕ) (a2LenP : ℕ) (poolP : ℕ),
      let B := s.W_row.branches.getD s.u []
      ⌜args = [s.u, bPtr, locIdP, distP, parVP, parEP, markP, vBufP, eBufP,
          incEP, incSdP, incCP, medP, a1OffP, a1LenP, a2OffP, a2LenP, poolP, s.poolPos] ∧
        2 ≤ s.Q ∧ s.u < 2 * s.Q * s.Q ∧
        WallEdgeRecInv s.J s.W_row s.Q (elemWallEdgePairs s.Q).length s.st s.joinIds s.c1Of s.c2Of ∧
        (weIncList s.Q (elemWallEdgePairs s.Q).length s.u).length = 3 ∧
        IsBranchLocId s.J.n B s.locId ∧
        s.r0 = s.locId.getD (s.st.incC.getD (3 * s.u) 0) 0 ∧
        IsBranchBfsTree s.J B s.r0 s.vis s.dist s.parV s.parE ∧
        s.meds.length = 2 * s.Q * s.Q ∧
        s.arms.a1Off.length = 3 * s.Q * s.Q ∧ s.arms.a1Len.length = 3 * s.Q * s.Q ∧
        s.arms.a2Off.length = 3 * s.Q * s.Q ∧ s.arms.a2Len.length = 3 * s.Q * s.Q ∧
        s.poolPos + 6 * B.length ≤ s.arms.pool.length ∧
        s.arms.pool.length < 2 ^ w ∧ 8 * s.Q * s.Q < 2 ^ w ∧ B.length + 1 < 2 ^ w⌝ *
      Assn.list bPtr (encList B) * Assn.list locIdP s.locId * Assn.list distP s.dist *
      Assn.list parVP s.parV * Assn.list parEP s.parE * Assn.block markP B.length *
      Assn.block vBufP B.length * Assn.block eBufP B.length * Assn.list incEP s.st.incE *
      Assn.list incSdP s.st.incSide * Assn.list incCP s.st.incC * Assn.list medP s.meds *
      Assn.list a1OffP s.arms.a1Off * Assn.list a1LenP s.arms.a1Len *
      Assn.list a2OffP s.arms.a2Off * Assn.list a2LenP s.arms.a2Len * Assn.list poolP s.arms.pool
  post := fun s args poolPos' =>
    ⨆ (bPtr : ℕ) (locIdP : ℕ) (distP : ℕ) (parVP : ℕ) (parEP : ℕ) (markP : ℕ) (vBufP : ℕ) (eBufP : ℕ)
      (incEP : ℕ) (incSdP : ℕ) (incCP : ℕ) (medP : ℕ)
      (a1OffP : ℕ) (a1LenP : ℕ) (a2OffP : ℕ) (a2LenP : ℕ) (poolP : ℕ) (med : ℕ)
      (a1Off' : List ℕ) (a1Len' : List ℕ) (a2Off' : List ℕ) (a2Len' : List ℕ) (pool' : List ℕ),
      let B := s.W_row.branches.getD s.u []
      ⌜args = [s.u, bPtr, locIdP, distP, parVP, parEP, markP, vBufP, eBufP,
          incEP, incSdP, incCP, medP, a1OffP, a1LenP, a2OffP, a2LenP, poolP, s.poolPos] ∧
        s.poolPos ≤ poolPos' ∧ poolPos' ≤ s.poolPos + 6 * B.length ∧
        a1Off'.length = 3 * s.Q * s.Q ∧ a1Len'.length = 3 * s.Q * s.Q ∧
        a2Off'.length = 3 * s.Q * s.Q ∧ a2Len'.length = 3 * s.Q * s.Q ∧
        pool'.length = s.arms.pool.length ∧ pool'.take s.poolPos = s.arms.pool.take s.poolPos ∧
        (∀ eIdx < (elemWallEdgePairs s.Q).length, ((elemWallEdgePairs s.Q).getD eIdx (0, 0)).1 ≠ s.u →
          a1Off'.getD eIdx 0 = s.arms.a1Off.getD eIdx 0 ∧ a1Len'.getD eIdx 0 = s.arms.a1Len.getD eIdx 0) ∧
        (∀ eIdx < (elemWallEdgePairs s.Q).length, ((elemWallEdgePairs s.Q).getD eIdx (0, 0)).2 ≠ s.u →
          a2Off'.getD eIdx 0 = s.arms.a2Off.getD eIdx 0 ∧ a2Len'.getD eIdx 0 = s.arms.a2Len.getD eIdx 0) ∧
        BranchSlotOk s.J s.W_row s.Q s.u s.st s.c1Of s.c2Of med ⟨a1Off', a1Len', a2Off', a2Len', pool'⟩ poolPos'⌝ *
      Assn.list bPtr (encList B) * Assn.list locIdP s.locId * Assn.list distP s.dist *
      Assn.list parVP s.parV * Assn.list parEP s.parE * Assn.block markP B.length *
      Assn.block vBufP B.length * Assn.block eBufP B.length * Assn.list incEP s.st.incE *
      Assn.list incSdP s.st.incSide * Assn.list incCP s.st.incC *
      Assn.list medP (s.meds.set s.u med) * Assn.list a1OffP a1Off' * Assn.list a1LenP a1Len' *
      Assn.list a2OffP a2Off' * Assn.list a2LenP a2Len' * Assn.list poolP pool'

private abbrev weDeg3Names : List String :=
  ["u", "bPtr", "locIdP", "distP", "parVP", "parEP", "markP", "vBufP", "eBufP",
   "incEP", "incSdP", "incCP", "medP", "a1OffP", "a1LenP", "a2OffP", "a2LenP", "poolP", "poolPos",
   "bLen", "tmp", "s", "c0", "c1", "c2", "r0", "r1", "r2", "m", "d2", "dm", "vLen", "med", "ek", "sdk"]

private lemma weDeg3_se_perm {w : ℕ} {p : Program} {names : List String} {l : List ℕ}
    {c : ℤ} {Hs₁ Hs₂ : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : Hs₁.prod = Hs₂.prod) (hse : SE w p names l c Hs₂ s Q) :
    SE w p names l c Hs₁ s Q := by
  unfold SE at *; rwa [h]

private abbrev weDeg3W10 (s : WeBranchDegInput) :=
  bfsWalkUp s.parV s.parE (· == s.r0) (s.W_row.branches.getD s.u []).length
    (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)

private abbrev weDeg3W2m (s : WeBranchDegInput) :=
  bfsWalkUp s.parV s.parE (fun x => decide (x ∈ (weDeg3W10 s).1)) (s.W_row.branches.getD s.u []).length
    (s.locId.getD (s.st.incC.getD (3 * s.u + 2) 0) 0)

private abbrev weDeg3W1m (s : WeBranchDegInput) :=
  bfsWalkUp s.parV s.parE (· == (weDeg3W2m s).2.2) (s.W_row.branches.getD s.u []).length
    (s.locId.getD (s.st.incC.getD (3 * s.u + 1) 0) 0)

private abbrev weDeg3Wm0 (s : WeBranchDegInput) :=
  bfsWalkUp s.parV s.parE (· == s.r0) (s.W_row.branches.getD s.u []).length (weDeg3W2m s).2.2

/-- CPS helper for all three `storeP` calls (parameterized by `rev`). -/
private lemma weDeg3_step_store {w : ℕ} {p : Program} {storeP rev : ℕ}
    (hst : Meets w p storeP ((weStoreArmSpec w).withCost fun s _ => 135 * s.vLen + 110))
    {u bPtr locIdP distP parVP parEP markP vBufP eBufP incEP incSdP incCP medP
     a1OffP a1LenP a2OffP a2LenP poolP poolPos bLen tmp s3u c0 c1 c2 r0 r1 r2 m d2 dm vLen med ek sdk : ℕ}
    {budget : ℤ} {rest : Stmt} {Q : Outcome → Regs → Assn}
    {B locId dist incE incSide incC meds1 parV parE mark' vBuf eBuf pool a1O a1L a2O a2L : List ℕ}
    (hw1 : 1 < 2 ^ w) (hrev : rev < 2 ^ w) (hek : ek < a1O.length)
    (hl1 : a1L.length = a1O.length) (hl2 : a2O.length = a1O.length) (hl3 : a2L.length = a1O.length)
    (hvPos : 1 ≤ vLen) (hvB : vLen ≤ vBuf.length) (heB : vLen - 1 ≤ eBuf.length)
    (hpB : poolPos + vLen + (vLen - 1) ≤ pool.length) (hpF : pool.length < 2 ^ w)
    (hcont : ∀ (pool' a1O' a1L' a2O' a2L' : List ℕ) (budget' : ℤ),
      pool'.length = pool.length →
      pool'.take poolPos = pool.take poolPos →
      decodePoolArm pool' poolPos vLen =
        (if rev = 0 then ⟨vBuf.take vLen, eBuf.take (vLen - 1)⟩
         else reversePath ⟨vBuf.take vLen, eBuf.take (vLen - 1)⟩) →
      (if sdk = 0 then a1O.set ek poolPos else a1O) = a1O' →
      (if sdk = 0 then a1L.set ek vLen else a1L) = a1L' →
      (if sdk = 0 then a2O else a2O.set ek poolPos) = a2O' →
      (if sdk = 0 then a2L else a2L.set ek vLen) = a2L' →
      budget - (135 * vLen + 110 : ℤ) - 20 ≤ budget' →
      SE w p weDeg3Names
        [u, bPtr, locIdP, distP, parVP, parEP, markP, vBufP, eBufP,
         incEP, incSdP, incCP, medP, a1OffP, a1LenP, a2OffP, a2LenP, poolP,
         poolPos + vLen + (vLen - 1), bLen, tmp, s3u, c0, c1, c2, r0, r1, r2, m, d2, dm, vLen, med, ek, sdk]
        budget'
        [Assn.list locIdP locId, Assn.list distP dist, Assn.list incEP incE,
         Assn.list incSdP incSide, Assn.list incCP incC, Assn.list medP meds1,
         Assn.list markP mark', Assn.list bPtr (encList B), Assn.list parVP parV,
         Assn.list parEP parE, Assn.list vBufP vBuf, Assn.list eBufP eBuf,
         Assn.list poolP pool', Assn.list a1OffP a1O', Assn.list a1LenP a1L',
         Assn.list a2OffP a2O', Assn.list a2LenP a2L']
        rest Q) :
    SE w p weDeg3Names
      [u, bPtr, locIdP, distP, parVP, parEP, markP, vBufP, eBufP,
       incEP, incSdP, incCP, medP, a1OffP, a1LenP, a2OffP, a2LenP, poolP,
       poolPos, bLen, tmp, s3u, c0, c1, c2, r0, r1, r2, m, d2, dm, vLen, med, ek, sdk]
      budget
      [Assn.list locIdP locId, Assn.list distP dist, Assn.list incEP incE,
       Assn.list incSdP incSide, Assn.list incCP incC, Assn.list medP meds1,
       Assn.list markP mark', Assn.list poolP pool, Assn.list a1OffP a1O,
       Assn.list a1LenP a1L, Assn.list a2OffP a2O, Assn.list a2LenP a2L,
       Assn.list bPtr (encList B), Assn.list parVP parV, Assn.list parEP parE,
       Assn.list vBufP vBuf, Assn.list eBufP eBuf]
      (Stmt.call 18 storeP
         [Expr.reg 33, Expr.reg 34, Expr.reg 7, Expr.reg 8, Expr.reg 31, Expr.const rev,
          Expr.reg 17, Expr.reg 18, Expr.reg 13, Expr.reg 14, Expr.reg 15, Expr.reg 16] ;; rest) Q := by
  dsimp only [weDeg3Names]
  sep_step from (⟨ek, sdk, vBuf, eBuf, vLen, rev, poolPos, ⟨a1O, a1L, a2O, a2L, pool⟩⟩ : WeStoreArmInput)
    with hpL hpTake harm_eq
  subst hpoolPos_1
  refine hcont pool' _ _ _ _ _ hpL hpTake harm_eq rfl rfl rfl rfl ?_
  wr_omega

/-- Unified CPS helper for `traceVertP` #1 (`isArm1 = true`: `r1 → m`, offset `1`) and
    `traceVertP` #2 (`isArm1 = false`: `m → r0`, offset `0`) plus `(ek, sdk)` load. -/
private lemma weDeg3_step_trace {w : ℕ} {p : Program} {traceVertP : ℕ} (isArm1 : Bool)
    (htv : Meets w p traceVertP ((weTraceToVertSpec w).withCost fun s _ => 80 * s.B.length + 55))
    {J : Graph} {B vis dist parV parE locId incE incSide incC meds1 mark' vBuf eBuf pool a1O a1L a2O a2L : List ℕ}
    {u bPtr locIdP distP parVP parEP markP vBufP eBufP incEP incSdP incCP medP
     a1OffP a1LenP a2OffP a2LenP poolP poolPos bLen tmp s3u c0 c1 c2 r0 r1 r2 m d2 dm vLen med ek sdk : ℕ}
    {budget : ℤ} {rest : Stmt} {Q : Outcome → Regs → Assn}
    (hT : IsBranchBfsTree J B r0 vis dist parV parE)
    (hstart_lt : (if isArm1 then r1 else m) < B.length)
    (hstop_lt : (if isArm1 then m else r0) < B.length)
    (hstop_on : (if isArm1 then m else r0) ∈
      (bfsWalkUp parV parE (· == r0) B.length (if isArm1 then r1 else m)).1)
    (hvL : vBuf.length = B.length) (heL : eBuf.length = B.length) (hBfit : B.length + 1 < 2 ^ w)
    (hs_incE : (if isArm1 then s3u + 1 else s3u) < incE.length)
    (hs_incSd : (if isArm1 then s3u + 1 else s3u) < incSide.length)
    (hcont : ∀ (vBuf' eBuf' : List ℕ) (budget' : ℤ),
      vBuf'.length = B.length → eBuf'.length = B.length →
      let wk := bfsWalkUp parV parE (· == (if isArm1 then m else r0)) B.length (if isArm1 then r1 else m)
      let idx := if isArm1 then s3u + 1 else s3u
      vBuf'.take wk.1.length = wk.1.map (B.getD · 0) →
      eBuf'.take wk.2.1.length = wk.2.1 →
      budget - (80 * B.length + 55 : ℤ) - 35 ≤ budget' →
      SE w p weDeg3Names
        [u, bPtr, locIdP, distP, parVP, parEP, markP, vBufP, eBufP,
         incEP, incSdP, incCP, medP, a1OffP, a1LenP, a2OffP, a2LenP, poolP,
         poolPos, bLen, tmp, s3u, c0, c1, c2, r0, r1, r2, m, d2, dm,
         wk.1.length, med, incE.getD idx 0, incSide.getD idx 0]
        budget'
        [Assn.list locIdP locId, Assn.list distP dist, Assn.list incEP incE,
         Assn.list incSdP incSide, Assn.list incCP incC, Assn.list medP meds1,
         Assn.list markP mark', Assn.list poolP pool, Assn.list a1OffP a1O,
         Assn.list a1LenP a1L, Assn.list a2OffP a2O, Assn.list a2LenP a2L,
         Assn.list bPtr (encList B), Assn.list parVP parV, Assn.list parEP parE,
         Assn.list vBufP vBuf', Assn.list eBufP eBuf']
        rest Q) :
    SE w p weDeg3Names
      [u, bPtr, locIdP, distP, parVP, parEP, markP, vBufP, eBufP,
       incEP, incSdP, incCP, medP, a1OffP, a1LenP, a2OffP, a2LenP, poolP,
       poolPos, bLen, tmp, s3u, c0, c1, c2, r0, r1, r2, m, d2, dm, vLen, med, ek, sdk]
      budget
      [Assn.list locIdP locId, Assn.list distP dist, Assn.list incEP incE,
       Assn.list incSdP incSide, Assn.list incCP incC, Assn.list medP meds1,
       Assn.list markP mark', Assn.list bPtr (encList B), Assn.list parVP parV,
       Assn.list parEP parE, Assn.list vBufP vBuf, Assn.list eBufP eBuf,
       Assn.list poolP pool, Assn.list a1OffP a1O, Assn.list a1LenP a1L,
       Assn.list a2OffP a2O, Assn.list a2LenP a2L]
      (if isArm1 then
         (Stmt.call 31 traceVertP [Expr.reg 26, Expr.reg 28, Expr.reg 1, Expr.reg 4, Expr.reg 5, Expr.reg 7, Expr.reg 8] ;;
          Stmt.assign 33 (Expr.bin BinOp.add (Expr.bin BinOp.add (Expr.reg 9) (Expr.reg 21)) (Expr.const 1)).load ;;
          Stmt.assign 34 (Expr.bin BinOp.add (Expr.bin BinOp.add (Expr.reg 10) (Expr.reg 21)) (Expr.const 1)).load ;;
          rest)
       else
         (Stmt.call 31 traceVertP [Expr.reg 28, Expr.reg 25, Expr.reg 1, Expr.reg 4, Expr.reg 5, Expr.reg 7, Expr.reg 8] ;;
          Stmt.assign 33 (Expr.bin BinOp.add (Expr.reg 9) (Expr.reg 21)).load ;;
          Stmt.assign 34 (Expr.bin BinOp.add (Expr.reg 10) (Expr.reg 21)).load ;;
          rest)) Q := by
  cases isArm1 <;> simp only [↓reduceIte, Bool.false_eq_true] at hstart_lt hstop_lt hstop_on hs_incE hs_incSd hcont ⊢ <;>
    dsimp only [weDeg3Names]
  · sep_step from (⟨J, B, r0, m, r0, vis, dist, parV, parE, vBuf, eBuf⟩ : WeTraceToVertInput)
      with hvB' heB' hvT' heT'
    subst hvLen_1; sep_step; sep_step
    rw [← we_getD_lt (d := 0) hs_incE, ← we_getD_lt (d := 0) hs_incSd]
    exact hcont vBuf' eBuf' _ hvB' heB' hvT' heT' (by wr_omega)
  · sep_step from (⟨J, B, r0, r1, m, vis, dist, parV, parE, vBuf, eBuf⟩ : WeTraceToVertInput)
      with hvB' heB' hvT' heT'
    subst hvLen_1
    sep_step with hek_s; rw [← we_getD_lt (d := 0) hs_incE] at hek_s; subst hek_s
    sep_step with hsdk_s; rw [← we_getD_lt (d := 0) hs_incSd] at hsdk_s; subst hsdk_s
    exact hcont vBuf' eBuf' _ hvB' heB' hvT' heT' (by wr_omega)

/-- Final `Stmt.ret` step of `weBranchDeg3_meets`. -/
private lemma weDeg3_ret {w : ℕ} {p : Program} {s : WeBranchDegInput}
    {bPtr locIdP distP parVP parEP markP vBufP eBufP incEP incSdP incCP medP
     a1OffP a1LenP a2OffP a2LenP poolP tmp d2 dm e0 pPos3 : ℕ}
    {budget : ℤ}
    {mark' vBuf3 eBuf3 pool3 a1O3 a1L3 a2O3 a2L3 : List ℕ}
    (hmkL : mark'.length = (s.W_row.branches.getD s.u []).length)
    (hvB3L : vBuf3.length = (s.W_row.branches.getD s.u []).length)
    (heB3L : eBuf3.length = (s.W_row.branches.getD s.u []).length)
    (hpPos_ge : s.poolPos ≤ pPos3)
    (hpost : weDeg3PostCore s ((s.W_row.branches.getD s.u []).getD (weDeg3W2m s).2.2 0)
      a1O3 a1L3 a2O3 a2L3 pool3 pPos3)
    (hbud : (5 : ℤ) ≤ budget) :
    let B := s.W_row.branches.getD s.u []
    let c0 := s.st.incC.getD (3 * s.u) 0
    let c1 := s.st.incC.getD (3 * s.u + 1) 0
    let c2 := s.st.incC.getD (3 * s.u + 2) 0
    let m := (weDeg3W2m s).2.2
    SE w p weDeg3Names
      [s.u, bPtr, locIdP, distP, parVP, parEP, markP, vBufP, eBufP,
       incEP, incSdP, incCP, medP, a1OffP, a1LenP, a2OffP, a2LenP, poolP,
       pPos3, B.length, tmp, 3 * s.u, c0, c1, c2, s.r0, s.locId.getD c1 0, s.locId.getD c2 0,
       m, d2, dm, (weDeg3Wm0 s).1.length, B.getD m 0, e0, s.st.incSide.getD (3 * s.u) 0]
      budget
      [Assn.list locIdP s.locId, Assn.list distP s.dist, Assn.list incEP s.st.incE,
       Assn.list incSdP s.st.incSide, Assn.list incCP s.st.incC,
       Assn.list medP (s.meds.set s.u (B.getD m 0)),
       Assn.list markP mark', Assn.list bPtr (encList B), Assn.list parVP s.parV,
       Assn.list parEP s.parE, Assn.list vBufP vBuf3, Assn.list eBufP eBuf3,
       Assn.list poolP pool3, Assn.list a1OffP a1O3, Assn.list a1LenP a1L3,
       Assn.list a2OffP a2O3, Assn.list a2LenP a2L3]
      (Stmt.ret (Expr.reg 18))
      (fun o _ =>
        ((weBranchDeg3Spec w).withCost fun s _ => 820 * (s.W_row.branches.getD s.u []).length + 750).post s
          [s.u, bPtr, locIdP, distP, parVP, parEP, markP, vBufP, eBufP,
           incEP, incSdP, incCP, medP, a1OffP, a1LenP, a2OffP, a2LenP, poolP, s.poolPos] o.value) := by
  intro B c0 c1 c2 m
  rcases hpost with ⟨hp3_le, ha1O3L, ha1L3L, ha2O3L, ha2L3L, hp3L', htake03, hunt1, hunt2, hbsok⟩
  dsimp only [weDeg3Names]
  sep_apply Assn.list_le_block (a := markP) hmkL
  sep_apply Assn.list_le_block (a := vBufP) hvB3L
  sep_apply Assn.list_le_block (a := eBufP) heB3L
  sep_run

private lemma weDeg3_arm_len {xs xs' : List ℕ} {c : Prop} [Decidable c] {i v k : ℕ}
    (heq : (if c then xs.set i v else xs) = xs') (hL : xs.length = k) : xs'.length = k := by
  rw [← heq]; split_ifs <;> simp [hL]

private lemma weDeg3_arm_len' {xs xs' : List ℕ} {c : Prop} [Decidable c] {i v k : ℕ}
    (heq : (if c then xs else xs.set i v) = xs') (hL : xs.length = k) : xs'.length = k := by
  rw [← heq]; split_ifs <;> simp [hL]

/-- Middle section of `weBranchDeg3`: compute `vLen`, write `med`, load `(ek, sdk)` for arm 2,
    then run the three store/trace phases via CPS helpers. -/
private lemma weDeg3_mid {w : ℕ} {p : Program} {traceVertP storeP : ℕ}
    (htv : Meets w p traceVertP ((weTraceToVertSpec w).withCost fun s _ => 80 * s.B.length + 55))
    (hst : Meets w p storeP ((weStoreArmSpec w).withCost fun s _ => 135 * s.vLen + 110))
    {s : WeBranchDegInput}
    {bPtr locIdP distP parVP parEP markP vBufP eBufP incEP incSdP incCP medP
     a1OffP a1LenP a2OffP a2LenP poolP tmp : ℕ}
    {budget : ℤ} {mark' vBuf1 eBuf1 : List ℕ}
    (hQ : 2 ≤ s.Q) (hu : s.u < 2 * s.Q * s.Q)
    (hinv : WallEdgeRecInv s.J s.W_row s.Q (elemWallEdgePairs s.Q).length s.st s.joinIds s.c1Of s.c2Of)
    (hdeg : (weIncList s.Q (elemWallEdgePairs s.Q).length s.u).length = 3)
    (hloc : IsBranchLocId s.J.n (s.W_row.branches.getD s.u []) s.locId)
    (hr0_eq : s.r0 = s.locId.getD (s.st.incC.getD (3 * s.u) 0) 0)
    (hT : IsBranchBfsTree s.J (s.W_row.branches.getD s.u []) s.r0 s.vis s.dist s.parV s.parE)
    (hmedL : s.meds.length = 2 * s.Q * s.Q)
    (ha1O : s.arms.a1Off.length = 3 * s.Q * s.Q) (ha1L : s.arms.a1Len.length = 3 * s.Q * s.Q)
    (ha2O : s.arms.a2Off.length = 3 * s.Q * s.Q) (ha2L : s.arms.a2Len.length = 3 * s.Q * s.Q)
    (hpoolB : s.poolPos + 6 * (s.W_row.branches.getD s.u []).length ≤ s.arms.pool.length)
    (hpoolF : s.arms.pool.length < 2 ^ w) (h8Q : 8 * s.Q * s.Q < 2 ^ w)
    (hBfit : (s.W_row.branches.getD s.u []).length + 1 < 2 ^ w)
    (hmkL : mark'.length = (s.W_row.branches.getD s.u []).length)
    (hvB1L : vBuf1.length = (s.W_row.branches.getD s.u []).length)
    (heB1L : eBuf1.length = (s.W_row.branches.getD s.u []).length)
    (hvTake2 : vBuf1.take (weDeg3W2m s).1.length =
      (weDeg3W2m s).1.map ((s.W_row.branches.getD s.u []).getD · 0))
    (heTake2 : eBuf1.take (weDeg3W2m s).2.1.length = (weDeg3W2m s).2.1)
    (hmkIff : ∀ x < (s.W_row.branches.getD s.u []).length, mark'.getD x 0 = 1 ↔ x ∈ (weDeg3W10 s).1)
    (hbud : (650 * (s.W_row.branches.getD s.u []).length + 560 : ℤ) ≤ budget) :
    let B := s.W_row.branches.getD s.u []
    let c0 := s.st.incC.getD (3 * s.u) 0
    let c1 := s.st.incC.getD (3 * s.u + 1) 0
    let c2 := s.st.incC.getD (3 * s.u + 2) 0
    SE w p weDeg3Names
      [s.u, bPtr, locIdP, distP, parVP, parEP, markP, vBufP, eBufP,
       incEP, incSdP, incCP, medP, a1OffP, a1LenP, a2OffP, a2LenP, poolP,
       s.poolPos, B.length, tmp, 3 * s.u, c0, c1, c2, s.r0, s.locId.getD c1 0, s.locId.getD c2 0,
       (weDeg3W2m s).2.2, 0, 0, 0, 0, 0, 0]
      budget
      [Assn.list locIdP s.locId, Assn.list distP s.dist, Assn.list incEP s.st.incE,
       Assn.list incSdP s.st.incSide, Assn.list incCP s.st.incC, Assn.list medP s.meds,
       Assn.list a1OffP s.arms.a1Off, Assn.list a1LenP s.arms.a1Len,
       Assn.list a2OffP s.arms.a2Off, Assn.list a2LenP s.arms.a2Len,
       Assn.list poolP s.arms.pool, Assn.list bPtr (encList B),
       Assn.list parVP s.parV, Assn.list parEP s.parE, Assn.list markP mark',
       Assn.list vBufP vBuf1, Assn.list eBufP eBuf1]
      (Stmt.assign 29 (Expr.bin BinOp.add (Expr.reg 3) (Expr.reg 27)).load ;;
       Stmt.assign 30 (Expr.bin BinOp.add (Expr.reg 3) (Expr.reg 28)).load ;;
       Stmt.assign 31 (Expr.bin BinOp.add (Expr.bin BinOp.sub (Expr.reg 29) (Expr.reg 30)) (Expr.const 1)) ;;
       Stmt.assign 32 (Expr.bin BinOp.add (Expr.bin BinOp.add (Expr.reg 1) (Expr.const 1)) (Expr.reg 28)).load ;;
       Stmt.store (Expr.bin BinOp.add (Expr.reg 12) (Expr.reg 0)) (Expr.reg 32) ;;
       Stmt.assign 33 (Expr.bin BinOp.add (Expr.bin BinOp.add (Expr.reg 9) (Expr.reg 21)) (Expr.const 2)).load ;;
       Stmt.assign 34 (Expr.bin BinOp.add (Expr.bin BinOp.add (Expr.reg 10) (Expr.reg 21)) (Expr.const 2)).load ;;
       Stmt.call 18 storeP
         [Expr.reg 33, Expr.reg 34, Expr.reg 7, Expr.reg 8, Expr.reg 31, Expr.const 1,
          Expr.reg 17, Expr.reg 18, Expr.reg 13, Expr.reg 14, Expr.reg 15, Expr.reg 16] ;;
       Stmt.call 31 traceVertP
         [Expr.reg 26, Expr.reg 28, Expr.reg 1, Expr.reg 4, Expr.reg 5, Expr.reg 7, Expr.reg 8] ;;
       Stmt.assign 33 (Expr.bin BinOp.add (Expr.bin BinOp.add (Expr.reg 9) (Expr.reg 21)) (Expr.const 1)).load ;;
       Stmt.assign 34 (Expr.bin BinOp.add (Expr.bin BinOp.add (Expr.reg 10) (Expr.reg 21)) (Expr.const 1)).load ;;
       Stmt.call 18 storeP
         [Expr.reg 33, Expr.reg 34, Expr.reg 7, Expr.reg 8, Expr.reg 31, Expr.const 1,
          Expr.reg 17, Expr.reg 18, Expr.reg 13, Expr.reg 14, Expr.reg 15, Expr.reg 16] ;;
       Stmt.call 31 traceVertP
         [Expr.reg 28, Expr.reg 25, Expr.reg 1, Expr.reg 4, Expr.reg 5, Expr.reg 7, Expr.reg 8] ;;
       Stmt.assign 33 (Expr.bin BinOp.add (Expr.reg 9) (Expr.reg 21)).load ;;
       Stmt.assign 34 (Expr.bin BinOp.add (Expr.reg 10) (Expr.reg 21)).load ;;
       Stmt.call 18 storeP
         [Expr.reg 33, Expr.reg 34, Expr.reg 7, Expr.reg 8, Expr.reg 31, Expr.const 0,
          Expr.reg 17, Expr.reg 18, Expr.reg 13, Expr.reg 14, Expr.reg 15, Expr.reg 16] ;;
       Stmt.ret (Expr.reg 18))
      (fun o _ =>
        ((weBranchDeg3Spec w).withCost fun s _ => 820 * (s.W_row.branches.getD s.u []).length + 750).post s
          [s.u, bPtr, locIdP, distP, parVP, parEP, markP, vBufP, eBufP,
           incEP, incSdP, incCP, medP, a1OffP, a1LenP, a2OffP, a2LenP, poolP, s.poolPos] o.value) := by
  intro B c0 c1 c2
  have hw1 : 1 < 2 ^ w := by wr_nlinarith only [hQ, h8Q]
  have hBpos : 0 < B.length := Nat.zero_lt_of_lt hT.2.2.1
  wr_set numE := (elemWallEdgePairs s.Q).length
  have hsi0 := we_slot_info hinv hu (r := 0) (by rw [hdeg]; decide)
  have hsi1 := we_slot_info hinv hu (r := 1) (by rw [hdeg]; decide)
  have hsi2 := we_slot_info hinv hu (r := 2) (by rw [hdeg]; decide)
  wr_set e0 := (weIncList s.Q numE s.u)[0]'(by dsimp [numE]; rw [hdeg]; decide)
  wr_set e1 := (weIncList s.Q numE s.u)[1]'(by dsimp [numE]; rw [hdeg]; decide)
  wr_set e2 := (weIncList s.Q numE s.u)[2]'(by dsimp [numE]; rw [hdeg]; decide)
  have hr1_lt : s.locId.getD c1 0 < B.length := (we_locId_of_mem hloc hsi1.2.2.2.2.2.2.2.2).1
  have hr2_lt : s.locId.getD c2 0 < B.length := (we_locId_of_mem hloc hsi2.2.2.2.2.2.2.2.2).1
  have hr0_lt : s.r0 < B.length := hT.2.2.1
  obtain ⟨_, _, hm_lt, hm_in_w10, hdm_le_d2, hw2m_vlen, _, hw2m_vlen_pos, hw2m_vlen_le⟩ :=
    we_deg3_mark_walk_facts hT hr1_lt hr2_lt hmkIff
  obtain ⟨hw1m_vlen_pos, hw1m_vlen_le, _, hr0_on_wm0, hwm0_vlen_pos, hwm0_vlen_le, _⟩ :=
    we_deg3_arms_len_facts hT hr1_lt hr2_lt
  have hdistL : s.dist.length = B.length := hT.2.2.2.2.1
  have hd2_lt : s.dist.getD (s.locId.getD c2 0) 0 < B.length := isBranchBfsTree_dist_lt hT hr2_lt
  have hr2_dist : s.locId.getD c2 0 < s.dist.length := by rw [hdistL]; exact hr2_lt
  have hm_dist : (weDeg3W2m s).2.2 < s.dist.length := by rw [hdistL]; exact hm_lt
  have h3u_lt : 3 * s.u + 2 < 3 * (2 * s.Q * s.Q) := by clear * - hu; wr_omega
  have h3u_incE : 3 * s.u + 2 < s.st.incE.length := by rw [hinv.2.2.1]; exact h3u_lt
  have h3u_incSd : 3 * s.u + 2 < s.st.incSide.length := by rw [hinv.2.2.2.1]; exact h3u_lt
  have hBenc : Assn.list bPtr (encList B) = (bPtr ↦ B.length) * Assn.list (bPtr + 1) B := by
    simp [encList, Assn.list_cons]
  dsimp only [weDeg3Names]
  sep_step with hd2_s; rw [← we_getD_lt (d := 0) hr2_dist] at hd2_s; subst hd2_s
  sep_step with hdm_s; rw [← we_getD_lt (d := 0) hm_dist] at hdm_s; subst hdm_s
  sep_step with hvLen_s; rw [← hw2m_vlen] at hvLen_s; subst hvLen_s
  sep_apply hBenc
  sep_step with hmed; rw [← we_getD_lt (d := 0) hm_lt] at hmed; subst hmed
  sep_apply hBenc.symm
  sep_step
  sep_step with he2_s; rw [← we_getD_lt (d := 0) (by wr_omega), hsi2.2.2.2.2.1] at he2_s; subst he2_s
  sep_step with hsd2_s; rw [← we_getD_lt (d := 0) (by wr_omega)] at hsd2_s; subst hsd2_s
  refine weDeg3_se_perm (by simp only [List.prod_cons, List.prod_nil]; ac_rfl)
    (weDeg3_step_store (rev := 1) hst hw1 hw1 (by rw [ha1O]; exact hsi2.2.1)
      (ha1L.trans ha1O.symm) (ha2O.trans ha1O.symm) (ha2L.trans ha1O.symm)
      hw2m_vlen_pos (by rw [hvB1L]; exact hw2m_vlen_le)
      (by rw [heB1L]; exact Nat.le_trans (Nat.sub_le _ _) hw2m_vlen_le)
      (by dsimp only [B, weDeg3W2m, weDeg3W10] at *; clear * - hpoolB hw2m_vlen_le; wr_omega) hpoolF
      fun pool1 a1O1 a1L1 a2O1 a2L1 bud1 hp1L hp1Take harm2_eq ha1O1_eq ha1L1_eq ha2O1_eq ha2L1_eq hbud1 => ?_)
  have ha1O1L := weDeg3_arm_len ha1O1_eq ha1O; have ha1L1L := weDeg3_arm_len ha1L1_eq ha1L
  have ha2O1L := weDeg3_arm_len' ha2O1_eq ha2O; have ha2L1L := weDeg3_arm_len' ha2L1_eq ha2L
  refine weDeg3_step_trace true htv hT hr1_lt hm_lt hm_in_w10 hvB1L heB1L hBfit
    (Nat.lt_of_succ_lt h3u_incE) (Nat.lt_of_succ_lt h3u_incSd)
    fun vBuf2 eBuf2 bud2 hvB2L heB2L hvTake1 heTake1 hbud2 => ?_
  simp only [↓reduceIte] at hvTake1 heTake1 ⊢
  rw [hsi1.2.2.2.2.1]
  refine weDeg3_step_store (rev := 1) hst hw1 hw1 (by rw [ha1O1L]; exact hsi1.2.1)
    (ha1L1L.trans ha1O1L.symm) (ha2O1L.trans ha1O1L.symm) (ha2L1L.trans ha1O1L.symm)
    hw1m_vlen_pos (by rw [hvB2L]; exact hw1m_vlen_le)
    (by rw [heB2L]; exact Nat.le_trans (Nat.sub_le _ _) hw1m_vlen_le)
    (by dsimp only [B, c1, c2, weDeg3W2m, weDeg3W10] at *; clear * - hpoolB hp1L hw2m_vlen_le hw1m_vlen_le; wr_omega)
    (by rw [hp1L]; exact hpoolF)
    fun pool2 a1O2 a1L2 a2O2 a2L2 bud3 hp2L hp2Take harm1_eq ha1O2_eq ha1L2_eq ha2O2_eq ha2L2_eq hbud3 => ?_
  have ha1O2L := weDeg3_arm_len ha1O2_eq ha1O1L; have ha1L2L := weDeg3_arm_len ha1L2_eq ha1L1L
  have ha2O2L := weDeg3_arm_len' ha2O2_eq ha2O1L; have ha2L2L := weDeg3_arm_len' ha2L2_eq ha2L1L
  refine weDeg3_step_trace false htv hT hm_lt hr0_lt hr0_on_wm0 hvB2L heB2L hBfit
    (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt h3u_incE))
    (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt h3u_incSd))
    fun vBuf3 eBuf3 bud4 hvB3L heB3L hvTake0 heTake0 hbud4 => ?_
  simp only [↓reduceIte, Bool.false_eq_true] at hvTake0 heTake0 ⊢
  have hs0E : s.st.incE.getD (3 * s.u) 0 = e0 := hsi0.2.2.2.2.1
  rw [hs0E]
  refine weDeg3_step_store (rev := 0) hst hw1 (Nat.zero_lt_of_lt hw1) (by rw [ha1O2L]; exact hsi0.2.1)
    (ha1L2L.trans ha1O2L.symm) (ha2O2L.trans ha1O2L.symm) (ha2L2L.trans ha1O2L.symm)
    hwm0_vlen_pos (by rw [hvB3L]; exact hwm0_vlen_le)
    (by rw [heB3L]; exact Nat.le_trans (Nat.sub_le _ _) hwm0_vlen_le)
    (by dsimp only [B, c1, c2, weDeg3W2m, weDeg3W10] at *; clear * - hpoolB hp1L hp2L hw2m_vlen_le hw1m_vlen_le hwm0_vlen_le; wr_omega)
    (by rw [hp2L, hp1L]; exact hpoolF)
    fun pool3 a1O3 a1L3 a2O3 a2L3 bud5 hp3L hp3Take harm0_eq ha1O3_eq ha1L3_eq ha2O3_eq ha2L3_eq hbud5 => ?_
  have ha1O3L := weDeg3_arm_len ha1O3_eq ha1O2L; have ha1L3L := weDeg3_arm_len ha1L3_eq ha1L2L
  have ha2O3L := weDeg3_arm_len' ha2O3_eq ha2O2L; have ha2L3L := weDeg3_arm_len' ha2L3_eq ha2L2L
  have htake03 : pool3.take s.poolPos = s.arms.pool.take s.poolPos := by
    wr_set p1 := s.poolPos + (weDeg3W2m s).1.length + ((weDeg3W2m s).1.length - 1)
    wr_set p2 := p1 + (weDeg3W1m s).1.length + ((weDeg3W1m s).1.length - 1)
    have h1 : pool3.take s.poolPos = (pool3.take p2).take s.poolPos := by
      rw [List.take_take, Nat.min_eq_left (by dsimp only [p2, p1]; wr_omega)]
    have h2 : pool2.take s.poolPos = (pool2.take p1).take s.poolPos := by
      rw [List.take_take, Nat.min_eq_left (by dsimp only [p1]; wr_omega)]
    rw [h1, hp3Take, List.take_take, Nat.min_eq_left (by dsimp only [p2, p1]; wr_omega),
      h2, hp2Take, List.take_take, Nat.min_eq_left (by dsimp only [p1]; wr_omega), hp1Take]
  refine weDeg3_ret hmkL hvB3L heB3L (by wr_omega) ?_
    (by dsimp only [B, c1, c2, weDeg3W2m, weDeg3W10] at *; clear * - hbud hbud1 hbud2 hbud3 hbud4 hbud5 hBpos hw2m_vlen_le hw1m_vlen_le hwm0_vlen_le; wr_omega)
  refine ⟨by dsimp only [B, c1, c2, weDeg3W2m, weDeg3W10, weDeg3W1m, weDeg3Wm0] at *; clear * - hw2m_vlen_le hw1m_vlen_le hwm0_vlen_le; wr_omega,
    ha1O3L, ha1L3L, ha2O3L, ha2L3L, hp3L.trans (hp2L.trans hp1L), htake03, ?_⟩
  subst ha1O3_eq ha1L3_eq ha2O3_eq ha2L3_eq ha1O2_eq ha1L2_eq ha2O2_eq ha2L2_eq
    ha1O1_eq ha1L1_eq ha2O1_eq ha2L1_eq
  exact we_deg3_post hu hinv hdeg hloc hr0_eq hT ha1O ha1L ha2O ha2L
    hvTake2 heTake2 harm2_eq hp2Take hvTake1 heTake1 harm1_eq hp3Take hvTake0 heTake0 harm0_eq

/-- Correctness of `weBranchDeg3`. -/
theorem weBranchDeg3_meets {w : ℕ} {p : Program} {f fillP traceMarkP traceToMarkP traceVertP storeP : ℕ}
    (hp : p.procs[f]? = some (weBranchDeg3 fillP traceMarkP traceToMarkP traceVertP storeP))
    (hfill : Meets w p fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10))
    (htm : Meets w p traceMarkP ((weTraceMarkSpec w).withCost fun s _ => 45 * s.B.length + 30))
    (httm : Meets w p traceToMarkP ((weTraceToMarkSpec w).withCost fun s _ => 75 * s.B.length + 50))
    (htv : Meets w p traceVertP ((weTraceToVertSpec w).withCost fun s _ => 80 * s.B.length + 55))
    (hst : Meets w p storeP ((weStoreArmSpec w).withCost fun s _ => 135 * s.vLen + 110)) :
    Meets w p f ((weBranchDeg3Spec w).withCost fun s _ =>
      820 * (s.W_row.branches.getD s.u []).length + 750) := by
  sep_enter s with hQ hu hinv hdeg hloc hr0_eq hT hmedL ha1O ha1L ha2O ha2L hpoolB hpoolF h8Q hBfit
  have hw1 : 1 < 2 ^ w := by wr_nlinarith only [hQ, h8Q]
  wr_set B := s.W_row.branches.getD s.u []
  have hBpos : 0 < B.length := Nat.zero_lt_of_lt hT.2.2.1
  wr_set c0 := s.st.incC.getD (3 * s.u) 0
  wr_set c1 := s.st.incC.getD (3 * s.u + 1) 0
  wr_set c2 := s.st.incC.getD (3 * s.u + 2) 0
  have hsi0 := we_slot_info hinv hu (r := 0) (by rw [hdeg]; decide)
  have hsi1 := we_slot_info hinv hu (r := 1) (by rw [hdeg]; decide)
  have hsi2 := we_slot_info hinv hu (r := 2) (by rw [hdeg]; decide)
  have hc0_loc : c0 < s.locId.length := by rw [hloc.1]; exact hsi0.2.2.2.2.2.2.2.1
  have hc1_loc : c1 < s.locId.length := by rw [hloc.1]; exact hsi1.2.2.2.2.2.2.2.1
  have hc2_loc : c2 < s.locId.length := by rw [hloc.1]; exact hsi2.2.2.2.2.2.2.2.1
  have hr1_lt : s.locId.getD c1 0 < B.length := (we_locId_of_mem hloc hsi1.2.2.2.2.2.2.2.2).1
  have hr2_lt : s.locId.getD c2 0 < B.length := (we_locId_of_mem hloc hsi2.2.2.2.2.2.2.2.2).1
  have h3u_lt : 3 * s.u + 2 < 3 * (2 * s.Q * s.Q) := by clear * - hu; wr_omega
  have h3u_incC : 3 * s.u + 2 < s.st.incC.length := by rw [hinv.2.2.2.2.1]; exact h3u_lt
  have hBenc : Assn.list bPtr (encList B) = (bPtr ↦ B.length) * Assn.list (bPtr + 1) B := by
    simp [encList, Assn.list_cons]
  sep_apply hBenc
  sep_apply we_list_of_block markP B.length
  sep_apply we_list_of_block vBufP B.length
  sep_apply we_list_of_block eBufP B.length
  have hmk0L : buf.length = B.length := by assumption
  have hv0L : buf_1.length = B.length := by assumption
  have he0L : buf_2.length = B.length := by assumption
  sep_step
  sep_step from (buf, 0)
  sep_step with hs_s; rw [show s.u + s.u + s.u = 3 * s.u by wr_omega] at hs_s; subst hs_s
  sep_step with hc0_s; rw [← we_getD_lt (d := 0) (by wr_omega)] at hc0_s; subst hc0_s
  sep_step with hc1_s; rw [← we_getD_lt (d := 0) (by wr_omega)] at hc1_s; subst hc1_s
  sep_step with hc2_s; rw [← we_getD_lt (d := 0) (by wr_omega)] at hc2_s; subst hc2_s
  sep_step with hr0_s; rw [← we_getD_lt (d := 0) hc0_loc, ← hr0_eq] at hr0_s; subst hr0_s
  sep_step with hr1_s; rw [← we_getD_lt (d := 0) hc1_loc] at hr1_s; subst hr1_s
  sep_step with hr2_s; rw [← we_getD_lt (d := 0) hc2_loc] at hr2_s; subst hr2_s
  have hrep_z : ∀ x < B.length, (List.replicate B.length 0).getD x 0 = 0 := fun x hx => by
    rw [we_getD_lt (by simp [hx]), List.getElem_replicate]
  rw [hmk0L]
  sep_step from (⟨s.J, B, s.r0, s.locId.getD c1 0, s.vis, s.dist, s.parV, s.parE,
    List.replicate B.length 0⟩ : WeTraceMarkInput) with hmkL hmk01 hmkIff
  obtain ⟨hmr0, hw2m_eq, _, _, _, _, _, _, _⟩ := we_deg3_mark_walk_facts hT hr1_lt hr2_lt hmkIff
  sep_apply hBenc.symm
  sep_step from (⟨s.J, B, s.r0, s.locId.getD c2 0, s.vis, s.dist, s.parV, s.parE,
    mark', buf_1, buf_2⟩ : WeTraceToMarkInput) with hvB1L heB1L hvTake2 heTake2
  rw [hw2m_eq] at hm hvTake2 heTake2
  subst hm
  exact weDeg3_mid htv hst hQ hu hinv hdeg hloc hr0_eq hT hmedL ha1O ha1L ha2O ha2L
    hpoolB hpoolF h8Q hBfit hmkL hvB1L heB1L hvTake2 heTake2 hmkIff
    (by clear * - hmk0L; dsimp only [B] at *; wr_omega)

end MinorDecomp
